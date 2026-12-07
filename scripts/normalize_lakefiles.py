#!/usr/bin/env python3
"""
Deterministic, idempotent Lake configuration & manifest normalizer/validator
for synsis/CanonLeanBridge/proofs/.

NEVER modifies any .lean file. Only reads .lean files + lean-toolchain to classify
each proof directory into its exact upstream dependency class and writes/validates:
  - lakefile.toml
  - lake-manifest.json

Safety & rigor properties:
  1. Two-phase execution: validates ALL directories and templates in memory BEFORE
     writing a single file.
  2. Strict Lean 4 header parser: preserves whitespace across block comments, stops
     at the first non-header token (immune to multiline strings), and rejects any
     unsupported import syntax loudly instead of silently misclassifying.
  3. Atomic temp-file + os.replace writes; rejects symlinks, hardlinks (nlink > 1),
     conflicting lakefile.lean, non-ASCII/non-identifier directory names, and empty roots.
  4. Explicit OAI safety gate: openai/math/lean/lakefile.lean at 231fff3d... contains
     workspace-root `run_cmd` / `post_update` hooks, and 13 openai_math dirs have
     `verify.sh` scripts that copy `$SCRIPT_DIR/lakefile.toml`. `--apply` therefore
     refuses to mutate `openai_math` unless `--include-oai-with-upstream-caveat` is
     explicitly passed (or `--categories` excludes `openai_math`).

Usage:
  python3 normalize_lakefiles.py --dry-run [--root /path/to/proofs] [--diff]
  python3 normalize_lakefiles.py --apply   --categories pure_mathlib,paperlib_tauceti,formal_papers_arxiv,anthropic_isp [--root /path/to/proofs]
  python3 normalize_lakefiles.py --apply   --include-oai-with-upstream-caveat [--root /path/to/proofs]
  python3 normalize_lakefiles.py --check   [--categories ...] [--lake-check-config] [--root /path/to/proofs]
"""

from __future__ import annotations

import argparse
import collections
import copy
import difflib
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
UPSTREAM_MANIFESTS_DIR = SCRIPT_DIR / "upstream_manifests"
DEFAULT_PROOFS_ROOT = Path(
    "/project_c20250506/251105017/yl/agentic_rl/lean_harvest/CanonLeanBridge/proofs"
)

ALL_CATEGORIES = (
    "pure_mathlib",
    "paperlib_tauceti",
    "formal_papers_arxiv",
    "openai_math",
    "anthropic_isp",
)

# Exact pinned upstream revisions (verified via git ls-remote + upstream lakefile/manifest)
TOOLCHAIN_V4360 = "leanprover/lean4:v4.36.0"
TOOLCHAIN_V4341 = "leanprover/lean4:v4.34.1"

MATHLIB_V4360_URL = "https://github.com/leanprover-community/mathlib4"
MATHLIB_V4360_REV = "v4.36.0"
MATHLIB_V4360_SHA = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

PAPERLIB_V4360_URL = "https://github.com/google-deepmind/formal-papers.git"
PAPERLIB_V4360_REV = "v4.36.0"
PAPERLIB_V4360_SHA = "73c76b4ba5589d4214cc55baeacc7d3984d29c86"

OPENAI_MATH_URL = "https://github.com/openai/math.git"
OPENAI_MATH_SUBDIR = "lean"
OPENAI_MATH_SHA = "231fff3d84657fd4e36282e32c099d048bbe6b68"

ANTHROPIC_ISP_URL = "https://github.com/anthropics/formal-math.git"
ANTHROPIC_ISP_SUBDIR = "isp-hilbert-spaces"
ANTHROPIC_ISP_SHA = "6bb031d7ecd6f25331359cd20e5d4333f389da9b"

FORMAL_PAPERS_YEAR_SHAS: dict[str, str] = {
    "2015": "86526e0c537b5df6b755a4ef734b7e76619cf309",
    "2016": "3d3df5b702825f17f4224e2964643138b20abd8e",
    "2017": "694903d867ac6dd71a1f6e1deead8a460dfb68af",
    "2018": "f049b067bc61c28892c6aa83ca78c45e88ed4389",
    "2019": "9274a67ceb38922703dd3db367e7e84302c83026",
    "2020": "342492a20651e670a8f1390efded7cc0f9f37a10",
    "2021": "d4ca9d07245d647a7eda14468002f2cd8b870042",
    "2022": "52d0e0da7256318b16298f175e93b54a529e2bbd",
    "2023": "1e4c7d23e361139bdff36f2cbcafacf8fba34ad2",
    "2024": "f54240219dccbd2a3aeddb0ced92be0e4e48a41e",
    "2025": "9723d7c647bd42b3c8f451f3913d535195da94a2",
    "2026": "8cd73ceae7ea5b64c09aafdc37ce69971b5175cc",
}

STDLIB_TOP_PACKAGES = {"Mathlib", "Init", "Lean", "Std", "Lake", "Batteries", "Qq", "Aesop"}

SIMPLE_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
HYPHEN_PKG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")
HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
ARXIV_IMPORT_RE = re.compile(r"^Papers\.arxiv_(\d{4})_(\d{4,5})(?:\.|$)")
MODULE_PATH_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
HEADER_IMPORT_START_RE = re.compile(r"^(?:(?:public|private|meta)\s+)*import\b")
HEADER_IMPORT_FULL_RE = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)$"
)


def strip_lean_comments_preserve_ws(src: str) -> str:
    """
    Strip Lean 4 line comments (-- ...) and nested block comments (/- ... -/).
    Replaces every block comment with a space (plus any internal newlines) so
    adjacent tokens like `import/- c -/PaperLib.Foo` never merge into one token.
    Rejects unterminated block comments.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            out.append(" ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    if depth != 0:
        raise ValueError("unterminated block comment in Lean source")
    return "".join(out)


def parse_lean_header_imports(src: str, file_label: str) -> list[str]:
    """
    Parse ONLY the Lean 4 file header (`module`, `prelude`, and `import ...` lines
    before the first non-header statement). Rejects unsupported import syntax
    (e.g., guillemet identifiers, multi-import single lines, malformed paths) loudly.
    """
    cleaned = strip_lean_comments_preserve_ws(src)
    imports: list[str] = []
    seen_import = False
    for lineno, raw_line in enumerate(cleaned.splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        if not seen_import and line in ("module", "prelude"):
            continue
        if HEADER_IMPORT_START_RE.match(line):
            seen_import = True
            m = HEADER_IMPORT_FULL_RE.match(line)
            if not m:
                raise ValueError(
                    f"{file_label}:{lineno}: unsupported or malformed import syntax: {line!r}"
                )
            mod = m.group(1)
            if not MODULE_PATH_RE.match(mod):
                raise ValueError(f"{file_label}:{lineno}: invalid module path {mod!r}")
            imports.append(mod)
            continue
        # First non-header statement reached: stop scanning so strings/docstrings
        # in the file body can never be mistaken for imports.
        break
    return imports


def lake_manifest_name(pkg_name: str) -> str:
    """
    Encode a single-component ASCII Lake package name as Lean Name JSON string.
    Rejects dots, guillemets, non-ASCII, or whitespace so hierarchical Lean names
    and TOML surrogate escapes can never arise.
    """
    if SIMPLE_IDENT_RE.match(pkg_name):
        return pkg_name
    if HYPHEN_PKG_RE.match(pkg_name):
        return f"«{pkg_name}»"
    raise ValueError(f"Unsupported Lake package name (must match [A-Za-z_][A-Za-z0-9_-]*): {pkg_name!r}")


def validate_manifest_template(data: dict[str, Any], label: str) -> dict[str, Any]:
    if not isinstance(data, dict) or "packages" not in data or not isinstance(data["packages"], list):
        raise ValueError(f"Malformed manifest template {label}")
    seen_names: set[str] = set()
    for pkg in data["packages"]:
        name = pkg.get("name")
        if not isinstance(name, str) or not name:
            raise ValueError(f"{label}: package missing valid name: {pkg}")
        if name in seen_names:
            raise ValueError(f"{label}: duplicate package name {name!r}")
        seen_names.add(name)
        if pkg.get("type") != "git":
            raise ValueError(f"{label}: non-git package {name!r}: {pkg.get('type')!r}")
        rev = pkg.get("rev", "")
        if not isinstance(rev, str) or not HEX40_RE.match(rev):
            raise ValueError(f"{label}: invalid 40-hex rev for {name!r}: {rev!r}")
        if not isinstance(pkg.get("url"), str) or not pkg["url"].startswith("https://"):
            raise ValueError(f"{label}: invalid https url for {name!r}: {pkg.get('url')!r}")
    return data


def load_upstream_manifest(filename: str) -> dict[str, Any]:
    path = UPSTREAM_MANIFESTS_DIR / filename
    if not path.exists():
        raise FileNotFoundError(f"Missing frozen upstream manifest template: {path}")
    data = json.loads(path.read_text(encoding="utf-8"))
    return validate_manifest_template(data, filename)


def make_inherited(packages: list[dict[str, Any]]) -> list[dict[str, Any]]:
    res = []
    for pkg in packages:
        entry = copy.deepcopy(pkg)
        entry["inherited"] = True
        res.append(entry)
    return res


def format_manifest_json(manifest: dict[str, Any]) -> str:
    return json.dumps(manifest, indent=1, ensure_ascii=False) + "\n"


def render_lakefile_toml(
    pkg_name: str,
    lib_stems: list[str],
    require: dict[str, str],
) -> str:
    if not SIMPLE_IDENT_RE.match(pkg_name):
        raise ValueError(f"Package name must be a simple ASCII identifier: {pkg_name!r}")
    targets_toml = ", ".join(json.dumps(s, ensure_ascii=True) for s in lib_stems)
    lines = [
        f"name = {json.dumps(pkg_name, ensure_ascii=True)}",
        f"defaultTargets = [{targets_toml}]",
        "platformIndependent = true",
        "",
        "[[require]]",
        f'name = {json.dumps(require["name"], ensure_ascii=True)}',
        f'git = {json.dumps(require["git"], ensure_ascii=True)}',
    ]
    if "subDir" in require and require["subDir"]:
        lines.append(f'subDir = {json.dumps(require["subDir"], ensure_ascii=True)}')
    lines.append(f'rev = {json.dumps(require["rev"], ensure_ascii=True)}')
    for stem in lib_stems:
        lines.extend(["", "[[lean_lib]]", f"name = {json.dumps(stem, ensure_ascii=True)}"])
    return "\n".join(lines) + "\n"


def check_safe_output_path(proof_dir: Path, filename: str) -> Path:
    """Reject symlinks and multi-hardlink files so writes can never affect a .lean file."""
    path = proof_dir / filename
    if path.is_symlink():
        raise ValueError(f"{proof_dir.name}/{filename}: refuses symlink output path")
    if path.exists():
        st = path.lstat()
        if not path.is_file():
            raise ValueError(f"{proof_dir.name}/{filename}: exists but is not a regular file")
        if st.st_nlink > 1:
            raise ValueError(
                f"{proof_dir.name}/{filename}: refuses hard-linked file (st_nlink={st.st_nlink})"
            )
    return path


def atomic_write_text(path: Path, content: str) -> None:
    """Atomically replace `path` using a temporary file in the same directory."""
    if path.name not in ("lakefile.toml", "lake-manifest.json"):
        raise AssertionError(f"Refusing to write unexpected file {path}")
    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{path.name}.tmp.", dir=str(path.parent), text=True
    )
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(content)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp_path, 0o644)
        os.replace(tmp_path, path)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise


class UpstreamTemplates:
    def __init__(self) -> None:
        self.mathlib_v4360 = load_upstream_manifest("mathlib4_v4.36.0.json")
        self.formal_papers_v4360 = load_upstream_manifest("formal_papers_v4.36.0.json")
        self.openai_math = load_upstream_manifest("openai_math_231fff3d.json")
        self.isp = load_upstream_manifest("isp_hilbert_spaces_6bb031d7.json")


@dataclass
class DirPlan:
    proof_dir: Path
    category: str
    toolchain: str
    stems: list[str]
    exp_toml: str
    exp_manifest: str
    old_toml: str | None
    old_manifest: str | None
    verify_sh_conflict: bool

    @property
    def toml_differs(self) -> bool:
        return self.old_toml != self.exp_toml

    @property
    def manifest_differs(self) -> bool:
        return self.old_manifest != self.exp_manifest


def plan_directory(proof_dir: Path, templates: UpstreamTemplates) -> DirPlan:
    """
    Inspect a proof directory (read-only) and return its validated normalization plan.
    Raises ValueError on any ambiguous, malformed, or unsafe directory.
    """
    dir_name = proof_dir.name
    if not SIMPLE_IDENT_RE.match(dir_name):
        raise ValueError(
            f"{dir_name}: directory name must be a simple ASCII identifier ([A-Za-z_][A-Za-z0-9_]*)"
        )

    if (proof_dir / "lakefile.lean").exists() or (proof_dir / "lakefile.lean").is_symlink():
        raise ValueError(f"{dir_name}: conflicting lakefile.lean exists (takes precedence over lakefile.toml)")

    lf_path = check_safe_output_path(proof_dir, "lakefile.toml")
    mf_path = check_safe_output_path(proof_dir, "lake-manifest.json")

    tc_path = proof_dir / "lean-toolchain"
    if not tc_path.is_file():
        raise ValueError(f"{dir_name}: missing lean-toolchain")
    toolchain = tc_path.read_text(encoding="utf-8").strip()

    nested_lean: list[str] = []
    for root, sds, fns in os.walk(proof_dir):
        sds[:] = [s for s in sds if s not in (".lake", "_upstream")]
        for fn in fns:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, fn), proof_dir)
                nested_lean.append(rel)
    nested_lean.sort()
    if not nested_lean:
        raise ValueError(f"{dir_name}: no .lean files found")
    for rel in nested_lean:
        if os.sep in rel:
            raise ValueError(f"{dir_name}: unexpected nested .lean file {rel}")

    stems = [Path(f).stem for f in nested_lean]
    for stem in stems:
        if not SIMPLE_IDENT_RE.match(stem):
            raise ValueError(f"{dir_name}: non-identifier .lean stem {stem!r}")

    imports: list[str] = []
    for fn in nested_lean:
        raw = (proof_dir / fn).read_text(encoding="utf-8")
        imports.extend(parse_lean_header_imports(raw, f"{dir_name}/{fn}"))

    top_pkgs = sorted({imp.split(".")[0] for imp in imports})
    top_set = set(top_pkgs)

    has_isp = bool(top_set & {"Statement", "Solution"})
    has_oai = "OAI" in top_set
    has_papers = "Papers" in top_set
    has_paperlib_or_tauceti = bool(top_set & {"PaperLib", "TauCeti"})

    if has_isp and (has_oai or has_papers or has_paperlib_or_tauceti):
        raise ValueError(f"{dir_name}: incompatible mixed imports {top_pkgs}")
    if has_oai and (has_papers or has_paperlib_or_tauceti):
        raise ValueError(f"{dir_name}: incompatible mixed imports {top_pkgs}")

    if has_isp:
        if toolchain != TOOLCHAIN_V4341:
            raise ValueError(f"{dir_name}: anthropic_isp expects {TOOLCHAIN_V4341}, got {toolchain}")
        unknown = top_set - STDLIB_TOP_PACKAGES - {"Statement", "Solution"}
        if unknown:
            raise ValueError(f"{dir_name}: unexpected imports alongside ISP: {sorted(unknown)}")
        category = "anthropic_isp"
        require = {
            "name": "isp-hilbert-spaces",
            "git": ANTHROPIC_ISP_URL,
            "subDir": ANTHROPIC_ISP_SUBDIR,
            "rev": ANTHROPIC_ISP_SHA,
        }
        top_entry = {
            "url": ANTHROPIC_ISP_URL,
            "type": "git",
            "subDir": ANTHROPIC_ISP_SUBDIR,
            "scope": "",
            "rev": ANTHROPIC_ISP_SHA,
            "name": lake_manifest_name("isp-hilbert-spaces"),
            "manifestFile": "lake-manifest.json",
            "inputRev": ANTHROPIC_ISP_SHA,
            "inherited": False,
            "configFile": "lakefile.toml",
        }
        manifest = {
            "version": "1.2.0",
            "packagesDir": ".lake/packages",
            "packages": [top_entry] + make_inherited(templates.isp["packages"]),
            "name": lake_manifest_name(dir_name),
            "lakeDir": ".lake",
            "fixedToolchain": False,
        }
    elif has_oai:
        if toolchain != TOOLCHAIN_V4341:
            raise ValueError(f"{dir_name}: openai_math expects {TOOLCHAIN_V4341}, got {toolchain}")
        unknown = top_set - STDLIB_TOP_PACKAGES - {"OAI"}
        if unknown:
            raise ValueError(f"{dir_name}: unexpected imports alongside OAI: {sorted(unknown)}")
        category = "openai_math"
        require = {
            "name": "OAI",
            "git": OPENAI_MATH_URL,
            "subDir": OPENAI_MATH_SUBDIR,
            "rev": OPENAI_MATH_SHA,
        }
        top_entry = {
            "url": OPENAI_MATH_URL,
            "type": "git",
            "subDir": OPENAI_MATH_SUBDIR,
            "scope": "",
            "rev": OPENAI_MATH_SHA,
            "name": "OAI",
            "manifestFile": "lake-manifest.json",
            "inputRev": OPENAI_MATH_SHA,
            "inherited": False,
            "configFile": "lakefile.lean",
        }
        manifest = {
            "version": "1.2.0",
            "packagesDir": ".lake/packages",
            "packages": [top_entry] + make_inherited(templates.openai_math["packages"]),
            "name": lake_manifest_name(dir_name),
            "lakeDir": ".lake",
            "fixedToolchain": False,
        }
    elif has_papers:
        if toolchain != TOOLCHAIN_V4360:
            raise ValueError(
                f"{dir_name}: formal_papers_arxiv expects {TOOLCHAIN_V4360}, got {toolchain}"
            )
        unknown = top_set - STDLIB_TOP_PACKAGES - {"Papers", "PaperLib", "TauCeti"}
        if unknown:
            raise ValueError(f"{dir_name}: unexpected imports alongside Papers: {sorted(unknown)}")
        papers_imps = [imp for imp in imports if imp.startswith("Papers.")]
        arxiv_pairs = set()
        for imp in papers_imps:
            m = ARXIV_IMPORT_RE.match(imp)
            if not m:
                raise ValueError(f"{dir_name}: unsupported non-arXiv Papers import {imp!r}")
            arxiv_pairs.add((m.group(1), m.group(2)))
        if len(arxiv_pairs) != 1:
            raise ValueError(
                f"{dir_name}: expected exactly 1 arXiv package, got {sorted(arxiv_pairs)}"
            )
        yymm, num = next(iter(arxiv_pairs))
        year = "20" + yymm[:2]
        if year not in FORMAL_PAPERS_YEAR_SHAS:
            raise ValueError(f"{dir_name}: unpinned formal-papers year {year} (arXiv {yymm}.{num})")
        sha = FORMAL_PAPERS_YEAR_SHAS[year]
        pkg = f"arxiv-{yymm}-{num}"
        subdir = f"arxiv/{yymm}.{num}"
        repo_url = f"https://github.com/google-deepmind/formal-papers-{year}.git"
        category = "formal_papers_arxiv"
        require = {
            "name": pkg,
            "git": repo_url,
            "subDir": subdir,
            "rev": sha,
        }
        arxiv_entry = {
            "url": repo_url,
            "type": "git",
            "subDir": subdir,
            "scope": "",
            "rev": sha,
            "name": lake_manifest_name(pkg),
            "manifestFile": "lake-manifest.json",
            "inputRev": sha,
            "inherited": False,
            "configFile": "lakefile.toml",
        }
        paperlib_entry = {
            "url": PAPERLIB_V4360_URL,
            "type": "git",
            "subDir": None,
            "scope": "",
            "rev": PAPERLIB_V4360_SHA,
            "name": "PaperLib",
            "manifestFile": "lake-manifest.json",
            "inputRev": PAPERLIB_V4360_REV,
            "inherited": True,
            "configFile": "lakefile.toml",
        }
        manifest = {
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": [arxiv_entry, paperlib_entry]
            + make_inherited(templates.formal_papers_v4360["packages"]),
            "name": lake_manifest_name(dir_name),
            "lakeDir": ".lake",
            "fixedToolchain": False,
        }
    elif has_paperlib_or_tauceti:
        if toolchain != TOOLCHAIN_V4360:
            raise ValueError(
                f"{dir_name}: paperlib_tauceti expects {TOOLCHAIN_V4360}, got {toolchain}"
            )
        unknown = top_set - STDLIB_TOP_PACKAGES - {"PaperLib", "TauCeti"}
        if unknown:
            raise ValueError(f"{dir_name}: unexpected imports alongside PaperLib: {sorted(unknown)}")
        category = "paperlib_tauceti"
        require = {
            "name": "PaperLib",
            "git": PAPERLIB_V4360_URL,
            "rev": PAPERLIB_V4360_REV,
        }
        paperlib_entry = {
            "url": PAPERLIB_V4360_URL,
            "type": "git",
            "subDir": None,
            "scope": "",
            "rev": PAPERLIB_V4360_SHA,
            "name": "PaperLib",
            "manifestFile": "lake-manifest.json",
            "inputRev": PAPERLIB_V4360_REV,
            "inherited": False,
            "configFile": "lakefile.toml",
        }
        manifest = {
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": [paperlib_entry]
            + make_inherited(templates.formal_papers_v4360["packages"]),
            "name": lake_manifest_name(dir_name),
            "lakeDir": ".lake",
            "fixedToolchain": False,
        }
    else:
        if toolchain != TOOLCHAIN_V4360:
            raise ValueError(
                f"{dir_name}: pure_mathlib expects {TOOLCHAIN_V4360}, got {toolchain}"
            )
        unknown = top_set - STDLIB_TOP_PACKAGES
        if unknown:
            raise ValueError(f"{dir_name}: unexpected imports in pure_mathlib: {sorted(unknown)}")
        category = "pure_mathlib"
        require = {
            "name": "mathlib",
            "git": MATHLIB_V4360_URL,
            "rev": MATHLIB_V4360_REV,
        }
        mathlib_entry = {
            "url": MATHLIB_V4360_URL,
            "type": "git",
            "subDir": None,
            "scope": "",
            "rev": MATHLIB_V4360_SHA,
            "name": "mathlib",
            "manifestFile": "lake-manifest.json",
            "inputRev": MATHLIB_V4360_REV,
            "inherited": False,
            "configFile": "lakefile.lean",
        }
        manifest = {
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": [mathlib_entry]
            + make_inherited(templates.mathlib_v4360["packages"]),
            "name": lake_manifest_name(dir_name),
            "lakeDir": ".lake",
            "fixedToolchain": False,
        }

    # Verify generated manifest uniqueness/invariants
    validate_manifest_template(manifest, f"generated:{dir_name}")

    exp_toml = render_lakefile_toml(dir_name, stems, require)
    exp_manifest = format_manifest_json(manifest)
    old_toml = lf_path.read_text(encoding="utf-8") if lf_path.exists() else None
    old_manifest = mf_path.read_text(encoding="utf-8") if mf_path.exists() else None

    vsh = proof_dir / "verify.sh"
    verify_sh_conflict = False
    if vsh.is_file():
        vtxt = vsh.read_text(encoding="utf-8", errors="replace")
        if "lakefile.toml" in vtxt or "lake-manifest.json" in vtxt:
            verify_sh_conflict = True

    return DirPlan(
        proof_dir=proof_dir,
        category=category,
        toolchain=toolchain,
        stems=stems,
        exp_toml=exp_toml,
        exp_manifest=exp_manifest,
        old_toml=old_toml,
        old_manifest=old_manifest,
        verify_sh_conflict=verify_sh_conflict,
    )


def run_lake_check_config(proof_dir: Path, toolchain: str) -> tuple[bool, str]:
    """
    Parse root lakefile.toml and verify defaultTargets using the pinned Lake binary.
    Note: `lake check-build` checks root TOML syntax + non-empty defaultTargets; it
    does NOT fetch dependencies or compile Lean proofs.
    """
    lake_bin = (
        "/dev/shm/lean_v4360/bin/lake"
        if toolchain == TOOLCHAIN_V4360
        else "/dev/shm/lean_v4341/bin/lake"
    )
    if not os.path.exists(lake_bin):
        return False, f"lake binary not found: {lake_bin}"
    proc = subprocess.run(
        [lake_bin, "check-build"],
        cwd=str(proof_dir),
        capture_output=True,
        text=True,
    )
    output = (proc.stdout + proc.stderr).strip()
    if proc.returncode != 0:
        return False, output or f"exit code {proc.returncode}"
    if output:
        return False, f"unexpected warning/output from lake check-build: {output}"
    return True, ""


def parse_categories(raw: str | None) -> set[str]:
    if not raw:
        return set(ALL_CATEGORIES)
    chosen = {c.strip() for c in raw.split(",") if c.strip()}
    unknown = chosen - set(ALL_CATEGORIES)
    if unknown:
        raise ValueError(f"Unknown categories: {sorted(unknown)}; valid={list(ALL_CATEGORIES)}")
    if not chosen:
        raise ValueError("Empty --categories list")
    return chosen


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Normalize and validate lakefile.toml and lake-manifest.json across CanonLeanBridge/proofs/."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--dry-run",
        action="store_true",
        help="Report planned changes without writing (default).",
    )
    mode.add_argument(
        "--apply",
        action="store_true",
        help="Atomically write normalized lakefile.toml and lake-manifest.json.",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Verify selected directories match canonical configs; exit 1 on mismatch.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=DEFAULT_PROOFS_ROOT,
        help="Path to proofs/ directory.",
    )
    parser.add_argument(
        "--categories",
        type=str,
        default=None,
        help="Comma-separated subset of categories to process (default: all 5).",
    )
    parser.add_argument(
        "--include-oai-with-upstream-caveat",
        action="store_true",
        help=(
            "Required to --apply to openai_math dirs (acknowledges upstream openai/math "
            "run_cmd/post_update workspace-root hooks and 13 copying verify.sh scripts)."
        ),
    )
    parser.add_argument(
        "--diff",
        action="store_true",
        help="Print unified diffs of lakefile.toml changes.",
    )
    parser.add_argument(
        "--lake-check-config",
        action="store_true",
        help="In --check mode, run pinned `lake check-build` (root TOML + defaultTargets syntax check).",
    )
    args = parser.parse_args(argv)

    if not args.apply and not args.check:
        args.dry_run = True

    root: Path = args.root
    if not root.is_dir():
        print(f"ERROR: proofs root does not exist: {root}", file=sys.stderr)
        return 2

    selected_cats = parse_categories(args.categories)
    templates = UpstreamTemplates()
    dirs = sorted(p for p in root.iterdir() if p.is_dir())
    if not dirs:
        print(f"ERROR: proofs root is empty (no subdirectories): {root}", file=sys.stderr)
        return 2

    # PHASE 1: Plan & validate EVERY directory in memory before any write
    all_plans: list[DirPlan] = [plan_directory(d, templates) for d in dirs]
    plans = [p for p in all_plans if p.category in selected_cats]
    if not plans:
        print(f"ERROR: no directories matched categories {sorted(selected_cats)}", file=sys.stderr)
        return 2

    oai_selected = [p for p in plans if p.category == "openai_math"]
    verify_sh_conflicts = [p.proof_dir.name for p in plans if p.verify_sh_conflict]

    if args.apply and oai_selected and not args.include_oai_with_upstream_caveat:
        print(
            "REFUSING --apply on openai_math directories without --include-oai-with-upstream-caveat.\n"
            f"  Affected openai_math dirs: {len(oai_selected)}\n"
            f"  Copying verify.sh conflicts: {len(verify_sh_conflicts)} ({verify_sh_conflicts})\n"
            "  Reason: upstream openai/math/lean/lakefile.lean@231fff3d has workspace-root "
            "run_cmd/post_update hooks, and those 13 verify.sh scripts copy lakefile.toml into _upstream.\n"
            "  To safely normalize the non-OAI directories right now, run:\n"
            "    --apply --categories pure_mathlib,paperlib_tauceti,formal_papers_arxiv,anthropic_isp",
            file=sys.stderr,
        )
        return 2

    cat_counts: collections.Counter[str] = collections.Counter(p.category for p in plans)
    lakefile_created = sum(1 for p in plans if p.old_toml is None)
    lakefile_changed = sum(1 for p in plans if p.old_toml is not None and p.toml_differs)
    manifest_created = sum(1 for p in plans if p.old_manifest is None)
    manifest_changed = sum(1 for p in plans if p.old_manifest is not None and p.manifest_differs)

    if args.diff:
        for p in plans:
            if p.toml_differs:
                sys.stdout.writelines(
                    difflib.unified_diff(
                        (p.old_toml or "").splitlines(keepends=True),
                        p.exp_toml.splitlines(keepends=True),
                        fromfile=f"{p.proof_dir.name}/lakefile.toml (before)",
                        tofile=f"{p.proof_dir.name}/lakefile.toml (after)",
                    )
                )

    # PHASE 2: Apply atomically (only after Phase 1 succeeded for ALL dirs)
    if args.apply:
        for p in plans:
            if p.toml_differs:
                atomic_write_text(p.proof_dir / "lakefile.toml", p.exp_toml)
            if p.manifest_differs:
                atomic_write_text(p.proof_dir / "lake-manifest.json", p.exp_manifest)

    check_failures: list[str] = []
    lake_failures: list[str] = []
    if args.check:
        for p in plans:
            if p.toml_differs:
                check_failures.append(f"{p.proof_dir.name}/lakefile.toml mismatch")
            if p.manifest_differs:
                check_failures.append(f"{p.proof_dir.name}/lake-manifest.json mismatch")
            if args.lake_check_config:
                ok, err = run_lake_check_config(p.proof_dir, p.toolchain)
                if not ok:
                    lake_failures.append(f"{p.proof_dir.name}: {err}")

    print(f"Root: {root}")
    print(f"Selected directories: {len(plans)} / {len(all_plans)} total")
    print("Category counts (selected):")
    for cat in ALL_CATEGORIES:
        if cat in selected_cats:
            print(f"  {cat:22s}: {cat_counts[cat]}")
    print(
        f"lakefile.toml      -> create: {lakefile_created}, update: {lakefile_changed}, "
        f"unchanged: {len(plans) - lakefile_created - lakefile_changed}"
    )
    print(
        f"lake-manifest.json -> create: {manifest_created}, update: {manifest_changed}, "
        f"unchanged: {len(plans) - manifest_created - manifest_changed}"
    )
    if verify_sh_conflicts:
        print(
            f"WARNING: {len(verify_sh_conflicts)} verify.sh scripts copy lakefile.toml/lake-manifest.json: "
            f"{verify_sh_conflicts}"
        )

    if args.check:
        if check_failures or lake_failures:
            print(
                f"CHECK FAILED: {len(check_failures)} file mismatches, "
                f"{len(lake_failures)} lake config check failures"
            )
            for msg in check_failures[:30]:
                print("  -", msg)
            for msg in lake_failures[:30]:
                print("  -", msg)
            return 1
        suffix = (
            " (and passed pinned `lake check-build` root config check)"
            if args.lake_check_config
            else ""
        )
        print(f"CHECK PASSED: all {len(plans)} selected directories match canonical configs{suffix}")
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
