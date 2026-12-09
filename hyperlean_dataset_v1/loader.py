#!/usr/bin/env python3
"""
HyperLean Plug-and-Play Dataset Loader & Dynamic Training Sample Assembler
==========================================================================
Reads directly from `dataset_v1/{train,val,test}.jsonl.gz` (or balanced/conjecture JSONLs),
filters by any tag (`proof_status`, `domain`, `hop_bucket`, `difficulty`, `corpus_group`,
`multihop_only`), resolves sanitized Lean 4 source code and optional topological dependency-cone
premises on the fly, and assembles ready-to-train samples for:
  - mode="raw"      : record + sanitized `lean_code`, `header`, `proof_body`
  - mode="cpt"      : ready-to-pack `{"text": ..., "meta": ...}` for continual pretraining
  - mode="sft_flat" : chat SFT `{"messages": [...], "meta": ...}` (no hypergraph premises)
  - mode="sft_cone" : chat SFT `{"messages": [...], "meta": ...}` (with topological cone headers)
  - mode="rl"       : RL prompt + Lean 4 file prefix + signature metadata for kernel reward

Example:
    from hyperlean.data.loader import iter_hyperlean_samples
    for ex in iter_hyperlean_samples(
        split="train",
        proof_status=["verified_proof", "clean_source_proof"],
        multihop_only=True,
        mode="sft_cone",
        limit=100,
    ):
        print(ex["messages"][0]["content"][:200])
"""

from __future__ import annotations

import argparse
import gzip
import json
import sqlite3
import sys
from pathlib import Path
from typing import Any, Dict, Iterable, Iterator, List, Optional, Sequence

sys.path.insert(0, "/project_c20250506/251105017/yl/lean_corpus/pilot_v1")
from build_pilot_dataset_v2 import (
    format_b_user,
    format_c_user,
    get_cone_decls,
    has_dangling_suffix,
    read_clean_span,
    split_header_and_body,
)

DEFAULT_DATASET_DIR = Path(__file__).resolve().parent

SPLIT_FILES = {
    "train": "train.jsonl.gz",
    "val": "val.jsonl.gz",
    "test": "test.jsonl.gz",
    "val_balanced_1000": "val_balanced_1000.jsonl",
    "test_balanced_1000": "test_balanced_1000.jsonl",
    "open_conjectures_unsolved": "open_conjectures_unsolved.jsonl",
    "conjectures_math_solved_unformalized": "conjectures_math_solved_unformalized.jsonl",
    "conjectures_math_solved_formalized": "conjectures_math_solved_formalized.jsonl",
}


def _open_jsonl(path: Path):
    if path.suffix == ".gz":
        return gzip.open(path, "rt", encoding="utf-8")
    return open(path, "r", encoding="utf-8")


def iter_hyperlean_samples(
    split: str = "train",
    dataset_dir: Path = DEFAULT_DATASET_DIR,
    mode: str = "raw",
    proof_status: Optional[Sequence[str]] = None,
    domains: Optional[Sequence[str]] = None,
    hop_buckets: Optional[Sequence[str]] = None,
    difficulties: Optional[Sequence[str]] = None,
    corpus_groups: Optional[Sequence[str]] = None,
    kinds: Optional[Sequence[str]] = None,
    multihop_only: bool = False,
    max_cone_nodes: int = 8,
    max_cone_keep: int = 6,
    limit: Optional[int] = None,
) -> Iterator[Dict[str, Any]]:
    """Stream filtered HyperLean records and dynamically assemble training-ready samples."""
    cfg = json.loads((dataset_dir / "dataset_config.json").read_text())
    repo_roots = cfg["repo_roots"]
    fpath = dataset_dir / SPLIT_FILES.get(split, split)

    ps_set = set(proof_status) if proof_status else None
    dom_set = set(domains) if domains else None
    hop_set = set(hop_buckets) if hop_buckets else None
    diff_set = set(difficulties) if difficulties else None
    cg_set = set(corpus_groups) if corpus_groups else None
    kind_set = set(kinds) if kinds else None

    hg_conn = None
    if mode in ("sft_cone", "cpt_cone"):
        hg_conn = sqlite3.connect(f"file:{cfg['hypergraph_db']}?mode=ro", uri=True)
        hg_conn.row_factory = sqlite3.Row

    yielded = 0
    try:
        with _open_jsonl(fpath) as fh:
            for line in fh:
                if not line.strip():
                    continue
                rec = json.loads(line)

                if ps_set and rec.get("proof_status") not in ps_set:
                    continue
                if dom_set and rec.get("domain") not in dom_set:
                    continue
                if hop_set and rec.get("hop_bucket") not in hop_set:
                    continue
                if diff_set and rec.get("difficulty") not in diff_set:
                    continue
                if cg_set and rec.get("corpus_group") not in cg_set:
                    continue
                if kind_set and rec.get("kind") not in kind_set:
                    continue
                if multihop_only and not rec.get("is_multihop_nontrivial", False):
                    continue

                # Resolve sanitized Lean 4 code (inline if already present, else read via repo_roots)
                lean_code = rec.get("gold_full_text")
                root_path = rec.get("root_path") or repo_roots.get(rec["repo_name"], {}).get("root_path", "")
                if not lean_code and root_path:
                    lean_code = read_clean_span(root_path, rec["rel_path"], rec["byte_start"], rec["byte_end"])
                if not lean_code or has_dangling_suffix(lean_code):
                    continue

                hdr = rec.get("header")
                body = ""
                if not hdr:
                    hdr, body = split_header_and_body(lean_code)
                else:
                    _, body = split_header_and_body(lean_code)

                if mode == "raw":
                    out = dict(rec)
                    out["lean_code"] = lean_code
                    out["header"] = hdr
                    out["proof_body"] = body
                    yield out
                elif mode == "cpt":
                    header_comment = (
                        f"-- repo: {rec['repo_name']} ({rec['commit_sha'][:12]}) | "
                        f"file: {rec['rel_path']} | domain: {rec['domain']} | "
                        f"hop: {rec['hop_bucket']} | status: {rec['proof_status']}\n"
                    )
                    yield {"text": header_comment + lean_code + "\n", "meta": rec}
                elif mode == "sft_flat":
                    if not hdr:
                        continue
                    mod_name = rec.get("mod_name") or rec["rel_path"].replace("/", ".").removesuffix(".lean")
                    user_msg = format_b_user(mod_name, rec["short_name"], "", hdr)
                    asst_msg = f"```lean4\n{lean_code}\n```"
                    yield {
                        "messages": [
                            {"role": "user", "content": user_msg},
                            {"role": "assistant", "content": asst_msg},
                        ],
                        "meta": rec,
                    }
                elif mode == "sft_cone":
                    if not hdr:
                        continue
                    mod_name = rec.get("mod_name") or rec["rel_path"].replace("/", ".").removesuffix(".lean")
                    cone = rec.get("cone_premises")
                    if cone is None and hg_conn is not None:
                        cone = get_cone_decls(hg_conn, rec["decl_id"], max_nodes=max_cone_nodes)[:max_cone_keep]
                    cone_headers = [c["header"] if isinstance(c, dict) else str(c) for c in (cone or []) if c]
                    user_msg = format_c_user(mod_name, rec["short_name"], "", hdr, cone_headers)
                    asst_msg = f"```lean4\n{lean_code}\n```"
                    yield {
                        "messages": [
                            {"role": "user", "content": user_msg},
                            {"role": "assistant", "content": asst_msg},
                        ],
                        "meta": rec,
                    }
                elif mode == "rl":
                    yield {
                        "decl_id": rec["decl_id"],
                        "root_path": root_path,
                        "rel_path": rec["rel_path"],
                        "byte_start": rec["byte_start"],
                        "short_name": rec["short_name"],
                        "header": hdr,
                        "type_hash": rec["type_hash"],
                        "meta": rec,
                    }
                else:
                    raise ValueError(f"Unknown mode: {mode}")

                yielded += 1
                if limit is not None and yielded >= limit:
                    break
    finally:
        if hg_conn is not None:
            hg_conn.close()


def get_alternative_proofs(
    type_hash: str,
    split: Optional[str] = "train",
    dataset_dir: Path = DEFAULT_DATASET_DIR,
    include_cone: bool = True,
    max_cone_nodes: int = 8,
    max_cone_keep: int = 6,
    max_proofs: int = 10,
) -> List[Dict[str, Any]]:
    """
    Fetch multiple distinct clean complete proofs of the same mathematical statement
    (OR-paths in the AND-OR hypergraph) via indexed `type_hash` lookup, deduplicated
    by `proof_hash`, with optional per-proof topological dependency cones.
    """
    cfg = json.loads((dataset_dir / "dataset_config.json").read_text())
    hg = sqlite3.connect(f"file:{cfg['hypergraph_db']}?mode=ro", uri=True)
    hg.row_factory = sqlite3.Row
    ann = sqlite3.connect(f"file:{cfg['annotations_db']}?mode=ro", uri=True) if split else None

    results: List[Dict[str, Any]] = []
    seen_proof_hashes: set[str] = set()
    try:
        rows = hg.execute(
            """
            SELECT d.decl_id, b.corpus_group, b.repo_name, b.commit_sha, b.root_path,
                   f.rel_path, f.mod_name, d.short_name, d.kind, d.proof_hash,
                   d.trust_status, d.kernel_verified, d.dag_depth, d.out_degree,
                   d.proof_lines, d.byte_start, d.byte_end
            FROM decls d
            JOIN builds b ON d.build_id = b.build_id
            JOIN files f ON d.file_id = f.file_id
            WHERE d.type_hash = ?
              AND d.trust_status IN ('checked_under_policy', 'source_clean_unverified')
            ORDER BY d.kernel_verified DESC, d.dag_depth DESC, d.proof_lines ASC
            LIMIT 100
            """,
            (type_hash,),
        ).fetchall()

        for r in rows:
            ph = r["proof_hash"] or f"decl:{r['decl_id']}"
            if ph in seen_proof_hashes:
                continue
            if ann is not None:
                sp_row = ann.execute("SELECT split FROM decl_annotations WHERE decl_id = ?", (r["decl_id"],)).fetchone()
                if sp_row is None or sp_row[0] != split:
                    continue
            lean_code = read_clean_span(r["root_path"], r["rel_path"], r["byte_start"], r["byte_end"])
            if not lean_code or has_dangling_suffix(lean_code):
                continue
            hdr, body = split_header_and_body(lean_code)
            cone_headers = []
            if include_cone:
                cone = get_cone_decls(hg, r["decl_id"], max_nodes=max_cone_nodes)[:max_cone_keep]
                cone_headers = [c["header"] if isinstance(c, dict) else str(c) for c in cone if c]
            seen_proof_hashes.add(ph)
            results.append({
                "decl_id": r["decl_id"],
                "type_hash": type_hash,
                "proof_hash": ph,
                "corpus_group": r["corpus_group"],
                "repo_name": r["repo_name"],
                "commit_sha": r["commit_sha"],
                "rel_path": r["rel_path"],
                "short_name": r["short_name"],
                "kernel_verified": int(r["kernel_verified"]),
                "dag_depth": int(r["dag_depth"]),
                "out_degree": int(r["out_degree"]),
                "proof_lines": int(r["proof_lines"]),
                "header": hdr,
                "lean_code": lean_code,
                "cone_premises": cone_headers,
            })
            if len(results) >= max_proofs:
                break
    finally:
        hg.close()
        if ann is not None:
            ann.close()
    return results


def get_downstream_consumers(
    decl_id: int,
    split: Optional[str] = "train",
    dataset_dir: Path = DEFAULT_DATASET_DIR,
    limit: int = 20,
) -> List[Dict[str, Any]]:
    """
    Find downstream theorems/lemmas that `decl_id` contributes to (i.e., proofs that invoke `decl_id`
    as a premise in the AND-OR hypergraph), ranked by downstream depth and impact (`in_degree`).
    """
    cfg = json.loads((dataset_dir / "dataset_config.json").read_text())
    hg = sqlite3.connect(f"file:{cfg['hypergraph_db']}?mode=ro", uri=True)
    hg.row_factory = sqlite3.Row
    ann = sqlite3.connect(f"file:{cfg['annotations_db']}?mode=ro", uri=True) if split else None

    out: List[Dict[str, Any]] = []
    try:
        rows = hg.execute(
            """
            SELECT DISTINCT d.decl_id, b.corpus_group, b.repo_name, f.rel_path,
                   d.short_name, d.kind, d.dag_depth, d.in_degree, d.out_degree,
                   d.proof_lines, d.type_hash, e.resolution_tier
            FROM proof_hyperedges e
            JOIN decls d ON e.consumer_decl_id = d.decl_id
            JOIN builds b ON d.build_id = b.build_id
            JOIN files f ON d.file_id = f.file_id
            WHERE e.premise_decl_id = ?
              AND d.trust_status IN ('checked_under_policy', 'source_clean_unverified')
            ORDER BY d.dag_depth DESC, d.in_degree DESC
            LIMIT ?
            """,
            (decl_id, limit * 3),
        ).fetchall()
        for r in rows:
            if ann is not None:
                sp_row = ann.execute("SELECT split FROM decl_annotations WHERE decl_id = ?", (r["decl_id"],)).fetchone()
                if sp_row is None or sp_row[0] != split:
                    continue
            out.append({
                "consumer_decl_id": r["decl_id"],
                "corpus_group": r["corpus_group"],
                "repo_name": r["repo_name"],
                "rel_path": r["rel_path"],
                "short_name": r["short_name"],
                "kind": r["kind"],
                "dag_depth": int(r["dag_depth"]),
                "in_degree": int(r["in_degree"]),
                "out_degree": int(r["out_degree"]),
                "proof_lines": int(r["proof_lines"]),
                "type_hash": r["type_hash"],
                "resolution_tier": r["resolution_tier"],
            })
            if len(out) >= limit:
                break
    finally:
        hg.close()
        if ann is not None:
            ann.close()
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description="Materialize any filtered HyperLean view into standalone JSONL.")
    ap.add_argument("--split", default="train")
    ap.add_argument("--mode", choices=["raw", "cpt", "sft_flat", "sft_cone", "rl"], default="cpt")
    ap.add_argument("--proof-status", nargs="*", default=None)
    ap.add_argument("--domains", nargs="*", default=None)
    ap.add_argument("--hop-buckets", nargs="*", default=None)
    ap.add_argument("--difficulties", nargs="*", default=None)
    ap.add_argument("--multihop-only", action="store_true")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    args.out.parent.mkdir(parents=True, exist_ok=True)
    n = 0
    opener = gzip.open if args.out.suffix == ".gz" else open
    with opener(args.out, "wt", encoding="utf-8") as wf:
        for ex in iter_hyperlean_samples(
            split=args.split,
            mode=args.mode,
            proof_status=args.proof_status,
            domains=args.domains,
            hop_buckets=args.hop_buckets,
            difficulties=args.difficulties,
            multihop_only=args.multihop_only,
            limit=args.limit,
        ):
            wf.write(json.dumps(ex, ensure_ascii=False) + "\n")
            n += 1
    print(f"Materialized {n:,} samples ({args.split}, mode={args.mode}) -> {args.out}")


if __name__ == "__main__":
    main()
