#!/usr/bin/env python3
"""Static + Lean axiom audit helper for CanonLeanBridge proofs/*/ directories."""

import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def audit_lean_file(fp: Path) -> list[str]:
    errs = []
    txt = fp.read_text(encoding="utf-8")
    # Strip comments
    clean = re.sub(r"/-.*?-/", " ", txt, flags=re.DOTALL)
    clean = re.sub(r"--[^\n]*", "", clean)
    if re.search(r"\bsorry\b", clean):
        errs.append(f"{fp}: contains `sorry`")
    if re.search(r"\baxiom\b", clean):
        errs.append(f"{fp}: declares custom `axiom`")
    if re.search(r"\bnative_decide\b", clean):
        errs.append(f"{fp}: uses `native_decide`")
    if "#print axioms" not in clean:
        errs.append(f"{fp}: missing `#print axioms` audit statement")
    return errs


def check_axiom_output(output_text: str) -> list[str]:
    errs = []
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output_text)
    if not matches:
        return ["No `#print axioms` output detected"]
    for name, ax_str in matches:
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = axioms - ALLOWED_AXIOMS
        if disallowed:
            errs.append(f"{name}: disallowed axioms {sorted(disallowed)}")
    return errs


def main():
    root = Path(__file__).resolve().parent.parent / "proofs"
    all_errs = []
    lean_files = sorted(root.glob("*/*.lean"))
    for fp in lean_files:
        all_errs.extend(audit_lean_file(fp))
    if all_errs:
        print("AUDIT FAILED:")
        for e in all_errs:
            print("  -", e)
        sys.exit(1)
    print(f"Static audit passed for {len(lean_files)} Lean bridge file(s).")


if __name__ == "__main__":
    main()
