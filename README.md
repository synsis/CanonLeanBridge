# CanonLeanBridge

**Certified Cross-Library Proof Bridges for Formal Mathematics in Lean 4.**

`CanonLeanBridge` collects self-contained, Lean 4 kernel-verified interface transport proofs and refutations connecting independently formalized frontier proof libraries (such as [`openai/math`](https://github.com/openai/math) and [`anthropics/formal-math`](https://github.com/anthropics/formal-math)) to previously unlinked targets in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

All core mathematical proofs belong to their respective upstream repositories (cited with exact commit SHAs, file links, and Apache-2.0 licenses in each proof folder). Each bridge in `proofs/` provides:
- Verbatim target definitions and statements (without importing any `sorry` declarations),
- Kernel-checked definition/interface transports and edge-case closures,
- `#print axioms` verification proving transitive axioms are strictly $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ (zero `sorryAx`, zero custom `axiom`, zero `native_decide`),
- One-command reproducible `./verify.sh` scripts.

---

## Certified Proofs & Refutations

| Folder | Target (`google-deepmind/formal-conjectures`) | Target Tag at Pinned SHA | Outcome | Upstream Source (Credit) | Lean / Mathlib | Transitive Axioms |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| [`proofs/Erdos802`](./proofs/Erdos802/) | [`ErdosProblems/802.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean): `erdos_802`, `.r_eq_three`, `.aeks`, `.shearer` (4 theorems) | `research open` + 3 `research solved (sorry)` | **Certified Closure** (all 4 theorems) | [`openai/math`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CliqueFree/Main.lean#L22-L27) (`OAI.CliqueFreeLog.logarithmic_independence_bound`) | `v4.34.1` / `d13f23b7` | `propext`, `Classical.choice`, `Quot.sound` |
| [`proofs/ISP_Refutation`](./proofs/ISP_Refutation/) | [`Wikipedia/InvariantSubspaceProblem.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean#L35-L51): `Invariant_subspace_problem` (`u = 0`) | `research open` | **Certified Refutation** (`¬ FCISP0`) | [`anthropics/formal-math`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L22-L29) (`Solution.not_ISP`) | `v4.34.1` / `d13f23b7` | `propext`, `Classical.choice`, `Quot.sound` |

> **Environment Note:** Both certificates above are kernel-checked in Lean `v4.34.1` (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), matching the pinned upstream proof environments, with target definitions and theorem statements reproduced verbatim from `google-deepmind/formal-conjectures` at SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7` (`v4.33.1`).

---

## Repository Layout

```text
CanonLeanBridge/
├── README.md                  # Master catalog and verification certificates
├── LICENSE                    # Apache-2.0
├── proofs/
│   ├── Erdos802/              # Certified closure of Erdos #802 + 3 variants (AKS, AEKS, Shearer)
│   │   ├── README.md
│   │   ├── Bridge_Erdos802.lean
│   │   ├── lean-toolchain
│   │   ├── lakefile.toml
│   │   ├── lake-manifest.json
│   │   └── verify.sh
│   └── ISP_Refutation/        # Certified refutation of Invariant_subspace_problem (universe 0)
│       ├── README.md
│       ├── Bridge_ISP_Refutation.lean
│       ├── lean-toolchain
│       ├── lake-manifest.json
│       └── verify.sh
└── scripts/
    └── audit_axioms.py        # Static & axiom allowlist audit script
```

## Verification & Audit

Run the static audit across all proof folders:
```bash
python3 scripts/audit_axioms.py
```

Reproduce any individual kernel certificate from scratch:
```bash
cd proofs/Erdos802 && ./verify.sh
cd proofs/ISP_Refutation && ./verify.sh
```

## Attribution & License

Licensed under [Apache-2.0](./LICENSE). Core upstream proofs remain copyright their respective authors under Apache-2.0 (`openai/math`, `anthropics/formal-math`) and target formal statements under Apache-2.0 (`google-deepmind/formal-conjectures`).
