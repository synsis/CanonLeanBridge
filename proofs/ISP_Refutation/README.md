# Certified Refutation: Invariant Subspace Problem on Separable Hilbert Spaces (Universe 0)

## Summary

- **Status:** Certified **Refutation** (universe-0 specialization `¬ FCISP0`, Lean 4 kernel exit code 0)
- **Target Conjecture:** `FormalConjectures.InvariantSubspaceProblem.Invariant_subspace_problem` (`@[category research open, AMS 47]`)
  - Repository: [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  - Commit SHA: `e1528c85e79cbeb98f16943eeef9079c068c79e7`
  - File & Lines: [`FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean#L35-L51`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean#L35-L51)
- **Upstream Certified Proof Source (Core Mathematical Proof Credit):**
  - Repository: [anthropics/formal-math](https://github.com/anthropics/formal-math) (`isp-hilbert-spaces/`, Apache-2.0)
  - Commit SHA: `6bb031d7ecd6f25331359cd20e5d4333f389da9b`
  - Theorem: [`Solution.not_ISP`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L22-L29) (`¬ Statement.ISP`)

## What This Bridge Contributes

`FormalConjectures` states `Invariant_subspace_problem` using its local record `ClosedInvariantSubspace T` and cardinal rank condition `2 ≤ Module.rank ℂ H`, whereas Anthropic's `isp-hilbert-spaces` states `Statement.ISP` using an existential `Submodule ℂ H` formulation and `¬ FiniteDimensional ℂ H`.

[`Bridge_ISP_Refutation.lean`](./Bridge_ISP_Refutation.lean) provides:
1. Verbatim reproduction of `ClosedInvariantSubspace` and the universe-0 specialization `FCISP0` of `Invariant_subspace_problem` (without importing any `sorry` theorem).
2. A kernel-checked interface transport theorem `bridge_FCISP0_to_ISP : FCISP0 → Statement.ISP` (bridging `¬ FiniteDimensional ℂ H → (2 : Cardinal) ≤ Module.rank ℂ H` via `Module.rank_lt_aleph0_iff` and `ClosedInvariantSubspace` ↔ existential invariant submodule).
3. The resulting certified refutation `refutation_FCISP0 : ¬ FCISP0` (which refutes the universe-polymorphic universal claim by specialization at `u = 0`).

> **Note:** Because the target is a positive universal conjecture and the upstream result is a counterexample on $\ell^2(\mathbb{N}, \mathbb{C})$, this artifact certifies a **refutation** (`¬ FCISP0`), not a proof of the positive statement.

## Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (Anthropic's pinned environment; target definitions ported verbatim from `formal-conjectures` `v4.33.1`)
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.ISPBridge.refutation_FCISP0' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Zero `sorryAx`, zero custom `axiom`, zero `native_decide`.**

## How to Reproduce

```bash
./verify.sh
```

`verify.sh` fetches the exact pinned `isp-hilbert-spaces` directory from `anthropics/formal-math` at SHA `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, downloads precompiled Mathlib `.olean` artifacts via `lake exe cache get`, builds `Solution`, and kernel-checks `Bridge_ISP_Refutation.lean`.
