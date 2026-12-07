# Constant6a_UnionClosed — Certified Cross-Repo Bridge (2 Unlinked Lower Bounds)

## Target (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **File:** `FormalConjectures/OptimizationConstants/6a.lean` (lines 50–79)
- **Declarations (BOTH 100% UNLINKED `sorry`, ZERO existing `formal_proof` links, ZERO conflicting open PRs — open PR #8534 only touches `c6a_upper_bound` and PR #8683 only touches `c6a_lower_bound_improved`):**
  1. `Constant6a.c6a_lower_bound_intermediate` (`@[category research solved, AMS 5]`): `0.38234 ≤ C6a`
  2. `Constant6a.c6a_lower_bound_first` (`@[category research solved, AMS 5]`): `(3 - Real.sqrt 5) / 2 ≤ C6a`

## Upstream Certified Proof (`google-deepmind/formal-papers-2022`)
- **Commit SHA:** `52d0e0da7256318b16298f175e93b54a529e2bbd`
- **Paper:** `arxiv/2212.12500` (Cambie 2022, *Better bounds for the union-closed sets conjecture using the entropy approach*) — `Papers/arxiv_2212_12500/MainTheorem.lean` (line 204)
- **Theorem used:** `Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀_type` (with `c₀ = 0.3823455`)
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` across all 14 `.lean` files.

## Composition Diagram
```
Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀_type (c₀ = 0.3823455)
        │  + handle A = ∅ trivially and BddAbove (≤ 1 via A = {{0}})
        ▼
c₀_le_C6a : (0.3823455 : ℝ) ≤ C6a
        │
        ├──▶ c6a_lower_bound_intermediate : 0.38234 ≤ C6a
        └──▶ c6a_lower_bound_first : (3 - Real.sqrt 5) / 2 ≤ C6a  (2.23532^2 ≤ 5)
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Constant6a.lean` reproducing `C6a`, `c6a_lower_bound_intermediate`, and `c6a_lower_bound_first` verbatim from `FormalConjectures/OptimizationConstants/6a.lean`, proving `BddAbove` for the supremum set, handling the `A = ∅` edge case cleanly, and deriving both unlinked lower bounds from Cambie's `c₀ = 0.3823455` with zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Constant6a.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Constant6aBridge.c6a_lower_bound_intermediate' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Constant6aBridge.c6a_lower_bound_first' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
