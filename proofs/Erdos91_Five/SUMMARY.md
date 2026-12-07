# Erdős Problem 91 (`Erdos91.erdos_91.variants.five`) — Uniqueness of the Regular Pentagon for 5 Points

## Target
- **File:** `FormalConjectures/ErdosProblems/91.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Theorem:** `Erdos91.erdos_91.variants.five` (`#L296-L298`, `@[category research solved, AMS 52]`) — **100% unlinked, 0 conflicting open PRs** (open PR `#8909` only touches `erdos_91.test.unitSquare_optimal`).
- **Statement (verbatim):**
  ```lean
  theorem erdos_91.variants.five : UniqueMinimizer 5
  ```
  where `UniqueMinimizer 5` asserts that any two 5-point sets `A, B : Finset ℝ²` attaining `minimalDistinctDistances ℝ² 5` are related by a global `DilationEquiv` (`∃ f : ℝ² ≃ᵈ ℝ², (f '' A) = B`).

## Upstream Proof
- **Repository:** `google-deepmind/formal-papers-2024`
- **Paper:** `arxiv/2412.05190` — Zoltán Kovács, *A note on Erdős's mysterious remark* (arXiv:2412.05190v1)
- **Key Upstream Theorem:** `Papers/arxiv_2412_05190/MysteriousRemark.lean#L403-L415`
  - `Papers.arxiv_2412_05190.five_point_min_distances_areSimilar_regularPentagon`: every 5-point planar set minimizing pairwise squared distance count is `Set.AreSimilar` to `regularPentagonSet`.
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`.

## Bridge Composition
```
IsOptimal A 5, IsOptimal B 5
  ├─ distinctDistances_eq_ncard_sqDistances (Finset.offDiag distanceSet ↔ Set.sqDistances)
  ├─ five_point_min_distances_areSimilar_regularPentagon
  │    ──▶ regularPentagonSet.AreSimilar A  and  regularPentagonSet.AreSimilar B
  ├─ exists_dilationEquiv_of_areSimilar_regularPentagon
  │    (explicit orthonormal frame w₀, w₁ from vertices 0, 1, 4 of regularPentagonSet
  │     + 2×2 orthogonal matrix reconstruction ──▶ global fA, fB : ℝ² ≃ᵈ ℝ²)
  └─ f := fA.symm.trans fB : ℝ² ≃ᵈ ℝ²  with  f '' A = B
```

## Our Contribution
- Audited and built `google-deepmind/formal-papers-2024/arxiv/2412.05190` cleanly under `leanprover/lean4:v4.36.0`.
- Wrote `Bridge_Erdos91_Five.lean` reproducing `distanceSet`, `distinctDistances`, `minimalDistinctDistances`, `IsOptimal`, `DilationEquivSimilar`, `UniqueMinimizer`, and `erdos_91.variants.five` verbatim from `FormalConjectures/ErdosProblems/91.lean` + `FormalConjecturesForMathlib/Geometry/Metric.lean`.
- Proved the non-trivial geometric extension bridge `exists_dilationEquiv_of_areSimilar_regularPentagon`: lifting subset similarity `Set.AreSimilar` (a scaling bijection on 5 points) to a global ambient `DilationEquiv` (`ℝ² ≃ᵈ ℝ²`) via an explicit orthonormal basis `{w₀, w₁}` constructed from vertices `0, 1, 4` of the canonical regular pentagon and `orth_2x2_recon`.

## Kernel Verification
- Command: `lake env lean Bridge_Erdos91_Five.lean` (exit code 0, zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos91.erdos_91.variants.five' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
