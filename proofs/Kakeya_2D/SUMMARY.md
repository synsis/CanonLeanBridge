# Two-Dimensional Kakeya Set Conjecture (`Davies 1971`)

## Target FormalConjectures Statement

- **File**: `FormalConjectures/Wikipedia/Kakeya.lean`
- **Theorem**: `Kakeya.kakeya_2d` (`@[category research solved, AMS 42]`, Davies 1971)
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "Kakeya"` returned `#7741` (checked via `gh pr diff 7741`: touches only `kakeya_set_conjecture` and adds `kakeya_4d`, does NOT touch `kakeya_2d`) and `#9087` (`OptimizationConstants`). **0 open PRs** on `kakeya_2d`.

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2021` (`main`)
- **Paper Directory**: `arxiv/2106.11937` (Jiayin Liu, *On the dimension of Kakeya sets in the first Heisenberg group*, Proc. Amer. Math. Soc. 2022, DOI `10.1090/proc/15914`)
- **Upstream Theorem**: `Papers.arxiv_2106_11937.dimH_eq_two_of_isEuclideanKakeyaSet` (`Papers/arxiv_2106_11937/EuclideanKakeya.lean`)

## Bridge Construction

- **Bridge File**: `Bridge_Kakeya_2D.lean`
- **Verbatim Compatibility**: Copies `scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)` from `FormalConjecturesForMathlib/Geometry/Euclidean.lean` and `Kakeya.IsKakeya`, `Kakeya.KakeyaSetConjectureDim`, and `Kakeya.kakeya_2d` verbatim from `FormalConjectures/Wikipedia/Kakeya.lean`.
- **Proof Summary**: For any unit direction `e` with `‖e‖ = 1`, `IsKakeya` provides `a` with `affineSegment ℝ a (a + e) ⊆ S`. For every `t ∈ Set.Ioo (0 : ℝ) 1`, `a + t • e = AffineMap.lineMap a (a + e) t ∈ affineSegment ℝ a (a + e) ⊆ S`, so `S` satisfies `IsEuclideanKakeyaSet 2 S`, and `dimH_eq_two_of_isEuclideanKakeyaSet` yields `dimH S = 2`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2106_11937.EuclideanKakeya` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'Kakeya.kakeya_2d' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
