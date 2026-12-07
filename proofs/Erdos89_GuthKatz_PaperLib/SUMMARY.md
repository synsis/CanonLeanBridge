# Staged Bridge: `Erdos89_GuthKatz_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/89.lean` (0 open PRs)
- Definitions reproduced verbatim from `FormalConjecturesForMathlib/Geometry/{2d,Metric}.lean`:
  - `ℝ² := EuclideanSpace ℝ (Fin 2)`
  - `distanceSet`, `distinctDistances`, `minimalDistinctDistances`
- Theorems closed (both unlinked `research solved`):
  1. `Erdos89.erdos_89.variants.n_dvd_log_n` (`ErdosProblems/89.lean#L60-L63`) — **Guth–Katz (2015)**, *Annals of Mathematics* 181, 155–190:
     `(fun (n : ℕ) => n / (n : ℝ).log) =O[atTop] (fun n => (minimalDistinctDistances ℝ² n : ℝ))`
  2. `Erdos89.erdos_89.variants.grid_upper_bound` (`ErdosProblems/89.lean#L72-L75`) — **Erdős (1946) / Landau (1908)**:
     `(fun n => (minimalDistinctDistances ℝ² n : ℝ)) =O[atTop] (fun (n : ℕ) => n / (n : ℝ).log.sqrt)`

## Upstream Dependencies (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D` (`PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distinctDistances_core`)
- `PaperLib.NumberTheory.SumTwoSquares.LandauSieve` (`Nat.exists_sumTwoSqCount_le`)

## Bridge Composition
1. **Lower bound (`n_dvd_log_n`)**:
   - Prove `distinctDistances P = P.distinctDistances.card` via `Finset.distinctDistances_eq_image_offDiag`.
   - Show `{m | ∃ P : Finset ℝ², #P = n ∧ distinctDistances P = m}` is nonempty via a collinear lattice embedding `gridPt (k, 0)`.
   - Extract an achieving `n`-point set `P` via `Nat.sInf_mem`, apply `guth_katz_distinctDistances_core`, and invert the positive constant `c` to obtain `=O[atTop]`.
2. **Upper bound (`grid_upper_bound`)**:
   - Take the square integer lattice `G` of side `s = Nat.sqrt n + 1` in `ℝ²` (`#G = s^2 > n`), and extract an `n`-element subset `P ⊆ G` via `Finset.exists_subset_card_eq`.
   - Every pairwise distance in `P` equals `Real.sqrt m` for a sum of two squares `m = dx^2 + dy^2` with `1 ≤ m ≤ 2 * (Nat.sqrt n)^2 ≤ 2 * n`.
   - Deduce `minimalDistinctDistances ℝ² n ≤ distinctDistances P ≤ Nat.sumTwoSqCount (2 * n)` and apply `Nat.exists_sumTwoSqCount_le` together with `Real.log n ≤ Real.log (2 * n)` for `n ≥ 2`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos89_GuthKatz.lean` (exit code 0, zero warnings)
```text
'BridgeErdos89.Erdos89.erdos_89.variants.n_dvd_log_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'BridgeErdos89.Erdos89.erdos_89.variants.grid_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
