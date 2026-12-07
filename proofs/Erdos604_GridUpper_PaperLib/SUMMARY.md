# Staged Bridge: `Erdos604_GridUpper_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/604.lean` (0 open PRs touching `grid_upper_bound`; PR `#9412` only touches `katz_tardos`)
- Definitions reproduced verbatim from `FormalConjecturesForMathlib/Geometry/{2d,Metric}.lean` and `FormalConjectures/ErdosProblems/604.lean`:
  - `ℝ² := EuclideanSpace ℝ (Fin 2)`
  - `distanceSet`, `distinctDistances`, `distinctDistancesFrom`, `pinnedDistinctDistances`
- Theorem closed (unlinked `research solved`):
  - `Erdos604.erdos_604.variants.grid_upper_bound` (`ErdosProblems/604.lean#L106-L109`) — **Erdős (1946) / Landau (1908)**:
    `(fun n => (pinnedDistinctDistances n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt)`

## Upstream Dependency (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.NumberTheory.SumTwoSquares.LandauSieve` (`Nat.exists_sumTwoSqCount_le`)

## Bridge Composition
- Prove `distinctDistancesFrom A x ≤ distinctDistances A` for all `x ∈ A` by mapping `y ∈ A.erase x` to `(y, x) ∈ A.offDiag`, giving `A.sup (distinctDistancesFrom A) ≤ distinctDistances A`.
- Take an `n`-element subset `P` of the `(Nat.sqrt n + 1) × (Nat.sqrt n + 1)` integer lattice in `ℝ²`.
- Every pairwise distance in `P` is `Real.sqrt m` for a sum of two squares `1 ≤ m ≤ 2 * n`, so `pinnedDistinctDistances n ≤ distinctDistances P ≤ Nat.sumTwoSqCount (2 * n)`.
- Apply `Nat.exists_sumTwoSqCount_le` to obtain `(pinnedDistinctDistances n : ℝ) ≤ (2 * C) * (n / Real.sqrt (Real.log n))` for all `n ≥ 2`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos604_GridUpper.lean` (exit code 0, zero warnings)
```text
'BridgeErdos604.Erdos604.erdos_604.variants.grid_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
