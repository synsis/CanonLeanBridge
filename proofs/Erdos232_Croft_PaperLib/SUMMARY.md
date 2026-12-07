# Staged Bridge: `Erdos232_Croft_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/232.lean` (**0 open PRs touching `croft_lower_bound`**; PR `#9498` only touches `hexagonal_lower_bound`)
- Definitions reproduced verbatim from `FormalConjecturesForMathlib/Geometry/2d.lean`, `ErdosProblems/214.lean`, and `ErdosProblems/232.lean`:
  - `ℝ² := EuclideanSpace ℝ (Fin 2)`
  - `Erdos214.UnitDistanceAvoiding`, `Erdos232.ballDensity`, `Erdos232.upperDensity`, `Erdos232.m₁`
- Theorem closed (unlinked `research solved`):
  - `Erdos232.erdos_232.variants.croft_lower_bound` (`ErdosProblems/232.lean#L116-L117`) — **Croft (1967)**, *Eureka* 30, 22–26:
    `0.22936 ≤ m₁`

## Upstream Dependency (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.Combinatorics.PlanarUnitDistanceDensity.Croft` (`EuclideanGeometry.croft_le_m1BallReal`)

## Bridge Composition
- `Erdos232.m₁` is definitionally equal to `EuclideanGeometry.m1BallReal` (`rfl`).
- Combine `(0.22936 : ℝ) ≤ 22936 / 100000` (`norm_num`) with `EuclideanGeometry.croft_le_m1BallReal`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos232_Croft.lean` (exit code 0, zero warnings)
```text
'BridgeErdos232.Erdos232.erdos_232.variants.croft_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
