# Staged Bridge: `Erdos651_Planar_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/651.lean` (**0 open PRs touching `planar`**; PR `#8843` only touches `nonempty_cardSet` and `antitone`)
- Definitions reproduced verbatim from `FormalConjecturesForMathlib/Geometry/Euclidean.lean` and `FormalConjectures/ErdosProblems/651.lean`:
  - `ℝ^k := EuclideanSpace ℝ (Fin k)`
  - `Erdos651.IsInGeneralPosition`, `Erdos651.HasConvexSubset`, `Erdos651.cardSet`, `Erdos651.f`
- Theorem closed (unlinked `research solved`):
  - `Erdos651.erdos_651.variants.planar` (`ErdosProblems/651.lean#L162-L164`) — **Erdős–Szekeres (1960)**:
    `∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (1 + c) ^ n < (f 2 n : ℝ)`

## Upstream Dependency (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.Geometry.Convex.Position.Extremal` (`EuclideanSpace.erdosSzekeresNumber_bounds`, `EuclideanSpace.exists_planar_no_nGon`, `EuclideanSpace.exists_linearEquiv_isPlanarGeneralPosition`)

## Bridge Composition
- Show `Erdos651.IsInGeneralPosition X ↔ PaperLib.EuclideanSpace.IsInGeneralPositionSet X` (`isInGeneralPositionSet_iff`) and `Erdos651.HasConvexSubset n X ↔ EuclideanSpace.HasPlanarNGon n X` (`rfl`).
- Prove `(cardSet 2 n).Nonempty` for `n ≥ 3` by showing `erdosSzekeresNumber n + 1 ∈ cardSet 2 n`: any general-position planar set `X` without a convex `n`-gon shears via `exists_linearEquiv_isPlanarGeneralPosition` to an `x`-distinct general-position set `S` of equal cardinality with no convex `n`-gon, so `X.card ≤ erdosSzekeresNumber n`.
- Apply `exists_planar_no_nGon` (`S.card = 2^(n - 2)`, general position, no convex `n`-gon) to deduce `2^(n - 2) + 1 ≤ f 2 n`.
- Set `c = 1 / 2`: by induction `4 * 3^n < 4^n` for all `n ≥ 5`, giving `(3 / 2)^n < 2^(n - 2) < f 2 n`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos651_Planar.lean` (exit code 0, zero warnings)
```text
'BridgeErdos651.Erdos651.erdos_651.variants.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
```
