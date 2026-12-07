# Staged Bridge: `Erdos724_BoseParkerShrikhande_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/724.lean` (**0 open PRs**)
- Definitions reproduced verbatim from `FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean` and `FormalConjectures/ErdosProblems/724.lean`:
  - `LatinSquare n` (named `FCLatinSquare n` in bridge to avoid namespace collision with PaperLib's `LatinSquare α`), `IsOrthogonal`, `maxMOLS`
- Theorem closed (unlinked `research solved`):
  - `Erdos724.erdos_724.variants.bose_parker_shrikhande` (`ErdosProblems/724.lean#L149-L151`) — **Bose–Shrikhande–Parker (1960)**, *Canadian J. Math.* 12, 189–203:
    `∀ n : ℕ, 7 ≤ n → 2 ≤ maxMOLS n`

## Upstream Dependency (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.Combinatorics.LatinSquare.MolsExistence` (`LatinSquare.exists_orthogonal_latinSquare_of_ne_two_ne_six`)

## Bridge Composition
- For `7 ≤ n`, invoke `LatinSquare.exists_orthogonal_latinSquare_of_ne_two_ne_six` (`n ≠ 2`, `n ≠ 6`) to obtain `L : Fin 2 → LatinSquare (Fin n)` with `AreMutuallyOrthogonal L`.
- Convert `L 0` and `L 1` into `FCLatinSquare n` instances `A, B` via `row_bijective.injective` and `col_bijective.injective`.
- Prove `A ≠ B` from orthogonality and row-1 surjectivity (matching `L 0` at `(0, 0)` in row `1` forces `1 = 0` if `A = B`).
- Apply `le_csSup` on `{A, B}` (bounded above by `Fintype.card (FCLatinSquare n)`) to conclude `2 ≤ maxMOLS n`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos724_BoseParkerShrikhande.lean` (exit code 0, zero warnings)
```text
'BridgeErdos724.Erdos724.erdos_724.variants.bose_parker_shrikhande' depends on axioms: [propext, Classical.choice, Quot.sound]
```
