# Erdős Problem 78 (`erdos_78.variants.nonconstructive`) — Verified Lean 4 Bridge

## Target
- **File**: `FormalConjectures/ErdosProblems/78.lean`
- **Theorem**: `Erdos78.erdos_78.variants.nonconstructive`
- **Statement**:
  ```lean
  theorem erdos_78.variants.nonconstructive :
      ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ)
  ```

## Proof Architecture (`PaperLib` Clean-Tier Bridge)
- Discovered via `CanonEngine` Phase 2 (`unified_index_v434_v436.json`, clean tier only) matching `ErdosProblems/78.lean` to `PaperLib.Combinatorics.Ramsey.DiagonalBounds`.
- Proves exact equality `SimpleGraph.cliqueRamsey k k = SimpleGraph.diagonalRamsey k` by bijecting 2-edge-colorings `L : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2)` with graphs `C : SimpleGraph (Fin N)` and their complements `Cᶜ`.
- Applies `SimpleGraph.two_pow_div_two_lt_cliqueRamsey` (Erdős 1947 probabilistic union-bound lower bound `2 ^ (k / 2) < cliqueRamsey k k` for `k ≥ 3`) with `C = 6 / 5 > 1`, showing `(6 / 5 : ℝ) ^ k ≤ 2 ^ (k / 2) < diagonalRamsey k` for all `k ≥ 3`.

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos78_RamseyLower.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `megatheorem`
- `#print axioms Erdos78.erdos_78.variants.nonconstructive`:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open`): zero competing PRs on `erdos_78`, `Erdos78`, or `diagonalRamsey`.
