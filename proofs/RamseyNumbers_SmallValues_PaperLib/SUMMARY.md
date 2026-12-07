# Ramsey Numbers (`R(3,3)=6`, `R(3,4)=9`, `R(3,5)=14`, `R(4,4)=18`) — Verified Lean 4 Bridge

## Targets
- **File**: `FormalConjectures/Wikipedia/RamseyNumbers.lean`
- **Theorems closed (4 unlinked `research solved` theorems)**:
  1. `RamseyNumbers.ramsey_number_three_three` (`SimpleGraph.classicalRamsey 3 3 = 6`)
  2. `RamseyNumbers.ramsey_number_three_four` (`SimpleGraph.classicalRamsey 3 4 = 9`)
  3. `RamseyNumbers.ramsey_number_three_five` (`SimpleGraph.classicalRamsey 3 5 = 14`)
  4. `RamseyNumbers.ramsey_number_four_four` (`SimpleGraph.classicalRamsey 4 4 = 18`)

## Proof Architecture (`PaperLib` Clean-Tier Bridge)
- Discovered via `CanonEngine` Phase 2 (`unified_index_v434_v436.json`, clean tier only) matching `Wikipedia/RamseyNumbers.lean` to `PaperLib.Combinatorics.Ramsey.DiagonalBounds`.
- Establishes exact equality `SimpleGraph.cliqueRamsey k l = SimpleGraph.classicalRamsey k l` by bijecting 2-edge-colorings of `⊤` with simple graphs and their complements.
- Closes `R(3, 3) = 6` and `R(3, 4) = 9` directly via `SimpleGraph.cliqueRamsey_three_three` and `SimpleGraph.cliqueRamsey_three_four`.
- Closes `R(3, 5) = 14` via `SimpleGraph.cliqueRamsey_le_add` (`≤ R(2, 5) + R(3, 4) = 5 + 9`) and the `ZMod 13` circulant witness with connection set `{1, 5, 8, 12}` (triangle-free, independence number ≤ 4).
- Closes `R(4, 4) = 18` via `SimpleGraph.cliqueRamsey_le_add` (`≤ R(3, 4) + R(4, 3) = 9 + 9`) and the self-complementary Paley graph on `ZMod 17` (`{1, 2, 4, 8, 9, 13, 15, 16}`, multiplication by `3` giving `Gᶜ ≃g G`, clique-free for `K_4`).

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_RamseyNumbers_SmallValues.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `megatheorem`
- `#print axioms` for all four theorems:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open`): zero competing PRs on `Wikipedia/RamseyNumbers.lean` or `ramsey_number_*`.
