# Erdos707_ForbiddenSidon — Certified Cross-Repo Bridge (6 Unlinked Theorems)

## Target (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **File:** `FormalConjectures/ErdosProblems/707.lean` (lines 66–166) & `FormalConjecturesForMathlib/{Combinatorics/Basic,Data/ZMod/PerfectDifferenceSet}.lean`
- **Declarations (ALL 6 are 100% UNLINKED `sorry`, ZERO existing `formal_proof` links, ZERO open PRs):**
  1. `Erdos707.erdos_707.variants.prime_power` (`@[category research solved, AMS 5 11]`)
  2. `Erdos707.erdos_707.variants.prime` (`@[category research solved, AMS 5 11]`)
  3. `Erdos707.erdos_707.variants.counterexample_prime` (`@[category research solved, AMS 5 11]`, `{1, 2, 4, 8}`)
  4. `Erdos707.erdos_707.variants.counterexample_mian_chowla` (`@[category research solved, AMS 5 11]`, `{1, 2, 4, 8, 13}`)
  5. `Erdos707.erdos_707.variants.counterexample_hall` (`@[category research solved, AMS 5 11]`, `{1, 3, 9, 10, 13}`)
  6. `Erdos707.erdos_707.variants.singer_construction` (`@[category textbook, AMS 5 11]`)

## Upstream Certified Proof (`google-deepmind/formal-papers-2025`)
- **Commit SHA:** `9723d7c647bd42b3c8f451f3913d535195da94a2`
- **Paper:** `arxiv/2510.19804` (Alexeev & Mixon 2025/2026, *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*) — `Papers/arxiv_2510_19804/MainTheorems.lean`
- **Theorems used:**
  - `not_isPerfectDifferenceSetMod_one_two_four_eight_prime`
  - `not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen`
  - `not_isPerfectDifferenceSetMod_shiftedHallSet`
  - `isAddSidon_one_two_four_eight_nat`, `isAddSidon_one_two_four_eight_thirteen_nat`, `isAddSidon_shiftedHallSet_nat`
  - `Finset.exists_isDifferenceSet_planar_of_isPrimePow` (via `PaperLib`)
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` across all 5 `.lean` files.

## Composition Diagram
```
IsPerfectDifferenceSet B n  ──(Nat.cast '' B)──▶  IsPerfectDifferenceSetMod (Nat.cast '' B) n
Set.IsAddSidon A            ───────────────────▶  IsSidon A
        │
        ├──▶ not_isPerfectDifferenceSetMod_one_two_four_eight_prime
        │      ──▶ counterexample_prime  ──▶ erdos_707.variants.prime
        ├──▶ not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen
        │      ──▶ counterexample_mian_chowla  ──▶ erdos_707.variants.prime_power
        ├──▶ not_isPerfectDifferenceSetMod_shiftedHallSet
        │      ──▶ counterexample_hall
        └──▶ Finset.exists_isDifferenceSet_planar_of_isPrimePow (ZMod.val image)
               ──▶ erdos_707.variants.singer_construction
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Erdos707.lean` reproducing `IsSidon`, `IsPerfectDifferenceSet`, and all 6 unlinked `Erdos707` statements verbatim from `FormalConjectures`, lifting `ℕ`-valued perfect difference sets to `ℤ`-valued `IsPerfectDifferenceSetMod`, and lifting planar Singer difference sets in `ZMod (p^2+p+1)` back to `Set ℕ` via `ZMod.val`, with zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Erdos707.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Erdos707Bridge.erdos_707_variants_prime_power' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos707Bridge.erdos_707_variants_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos707Bridge.erdos_707_variants_counterexample_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos707Bridge.erdos_707_variants_counterexample_mian_chowla' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos707Bridge.erdos_707_variants_counterexample_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos707Bridge.erdos_707_variants_singer_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
