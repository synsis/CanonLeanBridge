# Erdos756_RichDistances — Certified Cross-Repo Bridge (2 Unlinked Theorems)

## Target (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **File:** `FormalConjectures/ErdosProblems/756.lean` (lines 43–83) & `FormalConjecturesForMathlib/Geometry/Metric.lean` (lines 38–56)
- **Declarations (BOTH 100% UNLINKED `sorry`, ZERO existing `formal_proof` links, ZERO open PRs):**
  1. `Erdos756.erdos_756` (`@[category research solved, question, AMS 52]`):
     `(fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (maxRichDistances n : ℝ))`
  2. `Erdos756.erdos_756.variants.bhowmick_general` (`@[category research solved, AMS 52]`):
     `(m : ℕ) (hm : 1 ≤ m) : ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ², A.card = n ∧ n / (2 * (m + 1)) ≤ (richDistances A (n + m)).card`

## Upstream Certified Proof (`google-deepmind/formal-papers-2024`)
- **Commit SHA:** `f54240219dccbd2a3aeddb0ced92be0e4e48a41e`
- **Paper:** `arxiv/2407.01174` (Bhowmick 2024, *A problem of Erdős about rich distances*) — `Papers/arxiv_2407_01174/TheoremTwo.lean` (lines 318 & 382)
- **Theorems:**
  - `Papers.arxiv_2407_01174.theorem_rich_distance_generalized`
  - `Papers.arxiv_2407_01174.theorem_rich_distance_of_generalized`
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` across all 5 `.lean` files.

## Composition Diagram
```
Papers.arxiv_2407_01174.two_mul_distMultiplicity_eq_card_offDiag_filter
        │
        ▼  (distanceMultiplicity = distMultiplicity, positive mult ⇒ ∈ distanceSet)
card_richDistances_ge_of_hasRichDistances
        │
        ├──▶ + theorem_rich_distance_generalized hm n
        │      ──▶ erdos_756_variants_bhowmick_general (verbatim Erdos756.erdos_756.variants.bhowmick_general)
        │
        └──▶ + theorem_rich_distance_of_generalized n + BddAbove (≤ n * n)
               ──▶ n / 4 ≤ maxRichDistances n ⇒ n ≤ 8 * maxRichDistances n (n ≥ 4)
               ──▶ erdos_756 (verbatim Erdos756.erdos_756)
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Erdos756.lean` reproducing `distanceSet`, `distanceMultiplicity`, `richDistances`, `maxRichDistances`, `erdos_756`, and `erdos_756.variants.bhowmick_general` verbatim from `FormalConjectures`, bridging unordered-pair multiplicity (`distMultiplicity`) to `offDiag`-filter multiplicity (`distanceMultiplicity`), proving `BddAbove` for `maxRichDistances`, and closing both unlinked theorems with zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Erdos756.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Erdos756Bridge.erdos_756' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos756Bridge.erdos_756_variants_bhowmick_general' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
