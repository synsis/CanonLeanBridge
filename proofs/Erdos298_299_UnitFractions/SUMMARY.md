# Erdos298_299_UnitFractions — Certified Cross-Repo Bridge (2 Unlinked Density Variants + Lean 4 Upgrade of `erdos_298`)

## Targets (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **Files:**
  - `FormalConjectures/ErdosProblems/298.lean` (lines 46–57)
  - `FormalConjectures/ErdosProblems/299.lean` (lines 61–63)
  - `FormalConjecturesForMathlib/Data/Set/Density.lean` (lines 42–103)
- **Declarations (ZERO open PRs; the first two are 100% UNLINKED `sorry` with ZERO existing `formal_proof` links):**
  1. `Erdos298.erdos_298.variants.natural_density` (`@[category research solved, question, AMS 11]`, **UNLINKED `sorry`**):
     `∀ (A : Set ℕ), 0 ∉ A → A.HasPosDensity → ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1`
  2. `Erdos299.erdos_299.variants.density` (`@[category research solved, AMS 11 40]`, **UNLINKED `sorry`**):
     `∀ (A : Set ℕ), 0 ∉ A → 0 < A.upperDensity → ∃ S : Finset ℕ, ↑S ⊆ A ∧ ∑ n ∈ S, (1 : ℝ) / n = 1`
  3. `Erdos298.erdos_298` (`@[category research solved, question, AMS 11]`, previously only linked to a Lean 3 `other_system` repo):
     `∀ (A : Set ℕ), 0 ∉ A → 0 < A.upperDensity → ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1`

## Upstream Certified Proof (`google-deepmind/formal-papers-2021`)
- **Commit SHA:** `d4ca9d07245d647a7eda14468002f2cd8b870042`
- **Paper:** `arxiv/2112.03726` (Thomas F. Bloom 2021, *On a density conjecture about unit fractions*) — `Papers/arxiv_2112_03726/MainResults.lean` (line 1359)
- **Theorem used:** `Papers.arxiv_2112_03726.exists_finset_recSum_eq_one_of_upperNaturalDensity_pos`
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` across all 8 `.lean` files.

## Composition Diagram
```
0 ∉ A  ⇒  A ∩ Iio b ⊆ A ∩ Icc 1 b  ⇒  partialDensity A univ b ≤ prefixCardIcc A b / b
        │
        ▼ (Filter.limsup_le_limsup)
upperDensity A ≤ Dynamics.upperNaturalDensity A
        │
        ▼ (+ exists_finset_recSum_eq_one_of_upperNaturalDensity_pos)
erdos_298 (ℚ unit-fraction sum = 1)
        ├──▶ erdos_298_variants_natural_density (via Tendsto.limsup_eq)
        └──▶ erdos_299_variants_density (via Rat.cast to ℝ)
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Erdos298_299.lean` reproducing `partialDensity`, `upperDensity`, `HasDensity`, `HasPosDensity`, and all 3 `Erdos298`/`Erdos299` statements verbatim from `FormalConjectures`, proving the monotone comparison `upperDensity A ≤ Dynamics.upperNaturalDensity A` for sets avoiding `0`, and closing both unlinked density variants plus `erdos_298` with zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Erdos298_299.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Erdos298_299Bridge.erdos_298' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos298_299Bridge.erdos_298_variants_natural_density' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos298_299Bridge.erdos_299_variants_density' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
