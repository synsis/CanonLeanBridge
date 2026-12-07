import Papers.arxiv_2112_03726.MainResults

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos298` & `Erdos299` (Unlinked Density Variants)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/298.lean` lines 46–57,
`FormalConjectures/ErdosProblems/299.lean` lines 61–63, and
`FormalConjecturesForMathlib/Data/Set/Density.lean` lines 42–103;
ZERO open PRs, and both `erdos_298.variants.natural_density` and `erdos_299.variants.density`
are **100% UNLINKED `sorry`** with zero `formal_proof` links):

1. `Erdos298.erdos_298.variants.natural_density` (`@[category research solved, question, AMS 11]`):
   `∀ (A : Set ℕ), 0 ∉ A → HasPosDensity A → ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1`

2. `Erdos299.erdos_299.variants.density` (`@[category research solved, AMS 11 40]`):
   `∀ (A : Set ℕ), 0 ∉ A → 0 < upperDensity A → ∃ S : Finset ℕ, ↑S ⊆ A ∧ ∑ n ∈ S, (1 : ℝ) / n = 1`

3. `Erdos298.erdos_298` (`@[category research solved, question, AMS 11]`, previously only linked to
   a Lean 3 `other_system` repo):
   `∀ (A : Set ℕ), 0 ∉ A → 0 < upperDensity A → ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1`

Source certified proof (`google-deepmind/formal-papers-2021`,
SHA `d4ca9d07245d647a7eda14468002f2cd8b870042`,
`arxiv/2112.03726/Papers/arxiv_2112_03726/MainResults.lean`, line 1359,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  `Papers.arxiv_2112_03726.exists_finset_recSum_eq_one_of_upperNaturalDensity_pos`
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).

## Mathematical Bridge Provided Here

For any `A : Set ℕ` with `0 ∉ A` and every `b : ℕ`:
- `A ∩ Set.Iio b ⊆ A ∩ Set.Icc 1 b`, so `(A ∩ Set.Iio b).ncard ≤ Dynamics.prefixCardIcc A b`,
- `(Set.univ ∩ Set.Iio b).ncard = b`,
- hence `partialDensity A Set.univ b ≤ (Dynamics.prefixCardIcc A b : ℝ) / (b : ℝ)` for every `b`.
Taking `Filter.limsup` along `atTop` yields `upperDensity A ≤ Dynamics.upperNaturalDensity A`,
so positive `upperDensity` (or `HasPosDensity`) implies positive `Dynamics.upperNaturalDensity`,
closing `erdos_298`, `erdos_298.variants.natural_density`, and `erdos_299.variants.density`.
-/

namespace LeanHarvest.Erdos298_299Bridge

open Filter
open scoped Topology

/-- Verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ partialDensity S A b

/-- Verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

/-- Verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, HasDensity S α A

private lemma partialDensity_le_prefixCardIcc_div {A : Set ℕ} (h0 : 0 ∉ A) (b : ℕ) :
    partialDensity A Set.univ b ≤ (Dynamics.prefixCardIcc A b : ℝ) / (b : ℝ) := by
  have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter]
    have hcoe : (Set.Iio b : Set ℕ) = (Finset.range b : Set ℕ) := by
      ext x; simp
    rw [hcoe, Set.ncard_coe_finset, Finset.card_range]
  have hsub : (A ∩ Set.univ) ∩ Set.Iio b ⊆ A ∩ Set.Icc 1 b := by
    intro n hn
    rw [Set.inter_univ, Set.mem_inter_iff, Set.mem_Iio] at hn
    refine ⟨hn.1, Set.mem_Icc.mpr ⟨?_, hn.2.le⟩⟩
    have hn0 : n ≠ 0 := fun h => h0 (h ▸ hn.1)
    omega
  have hfin : (A ∩ Set.Icc 1 b).Finite :=
    (Set.finite_Icc 1 b).subset Set.inter_subset_right
  have hnum : ((A ∩ Set.univ) ∩ Set.Iio b).ncard ≤ Dynamics.prefixCardIcc A b := by
    rw [Dynamics.prefixCardIcc_def]
    exact Set.ncard_le_ncard hsub hfin
  unfold partialDensity
  rw [hden]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnum) (Nat.cast_nonneg b)

private lemma upperDensity_le_upperNaturalDensity {A : Set ℕ} (h0 : 0 ∉ A) :
    upperDensity A ≤ Dynamics.upperNaturalDensity A := by
  rw [upperDensity, Dynamics.upperNaturalDensity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall (partialDensity_le_prefixCardIcc_div h0))
    ?_ ?_
  · refine Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun b => ?_
    unfold partialDensity
    positivity
  · refine Filter.isBoundedUnder_of ⟨1, fun b => ?_⟩
    exact Dynamics.prefixCardIcc_div_le_one A b

/-- Verbatim statement of `Erdos298.erdos_298` from
`FormalConjectures/ErdosProblems/298.lean`. -/
theorem erdos_298 :
    ∀ (A : Set ℕ), 0 ∉ A → 0 < upperDensity A →
      ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1 := by
  intro A h0 hpos
  have hnat : 0 < Dynamics.upperNaturalDensity A :=
    hpos.trans_le (upperDensity_le_upperNaturalDensity h0)
  obtain ⟨S, hSA, _, hrec⟩ :=
    Papers.arxiv_2112_03726.exists_finset_recSum_eq_one_of_upperNaturalDensity_pos hnat
  refine ⟨S, hSA, ?_⟩
  rw [← Papers.arxiv_2112_03726.recSum_def]
  exact hrec

/-- Verbatim statement of `Erdos298.erdos_298.variants.natural_density` from
`FormalConjectures/ErdosProblems/298.lean` (unlinked `sorry`). -/
theorem erdos_298_variants_natural_density :
    ∀ (A : Set ℕ), 0 ∉ A →
      HasPosDensity A →
      ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1 := by
  intro A h0 ⟨α, hα, hdens⟩
  have hup : upperDensity A = α := hdens.limsup_eq
  exact erdos_298 A h0 (hup.symm ▸ hα)

/-- Verbatim statement of `Erdos299.erdos_299.variants.density` from
`FormalConjectures/ErdosProblems/299.lean` (unlinked `sorry`). -/
theorem erdos_299_variants_density :
    ∀ (A : Set ℕ), 0 ∉ A → 0 < upperDensity A →
      ∃ S : Finset ℕ, ↑S ⊆ A ∧ ∑ n ∈ S, (1 : ℝ) / n = 1 := by
  intro A h0 hpos
  obtain ⟨S, hSA, hq⟩ := erdos_298 A h0 hpos
  refine ⟨S, hSA, ?_⟩
  have hr : ((∑ n ∈ S, (1 / (n : ℚ)) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := congrArg Rat.cast hq
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hr

#print axioms erdos_298
#print axioms erdos_298_variants_natural_density
#print axioms erdos_299_variants_density

end LeanHarvest.Erdos298_299Bridge
