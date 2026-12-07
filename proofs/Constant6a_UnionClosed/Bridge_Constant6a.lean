import Papers.arxiv_2212_12500.MainTheorem

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Constant6a` (2 Unlinked Lower Bounds)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/OptimizationConstants/6a.lean`, lines 50–79;
both targets are **100% UNLINKED `sorry`**, zero `formal_proof` links, and ZERO conflicting open
PRs — open PR #8534 only touches `c6a_upper_bound` and open PR #8683 only touches
`c6a_lower_bound_improved`):

1. `Constant6a.c6a_lower_bound_intermediate` (`@[category research solved, AMS 5]`):
   `0.38234 ≤ C6a`

2. `Constant6a.c6a_lower_bound_first` (`@[category research solved, AMS 5]`):
   `(3 - Real.sqrt 5) / 2 ≤ C6a`

Source certified proof (`google-deepmind/formal-papers-2022`,
SHA `52d0e0da7256318b16298f175e93b54a529e2bbd`,
`arxiv/2212.12500/Papers/arxiv_2212_12500/MainTheorem.lean`, line 204,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  `Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀_type` (with `c₀ = 0.3823455`)
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).
-/

namespace LeanHarvest.Constant6aBridge

open Finset

/-- Verbatim from `FormalConjectures/OptimizationConstants/6a.lean`. -/
noncomputable def C6a : ℝ :=
  sSup {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}

private lemma c6a_set_bddAbove :
    BddAbove {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}} := by
  refine ⟨1, fun c hc => ?_⟩
  let A : Finset (Finset ℕ) := {{0}}
  have hne : A ≠ {∅} := by decide
  have huc : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A := by
    intro X hX Y hY
    simp only [A, Finset.mem_singleton] at hX hY ⊢
    subst hX; subst hY; simp
  obtain ⟨i, hi⟩ := hc A hne huc
  have hle : (#{x ∈ A | i ∈ x} : ℝ) ≤ (#A : ℝ) := by
    exact_mod_cast Finset.card_filter_le A (fun x => i ∈ x)
  have hcard : (#A : ℝ) = 1 := by simp [A]
  rw [hcard] at hi hle
  linarith

private lemma c₀_le_C6a : (Papers.arxiv_2212_12500.c₀ : ℝ) ≤ C6a := by
  refine le_csSup c6a_set_bddAbove ?_
  intro A hne huc
  by_cases hEmpty : A = ∅
  · subst hEmpty
    exact ⟨0, by simp⟩
  · have hHasNonempty : ∃ X ∈ A, X.Nonempty := by
      by_contra hAll
      push Not at hAll
      apply hne
      ext X
      simp only [Finset.mem_singleton]
      constructor
      · intro hX
        exact hAll X hX
      · rintro rfl
        obtain ⟨Y, hY⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        rwa [hAll Y hY] at hY
    have huc' : PaperLib.Finset.IsUnionClosed A := fun X hX Y hY => huc X hX Y hY
    obtain ⟨i, _, hi⟩ := Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀_type huc' hHasNonempty
    refine ⟨i, ?_⟩
    simpa only [PaperLib.Finset.memberFreq_def] using hi

/-- Verbatim statement of `Constant6a.c6a_lower_bound_intermediate` from
`FormalConjectures/OptimizationConstants/6a.lean` (unlinked `sorry`). -/
theorem c6a_lower_bound_intermediate : 0.38234 ≤ C6a := by
  have hc₀ : (0.38234 : ℝ) ≤ (Papers.arxiv_2212_12500.c₀ : ℝ) := by
    rw [Papers.arxiv_2212_12500.c₀_eq]
    norm_num
  exact hc₀.trans c₀_le_C6a

/-- Verbatim statement of `Constant6a.c6a_lower_bound_first` from
`FormalConjectures/OptimizationConstants/6a.lean` (unlinked `sorry`). -/
theorem c6a_lower_bound_first : (3 - Real.sqrt 5) / 2 ≤ C6a := by
  have h1 : (3 - Real.sqrt 5) / 2 ≤ (0.38234 : ℝ) := by
    have hsq : (2.23532 : ℝ) ^ 2 ≤ 5 := by norm_num
    have hsqrt : (2.23532 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.23532)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  exact h1.trans c6a_lower_bound_intermediate

#print axioms c6a_lower_bound_intermediate
#print axioms c6a_lower_bound_first

end LeanHarvest.Constant6aBridge
