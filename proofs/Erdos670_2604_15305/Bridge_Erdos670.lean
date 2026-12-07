import Papers.arxiv_2604_15305.MainTheorem

/-!
# Bridge: google-deepmind/formal-papers-2026 (`arxiv/2604.15305`) -> FormalConjectures/ErdosProblems/670

This file reproduces verbatim the definitions and target statements from
`FormalConjectures/ErdosProblems/670.lean` and proves:
- `Erdos670.erdos_670.variants.uniform_in_dim` (`[category research solved, question, AMS 52]`, UNLINKED!)
- `Erdos670.erdos_670.variants.ho` (`[category research solved, AMS 52]`)

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Filter

namespace Erdos670

-- Verbatim definition from FormalConjectures/ErdosProblems/670.lean

def HasSeparatedDistances {X : Type*} [MetricSpace X] (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
    1 ≤ |dist a b - dist c e|

-- Bridge lemma

private lemma hasSeparatedDistances_iff_isSeparatedDistances {X : Type*} [MetricSpace X]
    (A : Finset X) :
    HasSeparatedDistances A ↔ Papers.arxiv_2604_15305.IsSeparatedDistances A := by
  constructor
  · intro h a ha b hb hab c hc e he hce hne
    refine h a ha b hb c hc e he hab hce ?_
    rwa [ne_eq, Sym2.eq_iff]
  · intro h a ha b hb c hc e he hab hce hne
    refine h a ha b hb hab c hc e he hce ?_
    rwa [← Sym2.eq_iff]

-- Target theorems (verbatim signatures from FormalConjectures/ErdosProblems/670.lean)

theorem erdos_670.variants.ho :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      ∃ A : Finset (EuclideanSpace ℝ (Fin (n ^ 2 - n))), A.card = n ∧
        HasSeparatedDistances A ∧
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin (n ^ 2 - n)))) ≤
          (1 - 1 / Real.pi ^ 2 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨n, hn_mono, X, hcard, hsep, htend, _⟩ := Papers.arxiv_2604_15305.main_theorem
  rw [Filter.frequently_atTop]
  intro N
  have hev_N : ∀ᶠ k : ℕ in atTop, max N 1 ≤ n k :=
    hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop (max N 1))
  have hev_lt : ∀ᶠ k : ℕ in atTop,
      Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) / ((n k : ℝ) ^ 2) <
        Papers.arxiv_2604_15305.cStar + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hkN, hklt⟩ := (hev_N.and hev_lt).exists
  have hnk_pos : (0 : ℝ) < (n k : ℝ) ^ 2 := by
    have h1 : 1 ≤ n k := le_trans (le_max_right _ _) hkN
    positivity
  refine ⟨n k, le_trans (le_max_left _ _) hkN, X k, hcard k,
    (hasSeparatedDistances_iff_isSeparatedDistances _).mpr (hsep k), ?_⟩
  have hle : Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) ≤
      (Papers.arxiv_2604_15305.cStar + ε) * (n k : ℝ) ^ 2 :=
    ((div_lt_iff₀ hnk_pos).mp hklt).le
  simpa [Papers.arxiv_2604_15305.cStar_def] using hle

theorem erdos_670.variants.uniform_in_dim :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  apply Papers.arxiv_2604_15305.not_dimensionFreeErdosDiameterConjecture
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h ε hε)
  exact ⟨N, fun n hn d C hC hsep =>
    hN n hn d C hC ((hasSeparatedDistances_iff_isSeparatedDistances C).mpr hsep)⟩

end Erdos670

#print axioms Erdos670.erdos_670.variants.uniform_in_dim
#print axioms Erdos670.erdos_670.variants.ho
