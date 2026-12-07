import PaperLib.Algebra.Order.RealNullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Bridge: PaperLib (`RealNullstellensatz`) -> FormalConjectures/HilbertProblems/17

This file reproduces verbatim the definition `MvRatFunc` and the unlinked `research solved`
theorem statement from `FormalConjectures/HilbertProblems/17.lean` (zero overlap with open PR
`#8332`, which only touches `f_not_sum_of_squares`):
- `Hilbert17.hilbert_17th_problem` (`@[category research solved, AMS 12]`, UNLINKED!) —
  **Hilbert's 17th Problem (Artin, 1927)**: every everywhere nonnegative multivariate polynomial
  $f \in \mathbb{R}[X_1, \dots, X_n]$ is a sum of squares of rational functions in
  $\mathbb{R}(X_1, \dots, X_n)$.

Proved directly from `MvPolynomial.forall_eval_nonneg_on_basicClosedSet_iff` (Multivariate
Krivine–Stengle Nonnegative Positivstellensatz) specialized to `G = ∅`.
Depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/FieldTheory/MvRatFunc/Defs.lean
-- ============================================================================

abbrev MvRatFunc (σ K : Type*) [CommRing K] := FractionRing (MvPolynomial σ K)

open Real MvPolynomial

namespace Hilbert17

private lemma isSumSq_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {x : R}
    (hx : IsSumSq x) : IsSumSq (φ x) := by
  induction hx with
  | zero => simp [IsSumSq.zero]
  | sq_add a _ ih => rw [map_add, map_mul]; exact (IsSumSq.mul_self _).add ih

private lemma exists_fin_sum_sq_of_isSumSq {K : Type*} [CommRing K] {x : K} (hx : IsSumSq x) :
    ∃ (m : ℕ) (g : Fin m → K), x = ∑ i, (g i) ^ 2 := by
  induction hx with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a s _ ih =>
    obtain ⟨m, g, rfl⟩ := ih
    refine ⟨m + 1, Fin.cons a g, ?_⟩
    simp [Fin.sum_univ_succ, sq]

private lemma isSumSq_of_mem_preorderingClosure_empty {R : Type*} [CommRing R] {t : R}
    (ht : t ∈ Subsemiring.preorderingClosure (∅ : Set R)) : IsSumSq t := by
  have hle : Subsemiring.preorderingClosure (∅ : Set R) ≤ Subsemiring.sumSq R :=
    Subsemiring.preorderingClosure_le_iff.mpr ⟨le_rfl, Set.empty_subset _⟩
  exact Subsemiring.mem_sumSq.mp (hle ht)

-- ============================================================================
-- Target theorem (verbatim signature from FormalConjectures/HilbertProblems/17.lean)
-- ============================================================================

/--
Hilbert's 17th problem: every non-negative multivariate polynomial is a sum of
squares of rational functions.
-/
theorem hilbert_17th_problem {n : ℕ} (_hn : 0 < n) (f : MvPolynomial (Fin n) ℝ)
    (h : ∀ x : Fin n → ℝ, 0 ≤ f.eval x) :
    ∃ (m : ℕ) (g : Fin m → MvRatFunc (Fin n) ℝ), algebraMap _ _ f = ∑ i, (g i) ^ 2 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨0, Fin.elim0, by simp⟩
  · have hpos : ∀ x ∈ MvPolynomial.basicClosedSet (∅ : Set (MvPolynomial (Fin n) ℝ)),
        0 ≤ MvPolynomial.eval x f := fun x _ => h x
    obtain ⟨k, t₁, ht₁, t₂, ht₂, heq⟩ :=
      (MvPolynomial.forall_eval_nonneg_on_basicClosedSet_iff Set.finite_empty f).mp hpos
    have hs₁ : IsSumSq t₁ := isSumSq_of_mem_preorderingClosure_empty ht₁
    have hs₂ : IsSumSq t₂ := isSumSq_of_mem_preorderingClosure_empty ht₂
    have ht₂_ne : t₂ ≠ 0 := by
      intro h0
      have hne_eval : ∃ x : Fin n → ℝ, f.eval x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf (MvPolynomial.funext fun x => by simpa using hall x)
      obtain ⟨x, hx⟩ := hne_eval
      have hev := congrArg (MvPolynomial.eval x) heq
      rw [h0, zero_mul, map_zero, map_add, map_pow] at hev
      have hpow_pos : 0 < (f.eval x) ^ (2 * k) := by
        rw [pow_mul]
        exact pow_pos (sq_pos_of_ne_zero hx) k
      have ht₁_nn : 0 ≤ t₁.eval x := MvPolynomial.isSumSq_eval_nonneg hs₁ x
      linarith
    let ι := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
    have hιt₂_ne : ι t₂ ≠ 0 := by
      intro h0
      exact ht₂_ne (IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
        (by simpa [ι] using h0))
    have hmul_eq : ι t₂ * ι f = ι f ^ (2 * k) + ι t₁ := by
      simpa [ι, map_mul, map_add, map_pow] using congrArg ι heq
    have hf_eq : ι f = (ι t₂)⁻¹ ^ 2 * (ι t₂ * (ι f ^ (2 * k) + ι t₁)) := by
      rw [← hmul_eq]
      field_simp [hιt₂_ne]
    have hιs₁ : IsSumSq (ι t₁) := isSumSq_map ι hs₁
    have hιs₂ : IsSumSq (ι t₂) := isSumSq_map ι hs₂
    have hpow_sq : IsSumSq (ι f ^ (2 * k)) := by
      rw [mul_comm, pow_mul]
      exact (IsSquare.sq (ι f ^ k)).isSumSq
    have hsum : IsSumSq (ι f) := by
      rw [hf_eq]
      exact ((IsSquare.sq (ι t₂)⁻¹).isSumSq).mul (hιs₂.mul (hpow_sq.add hιs₁))
    exact exists_fin_sum_sq_of_isSumSq hsum

#print axioms hilbert_17th_problem

end Hilbert17
