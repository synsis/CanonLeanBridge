import PaperLib.NumberTheory.SumTwoSquares.LandauSieve
import Mathlib.Data.Set.Card

/-!
# Bridge: Webb–Vaughan Natural Density Zero for Sierpiński's $5/n$ Conjecture via `PaperLib`

This file proves `SierpinskiEgyptianFractionConjecture.sierpinski_counterexamples_hasDensity_zero`
from `FormalConjectures/Wikipedia/SierpinskiEgyptianFractionConjecture.lean`:
`{n : ℕ | ¬ HasSierpinskiDecomposition n}.HasDensity 0`.

## Bridge Architecture
1. Elementary identity: for every `k ≥ 1`,
   `5 / (4k - 1) = 1 / k + 1 / (4k - 1) + 1 / (k * (4k - 1))`,
   so every integer `d ≡ 3 [MOD 4]` satisfies `HasSierpinskiDecomposition d`.
2. Divisibility closure: if `1 ≤ d`, `1 ≤ n`, `d ∣ n`, and `HasSierpinskiDecomposition d`,
   scaling denominators by `n / d` gives `HasSierpinskiDecomposition n`.
3. Consequently, any positive counterexample `n ≥ 1` has no prime factor `p ≡ 3 [MOD 4]`,
   and therefore satisfies `Nat.IsSumTwoSq n` via `Nat.isSumTwoSq_iff_factorization`.
4. By `PaperLib`'s Landau upper bound `Nat.exists_sumTwoSqCount_le`
   (`B(x) ≤ C * x / √(log x)` for `x ≥ 2`, 100% axiom-clean), the partial density of
   counterexamples below `b` is bounded by `1 / b + C / √(log b) → 0`.
-/

open Filter
open scoped Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace SierpinskiEgyptianFractionConjecture

/-- `HasSierpinskiDecomposition n` holds when $5 / n = 1 / x + 1 / y + 1 / z$ for positive integers
$x, y, z \ge 1$. -/
def HasSierpinskiDecomposition (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (5 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

private lemma hasSierpinskiDecomposition_four_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    HasSierpinskiDecomposition (4 * k - 1) := by
  refine ⟨k, 4 * k - 1, k * (4 * k - 1), hk, by omega, Nat.mul_pos hk (by omega), ?_⟩
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hm_ne : ((4 * k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 4 * k - 1 ≠ 0 by omega)
  have hm_cast : ((4 * k - 1 : ℕ) : ℚ) = 4 * (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast
  field_simp [hk_ne, hm_ne]
  rw [hm_cast]
  ring

private lemma hasSierpinskiDecomposition_of_dvd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hdvd : d ∣ n) (h : HasSierpinskiDecomposition d) :
    HasSierpinskiDecomposition n := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hn
    · exact hm
  rcases h with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1 : (5 : ℚ) / ((d * m : ℕ) : ℚ) = ((5 : ℚ) / (d : ℚ)) / (m : ℚ) := by
    push_cast; field_simp [hm_ne]
  rw [h1, heq]
  push_cast
  field_simp [hm_ne]

private lemma isSumTwoSq_of_not_hasSierpinskiDecomposition {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ HasSierpinskiDecomposition n) :
    Nat.IsSumTwoSq n := by
  rw [Nat.isSumTwoSq_iff_factorization]
  intro p hp hmod
  exfalso
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_eq : p = 4 * (p / 4 + 1) - 1 := by omega
  have hdecomp_p : HasSierpinskiDecomposition p := by
    rw [hp_eq]
    exact hasSierpinskiDecomposition_four_mul_sub_one (by omega)
  exact hnot (hasSierpinskiDecomposition_of_dvd hp_prime.one_le hn hp_dvd hdecomp_p)

/-- **Webb–Vaughan Density Bound** [We70, Va70]: Denominators $n$ lacking a three-term unit-fraction
decomposition of $5 / n$ grow sublinearly up to $N$, hence have natural density $0$. -/
theorem sierpinski_counterexamples_hasDensity_zero :
    {n : ℕ | ¬ HasSierpinskiDecomposition n}.HasDensity 0 := by
  obtain ⟨C, hCpos, hLandau⟩ := Nat.exists_sumTwoSqCount_le
  set S : Set ℕ := {n : ℕ | ¬ HasSierpinskiDecomposition n}
  have hbound : ∀ b : ℕ, 2 ≤ b →
      S.partialDensity Set.univ b ≤ 1 / (b : ℝ) + C / Real.sqrt (Real.log (b : ℝ)) := by
    intro b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hden : ((Set.univ ∩ Set.Iio b : Set ℕ).ncard : ℝ) = (b : ℝ) := by
      rw [Set.univ_inter, show Set.Iio b = (Finset.range b : Set ℕ) by ext x; simp,
        Set.ncard_coe_finset, Finset.card_range]
    have hnum_sub : (S ∩ Set.univ) ∩ Set.Iio b ⊆
        insert 0 (((Finset.Icc 1 b).filter Nat.IsSumTwoSq : Finset ℕ) : Set ℕ) := by
      intro n hn
      rcases hn with ⟨⟨hS, _⟩, hlt⟩
      simp only [Set.mem_Iio] at hlt
      by_cases hn0 : n = 0
      · simp [hn0]
      · right
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩,
          isSumTwoSq_of_not_hasSierpinskiDecomposition (by omega) hS⟩
    have hnum_le : ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ 1 + Nat.sumTwoSqCount (b : ℝ) := by
      have hfin : (insert (0 : ℕ)
          (((Finset.Icc 1 b).filter Nat.IsSumTwoSq : Finset ℕ) : Set ℕ)).Finite :=
        Set.Finite.insert 0 (Finset.finite_toSet _)
      have h1 := Set.ncard_le_ncard hnum_sub hfin
      have h2 : (insert (0 : ℕ)
          (((Finset.Icc 1 b).filter Nat.IsSumTwoSq : Finset ℕ) : Set ℕ)).ncard ≤
          (((Finset.Icc 1 b).filter Nat.IsSumTwoSq : Finset ℕ) : Set ℕ).ncard + 1 :=
        Set.ncard_insert_le _ _
      rw [Set.ncard_coe_finset] at h2
      have hfloor : ⌊(b : ℝ)⌋₊ = b := Nat.floor_natCast b
      rw [Nat.sumTwoSqCount_def, hfloor]
      omega
    have hnum_leR : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤
        1 + C * (b : ℝ) / Real.sqrt (Real.log (b : ℝ)) := by
      calc
        (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ)
            ≤ 1 + (Nat.sumTwoSqCount (b : ℝ) : ℝ) := by exact_mod_cast hnum_le
        _ ≤ 1 + C * (b : ℝ) / Real.sqrt (Real.log (b : ℝ)) := by
            linarith [hLandau (b : ℝ) (by exact_mod_cast hb)]
    unfold Set.partialDensity
    rw [hden]
    calc
      (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
          ≤ (1 + C * (b : ℝ) / Real.sqrt (Real.log (b : ℝ))) / (b : ℝ) :=
            div_le_div_of_nonneg_right hnum_leR hb_pos.le
      _ = 1 / (b : ℝ) + C / Real.sqrt (Real.log (b : ℝ)) := by
            field_simp [hb_pos.ne']
  have ht1 : Tendsto (fun b : ℕ => (1 : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ht2 : Tendsto (fun b : ℕ => C / Real.sqrt (Real.log (b : ℝ))) atTop (𝓝 0) := by
    have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt : Tendsto (fun b : ℕ => Real.sqrt (Real.log (b : ℝ))) atTop atTop :=
      Filter.tendsto_atTop.mpr fun M => by
        filter_upwards [hlog.eventually_ge_atTop ((max M 0) ^ 2)] with b hb
        exact (le_max_left M 0).trans (Real.le_sqrt_of_sq_le hb)
    exact tendsto_const_nhds.div_atTop hsqrt
  have hsum : Tendsto (fun b : ℕ => 1 / (b : ℝ) + C / Real.sqrt (Real.log (b : ℝ)))
      atTop (𝓝 0) := by
    simpa using ht1.add ht2
  exact squeeze_zero'
    (Eventually.of_forall fun b => by unfold Set.partialDensity; positivity)
    (eventually_atTop.mpr ⟨2, hbound⟩)
    hsum

end SierpinskiEgyptianFractionConjecture

#print axioms SierpinskiEgyptianFractionConjecture.sierpinski_counterexamples_hasDensity_zero
