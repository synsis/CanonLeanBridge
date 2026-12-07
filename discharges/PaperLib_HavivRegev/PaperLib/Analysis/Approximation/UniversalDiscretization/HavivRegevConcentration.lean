/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.Approximation.UniversalDiscretization.EmpiricalChaining

/-!
# Concentration and Simultaneous Exceptional-Set Maurey Approximation

Self-contained finite-probability and product-measure concentration primitives used in the proof of
the Bourgain / Haviv–Regev $L_2$-universal discretization theorem
(`PaperLib.MeasureTheory.haviv_regev_orthonormal_l2_discretization`):

1. **Mixed multiplicative-additive Bernstein/Chernoff concentration on `Measure.pi`**
   (`measure_pi_mixed_tail_le`): for a measurable function `0 ≤ X ≤ B` (`B > 0`), `0 < a ≤ 1 / 2`,
   `d > 0`, and `m ≥ 1`, the `m`-sample average deviates from `∫ X dμ` by more than `a * ∫ X dμ + d`
   with probability at most `2 * exp (-m * a * d / B)`.
2. **Finite weighted complex Hoeffding tail** (`finWeighted_complex_tail_le`): for a finite
   probability distribution on complex values `Z` with `‖Z‖ ≤ 2`, the `k`-sample average deviates
   from its mean by more than `b` with probability at most `4 * exp (-k * b ^ 2 / 64)`.
3. **Simultaneous exceptional-set Maurey approximation** (`exists_simultaneous_maurey_word`):
   for any `ℓ₁`-bounded complex linear combination `f = ∑ c_j D_j` (`∑ ‖c_j‖ ≤ 1`), fixed sample
   tuple `ξ : Fin m → Ω`, and accuracy `b > 0`, there exists a `k`-letter atom word whose average
   approximates `f` within `b` outside an exceptional set of both `μ`-measure and empirical
   `ξ`-frequency at most `ρ` whenever `4 * exp (-k * b ^ 2 / 64) ≤ ρ / 2`.

## References

* J. Bourgain, *An improved estimate in the restricted isometry problem*, Lecture Notes in Math.
  **2116** (2014), 65–70 (DOI `10.1007/978-3-319-09477-9_5`).
* I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices*,
  Lecture Notes in Math. **2169** (2017), 163–179 (DOI `10.1007/978-3-319-45282-1_11`).
-/

public section

noncomputable section

open MeasureTheory PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.Analysis.Approximation.UniversalDiscretization

/-! ### 1. Elementary Exponential Bounds -/

section ExponentialBounds

/-- For every `z ≤ 1 / 2`, `Real.exp z ≤ 1 + z + z ^ 2`. -/
lemma exp_le_one_add_add_sq {z : ℝ} (hz : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + z + z ^ 2 := by
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  let g : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 - Real.exp x
  let g' : ℝ → ℝ := fun x ↦ 1 + 2 * x - Real.exp x
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact (h1.add h2).sub (Real.hasDerivAt_exp x)
  have hg'_deriv : ∀ x, HasDerivAt g' (2 - Real.exp x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 1
    exact h1.sub (Real.hasDerivAt_exp x)
  have hg'_mono : MonotoneOn g' (Set.Iic (1 / 2 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
      (fun x _ ↦ (hg'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg'_deriv x).hasDerivWithinAt)
      fun x hx ↦ by linarith [Real.exp_le_exp.mpr (interior_subset hx)]
  suffices 0 ≤ g z by dsimp [g] at this; linarith
  rcases le_or_gt 0 z with hz0 | hz0
  · have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) fun x hx ↦ by
          have hxm := interior_subset hx
          have h0 := hg'_mono (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2)) hxm.2 hxm.1
          simp only [g', mul_zero, add_zero, Real.exp_zero, sub_self] at h0
          exact h0
    simpa [g] using hg_mono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz⟩ hz0
  · have hg_anti : AntitoneOn g (Set.Iic (0 : ℝ)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) fun x hx ↦ by
          have hx0 : x ≤ 0 := interior_subset hx
          have h0 := hg'_mono (hx0.trans (by norm_num)) (by norm_num) hx0
          simp only [g', mul_zero, add_zero, Real.exp_zero, sub_self] at h0
          exact h0
    simpa [g] using hg_anti hz0.le (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hz0.le

/-- Convexity MGF bound on `[-4, 4]`: if `|y| ≤ 4`, then
`Real.exp (t * y) ≤ ((4 + y) / 8) * Real.exp (4 * t) + ((4 - y) / 8) * Real.exp (-4 * t)`. -/
private lemma exp_mul_le_linear_four (t y : ℝ) (hy : |y| ≤ 4) :
    Real.exp (t * y) ≤ ((4 + y) / 8) * Real.exp (4 * t) + ((4 - y) / 8) * Real.exp (-4 * t) := by
  have hlo : -4 ≤ y := (abs_le.mp hy).1
  have hhi : y ≤ 4 := (abs_le.mp hy).2
  have ha : 0 ≤ (4 + y) / 8 := by linarith
  have hb : 0 ≤ (4 - y) / 8 := by linarith
  have hab : (4 + y) / 8 + (4 - y) / 8 = 1 := by ring
  have hcomb : (4 + y) / 8 * (4 * t) + (4 - y) / 8 * (-4 * t) = t * y := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (4 * t)) (Set.mem_univ (-4 * t)) ha hb hab
  simpa only [smul_eq_mul, hcomb] using hconv

end ExponentialBounds

/-! ### 2. Mixed Multiplicative-Additive Concentration on `Measure.pi` -/

section MixedConcentration

private lemma measure_pi_mixed_one_sided_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {p a r : ℝ} (m : ℕ)
    (hY_meas : Measurable Y) (hY_abs : ∀ x, |Y x| ≤ 1)
    (hY_mean : ∫ x, Y x ∂μ = 0) (hY_sq : ∫ x, (Y x) ^ 2 ∂μ ≤ p)
    (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    (Measure.pi fun _ : Fin m ↦ μ)
      {ξ : Fin m → Ω | (m : ℝ) * (a * p + r) < ∑ j : Fin m, Y (ξ j)} ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ) * a * r)) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hY_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simpa using hY_abs x)
  have hY_sq_int : Integrable (fun x ↦ (Y x) ^ 2) μ :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hY_abs x))
  have hexp_int : Integrable (fun x ↦ Real.exp (a * Y x)) μ :=
    Integrable.of_bound ((hY_meas.const_mul a).exp).aestronglyMeasurable (Real.exp 1)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [(le_abs_self (Y x)).trans (hY_abs x)]))
  have hmgf_one : ∫ x, Real.exp (a * Y x) ∂μ ≤ Real.exp (a ^ 2 * p) := by
    have hpt : ∀ x, Real.exp (a * Y x) ≤ (1 + a * Y x) + a ^ 2 * (Y x) ^ 2 := fun x ↦ by
      have haz : a * Y x ≤ 1 / 2 := by nlinarith [(le_abs_self (Y x)).trans (hY_abs x)]
      linarith [exp_le_one_add_add_sq haz, show (a * Y x) ^ 2 = a ^ 2 * (Y x) ^ 2 by ring]
    have h1_int : Integrable (fun x ↦ 1 + a * Y x) μ :=
      (integrable_const (1 : ℝ)).add (hY_int.const_mul a)
    have h2_int : Integrable (fun x ↦ a ^ 2 * (Y x) ^ 2) μ := hY_sq_int.const_mul (a ^ 2)
    calc
      ∫ x, Real.exp (a * Y x) ∂μ
        ≤ ∫ x, (1 + a * Y x) + a ^ 2 * (Y x) ^ 2 ∂μ :=
          integral_mono hexp_int (h1_int.add h2_int) hpt
      _ = (∫ _ : Ω, (1 : ℝ) ∂μ) + a * (∫ x, Y x ∂μ) + a ^ 2 * (∫ x, (Y x) ^ 2 ∂μ) := by
          rw [integral_add h1_int h2_int,
            integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul a),
            integral_const_mul, integral_const_mul]
      _ = 1 + a ^ 2 * (∫ x, (Y x) ^ 2 ∂μ) := by simp [hY_mean, Measure.real]
      _ ≤ 1 + a ^ 2 * p := by gcongr
      _ ≤ Real.exp (a ^ 2 * p) := by linarith [Real.add_one_le_exp (a ^ 2 * p)]
  let F : (Fin m → Ω) → ℝ := fun ξ ↦ Real.exp (a * ∑ j : Fin m, Y (ξ j))
  have hF_prod : F = fun ξ ↦ ∏ j : Fin m, Real.exp (a * Y (ξ j)) := by
    ext ξ; simp only [F, Finset.mul_sum, Real.exp_sum]
  have hF_int : Integrable F (Measure.pi fun _ : Fin m ↦ μ) := by
    rw [hF_prod]; exact Integrable.fintype_prod fun _ ↦ hexp_int
  have hF_integral : ∫ ξ, F ξ ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      Real.exp ((m : ℝ) * (a ^ 2 * p)) := by
    rw [hF_prod]; dsimp only
    rw [integral_fintype_prod_eq_pow (f := fun x ↦ Real.exp (a * Y x)), Fintype.card_fin]
    exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_one m).trans_eq
      (Real.exp_nat_mul _ m).symm
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ
  let S' := {ξ : Fin m → Ω | Real.exp (a * ((m : ℝ) * (a * p + r))) ≤ F ξ}
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ξ ↦ (Real.exp_pos _).le) hF_int
    (Real.exp (a * ((m : ℝ) * (a * p + r))))).trans hF_integral
  have hreal_le : μ_pi.real S' ≤ Real.exp (-(m : ℝ) * a * r) := by
    have hdiv : μ_pi.real S' ≤
        Real.exp ((m : ℝ) * (a ^ 2 * p) - a * ((m : ℝ) * (a * p + r))) := by
      rw [Real.exp_sub]; exact (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    linarith [show (m : ℝ) * (a ^ 2 * p) - a * ((m : ℝ) * (a * p + r)) =
      -(m : ℝ) * a * r by ring]
  calc
    μ_pi {ξ : Fin m → Ω | (m : ℝ) * (a * p + r) < ∑ j : Fin m, Y (ξ j)}
      ≤ μ_pi S' :=
        measure_mono fun ξ hξ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hξ) ha0.le)
    _ = ENNReal.ofReal (μ_pi.real S') := (ENNReal.ofReal_toReal (measure_ne_top μ_pi S')).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * a * r)) := ENNReal.ofReal_le_ofReal hreal_le

/-- **Mixed multiplicative-additive Bernstein/Chernoff concentration on `Measure.pi`**:
if `0 ≤ X x ≤ B` everywhere (`B > 0`), `X` is measurable, `0 < a ≤ 1 / 2`, `d > 0`, and `1 ≤ m`,
then under `m` independent `μ`-samples,
`|(m : ℝ)⁻¹ * ∑ j, X (ξ j) - ∫ x, X x ∂μ| > a * ∫ x, X x ∂μ + d` holds with probability at most
`2 * Real.exp (-(m : ℝ) * a * d / B)`. -/
theorem measure_pi_mixed_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {B a d : ℝ} {m : ℕ}
    (hX_meas : Measurable X) (hX_nn : ∀ x, 0 ≤ X x) (hX_le : ∀ x, X x ≤ B)
    (hB : 0 < B) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (hm : 1 ≤ m) :
    (Measure.pi fun _ : Fin m ↦ μ)
      {ξ : Fin m → Ω |
        a * (∫ x, X x ∂μ) + d < |(m : ℝ)⁻¹ * (∑ j : Fin m, X (ξ j)) - ∫ x, X x ∂μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * a * d / B)) := by
  let W : Ω → ℝ := fun x ↦ X x / B
  have hW_meas : Measurable W := hX_meas.div_const B
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ div_nonneg (hX_nn x) hB.le
  have hW_le : ∀ x, W x ≤ 1 := fun x ↦ (div_le_one hB).mpr (hX_le x)
  have hW_int : Integrable W μ := Integrable.of_bound hW_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hW_nn x)]; exact hW_le x)
  set p : ℝ := ∫ x, W x ∂μ
  have hp_nn : 0 ≤ p := integral_nonneg hW_nn
  have hp_le : p ≤ 1 := by
    calc p = ∫ x, W x ∂μ := rfl
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono hW_int (integrable_const 1) hW_le
      _ = 1 := by simp [Measure.real]
  have hp_eq : p = (∫ x, X x ∂μ) / B := by
    simp only [p, W, integral_div]
  let Y : Ω → ℝ := fun x ↦ W x - p
  have hY_meas : Measurable Y := hW_meas.sub measurable_const
  have hY_abs : ∀ x, |Y x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [hW_nn x, hp_le],
    by linarith [hW_le x, hp_nn]⟩
  have hY_mean : ∫ x, Y x ∂μ = 0 := by
    rw [integral_sub hW_int (integrable_const p)]
    simp [p, Measure.real]
  have hY_sq : ∫ x, (Y x) ^ 2 ∂μ ≤ p := by
    have hW2_int : Integrable (fun x ↦ (W x) ^ 2) μ :=
      Integrable.of_bound (hW_meas.pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [hW_nn x, hW_le x])
    have hY2_int : Integrable (fun x ↦ (Y x) ^ 2) μ :=
      Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_pow, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hY_abs x))
    have hexp : ∀ x, (Y x) ^ 2 = (W x) ^ 2 - 2 * p * W x + p ^ 2 := fun x ↦ by
      dsimp [Y]; ring
    have hW2_le : ∫ x, (W x) ^ 2 ∂μ ≤ p :=
      integral_mono hW2_int hW_int fun x ↦ by nlinarith [hW_nn x, hW_le x]
    have hcalc : ∫ x, (Y x) ^ 2 ∂μ = (∫ x, (W x) ^ 2 ∂μ) - p ^ 2 := by
      have heq : (fun x ↦ (Y x) ^ 2) = fun x ↦ ((W x) ^ 2 - 2 * p * W x) + p ^ 2 := by
        ext x; exact hexp x
      rw [heq, integral_add (f := fun x ↦ (W x) ^ 2 - 2 * p * W x) (g := fun _ ↦ p ^ 2)
          (hW2_int.sub (hW_int.const_mul (2 * p))) (integrable_const (p ^ 2)),
        integral_sub (f := fun x ↦ (W x) ^ 2) (g := fun x ↦ 2 * p * W x)
          hW2_int (hW_int.const_mul (2 * p)), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      change (∫ x, W x ^ 2 ∂μ) - 2 * p * p + p ^ 2 = (∫ x, W x ^ 2 ∂μ) - p ^ 2
      ring
    rw [hcalc]
    nlinarith [sq_nonneg p]
  have hnegY_meas : Measurable (fun x ↦ -Y x) := hY_meas.neg
  have hnegY_abs : ∀ x, |-Y x| ≤ 1 := fun x ↦ by simpa using hY_abs x
  have hnegY_mean : ∫ x, (-Y x) ∂μ = 0 := by rw [integral_neg, hY_mean, neg_zero]
  have hnegY_sq : ∫ x, (-Y x) ^ 2 ∂μ ≤ p := by simpa only [neg_sq] using hY_sq
  have hhi := measure_pi_mixed_one_sided_le μ m hY_meas hY_abs hY_mean hY_sq ha0 ha1 (r := d / B)
  have hlo := measure_pi_mixed_one_sided_le μ m hnegY_meas hnegY_abs hnegY_mean hnegY_sq ha0 ha1
    (r := d / B)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ
  have hsub :
      {ξ : Fin m → Ω |
          a * (∫ x, X x ∂μ) + d < |(m : ℝ)⁻¹ * (∑ j : Fin m, X (ξ j)) - ∫ x, X x ∂μ|} ⊆
        {ξ : Fin m → Ω | (m : ℝ) * (a * p + d / B) < ∑ j : Fin m, Y (ξ j)} ∪
        {ξ : Fin m → Ω | (m : ℝ) * (a * p + d / B) < ∑ j : Fin m, -Y (ξ j)} := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hξ ⊢
    have hsumY : ∑ j : Fin m, Y (ξ j) =
        ((m : ℝ) / B) * ((m : ℝ)⁻¹ * (∑ j : Fin m, X (ξ j)) - ∫ x, X x ∂μ) := by
      simp only [Y, W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, hp_eq]
      field_simp [hm_pos.ne', hB.ne']
    have hnegSum : ∑ j : Fin m, -Y (ξ j) = -(∑ j : Fin m, Y (ξ j)) :=
      Finset.sum_neg_distrib (f := fun j ↦ Y (ξ j))
    have hthr : (m : ℝ) * (a * p + d / B) = ((m : ℝ) / B) * (a * (∫ x, X x ∂μ) + d) := by
      rw [hp_eq]; field_simp [hB.ne']
    have hpos_mB : 0 < (m : ℝ) / B := div_pos hm_pos hB
    rcases lt_abs.mp hξ with h1 | h2
    · left
      rw [hthr, hsumY]
      exact mul_lt_mul_of_pos_left h1 hpos_mB
    · right
      rw [hthr, hnegSum, hsumY, ← mul_neg]
      exact mul_lt_mul_of_pos_left h2 hpos_mB
  have harg : -(m : ℝ) * a * (d / B) = -(m : ℝ) * a * d / B := by ring
  calc
    μ_pi {ξ : Fin m → Ω |
        a * (∫ x, X x ∂μ) + d < |(m : ℝ)⁻¹ * (∑ j : Fin m, X (ξ j)) - ∫ x, X x ∂μ|}
      ≤ μ_pi ({ξ | (m : ℝ) * (a * p + d / B) < ∑ j : Fin m, Y (ξ j)} ∪
          {ξ | (m : ℝ) * (a * p + d / B) < ∑ j : Fin m, -Y (ξ j)}) := measure_mono hsub
    _ ≤ μ_pi {ξ | (m : ℝ) * (a * p + d / B) < ∑ j : Fin m, Y (ξ j)} +
          μ_pi {ξ | (m : ℝ) * (a * p + d / B) < ∑ j : Fin m, -Y (ξ j)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * a * (d / B))) +
          ENNReal.ofReal (Real.exp (-(m : ℝ) * a * (d / B))) := add_le_add hhi hlo
    _ = ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * a * d / B)) := by
        rw [harg, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end MixedConcentration

/-! ### 3. Finite Weighted Complex Hoeffding Tail -/

section FiniteComplexHoeffding

/-- One-sided finite weighted Hoeffding tail for `k` independent draws from a centered real
distribution bounded in `[-4, 4]`. -/
lemma finWeighted_real_tail_le {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (Y : α → ℝ) (hY_abs : ∀ a, |Y a| ≤ 4) (hY_zero : ∑ a : α, w a * Y a = 0)
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    (∑ word : Fin k → α,
        if s < (k : ℝ)⁻¹ * ∑ l : Fin k, Y (word l) then ∏ l : Fin k, w (word l) else 0) ≤
      Real.exp (-(k : ℝ) * s ^ 2 / 32) := by
  let t : ℝ := s / 16
  have ht : 0 ≤ t := by positivity
  have hmgf_one : ∑ a : α, w a * Real.exp (t * Y a) ≤ Real.exp (8 * t ^ 2) := by
    calc
      ∑ a : α, w a * Real.exp (t * Y a)
        ≤ ∑ a : α, w a *
            (((4 + Y a) / 8) * Real.exp (4 * t) + ((4 - Y a) / 8) * Real.exp (-4 * t)) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (exp_mul_le_linear_four t (Y a) (hY_abs a)) (hw_nn a)
      _ = ((∑ a : α, w a) * (1 / 2) + (∑ a : α, w a * Y a) * (1 / 8)) * Real.exp (4 * t) +
            ((∑ a : α, w a) * (1 / 2) - (∑ a : α, w a * Y a) * (1 / 8)) * Real.exp (-4 * t) := by
          have h1 : ∀ a : α,
              w a * (((4 + Y a) / 8) * Real.exp (4 * t) + ((4 - Y a) / 8) * Real.exp (-4 * t)) =
                (w a * (1 / 2) + w a * Y a * (1 / 8)) * Real.exp (4 * t) +
                  (w a * (1 / 2) - w a * Y a * (1 / 8)) * Real.exp (-4 * t) := fun a ↦ by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (Real.exp (4 * t) + Real.exp (-(4 * t))) / 2 := by
          rw [hw_sum, hY_zero, show -(4 * t) = -4 * t by ring]
          ring
      _ ≤ Real.exp ((4 * t) ^ 2 / 2) := cosh_le_exp_sq_div_two (4 * t)
      _ = Real.exp (8 * t ^ 2) := by congr 1; ring
  have hprod_mgf :
      (∑ word : Fin k → α, (∏ l : Fin k, w (word l)) * Real.exp (t * ∑ l : Fin k, Y (word l))) ≤
        Real.exp (8 * (k : ℝ) * t ^ 2) := by
    have hfac :
        (∑ word : Fin k → α, (∏ l : Fin k, w (word l)) * Real.exp (t * ∑ l : Fin k, Y (word l))) =
          (∑ a : α, w a * Real.exp (t * Y a)) ^ k := by
      have h1 :
          (∑ word : Fin k → α,
              (∏ l : Fin k, w (word l)) * Real.exp (t * ∑ l : Fin k, Y (word l))) =
            ∑ word : Fin k → α, ∏ l : Fin k, (w (word l) * Real.exp (t * Y (word l))) := by
        refine Finset.sum_congr rfl fun word _ ↦ ?_
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      rw [h1, ← Fintype.prod_sum (fun (_ : Fin k) (a : α) ↦ w a * Real.exp (t * Y a))]
      simp
    rw [hfac]
    have hnn : 0 ≤ ∑ a : α, w a * Real.exp (t * Y a) :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw_nn a) (Real.exp_pos _).le
    calc
      (∑ a : α, w a * Real.exp (t * Y a)) ^ k
        ≤ (Real.exp (8 * t ^ 2)) ^ k := pow_le_pow_left₀ hnn hmgf_one k
      _ = Real.exp ((k : ℝ) * (8 * t ^ 2)) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (8 * (k : ℝ) * t ^ 2) := by congr 1; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmarkov :
      Real.exp (t * (k : ℝ) * s) *
          (∑ word : Fin k → α,
            if s < (k : ℝ)⁻¹ * ∑ l : Fin k, Y (word l) then ∏ l : Fin k, w (word l) else 0) ≤
        ∑ word : Fin k → α, (∏ l : Fin k, w (word l)) * Real.exp (t * ∑ l : Fin k, Y (word l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun word _ ↦ ?_
    have hwprod : 0 ≤ ∏ l : Fin k, w (word l) := Finset.prod_nonneg fun l _ ↦ hw_nn (word l)
    split_ifs with hcond
    · have hsum_ge : (k : ℝ) * s ≤ ∑ l : Fin k, Y (word l) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hcond) hk_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at this
      have hexp_le : Real.exp (t * (k : ℝ) * s) ≤ Real.exp (t * ∑ l : Fin k, Y (word l)) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_ge ht)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hexp_le hwprod
    · rw [mul_zero]
      exact mul_nonneg hwprod (Real.exp_pos _).le
  have hcomb := hmarkov.trans hprod_mgf
  have hdiv :
      (∑ word : Fin k → α,
          if s < (k : ℝ)⁻¹ * ∑ l : Fin k, Y (word l) then ∏ l : Fin k, w (word l) else 0) ≤
        Real.exp (8 * (k : ℝ) * t ^ 2 - t * (k : ℝ) * s) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hcomb
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have heq : 8 * (k : ℝ) * t ^ 2 - t * (k : ℝ) * s = -(k : ℝ) * s ^ 2 / 32 := by
    dsimp [t]; ring
  linarith

/-- Complex finite weighted Hoeffding tail: if `‖Z a‖ ≤ 2` for all `a : α` and `w` is a probability
distribution on `α`, then the `k`-sample average deviates from its mean `μZ = ∑ a, (w a : ℂ) * Z a`
by more than `b` (`b ≥ 0`) with probability at most `4 * Real.exp (-(k : ℝ) * b ^ 2 / 64)`. -/
theorem finWeighted_complex_tail_le {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (Z : α → ℂ) (hZ : ∀ a, ‖Z a‖ ≤ 2) {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    let μZ : ℂ := ∑ a : α, (w a : ℂ) * Z a
    (∑ word : Fin k → α,
        if b < ‖((k : ℝ)⁻¹ : ℂ) * (∑ l : Fin k, Z (word l)) - μZ‖ then
          ∏ l : Fin k, w (word l)
        else 0) ≤
      4 * Real.exp (-(k : ℝ) * b ^ 2 / 64) := by
  intro μZ
  have hμZ_norm : ‖μZ‖ ≤ 2 := by
    calc
      ‖μZ‖ ≤ ∑ a : α, ‖(w a : ℂ) * Z a‖ := norm_sum_le _ _
      _ = ∑ a : α, w a * ‖Z a‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn a)]
      _ ≤ ∑ a : α, w a * 2 :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hZ a) (hw_nn a)
      _ = 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  let Yr : α → ℝ := fun a ↦ (Z a - μZ).re
  let Yi : α → ℝ := fun a ↦ (Z a - μZ).im
  have hYr_abs : ∀ a, |Yr a| ≤ 4 := fun a ↦ by
    calc |Yr a| ≤ ‖Z a - μZ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Z a‖ + ‖μZ‖ := norm_sub_le _ _
      _ ≤ 4 := by linarith [hZ a, hμZ_norm]
  have hYi_abs : ∀ a, |Yi a| ≤ 4 := fun a ↦ by
    calc |Yi a| ≤ ‖Z a - μZ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Z a‖ + ‖μZ‖ := norm_sub_le _ _
      _ ≤ 4 := by linarith [hZ a, hμZ_norm]
  have hYr_zero : ∑ a : α, w a * Yr a = 0 := by
    have h1 : ∑ a : α, w a * (Z a).re = μZ.re := by
      simp [μZ, Complex.re_sum]
    have h2 : ∑ a : α, w a * Yr a = (∑ a : α, w a * (Z a).re) - (∑ a : α, w a) * μZ.re := by
      simp only [Yr, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h2, h1, hw_sum, one_mul, sub_self]
  have hYi_zero : ∑ a : α, w a * Yi a = 0 := by
    have h1 : ∑ a : α, w a * (Z a).im = μZ.im := by
      simp [μZ, Complex.im_sum]
    have h2 : ∑ a : α, w a * Yi a = (∑ a : α, w a * (Z a).im) - (∑ a : α, w a) * μZ.im := by
      simp only [Yi, Complex.sub_im, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h2, h1, hw_sum, one_mul, sub_self]
  set s : ℝ := b / Real.sqrt 2
  have hs : 0 ≤ s := div_nonneg hb (Real.sqrt_nonneg 2)
  have h1 := finWeighted_real_tail_le w hw_nn hw_sum Yr hYr_abs hYr_zero hk hs
  have h2 := finWeighted_real_tail_le w hw_nn hw_sum (fun a ↦ -Yr a)
    (fun a ↦ by simpa using hYr_abs a)
    (by simp [mul_neg, Finset.sum_neg_distrib, hYr_zero]) hk hs
  have h3 := finWeighted_real_tail_le w hw_nn hw_sum Yi hYi_abs hYi_zero hk hs
  have h4 := finWeighted_real_tail_le w hw_nn hw_sum (fun a ↦ -Yi a)
    (fun a ↦ by simpa using hYi_abs a)
    (by simp [mul_neg, Finset.sum_neg_distrib, hYi_zero]) hk hs
  have hhk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ word : Fin k → α,
      (if b < ‖((k : ℝ)⁻¹ : ℂ) * (∑ l : Fin k, Z (word l)) - μZ‖ then
          ∏ l : Fin k, w (word l) else 0) ≤
        (if s < (k : ℝ)⁻¹ * ∑ l : Fin k, Yr (word l) then ∏ l : Fin k, w (word l) else 0) +
        (if s < (k : ℝ)⁻¹ * ∑ l : Fin k, -Yr (word l) then ∏ l : Fin k, w (word l) else 0) +
        (if s < (k : ℝ)⁻¹ * ∑ l : Fin k, Yi (word l) then ∏ l : Fin k, w (word l) else 0) +
        (if s < (k : ℝ)⁻¹ * ∑ l : Fin k, -Yi (word l) then ∏ l : Fin k, w (word l) else 0) := by
    intro word
    have hwprod : 0 ≤ ∏ l : Fin k, w (word l) := Finset.prod_nonneg fun l _ ↦ hw_nn (word l)
    set z : ℂ := ((k : ℝ)⁻¹ : ℂ) * (∑ l : Fin k, Z (word l)) - μZ
    have hz_re : z.re = (k : ℝ)⁻¹ * ∑ l : Fin k, Yr (word l) := by
      have hcast : (((k : ℝ) : ℂ)⁻¹) = Complex.ofReal ((k : ℝ)⁻¹) := by simp
      have hrew : z.re = (k : ℝ)⁻¹ * (∑ l : Fin k, (Z (word l)).re) - μZ.re := by
        dsimp only [z]
        rw [Complex.sub_re, hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum]
      rw [hrew]
      simp only [Yr, Complex.sub_re, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hhk]
    have hz_im : z.im = (k : ℝ)⁻¹ * ∑ l : Fin k, Yi (word l) := by
      have hcast : (((k : ℝ) : ℂ)⁻¹) = Complex.ofReal ((k : ℝ)⁻¹) := by simp
      have hrew : z.im = (k : ℝ)⁻¹ * (∑ l : Fin k, (Z (word l)).im) - μZ.im := by
        dsimp only [z]
        rw [Complex.sub_im, hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.im_sum]
      rw [hrew]
      simp only [Yi, Complex.sub_im, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hhk]
    have hneg_re : (k : ℝ)⁻¹ * ∑ l : Fin k, -Yr (word l) = -z.re := by
      rw [Finset.sum_neg_distrib, mul_neg, hz_re]
    have hneg_im : (k : ℝ)⁻¹ * ∑ l : Fin k, -Yi (word l) = -z.im := by
      rw [Finset.sum_neg_distrib, mul_neg, hz_im]
    rw [← hz_re, ← hz_im, hneg_re, hneg_im]
    by_cases hcond : b < ‖z‖
    · have hfour : s < z.re ∨ s < -z.re ∨ s < z.im ∨ s < -z.im := by
        by_contra hall
        push Not at hall
        rcases hall with ⟨hre1, hre2, him1, him2⟩
        have hre_sq : z.re ^ 2 ≤ s ^ 2 := by nlinarith
        have him_sq : z.im ^ 2 ≤ s ^ 2 := by nlinarith
        have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hs_sq : 2 * s ^ 2 = b ^ 2 := by
          dsimp [s]
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        have hle : ‖z‖ ^ 2 ≤ b ^ 2 := by linarith
        nlinarith [norm_nonneg z]
      simp only [hcond, ↓reduceIte]
      rcases hfour with h | h | h | h
      · simp only [h, ↓reduceIte]
        have a1 : 0 ≤ if s < -z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a2 : 0 ≤ if s < z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a3 : 0 ≤ if s < -z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        linarith
      · simp only [h, ↓reduceIte]
        have a1 : 0 ≤ if s < z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a2 : 0 ≤ if s < z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a3 : 0 ≤ if s < -z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        linarith
      · simp only [h, ↓reduceIte]
        have a1 : 0 ≤ if s < z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a2 : 0 ≤ if s < -z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a3 : 0 ≤ if s < -z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        linarith
      · simp only [h, ↓reduceIte]
        have a1 : 0 ≤ if s < z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a2 : 0 ≤ if s < -z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        have a3 : 0 ≤ if s < z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
        linarith
    · simp only [hcond, ↓reduceIte]
      have a1 : 0 ≤ if s < z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
      have a2 : 0 ≤ if s < -z.re then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
      have a3 : 0 ≤ if s < z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
      have a4 : 0 ≤ if s < -z.im then ∏ l : Fin k, w (word l) else 0 := by split_ifs <;> linarith
      linarith
  have hsum_le := Finset.sum_le_sum fun word (_ : word ∈ Finset.univ) ↦ hpt word
  simp only [Finset.sum_add_distrib] at hsum_le
  have hs_exp : -(k : ℝ) * s ^ 2 / 32 = -(k : ℝ) * b ^ 2 / 64 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hs_exp] at h1 h2 h3 h4
  linarith

end FiniteComplexHoeffding

/-! ### 4. Labelled Atom Family and Simultaneous Exceptional-Set Maurey Approximation -/

section SimultaneousMaurey

/-- Labelled atom index set `{0} ∪ {±2 D_j, ±2 i D_j : j ∈ I}` of cardinality `4 * |I| + 1`. -/
abbrev AtomIdx (I : Type*) := Option (I × Fin 4)

/-- Evaluation of a labelled dictionary atom at `ω : Ω`. -/
def atomEval {Ω I : Type*} (D : I → Ω → ℂ) : AtomIdx I → Ω → ℂ
  | none, _ => 0
  | some (j, ⟨0, _⟩), ω => (2 : ℂ) * D j ω
  | some (j, ⟨1, _⟩), ω => -(2 : ℂ) * D j ω
  | some (j, ⟨2, _⟩), ω => (2 : ℂ) * Complex.I * D j ω
  | some (j, ⟨3, _⟩), ω => -(2 : ℂ) * Complex.I * D j ω

/-- Empirical average of a `k`-letter atom word `word : Fin k → AtomIdx I`. -/
def wordAvg {Ω I : Type*} (D : I → Ω → ℂ) {k : ℕ}
    (word : Fin k → AtomIdx I) (ω : Ω) : ℂ :=
  ((k : ℝ)⁻¹ : ℂ) * ∑ l : Fin k, atomEval D (word l) ω

lemma card_atomIdx (I : Type*) [Fintype I] :
    Fintype.card (AtomIdx I) = 4 * Fintype.card I + 1 := by
  simp only [AtomIdx, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  ring

lemma measurable_atomEval {Ω I : Type*} [MeasurableSpace Ω] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (a : AtomIdx I) : Measurable (atomEval D a) := by
  rcases a with _ | ⟨j, ⟨r, hr⟩⟩
  · exact measurable_const
  · match r, hr with
    | 0, _ => exact measurable_const.mul (hD_meas j)
    | 1, _ => exact measurable_const.mul (hD_meas j)
    | 2, _ => exact measurable_const.mul (hD_meas j)
    | 3, _ => exact measurable_const.mul (hD_meas j)

lemma measurable_wordAvg {Ω I : Type*} [MeasurableSpace Ω] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) {k : ℕ} (word : Fin k → AtomIdx I) :
    Measurable (wordAvg D word) :=
  measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ measurable_atomEval hD_meas (word l))

lemma norm_atomEval_le_two {Ω I : Type*} {D : I → Ω → ℂ}
    (hD_ub : IsUniformlyBoundedSystem D) (a : AtomIdx I) (ω : Ω) :
    ‖atomEval D a ω‖ ≤ 2 := by
  rcases a with _ | ⟨j, ⟨r, hr⟩⟩
  · simp [atomEval]
  · match r, hr with
    | 0, _ =>
      simpa [atomEval, norm_mul] using
        mul_le_mul_of_nonneg_left (hD_ub j ω) (by norm_num : (0 : ℝ) ≤ 2)
    | 1, _ =>
      simpa [atomEval, norm_mul, norm_neg] using
        mul_le_mul_of_nonneg_left (hD_ub j ω) (by norm_num : (0 : ℝ) ≤ 2)
    | 2, _ =>
      simpa [atomEval, norm_mul, Complex.norm_I] using
        mul_le_mul_of_nonneg_left (hD_ub j ω) (by norm_num : (0 : ℝ) ≤ 2)
    | 3, _ =>
      simpa [atomEval, norm_mul, norm_neg, Complex.norm_I] using
        mul_le_mul_of_nonneg_left (hD_ub j ω) (by norm_num : (0 : ℝ) ≤ 2)

lemma norm_wordAvg_le_two {Ω I : Type*} {D : I → Ω → ℂ}
    (hD_ub : IsUniformlyBoundedSystem D) {k : ℕ} (hk : 1 ≤ k)
    (word : Fin k → AtomIdx I) (ω : Ω) : ‖wordAvg D word ω‖ ≤ 2 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  unfold wordAvg
  have hcast : (((k : ℝ) : ℂ)⁻¹) = Complex.ofReal ((k : ℝ)⁻¹) := by simp
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le)]
  calc
    (k : ℝ)⁻¹ * ‖∑ l : Fin k, atomEval D (word l) ω‖
      ≤ (k : ℝ)⁻¹ * ∑ l : Fin k, ‖atomEval D (word l) ω‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk0.le)
    _ ≤ (k : ℝ)⁻¹ * ∑ _l : Fin k, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ norm_atomEval_le_two hD_ub (word l) ω)
          (inv_nonneg.mpr hk0.le)
    _ = 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk0.ne']

/-- Probability weights on `AtomIdx I` whose expectation equals `∑ j, c j * D j ω` whenever
`∑ j, ‖c j‖ ≤ 1`. -/
private def atomWeights {I : Type*} [Fintype I] (c : I → ℂ) : AtomIdx I → ℝ
  | some (j, ⟨0, _⟩) => max (c j).re 0 / 2
  | some (j, ⟨1, _⟩) => max (-(c j).re) 0 / 2
  | some (j, ⟨2, _⟩) => max (c j).im 0 / 2
  | some (j, ⟨3, _⟩) => max (-(c j).im) 0 / 2
  | none => 1 - ∑ j : I, (|(c j).re| + |(c j).im|) / 2

private lemma atomWeights_nonneg {I : Type*} [Fintype I] {c : I → ℂ}
    (hc : ∑ j : I, ‖c j‖ ≤ 1) (a : AtomIdx I) : 0 ≤ atomWeights c a := by
  rcases a with _ | ⟨j, ⟨r, hr⟩⟩
  · dsimp [atomWeights]
    have hle : ∑ j : I, (|(c j).re| + |(c j).im|) / 2 ≤ ∑ j : I, ‖c j‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      linarith [Complex.abs_re_le_norm (c j), Complex.abs_im_le_norm (c j)]
    linarith
  · match r, hr with
    | 0, _ => dsimp [atomWeights]; positivity
    | 1, _ => dsimp [atomWeights]; positivity
    | 2, _ => dsimp [atomWeights]; positivity
    | 3, _ => dsimp [atomWeights]; positivity

private lemma sum_atomWeights {I : Type*} [Fintype I] (c : I → ℂ) :
    ∑ a : AtomIdx I, atomWeights c a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hinner : ∀ j : I,
      ∑ r : Fin 4, atomWeights c (some (j, r)) = (|(c j).re| + |(c j).im|) / 2 := fun j ↦ by
    rw [Fin.sum_univ_four]
    simp only [atomWeights]
    have hre : max (c j).re 0 + max (-(c j).re) 0 = |(c j).re| := by
      rcases le_or_gt 0 (c j).re with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith)]; ring
    have him : max (c j).im 0 + max (-(c j).im) 0 = |(c j).im| := by
      rcases le_or_gt 0 (c j).im with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith)]; ring
    linarith
  simp_rw [hinner]
  dsimp [atomWeights]
  ring

private lemma sum_atomWeights_mul_atomEval {Ω I : Type*} [Fintype I]
    (D : I → Ω → ℂ) (c : I → ℂ) (ω : Ω) :
    ∑ a : AtomIdx I, (atomWeights c a : ℂ) * atomEval D a ω = ∑ j : I, c j * D j ω := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [atomEval, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_four]
  have hre : max (c j).re 0 - max (-(c j).re) 0 = (c j).re := by
    rcases le_or_gt 0 (c j).re with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
  have him : max (c j).im 0 - max (-(c j).im) 0 = (c j).im := by
    rcases le_or_gt 0 (c j).im with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
  have hc : c j = ((c j).re : ℂ) + ((c j).im : ℂ) * Complex.I := (Complex.re_add_im (c j)).symm
  conv_rhs => rw [hc, ← hre, ← him]
  simp only [atomWeights]
  push_cast
  ring

/-- **Simultaneous exceptional-set Maurey approximation**: given a measurable uniformly bounded
system `D`, coefficients `c` with `∑ ‖c j‖ ≤ 1`, a fixed sample tuple `ξ : Fin m → Ω` (`1 ≤ m`),
and parameters `k ≥ 1`, `b ≥ 0`, `ρ > 0` satisfying `4 * exp (-k * b^2 / 64) ≤ ρ / 2`, there exists
a `k`-letter atom word whose average approximates `f ω = ∑ j, c j * D j ω` within `b` outside a
measurable exceptional set `E` having both `μ.real E ≤ ρ` and empirical `ξ`-frequency at most `ρ`.
-/
theorem exists_simultaneous_maurey_word {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype I] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (hD_ub : IsUniformlyBoundedSystem D)
    {c : I → ℂ} (hc : ∑ j : I, ‖c j‖ ≤ 1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (ξ : Fin m → Ω)
    {b ρ : ℝ} (hb : 0 ≤ b)
    (htail : 4 * Real.exp (-(k : ℝ) * b ^ 2 / 64) ≤ ρ / 2) :
    let f : Ω → ℂ := fun ω ↦ ∑ j : I, c j * D j ω
    ∃ word : Fin k → AtomIdx I,
      let E : Set Ω := {ω | b < ‖wordAvg D word ω - f ω‖}
      μ.real E ≤ ρ ∧ (m : ℝ)⁻¹ * (∑ r : Fin m, if ξ r ∈ E then (1 : ℝ) else 0) ≤ ρ := by
  intro f
  let w : AtomIdx I → ℝ := atomWeights c
  have hw_nn : ∀ a, 0 ≤ w a := atomWeights_nonneg hc
  have hw_sum : ∑ a : AtomIdx I, w a = 1 := sum_atomWeights c
  have hprod_sum : ∑ word : Fin k → AtomIdx I, ∏ l : Fin k, w (word l) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (a : AtomIdx I) ↦ w a)]
    simp [hw_sum]
  have hprod_nn : ∀ word : Fin k → AtomIdx I, 0 ≤ ∏ l : Fin k, w (word l) :=
    fun word ↦ Finset.prod_nonneg fun l _ ↦ hw_nn (word l)
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hD_meas j)
  let E_of : (Fin k → AtomIdx I) → Set Ω := fun word ↦ {ω | b < ‖wordAvg D word ω - f ω‖}
  have hE_meas : ∀ word, MeasurableSet (E_of word) := fun word ↦
    measurableSet_lt measurable_const (((measurable_wordAvg hD_meas word).sub hf_meas).norm)
  have hpt_tail : ∀ ω : Ω,
      (∑ word : Fin k → AtomIdx I,
          (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) ≤ ρ / 2 := by
    intro ω
    have hrew :
        (∑ word : Fin k → AtomIdx I,
            (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) =
          ∑ word : Fin k → AtomIdx I,
            if b < ‖((k : ℝ)⁻¹ : ℂ) * (∑ l : Fin k, atomEval D (word l) ω) -
                (∑ a : AtomIdx I, (w a : ℂ) * atomEval D a ω)‖ then
              ∏ l : Fin k, w (word l)
            else 0 := by
      refine Finset.sum_congr rfl fun word _ ↦ ?_
      have hmean : (∑ a : AtomIdx I, (w a : ℂ) * atomEval D a ω) = f ω :=
        sum_atomWeights_mul_atomEval D c ω
      rw [hmean]
      by_cases hmem : ω ∈ E_of word
      · simp [E_of, wordAvg] at hmem ⊢
        simp [hmem]
      · simp [E_of, wordAvg] at hmem ⊢
        simp [hmem]
    rw [hrew]
    exact (finWeighted_complex_tail_le w hw_nn hw_sum (fun a ↦ atomEval D a ω)
      (fun a ↦ norm_atomEval_le_two hD_ub a ω) hk hb).trans htail
  have hμ_avg :
      (∑ word : Fin k → AtomIdx I, (∏ l : Fin k, w (word l)) * μ.real (E_of word)) ≤ ρ / 2 := by
    have hint_word : ∀ word : Fin k → AtomIdx I,
        Integrable (fun ω ↦ (∏ l : Fin k, w (word l)) *
          (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun word ↦
      (integrable_const (1 : ℝ)).indicator (hE_meas word) |>.const_mul _
    have hint_sum : ∀ (S : Finset (Fin k → AtomIdx I)),
        Integrable (fun ω ↦ ∑ word ∈ S, (∏ l : Fin k, w (word l)) *
          (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
        ∫ ω, (∑ word ∈ S, (∏ l : Fin k, w (word l)) *
          (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
        ∑ word ∈ S, ∫ ω, (∏ l : Fin k, w (word l)) *
          (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        have hfun : (fun ω ↦ ∑ word ∈ insert a s, (∏ l : Fin k, w (word l)) *
              (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) =
            (fun ω ↦ (∏ l : Fin k, w (a l)) * (E_of a).indicator (fun _ ↦ (1 : ℝ)) ω +
              ∑ word ∈ s, (∏ l : Fin k, w (word l)) *
                (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω) := by
          ext ω; exact Finset.sum_insert has
        rw [hfun, Finset.sum_insert has]
        exact ⟨(hint_word a).add ih.1, by rw [integral_add (hint_word a) ih.1, ih.2]⟩
    calc
      ∑ word : Fin k → AtomIdx I, (∏ l : Fin k, w (word l)) * μ.real (E_of word)
        = ∑ word : Fin k → AtomIdx I,
            ∫ ω, (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          refine Finset.sum_congr rfl fun word _ ↦ ?_
          rw [integral_const_mul, integral_indicator (hE_meas word)]
          simp [Measure.real]
      _ = ∫ ω, ∑ word : Fin k → AtomIdx I,
            (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
          (hint_sum Finset.univ).2.symm
      _ ≤ ∫ _ : Ω, (ρ / 2 : ℝ) ∂μ :=
          integral_mono (hint_sum Finset.univ).1 (integrable_const _) hpt_tail
      _ = ρ / 2 := by simp [Measure.real]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hξ_avg :
      (∑ word : Fin k → AtomIdx I,
          (∏ l : Fin k, w (word l)) *
            ((m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0)) ≤ ρ / 2 := by
    have hswap :
        (∑ word : Fin k → AtomIdx I,
            (∏ l : Fin k, w (word l)) *
              ((m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0)) =
          (m : ℝ)⁻¹ * ∑ r : Fin m,
            ∑ word : Fin k → AtomIdx I,
              (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) (ξ r) := by
      have h1 : ∀ word : Fin k → AtomIdx I,
          (∏ l : Fin k, w (word l)) *
              ((m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0) =
            (m : ℝ)⁻¹ * ∑ r : Fin m,
              (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) (ξ r) := by
        intro word
        rw [← mul_assoc, mul_comm (∏ l : Fin k, w (word l)) (m : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        rfl
      calc
        (∑ word : Fin k → AtomIdx I,
            (∏ l : Fin k, w (word l)) *
              ((m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0))
          = ∑ word : Fin k → AtomIdx I,
              (m : ℝ)⁻¹ * ∑ r : Fin m,
                (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) (ξ r) :=
            Finset.sum_congr rfl fun word _ ↦ h1 word
        _ = (m : ℝ)⁻¹ * ∑ word : Fin k → AtomIdx I, ∑ r : Fin m,
              (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) (ξ r) :=
            (Finset.mul_sum _ _ _).symm
        _ = (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ word : Fin k → AtomIdx I,
              (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) (ξ r) := by
            rw [Finset.sum_comm]
    rw [hswap]
    calc
      (m : ℝ)⁻¹ * ∑ r : Fin m,
          ∑ word : Fin k → AtomIdx I,
            (∏ l : Fin k, w (word l)) * (E_of word).indicator (fun _ ↦ (1 : ℝ)) (ξ r)
        ≤ (m : ℝ)⁻¹ * ∑ _r : Fin m, (ρ / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpt_tail (ξ r))
            (inv_nonneg.mpr hm_pos.le)
      _ = ρ / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have htot :
      (∑ word : Fin k → AtomIdx I,
          (∏ l : Fin k, w (word l)) *
            (μ.real (E_of word) +
              (m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0)) ≤ ρ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hex : ∃ word : Fin k → AtomIdx I,
      μ.real (E_of word) +
        (m : ℝ)⁻¹ * (∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0) ≤ ρ := by
    by_contra hall
    push Not at hall
    have hgt : ρ < ∑ word : Fin k → AtomIdx I,
        (∏ l : Fin k, w (word l)) *
          (μ.real (E_of word) +
            (m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0) := by
      have hex_pos : ∃ word : Fin k → AtomIdx I, 0 < ∏ l : Fin k, w (word l) := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ word : Fin k → AtomIdx I, ∏ l : Fin k, w (word l) = 0 :=
          Finset.sum_eq_zero fun word _ ↦ le_antisymm (h0 word) (hprod_nn word)
        linarith
      calc
        ρ = ∑ word : Fin k → AtomIdx I, (∏ l : Fin k, w (word l)) * ρ := by
            rw [← Finset.sum_mul, hprod_sum, one_mul]
        _ < ∑ word : Fin k → AtomIdx I,
              (∏ l : Fin k, w (word l)) *
                (μ.real (E_of word) +
                  (m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0) := by
            refine Finset.sum_lt_sum
              (fun word _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hall word)) (hprod_nn word)) ?_
            rcases hex_pos with ⟨word₀, hpos₀⟩
            exact ⟨word₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall word₀) hpos₀⟩
    linarith
  rcases hex with ⟨word, hword⟩
  have h1_nn : 0 ≤ μ.real (E_of word) := ENNReal.toReal_nonneg
  have h2_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of word then (1 : ℝ) else 0 :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  exact ⟨word, by linarith, by linarith⟩

end SimultaneousMaurey

end PaperLib.Analysis.Approximation.UniversalDiscretization
