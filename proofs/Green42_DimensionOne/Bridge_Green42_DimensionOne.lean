import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Verified Pure-Mathlib Proof for `FormalConjectures/GreensOpenProblems/42.lean` (`green_42.variants.dimension_one`)

Proves the verbatim `FormalConjectures` theorem
`Green42.green_42.variants.dimension_one` (`@[category research solved, AMS 51 52]`, unlinked `sorry`,
0 open PRs — Cohn–Elkies 2003, dimension 1):

> `CohnElkiesOptimal 1 (1 / 2)`, i.e. there exists a Cohn–Elkies admissible radial function
> `f : ℝ^1 → ℝ` with `f(x) ≤ 0` for `‖x‖ ≥ 2`, `fHat f t ≥ 0` for all `t`, `fHat f 0 > 0`,
> `f 0 > 0`, and `f 0 / fHat f 0 = 1 / 2`.

Proof architecture (100% pure Mathlib, zero `sorry`):
- Take the tent function `f(x) = max 0 (1 - ‖x‖ / 2)` on `ℝ^1 = EuclideanSpace ℝ (Fin 1)`.
- Transport `𝓕` from `ℝ^1` to `ℝ` via the linear isometry equivalence `A : ℝ ≃ₗᵢ[ℝ] ℝ^1`
  (`Real.fourier_comp_linearIsometry`).
- Compute `fHat f t = ∫ x in (-2)..2, (1 - |x| / 2) * cos (2 π x t 0)` explicitly via the
  fundamental theorem of calculus with antiderivative
  `F(x) = (1 - x / 2) * sin (ω x) / ω - cos (ω x) / (2 ω²)`, obtaining
  `fHat f t = 2` if `t 0 = 0`, and `fHat f t = 2 * (sin (2 π t 0) / (2 π t 0))²` if `t 0 ≠ 0`.
- Verify admissibility with `C = 9, δ = 1`, radial symmetry, support `‖x‖ ≤ 2`, nonnegativity of
  `fHat f`, and `f 0 / fHat f 0 = 1 / 2`.
-/

open Real Complex MeasureTheory

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open scoped EuclideanGeometry FourierTransform

namespace Green42

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasureSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- Verbatim from `FormalConjectures/GreensOpenProblems/42.lean`. -/
noncomputable def fHat (f : V → ℝ) (t : V) : ℝ :=
  (𝓕 (fun x ↦ (f x : ℂ)) t).re

/-- Verbatim from `FormalConjectures/GreensOpenProblems/42.lean`. -/
def CohnElkiesAdmissible (f : V → ℝ) : Prop :=
  Continuous f ∧ ∃ C > 0, ∃ δ > 0,
    (∀ x : V, |f x| ≤ C / (1 + ‖x‖) ^ ((Module.finrank ℝ V : ℝ) + δ)) ∧
    (∀ t : V, |fHat f t| ≤ C / (1 + ‖t‖) ^ ((Module.finrank ℝ V : ℝ) + δ))

/-- Verbatim from `FormalConjectures/GreensOpenProblems/42.lean`. -/
def SatisfiesCohnElkiesScheme (f : V → ℝ) : Prop :=
  CohnElkiesAdmissible f ∧
  (∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) ∧
  (∀ x : V, 2 ≤ ‖x‖ → f x ≤ 0) ∧
  (∀ t : V, 0 ≤ fHat f t) ∧
  (0 < fHat f 0) ∧
  (0 < f 0)

/-- Verbatim from `FormalConjectures/GreensOpenProblems/42.lean`. -/
def CohnElkiesOptimal (d : ℕ) (bound : ℝ) : Prop :=
  ∃ f : ℝ^d → ℝ,
    SatisfiesCohnElkiesScheme f ∧
    f 0 / fHat f 0 = bound

section Helpers

/-- Linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] ℝ^1`. -/
private noncomputable def realToR1 : ℝ ≃ₗᵢ[ℝ] ℝ^1 :=
  { toFun := fun x => WithLp.toLp 2 (fun _ : Fin 1 => x)
    invFun := fun v => v 0
    left_inv := fun _ => rfl
    right_inv := fun v => by
      ext i
      fin_cases i
      rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun x => by
      rw [PiLp.norm_eq_of_L2]
      simp [Real.sqrt_sq_eq_abs]
      rfl }

private lemma norm_r1 (x : ℝ^1) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

/-- Explicit 1D tent function on `ℝ`: `g(x) = max 0 (1 - |x| / 2)`. -/
private noncomputable def tent1D (x : ℝ) : ℝ := max 0 (1 - |x| / 2)

/-- Explicit 1D tent function on `ℝ^1`: `f(x) = max 0 (1 - ‖x‖ / 2)`. -/
private noncomputable def tentR1 (x : ℝ^1) : ℝ := max 0 (1 - ‖x‖ / 2)

private lemma tentR1_comp : tentR1 ∘ realToR1 = tent1D := by
  ext x
  simp [tentR1, tent1D, realToR1, norm_r1]
  rfl

/-- Exact evaluation of `∫ x in (0 : ℝ)..2, (1 - x / 2) * cos (ω * x)`. -/
private lemma integral_tent_cos_half (ω : ℝ) :
    ∫ x in (0 : ℝ)..2, (1 - x / 2) * Real.cos (ω * x) =
      if ω = 0 then 1 else (Real.sin ω / ω) ^ 2 := by
  split_ifs with hω
  · subst hω
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun t : ℝ => t - t ^ 2 / 4) (1 - x / 2) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (x / 2) x := by
        have := (hasDerivAt_pow 2 x).div_const (4 : ℝ)
        convert this using 1
        ring
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => 1 - t / 2).intervalIntegrable _ _)]
    norm_num
  · let F : ℝ → ℝ := fun x =>
      (1 - x / 2) * Real.sin (ω * x) / ω - Real.cos (ω * x) / (2 * ω ^ 2)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt F ((1 - x / 2) * Real.cos (ω * x)) x := fun x _ => by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t / 2) (-1 / 2) x := by
        have := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).div_const (2 : ℝ))
        convert this using 1
        norm_num
      have hωx : HasDerivAt (fun t : ℝ => ω * t) ω x := by
        simpa using (hasDerivAt_id' x).const_mul ω
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
        (Real.hasDerivAt_sin (ω * x)).comp x hωx
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
        (Real.hasDerivAt_cos (ω * x)).comp x hωx
      have h1 : HasDerivAt (fun t : ℝ => (1 - t / 2) * Real.sin (ω * t) / ω)
          (((-1 / 2) * Real.sin (ω * x) + (1 - x / 2) * (Real.cos (ω * x) * ω)) / ω) x :=
        (hlin.mul hsin).div_const ω
      have h2 : HasDerivAt (fun t : ℝ => Real.cos (ω * t) / (2 * ω ^ 2))
          ((-Real.sin (ω * x) * ω) / (2 * ω ^ 2)) x :=
        hcos.div_const (2 * ω ^ 2)
      convert h1.sub h2 using 1
      field_simp [hω]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => (1 - t / 2) * Real.cos (ω * t)).intervalIntegrable _ _)]
    dsimp only [F]
    have hcos2 : Real.cos (ω * 2) = 1 - 2 * Real.sin ω ^ 2 := by
      rw [mul_comm, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq ω]
    rw [mul_zero, Real.sin_zero, Real.cos_zero, hcos2]
    field_simp [hω]
    ring

/-- Exact Fourier transform `fHat tentR1 t`. -/
private lemma fHat_tentR1 (t : ℝ^1) :
    fHat tentR1 t =
      if t 0 = 0 then 2 else 2 * (Real.sin (2 * π * t 0) / (2 * π * t 0)) ^ 2 := by
  unfold fHat
  have hcomp : 𝓕 (fun x : ℝ^1 => (tentR1 x : ℂ)) t =
      𝓕 (fun x : ℝ => (tent1D x : ℂ)) (t 0) := by
    have h := Real.fourier_comp_linearIsometry realToR1 (fun x : ℝ^1 => (tentR1 x : ℂ)) (t 0)
    have h1 : ((fun x : ℝ^1 => (tentR1 x : ℂ)) ∘ realToR1) = fun x : ℝ => (tent1D x : ℂ) := by
      ext x
      simp [← congrFun tentR1_comp x]
    have h2 : realToR1 (t 0) = t := realToR1.apply_symm_apply t
    rw [h1, h2] at h
    exact h.symm
  rw [hcomp, Real.fourier_real_eq]
  have hint_full : Integrable (fun x : ℝ =>
      Real.fourierChar (-(x * t 0)) • (tent1D x : ℂ)) volume := by
    have hsupp : HasCompactSupport (fun x : ℝ =>
        Real.fourierChar (-(x * t 0)) • (tent1D x : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (-2) 2) ?_
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have h0 : tent1D x = 0 := by
        dsimp only [tent1D]
        have habs : 2 ≤ |x| := by
          rcases hnot with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [max_eq_left (by linarith)]
      exact hx (by simp [h0])
    refine Continuous.integrable_of_hasCompactSupport ?_ hsupp
    have hc1 : Continuous (fun x : ℝ => (Real.fourierChar (-(x * t 0)) : ℂ)) := by
      have : (fun x : ℝ => (Real.fourierChar (-(x * t 0)) : ℂ)) =
          fun x : ℝ => Complex.exp (-(2 * ↑π * Complex.I * ((x * t 0 : ℝ) : ℂ))) := by
        ext x
        rw [Real.fourierChar_apply]
        congr 1
        push_cast
        ring
      rw [this]
      fun_prop
    have hc2 : Continuous (fun x : ℝ => (tent1D x : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold tent1D; fun_prop)
    have hfun_eq : (fun x : ℝ => Real.fourierChar (-(x * t 0)) • (tent1D x : ℂ)) =
        (fun x : ℝ => (Real.fourierChar (-(x * t 0)) : ℂ)) * (fun x : ℝ => (tent1D x : ℂ)) := by
      ext x; simp [Circle.smul_def]
    rw [hfun_eq]
    exact hc1.mul hc2
  have hre : (∫ x : ℝ, Real.fourierChar (-(x * t 0)) • (tent1D x : ℂ)).re =
      ∫ x : ℝ, (Real.fourierChar (-(x * t 0)) • (tent1D x : ℂ)).re :=
    (Complex.reCLM.integral_comp_comm hint_full).symm
  rw [hre]
  have hpt : ∀ x : ℝ, (Real.fourierChar (-(x * t 0)) • (tent1D x : ℂ)).re =
      tent1D x * Real.cos (2 * π * t 0 * x) := by
    intro x
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      show 2 * π * -(x * t 0) = -(2 * π * t 0 * x) by ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.cos_neg, mul_comm]
  simp_rw [hpt]
  -- Reduce integral over `ℝ` to `Set.Icc (-2) 2`.
  have hzero_out : ∀ x ∉ Set.Icc (-2 : ℝ) 2, tent1D x * Real.cos (2 * π * t 0 * x) = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    have h0 : tent1D x = 0 := by
      dsimp only [tent1D]
      have habs : 2 ≤ |x| := by
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [max_eq_left (by linarith)]
    simp [h0]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  -- Split `(-2)..2` into `(-2)..0` and `0..2`, using evenness.
  set ω : ℝ := 2 * π * t 0
  have hcont_g : Continuous (fun x : ℝ => tent1D x * Real.cos (ω * x)) := by
    dsimp only [tent1D]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := (0 : ℝ)) (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)]
  have hneg_part : ∫ x in (-2 : ℝ)..0, tent1D x * Real.cos (ω * x) =
      ∫ x in (0 : ℝ)..2, tent1D x * Real.cos (ω * x) := by
    have hsub := intervalIntegral.integral_comp_neg (f := fun x => tent1D x * Real.cos (ω * x))
      (a := (0 : ℝ)) (b := 2)
    have heven : (fun x : ℝ => tent1D (-x) * Real.cos (ω * (-x))) =
        fun x : ℝ => tent1D x * Real.cos (ω * x) := by
      ext x
      simp [tent1D, abs_neg, mul_neg, Real.cos_neg]
    rw [heven, neg_zero] at hsub
    exact hsub.symm
  rw [hneg_part]
  have hpos_part : ∫ x in (0 : ℝ)..2, tent1D x * Real.cos (ω * x) =
      ∫ x in (0 : ℝ)..2, (1 - x / 2) * Real.cos (ω * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    dsimp only [tent1D]
    rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
  rw [hpos_part, integral_tent_cos_half ω]
  by_cases ht0 : t 0 = 0
  · have hω0 : ω = 0 := by simp [ω, ht0]
    simp [ht0, hω0]
    norm_num
  · have hω0 : ω ≠ 0 := by
      dsimp only [ω]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht0
    simp [ht0, hω0, two_mul]

end Helpers

/-- Verbatim statement of `Green42.green_42.variants.dimension_one` from
`FormalConjectures/GreensOpenProblems/42.lean`. -/
theorem green_42.variants.dimension_one :
    CohnElkiesOptimal 1 (1 / 2) := by
  refine ⟨tentR1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- CohnElkiesAdmissible tentR1
    refine ⟨by unfold tentR1; fun_prop, 9, by norm_num, 1, by norm_num, ?_, ?_⟩
    · -- Spatial decay: `|tentR1 x| ≤ 9 / (1 + ‖x‖) ^ 2`
      intro x
      have hfin : (Module.finrank ℝ (ℝ^1) : ℝ) + 1 = 2 := by
        simp
        norm_num
      rw [hfin, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hden_pos : 0 < (1 + ‖x‖) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      by_cases hx : 2 ≤ ‖x‖
      · have h0 : tentR1 x = 0 := by dsimp only [tentR1]; rw [max_eq_left (by linarith)]
        rw [h0, abs_zero, zero_mul]
        norm_num
      · push Not at hx
        have hnn : 0 ≤ tentR1 x := le_max_left _ _
        have hle1 : tentR1 x ≤ 1 := by
          dsimp only [tentR1]
          exact max_le zero_le_one (by linarith [norm_nonneg x])
        rw [abs_of_nonneg hnn]
        have h1 : (1 + ‖x‖) ^ 2 ≤ 9 := by nlinarith [norm_nonneg x]
        nlinarith
    · -- Frequency decay: `|fHat tentR1 t| ≤ 9 / (1 + ‖t‖) ^ 2`
      intro t
      have hfin : (Module.finrank ℝ (ℝ^1) : ℝ) + 1 = 2 := by
        simp
        norm_num
      rw [hfin, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_r1, fHat_tentR1]
      have hden_pos : 0 < (1 + |t 0|) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      split_ifs with ht0
      · rw [ht0, abs_zero]
        norm_num
      · have hval_nn : 0 ≤ 2 * (Real.sin (2 * π * t 0) / (2 * π * t 0)) ^ 2 := by positivity
        rw [abs_of_nonneg hval_nn]
        by_cases hsmall : |t 0| ≤ 1
        · have hsinc : |Real.sin (2 * π * t 0) / (2 * π * t 0)| ≤ 1 := by
            rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht0))]
            exact Real.abs_sin_le_abs
          have hsq_le : (Real.sin (2 * π * t 0) / (2 * π * t 0)) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg (Real.sin (2 * π * t 0) / (2 * π * t 0))]
          have hden_le : (1 + |t 0|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg (t 0)]
          nlinarith
        · push Not at hsmall
          have hsin_le : Real.sin (2 * π * t 0) ^ 2 ≤ 1 := by
            have := Real.abs_sin_le_one (2 * π * t 0)
            rw [← sq_abs]
            nlinarith [abs_nonneg (Real.sin (2 * π * t 0))]
          have hpi2 : (1 : ℝ) ≤ 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
          have hpos_t : 0 < |t 0| := by linarith
          have hsq_t : (2 * π * t 0) ^ 2 = 4 * π ^ 2 * |t 0| ^ 2 := by
            rw [sq_abs]; ring
          have hbound : 2 * (Real.sin (2 * π * t 0) / (2 * π * t 0)) ^ 2 ≤ 1 / |t 0| ^ 2 := by
            rw [div_pow, hsq_t]
            have h1 : 2 * (Real.sin (2 * π * t 0) ^ 2 / (4 * π ^ 2 * |t 0| ^ 2)) ≤
                2 * (1 / (4 * π ^ 2 * |t 0| ^ 2)) := by gcongr
            have h2 : 2 * (1 / (4 * π ^ 2 * |t 0| ^ 2)) ≤ 1 / |t 0| ^ 2 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact le_trans h1 h2
          have hden_le : (1 + |t 0|) ^ 2 ≤ 4 * |t 0| ^ 2 := by nlinarith
          have hmul : (1 / |t 0| ^ 2) * (4 * |t 0| ^ 2) = 4 := by
            field_simp [hpos_t.ne']
          nlinarith
  · -- Radial symmetry
    intro x y hxy
    simp [tentR1, hxy]
  · -- Support `‖x‖ ≥ 2 → tentR1 x ≤ 0`
    intro x hx
    dsimp only [tentR1]
    exact max_le le_rfl (by linarith)
  · -- Frequency positivity
    intro t
    rw [fHat_tentR1]
    split_ifs
    · norm_num
    · positivity
  · -- `0 < fHat tentR1 0`
    rw [fHat_tentR1]
    simp
  · -- `0 < tentR1 0`
    simp [tentR1]
  · -- `tentR1 0 / fHat tentR1 0 = 1 / 2`
    rw [fHat_tentR1]
    simp [tentR1]

end Green42

#print axioms Green42.green_42.variants.dimension_one
