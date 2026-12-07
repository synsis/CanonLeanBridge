import TauCeti.NumberTheory.Transcendental.Lindemann.Corollaries
import PaperLib.NumberTheory.SiegelShidlovsky.Transcendence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bridge: TauCeti (`Lindemann`) + PaperLib (`SiegelShidlovsky`) -> FormalConjectures/Wikipedia/Transcendental

This file reproduces verbatim the definition `gompertzConstant` (from
`FormalConjecturesForMathlib/Data/Real/Constants.lean`) and two unlinked `research solved`
theorem statements from `FormalConjectures/Wikipedia/Transcendental.lean` (zero open PRs touching
either theorem!):
1. `Transcendental.transcendental_gamma_one_div_two` (`@[category research solved, AMS 33]`) —
   $\Gamma(1/2) = \sqrt{\pi}$ is transcendental over $\mathbb{Q}$.
2. `Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant`
   (`@[category research solved, AMS 11 33]`) — **Rivoal's Theorem (2012)**: at least one of the
   Euler–Mascheroni constant $\gamma$ and the Gompertz constant $\delta$ is transcendental over
   $\mathbb{Q}$.

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Real MeasureTheory Filter Set
open scoped Topology

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/Data/Real/Constants.lean
-- ============================================================================

/--
**Gompertz constant**
$$\delta = -e * \int_1^∞ e^{-t}/t dt \approx 0.59634$$
-/
noncomputable def gompertzConstant : ℝ :=
  -exp 1 * ∫ (t : ℝ) in Set.Ioi 1, exp (-t) / t

namespace Transcendental

-- ============================================================================
-- Analytic bridge for Rivoal (2012):
--   γ + ∫_{1}^{∞} e^{-t}/t dt = -Real.expIntegralSeries (-1)
-- ============================================================================

private lemma integrableOn_one_sub_exp_div_Ioc :
    IntegrableOn (fun t : ℝ => (1 - exp (-t)) / t) (Set.Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · exact (((continuousOn_const.sub (continuous_exp.comp continuous_neg).continuousOn).div
      continuousOn_id (fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) => ne_of_gt ht.1))).aestronglyMeasurable
        measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hnum_nn : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have hnum_le : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum_nn, abs_of_pos ht0]
    exact (div_le_one ht0).mpr hnum_le

private lemma integral_Ioc_zero_one_one_sub_exp_div :
    ∫ t in Set.Ioc (0 : ℝ) 1, (1 - exp (-t)) / t = -Real.expIntegralSeries (-1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => -Real.expIntegralSeries (-u)) ((1 - exp (-t)) / t) t := by
    intro t ht
    have h1 : HasDerivAt Real.expIntegralSeries (deriv Real.expIntegralSeries (-t)) (-t) :=
      (Real.differentiable_expIntegralSeries (-t)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).fun_neg
    have h3 : HasDerivAt (fun u : ℝ => -Real.expIntegralSeries (-u))
        (deriv Real.expIntegralSeries (-t)) t := by
      simpa using (h1.comp t h2).fun_neg
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have hmul := Real.mul_deriv_expIntegralSeries (-t)
    have heq : deriv Real.expIntegralSeries (-t) = (1 - exp (-t)) / t := by
      field_simp [ht0]
      linarith
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr integrableOn_one_sub_exp_div_Ioc
  have hcont : Continuous (fun u : ℝ => -Real.expIntegralSeries (-u)) :=
    (Real.differentiable_expIntegralSeries.continuous.comp continuous_neg).neg
  have h0 : Tendsto (fun u : ℝ => -Real.expIntegralSeries (-u)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ => -Real.expIntegralSeries (-u)) (𝓝[>] 0)
        (𝓝 (-Real.expIntegralSeries (-0))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.expIntegralSeries_zero] using ht
  have h1 : Tendsto (fun u : ℝ => -Real.expIntegralSeries (-u)) (𝓝[<] 1)
      (𝓝 (-Real.expIntegralSeries (-1))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint h0 h1

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ => |log t|) (Set.Ioc 0 1) := by
      have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).norm
      simpa [Real.norm_eq_abs] using h
    refine hdom.mono' ?_ ?_
    · exact ((continuousOn_log.mono (fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) => ne_of_gt ht.1)).mul
        (continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos (-t))]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by linarith [ht.1]))
  have h2 : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 1) := by
    have hexp : IntegrableOn (fun t : ℝ => exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 1) :=
      integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 1
    refine (hexp.const_mul 2).mono' ?_ ?_
    · exact ((continuousOn_log.mono (fun t ht => ne_of_gt (lt_trans zero_lt_one ht))).mul
        (continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have hlog_nn : 0 ≤ log t := log_nonneg ht1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nn, abs_of_pos (exp_pos (-t))]
      have hlog_le : log t ≤ t := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hhalf : (t / 2) ≤ exp (t / 2) := (le_add_of_nonneg_right zero_le_one).trans
        (by linarith [add_one_le_exp (t / 2)])
      have hmul : log t * exp (-t) ≤ 2 * exp (t / 2) * exp (-t) := by
        have h1' : log t ≤ 2 * exp (t / 2) := by linarith
        exact mul_le_mul_of_nonneg_right h1' (exp_pos _).le
      calc log t * exp (-t) ≤ 2 * exp (t / 2) * exp (-t) := hmul
        _ = 2 * (exp (t / 2) * exp (-t)) := by ring
        _ = 2 * exp (-(1 / 2 : ℝ) * t) := by rw [← exp_add]; congr 2; ring
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h1.union h2

private lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t : ℝ => exp (-t) / t) (Set.Ioi 1) := by
  have hexp : IntegrableOn (fun t : ℝ => exp (-t)) (Set.Ioi 1) := by
    simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 1
  refine hexp.mono' ?_ ?_
  · exact ((continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun t ht => ne_of_gt (lt_trans zero_lt_one ht))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (exp_pos (-t)), abs_of_pos (by linarith)]
    exact div_le_self (exp_pos _).le ht1.le

private lemma integral_Ioi_one_exp_neg_div_eq :
    ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t = ∫ t in Set.Ioi (1 : ℝ), log t * exp (-t) := by
  have hint_l : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 1) :=
    integrableOn_log_mul_exp_neg_Ioi.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hint_sub : IntegrableOn (fun t : ℝ => log t * exp (-t) - exp (-t) / t) (Set.Ioi 1) :=
    hint_l.sub integrableOn_exp_neg_div_Ioi
  have hder : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun u : ℝ => -(exp (-u) * log u)) (log t * exp (-t) - exp (-t) / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have he : HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-t)) t := by
      simpa using ((hasDerivAt_id t).fun_neg).exp
    have hl : HasDerivAt log t⁻¹ t := hasDerivAt_log ht0
    have hmul := (he.mul hl).fun_neg
    convert hmul using 1
    ring
  have hzero : Tendsto (fun b : ℝ => -(exp (-b) * log b)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun b : ℝ => log b / exp b) atTop (𝓝 0) := by
      have h1 : Tendsto (fun b : ℝ => b / exp b) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun b => by
            rw [pow_one, exp_neg, div_eq_mul_inv]
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (log_nonneg hb), abs_of_pos (exp_pos b)]
      exact div_le_div_of_nonneg_right ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
        (exp_pos b).le
    have hneg := h0.neg
    rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards with b
    rw [exp_neg, div_eq_mul_inv]
    ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder hint_sub hzero
  simp only [log_one, mul_zero, neg_zero, sub_zero] at hftc
  rw [integral_sub hint_l integrableOn_exp_neg_div_Ioi] at hftc
  linarith

private lemma integral_Ioc_zero_one_one_sub_exp_div_eq :
    ∫ t in Set.Ioc (0 : ℝ) 1, (1 - exp (-t)) / t =
      -∫ t in Set.Ioc (0 : ℝ) 1, log t * exp (-t) := by
  have hint_l : IntegrableOn (fun t : ℝ => (1 - exp (-t)) / t) (Set.Ioc 0 1) :=
    integrableOn_one_sub_exp_div_Ioc
  have hint_r : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioc 0 1) :=
    integrableOn_log_mul_exp_neg_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hint_add : IntervalIntegrable (fun t : ℝ => log t * exp (-t) + (1 - exp (-t)) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hint_r.add hint_l)
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (1 - exp (-u)) * log u)
        (log t * exp (-t) + (1 - exp (-t)) / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have h1 : HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-t)) t := by
      simpa using ((hasDerivAt_id t).fun_neg).exp
    have he : HasDerivAt (fun u : ℝ => 1 - exp (-u)) (exp (-t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub h1
    have hl : HasDerivAt log t⁻¹ t := hasDerivAt_log ht0
    have hmul := he.mul hl
    convert hmul using 1
    ring
  have h0 : Tendsto (fun a : ℝ => (1 - exp (-a)) * log a) (𝓝[>] 0) (𝓝 0) := by
    have hlog0 : Tendsto (fun a : ℝ => a * log a) (𝓝[>] 0) (𝓝 0) := by
      have h := Real.continuous_mul_log.tendsto 0
      simp only [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using hlog0.norm)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have ha0 : 0 < a := ha.1
    have hnum_nn : 0 ≤ 1 - exp (-a) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have hnum_le : 1 - exp (-a) ≤ a := by linarith [add_one_le_exp (-a)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnum_nn, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_right hnum_le (abs_nonneg _)
  have h1 : Tendsto (fun a : ℝ => (1 - exp (-a)) * log a) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun a : ℝ => (1 - exp (-a)) * log a) 1 :=
      ((continuous_const.sub (continuous_exp.comp continuous_neg)).continuousAt.mul
        (continuousAt_log one_ne_zero))
    simpa [log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hder hint_add h0 h1
  rw [sub_self, intervalIntegral.integral_of_le zero_le_one, integral_add hint_r hint_l] at hftc
  linarith

private lemma eulerMascheroni_add_integral_eq :
    eulerMascheroniConstant + ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t =
      -Real.expIntegralSeries (-1) := by
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), log t * exp (-t) =
      (∫ t in Set.Ioc (0 : ℝ) 1, log t * exp (-t)) +
      (∫ t in Set.Ioi (1 : ℝ), log t * exp (-t)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_log_mul_exp_neg_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_log_mul_exp_neg_Ioi.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [hsplit] at hγ
  rw [integral_Ioi_one_exp_neg_div_eq, ← integral_Ioc_zero_one_one_sub_exp_div,
    integral_Ioc_zero_one_one_sub_exp_div_eq]
  linarith

-- ============================================================================
-- Target theorems (verbatim signatures from FormalConjectures/Wikipedia/Transcendental.lean)
-- ============================================================================

/--
At least one of the Euler–Mascheroni constant $\gamma$ and the Gompertz constant $\delta$ is
transcendental.

[Ri12] Rivoal, T. (2012). On the arithmetic nature of the values of the gamma function, Euler's
constant, and Gompertz's constant. Michigan Mathematical Journal, 61(2), 239–254.
-/
theorem transcendental_eulerMascheroniConstant_or_gompertzConstant :
    Transcendental ℚ eulerMascheroniConstant ∨ Transcendental ℚ gompertzConstant := by
  by_contra h
  push Not at h
  obtain ⟨hγ, hδ⟩ := h
  have hrel : gompertzConstant * exp (-1) + (-1 : ℝ) * Real.expIntegralSeries (-1) =
      eulerMascheroniConstant := by
    have hI : ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t = -gompertzConstant * exp (-1) := by
      have hdef : gompertzConstant = -exp 1 * ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t := rfl
      have hexp : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
      calc ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t
          = (exp 1 * exp (-1)) * ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t := by rw [hexp, one_mul]
        _ = -(-exp 1 * ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t) * exp (-1) := by ring
        _ = -gompertzConstant * exp (-1) := by rw [← hdef]
    linarith [eulerMascheroni_add_integral_eq, hI]
  have htrans := SiegelShidlovsky.transcendental_mul_exp_add_mul_expIntegral
    (a := gompertzConstant) (b := -1) (x := -1)
    (not_not.mp hδ) isAlgebraic_one.neg (Or.inr (by norm_num)) isAlgebraic_one.neg (by norm_num)
  rw [hrel] at htrans
  exact htrans (not_not.mp hγ)

/--
$\Gamma(1/2)$ is transcendental.

[Ch84] Chudnovsky, G. (1984). Contributions to the theory of transcendental numbers.
-/
theorem transcendental_gamma_one_div_two : Transcendental ℚ (1 / 2 : ℝ).Gamma := by
  rw [Real.Gamma_one_half_eq]
  intro h
  have hsq : IsAlgebraic ℚ (Real.sqrt π ^ 2) := h.pow 2
  rw [Real.sq_sqrt Real.pi_pos.le] at hsq
  exact TauCeti.transcendental_pi hsq

#print axioms transcendental_eulerMascheroniConstant_or_gompertzConstant
#print axioms transcendental_gamma_one_div_two

end Transcendental
