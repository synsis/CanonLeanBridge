module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PaperLib.Analysis.Approximation.UniversalDiscretization.BesselRandom
import PaperLib.Analysis.Approximation.UniversalDiscretization.HavivRegev
import PaperLib.Analysis.Approximation.UniversalDiscretization.RieszLpDiscretization

/-!
# Canonical Published Theorems for Universal Sampling Discretization

This module proves all three canonical published theorems governing universal sampling
discretization directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the Dai–Temlyakov random $L_p$-universal discretization theorem ($1 \le p \le 2$) for uniformly
bounded Bessel systems (via `PaperLib.Analysis.Approximation.UniversalDiscretization.BesselRandom`),
the Dai–Temlyakov $\varepsilon$-precision $L_p$-universal discretization theorem ($2 < p < \infty$)
for uniformly bounded Riesz systems (via
`PaperLib.Analysis.Approximation.UniversalDiscretization.RieszLpDiscretization`), and the Bourgain
and Haviv–Regev $L_2$-universal discretization theorem for uniformly bounded orthonormal systems
(via `PaperLib.Analysis.Approximation.UniversalDiscretization.HavivRegev`), together with
measurability-free consequences, base-case, sharpness, and non-vacuity results under standard Lean
axioms.

## Main results

* `PaperLib.MeasureTheory.dai_temlyakov_bessel_lp_random_discretization`: Dai–Temlyakov random
  $L_p$-universal discretization ($1 \le p \le 2$) for uniformly bounded Bessel systems (proved
  directly under standard Lean axioms).
* `PaperLib.MeasureTheory.dai_temlyakov_riesz_eps_lp_discretization`: Dai–Temlyakov
  $\varepsilon$-precision $L_p$-universal discretization ($2 < p < \infty$) for uniformly bounded
  Riesz systems (proved directly under standard Lean axioms via
  `PaperLib.Analysis.Approximation.UniversalDiscretization.RieszLpDiscretization`).
* `PaperLib.MeasureTheory.haviv_regev_orthonormal_l2_discretization`: Bourgain and Haviv–Regev
  $L_2$-universal discretization for uniformly bounded orthonormal systems (proved directly under
  standard Lean axioms via `PaperLib.Analysis.Approximation.UniversalDiscretization.HavivRegev`).
* `PaperLib.MeasureTheory.bessel_lp_random_discretization`,
  `PaperLib.MeasureTheory.bessel_lp_random_discretization_log`,
  `PaperLib.MeasureTheory.exists_bessel_l2_discretization_consts`,
  `PaperLib.MeasureTheory.exists_bessel_l2_discretization_any_sparsity`,
  `PaperLib.MeasureTheory.exists_bessel_l2_discretization`: measurability-free Bessel-system
  theorems under standard Lean axioms.
* `PaperLib.MeasureTheory.riesz_eps_lp_discretization`,
  `PaperLib.MeasureTheory.exists_riesz_lp_discretization`,
  `PaperLib.MeasureTheory.exists_riesz_lp_discretization_any_sparsity`: measurability-free
  Riesz-system theorems under standard Lean axioms.
* `PaperLib.MeasureTheory.orthonormal_l2_discretization`,
  `PaperLib.MeasureTheory.orthonormal_l2_discretization_log_cube`,
  `PaperLib.MeasureTheory.orthonormal_l2_discretization_log_cube_any_sparsity`: measurability-free
  orthonormal-system theorems under standard Lean axioms.
* `PaperLib.MeasureTheory.isSparseEpsLpUniversalDiscretization_uniformCount_equiv`,
  `PaperLib.MeasureTheory.isSparseLpUniversalDiscretization_uniformCount_equiv`: exact
  discretization on finite uniform discrete probability spaces under standard Lean axioms.
* `PaperLib.MeasureTheory.exists_orthonormalSystem_random_discretization_lt`: sharpness
  counterexample under standard Lean axioms showing that uniform boundedness cannot be omitted from
  random universal discretization.

## Implementation notes

* All three canonical published theorems and all consequences are universe-polymorphic in the
  sample space `Ω : Type w₁` and dictionary index set `I : Type w₂`.
* Measurability-free results transfer the measurable statements via
  `exists_measurable_null_modification` and `exists_measurable_subtype_transfer` from
  `PaperLib.Analysis.Approximation.UniversalDiscretization.Defs`.
* Every theorem in this module is proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## References

* F. Dai and V. Temlyakov, *Random points are good for universal discretization*,
  J. Math. Anal. Appl. **529** (2024), no. 1, 127570, Theorem 1.2
  (DOI: `10.1016/j.jmaa.2023.127570`).
* F. Dai and V. N. Temlyakov, *Universal sampling discretization*,
  Constr. Approx. **58** (2023), 589–605, Theorem 4.1
  (DOI: `10.1007/s00365-023-09644-2`).
* J. Bourgain, *An improved estimate in the restricted isometry problem*, in Geometric Aspects of
  Functional Analysis, Lecture Notes in Math. **2116**, Springer, Cham, 2014, 65–70
  (DOI: `10.1007/978-3-319-09477-9_5`).
* I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices*, in
  Geometric Aspects of Functional Analysis, Lecture Notes in Math. **2169**, Springer, Cham, 2017,
  163–179, Theorem 4.5 and Remark 4.6 (DOI: `10.1007/978-3-319-45282-1_11`).
* V. Temlyakov, *Multivariate Approximation*, Cambridge University Press, 2018
  (DOI: `10.1017/9781108689687`).
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013
  (DOI: `10.1007/978-0-8176-4948-7`).

## Tags

universal discretization, sampling discretization, Bessel system, Riesz system, orthonormal system,
restricted isometry property
-/

public section

open MeasureTheory

namespace PaperLib.MeasureTheory

open scoped ENNReal

/-! ### 1. Canonical published universal discretization theorems -/

/-- **Dai–Temlyakov random $L_p$-universal discretization for Bessel systems**:
for every $1 \le p \le 2$, there exist constants $C > 1$ and $c > 0$ depending only on $p$ such
that for any probability space $(\Omega, \mu)$ and any finite measurable uniformly bounded Bessel
system `D` with constant $K \ge 1$, independent $\mu$-samples provide sparse $L_p$-universal
discretization with exponentially high probability.

Published source: F. Dai and V. Temlyakov, *Random points are good for universal discretization*,
J. Math. Anal. Appl. **529** (2024), no. 1, 127570, Theorem 1.2
(DOI: `10.1016/j.jmaa.2023.127570`). -/
theorem dai_temlyakov_bessel_lp_random_discretization.{w₁, w₂} {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C c : ℝ, 1 < C ∧ 0 < c ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * K * (u : ℝ) * max 1 (Real.log (Fintype.card I)) *
            (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I)))) ≤
              (m : ℝ) →
          ENNReal.ofReal
            (1 - 2 * Real.exp
              (-(c * (m : ℝ)) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2))) ≤
            (Measure.pi fun _ : Fin m ↦ μ)
              {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ} :=
  open PaperLib.Analysis.Approximation.UniversalDiscretization in
  dai_temlyakov_bessel_lp_random_discretization_proved.{w₁, w₂} hp1 hp2

/-- **Dai–Temlyakov $\varepsilon$-precision $L_p$-universal discretization for Riesz systems**:
for every $2 < p < \infty$ and $0 < R_1 \le R_2$, there exists $C > 0$ depending only on
$(p, R_1, R_2)$ such that every finite measurable uniformly bounded Riesz system on a probability
space admits an $\varepsilon$-precision sparse $L_p$-universal discretization tuple of size at most
$C \varepsilon^{-7} u^{p/2} (\log \max(2, |I|))^2$.

Published source: F. Dai and V. N. Temlyakov, *Universal sampling discretization*,
Constr. Approx. **58** (2023), 589–605, Theorem 4.1 (DOI: `10.1007/s00365-023-09644-2`). -/
theorem dai_temlyakov_riesz_eps_lp_discretization.{w₁, w₂} {p R₁ R₂ : ℝ}
    (hp : 2 < p) (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        IsRieszSystem μ D R₁ R₂ →
        ∀ {ε : ℝ} {u : ℕ}, 0 < ε → ε < 1 → 1 ≤ u → u ≤ Fintype.card I →
          ∃ m : ℕ,
            (m : ℝ) ≤ C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) *
              (Real.log (max 2 (Fintype.card I))) ^ 2 ∧
            ∃ ξ : Fin m → Ω, IsSparseEpsLpUniversalDiscretization μ p ε D u ξ :=
  PaperLib.UniversalDiscretization.dai_temlyakov_riesz_eps_lp_discretization.{w₁, w₂} hp hR₁ hR₁₂

/-- **Bourgain and Haviv–Regev $L_2$-universal discretization for orthonormal systems**:
there exists an absolute constant $C > 0$ such that every finite measurable uniformly bounded
orthonormal system on a probability space admits a sparse $L_2$-universal discretization tuple
whenever $m \ge C u (\log(2 u))^2 \log \max(2, |I|)$.

Published sources: J. Bourgain, *An improved estimate in the restricted isometry problem*,
Lecture Notes in Math. **2116** (2014), 65–70 (DOI: `10.1007/978-3-319-09477-9_5`);
I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices*,
Lecture Notes in Math. **2169** (2017), 163–179, Theorem 4.5 and Remark 4.6
(DOI: `10.1007/978-3-319-45282-1_11`). -/
theorem haviv_regev_orthonormal_l2_discretization.{w₁, w₂} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        IsOrthonormalSystem μ D →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 * Real.log (max 2 (Fintype.card I)) ≤
            (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ :=
  open PaperLib.Analysis.Approximation.UniversalDiscretization in
  haviv_regev_orthonormal_l2_discretization_proved.{w₁, w₂}

/-! ### 2. Measurability-free Bessel system theorems -/

/-- Measurability-free random $L_p$-universal discretization for uniformly bounded Bessel systems
($1 \le p \le 2$), obtained via `exists_measurable_null_modification`. -/
theorem bessel_lp_random_discretization.{w₁, w₂} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C c : ℝ, 1 < C ∧ 0 < c ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * K * (u : ℝ) * max 1 (Real.log (Fintype.card I)) *
            (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I)))) ≤
              (m : ℝ) →
          ENNReal.ofReal
            (1 - 2 * Real.exp
              (-(c * (m : ℝ)) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2))) ≤
            (Measure.pi fun _ : Fin m ↦ μ)
              {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ} := by
  rcases dai_temlyakov_bessel_lp_random_discretization.{w₁, w₂} hp1 hp2 with ⟨C, c, hC, hc, hDT⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω _ μ _ I _ D hD K hK hB u m hu1 huN hm hthresh
  rcases exists_measurable_null_modification μ hD hB with
    ⟨D', hD'_meas, _, hD'_ub, hB', _, _, _, hstd_mod⟩
  exact (hDT μ D' hD'_meas hD'_ub hK hB' hu1 huN hm hthresh).trans (hstd_mod p u m)

private lemma log_two_mul_log_two_bounds :
    0 < Real.log (2 * Real.log 2) ∧ Real.log (2 * Real.log 2) ≤ 1 := by
  have hexp2_lt_8 : Real.exp 2 < 8 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by simp
    have h2 : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le two_ne_zero
    linarith [show (2.72 : ℝ) ^ 2 < 8 by norm_num]
  have hexp_3log2 : Real.exp (3 * Real.log 2) = 8 := by
    have h := Real.exp_nat_mul (Real.log 2) 3
    rw [Real.exp_log zero_lt_two] at h; norm_num at h ⊢; exact h
  have h2_lt_3log2 : 2 < 3 * Real.log 2 :=
    Real.exp_lt_exp.mp (hexp2_lt_8.trans_eq hexp_3log2.symm)
  have h1_lt : 1 < 2 * Real.log 2 := by linarith
  have hlog2_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  exact ⟨Real.log_pos h1_lt,
    by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h1_lt)]⟩

/-- Measurability-free random $L_p$-universal discretization for uniformly bounded Bessel systems
($1 \le p \le 2$) with literal `Real.log (Fintype.card I)` factors when `2 ≤ Fintype.card I`. -/
theorem bessel_lp_random_discretization_log.{w₁, w₂} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C c : ℝ, 1 < C ∧ 0 < c ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        2 ≤ Fintype.card I →
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * K * (u : ℝ) * Real.log (Fintype.card I) *
            (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (Real.log (Fintype.card I))) ≤ (m : ℝ) →
          ENNReal.ofReal
            (1 - 2 * Real.exp
              (-(c * (m : ℝ)) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2))) ≤
            (Measure.pi fun _ : Fin m ↦ μ)
              {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ} := by
  rcases bessel_lp_random_discretization.{w₁, w₂} hp1 hp2 with ⟨C₀, c, hC₀, hc, hB_rand⟩
  set s : ℝ := Real.log (2 * Real.log 2)
  rcases log_two_mul_log_two_bounds with ⟨hs_pos, hs_le_one⟩
  have hone_le_sinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs_le_one
  refine ⟨C₀ * s⁻¹, c, by nlinarith, hc, ?_⟩
  intro Ω _ μ _ I _ D hN2 hD K hK hB u m hu1 huN hm hbound
  refine hB_rand μ D hD hK hB hu1 huN hm (le_trans ?_ hbound)
  set a : ℝ := Real.log (2 * K * (u : ℝ))
  set b : ℝ := Real.log (Fintype.card I : ℝ)
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_a : Real.log 2 ≤ a := Real.log_le_log zero_lt_two (by nlinarith)
  have ha_pos : 0 < a := hlog2_pos.trans_le hlog2_le_a
  have hlog2_le_b : Real.log 2 ≤ b := Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hN2)
  have hb_pos : 0 < b := hlog2_pos.trans_le hlog2_le_b
  have hcore : max 1 b * (a + Real.log (max 1 b)) ≤ s⁻¹ * (b * (a + Real.log b)) := by
    rcases le_or_gt 1 b with hb1 | hb1
    · rw [max_eq_right hb1]
      have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb1
      exact le_mul_of_one_le_left (by positivity) hone_le_sinv
    · rw [max_eq_left hb1.le, Real.log_one, add_zero, one_mul]
      have hs_split : s = Real.log 2 + Real.log (Real.log 2) :=
        Real.log_mul two_ne_zero hlog2_pos.ne'
      have hloglog2_nonpos : Real.log (Real.log 2) ≤ 0 :=
        Real.log_nonpos hlog2_pos.le (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
      have h1 : s * a ≤ Real.log 2 * (a + Real.log (Real.log 2)) := by
        nlinarith [mul_le_mul_of_nonpos_left hlog2_le_a hloglog2_nonpos]
      have h2 : Real.log 2 * (a + Real.log (Real.log 2)) ≤ b * (a + Real.log b) :=
        mul_le_mul hlog2_le_b (by linarith [Real.log_le_log hlog2_pos hlog2_le_b])
          (by linarith) hb_pos.le
      calc
        a = s⁻¹ * (s * a) := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
        _ ≤ s⁻¹ * (b * (a + Real.log b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hs_pos.le)
  calc
    C₀ * K * (u : ℝ) * max 1 b * a ^ 2 * (a + Real.log (max 1 b))
      = (C₀ * K * (u : ℝ) * a ^ 2) * (max 1 b * (a + Real.log (max 1 b))) := by ring
    _ ≤ (C₀ * K * (u : ℝ) * a ^ 2) * (s⁻¹ * (b * (a + Real.log b))) :=
      mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (C₀ * s⁻¹) * K * (u : ℝ) * b * a ^ 2 * (a + Real.log b) := by ring

/-- Deterministic $L_2$-universal discretization constants for uniformly bounded Bessel systems
with sample budget `m ≥ besselL2SampleConst C₂ c₂ K * u * (log (max 2 |I|))^4`. -/
theorem exists_bessel_l2_discretization_consts.{w₁, w₂} :
    ∃ C₂ c₂ : ℝ, 1 < C₂ ∧ 0 < c₂ ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I →
          besselL2SampleConst C₂ c₂ K * (u : ℝ) *
            (Real.log (max 2 (Fintype.card I))) ^ 4 ≤ (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ := by
  rcases bessel_lp_random_discretization.{w₁, w₂} (p := 2) (by norm_num) le_rfl with
    ⟨C₂, c₂, hC₂, hc₂, hB_rand⟩
  refine ⟨C₂, c₂, hC₂, hc₂, ?_⟩
  intro Ω _ μ _ I _ D hD K hK hB u m hu1 huN hm_bound
  rcases besselL2SampleConst_thresholds hC₂ hc₂ hK hu1 huN hm_bound with ⟨hm1, hthresh, hpos⟩
  exact exists_of_ofReal_pos_le_measure_pi hpos (hB_rand μ D hD hK hB hu1 huN hm1 hthresh)

/-- Any-sparsity deterministic $L_2$-universal discretization for nonempty finite uniformly bounded
Bessel systems (dropping `u ≤ Fintype.card I`). -/
theorem exists_bessel_l2_discretization_any_sparsity.{w₁, w₂} :
    ∃ C₂ c₂ : ℝ, 1 < C₂ ∧ 0 < c₂ ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] [Nonempty I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u →
          besselL2SampleConst C₂ c₂ K * (u : ℝ) *
            (Real.log (max 2 (Fintype.card I))) ^ 4 ≤ (m : ℝ) →
          (∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ) ∧
            sparseMinDiscretizationSamples μ 2 D u ≤ m := by
  rcases exists_bessel_l2_discretization_consts.{w₁, w₂} with ⟨C₂, c₂, hC₂, hc₂, hB⟩
  refine ⟨C₂, c₂, hC₂, hc₂, ?_⟩
  intro Ω _ μ _ I _ _ D hD K hK hBK u m hu1 hm_bound
  set u₀ : ℕ := min u (Fintype.card I)
  have hu₀_le_u : (u₀ : ℝ) ≤ u := Nat.cast_le.mpr (min_le_left u _)
  have hm₀ : besselL2SampleConst C₂ c₂ K * (u₀ : ℝ) *
      (Real.log (max 2 (Fintype.card I))) ^ 4 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu₀_le_u (besselL2SampleConst_pos C₂ c₂ K).le)
      (by positivity)).trans hm_bound
  rcases hB μ D hD hK hBK (le_min hu1 Fintype.card_pos) (min_le_right u _) hm₀ with ⟨ξ, hξ⟩
  have hξ_u : IsSparseLpUniversalDiscretization μ 2 D u ξ :=
    (isSparseLpUniversalDiscretization_min_card_iff μ 2 D u ξ).mp hξ
  exact ⟨⟨ξ, hξ_u⟩, sparseMinDiscretizationSamples_le hξ_u⟩

/-- Per-$K$ deterministic $L_2$-universal discretization sample bound for uniformly bounded Bessel
systems with constant $K \ge 1$. -/
theorem exists_bessel_l2_discretization.{w₁, w₂} {K : ℝ} (hK : 1 ≤ K) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I →
          C' * (u : ℝ) * (Real.log (max 2 (Fintype.card I))) ^ 4 ≤ (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ := by
  rcases exists_bessel_l2_discretization_consts.{w₁, w₂} with ⟨C₂, c₂, _, _, hB⟩
  refine ⟨besselL2SampleConst C₂ c₂ K, besselL2SampleConst_pos C₂ c₂ K, ?_⟩
  intro Ω _ μ _ I _ D hD hBK u m hu1 huN hm_bound
  exact hB μ D hD hK hBK hu1 huN hm_bound

/-! ### 3. Measurability-free Riesz system theorems ($2 < p < \infty$) -/

/-- Measurability-free $\varepsilon$-precision $L_p$-universal discretization for uniformly bounded
Riesz systems ($2 < p < \infty$), deduced via `exists_measurable_subtype_transfer`. -/
theorem riesz_eps_lp_discretization.{w₁, w₂} {p R₁ R₂ : ℝ}
    (hp : 2 < p) (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsRieszSystem μ D R₁ R₂ →
        ∀ {ε : ℝ} {u : ℕ}, 0 < ε → ε < 1 → 1 ≤ u → u ≤ Fintype.card I →
          ∃ m : ℕ,
            (m : ℝ) ≤ C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) *
              (Real.log (max 2 (Fintype.card I))) ^ 2 ∧
            ∃ ξ : Fin m → Ω, IsSparseEpsLpUniversalDiscretization μ p ε D u ξ := by
  rcases dai_temlyakov_riesz_eps_lp_discretization.{w₁, w₂} hp hR₁ hR₁₂ with ⟨C, hC, hDT⟩
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ I _ D hD hR ε u hε0 hε1 hu1 huN
  rcases exists_measurable_subtype_transfer μ hD hR.isBesselSystem with
    ⟨G, _, μ_G, _, ι, hDG_meas, hDG_ub, _, hR_tr, _, heps_tr, _⟩
  rcases hDT μ_G (fun i y ↦ D i (ι y)) hDG_meas hDG_ub (hR_tr R₁ R₂ hR) hε0 hε1 hu1 huN with
    ⟨m, hm_le, ξ_G, hξ_G⟩
  exact ⟨m, hm_le, fun j ↦ ι (ξ_G j), heps_tr p ε u m ξ_G hξ_G⟩

/-- Measurability-free standard ($1/2$-precision) $L_p$-universal discretization for uniformly
bounded Riesz systems ($2 < p < \infty$) for every $m \ge C' u^{p/2} (\log \max(2, |I|))^2$. -/
theorem exists_riesz_lp_discretization.{w₁, w₂} {p R₁ R₂ : ℝ}
    (hp : 2 < p) (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsRieszSystem μ D R₁ R₂ →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I →
          C' * (u : ℝ) ^ (p / 2) * (Real.log (max 2 (Fintype.card I))) ^ 2 ≤ (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ := by
  rcases riesz_eps_lp_discretization.{w₁, w₂} hp hR₁ hR₁₂ with ⟨C, hC, hR_eps⟩
  refine ⟨81920 * C, by positivity, ?_⟩
  intro Ω _ μ _ I _ D hD hR u m hu1 huN hm_bound
  rcases hR_eps μ D hD hR (ε := 1 / 4) (by norm_num) (by norm_num) hu1 huN with
    ⟨m₀, hm₀_le, ξ₀, hξ₀⟩
  rw [show (1 / 4 : ℝ) ^ (-7 : ℤ) = 16384 by norm_num] at hm₀_le
  have h5m₀ : ((5 * m₀ : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
  exact hξ₀.exists_usd_of_five_mul_le (Nat.cast_le.mp h5m₀)

/-- Any-sparsity standard $L_p$-universal discretization for nonempty finite uniformly bounded
Riesz systems ($2 < p < \infty$, dropping `u ≤ Fintype.card I`). -/
theorem exists_riesz_lp_discretization_any_sparsity.{w₁, w₂} {p R₁ R₂ : ℝ}
    (hp : 2 < p) (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] [Nonempty I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsRieszSystem μ D R₁ R₂ →
        ∀ {u m : ℕ}, 1 ≤ u →
          C' * (u : ℝ) ^ (p / 2) * (Real.log (max 2 (Fintype.card I))) ^ 2 ≤ (m : ℝ) →
          (∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ p D u ξ) ∧
            sparseMinDiscretizationSamples μ p D u ≤ m := by
  rcases exists_riesz_lp_discretization.{w₁, w₂} hp hR₁ hR₁₂ with ⟨C', hC', hR_usd⟩
  refine ⟨C', hC', ?_⟩
  intro Ω _ μ _ I _ _ D hD hR u m hu1 hm_bound
  set u₀ : ℕ := min u (Fintype.card I)
  have hrpow : (u₀ : ℝ) ^ (p / 2) ≤ (u : ℝ) ^ (p / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (min_le_left u _)) (by linarith)
  have hm₀ : C' * (u₀ : ℝ) ^ (p / 2) * (Real.log (max 2 (Fintype.card I))) ^ 2 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC'.le)
      (by positivity)).trans hm_bound
  rcases hR_usd μ D hD hR (le_min hu1 Fintype.card_pos) (min_le_right u _) hm₀ with ⟨ξ, hξ⟩
  have hξ_u : IsSparseLpUniversalDiscretization μ p D u ξ :=
    (isSparseLpUniversalDiscretization_min_card_iff μ p D u ξ).mp hξ
  exact ⟨⟨ξ, hξ_u⟩, sparseMinDiscretizationSamples_le hξ_u⟩

/-! ### 4. Measurability-free orthonormal system corollaries -/

/-- Measurability-free Bourgain and Haviv–Regev $L_2$-universal discretization for uniformly
bounded orthonormal systems (`C * u * (log (2 * u))^2 * log (max 2 |I|) ≤ m`). -/
theorem orthonormal_l2_discretization.{w₁, w₂} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsOrthonormalSystem μ D →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I →
          C * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 * Real.log (max 2 (Fintype.card I)) ≤
            (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ := by
  rcases haviv_regev_orthonormal_l2_discretization.{w₁, w₂} with ⟨C, hC, hHR⟩
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ I _ D hD hO u m hu1 huN hm_bound
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
  have hlog2u_pos : 0 < Real.log (2 * (u : ℝ)) :=
    Real.log_pos (by have : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1; linarith)
  have hlogM_pos : 0 < Real.log (max 2 (Fintype.card I : ℝ)) :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (le_max_left 2 _))
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp ((by positivity :
    0 < C * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 *
      Real.log (max 2 (Fintype.card I : ℝ))).trans_le hm_bound))
  rcases exists_measurable_subtype_transfer μ hD hO.isBesselSystem with
    ⟨G, _, μ_G, _, ι, hDG_meas, hDG_ub, _, _, hO_tr, _, hstd_tr⟩
  rcases hHR μ_G (fun i y ↦ D i (ι y)) hDG_meas hDG_ub (hO_tr hO) hu1 huN hm_pos hm_bound with
    ⟨ξ_G, hξ_G⟩
  exact ⟨fun j ↦ ι (ξ_G j), hstd_tr 2 u m ξ_G hξ_G⟩

/-- Measurability-free cubic-logarithmic $L_2$-universal discretization bound for uniformly bounded
orthonormal systems (`C * u * (log (max 2 |I|))^3 ≤ m`, $1 \le u \le |I|$). -/
theorem orthonormal_l2_discretization_log_cube.{w₁, w₂} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsOrthonormalSystem μ D →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I →
          C * (u : ℝ) * (Real.log (max 2 (Fintype.card I))) ^ 3 ≤ (m : ℝ) →
          (∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ) ∧
            sparseMinDiscretizationSamples μ 2 D u ≤ m := by
  rcases orthonormal_l2_discretization.{w₁, w₂} with ⟨C_hr, hC_hr, hO_usd⟩
  refine ⟨4 * C_hr, by positivity, ?_⟩
  intro Ω _ μ _ I _ D hD hO u m hu1 huN hm_bound
  rcases hO_usd μ D hD hO hu1 huN ((haviv_regev_log_cube_le hC_hr.le hu1 huN).trans hm_bound) with
    ⟨ξ, hξ⟩
  exact ⟨⟨ξ, hξ⟩, sparseMinDiscretizationSamples_le hξ⟩

/-- Any-sparsity cubic-logarithmic $L_2$-universal discretization bound for nonempty finite
uniformly bounded orthonormal systems (`C * u * (log (max 2 |I|))^3 ≤ m`, arbitrary $u \ge 1$). -/
theorem orthonormal_l2_discretization_log_cube_any_sparsity.{w₁, w₂} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] [Nonempty I] (D : I → Ω → ℂ),
        IsUniformlyBoundedSystem D →
        IsOrthonormalSystem μ D →
        ∀ {u m : ℕ}, 1 ≤ u →
          C * (u : ℝ) * (Real.log (max 2 (Fintype.card I))) ^ 3 ≤ (m : ℝ) →
          (∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ) ∧
            sparseMinDiscretizationSamples μ 2 D u ≤ m := by
  rcases orthonormal_l2_discretization_log_cube.{w₁, w₂} with ⟨C, hC, hO_cube⟩
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ I _ _ D hD hO u m hu1 hm_bound
  set u₀ : ℕ := min u (Fintype.card I)
  have hu₀_le_u : (u₀ : ℝ) ≤ u := Nat.cast_le.mpr (min_le_left u _)
  have hlogM_nonneg : 0 ≤ (Real.log (max 2 (Fintype.card I : ℝ))) ^ 3 :=
    pow_nonneg (Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left 2 _))) 3
  have hm₀ : C * (u₀ : ℝ) * (Real.log (max 2 (Fintype.card I))) ^ 3 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₀_le_u hC.le)
      hlogM_nonneg).trans hm_bound
  rcases hO_cube μ D hD hO (le_min hu1 Fintype.card_pos) (min_le_right u _) hm₀ with
    ⟨⟨ξ, hξ⟩, _⟩
  have hξ_u : IsSparseLpUniversalDiscretization μ 2 D u ξ :=
    (isSparseLpUniversalDiscretization_min_card_iff μ 2 D u ξ).mp hξ
  exact ⟨⟨ξ, hξ_u⟩, sparseMinDiscretizationSamples_le hξ_u⟩

/-! ### 5. Base cases, sharpness counterexamples, and non-vacuity under standard Lean axioms -/

private lemma lpNorm_rpow_uniformCount {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {p : ℝ} (hp : 0 < p) (f : Ω → ℂ) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p)
        (((Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count : Measure Ω)) ^ p =
      (1 / (Fintype.card Ω : ℝ)) * ∑ x : Ω, ‖f x‖ ^ p := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← MeasureTheory.toReal_eLpNorm,
    MeasureTheory.eLpNorm_eq_eLpNorm' hp_ne0 hp_neTop Measurable.of_discrete.aestronglyMeasurable,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype]
  have hfin : ∀ x : Ω, (‖f x‖ₑ : ℝ≥0∞) ^ p ≠ ⊤ := fun x ↦
    ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ ↦ hfin x), one_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← ENNReal.toReal_rpow, toReal_eNorm]

/-- **Base case (finite uniform probability space)**: on any finite nonempty discrete measurable
space `Ω` equipped with the uniform counting probability measure
`(Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count`, every enumeration `e : Fin (Fintype.card Ω) ≃ Ω`
provides exact $\varepsilon$-precision sparse $L_p$-universal discretization for every `0 < p`,
`0 ≤ ε`, every function family `D`, and every sparsity `u` (proved under standard Lean axioms). -/
theorem isSparseEpsLpUniversalDiscretization_uniformCount_equiv {Ω I : Type*}
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (D : I → Ω → ℂ) (u : ℕ)
    (e : Fin (Fintype.card Ω) ≃ Ω) :
    IsSparseEpsLpUniversalDiscretization
      (((Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count : Measure Ω)) p ε D u e := by
  refine ⟨Fintype.card_ne_zero, fun f _ ↦ ?_⟩
  have hEq :
      MeasureTheory.lpNorm f (ENNReal.ofReal p)
          (((Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count : Measure Ω)) ^ p =
        (1 / (Fintype.card Ω : ℝ)) * ∑ j : Fin (Fintype.card Ω), ‖f (e j)‖ ^ p := by
    rw [lpNorm_rpow_uniformCount hp f, Equiv.sum_comp e fun x ↦ ‖f x‖ ^ p]
  have hnn : 0 ≤ MeasureTheory.lpNorm f (ENNReal.ofReal p)
      (((Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count : Measure Ω)) ^ p :=
    Real.rpow_nonneg lpNorm_nonneg p
  rw [← hEq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Standard ($1/2$-precision) sparse $L_p$-universal discretization on any finite nonempty
discrete uniform probability space via any enumeration `e : Fin (Fintype.card Ω) ≃ Ω` (proved
under standard Lean axioms). -/
theorem isSparseLpUniversalDiscretization_uniformCount_equiv {Ω I : Type*}
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {p : ℝ} (hp : 0 < p) (D : I → Ω → ℂ) (u : ℕ) (e : Fin (Fintype.card Ω) ≃ Ω) :
    IsSparseLpUniversalDiscretization
      (((Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count : Measure Ω)) p D u e :=
  (isSparseEpsLpUniversalDiscretization_half_iff _ p D u e).mp
    (isSparseEpsLpUniversalDiscretization_uniformCount_equiv hp (by norm_num) D u e)

private lemma lpNorm_rpow_twoPoint_spike {δ p : ℝ} (hδ0 : 0 < δ) (hp : 0 < p) (c : ℂ) :
    MeasureTheory.lpNorm (fun x : Fin 2 ↦ if x = 0 then c * ((Real.sqrt δ)⁻¹ : ℂ) else 0)
        (ENNReal.ofReal p)
        (ENNReal.ofReal δ • Measure.dirac 0 + ENNReal.ofReal (1 - δ) • Measure.dirac 1) ^ p =
      δ * (‖c‖ * (Real.sqrt δ)⁻¹) ^ p := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← MeasureTheory.toReal_eLpNorm,
    MeasureTheory.eLpNorm_eq_eLpNorm' hp_ne0 hp_neTop Measurable.of_discrete.aestronglyMeasurable,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hlint :
      ∫⁻ x : Fin 2,
          ‖(if x = 0 then c * ((Real.sqrt δ)⁻¹ : ℂ) else 0)‖ₑ ^ p ∂
          (ENNReal.ofReal δ • Measure.dirac 0 + ENNReal.ofReal (1 - δ) • Measure.dirac 1) =
        ENNReal.ofReal δ * ‖c * ((Real.sqrt δ)⁻¹ : ℂ)‖ₑ ^ p := by
    simp [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      ENNReal.zero_rpow_of_pos hp]
  rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0.le, ← ENNReal.toReal_rpow, toReal_eNorm]
  congr 2
  simp [Complex.norm_real]

/-- **Sharpness of uniform boundedness**: for every `p > 0`, target probability `η > 0`, and
sample budget `m : ℕ`, there exist a probability measure `μ` on `Fin 2` and a measurable
orthonormal (hence Riesz with constants `(1, 1)` and Bessel with constant `1`) system
`D : Fin 1 → Fin 2 → ℂ` failing `IsUniformlyBoundedSystem` whose random `m`-sample `1`-sparse
$L_p$-universal discretization probability is strictly less than `η` (proved under standard Lean
axioms). -/
theorem exists_orthonormalSystem_random_discretization_lt {p η : ℝ} (hp : 0 < p) (hη : 0 < η)
    (m : ℕ) :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (D : Fin 1 → Fin 2 → ℂ),
      (∀ i, Measurable (D i)) ∧ IsOrthonormalSystem μ D ∧ IsRieszSystem μ D 1 1 ∧
        IsBesselSystem μ D 1 ∧ ¬ IsUniformlyBoundedSystem D ∧
        (Measure.pi fun _ : Fin m ↦ μ)
          {ξ : Fin m → Fin 2 | IsSparseLpUniversalDiscretization μ p D 1 ξ} <
            ENNReal.ofReal η := by
  set δ : ℝ := min (1 / 2) (η / (2 * ((m : ℝ) + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
  have hδ_lt_η : (m : ℝ) * δ < η := by
    have h1 : δ ≤ η / (2 * ((m : ℝ) + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have h2 : (m : ℝ) * δ ≤ (m : ℝ) * (η / (2 * ((m : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    have h3 : (m : ℝ) * (η / (2 * ((m : ℝ) + 1))) < η := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    exact lt_of_le_of_lt h2 h3
  let μ : Measure (Fin 2) :=
    ENNReal.ofReal δ • Measure.dirac 0 + ENNReal.ofReal (1 - δ) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hδ0.le (by linarith)]
    simp
  let D : Fin 1 → Fin 2 → ℂ := fun _ x ↦ if x = 0 then ((Real.sqrt δ)⁻¹ : ℂ) else 0
  have hD_meas : ∀ i, Measurable (D i) := fun _ ↦ Measurable.of_discrete
  have hO : IsOrthonormalSystem μ D := by
    intro J a
    by_cases h0 : (0 : Fin 1) ∈ J
    · have hJ : J = {0} := by
        ext j; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim j 0),
          fun hj ↦ (Finset.mem_singleton.mp hj) ▸ h0⟩
      subst hJ
      have hfun : (∑ j ∈ ({0} : Finset (Fin 1)), a j • D j) =
          fun x ↦ if x = 0 then a 0 * ((Real.sqrt δ)⁻¹ : ℂ) else 0 := by
        ext x; by_cases hx : x = 0 <;> simp [D, hx]
      rw [hfun, Finset.sum_singleton]
      have h2 := lpNorm_rpow_twoPoint_spike hδ0 (p := 2) (by norm_num) (a 0)
      have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      rw [htwo, Real.rpow_two, Real.rpow_two] at h2
      change MeasureTheory.lpNorm
        (fun x : Fin 2 ↦ if x = 0 then a 0 * ((Real.sqrt δ)⁻¹ : ℂ) else 0) 2
        (ENNReal.ofReal δ • Measure.dirac 0 + ENNReal.ofReal (1 - δ) • Measure.dirac 1) ^ 2 =
        ‖a 0‖ ^ 2
      rw [h2, mul_pow, inv_pow, Real.sq_sqrt hδ0.le]
      field_simp [hδ0.ne']
    · have hJ : J = ∅ := by
        ext j
        exact ⟨fun hj ↦ False.elim (h0 (Subsingleton.elim j 0 ▸ hj)),
          False.elim ∘ Finset.notMem_empty j⟩
      subst hJ
      simp [lpNorm_zero]
  have hNotUB : ¬ IsUniformlyBoundedSystem D := by
    intro hUB
    have h1 := hUB 0 0
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hsq_lt : Real.sqrt δ < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hnorm : ‖D 0 0‖ = (Real.sqrt δ)⁻¹ := by
      simp [D, Complex.norm_real]
    rw [hnorm] at h1
    have hlt : 1 < (Real.sqrt δ)⁻¹ := (one_lt_inv₀ hsq_pos).mpr hsq_lt
    linarith
  refine ⟨μ, hprob, D, hD_meas, hO, hO.isRieszSystem, hO.isBesselSystem, hNotUB, ?_⟩
  let ξ₁ : Fin m → Fin 2 := fun _ ↦ 1
  have hnot : ξ₁ ∉ {ξ : Fin m → Fin 2 | IsSparseLpUniversalDiscretization μ p D 1 ξ} := by
    intro hξ
    have hD0_mem : D 0 ∈ sparseSet D 1 := mem_sparseSet_of_one_le le_rfl 0
    have hlo := (hξ.2 (D 0) hD0_mem).1
    have hfun : D 0 = fun x ↦ if x = 0 then (1 : ℂ) * ((Real.sqrt δ)⁻¹ : ℂ) else 0 := by
      ext x; by_cases hx : x = 0 <;> simp [D, hx]
    have hlp : MeasureTheory.lpNorm (D 0) (ENNReal.ofReal p) μ ^ p =
        δ * (Real.sqrt δ)⁻¹ ^ p := by
      rw [hfun]
      simpa [μ] using lpNorm_rpow_twoPoint_spike hδ0 hp 1
    have hlp_pos : 0 < MeasureTheory.lpNorm (D 0) (ENNReal.ofReal p) μ ^ p := by
      rw [hlp]
      exact mul_pos hδ0 (Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hδ0)) p)
    have hsum0 : (1 / (m : ℝ)) * ∑ j : Fin m, ‖D 0 (ξ₁ j)‖ ^ p = 0 := by
      have hterm : ∀ j : Fin m, ‖D 0 (ξ₁ j)‖ ^ p = 0 := fun j ↦ by
        simp [D, ξ₁, Real.zero_rpow hp.ne']
      simp [hterm]
    linarith
  have hsub : {ξ : Fin m → Fin 2 | IsSparseLpUniversalDiscretization μ p D 1 ξ} ⊆
      ({ξ₁} : Set (Fin m → Fin 2))ᶜ := fun ξ hξ hEq ↦ hnot (hEq ▸ hξ)
  have hmeas_le : (Measure.pi fun _ : Fin m ↦ μ)
      {ξ : Fin m → Fin 2 | IsSparseLpUniversalDiscretization μ p D 1 ξ} ≤
      (Measure.pi fun _ : Fin m ↦ μ) ({ξ₁} : Set (Fin m → Fin 2))ᶜ :=
    measure_mono hsub
  have hsing : ({ξ₁} : Set (Fin m → Fin 2)) = Set.univ.pi fun _ : Fin m ↦ ({1} : Set (Fin 2)) := by
    ext ξ; simp [ξ₁, funext_iff]
  have hμ1 : μ ({1} : Set (Fin 2)) = ENNReal.ofReal (1 - δ) := by
    simp [μ]
  have hpi_sing : (Measure.pi fun _ : Fin m ↦ μ) ({ξ₁} : Set (Fin m → Fin 2)) =
      ENNReal.ofReal ((1 - δ) ^ m) := by
    rw [hsing, Measure.pi_pi]
    simp [hμ1, ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - δ)]
  have hcompl : (Measure.pi fun _ : Fin m ↦ μ) ({ξ₁} : Set (Fin m → Fin 2))ᶜ =
      ENNReal.ofReal (1 - (1 - δ) ^ m) := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton ξ₁), hpi_sing,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) m)]
  have hbern : 1 - (1 - δ) ^ m ≤ (m : ℝ) * δ := by
    have h := one_add_mul_le_pow (a := -δ) (by linarith) m
    have hsub_eq : (1 : ℝ) + (-δ) = 1 - δ := by ring
    rw [hsub_eq] at h
    linarith
  calc
    (Measure.pi fun _ : Fin m ↦ μ)
        {ξ : Fin m → Fin 2 | IsSparseLpUniversalDiscretization μ p D 1 ξ}
      ≤ ENNReal.ofReal (1 - (1 - δ) ^ m) := hcompl ▸ hmeas_le
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (lt_of_le_of_lt hbern hδ_lt_η)

section

universe w₁ w₂

/-- Non-degenerate universe-polymorphic joint-hypothesis non-vacuity check for all three
canonical published theorems in this module, realized by the two-point Walsh–Hadamard system on
`ULift.{w₁} (Fin 2)` indexed by `ULift.{w₂} (Fin 2)` (proved under standard Lean axioms). -/
example :
    ∃ (Ω : Type w₁) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (I : Type w₂) (_ : Fintype I) (D : I → Ω → ℂ),
      Fintype.card I = 2 ∧
      (∀ i, Measurable (D i)) ∧
      IsUniformlyBoundedSystem D ∧
      IsOrthonormalSystem μ D ∧
      IsRieszSystem μ D 1 1 ∧
      IsBesselSystem μ D 1 ∧
      (∀ {p ε : ℝ}, 0 < p → 0 ≤ ε →
        ∃ ξ : Fin 2 → Ω, IsSparseEpsLpUniversalDiscretization μ p ε D 2 ξ) ∧
      (∀ {p : ℝ}, 0 < p →
        ∀ ξ : Fin 1 → Ω, ¬ IsSparseLpUniversalDiscretization μ p D 2 ξ) := by
  let _ : MeasurableSpace (ULift.{w₁} (Fin 2)) := ⊤
  have _ : DiscreteMeasurableSpace (ULift.{w₁} (Fin 2)) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (ULift.{w₁} (Fin 2)) :=
    ((Fintype.card (ULift.{w₁} (Fin 2)) : ℝ≥0∞)⁻¹ • Measure.count)
  have hcardΩ : Fintype.card (ULift.{w₁} (Fin 2)) = 2 := by simp
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change ((Fintype.card (ULift.{w₁} (Fin 2)) : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ]
    simp only [Set.Finite.toFinset_univ, Finset.card_univ, hcardΩ, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let D : ULift.{w₂} (Fin 2) → ULift.{w₁} (Fin 2) → ℂ := fun i x ↦
    if i.down = 0 then 1 else if x.down = 0 then 1 else -1
  have hD_meas : ∀ i, Measurable (D i) := fun _ ↦ Measurable.of_discrete
  have hD_ub : IsUniformlyBoundedSystem D := fun i x ↦ by
    by_cases hi : i.down = 0
    · simp [D, hi]
    · by_cases hx : x.down = 0 <;> simp [D, hi, hx]
  have hO : IsOrthonormalSystem μ D := by
    intro J a
    have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : ULift.{w₂} (Fin 2) → M),
        ∑ j ∈ J, f j =
          (if ULift.up (0 : Fin 2) ∈ J then f (ULift.up 0) else 0) +
          (if ULift.up (1 : Fin 2) ∈ J then f (ULift.up 1) else 0) := by
      intro M _ f
      have h1 : ∑ j ∈ J, f j = ∑ j ∈ J, if j ∈ J then f j else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      have h2 := Finset.sum_subset (Finset.subset_univ J)
        (f := fun j ↦ if j ∈ J then f j else 0) (fun j _ hj ↦ by simp [hj])
      rw [h1, h2, ← Equiv.sum_comp Equiv.ulift.symm, Fin.sum_univ_two]
      rfl
    set c₀ : ℂ := if ULift.up (0 : Fin 2) ∈ J then a (ULift.up 0) else 0
    set c₁ : ℂ := if ULift.up (1 : Fin 2) ∈ J then a (ULift.up 1) else 0
    have hsum_f : ∀ x : ULift.{w₁} (Fin 2),
        (∑ j ∈ J, a j • D j) x =
          if x.down = 0 then c₀ + c₁ else c₀ - c₁ := by
      intro x
      rw [Finset.sum_apply, hsplit (fun j ↦ (a j • D j) x)]
      have hD0 : D (ULift.up 0) x = 1 := by simp [D]
      have hD1 : D (ULift.up 1) x = if x.down = 0 then 1 else -1 := by simp [D]
      by_cases hx : x.down = 0
      · simp only [hx, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hD0, hD1, mul_one, c₀, c₁]
      · simp only [hx, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hD0, hD1, mul_one, c₀, c₁]
        split_ifs <;> ring
    have hsum_coeff : ∑ j ∈ J, ‖a j‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := by
      rw [hsplit (fun j ↦ ‖a j‖ ^ 2)]
      simp only [c₀, c₁]
      split_ifs <;> simp
    have hlp := lpNorm_rpow_uniformCount (Ω := ULift.{w₁} (Fin 2)) (p := 2) (by norm_num)
      (∑ j ∈ J, a j • D j)
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [htwo, Real.rpow_two] at hlp
    rw [hlp, hcardΩ, hsum_coeff]
    have hsumΩ : ∑ x : ULift.{w₁} (Fin 2), ‖(∑ j ∈ J, a j • D j) x‖ ^ (2 : ℝ) =
        ‖c₀ + c₁‖ ^ 2 + ‖c₀ - c₁‖ ^ 2 := by
      rw [← Equiv.sum_comp Equiv.ulift.symm, Fin.sum_univ_two]
      simp [hsum_f]
    rw [hsumΩ]
    have hpar : ‖c₀ + c₁‖ ^ 2 + ‖c₀ - c₁‖ ^ 2 = 2 * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [hpar]
    push_cast
    ring
  have hR : IsRieszSystem μ D 1 1 := hO.isRieszSystem
  have hB : IsBesselSystem μ D 1 := hO.isBesselSystem
  refine ⟨ULift.{w₁} (Fin 2), inferInstance, μ, hprob, ULift.{w₂} (Fin 2), inferInstance, D,
    by simp, hD_meas, hD_ub, hO, hR, hB, ?_, ?_⟩
  · intro p ε hp hε
    let e : Fin (Fintype.card (ULift.{w₁} (Fin 2))) ≃ ULift.{w₁} (Fin 2) :=
      (Fin.castOrderIso hcardΩ).toEquiv.trans Equiv.ulift.symm
    have he := isSparseEpsLpUniversalDiscretization_uniformCount_equiv hp hε D 2 e
    refine ⟨fun j ↦ e (Fin.cast hcardΩ.symm j), by decide, fun f hf ↦ ?_⟩
    have hsum_eq : ∑ j : Fin 2, ‖f (e (Fin.cast hcardΩ.symm j))‖ ^ p =
        ∑ j : Fin (Fintype.card (ULift.{w₁} (Fin 2))), ‖f (e j)‖ ^ p :=
      Equiv.sum_comp (Fin.castOrderIso hcardΩ.symm).toEquiv (fun j ↦ ‖f (e j)‖ ^ p)
    have hcast : (Fintype.card (ULift.{w₁} (Fin 2)) : ℝ) = (2 : ℕ) := by exact_mod_cast hcardΩ
    simpa only [hsum_eq, ← hcast] using he.2 f hf
  · intro p hp ξ
    exact not_isSparseLpUniversalDiscretization_of_lt_sparsity hD_ub hB hp (by omega)
      (by simp) ξ

end

end PaperLib.MeasureTheory
