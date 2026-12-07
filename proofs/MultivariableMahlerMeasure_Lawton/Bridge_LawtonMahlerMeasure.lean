import PaperLib.NumberTheory.MahlerMeasure.BoydLawton
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Bridge: PaperLib (`NumberTheory.MahlerMeasure.BoydLawton`) -> FormalConjectures/Wikipedia/MultivariableMahlerMeasure

This file reproduces verbatim all definitions and the target theorem statement from
`FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean` (and its `FormalConjecturesForMathlib`
helpers `torusPoint` and `logMahlerMeasure`) and proves:
- `MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit`
  (`@[category research solved, AMS 11]`, UNLINKED, 0 open PRs!)

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory MvPolynomial AddCircle UnitAddTorus
open scoped Topology

-- ============================================================================
-- Verbatim definitions from FormalConjecturesForMathlib/Analysis/MvPolynomial/MahlerMeasure.lean
-- ============================================================================

noncomputable def torusPoint {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (2 * Real.pi * θ j * Complex.I)

noncomputable def fcLogMahlerMeasure {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : ℝ :=
  ∫ θ in Set.Icc (0 : Fin n → ℝ) 1, Real.log ‖MvPolynomial.eval (torusPoint θ) P‖

namespace MultivariableMahlerMeasure

-- ============================================================================
-- Verbatim definitions from FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean
-- ============================================================================

noncomputable def univariateSpecLogMahler {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (r : Fin n → ℤ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, Real.log ‖MvPolynomial.eval (torusPoint (fun j ↦ (r j : ℝ) * t)) P‖

def HasNoShortRelation {n : ℕ} (B : ℕ) (r : Fin n → ℤ) : Prop :=
  ∀ s : Fin n → ℤ, s ≠ 0 → ∑ j, s j * r j = 0 → ∃ j, (B : ℤ) < |s j|

-- ============================================================================
-- Bridge lemmas between FormalConjectures and PaperLib.NumberTheory.MahlerMeasure.BoydLawton
-- ============================================================================

private lemma fourier_one_coe (x : ℝ) :
    (fourier (T := (1 : ℝ)) 1 (x : UnitAddCircle) : ℂ) =
      Complex.exp (2 * Real.pi * x * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma toUnitAddTorus_eval_eq {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (θ : Fin n → ℝ) :
    MvPolynomial.toUnitAddTorus (Fin n) P (fun j ↦ (θ j : UnitAddCircle)) =
      MvPolynomial.eval (torusPoint θ) P := by
  rw [MvPolynomial.toUnitAddTorus_apply]
  have hfun : (fun j : Fin n ↦ (fourier (T := (1 : ℝ)) 1 (θ j : UnitAddCircle) : ℂ)) =
      torusPoint θ := funext fun j ↦ fourier_one_coe (θ j)
  exact congrArg (fun f ↦ MvPolynomial.eval f P) hfun

private lemma toUnitAddTorus_curve_eq {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (r : Fin n → ℤ) (t : ℝ) :
    MvPolynomial.toUnitAddTorus (Fin n) P (MvPolynomial.unitAddCircleCurve r (t : UnitAddCircle)) =
      MvPolynomial.eval (torusPoint (fun j ↦ (r j : ℝ) * t)) P := by
  have hcur : MvPolynomial.unitAddCircleCurve r (t : UnitAddCircle) =
      fun j ↦ (((r j : ℝ) * t : ℝ) : UnitAddCircle) := by
    ext j
    simp [MvPolynomial.unitAddCircleCurve_apply]
  rw [hcur, toUnitAddTorus_eval_eq]

private lemma univariateSpecLogMahler_eq_integral_circle {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (r : Fin n → ℤ) :
    univariateSpecLogMahler P r =
      ∫ θ : UnitAddCircle,
        Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) P (MvPolynomial.unitAddCircleCurve r θ)‖ := by
  unfold univariateSpecLogMahler
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h1 : (∫ t in Set.Ioc (0 : ℝ) 1,
      Real.log ‖MvPolynomial.eval (torusPoint (fun j ↦ (r j : ℝ) * t)) P‖) =
      ∫ t in Set.Ioc (0 : ℝ) (0 + 1),
        Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) P
          (MvPolynomial.unitAddCircleCurve r (t : UnitAddCircle))‖ := by
    rw [zero_add]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [toUnitAddTorus_curve_eq]
  rw [h1]
  exact AddCircle.integral_preimage (T := (1 : ℝ)) 0
    (fun θ : UnitAddCircle ↦
      Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) P (MvPolynomial.unitAddCircleCurve r θ)‖)

private lemma fcLogMahlerMeasure_eq_paperlib {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    fcLogMahlerMeasure P = P.logMahlerMeasure := by
  unfold fcLogMahlerMeasure
  rw [MvPolynomial.logMahlerMeasure_def]
  have hpre : (∫ θ : UnitAddTorus (Fin n), Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) P θ‖) =
      ∫ θ in {θ : Fin n → ℝ | ∀ i, θ i ∈ Set.Ioc (0 : ℝ) (0 + 1)},
        Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) P (fun i ↦ (θ i : UnitAddCircle))‖ := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.integral_preimage
      (fun θ : UnitAddTorus (Fin n) ↦ Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) P θ‖) 0
  rw [hpre]
  have hIcc_pi : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext θ; simp [Pi.le_def]
  have hIoc_pi : {θ : Fin n → ℝ | ∀ i, θ i ∈ Set.Ioc (0 : ℝ) (0 + 1)} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) 1) := by
    ext θ; simp [zero_add]
  have hIcc_ae : (Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) : Set (Fin n → ℝ)) =ᵐ[volume]
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.ae_eq_set_pi fun _ _ ↦ MeasureTheory.Ioc_ae_eq_Icc.symm
  rw [hIcc_pi, hIoc_pi, MeasureTheory.setIntegral_congr_set hIcc_ae]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun θ _ ↦ ?_
  rw [toUnitAddTorus_eval_eq]

private lemma le_boydHeight_of_hasNoShortRelation {n : ℕ} {B : ℕ} {r : Fin n → ℤ}
    (h : HasNoShortRelation B r) : ((B + 1 : ℕ) : ℕ∞) ≤ MvPolynomial.boydHeight r := by
  rw [MvPolynomial.le_boydHeight_iff]
  intro s hs hdot
  obtain ⟨j, hj⟩ := h s hs hdot
  rw [← Int.natCast_natAbs] at hj
  have h1 : B + 1 ≤ (s j).natAbs := by omega
  exact h1.trans (MvPolynomial.natAbs_le_intVecSupNorm s j)

-- ============================================================================
-- Target theorem (verbatim signature from FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean)
-- ============================================================================

theorem lawton_multivariable_mahler_measure_limit {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (hP : P ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ r : Fin n → ℤ, HasNoShortRelation B r →
      |univariateSpecLogMahler P r - fcLogMahlerMeasure P| < ε := by
  have htend := MvPolynomial.tendsto_integral_log_norm_unitAddCircleCurve hP
  obtain ⟨N, hN⟩ := (MvPolynomial.tendsto_boydHeightFilter_iff.mp htend) ε hε
  refine ⟨N, fun r hr ↦ ?_⟩
  have hbh : (N : ℕ∞) ≤ MvPolynomial.boydHeight r :=
    (Nat.cast_le.mpr (Nat.le_succ N)).trans (le_boydHeight_of_hasNoShortRelation hr)
  have hdist := hN r hbh
  rw [Real.dist_eq] at hdist
  rwa [univariateSpecLogMahler_eq_integral_circle, fcLogMahlerMeasure_eq_paperlib]

end MultivariableMahlerMeasure

#print axioms MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit
