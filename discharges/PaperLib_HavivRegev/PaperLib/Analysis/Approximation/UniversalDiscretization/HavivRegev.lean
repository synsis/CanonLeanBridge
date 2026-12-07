/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.Approximation.UniversalDiscretization.BesselLayerA
import PaperLib.Analysis.Approximation.UniversalDiscretization.HavivRegevConcentration

/-!
# Bourgain and Haviv–Regev $L_2$-Universal Discretization for Orthonormal Systems

Proves the Bourgain (2014) / Haviv–Regev (2017) $L_2$-universal sampling discretization theorem
for finite measurable uniformly bounded orthonormal systems on general probability spaces directly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `haviv_regev_orthonormal_l2_discretization_proved`
  (in `PaperLib.Analysis.Approximation.UniversalDiscretization`):
  there exists an explicit universal constant `C = 10 ^ 14 > 0` such that for any probability
  space `(Ω, μ)`, any finite measurable uniformly bounded orthonormal system `D : I → Ω → ℂ`,
  and any `1 ≤ u ≤ |I|` and `m ≥ C * u * (log (2 * u)) ^ 2 * log (max 2 |I|)`, there exists
  `ξ : Fin m → Ω` satisfying `IsSparseLpUniversalDiscretization μ 2 D u ξ`.

The proof avoids $\ell_\infty^m$-chaining and its extra $\log m$ factor by combining simultaneous
exceptional-set Maurey approximation
(`PaperLib.Analysis.Approximation.UniversalDiscretization.exists_simultaneous_maurey_word`),
finite clipped first-crossing energy layers indexed by word prefixes, and mixed
multiplicative-additive Bernstein/Chernoff concentration on `Measure.pi`
(`PaperLib.Analysis.Approximation.UniversalDiscretization.measure_pi_mixed_tail_le`).

## References

* J. Bourgain, *An improved estimate in the restricted isometry problem*, Lecture Notes in Math.
  **2116** (2014), 65–70 (DOI `10.1007/978-3-319-09477-9_5`).
* I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices*,
  Lecture Notes in Math. **2169** (2017), 163–179, Theorem 4.5
  (DOI `10.1007/978-3-319-45282-1_11`).
-/

public section

noncomputable section

open MeasureTheory PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.Analysis.Approximation.UniversalDiscretization

/-! ### 1. Finite Clipped First-Crossing Layer Classes -/

section ClippedLayers

/-- Dyadic threshold `t_i = 2 ^ (-i)`. -/
private def tScale (i : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ i

private lemma tScale_pos (i : ℕ) : 0 < tScale i := by
  unfold tScale; positivity

private lemma tScale_sq (i : ℕ) : (tScale i) ^ 2 = ((4 : ℝ)⁻¹) ^ i := by
  unfold tScale
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma tScale_succ (i : ℕ) : tScale i = 2 * tScale (i + 1) := by
  unfold tScale
  rw [pow_succ]
  ring

private lemma tScale_le_one (i : ℕ) : tScale i ≤ 1 := by
  unfold tScale
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Finite prefix of atom words at scales `0, ..., i`. -/
private abbrev WordPrefix (I : Type*) (k : ℕ → ℕ) (i : ℕ) :=
  (j : Fin (i + 1)) → (Fin (k j.val) → AtomIdx I)

/-- First-crossing set `B_i(π) = {ω | |g_i(ω)| ≥ t_i ∧ ∀ j < i, |g_j(ω)| < t_j}`. -/
private def layerSet {Ω I : Type*} (D : I → Ω → ℂ) (k : ℕ → ℕ) (i : ℕ)
    (π : WordPrefix I k i) : Set Ω :=
  {ω | tScale i ≤ ‖wordAvg D (π ⟨i, Nat.lt_succ_self i⟩) ω‖ ∧
    ∀ j : Fin i, ‖wordAvg D (π ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ω‖ < tScale j.val}

/-- Clipped energy layer `h_i(π) = 1_{B_i(π)} * min(|g_i|^2, 9 * t_i^2)`. -/
private def layerFun {Ω I : Type*} (D : I → Ω → ℂ) (k : ℕ → ℕ) (i : ℕ)
    (π : WordPrefix I k i) : Ω → ℝ :=
  (layerSet D k i π).indicator
    (fun ω ↦ min (‖wordAvg D (π ⟨i, Nat.lt_succ_self i⟩) ω‖ ^ 2) (9 * (tScale i) ^ 2))

private lemma measurableSet_layerSet {Ω I : Type*} [MeasurableSpace Ω] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (k : ℕ → ℕ) (i : ℕ) (π : WordPrefix I k i) :
    MeasurableSet (layerSet D k i π) := by
  have h1 : MeasurableSet {ω | tScale i ≤ ‖wordAvg D (π ⟨i, Nat.lt_succ_self i⟩) ω‖} :=
    measurableSet_le measurable_const (measurable_wordAvg hD_meas _).norm
  have h2 : MeasurableSet
      {ω | ∀ j : Fin i, ‖wordAvg D (π ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ω‖ < tScale j.val} := by
    have heq :
        {ω | ∀ j : Fin i, ‖wordAvg D (π ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ω‖ < tScale j.val} =
          ⋂ j : Fin i,
            {ω | ‖wordAvg D (π ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ω‖ < tScale j.val} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_wordAvg hD_meas _).norm measurable_const
  exact h1.inter h2

private lemma measurable_layerFun {Ω I : Type*} [MeasurableSpace Ω] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (k : ℕ → ℕ) (i : ℕ) (π : WordPrefix I k i) :
    Measurable (layerFun D k i π) :=
  (((measurable_wordAvg hD_meas _).norm.pow_const 2).min measurable_const).indicator
    (measurableSet_layerSet hD_meas k i π)

private lemma layerFun_nonneg {Ω I : Type*} (D : I → Ω → ℂ) (k : ℕ → ℕ) (i : ℕ)
    (π : WordPrefix I k i) (ω : Ω) : 0 ≤ layerFun D k i π ω := by
  unfold layerFun
  by_cases h : ω ∈ layerSet D k i π
  · rw [Set.indicator_of_mem h]
    exact le_min (sq_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem h]

private lemma layerFun_le {Ω I : Type*} (D : I → Ω → ℂ) (k : ℕ → ℕ) (i : ℕ)
    (π : WordPrefix I k i) (ω : Ω) : layerFun D k i π ω ≤ 9 * ((4 : ℝ)⁻¹) ^ i := by
  unfold layerFun
  rw [← tScale_sq]
  by_cases h : ω ∈ layerSet D k i π
  · rw [Set.indicator_of_mem h]
    exact min_le_right _ _
  · rw [Set.indicator_of_notMem h]
    positivity

private lemma card_wordPrefix (I : Type*) [Fintype I] (k : ℕ → ℕ) (i : ℕ) :
    Fintype.card (WordPrefix I k i) =
      (4 * Fintype.card I + 1) ^ (∑ j : Fin (i + 1), k j.val) := by
  unfold WordPrefix
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_fin, card_atomIdx, Finset.prod_pow_eq_pow_sum]

/-- Prefix restriction of a full word sequence `W : (j : Fin (L + 1)) → (Fin (k j.val) → AtomIdx I)`
to scales `0, ..., i`. -/
private def prefixOf {I : Type*} {k : ℕ → ℕ} {L : ℕ}
    (W : (j : Fin (L + 1)) → (Fin (k j.val) → AtomIdx I)) (i : Fin (L + 1)) :
    WordPrefix I k i.val :=
  fun j ↦ W ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)⟩

private lemma pairwiseDisjoint_layerSet {Ω I : Type*} (D : I → Ω → ℂ) (k : ℕ → ℕ) {L : ℕ}
    (W : (j : Fin (L + 1)) → (Fin (k j.val) → AtomIdx I))
    {i₁ i₂ : Fin (L + 1)} (hne : i₁ ≠ i₂) :
    Disjoint (layerSet D k i₁.val (prefixOf W i₁)) (layerSet D k i₂.val (prefixOf W i₂)) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hlt2 := h2.2 ⟨i₁.val, hlt⟩
    have hge1 := h1.1
    dsimp [prefixOf] at hlt2 hge1
    linarith
  · have hlt1 := h1.2 ⟨i₂.val, hgt⟩
    have hge2 := h2.1
    dsimp [prefixOf] at hlt1 hge2
    linarith

end ClippedLayers

/-! ### 2. Finite Union Bound for One Universal Concentrating Sample Tuple -/

section UniversalSampleTuple

private lemma exp_neg_two_le_quarter : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
  have he2 : (4 : ℝ) ≤ Real.exp (2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact he2)

private lemma four_pow_ge_succ (i : ℕ) : (i : ℝ) + 1 ≤ (4 : ℝ) ^ i := by
  induction i with
  | zero => norm_num
  | succ j ih =>
    push_cast
    rw [pow_succ]
    nlinarith [show (1 : ℝ) ≤ (4 : ℝ) ^ j by exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)]

private lemma sum_two_exp_neg_two_four_pow_lt_one (L : ℕ) :
    (∑ i : Fin (L + 1), 2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) < 1 := by
  have hterm : ∀ i : Fin (L + 1),
      2 * Real.exp (-2 * (4 : ℝ) ^ i.val) ≤ 2 * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i.val := by
    intro i
    have h4 : (i.val : ℝ) + 1 ≤ (4 : ℝ) ^ i.val := four_pow_ge_succ i.val
    have hexp1 : Real.exp (-2 * (4 : ℝ) ^ i.val) ≤ Real.exp (-2 * ((i.val : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-2 * ((i.val : ℝ) + 1)) = Real.exp (-2) * (Real.exp (-2)) ^ i.val := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hpow : (Real.exp (-2)) ^ i.val ≤ (1 / 4 : ℝ) ^ i.val :=
      pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_le_quarter i.val
    have hmul : Real.exp (-2) * (Real.exp (-2)) ^ i.val ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i.val :=
      mul_le_mul exp_neg_two_le_quarter hpow (pow_nonneg (Real.exp_pos _).le _) (by norm_num)
    linarith [hexp1, hexp2, hmul]
  have hsum_le :
      (∑ i : Fin (L + 1), 2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) ≤
        (1 / 2 : ℝ) * ∑ i : Fin (L + 1), (1 / 4 : ℝ) ^ i.val := by
    calc
      ∑ i : Fin (L + 1), 2 * Real.exp (-2 * (4 : ℝ) ^ i.val)
        ≤ ∑ i : Fin (L + 1), (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ i.val :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hterm i]
      _ = (1 / 2 : ℝ) * ∑ i : Fin (L + 1), (1 / 4 : ℝ) ^ i.val := (Finset.mul_sum _ _ _).symm
  have hgeom : ∑ i : Fin (L + 1), (1 / 4 : ℝ) ^ i.val ≤ 1 / (1 - (1 / 4 : ℝ)) :=
    geom_sum_fin_le (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (L + 1)
  linarith

/-- **Existence of a single sample tuple concentrating all finite clipped layers**:
under `144 * (L + 1) / η * (Λ + 2) ≤ m` and `|WordPrefix I k i| ≤ exp (Λ * 4^i)`, there exists
`ξ : Fin m → Ω` satisfying the mixed `(1/16, η / (L + 1))` concentration inequality simultaneously
for every scale `i ≤ L` and every prefix `π : WordPrefix I k i`. -/
private theorem exists_concentrating_sample_tuple {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype I] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) {L m : ℕ} (hm : 1 ≤ m) {η Λ : ℝ}
    (hη : 0 < η) (hΛ : 0 ≤ Λ) (k : ℕ → ℕ)
    (hcard : ∀ i : Fin (L + 1),
      (Fintype.card (WordPrefix I k i.val) : ℝ) ≤ Real.exp (Λ * (4 : ℝ) ^ i.val))
    (hm_ge : 144 * ((L + 1 : ℕ) : ℝ) / η * (Λ + 2) ≤ (m : ℝ)) :
    ∃ ξ : Fin m → Ω,
      ∀ (i : Fin (L + 1)) (π : WordPrefix I k i.val),
        |(m : ℝ)⁻¹ * (∑ r : Fin m, layerFun D k i.val π (ξ r)) -
            ∫ ω, layerFun D k i.val π ω ∂μ| ≤
          (1 / 16 : ℝ) * (∫ ω, layerFun D k i.val π ω ∂μ) + η / ((L + 1 : ℕ) : ℝ) := by
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ
  let bad : (i : Fin (L + 1)) → WordPrefix I k i.val → Set (Fin m → Ω) := fun i π ↦
    {ξ | (1 / 16 : ℝ) * (∫ ω, layerFun D k i.val π ω ∂μ) + η / ((L + 1 : ℕ) : ℝ) <
      |(m : ℝ)⁻¹ * (∑ r : Fin m, layerFun D k i.val π (ξ r)) -
        ∫ ω, layerFun D k i.val π ω ∂μ|}
  let Bad : Set (Fin m → Ω) := ⋃ (i : Fin (L + 1)) (π : WordPrefix I k i.val), bad i π
  have hlevel : ∀ i : Fin (L + 1),
      μ_pi (⋃ π : WordPrefix I k i.val, bad i π) ≤
        ENNReal.ofReal (2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) := by
    intro i
    have hB_pos : (0 : ℝ) < 9 * ((4 : ℝ)⁻¹) ^ i.val := by positivity
    have hsingle : ∀ π : WordPrefix I k i.val,
        μ_pi (bad i π) ≤
          ENNReal.ofReal (2 * Real.exp (-(Λ + 2) * (4 : ℝ) ^ i.val)) := by
      intro π
      have hconc := measure_pi_mixed_tail_le μ
        (measurable_layerFun hD_meas k i.val π)
        (layerFun_nonneg D k i.val π)
        (layerFun_le D k i.val π)
        hB_pos (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2) hm
        (d := η / ((L + 1 : ℕ) : ℝ))
      refine hconc.trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hn_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      have harg :
          -(m : ℝ) * (1 / 16 : ℝ) * (η / ((L + 1 : ℕ) : ℝ)) / (9 * ((4 : ℝ)⁻¹) ^ i.val) =
            -((m : ℝ) * η / (144 * ((L + 1 : ℕ) : ℝ))) * (4 : ℝ) ^ i.val := by
        rw [inv_pow]
        field_simp [hn_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 4) i.val).ne']
        ring
      rw [harg]
      have hfac : Λ + 2 ≤ (m : ℝ) * η / (144 * ((L + 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 144 * ((L + 1 : ℕ) : ℝ) * (Λ + 2) ≤ (m : ℝ) * η := by
          have := mul_le_mul_of_nonneg_right hm_ge hη.le
          have hrew : 144 * ((L + 1 : ℕ) : ℝ) / η * (Λ + 2) * η =
              144 * ((L + 1 : ℕ) : ℝ) * (Λ + 2) := by field_simp [hη.ne']
          linarith
        linarith
      have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ i.val := by positivity
      nlinarith
    calc
      μ_pi (⋃ π : WordPrefix I k i.val, bad i π)
        ≤ ∑ π : WordPrefix I k i.val, μ_pi (bad i π) := measure_iUnion_fintype_le μ_pi _
      _ ≤ ∑ _π : WordPrefix I k i.val,
            ENNReal.ofReal (2 * Real.exp (-(Λ + 2) * (4 : ℝ) ^ i.val)) :=
          Finset.sum_le_sum fun π _ ↦ hsingle π
      _ = ENNReal.ofReal ((Fintype.card (WordPrefix I k i.val) : ℝ) *
            (2 * Real.exp (-(Λ + 2) * (4 : ℝ) ^ i.val))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            (Fintype.card (WordPrefix I k i.val) : ℝ) *
                (2 * Real.exp (-(Λ + 2) * (4 : ℝ) ^ i.val))
              ≤ Real.exp (Λ * (4 : ℝ) ^ i.val) *
                  (2 * Real.exp (-(Λ + 2) * (4 : ℝ) ^ i.val)) :=
                mul_le_mul_of_nonneg_right (hcard i) (by positivity)
            _ = 2 * (Real.exp (Λ * (4 : ℝ) ^ i.val) * Real.exp (-(Λ + 2) * (4 : ℝ) ^ i.val)) := by
                ring
            _ = 2 * Real.exp (-2 * (4 : ℝ) ^ i.val) := by
                rw [← Real.exp_add]; congr 2; ring
  have hBad_lt : μ_pi Bad < 1 := by
    have hle : μ_pi Bad ≤
        ENNReal.ofReal (∑ i : Fin (L + 1), 2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) := by
      calc
        μ_pi Bad
          ≤ ∑ i : Fin (L + 1), μ_pi (⋃ π : WordPrefix I k i.val, bad i π) :=
            measure_iUnion_fintype_le μ_pi _
        _ ≤ ∑ i : Fin (L + 1), ENNReal.ofReal (2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) :=
            Finset.sum_le_sum fun i _ ↦ hlevel i
        _ = ENNReal.ofReal (∑ i : Fin (L + 1), 2 * Real.exp (-2 * (4 : ℝ) ^ i.val)) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity).symm
    refine lt_of_le_of_lt hle ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (sum_two_exp_neg_two_four_pow_lt_one L)
  have hcompl_ne : (Badᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, measure_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  rcases hcompl_ne with ⟨ξ, hξ⟩
  refine ⟨ξ, fun i π ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  exact hξ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨π, hgt⟩⟩)

end UniversalSampleTuple

/-! ### 3. Deterministic Layer Transfer to All `ℓ₁`-Bounded Combinations -/

section LayerTransfer

private lemma norm_sum_c_mul_D_le_one {Ω I : Type*} [Fintype I] {D : I → Ω → ℂ}
    (hD_ub : IsUniformlyBoundedSystem D) {c : I → ℂ} (hc : ∑ j : I, ‖c j‖ ≤ 1) (ω : Ω) :
    ‖∑ j : I, c j * D j ω‖ ≤ 1 := by
  calc
    ‖∑ j : I, c j * D j ω‖
      ≤ ∑ j : I, ‖c j * D j ω‖ := norm_sum_le _ _
    _ = ∑ j : I, ‖c j‖ * ‖D j ω‖ := by simp_rw [norm_mul]
    _ ≤ ∑ j : I, ‖c j‖ * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hD_ub j ω) (norm_nonneg _)
    _ ≤ 1 := by simpa using hc

/-- Deterministic approximation transfer: if `ξ` concentrates all clipped layers `(i, π)` at
precision `(1/16, η / (L + 1))`, and the scale parameters satisfy `4⁻¹ ^ L ≤ η` and the pointwise
Maurey tail condition at every scale `i ≤ L`, then every `f = ∑ c_j D_j` with `∑ ‖c_j‖ ≤ 1`
satisfies `|(1/m) ∑ |f(ξ_r)|^2 - ∫ |f|^2 dμ| ≤ (1/4) ∫ |f|^2 dμ + 8 η`. -/
private theorem l1_bounded_discretization_of_concentrating_tuple {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype I] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (hD_ub : IsUniformlyBoundedSystem D)
    {L m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (hL_eta : ((4 : ℝ)⁻¹) ^ L ≤ η)
    (k : ℕ → ℕ)
    (hk_pos : ∀ i : Fin (L + 1), 1 ≤ k i.val)
    (hk_tail : ∀ i : Fin (L + 1),
      4 * Real.exp (-(k i.val : ℝ) * ((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64) ≤
        η / (18 * ((L + 1 : ℕ) : ℝ)))
    (ξ : Fin m → Ω)
    (hξ : ∀ (i : Fin (L + 1)) (π : WordPrefix I k i.val),
      |(m : ℝ)⁻¹ * (∑ r : Fin m, layerFun D k i.val π (ξ r)) -
          ∫ ω, layerFun D k i.val π ω ∂μ| ≤
        (1 / 16 : ℝ) * (∫ ω, layerFun D k i.val π ω ∂μ) + η / ((L + 1 : ℕ) : ℝ))
    {c : I → ℂ} (hc : ∑ j : I, ‖c j‖ ≤ 1) :
    let f : Ω → ℂ := fun ω ↦ ∑ j : I, c j * D j ω
    |(m : ℝ)⁻¹ * (∑ r : Fin m, ‖f (ξ r)‖ ^ 2) - ∫ ω, ‖f ω‖ ^ 2 ∂μ| ≤
      (1 / 4 : ℝ) * (∫ ω, ‖f ω‖ ^ 2 ∂μ) + 8 * η := by
  intro f
  set n : ℕ := L + 1
  set ρ : ℝ := η / (9 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hρ_half : η / (18 * (n : ℝ)) = ρ / 2 := by dsimp [ρ]; ring
  have hchoose : ∀ i : Fin n,
      ∃ word : Fin (k i.val) → AtomIdx I,
        let E : Set Ω := {ω | (1 / 100 : ℝ) * tScale i.val < ‖wordAvg D word ω - f ω‖}
        μ.real E ≤ ρ ∧ (m : ℝ)⁻¹ * (∑ r : Fin m, if ξ r ∈ E then (1 : ℝ) else 0) ≤ ρ := by
    intro i
    exact exists_simultaneous_maurey_word μ hD_meas hD_ub hc hm (hk_pos i) ξ
      (mul_nonneg (by norm_num) (tScale_pos i.val).le) (by simpa only [hρ_half] using hk_tail i)
  choose W hW using hchoose
  let E_of : Fin n → Set Ω := fun i ↦
    {ω | (1 / 100 : ℝ) * tScale i.val < ‖wordAvg D (W i) ω - f ω‖}
  let E : Set Ω := ⋃ i : Fin n, E_of i
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hD_meas j)
  have hE_of_meas : ∀ i : Fin n, MeasurableSet (E_of i) := fun i ↦
    measurableSet_lt measurable_const (((measurable_wordAvg hD_meas (W i)).sub hf_meas).norm)
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion hE_of_meas
  have hμE_le : μ.real E ≤ η / 9 := by
    have h1 : μ E ≤ ∑ i : Fin n, μ (E_of i) := measure_iUnion_fintype_le μ E_of
    have h2 : μ.real E ≤ ∑ i : Fin n, μ.real (E_of i) := by
      have hsum_ne : ∑ i : Fin n, μ (E_of i) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (E_of i)
      have hto := ENNReal.toReal_mono hsum_ne h1
      rwa [ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (E_of i)] at hto
    have h3 : ∑ i : Fin n, μ.real (E_of i) ≤ (n : ℝ) * ρ := by
      calc
        ∑ i : Fin n, μ.real (E_of i) ≤ ∑ _i : Fin n, ρ :=
          Finset.sum_le_sum fun i _ ↦ (hW i).1
        _ = (n : ℝ) * ρ := by simp
    have h4 : (n : ℝ) * ρ = η / 9 := by dsimp [ρ]; field_simp [hn_pos.ne']
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hξE_le : (m : ℝ)⁻¹ * (∑ r : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (ξ r)) ≤ η / 9 := by
    have hpt : ∀ r : Fin m,
        E.indicator (fun _ ↦ (1 : ℝ)) (ξ r) ≤
          ∑ i : Fin n, if ξ r ∈ E_of i then (1 : ℝ) else 0 := by
      intro r
      by_cases hmem : ξ r ∈ E
      · rw [Set.indicator_of_mem hmem]
        rcases Set.mem_iUnion.mp hmem with ⟨i₀, hi₀⟩
        have hle := Finset.single_le_sum
          (f := fun i : Fin n ↦ if ξ r ∈ E_of i then (1 : ℝ) else 0)
          (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        simpa [hi₀] using hle
      · rw [Set.indicator_of_notMem hmem]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    calc
      (m : ℝ)⁻¹ * (∑ r : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (ξ r))
        ≤ (m : ℝ)⁻¹ * ∑ r : Fin m, ∑ i : Fin n, if ξ r ∈ E_of i then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpt r) (inv_nonneg.mpr hm_pos.le)
      _ = ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ r : Fin m, if ξ r ∈ E_of i then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _i : Fin n, ρ := Finset.sum_le_sum fun i _ ↦ (hW i).2
      _ = (n : ℝ) * ρ := by simp
      _ = η / 9 := by dsimp [ρ]; field_simp [hn_pos.ne']
  let h_of : Fin n → Ω → ℝ := fun i ↦ layerFun D k i.val (prefixOf W i)
  let H : Ω → ℝ := fun ω ↦ ∑ i : Fin n, h_of i ω
  have hdisj_val : ∀ ω (i : Fin n), ω ∈ layerSet D k i.val (prefixOf W i) → H ω = h_of i ω := by
    intro ω i hmem
    dsimp only [H]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hnot : ω ∉ layerSet D k j.val (prefixOf W j) :=
        Set.disjoint_right.mp (pairwiseDisjoint_layerSet D k W hji) hmem
      exact Set.indicator_of_notMem hnot _
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hH_nonneg : ∀ ω, 0 ≤ H ω := fun ω ↦
    Finset.sum_nonneg fun i _ ↦ layerFun_nonneg D k i.val (prefixOf W i) ω
  have hH_le_nine : ∀ ω, H ω ≤ 9 := by
    intro ω
    by_cases hex : ∃ i : Fin n, ω ∈ layerSet D k i.val (prefixOf W i)
    · rcases hex with ⟨i, hi⟩
      rw [hdisj_val ω i hi]
      calc
        h_of i ω ≤ 9 * ((4 : ℝ)⁻¹) ^ i.val := layerFun_le D k i.val (prefixOf W i) ω
        _ ≤ 9 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 9 := mul_one 9
    · push Not at hex
      have h0 : H ω = 0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _
      rw [h0]; norm_num
  have hf_le_one : ∀ ω, ‖f ω‖ ≤ 1 := norm_sum_c_mul_D_le_one hD_ub hc
  have hpt_bound : ∀ ω : Ω,
      |H ω - ‖f ω‖ ^ 2| ≤ (1 / 16 : ℝ) * ‖f ω‖ ^ 2 + 2 * η +
        9 * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hωE : ω ∈ E
    · rw [Set.indicator_of_mem hωE, mul_one]
      have hf2_le : ‖f ω‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f ω), hf_le_one ω]
      have habs : |H ω - ‖f ω‖ ^ 2| ≤ 9 :=
        abs_le.mpr ⟨by linarith [hH_nonneg ω, hf2_le], by linarith [hH_le_nine ω, sq_nonneg ‖f ω‖]⟩
      linarith [sq_nonneg ‖f ω‖]
    · rw [Set.indicator_of_notMem hωE, mul_zero, add_zero]
      have hgood : ∀ i : Fin n, ‖wordAvg D (W i) ω - f ω‖ ≤ (1 / 100 : ℝ) * tScale i.val := by
        intro i
        have hnot : ω ∉ E_of i := fun h ↦ hωE (Set.mem_iUnion.mpr ⟨i, h⟩)
        simpa [E_of] using hnot
      by_cases hex : ∃ i : Fin n, ω ∈ layerSet D k i.val (prefixOf W i)
      · rcases hex with ⟨i, hi⟩
        rw [hdisj_val ω i hi]
        have hgi_ge : tScale i.val ≤ ‖wordAvg D (W i) ω‖ := hi.1
        have hdiff_i : ‖wordAvg D (W i) ω - f ω‖ ≤ (1 / 100 : ℝ) * tScale i.val := hgood i
        have hf_ge : (99 / 100 : ℝ) * tScale i.val ≤ ‖f ω‖ := by
          have htri : ‖wordAvg D (W i) ω‖ ≤ ‖wordAvg D (W i) ω - f ω‖ + ‖f ω‖ := by
            simpa [sub_add_cancel] using norm_add_le (wordAvg D (W i) ω - f ω) (f ω)
          linarith
        have hgi_le_three : ‖wordAvg D (W i) ω‖ ≤ 3 * tScale i.val := by
          by_cases hi0 : i.val = 0
          · have ht0 : tScale i.val = 1 := by rw [hi0]; simp [tScale]
            have htri : ‖wordAvg D (W i) ω‖ ≤ ‖f ω‖ + ‖wordAvg D (W i) ω - f ω‖ := by
              simpa [add_sub_cancel] using norm_add_le (f ω) (wordAvg D (W i) ω - f ω)
            linarith [hf_le_one ω, ht0]
          · let j : ℕ := i.val - 1
            have hj_succ : j + 1 = i.val := by omega
            have hj_lt : j < i.val := by omega
            have hprev_lt : ‖wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω‖ < tScale j :=
              hi.2 ⟨j, hj_lt⟩
            have hdiff_j := hgood ⟨j, Nat.lt_trans hj_lt i.isLt⟩
            have htri_f : ‖f ω‖ ≤
                ‖wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω‖ +
                  ‖wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω - f ω‖ := by
              have hsub : f ω = wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω -
                  (wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω - f ω) := by ring
              calc ‖f ω‖ = ‖wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω -
                    (wordAvg D (W ⟨j, Nat.lt_trans hj_lt i.isLt⟩) ω - f ω)‖ := congrArg norm hsub
                _ ≤ _ := norm_sub_le _ _
            have htri_gi : ‖wordAvg D (W i) ω‖ ≤ ‖f ω‖ + ‖wordAvg D (W i) ω - f ω‖ := by
              simpa [add_sub_cancel] using norm_add_le (f ω) (wordAvg D (W i) ω - f ω)
            have hts : tScale j = 2 * tScale i.val := by rw [← hj_succ]; exact tScale_succ j
            linarith
        have hclip :
            h_of i ω = ‖wordAvg D (W i) ω‖ ^ 2 := by
          dsimp only [h_of, layerFun]
          rw [Set.indicator_of_mem hi]
          have hsq : ‖wordAvg D (W i) ω‖ ^ 2 ≤ 9 * (tScale i.val) ^ 2 := by
            have h1 : ‖wordAvg D (W i) ω‖ ^ 2 ≤ (3 * tScale i.val) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hgi_le_three 2
            linarith [show (3 * tScale i.val) ^ 2 = 9 * (tScale i.val) ^ 2 by ring]
          exact min_eq_left hsq
        rw [hclip]
        have hrel : |‖wordAvg D (W i) ω‖ - ‖f ω‖| ≤ (1 / 99 : ℝ) * ‖f ω‖ := by
          have h1 : |‖wordAvg D (W i) ω‖ - ‖f ω‖| ≤ ‖wordAvg D (W i) ω - f ω‖ :=
            abs_norm_sub_norm_le _ _
          linarith
        have hsq_diff : |‖wordAvg D (W i) ω‖ ^ 2 - ‖f ω‖ ^ 2| ≤ (1 / 16 : ℝ) * ‖f ω‖ ^ 2 := by
          have hlo : (98 / 99 : ℝ) * ‖f ω‖ ≤ ‖wordAvg D (W i) ω‖ := by
            linarith [(abs_le.mp hrel).1]
          have hhi : ‖wordAvg D (W i) ω‖ ≤ (100 / 99 : ℝ) * ‖f ω‖ := by
            linarith [(abs_le.mp hrel).2]
          have hf0 : 0 ≤ ‖f ω‖ := norm_nonneg _
          have hsq_lo : ((98 / 99 : ℝ) * ‖f ω‖) ^ 2 ≤ ‖wordAvg D (W i) ω‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlo 2
          have hsq_hi : ‖wordAvg D (W i) ω‖ ^ 2 ≤ ((100 / 99 : ℝ) * ‖f ω‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hhi 2
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg ‖f ω‖]
        linarith
      · push Not at hex
        have h0 : H ω = 0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _
        have hall_lt : ∀ i : Fin n, ‖wordAvg D (W i) ω‖ < tScale i.val := by
          by_contra hnot
          push Not at hnot
          have hex_nat : ∃ j : ℕ, ∃ hj : j < n, tScale j ≤ ‖wordAvg D (W ⟨j, hj⟩) ω‖ := by
            rcases hnot with ⟨i, hi⟩; exact ⟨i.val, i.isLt, hi⟩
          classical
          let j₀ := Nat.find hex_nat
          have hj₀_spec := Nat.find_spec hex_nat
          rcases hj₀_spec with ⟨hj₀_lt, hj₀_ge⟩
          have hj₀_mem : ω ∈ layerSet D k j₀ (prefixOf W ⟨j₀, hj₀_lt⟩) := by
            refine ⟨hj₀_ge, fun j ↦ ?_⟩
            by_contra hge
            push Not at hge
            exact Nat.find_min hex_nat j.isLt ⟨Nat.lt_trans j.isLt hj₀_lt, hge⟩
          exact hex ⟨j₀, hj₀_lt⟩ hj₀_mem
        have hL_lt : ‖wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω‖ < tScale L :=
          hall_lt ⟨L, Nat.lt_succ_self L⟩
        have hL_diff := hgood ⟨L, Nat.lt_succ_self L⟩
        have hf_lt : ‖f ω‖ ≤ (101 / 100 : ℝ) * tScale L := by
          have hsub : f ω = wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω -
              (wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω - f ω) := by ring
          have htri : ‖f ω‖ ≤ ‖wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω‖ +
              ‖wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω - f ω‖ := by
            calc ‖f ω‖ = ‖wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω -
                  (wordAvg D (W ⟨L, Nat.lt_succ_self L⟩) ω - f ω)‖ := congrArg norm hsub
              _ ≤ _ := norm_sub_le _ _
          linarith
        have hf2_le : ‖f ω‖ ^ 2 ≤ 2 * η := by
          have h1 : ‖f ω‖ ^ 2 ≤ ((101 / 100 : ℝ) * tScale L) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hf_lt 2
          have h2 : ((101 / 100 : ℝ) * tScale L) ^ 2 ≤ 2 * (tScale L) ^ 2 := by
            nlinarith [sq_nonneg (tScale L)]
          rw [tScale_sq] at h2
          linarith
        rw [h0, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
        linarith [sq_nonneg ‖f ω‖]
  -- Integrate `hpt_bound` under `μ` and under `P_ξ`.
  have hh_int : ∀ i : Fin n, Integrable (h_of i) μ := fun i ↦
    Integrable.of_bound (measurable_layerFun hD_meas k i.val (prefixOf W i)).aestronglyMeasurable 9
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (layerFun_nonneg D k i.val (prefixOf W i) ω)]
        calc
          h_of i ω ≤ 9 * ((4 : ℝ)⁻¹) ^ i.val := layerFun_le D k i.val (prefixOf W i) ω
          _ ≤ 9 * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
          _ = 9 := mul_one 9)
  have hH_int_sum : Integrable H μ ∧ ∫ ω, H ω ∂μ = ∑ i : Fin n, ∫ ω, h_of i ω ∂μ := by
    have haux : ∀ S : Finset (Fin n),
        Integrable (fun ω ↦ ∑ i ∈ S, h_of i ω) μ ∧
          ∫ ω, (∑ i ∈ S, h_of i ω) ∂μ = ∑ i ∈ S, ∫ ω, h_of i ω ∂μ := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        have hfun : (fun ω ↦ ∑ i ∈ insert a s, h_of i ω) =
            fun ω ↦ h_of a ω + ∑ i ∈ s, h_of i ω := by ext ω; exact Finset.sum_insert has
        rw [hfun, Finset.sum_insert has]
        exact ⟨(hh_int a).add ih.1, by rw [integral_add (hh_int a) ih.1, ih.2]⟩
    exact haux Finset.univ
  have hf2_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
    Integrable.of_bound (hf_meas.norm.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (f ω), hf_le_one ω])
  have hE_ind_int : Integrable (fun ω ↦ 9 * E.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul 9
  have hμ_diff :
      |∫ ω, H ω ∂μ - ∫ ω, ‖f ω‖ ^ 2 ∂μ| ≤ (1 / 16 : ℝ) * (∫ ω, ‖f ω‖ ^ 2 ∂μ) + 3 * η := by
    have hrhs_int : Integrable
        (fun ω ↦ ((1 / 16 : ℝ) * ‖f ω‖ ^ 2 + 2 * η) +
          9 * E.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      ((hf2_int.const_mul (1 / 16 : ℝ)).add (integrable_const (2 * η))).add hE_ind_int
    have hsub_int : Integrable (fun ω ↦ H ω - ‖f ω‖ ^ 2) μ := hH_int_sum.1.sub hf2_int
    have habs_int : |∫ ω, (H ω - ‖f ω‖ ^ 2) ∂μ| ≤ ∫ ω, |H ω - ‖f ω‖ ^ 2| ∂μ :=
      abs_integral_le_integral_abs
    rw [integral_sub hH_int_sum.1 hf2_int] at habs_int
    have hmono : ∫ ω, |H ω - ‖f ω‖ ^ 2| ∂μ ≤
        ∫ ω, ((1 / 16 : ℝ) * ‖f ω‖ ^ 2 + 2 * η) + 9 * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
      integral_mono hsub_int.abs hrhs_int hpt_bound
    have hrhs_eval :
        ∫ ω, ((1 / 16 : ℝ) * ‖f ω‖ ^ 2 + 2 * η) + 9 * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
          (1 / 16 : ℝ) * (∫ ω, ‖f ω‖ ^ 2 ∂μ) + 2 * η + 9 * μ.real E := by
      rw [integral_add (f := fun ω ↦ (1 / 16 : ℝ) * ‖f ω‖ ^ 2 + 2 * η)
          (g := fun ω ↦ 9 * E.indicator (fun _ ↦ (1 : ℝ)) ω)
          ((hf2_int.const_mul (1 / 16 : ℝ)).add (integrable_const (2 * η))) hE_ind_int,
        integral_add (f := fun ω ↦ (1 / 16 : ℝ) * ‖f ω‖ ^ 2) (g := fun _ ↦ 2 * η)
          (hf2_int.const_mul (1 / 16 : ℝ)) (integrable_const (2 * η)),
        integral_const_mul (1 / 16 : ℝ), integral_const_mul (9 : ℝ), integral_indicator hE_meas]
      simp [Measure.real]
    linarith [habs_int, hmono, hrhs_eval, hμE_le]
  have hξ_diff :
      |(m : ℝ)⁻¹ * (∑ r : Fin m, H (ξ r)) - (m : ℝ)⁻¹ * (∑ r : Fin m, ‖f (ξ r)‖ ^ 2)| ≤
        (1 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ r : Fin m, ‖f (ξ r)‖ ^ 2) + 3 * η := by
    have hrew :
        (m : ℝ)⁻¹ * (∑ r : Fin m, H (ξ r)) - (m : ℝ)⁻¹ * (∑ r : Fin m, ‖f (ξ r)‖ ^ 2) =
          (m : ℝ)⁻¹ * ∑ r : Fin m, (H (ξ r) - ‖f (ξ r)‖ ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc
      (m : ℝ)⁻¹ * |∑ r : Fin m, (H (ξ r) - ‖f (ξ r)‖ ^ 2)|
        ≤ (m : ℝ)⁻¹ * ∑ r : Fin m, |H (ξ r) - ‖f (ξ r)‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ r : Fin m,
            ((1 / 16 : ℝ) * ‖f (ξ r)‖ ^ 2 + 2 * η + 9 * E.indicator (fun _ ↦ (1 : ℝ)) (ξ r)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpt_bound (ξ r))
            (inv_nonneg.mpr hm_pos.le)
      _ = (1 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ r : Fin m, ‖f (ξ r)‖ ^ 2) + 2 * η +
            9 * ((m : ℝ)⁻¹ * ∑ r : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (ξ r)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hm_pos.ne']
      _ ≤ (1 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ r : Fin m, ‖f (ξ r)‖ ^ 2) + 3 * η := by linarith [hξE_le]
  have hH_conc :
      |(m : ℝ)⁻¹ * (∑ r : Fin m, H (ξ r)) - ∫ ω, H ω ∂μ| ≤
        (1 / 16 : ℝ) * (∫ ω, H ω ∂μ) + η := by
    have hsplit :
        (m : ℝ)⁻¹ * (∑ r : Fin m, H (ξ r)) - ∫ ω, H ω ∂μ =
          ∑ i : Fin n, ((m : ℝ)⁻¹ * (∑ r : Fin m, h_of i (ξ r)) - ∫ ω, h_of i ω ∂μ) := by
      rw [Finset.sum_sub_distrib, ← hH_int_sum.2]
      congr 1
      dsimp only [H]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsplit]
    calc
      |∑ i : Fin n, ((m : ℝ)⁻¹ * (∑ r : Fin m, h_of i (ξ r)) - ∫ ω, h_of i ω ∂μ)|
        ≤ ∑ i : Fin n, |(m : ℝ)⁻¹ * (∑ r : Fin m, h_of i (ξ r)) - ∫ ω, h_of i ω ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ((1 / 16 : ℝ) * (∫ ω, h_of i ω ∂μ) + η / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hξ i (prefixOf W i)
      _ = (1 / 16 : ℝ) * (∫ ω, H ω ∂μ) + η := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hH_int_sum.2]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  set A : ℝ := ∫ ω, ‖f ω‖ ^ 2 ∂μ
  set B : ℝ := (m : ℝ)⁻¹ * ∑ r : Fin m, ‖f (ξ r)‖ ^ 2
  set PH : ℝ := ∫ ω, H ω ∂μ
  set BH : ℝ := (m : ℝ)⁻¹ * ∑ r : Fin m, H (ξ r)
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 := abs_le.mp hμ_diff
  have h2 := abs_le.mp hξ_diff
  have h3 := abs_le.mp hH_conc
  rw [abs_le]
  constructor <;> linarith

end LayerTransfer

/-! ### 4. Explicit Logarithmic Budget and Final Theorem -/

section FinalTheorem

private lemma log_budget_le_haviv_regev {u N : ℕ} (hu : 1 ≤ u) (hN : 1 ≤ N) :
    let η : ℝ := 1 / (100 * (u : ℝ))
    let L : ℕ := Nat.ceil (Real.log (1 / η) / Real.log 4)
    let n : ℕ := L + 1
    let ρ : ℝ := η / (9 * (n : ℝ))
    let R : ℝ := Real.log (8 / ρ)
    let K₀ : ℝ := 640000
    let Λ : ℝ := 3 * K₀ * R * Real.log ((4 * N + 1 : ℕ) : ℝ)
    144 * (n : ℝ) / η * (Λ + 2) ≤
      (10 ^ 14 : ℝ) * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 *
        Real.log (max 2 (N : ℝ)) := by
  intro η L n ρ R K₀ Λ
  have hu_r : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  set ℓ : ℝ := Real.log (2 * (u : ℝ))
  set LN : ℝ := Real.log (max 2 (N : ℝ))
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hℓ_ge : (1 / 2 : ℝ) < ℓ :=
    hlog2_gt.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hLN_ge : (1 / 2 : ℝ) < LN :=
    hlog2_gt.trans_le (Real.log_le_log (by norm_num) (le_max_left 2 (N : ℝ)))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have h1_div_η : 1 / η = 100 * (u : ℝ) := by dsimp [η]; field_simp [hu_r]
  have hL_le : (L : ℝ) ≤ Real.log (100 * (u : ℝ)) / Real.log 4 + 1 := by
    dsimp [L]
    rw [h1_div_η]
    exact (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le)).le
  have hlog100u : Real.log (100 * (u : ℝ)) ≤ 7 * ℓ := by
    have hle : 100 * (u : ℝ) ≤ (2 * (u : ℝ)) ^ (7 : ℕ) := by
      have hpow : (2 : ℝ) ^ (7 : ℕ) = 128 := by norm_num
      have hu_pow : (u : ℝ) ≤ (u : ℝ) ^ (7 : ℕ) :=
        le_self_pow₀ hu_r (by norm_num)
      rw [mul_pow, hpow]
      nlinarith
    calc
      Real.log (100 * (u : ℝ)) ≤ Real.log ((2 * (u : ℝ)) ^ (7 : ℕ)) :=
        Real.log_le_log (by positivity) hle
      _ = 7 * ℓ := by rw [Real.log_pow]; norm_num; rfl
  have hn_le : (n : ℝ) ≤ 12 * ℓ := by
    have hn_eq : (n : ℝ) = (L : ℝ) + 1 := by dsimp [n]; push_cast; rfl
    have hdiv : Real.log (100 * (u : ℝ)) / Real.log 4 ≤ 7 * ℓ := by
      rw [div_le_iff₀ hlog4_pos]
      nlinarith [hlog100u, hlog4, hlog2_gt, hℓ_ge]
    linarith
  have hℓ_le_2u : ℓ ≤ 2 * (u : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (u : ℝ))]
  have hn_le_24u : (n : ℝ) ≤ 24 * (u : ℝ) := by linarith
  have h8_div_ρ : 8 / ρ = 7200 * (u : ℝ) * (n : ℝ) := by
    dsimp [ρ, η]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hu_r, hn_ne]
    ring
  have hR_le : R ≤ 20 * ℓ := by
    dsimp [R]
    rw [h8_div_ρ]
    have hle : 7200 * (u : ℝ) * (n : ℝ) ≤ (2 * (u : ℝ)) ^ (18 : ℕ) := by
      have h1 : 7200 * (u : ℝ) * (n : ℝ) ≤ 172800 * (u : ℝ) ^ (2 : ℕ) := by nlinarith
      have h2 : (172800 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
      have hu_pow : (u : ℝ) ^ (2 : ℕ) ≤ (u : ℝ) ^ (18 : ℕ) :=
        pow_le_pow_right₀ hu_r (by norm_num)
      rw [mul_pow]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)) 2]
    calc
      Real.log (7200 * (u : ℝ) * (n : ℝ)) ≤ Real.log ((2 * (u : ℝ)) ^ (18 : ℕ)) :=
        Real.log_le_log (by positivity) hle
      _ = 18 * ℓ := by rw [Real.log_pow]; norm_num; rfl
      _ ≤ 20 * ℓ := by linarith
  have hR_gt_one : 1 < R := by
    dsimp [R]
    rw [h8_div_ρ]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp [n]; norm_cast; omega
    have hgt : Real.exp 1 < 7200 * (u : ℝ) * (n : ℝ) := by
      have := Real.exp_one_lt_d9
      nlinarith
    have := Real.log_lt_log (Real.exp_pos 1) hgt
    rwa [Real.log_exp] at this
  have hlogB0_le : Real.log ((4 * N + 1 : ℕ) : ℝ) ≤ 4 * LN := by
    have hcast : ((4 * N + 1 : ℕ) : ℝ) ≤ (max 2 (N : ℝ)) ^ (4 : ℕ) := by
      push_cast
      have hmax2 : (2 : ℝ) ≤ max 2 (N : ℝ) := le_max_left _ _
      have hmaxN : (N : ℝ) ≤ max 2 (N : ℝ) := le_max_right _ _
      have hsq : 4 * (N : ℝ) + 1 ≤ 5 * max 2 (N : ℝ) := by linarith
      have hpow : 5 * max 2 (N : ℝ) ≤ (max 2 (N : ℝ)) ^ (4 : ℕ) := by
        have h3 : (8 : ℝ) ≤ (max 2 (N : ℝ)) ^ (3 : ℕ) := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (max 2 (N : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hmax2 3
        rw [pow_succ]
        nlinarith
      linarith
    calc
      Real.log ((4 * N + 1 : ℕ) : ℝ) ≤ Real.log ((max 2 (N : ℝ)) ^ (4 : ℕ)) :=
        Real.log_le_log (by positivity) hcast
      _ = 4 * LN := by rw [Real.log_pow]; norm_num; rfl
  have hlogB0_gt_one : 1 < Real.log ((4 * N + 1 : ℕ) : ℝ) := by
    have hcast : Real.exp 1 < ((4 * N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) hcast
    rwa [Real.log_exp] at this
  have hΛ_add_le : Λ + 2 ≤ 4 * K₀ * R * Real.log ((4 * N + 1 : ℕ) : ℝ) := by
    dsimp [Λ, K₀]
    nlinarith
  have hΛ_le_final : Λ + 2 ≤ 4 * K₀ * (20 * ℓ) * (4 * LN) := by
    have h1 : R * Real.log ((4 * N + 1 : ℕ) : ℝ) ≤ (20 * ℓ) * (4 * LN) :=
      mul_le_mul hR_le hlogB0_le (by linarith) (by positivity)
    have hK0 : (0 : ℝ) ≤ 4 * K₀ := by dsimp [K₀]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  have hdiv_eq : 144 * (n : ℝ) / η = 14400 * (n : ℝ) * (u : ℝ) := by
    dsimp [η]; field_simp [hu_r]; ring
  rw [hdiv_eq]
  have hleft : 14400 * (n : ℝ) * (u : ℝ) ≤ 14400 * (12 * ℓ) * (u : ℝ) := by nlinarith
  have hprod :
      14400 * (n : ℝ) * (u : ℝ) * (Λ + 2) ≤
        (14400 * (12 * ℓ) * (u : ℝ)) * (4 * K₀ * (20 * ℓ) * (4 * LN)) :=
    mul_le_mul hleft hΛ_le_final (by positivity) (by positivity)
  have hconst :
      (14400 * (12 * ℓ) * (u : ℝ)) * (4 * K₀ * (20 * ℓ) * (4 * LN)) =
        35389440000000 * (u : ℝ) * ℓ ^ 2 * LN := by
    dsimp [K₀]; ring
  rw [hconst] at hprod
  have hpos_rhs : 0 ≤ (u : ℝ) * ℓ ^ 2 * LN := by positivity
  linarith [mul_le_mul_of_nonneg_right (by norm_num : (35389440000000 : ℝ) ≤ 10 ^ 14) hpos_rhs]

/-- **Bourgain / Haviv–Regev $L_2$-Universal Discretization Theorem for Orthonormal Systems**
(proved unconditionally under standard Lean axioms): with `C = 10 ^ 14`, every finite measurable
uniformly bounded orthonormal system `D : I → Ω → ℂ` on a probability space `(Ω, μ)` admits a
sparse $L_2$-universal discretization tuple of length `m` whenever `1 ≤ u ≤ |I|`, `1 ≤ m`, and
`C * u * (log (2 * u)) ^ 2 * log (max 2 |I|) ≤ m`. -/
theorem haviv_regev_orthonormal_l2_discretization_proved.{w₁, w₂} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        IsOrthonormalSystem μ D →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 * Real.log (max 2 (Fintype.card I)) ≤
            (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ := by
  refine ⟨(10 ^ 14 : ℝ), by norm_num, ?_⟩
  intro Ω _ μ _ I _ D hD_meas hD_ub hD_on u m hu huI hm hm_bound
  have hN1 : 1 ≤ Fintype.card I := hu.trans huI
  have hu_r : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu
  let η : ℝ := 1 / (100 * (u : ℝ))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let L : ℕ := Nat.ceil (Real.log (1 / η) / Real.log 4)
  let n : ℕ := L + 1
  let ρ : ℝ := η / (9 * (n : ℝ))
  let R : ℝ := Real.log (8 / ρ)
  let K₀ : ℝ := 640000
  let k : ℕ → ℕ := fun i ↦ Nat.ceil (K₀ * (4 : ℝ) ^ i * R)
  let Λ : ℝ := 3 * K₀ * R * Real.log ((4 * Fintype.card I + 1 : ℕ) : ℝ)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hR_gt_one : 1 < R := by
    dsimp [R, ρ, η, n]
    have hn1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by norm_cast; omega
    have heq : 8 / (1 / (100 * (u : ℝ)) / (9 * ((L + 1 : ℕ) : ℝ))) =
        7200 * (u : ℝ) * ((L + 1 : ℕ) : ℝ) := by
      have hn_ne : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hu_r, hn_ne]
      ring
    rw [heq]
    have hgt : Real.exp 1 < 7200 * (u : ℝ) * ((L + 1 : ℕ) : ℝ) := by
      linarith [Real.exp_one_lt_d9, show (1 : ℝ) ≤ (u : ℝ) * ((L + 1 : ℕ) : ℝ) by nlinarith]
    have := Real.log_lt_log (Real.exp_pos 1) hgt
    rwa [Real.log_exp] at this
  have hL_eta : ((4 : ℝ)⁻¹) ^ L ≤ η := by
    have hle : Real.log (1 / η) / Real.log 4 ≤ (L : ℝ) := Nat.le_ceil _
    have hmul : Real.log (1 / η) ≤ (L : ℝ) * Real.log 4 := (div_le_iff₀ hlog4_pos).mp hle
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos one_pos hη_pos), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hexp
    have h4pow : 0 < (4 : ℝ) ^ L := by positivity
    rw [inv_pow]
    have := mul_le_mul_of_nonneg_right hexp hη_pos.le
    rw [one_div, inv_mul_cancel₀ hη_pos.ne'] at this
    exact (inv_le_iff_one_le_mul₀' h4pow).mpr this
  have hk_pos : ∀ i : Fin (L + 1), 1 ≤ k i.val := by
    intro i
    dsimp [k]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by dsimp [K₀]; positivity)).ne'
  have hk_tail : ∀ i : Fin (L + 1),
      4 * Real.exp (-(k i.val : ℝ) * ((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64) ≤
        η / (18 * ((L + 1 : ℕ) : ℝ)) := by
    intro i
    have hk_ge : K₀ * (4 : ℝ) ^ i.val * R ≤ (k i.val : ℝ) := Nat.le_ceil _
    have harg_le : -(k i.val : ℝ) * ((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64 ≤ -R := by
      have htsq : ((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64 = (K₀ * (4 : ℝ) ^ i.val)⁻¹ := by
        rw [mul_pow, tScale_sq, inv_pow]
        dsimp [K₀]
        field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) i.val).ne']
        norm_num
      have hprod : (k i.val : ℝ) * (((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64) ≥ R := by
        rw [htsq]
        have hposK : 0 < K₀ * (4 : ℝ) ^ i.val := by dsimp [K₀]; positivity
        have := mul_le_mul_of_nonneg_right hk_ge (inv_nonneg.mpr hposK.le)
        rwa [mul_right_comm, mul_inv_cancel₀ hposK.ne', one_mul] at this
      linarith [show -(k i.val : ℝ) * ((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64 =
        -((k i.val : ℝ) * (((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64)) by ring]
    have hρ_pos : 0 < ρ := by dsimp [ρ, n]; positivity
    calc
      4 * Real.exp (-(k i.val : ℝ) * ((1 / 100 : ℝ) * tScale i.val) ^ 2 / 64)
        ≤ 4 * Real.exp (-R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) (by norm_num)
      _ = ρ / 2 := by
          dsimp [R]
          rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hρ_pos)]
          field_simp [hρ_pos.ne']; ring
      _ = η / (18 * ((L + 1 : ℕ) : ℝ)) := by dsimp [ρ, n]; ring
  have hcard_pref : ∀ i : Fin (L + 1),
      (Fintype.card (WordPrefix I k i.val) : ℝ) ≤ Real.exp (Λ * (4 : ℝ) ^ i.val) := by
    intro i
    rw [card_wordPrefix]
    have hB0_pos : (0 : ℝ) < ((4 * Fintype.card I + 1 : ℕ) : ℝ) := by positivity
    have hsum_k : ((∑ j : Fin (i.val + 1), k j.val : ℕ) : ℝ) ≤ 3 * K₀ * R * (4 : ℝ) ^ i.val := by
      have hkj : ∀ j : Fin (i.val + 1), (k j.val : ℝ) ≤ 2 * K₀ * R * (4 : ℝ) ^ j.val := by
        intro j
        have hlt : (k j.val : ℝ) ≤ K₀ * (4 : ℝ) ^ j.val * R + 1 :=
          (Nat.ceil_lt_add_one (by dsimp [K₀]; positivity)).le
        have h1 : (1 : ℝ) ≤ K₀ * (4 : ℝ) ^ j.val * R := by
          have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
          dsimp [K₀]; nlinarith
        linarith
      have hsum_pow : (∑ j : Fin (i.val + 1), (4 : ℝ) ^ j.val) ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ i.val := by
        rw [Fin.sum_univ_eq_sum_range]
        have hgs : (4 - 1 : ℝ) * ∑ j ∈ Finset.range (i.val + 1), (4 : ℝ) ^ j =
            (4 : ℝ) ^ (i.val + 1) - 1 := by
          have := geom_sum_mul (4 : ℝ) (i.val + 1)
          linarith
        rw [pow_succ] at hgs
        linarith
      calc
        ((∑ j : Fin (i.val + 1), k j.val : ℕ) : ℝ)
          = ∑ j : Fin (i.val + 1), (k j.val : ℝ) := by push_cast; rfl
        _ ≤ ∑ j : Fin (i.val + 1), (2 * K₀ * R) * (4 : ℝ) ^ j.val :=
            Finset.sum_le_sum fun j _ ↦ by linarith [hkj j]
        _ = (2 * K₀ * R) * ∑ j : Fin (i.val + 1), (4 : ℝ) ^ j.val := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * K₀ * R) * ((4 / 3 : ℝ) * (4 : ℝ) ^ i.val) :=
            mul_le_mul_of_nonneg_left hsum_pow (by dsimp [K₀]; positivity)
        _ ≤ 3 * K₀ * R * (4 : ℝ) ^ i.val := by
            have : (0 : ℝ) ≤ K₀ * R * (4 : ℝ) ^ i.val := by dsimp [K₀]; positivity
            nlinarith
    have hlog_nn : 0 ≤ Real.log ((4 * Fintype.card I + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by norm_cast; omega)
    have hpow_eq : (((4 * Fintype.card I + 1) ^ (∑ j : Fin (i.val + 1), k j.val) : ℕ) : ℝ) =
        Real.exp (((∑ j : Fin (i.val + 1), k j.val : ℕ) : ℝ) *
          Real.log ((4 * Fintype.card I + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hB0_pos]
    rw [hpow_eq]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hsum_k hlog_nn
    dsimp [Λ]
    linarith
  have hm_ge : 144 * ((L + 1 : ℕ) : ℝ) / η * (Λ + 2) ≤ (m : ℝ) :=
    (log_budget_le_haviv_regev hu hN1).trans hm_bound
  have hΛ_nn : 0 ≤ Λ := by
    dsimp [Λ, K₀]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (Real.log_nonneg (by norm_cast; omega))
  obtain ⟨ξ, hξ⟩ := exists_concentrating_sample_tuple μ hD_meas hm hη_pos hΛ_nn k hcard_pref hm_ge
  refine ⟨ξ, isSparseLpUniversalDiscretization_iff.mpr ⟨by omega, ?_⟩⟩
  intro f hf
  have hlp2 : lpNorm f (ENNReal.ofReal 2) μ ^ (2 : ℝ) = ∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ :=
    lpNorm_rpow_eq_integral_sparse hD_meas (by norm_num : (0 : ℝ) < 2) hf
  have hlp2_sq : lpNorm f (ENNReal.ofReal 2) μ ^ (2 : ℝ) = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
    simpa [Real.rpow_two] using hlp2
  have hsum_sq :
      (1 / (m : ℝ) * ∑ r : Fin m, ‖f (ξ r)‖ ^ (2 : ℝ)) =
        (m : ℝ)⁻¹ * ∑ r : Fin m, ‖f (ξ r)‖ ^ 2 := by
    simp only [one_div, Real.rpow_two]
  rw [hlp2_sq, hsum_sq]
  rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, a, hJ_card, rfl⟩
  have hf_eval : ∀ ω, (∑ j ∈ J, a j • D j) ω = ∑ j ∈ J, a j * D j ω := fun ω ↦ by
    simp [Finset.sum_apply]
  set rNorm : ℝ := ∑ j ∈ J, ‖a j‖
  have hrNorm_nn : 0 ≤ rNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases eq_or_lt_of_le hrNorm_nn with hr0 | hr_pos
  · have ha0 : ∀ j ∈ J, a j = 0 := fun j hj ↦
      norm_eq_zero.mp (le_antisymm
        (by
          have hle := Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun _ _ ↦ norm_nonneg _) hj
          linarith) (norm_nonneg _))
    have hf0 : ∀ ω, (∑ j ∈ J, a j • D j) ω = 0 := fun ω ↦ by
      rw [hf_eval]; exact Finset.sum_eq_zero fun j hj ↦ by simp [ha0 j hj]
    simp [hf0]
  · classical
    let c : I → ℂ := fun j ↦ if j ∈ J then a j / (rNorm : ℂ) else 0
    have hc_sum : ∑ j : I, ‖c j‖ ≤ 1 := by
      have h1 : ∑ j : I, ‖c j‖ = ∑ j ∈ J, ‖a j‖ / rNorm := by
        calc
          ∑ j : I, ‖c j‖ = ∑ j ∈ J, ‖c j‖ := by
            symm
            refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
            simp [c, hj]
          _ = ∑ j ∈ J, ‖a j‖ / rNorm := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [c, hj, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [h1, ← Finset.sum_div, div_self hr_pos.ne']
    let g : Ω → ℂ := fun ω ↦ ∑ j : I, c j * D j ω
    have hfg : ∀ ω, (∑ j ∈ J, a j • D j) ω = (rNorm : ℂ) * g ω := by
      intro ω
      rw [hf_eval]
      have hg_eq : g ω = ∑ j ∈ J, (a j / (rNorm : ℂ)) * D j ω := by
        calc
          g ω = ∑ j ∈ J, c j * D j ω := by
            symm
            refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
            simp [c, hj]
          _ = ∑ j ∈ J, (a j / (rNorm : ℂ)) * D j ω :=
            Finset.sum_congr rfl fun j hj ↦ by simp [c, hj]
      rw [hg_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrC : (rNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hrC]
    have hfnorm : ∀ ω, ‖(∑ j ∈ J, a j • D j) ω‖ ^ 2 = rNorm ^ 2 * ‖g ω‖ ^ 2 := fun ω ↦ by
      rw [hfg ω, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]
    have hdisc := l1_bounded_discretization_of_concentrating_tuple μ hD_meas hD_ub hm hη_pos
      hL_eta k hk_pos hk_tail ξ hξ hc_sum
    -- Parseval + Cauchy–Schwarz gives `1 ≤ u * ∫ ‖g‖^2 dμ`, hence `η ≤ (1/100) * ∫ ‖g‖^2 dμ`.
    have hg_parseval : ∫ ω, ‖g ω‖ ^ 2 ∂μ = ∑ j ∈ J, (‖a j‖ / rNorm) ^ 2 := by
      have hg_eq_fun : g = ∑ j ∈ J, (fun j ↦ a j / (rNorm : ℂ)) j • D j := by
        ext ω
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc
          g ω = ∑ j ∈ J, c j * D j ω := by
            symm
            refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
            simp [c, hj]
          _ = ∑ j ∈ J, (a j / (rNorm : ℂ)) * D j ω :=
            Finset.sum_congr rfl fun j hj ↦ by simp [c, hj]
      have hg_mem : g ∈ sparseSet D u := by
        rw [hg_eq_fun]; exact sum_smul_mem_sparseSet hJ_card _
      have hlp_g : lpNorm g (ENNReal.ofReal 2) μ ^ (2 : ℝ) = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
        simpa [Real.rpow_two] using
          lpNorm_rpow_eq_integral_sparse hD_meas (by norm_num : (0 : ℝ) < 2) hg_mem
      have hon := hD_on J (fun j ↦ a j / (rNorm : ℂ))
      have hcast2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [← hlp_g, hg_eq_fun, ← hcast2]
      have hsq : lpNorm (∑ j ∈ J, (a j / (rNorm : ℂ)) • D j) 2 μ ^ (2 : ℝ) =
          lpNorm (∑ j ∈ J, (a j / (rNorm : ℂ)) • D j) 2 μ ^ (2 : ℕ) := Real.rpow_two _
      rw [hsq, hon]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hcs : (1 : ℝ) ≤ (u : ℝ) * (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
      have hsum1 : ∑ j ∈ J, (‖a j‖ / rNorm) = 1 := by
        rw [← Finset.sum_div, div_self hr_pos.ne']
      have hsq_le : (∑ j ∈ J, (‖a j‖ / rNorm)) ^ 2 ≤
          (J.card : ℝ) * ∑ j ∈ J, (‖a j‖ / rNorm) ^ 2 := by
        have hnn : 0 ≤ ∑ i ∈ J, ∑ j ∈ J, (‖a i‖ / rNorm - ‖a j‖ / rNorm) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ i ∈ J, ∑ j ∈ J, (‖a i‖ / rNorm - ‖a j‖ / rNorm) ^ 2 =
            2 * ((J.card : ℝ) * ∑ i ∈ J, (‖a i‖ / rNorm) ^ 2 -
              (∑ i ∈ J, ‖a i‖ / rNorm) ^ 2) := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        linarith
      rw [hsum1, one_pow, ← hg_parseval] at hsq_le
      have hJ_le : (J.card : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hJ_card
      exact hsq_le.trans (mul_le_mul_of_nonneg_right hJ_le (integral_nonneg fun _ ↦ sq_nonneg _))
    have hη_le_A : η ≤ (1 / 100 : ℝ) * (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
      dsimp [η]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hg_bounds :
        (1 / 2 : ℝ) * (∫ ω, ‖g ω‖ ^ 2 ∂μ) ≤ (m : ℝ)⁻¹ * (∑ r : Fin m, ‖g (ξ r)‖ ^ 2) ∧
        (m : ℝ)⁻¹ * (∑ r : Fin m, ‖g (ξ r)‖ ^ 2) ≤ (3 / 2 : ℝ) * (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
      have habs := abs_le.mp hdisc
      constructor <;> linarith
    have hint_scale :
        ∫ ω, ‖(∑ j ∈ J, a j • D j) ω‖ ^ 2 ∂μ = rNorm ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
      simp_rw [hfnorm, integral_const_mul]
    have hsum_scale :
        (m : ℝ)⁻¹ * (∑ r : Fin m, ‖(∑ j ∈ J, a j • D j) (ξ r)‖ ^ 2) =
          rNorm ^ 2 * ((m : ℝ)⁻¹ * ∑ r : Fin m, ‖g (ξ r)‖ ^ 2) := by
      simp_rw [hfnorm, ← Finset.mul_sum]
      ring
    rw [hint_scale, hsum_scale]
    have hr2 : 0 ≤ rNorm ^ 2 := sq_nonneg _
    constructor
    · nlinarith [hg_bounds.1]
    · nlinarith [hg_bounds.2]

end FinalTheorem

end PaperLib.Analysis.Approximation.UniversalDiscretization
