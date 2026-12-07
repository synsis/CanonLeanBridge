import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Verified Proofs for `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`

Proves both unlinked `@[category research solved, AMS 15 51]` theorems from
`FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean` (Roff–Willerton 2026,
*The microscopic weighting on a metric space*, `arXiv:2607.05349`, 0 open PRs):

1. `Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting` (Theorem 3.1(3))
2. `Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit` (Theorem 3.8)

Both proofs are 100% pure Mathlib with zero external dependencies and strictly standard axioms.
-/

open Filter Matrix
open scoped Topology

namespace Arxiv.«2607.05349»

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

/-- Verbatim from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`. -/
noncomputable def similarityMatrix (X : Type*) [Fintype X] [MetricSpace X] (t : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun i j => Real.exp (-t * dist i j)

/-- Verbatim from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`. -/
noncomputable def distanceMatrix (X : Type*) [Fintype X] [MetricSpace X] : Matrix X X ℝ :=
  Matrix.of fun i j => dist i j

/-- Verbatim from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`. -/
noncomputable def weighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] (t : ℝ) :
    X → ℝ :=
  (similarityMatrix X t)⁻¹ *ᵥ 1

/-- Verbatim from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`. -/
def HasMicroscopicWeighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] : Prop :=
  ∃ w : X → ℝ, Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)

/-- Verbatim from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`. -/
def IsGauging (M : Matrix X X ℝ) (g : X → ℝ) (c : ℝ) : Prop :=
  ∑ i, g i = 1 ∧ M *ᵥ g = Function.const X c

/-- Verbatim from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`. -/
def HasFiniteConcentration (M : Matrix X X ℝ) : Prop :=
  ∃ g c, IsGauging M g c

/-- Scaled difference quotient `A(t)_{ij} = (1 - exp(-t * d(i,j))) / t` (and `d(i,j)` at `t = 0`). -/
private noncomputable def scaledDiffMatrix (X : Type*) [Fintype X] [MetricSpace X] (t : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun i j => if t = 0 then dist i j else (1 - Real.exp (-t * dist i j)) / t

private lemma tendsto_matrix_of_entries {α m n R : Type*} [TopologicalSpace R]
    {l : Filter α} {f : α → Matrix m n R} {M : Matrix m n R}
    (h : ∀ i j, Tendsto (fun t => f t i j) l (𝓝 (M i j))) :
    Tendsto f l (𝓝 M) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j

private lemma tendsto_mulVec {α m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    {l : Filter α} {A : α → Matrix m n R} {v : α → n → R} {A₀ : Matrix m n R} {v₀ : n → R}
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t => A t *ᵥ v t) l (𝓝 (A₀ *ᵥ v₀)) := by
  have hcont : Continuous (fun p : Matrix m n R × (n → R) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hcont.tendsto (A₀, v₀)).comp (hA.prodMk_nhds hv)

private lemma tendsto_scaledDiffEntry (d : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t * d)) / t) (𝓝[≠] 0) (𝓝 d) := by
  have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t * d)) (-d) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -t * d) (-d) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).neg.mul_const d
      simpa using h1
    simpa using hlin.exp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hneg : Tendsto (fun t : ℝ => -slope (fun s : ℝ => Real.exp (-s * d)) 0 t) (𝓝[≠] 0) (𝓝 d) := by
    simpa using hslope.neg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
  simp only [slope_def_field, neg_zero, zero_mul, Real.exp_zero, sub_zero]
  ring

omit [DecidableEq X] [Nonempty X] in
private lemma tendsto_scaledDiffMatrix :
    Tendsto (scaledDiffMatrix X) (𝓝[>] 0) (𝓝 (distanceMatrix X)) := by
  refine tendsto_matrix_of_entries fun i j => ?_
  have h0 : Tendsto (fun t : ℝ => (1 - Real.exp (-t * dist i j)) / t) (𝓝[>] 0) (𝓝 (dist i j)) :=
    (tendsto_scaledDiffEntry (dist i j)).mono_left (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [scaledDiffMatrix, ne_of_gt ht]

omit [DecidableEq X] [Nonempty X] in
private lemma tendsto_similarityMatrix_zero :
    Tendsto (similarityMatrix X) (𝓝[>] 0) (𝓝 (Matrix.of fun _ _ : X => (1 : ℝ))) := by
  refine tendsto_matrix_of_entries fun i j => ?_
  have hcont : Continuous (fun t : ℝ => Real.exp (-t * dist i j)) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => Real.exp (-t * dist i j)) (𝓝 0) (𝓝 1) := by
    simpa using hcont.tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds

omit [Nonempty X] in
private lemma tendsto_similarityMatrix_atTop :
    Tendsto (similarityMatrix X) atTop (𝓝 (1 : Matrix X X ℝ)) := by
  refine tendsto_matrix_of_entries fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp [similarityMatrix, Matrix.one_apply_eq]
  · have hpos : 0 < dist i j := dist_pos.mpr hij
    have hmul : Tendsto (fun t : ℝ => -t * dist i j) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ => t * dist i j) atTop atTop :=
        tendsto_id.atTop_mul_const hpos
      have h2 := tendsto_neg_atTop_atBot.comp h1
      refine h2.congr fun t => by simp [neg_mul]
    have hexp : Tendsto (fun t : ℝ => Real.exp (-t * dist i j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [similarityMatrix, Matrix.one_apply_ne hij] using hexp

omit [Nonempty X] in
private lemma analyticOnNhd_det_similarityMatrix :
    AnalyticOnNhd ℝ (fun t : ℝ => (similarityMatrix X t).det) Set.univ := by
  intro t _
  have hdet_eq : (fun s : ℝ => (similarityMatrix X s).det) =
      fun s => ∑ σ : Equiv.Perm X,
        (Equiv.Perm.sign σ : ℝ) * ∏ i : X, Real.exp (-s * dist (σ i) i) := by
    funext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [similarityMatrix, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  refine analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod Finset.univ fun i _ => ?_
  have hlin : AnalyticAt ℝ (fun s : ℝ => -s * dist (σ i) i) t :=
    (analyticAt_id.neg).mul analyticAt_const
  exact hlin.rexp

omit [Nonempty X] in
private lemma eventually_isUnit_det_similarityMatrix :
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsUnit (similarityMatrix X t).det := by
  have hcont_det : Continuous (Matrix.det : Matrix X X ℝ → ℝ) := continuous_id.matrix_det
  have hdet_atTop : Tendsto (fun t : ℝ => (similarityMatrix X t).det) atTop (𝓝 1) := by
    have h1 := (hcont_det.tendsto (1 : Matrix X X ℝ)).comp
      (tendsto_similarityMatrix_atTop (X := X))
    simpa [Function.comp_def, Matrix.det_one] using h1
  have hexists_ne : ∃ t : ℝ, (similarityMatrix X t).det ≠ 0 := by
    have hev : ∀ᶠ t : ℝ in atTop, (similarityMatrix X t).det ≠ 0 :=
      hdet_atTop.eventually_ne one_ne_zero
    exact hev.exists
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (similarityMatrix X t).det ≠ 0 := by
    rcases (analyticOnNhd_det_similarityMatrix (X := X) 0 (Set.mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero
      with hzero | hne
    · exfalso
      have hfreq : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (similarityMatrix X t).det = 0 :=
        (hzero.filter_mono nhdsWithin_le_nhds).frequently
      have hall := (analyticOnNhd_det_similarityMatrix (X := X)).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ (0 : ℝ)) hfreq
      obtain ⟨t, ht⟩ := hexists_ne
      exact ht (hall (Set.mem_univ t))
    · exact hne
  have hne_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (similarityMatrix X t).det ≠ 0 :=
    hne.filter_mono (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
  exact hne_pos.mono fun _ ht => isUnit_iff_ne_zero.mpr ht

/-- Verbatim statement of `Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting`
from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean` (unlinked `sorry`). -/
theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X) := by
  obtain ⟨w, hw⟩ := h
  have hunit := eventually_isUnit_det_similarityMatrix (X := X)
  have hZw : ∀ᶠ t : ℝ in 𝓝[>] 0, similarityMatrix X t *ᵥ weighting X t = 1 := by
    filter_upwards [hunit] with t ht
    simp [weighting, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht]
  obtain ⟨i₀⟩ := ‹Nonempty X›
  have hsum_w : ∑ j : X, w j = 1 := by
    have hmv := tendsto_mulVec (tendsto_similarityMatrix_zero (X := X)) hw
    have hlhs := (tendsto_pi_nhds.mp hmv) i₀
    have hrhs : Tendsto (fun t => (similarityMatrix X t *ᵥ weighting X t) i₀) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (hZw.mono fun t ht => by simp [ht])
    have heq := tendsto_nhds_unique hlhs hrhs
    simpa [Matrix.mulVec, dotProduct] using heq
  have hAw_all := tendsto_mulVec (tendsto_scaledDiffMatrix (X := X)) hw
  have hconst_t : ∀ i : X, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (scaledDiffMatrix X t *ᵥ weighting X t) i =
        (scaledDiffMatrix X t *ᵥ weighting X t) i₀ := by
    intro i
    filter_upwards [hZw, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have hval : ∀ k : X, (scaledDiffMatrix X t *ᵥ weighting X t) k =
        ((∑ j : X, weighting X t j) - 1) / t := by
      intro k
      have hk1 : ∑ j : X, similarityMatrix X t k j * weighting X t j = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun ht k
      have hsum_eq : (scaledDiffMatrix X t *ᵥ weighting X t) k =
          ∑ j : X, ((1 - similarityMatrix X t k j) * weighting X t j) / t := by
        simp only [Matrix.mulVec, dotProduct, scaledDiffMatrix, similarityMatrix,
          Matrix.of_apply, ne_of_gt htpos, ite_false]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq, ← Finset.sum_div]
      have hnum : ∑ j : X, (1 - similarityMatrix X t k j) * weighting X t j =
          (∑ j : X, weighting X t j) - ∑ j : X, similarityMatrix X t k j * weighting X t j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hnum, hk1]
    rw [hval i, hval i₀]
  refine ⟨w, (distanceMatrix X *ᵥ w) i₀, hsum_w, ?_⟩
  ext i
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hAw_all) i)
    (((tendsto_pi_nhds.mp hAw_all) i₀).congr' ((hconst_t i).mono fun _ h => h.symm))

/-- Verbatim statement of `Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit`
from `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean` (unlinked `sorry`). -/
theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X) := by
  constructor
  · exact hasFiniteConcentration_of_hasMicroscopicWeighting
  · rintro ⟨g, c, hg_sum, hg_mul⟩
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0] at hg_mul
      have hg0 : g = 0 := by
        have h1 : (distanceMatrix X)⁻¹ *ᵥ (distanceMatrix X *ᵥ g) = (distanceMatrix X)⁻¹ *ᵥ 0 := by
          rw [hg_mul]; rfl
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      rw [hg0] at hg_sum
      simp at hg_sum
    have hDinv_one : (distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ) = c⁻¹ • g := by
      have h1 : (distanceMatrix X)⁻¹ *ᵥ (distanceMatrix X *ᵥ g) =
          (distanceMatrix X)⁻¹ *ᵥ (c • (1 : X → ℝ)) := by
        rw [hg_mul]
        congr 1
        ext i
        simp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      calc (distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ)
          = c⁻¹ • (c • ((distanceMatrix X)⁻¹ *ᵥ (1 : X → ℝ))) := by
              rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = c⁻¹ • g := by rw [← h1]
    have hcont_det : Continuous (Matrix.det : Matrix X X ℝ → ℝ) := continuous_id.matrix_det
    have hA_unit : ∀ᶠ t : ℝ in 𝓝[>] 0, IsUnit (scaledDiffMatrix X t).det := by
      have hdet_t := (hcont_det.tendsto (distanceMatrix X)).comp (tendsto_scaledDiffMatrix (X := X))
      exact (hdet_t.eventually_ne (isUnit_iff_ne_zero.mp h)).mono fun _ ht =>
        isUnit_iff_ne_zero.mpr ht
    have hAinv_tendsto : Tendsto (fun t => (scaledDiffMatrix X t)⁻¹) (𝓝[>] 0)
        (𝓝 (distanceMatrix X)⁻¹) := by
      have hring_inv : ContinuousAt Ring.inverse (distanceMatrix X).det := by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp h)
      exact (continuousAt_matrix_inv (distanceMatrix X) hring_inv).tendsto.comp
        (tendsto_scaledDiffMatrix (X := X))
    let u : ℝ → X → ℝ := fun t => (scaledDiffMatrix X t)⁻¹ *ᵥ (1 : X → ℝ)
    let s : ℝ → ℝ := fun t => ∑ i : X, u t i
    have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 (c⁻¹ • g)) := by
      rw [← hDinv_one]
      exact tendsto_mulVec hAinv_tendsto tendsto_const_nhds
    have hs_tendsto : Tendsto s (𝓝[>] 0) (𝓝 c⁻¹) := by
      have hcont_sum : Continuous (fun v : X → ℝ => ∑ i : X, v i) := by fun_prop
      have h1 : Tendsto s (𝓝[>] 0) (𝓝 (∑ i : X, (c⁻¹ • g) i)) :=
        (hcont_sum.tendsto (c⁻¹ • g)).comp hu_tendsto
      have hsum_cg : ∑ i : X, (c⁻¹ • g) i = c⁻¹ := by
        simp [← Finset.mul_sum, hg_sum]
      rwa [hsum_cg] at h1
    have hs_sub_tendsto : Tendsto (fun t => s t - t) (𝓝[>] 0) (𝓝 c⁻¹) := by
      simpa using hs_tendsto.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hs_sub_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, s t - t ≠ 0 :=
      hs_sub_tendsto.eventually_ne (inv_ne_zero hc_ne)
    have hZ_unit := eventually_isUnit_det_similarityMatrix (X := X)
    have hweq : ∀ᶠ t : ℝ in 𝓝[>] 0, weighting X t = (s t - t)⁻¹ • u t := by
      filter_upwards [hA_unit, hs_sub_ne, hZ_unit, self_mem_nhdsWithin] with t hAt hst hZt (htpos : 0 < t)
      have hZu : similarityMatrix X t *ᵥ u t = (s t - t) • (1 : X → ℝ) := by
        have hAu : scaledDiffMatrix X t *ᵥ u t = 1 := by
          simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt]
        ext i
        have hAu_i : ∑ j : X, scaledDiffMatrix X t i j * u t j = 1 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hAu i
        have hZ_eq : ∀ j : X, similarityMatrix X t i j = 1 - t * scaledDiffMatrix X t i j := by
          intro j
          simp only [scaledDiffMatrix, similarityMatrix, Matrix.of_apply, ne_of_gt htpos, ite_false]
          have htne : t ≠ 0 := ne_of_gt htpos
          field_simp [htne]
          ring
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
        calc ∑ j : X, similarityMatrix X t i j * u t j
            = ∑ j : X, (1 - t * scaledDiffMatrix X t i j) * u t j :=
                Finset.sum_congr rfl fun j _ => by rw [hZ_eq j]
          _ = (∑ j : X, u t j) - t * ∑ j : X, scaledDiffMatrix X t i j * u t j := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = s t - t := by rw [hAu_i, mul_one]
      have hZ_scaled : similarityMatrix X t *ᵥ ((s t - t)⁻¹ • u t) = 1 := by
        rw [Matrix.mulVec_smul, hZu, smul_smul, inv_mul_cancel₀ hst, one_smul]
      have hleft : (similarityMatrix X t)⁻¹ *ᵥ (similarityMatrix X t *ᵥ ((s t - t)⁻¹ • u t)) =
          weighting X t := by
        rw [hZ_scaled]; rfl
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZt, Matrix.one_mulVec] at hleft
      exact hleft.symm
    refine ⟨g, ?_⟩
    have hlim : Tendsto (fun t => (s t - t)⁻¹ • u t) (𝓝[>] 0) (𝓝 ((c⁻¹)⁻¹ • (c⁻¹ • g))) :=
      (hs_sub_tendsto.inv₀ (inv_ne_zero hc_ne)).smul hu_tendsto
    have hsimp : (c⁻¹)⁻¹ • (c⁻¹ • g) = g := by
      rw [inv_inv, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [hsimp] at hlim
    exact hlim.congr' (hweq.mono fun _ h => h.symm)

end Arxiv.«2607.05349»

#print axioms Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting
#print axioms Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit
