import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Verified Pure-Mathlib Proof for `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean` (`volume_lpSum_eq_of_isParallelogramAtOrigin`)

Proves the verbatim `FormalConjectures` theorem
`Arxiv.«2607.03582».volume_lpSum_eq_of_isParallelogramAtOrigin`
(`@[category research solved, AMS 52]`, unlinked `sorry`, 0 open PRs):

> For any planar parallelogram `K` with a vertex at the origin and any Hölder conjugate exponents
> `1 < p`, `1 / p + 1 / q = 1`,
> `volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K`
> where `rsConstant q = 2 * Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) + 2`.

Proof architecture (100% pure Mathlib):
1. **Linear Equivariance:** Map the unit square `K₀ = [0, 1]²` onto `K = convexHull {0, a, b, a+b}`
   via the linear isomorphism `T : ℝ² ≃ₗ[ℝ] ℝ²` sending `(e₀, e₁) ↦ (a, b)`. Using the inner-product
   adjoint `T^*`, show `supportFunction (T '' S) u = supportFunction S (T^* u)`, hence
   `lpSum p K (-K) = T '' lpSum p K₀ (-K₀)`. By `addHaar_image_linearMap`, this reduces the theorem
   to `volume K₀ = 1` and `volume (lpSum p K₀ (-K₀)) = ENNReal.ofReal (rsConstant q)`.
2. **Exact Identification of `lpSum p K₀ (-K₀)`:** Compute
   `supportFunction K₀ u = max (u 0) 0 + max (u 1) 0` and
   `supportFunction (-K₀) u = max (-u 0) 0 + max (-u 1) 0`. Using Young's inequality (for `⊇`) and
   testing against `(± a^(q-1), ∓ b^(q-1))` (for `⊆`), prove that `lpSum p K₀ (-K₀)` consists of
   `[0, 1]²` in Quadrant I, `[-1, 0]²` in Quadrant III, `{(-x)^q + y^q ≤ 1}` in Quadrant II, and
   `{x^q + (-y)^q ≤ 1}` in Quadrant IV.
3. **Tonelli Volume Calculation:** Transport `volume` on `ℝ² = EuclideanSpace ℝ (Fin 2)` to
   `ℝ × ℝ` via `PiLp.volume_preserving_toLp` and `volume_preserving_finTwoArrow`. Decomposing into
   4 disjoint open-axis quadrants (up to measure-zero coordinate axes), compute
   `volume (lpSum p K₀ (-K₀)) = ENNReal.ofReal (2 * ∫ x in Ioo 0 1, (1 - x^q)^(1/q) + 2)`.
4. **Beta–Gamma Evaluation:** Substitute `x = t ^ (1 / q)` via `integral_comp_rpow_Ioi_of_pos` and
   evaluate `∫ t in 0..1, t^(1/q - 1) * (1 - t)^(1/q)` via `Complex.Gamma_mul_Gamma_eq_betaIntegral`
   and `Real.Gamma_add_one` to obtain `Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q)`.
-/

open MeasureTheory Real Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open scoped EuclideanGeometry Pointwise

namespace Arxiv.«2607.03582»

/-- Verbatim from `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean`. -/
noncomputable def supportFunction (K : Set ℝ²) (u : ℝ²) : ℝ := ⨆ x : K, inner ℝ (x : ℝ²) u

/-- Verbatim from `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean`. -/
noncomputable def lpSum (p : ℝ) (K L : Set ℝ²) : Set ℝ² :=
  {x | ∀ u : ℝ², inner ℝ x u ≤ (supportFunction K u ^ p + supportFunction L u ^ p) ^ (1 / p)}

/-- Verbatim from `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean`. -/
noncomputable def rsConstant (q : ℝ) : ℝ :=
  2 * Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) + 2

/-- Verbatim from `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean`. -/
def IsParallelogramAtOrigin (K : Set ℝ²) : Prop :=
  ∃ a b : ℝ², LinearIndependent ℝ ![a, b] ∧ K = convexHull ℝ {0, a, b, a + b}

section Helpers

/-- Construct a vector in `ℝ²` from its two coordinates. -/
private noncomputable def mkR2 (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

@[simp] private lemma mkR2_zero (x y : ℝ) : mkR2 x y 0 = x := rfl
@[simp] private lemma mkR2_one (x y : ℝ) : mkR2 x y 1 = y := rfl

private lemma inner_R2 (x u : ℝ²) : inner ℝ x u = x 0 * u 0 + x 1 * u 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma ext_R2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The unit square `[0, 1]²` in `ℝ²`. -/
private def unitSquare : Set ℝ² :=
  {x : ℝ² | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}

private lemma unitSquare_eq_convexHull :
    unitSquare = convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) := by
  apply Subset.antisymm
  · intro x hx
    have h0_mem : (0 : ℝ²) ∈ convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) :=
      subset_convexHull ℝ _ (by simp)
    have h1_mem : mkR2 1 0 ∈ convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) :=
      subset_convexHull ℝ _ (by simp)
    have h2_mem : mkR2 0 1 ∈ convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) :=
      subset_convexHull ℝ _ (by simp)
    have h3_mem : mkR2 1 0 + mkR2 0 1 ∈
        convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) :=
      subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²)
    set s := x 0
    set t := x 1
    have hs0 : 0 ≤ s := hx.1.1
    have hs1 : 0 ≤ 1 - s := by linarith [hx.1.2]
    have ht0 : 0 ≤ t := hx.2.1
    have ht1 : 0 ≤ 1 - t := by linarith [hx.2.2]
    have hp1 : (1 - t) • (0 : ℝ²) + t • mkR2 0 1 ∈
        convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) :=
      hconv h0_mem h2_mem ht1 ht0 (by ring)
    have hp2 : (1 - t) • mkR2 1 0 + t • (mkR2 1 0 + mkR2 0 1) ∈
        convexHull ℝ ({0, mkR2 1 0, mkR2 0 1, mkR2 1 0 + mkR2 0 1} : Set ℝ²) :=
      hconv h1_mem h3_mem ht1 ht0 (by ring)
    have hcomb := hconv hp1 hp2 hs1 hs0 (by ring)
    have hx_eq : x = (1 - s) • ((1 - t) • (0 : ℝ²) + t • mkR2 0 1) +
        s • ((1 - t) • mkR2 1 0 + t • (mkR2 1 0 + mkR2 0 1)) := by
      apply ext_R2 <;> simp [s, t] <;> ring
    rwa [hx_eq]
  · refine convexHull_min ?_ ?_
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [unitSquare]
    · intro x hx y hy a b ha hb hab
      simp only [unitSquare, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

/-- Support function of `unitSquare`: `h_{K₀}(u) = max (u 0) 0 + max (u 1) 0`. -/
private lemma supportFunction_unitSquare (u : ℝ²) :
    supportFunction unitSquare u = max (u 0) 0 + max (u 1) 0 := by
  unfold supportFunction
  have : Nonempty unitSquare := ⟨⟨0, by simp [unitSquare]⟩⟩
  apply le_antisymm
  · refine ciSup_le fun ⟨x, hx⟩ => ?_
    rw [inner_R2]
    have h0 : x 0 * u 0 ≤ max (u 0) 0 := by
      rcases le_total (u 0) 0 with h | h
      · have : x 0 * u 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.1.1 h
        linarith [le_max_right (u 0) 0]
      · have : x 0 * u 0 ≤ 1 * u 0 := mul_le_mul_of_nonneg_right hx.1.2 h
        linarith [le_max_left (u 0) 0]
    have h1 : x 1 * u 1 ≤ max (u 1) 0 := by
      rcases le_total (u 1) 0 with h | h
      · have : x 1 * u 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.2.1 h
        linarith [le_max_right (u 1) 0]
      · have : x 1 * u 1 ≤ 1 * u 1 := mul_le_mul_of_nonneg_right hx.2.2 h
        linarith [le_max_left (u 1) 0]
    linarith
  · let x0 : ℝ² := mkR2 (if 0 ≤ u 0 then 1 else 0) (if 0 ≤ u 1 then 1 else 0)
    have hx0 : x0 ∈ unitSquare := by
      dsimp only [x0, unitSquare]
      constructor <;> (simp only [mkR2_zero, mkR2_one]; split_ifs <;> simp)
    have hbdd : BddAbove (range fun x : unitSquare => inner ℝ (x : ℝ²) u) := by
      refine ⟨max (u 0) 0 + max (u 1) 0, ?_⟩
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      dsimp only
      rw [inner_R2]
      have h0 : x 0 * u 0 ≤ max (u 0) 0 := by
        rcases le_total (u 0) 0 with h | h
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx.1.1 h) (le_max_right _ _)
        · exact le_trans (by nlinarith [hx.1.2]) (le_max_left _ _)
      have h1 : x 1 * u 1 ≤ max (u 1) 0 := by
        rcases le_total (u 1) 0 with h | h
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx.2.1 h) (le_max_right _ _)
        · exact le_trans (by nlinarith [hx.2.2]) (le_max_left _ _)
      linarith
    have hle := le_ciSup hbdd ⟨x0, hx0⟩
    have hval : inner ℝ x0 u = max (u 0) 0 + max (u 1) 0 := by
      rw [inner_R2]
      dsimp only [x0]
      simp only [mkR2_zero, mkR2_one]
      by_cases h0 : 0 ≤ u 0 <;> by_cases h1 : 0 ≤ u 1
      · simp [h0, h1]
      · simp [h0, h1, max_eq_right (le_of_not_ge h1)]
      · simp [h0, h1, max_eq_right (le_of_not_ge h0)]
      · simp [h0, h1, max_eq_right (le_of_not_ge h0), max_eq_right (le_of_not_ge h1)]
    linarith

/-- Support function of `-unitSquare`: `h_{-K₀}(u) = max (-u 0) 0 + max (-u 1) 0`. -/
private lemma supportFunction_neg_unitSquare (u : ℝ²) :
    supportFunction (-unitSquare) u = max (-u 0) 0 + max (-u 1) 0 := by
  have hneg : supportFunction (-unitSquare) u = supportFunction unitSquare (-u) := by
    unfold supportFunction
    let e : unitSquare ≃ (-unitSquare : Set ℝ²) :=
      { toFun := fun x => ⟨-x.1, Set.neg_mem_neg.mpr x.2⟩
        invFun := fun x => ⟨-x.1, by have h := x.2; rwa [Set.mem_neg] at h⟩
        left_inv := fun x => Subtype.ext (neg_neg x.1)
        right_inv := fun x => Subtype.ext (neg_neg x.1) }
    rw [← e.symm.iSup_comp]
    congr 1
    ext x
    simp [e, inner_neg_left, inner_neg_right]
  rw [hneg, supportFunction_unitSquare]
  simp

/-- Two-term Hölder inequality for nonnegative reals `α, β, a, b ≥ 0`. -/
private lemma holder_two {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    {α β a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α * a + β * b ≤ (α ^ q + β ^ q) ^ (1 / q) * (a ^ p + b ^ p) ^ (1 / p) := by
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    simpa [one_div] using hq
  have hq_pos : 0 < q := hconj.symm.pos
  have hp_pos : 0 < p := hconj.pos
  by_cases hA : α ^ q + β ^ q = 0
  · have hα0 : α = 0 := by
      have h1 : α ^ q = 0 := by linarith [rpow_nonneg hα q, rpow_nonneg hβ q]
      exact (rpow_eq_zero hα hq_pos.ne').mp h1
    have hβ0 : β = 0 := by
      have h1 : β ^ q = 0 := by linarith [rpow_nonneg hα q, rpow_nonneg hβ q]
      exact (rpow_eq_zero hβ hq_pos.ne').mp h1
    simp [hα0, hβ0]; positivity
  · by_cases hB : a ^ p + b ^ p = 0
    · have ha0 : a = 0 := by
        have h1 : a ^ p = 0 := by linarith [rpow_nonneg ha p, rpow_nonneg hb p]
        exact (rpow_eq_zero ha hp_pos.ne').mp h1
      have hb0 : b = 0 := by
        have h1 : b ^ p = 0 := by linarith [rpow_nonneg ha p, rpow_nonneg hb p]
        exact (rpow_eq_zero hb hp_pos.ne').mp h1
      simp [ha0, hb0]; positivity
    · have hA_pos : 0 < α ^ q + β ^ q := lt_of_le_of_ne (by positivity) (Ne.symm hA)
      have hB_pos : 0 < a ^ p + b ^ p := lt_of_le_of_ne (by positivity) (Ne.symm hB)
      set N1 := (α ^ q + β ^ q) ^ (1 / q)
      set N2 := (a ^ p + b ^ p) ^ (1 / p)
      have hN1_pos : 0 < N1 := rpow_pos_of_pos hA_pos _
      have hN2_pos : 0 < N2 := rpow_pos_of_pos hB_pos _
      have hy1 := Real.young_inequality_of_nonneg (a := a / N2) (b := α / N1)
        (div_nonneg ha hN2_pos.le) (div_nonneg hα hN1_pos.le) hconj
      have hy2 := Real.young_inequality_of_nonneg (a := b / N2) (b := β / N1)
        (div_nonneg hb hN2_pos.le) (div_nonneg hβ hN1_pos.le) hconj
      have hN1q : N1 ^ q = α ^ q + β ^ q := by
        dsimp only [N1]; rw [← rpow_mul hA_pos.le, one_div_mul_cancel hq_pos.ne', rpow_one]
      have hN2p : N2 ^ p = a ^ p + b ^ p := by
        dsimp only [N2]; rw [← rpow_mul hB_pos.le, one_div_mul_cancel hp_pos.ne', rpow_one]
      have hsum : (a / N2) * (α / N1) + (b / N2) * (β / N1) ≤ 1 := by
        calc (a / N2) * (α / N1) + (b / N2) * (β / N1)
            ≤ ((a / N2) ^ p / p + (α / N1) ^ q / q) +
              ((b / N2) ^ p / p + (β / N1) ^ q / q) := add_le_add hy1 hy2
          _ = (a ^ p + b ^ p) / (N2 ^ p * p) + (α ^ q + β ^ q) / (N1 ^ q * q) := by
                rw [div_rpow ha hN2_pos.le, div_rpow hb hN2_pos.le,
                  div_rpow hα hN1_pos.le, div_rpow hβ hN1_pos.le]
                ring
          _ = 1 / p + 1 / q := by
                rw [hN2p, hN1q]
                field_simp [hA_pos.ne', hB_pos.ne', hp_pos.ne', hq_pos.ne']
          _ = 1 := hq
      have hmul := mul_le_mul_of_nonneg_right hsum (mul_pos hN1_pos hN2_pos).le
      have hlhs : ((a / N2) * (α / N1) + (b / N2) * (β / N1)) * (N1 * N2) = α * a + β * b := by
        field_simp [hN1_pos.ne', hN2_pos.ne']
      linarith

/-- Explicit four-quadrant description of `lpSum p unitSquare (-unitSquare)`. -/
private def lpUnitBody (q : ℝ) : Set ℝ² :=
  {x : ℝ² |
    x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 ∧
    (x 0 ≤ 0 → 0 ≤ x 1 → (-x 0) ^ q + (x 1) ^ q ≤ 1) ∧
    (0 ≤ x 0 → x 1 ≤ 0 → (x 0) ^ q + (-x 1) ^ q ≤ 1)}

private lemma lpSum_unitSquare_eq {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    lpSum p unitSquare (-unitSquare) = lpUnitBody q := by
  have hp_pos : 0 < p := by linarith
  have hq_gt1 : 1 < q := by
    have hinv : 1 / q = 1 - 1 / p := by linarith
    have h1 : 0 < 1 / q := by
      rw [hinv]
      have : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
      linarith
    have hq_pos : 0 < q := by
      by_contra h
      have hle : q ≤ 0 := le_of_not_gt h
      have : 1 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
      linarith
    have h2 : 1 / q < 1 := by
      rw [hinv]
      have : 0 < 1 / p := by positivity
      linarith
    exact (div_lt_one hq_pos).mp h2
  have hq_pos : 0 < q := by linarith
  have hqp : (q - 1) * p = q := by
    have h1 : (p - 1) * q = p := by
      field_simp [hp_pos.ne', hq_pos.ne'] at hq
      linarith
    linarith
  ext x
  simp only [lpSum, mem_ofPred_eq, supportFunction_unitSquare, supportFunction_neg_unitSquare,
    lpUnitBody, mem_Icc]
  constructor
  · intro hx
    have hx0_le : x 0 ≤ 1 := by
      have h := hx (mkR2 1 0)
      rw [inner_R2] at h
      simp [Real.zero_rpow hp_pos.ne', Real.one_rpow] at h
      exact h
    have hx0_ge : -1 ≤ x 0 := by
      have h := hx (mkR2 (-1) 0)
      rw [inner_R2] at h
      simp [Real.zero_rpow hp_pos.ne', Real.one_rpow] at h
      linarith
    have hx1_le : x 1 ≤ 1 := by
      have h := hx (mkR2 0 1)
      rw [inner_R2] at h
      simp [Real.zero_rpow hp_pos.ne', Real.one_rpow] at h
      exact h
    have hx1_ge : -1 ≤ x 1 := by
      have h := hx (mkR2 0 (-1))
      rw [inner_R2] at h
      simp [Real.zero_rpow hp_pos.ne', Real.one_rpow] at h
      linarith
    have hquad_bound : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 →
        (∀ u0 u1 : ℝ, 0 ≤ u0 → 0 ≤ u1 → a * u0 + b * u1 ≤ (u1 ^ p + u0 ^ p) ^ (1 / p)) →
        a ^ q + b ^ q ≤ 1 := by
      intro a b ha hb ha1 hb1 htest
      by_cases ha0 : a = 0
      · rw [ha0, Real.zero_rpow hq_pos.ne', zero_add]
        exact Real.rpow_le_one hb hb1 hq_pos.le
      · by_cases hb0 : b = 0
        · rw [hb0, Real.zero_rpow hq_pos.ne', add_zero]
          exact Real.rpow_le_one ha ha1 hq_pos.le
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have h := htest (a ^ (q - 1)) (b ^ (q - 1)) (by positivity) (by positivity)
          have hl1 : a * a ^ (q - 1) = a ^ q := by
            calc a * a ^ (q - 1) = a ^ (1 : ℝ) * a ^ (q - 1) := by rw [Real.rpow_one]
              _ = a ^ (1 + (q - 1)) := (Real.rpow_add ha_pos _ _).symm
              _ = a ^ q := by ring_nf
          have hl2 : b * b ^ (q - 1) = b ^ q := by
            calc b * b ^ (q - 1) = b ^ (1 : ℝ) * b ^ (q - 1) := by rw [Real.rpow_one]
              _ = b ^ (1 + (q - 1)) := (Real.rpow_add hb_pos _ _).symm
              _ = b ^ q := by ring_nf
          have hr1 : (a ^ (q - 1)) ^ p = a ^ q := by
            rw [← Real.rpow_mul ha, hqp]
          have hr2 : (b ^ (q - 1)) ^ p = b ^ q := by
            rw [← Real.rpow_mul hb, hqp]
          rw [hl1, hl2, hr1, hr2, add_comm (b ^ q)] at h
          set S := a ^ q + b ^ q
          have hS_pos : 0 < S := by positivity
          have hS_le : S ^ (1 / q) ≤ 1 := by
            have hmul : S ^ (1 / q) * S ^ (1 / p) = S := by
              rw [← Real.rpow_add hS_pos, add_comm, hq, Real.rpow_one]
            have hSp_pos : 0 < S ^ (1 / p) := rpow_pos_of_pos hS_pos _
            nlinarith
          have hpow := Real.rpow_le_rpow (rpow_nonneg hS_pos.le _) hS_le hq_pos.le
          rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hq_pos.ne', rpow_one, Real.one_rpow] at hpow
          exact hpow
    refine ⟨⟨hx0_ge, hx0_le⟩, ⟨hx1_ge, hx1_le⟩, ?_, ?_⟩
    · intro hx0 hx1
      refine hquad_bound (by linarith) hx1 (by linarith) hx1_le fun u0 u1 hu0 hu1 => ?_
      have h := hx (mkR2 (-u0) u1)
      rw [inner_R2] at h
      simp only [mkR2_zero, mkR2_one, neg_neg] at h
      rw [max_eq_right (by linarith : -u0 ≤ 0), max_eq_left hu1, zero_add,
        max_eq_left hu0, max_eq_right (by linarith : -u1 ≤ 0), add_zero] at h
      linarith
    · intro hx0 hx1
      refine hquad_bound hx0 (by linarith) hx0_le (by linarith) fun u0 u1 hu0 hu1 => ?_
      have h := hx (mkR2 u0 (-u1))
      rw [inner_R2] at h
      simp only [mkR2_zero, mkR2_one, neg_neg] at h
      rw [max_eq_left hu0, max_eq_right (by linarith : -u1 ≤ 0), add_zero,
        max_eq_right (by linarith : -u0 ≤ 0), max_eq_left hu1, zero_add, add_comm (u0 ^ p)] at h
      linarith
  · rintro ⟨⟨hx0_ge, hx0_le⟩, ⟨hx1_ge, hx1_le⟩, hQ2, hQ4⟩ u
    rw [inner_R2]
    rcases le_total (u 0) 0 with hu0 | hu0 <;> rcases le_total (u 1) 0 with hu1 | hu1
    · -- Quadrant III for u: u 0 ≤ 0, u 1 ≤ 0
      rw [max_eq_right hu0, max_eq_right hu1, add_zero, Real.zero_rpow hp_pos.ne', zero_add,
        max_eq_left (by linarith : 0 ≤ -u 0), max_eq_left (by linarith : 0 ≤ -u 1),
        ← Real.rpow_mul (by linarith : 0 ≤ -u 0 + -u 1), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]
      nlinarith
    · -- Quadrant II for u: u 0 ≤ 0, 0 ≤ u 1
      rw [max_eq_right hu0, max_eq_left hu1, zero_add,
        max_eq_left (by linarith : 0 ≤ -u 0), max_eq_right (by linarith : -u 1 ≤ 0), add_zero]
      set α := max (-x 0) 0
      set β := max (x 1) 0
      have hα_nn : 0 ≤ α := le_max_right _ _
      have hβ_nn : 0 ≤ β := le_max_right _ _
      have hlin : x 0 * u 0 + x 1 * u 1 ≤ α * (-u 0) + β * u 1 := by
        have h1 : x 0 * u 0 = (-x 0) * (-u 0) := by ring
        have h2 : (-x 0) * (-u 0) ≤ α * (-u 0) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        have h3 : x 1 * u 1 ≤ β * u 1 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hu1
        linarith
      have hnorm : α ^ q + β ^ q ≤ 1 := by
        rcases le_total (x 0) 0 with hx0 | hx0 <;> rcases le_total (x 1) 0 with hx1 | hx1
        · rw [show α = -x 0 from max_eq_left (by linarith), show β = 0 from max_eq_right hx1,
            Real.zero_rpow hq_pos.ne', add_zero]
          exact Real.rpow_le_one (by linarith) (by linarith) hq_pos.le
        · rw [show α = -x 0 from max_eq_left (by linarith), show β = x 1 from max_eq_left hx1]
          exact hQ2 hx0 hx1
        · rw [show α = 0 from max_eq_right (by linarith), show β = 0 from max_eq_right hx1,
            Real.zero_rpow hq_pos.ne', add_zero]
          norm_num
        · rw [show α = 0 from max_eq_right (by linarith), show β = x 1 from max_eq_left hx1,
            Real.zero_rpow hq_pos.ne', zero_add]
          exact Real.rpow_le_one hx1 hx1_le hq_pos.le
      have hhold := holder_two hp hq hα_nn hβ_nn (by linarith : 0 ≤ -u 0) hu1
      have h1 : (α ^ q + β ^ q) ^ (1 / q) ≤ 1 :=
        Real.rpow_le_one (by positivity) hnorm (by positivity)
      have h2 : 0 ≤ ((-u 0) ^ p + u 1 ^ p) ^ (1 / p) :=
        rpow_nonneg (add_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg hu1 _)) _
      rw [add_comm (u 1 ^ p)]
      nlinarith
    · -- Quadrant IV for u: 0 ≤ u 0, u 1 ≤ 0
      rw [max_eq_left hu0, max_eq_right hu1, add_zero,
        max_eq_right (by linarith : -u 0 ≤ 0), max_eq_left (by linarith : 0 ≤ -u 1), zero_add]
      set α := max (x 0) 0
      set β := max (-x 1) 0
      have hα_nn : 0 ≤ α := le_max_right _ _
      have hβ_nn : 0 ≤ β := le_max_right _ _
      have hlin : x 0 * u 0 + x 1 * u 1 ≤ α * u 0 + β * (-u 1) := by
        have h1 : x 1 * u 1 = (-x 1) * (-u 1) := by ring
        have h2 : x 0 * u 0 ≤ α * u 0 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
        have h3 : (-x 1) * (-u 1) ≤ β * (-u 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        linarith
      have hnorm : α ^ q + β ^ q ≤ 1 := by
        rcases le_total (x 0) 0 with hx0 | hx0 <;> rcases le_total (x 1) 0 with hx1 | hx1
        · rw [show α = 0 from max_eq_right hx0, show β = -x 1 from max_eq_left (by linarith),
            Real.zero_rpow hq_pos.ne', zero_add]
          exact Real.rpow_le_one (by linarith) (by linarith) hq_pos.le
        · rw [show α = 0 from max_eq_right hx0, show β = 0 from max_eq_right (by linarith),
            Real.zero_rpow hq_pos.ne', add_zero]
          norm_num
        · rw [show α = x 0 from max_eq_left hx0, show β = -x 1 from max_eq_left (by linarith)]
          exact hQ4 hx0 hx1
        · rw [show α = x 0 from max_eq_left hx0, show β = 0 from max_eq_right (by linarith),
            Real.zero_rpow hq_pos.ne', add_zero]
          exact Real.rpow_le_one hx0 hx0_le hq_pos.le
      have hhold := holder_two hp hq hα_nn hβ_nn hu0 (by linarith : 0 ≤ -u 1)
      have h1 : (α ^ q + β ^ q) ^ (1 / q) ≤ 1 :=
        Real.rpow_le_one (by positivity) hnorm (by positivity)
      have h2 : 0 ≤ (u 0 ^ p + (-u 1) ^ p) ^ (1 / p) :=
        rpow_nonneg (add_nonneg (rpow_nonneg hu0 _) (rpow_nonneg (by linarith) _)) _
      nlinarith
    · -- Quadrant I for u: 0 ≤ u 0, 0 ≤ u 1
      rw [max_eq_left hu0, max_eq_left hu1,
        max_eq_right (by linarith : -u 0 ≤ 0), max_eq_right (by linarith : -u 1 ≤ 0),
        add_zero, Real.zero_rpow hp_pos.ne', add_zero,
        ← Real.rpow_mul (by linarith : 0 ≤ u 0 + u 1), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]
      nlinarith

/-- Beta integral evaluation: for `0 < q`,
`∫ x in Ioo 0 1, (1 - x ^ q) ^ (1 / q) = Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q)`. -/
private lemma integral_rpow_quadrant {q : ℝ} (hq : 0 < q) :
    ∫ x in Ioo (0 : ℝ) 1, (1 - x ^ q) ^ (1 / q) =
      Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) := by
  have h1q : 0 < 1 / q := by positivity
  -- Use integral_comp_rpow_Ioi_of_pos on g = indicator (Ioo 0 1) (fun x => (1 - x^q)^(1/q))
  let g : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun x => (1 - x ^ q) ^ (1 / q))
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) h1q
  have hrhs : ∫ y in Ioi (0 : ℝ), g y = ∫ x in Ioo (0 : ℝ) 1, (1 - x ^ q) ^ (1 / q) := by
    dsimp only [g]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  have hlhs : ∫ t in Ioi (0 : ℝ), (1 / q * t ^ (1 / q - 1)) • g (t ^ (1 / q)) =
      (1 / q) * ∫ t in Ioo (0 : ℝ) 1, t ^ (1 / q - 1) * (1 - t) ^ (1 / q) := by
    have hcongr : EqOn (fun t : ℝ => (1 / q * t ^ (1 / q - 1)) • g (t ^ (1 / q)))
        ((Ioo (0 : ℝ) 1).indicator fun t => (1 / q) * (t ^ (1 / q - 1) * (1 - t) ^ (1 / q)))
        (Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hmem_iff : t ^ (1 / q) ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
        simp only [mem_Ioo]
        constructor
        · rintro ⟨_, hlt⟩
          refine ⟨ht_pos, ?_⟩
          by_contra hge
          have h1 : 1 ≤ t := le_of_not_gt hge
          have h2 : 1 ≤ t ^ (1 / q) := Real.one_le_rpow h1 h1q.le
          linarith
        · rintro ⟨_, hlt⟩
          exact ⟨rpow_pos_of_pos ht_pos _, Real.rpow_lt_one ht_pos.le hlt h1q⟩
      by_cases htm : t ∈ Ioo (0 : ℝ) 1
      · have htm' : t ^ (1 / q) ∈ Ioo (0 : ℝ) 1 := hmem_iff.mpr htm
        simp only [g, indicator_of_mem htm, indicator_of_mem htm', smul_eq_mul]
        rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
        ring
      · have htm' : t ^ (1 / q) ∉ Ioo (0 : ℝ) 1 := mt hmem_iff.mp htm
        simp only [g, indicator_of_notMem htm, indicator_of_notMem htm', smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_const_mul]
  rw [← hrhs, ← hsub, hlhs]
  -- Evaluate ∫ t in Ioo 0 1, t^(1/q - 1) * (1 - t)^(1/q) via Complex.Gamma_mul_Gamma_eq_betaIntegral
  have hbeta_eq : (∫ t in Ioo (0 : ℝ) 1, t ^ (1 / q - 1) * (1 - t) ^ (1 / q)) =
      (Complex.betaIntegral (1 / q : ℝ) (1 + 1 / q : ℝ)).re := by
    rw [Complex.betaIntegral]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hre : (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (((1 / q : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((1 + 1 / q : ℝ) : ℂ) - 1)).re =
        ∫ x in Ioc (0 : ℝ) 1, ((x : ℂ) ^ (((1 / q : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((1 + 1 / q : ℝ) : ℂ) - 1)).re := by
      have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((1 / q : ℝ) : ℂ) - 1) *
          (1 - (x : ℂ)) ^ (((1 + 1 / q : ℝ) : ℂ) - 1)) (Ioc 0 1) volume := by
        have hconv := Complex.betaIntegral_convergent
          (u := ((1 / q : ℝ) : ℂ)) (v := ((1 + 1 / q : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; exact h1q) (by rw [Complex.ofReal_re]; linarith)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hconv
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h1 : (x : ℂ) ^ (((1 / q : ℝ) : ℂ) - 1) = ((x ^ (1 / q - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0]
    have h2 : (1 - (x : ℂ)) ^ (((1 + 1 / q : ℝ) : ℂ) - 1) = (((1 - x) ^ (1 / q) : ℝ) : ℂ) := by
      have hsub1 : ((1 + 1 / q : ℝ) : ℂ) - 1 = ((1 / q : ℝ) : ℂ) := by push_cast; ring
      rw [hsub1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hbeta_eq]
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := ((1 / q : ℝ) : ℂ)) (t := ((1 + 1 / q : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact h1q) (by rw [Complex.ofReal_re]; linarith)
  have hsum_st : ((1 / q : ℝ) : ℂ) + ((1 + 1 / q : ℝ) : ℂ) = ((1 + 2 / q : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum_st, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hG
  have hG_re := congrArg Complex.re hG
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hG_re
  have hG2_pos : 0 < Real.Gamma (1 + 2 / q) := Real.Gamma_pos_of_pos (by positivity)
  have hbeta_val : (Complex.betaIntegral ((1 / q : ℝ) : ℂ) ((1 + 1 / q : ℝ) : ℂ)).re =
      Real.Gamma (1 / q) * Real.Gamma (1 + 1 / q) / Real.Gamma (1 + 2 / q) := by
    rw [eq_div_iff hG2_pos.ne', mul_comm]
    exact hG_re.symm
  rw [hbeta_val]
  have hG_rec : Real.Gamma (1 + 1 / q) = (1 / q) * Real.Gamma (1 / q) := by
    rw [add_comm, Real.Gamma_add_one h1q.ne']
  calc (1 / q) * (Real.Gamma (1 / q) * Real.Gamma (1 + 1 / q) / Real.Gamma (1 + 2 / q))
      = ((1 / q) * Real.Gamma (1 / q)) * Real.Gamma (1 + 1 / q) / Real.Gamma (1 + 2 / q) := by ring
    _ = Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) := by rw [← hG_rec, sq]

/-- Measure-preserving bijection `ℝ² ≃ᵐ ℝ × ℝ` sending `x ↦ (x 0, x 1)`. -/
private noncomputable def r2ToProd : ℝ² ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_r2ToProd : MeasurePreserving r2ToProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_toLp (Fin 2)).symm

private lemma volume_r2_eq_prod (S : Set ℝ²) :
    volume S = volume (r2ToProd '' S) := by
  have h := volume_preserving_r2ToProd.measure_preimage_emb r2ToProd.measurableEmbedding (r2ToProd '' S)
  rw [MeasurableEquiv.preimage_image] at h
  exact h

private lemma volume_unitSquare : volume unitSquare = 1 := by
  rw [volume_r2_eq_prod]
  have himg : r2ToProd '' unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [mem_image, mem_prod, mem_Icc, unitSquare, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hx_eq⟩
      have h0 : x 0 = a := congrArg Prod.fst hx_eq
      have h1 : x 1 = b := congrArg Prod.snd hx_eq
      rwa [← h0, ← h1]
    · rintro ⟨ha, hb⟩
      refine ⟨mkR2 a b, ⟨ha, hb⟩, ?_⟩
      ext <;> rfl
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-- Volume of a single curved quadrant `{(a, b) | 0 < a < 1 ∧ 0 < b ∧ a^q + b^q ≤ 1}`. -/
private lemma volume_lp_quadrant {q : ℝ} (hq : 0 < q) :
    volume ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < p.2 ∧ p.1 ^ q + p.2 ^ q ≤ 1}) =
      ENNReal.ofReal (Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q)) := by
  let Q : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < p.2 ∧ p.1 ^ q + p.2 ^ q ≤ 1}
  have hQ_meas : MeasurableSet Q := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ^ q + p.2 ^ q ≤ 1} :=
      measurableSet_le ((measurable_fst.pow_const q).add (measurable_snd.pow_const q)) measurable_const
    exact h1.inter (h2.inter h3)
  rw [Measure.volume_eq_prod, Measure.prod_apply hQ_meas]
  have hslice : ∀ a : ℝ, volume (Prod.mk a ⁻¹' Q) =
      (Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((1 - x ^ q) ^ (1 / q))) a := by
    intro a
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ha]
      have hset : Prod.mk a ⁻¹' Q = Ioc (0 : ℝ) ((1 - a ^ q) ^ (1 / q)) := by
        ext b
        simp only [mem_preimage, Q, mem_ofPred_eq, ha, true_and, mem_Ioc]
        have ha_lt1 : a ^ q < 1 := Real.rpow_lt_one ha.1.le ha.2 hq
        have hsub_pos : 0 < 1 - a ^ q := by linarith
        constructor
        · rintro ⟨hb, hle⟩
          refine ⟨hb, ?_⟩
          have h1 : b ^ q ≤ 1 - a ^ q := by linarith
          have h2 := Real.rpow_le_rpow (rpow_nonneg hb.le q) h1 (by positivity : 0 ≤ 1 / q)
          rwa [← Real.rpow_mul hb.le, mul_one_div_cancel hq.ne', Real.rpow_one] at h2
        · rintro ⟨hb, hle⟩
          refine ⟨hb, ?_⟩
          have h2 := Real.rpow_le_rpow hb.le hle hq.le
          rw [← Real.rpow_mul hsub_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one] at h2
          linarith
      rw [hset, Real.volume_Ioc, sub_zero]
    · rw [indicator_of_notMem ha]
      have hset : Prod.mk a ⁻¹' Q = ∅ := by
        ext b
        simp only [mem_preimage, Q, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact ha h.1
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo]
  have hint : IntegrableOn (fun x : ℝ => (1 - x ^ q) ^ (1 / q)) (Ioo 0 1) volume := by
    have hcont : ContinuousOn (fun x : ℝ => (1 - x ^ q) ^ (1 / q)) (Icc 0 1) := by
      refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr (by positivity))
      exact continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr hq.le)
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_rpow_quadrant hq]
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      rpow_nonneg (by linarith [Real.rpow_lt_one hx.1.le hx.2 hq]) _

/-- Volume of `lpUnitBody q` equals `ENNReal.ofReal (rsConstant q)`. -/
private lemma volume_lpUnitBody {q : ℝ} (hq : 0 < q) :
    volume (lpUnitBody q) = ENNReal.ofReal (rsConstant q) := by
  rw [volume_r2_eq_prod]
  let S : Set (ℝ × ℝ) := r2ToProd '' lpUnitBody q
  let axes : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}
  have haxes0 : volume axes = 0 := by
    have hsub : axes = (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext ⟨a, b⟩; simp [axes]
    rw [hsub, Measure.volume_eq_prod]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hS_diff : volume S = volume (S \ axes) :=
    (measure_sdiff_null haxes0).symm
  let Q1 : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let Q3 : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 0 ×ˢ Ioo (-1 : ℝ) 0
  let Q2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 0 ∧ 0 < p.2 ∧ (-p.1) ^ q + p.2 ^ q ≤ 1}
  let Q4 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 < 0 ∧ p.1 ^ q + (-p.2) ^ q ≤ 1}
  let bdy : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 1 ∨ p.1 = -1 ∨ p.2 = 1 ∨ p.2 = -1}
  have hbdy0 : volume bdy = 0 := by
    have hsub : bdy = (({1} : Set ℝ) ×ˢ univ) ∪ (({-1} : Set ℝ) ×ˢ univ) ∪
        (univ ×ˢ ({1} : Set ℝ)) ∪ (univ ×ˢ ({-1} : Set ℝ)) := by
      ext ⟨a, b⟩; simp [bdy]; tauto
    rw [hsub, Measure.volume_eq_prod]
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    · rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hS_open : volume S = volume ((S \ axes) \ bdy) := by
    rw [hS_diff, measure_sdiff_null hbdy0]
  have hdecomp : (S \ axes) \ bdy = Q1 ∪ Q3 ∪ Q2 ∪ Q4 := by
    ext ⟨a, b⟩
    simp only [mem_sdiff, S, mem_image, lpUnitBody, mem_ofPred_eq, mem_Icc, axes, bdy,
      mem_union, Q1, Q2, Q3, Q4, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨x, ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩, h2, h4⟩, hx_eq⟩, hax⟩, hbd⟩
      have ha : x 0 = a := congrArg Prod.fst hx_eq
      have hb : x 1 = b := congrArg Prod.snd hx_eq
      rw [ha] at hx0l hx0u h2 h4
      rw [hb] at hx1l hx1u h2 h4
      push Not at hax hbd
      rcases lt_or_gt_of_ne hax.1 with ha_lt | ha_gt <;>
      rcases lt_or_gt_of_ne hax.2 with hb_lt | hb_gt
      · left; left; right
        exact ⟨⟨lt_of_le_of_ne hx0l (Ne.symm hbd.2.1), ha_lt⟩,
          ⟨lt_of_le_of_ne hx1l (Ne.symm hbd.2.2.2), hb_lt⟩⟩
      · left; right
        exact ⟨⟨lt_of_le_of_ne hx0l (Ne.symm hbd.2.1), ha_lt⟩, hb_gt, h2 ha_lt.le hb_gt.le⟩
      · right
        exact ⟨⟨ha_gt, lt_of_le_of_ne hx0u hbd.1⟩, hb_lt, h4 ha_gt.le hb_lt.le⟩
      · left; left; left
        exact ⟨⟨ha_gt, lt_of_le_of_ne hx0u hbd.1⟩, ⟨hb_gt, lt_of_le_of_ne hx1u hbd.2.2.1⟩⟩
    · intro h
      have hmem_S : (a, b) ∈ S := by
        refine ⟨mkR2 a b, ?_, by ext <;> rfl⟩
        simp only [lpUnitBody, mem_ofPred_eq, mem_Icc, mkR2_zero, mkR2_one]
        rcases h with (((⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ | ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩) |
          ⟨⟨ha1, ha2⟩, hb1, hq2⟩) | ⟨⟨ha1, ha2⟩, hb1, hq4⟩)
        · refine ⟨⟨by linarith, ha2.le⟩, ⟨by linarith, hb2.le⟩,
            fun h => by linarith, fun _ h => by linarith⟩
        · refine ⟨⟨ha1.le, by linarith⟩, ⟨hb1.le, by linarith⟩,
            fun _ h => by linarith, fun h => by linarith⟩
        · have hb2 : b ≤ 1 := by
            have h1 : b ^ q ≤ 1 := by linarith [rpow_nonneg (by linarith : 0 ≤ -a) q]
            by_contra hgt
            have : 1 < b ^ q := Real.one_lt_rpow (lt_of_not_ge hgt) hq
            linarith
          refine ⟨⟨ha1.le, by linarith⟩, ⟨by linarith, hb2⟩,
            fun _ _ => hq2, fun h => by linarith⟩
        · have hb2 : -1 ≤ b := by
            have h1 : (-b) ^ q ≤ 1 := by linarith [rpow_nonneg ha1.le q]
            by_contra hlt
            have : 1 < (-b) ^ q := Real.one_lt_rpow (by linarith) hq
            linarith
          refine ⟨⟨by linarith, ha2.le⟩, ⟨hb2, by linarith⟩,
            fun h => by linarith, fun _ _ => hq4⟩
      have hnot : ¬ (a = 0 ∨ b = 0) ∧ ¬ (a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1) := by
        rcases h with (((⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ | ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩) |
          ⟨⟨ha1, ha2⟩, hb1, hq2⟩) | ⟨⟨ha1, ha2⟩, hb1, hq4⟩)
        · exact ⟨by push Not; exact ⟨ha1.ne', hb1.ne'⟩,
            by push Not; exact ⟨ha2.ne, by linarith, hb2.ne, by linarith⟩⟩
        · exact ⟨by push Not; exact ⟨ha2.ne, hb2.ne⟩,
            by push Not; exact ⟨by linarith, ha1.ne', by linarith, hb1.ne'⟩⟩
        · have hb_lt1 : b < 1 := by
            have hpos : 0 < (-a) ^ q := rpow_pos_of_pos (by linarith) q
            by_contra hge
            have : 1 ≤ b ^ q := Real.one_le_rpow (le_of_not_gt hge) hq.le
            linarith
          exact ⟨by push Not; exact ⟨ha2.ne, hb1.ne'⟩,
            by push Not; exact ⟨by linarith, ha1.ne', hb_lt1.ne, by linarith⟩⟩
        · have hb_gt : -1 < b := by
            have hpos : 0 < a ^ q := rpow_pos_of_pos ha1 q
            by_contra hle
            have : 1 ≤ (-b) ^ q := Real.one_le_rpow (by linarith) hq.le
            linarith
          exact ⟨by push Not; exact ⟨ha1.ne', hb1.ne⟩,
            by push Not; exact ⟨ha2.ne, by linarith, by linarith, hb_gt.ne'⟩⟩
      exact ⟨⟨hmem_S, hnot.1⟩, hnot.2⟩
  -- Measurability & pairwise disjointness of Q1, Q3, Q2, Q4
  have hQ1_m : MeasurableSet Q1 := measurableSet_Ioo.prod measurableSet_Ioo
  have hQ3_m : MeasurableSet Q3 := measurableSet_Ioo.prod measurableSet_Ioo
  have hQ2_m : MeasurableSet Q2 := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 0} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | (-p.1) ^ q + p.2 ^ q ≤ 1} :=
      measurableSet_le (((measurable_fst.neg).pow_const q).add (measurable_snd.pow_const q))
        measurable_const
    exact h1.inter (h2.inter h3)
  have hQ4_m : MeasurableSet Q4 := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < (0 : ℝ)} :=
      measurableSet_lt measurable_snd measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ^ q + (-p.2) ^ q ≤ 1} :=
      measurableSet_le ((measurable_fst.pow_const q).add ((measurable_snd.neg).pow_const q))
        measurable_const
    exact h1.inter (h2.inter h3)
  have hd13 : Disjoint Q1 Q3 := Set.disjoint_left.mpr fun p h1 h3 => by linarith [h1.1.1, h3.1.2]
  have hd12 : Disjoint Q1 Q2 := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.1.1, h2.1.2]
  have hd32 : Disjoint Q3 Q2 := Set.disjoint_left.mpr fun p h3 h2 => by linarith [h3.2.2, h2.2.1]
  have hd14 : Disjoint Q1 Q4 := Set.disjoint_left.mpr fun p h1 h4 => by linarith [h1.2.1, h4.2.1]
  have hd34 : Disjoint Q3 Q4 := Set.disjoint_left.mpr fun p h3 h4 => by linarith [h3.1.2, h4.1.1]
  have hd24 : Disjoint Q2 Q4 := Set.disjoint_left.mpr fun p h2 h4 => by linarith [h2.1.2, h4.1.1]
  rw [hS_open, hdecomp,
    measure_union (Disjoint.union_left (Disjoint.union_left hd14 hd34) hd24) hQ4_m,
    measure_union (Disjoint.union_left hd12 hd32) hQ2_m,
    measure_union hd13 hQ3_m]
  -- Compute each of the four volumes
  have hv1 : volume Q1 = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num
  have hv3 : volume Q3 = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num
  let Q0 : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < p.2 ∧ p.1 ^ q + p.2 ^ q ≤ 1}
  have hv2 : volume Q2 = volume Q0 := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e volume volume :=
      MeasurePreserving.prod (Measure.measurePreserving_neg volume) (MeasurePreserving.id volume)
    have hpre : e ⁻¹' Q0 = Q2 := by
      ext ⟨a, b⟩
      change (-a ∈ Ioo (0 : ℝ) 1 ∧ 0 < b ∧ (-a) ^ q + b ^ q ≤ 1) ↔
        (a ∈ Ioo (-1 : ℝ) 0 ∧ 0 < b ∧ (-a) ^ q + b ^ q ≤ 1)
      simp only [mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding]
  have hv4 : volume Q4 = volume Q0 := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
    have hmp : MeasurePreserving e volume volume :=
      MeasurePreserving.prod (MeasurePreserving.id volume) (Measure.measurePreserving_neg volume)
    have hpre : e ⁻¹' Q0 = Q4 := by
      ext ⟨a, b⟩
      change (a ∈ Ioo (0 : ℝ) 1 ∧ 0 < -b ∧ a ^ q + (-b) ^ q ≤ 1) ↔
        (a ∈ Ioo (0 : ℝ) 1 ∧ b < 0 ∧ a ^ q + (-b) ^ q ≤ 1)
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, h3⟩
    rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding]
  rw [hv1, hv3, hv2, hv4, volume_lp_quadrant hq]
  have hG1 : 0 < Real.Gamma (1 + 1 / q) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (1 + 2 / q) := Real.Gamma_pos_of_pos (by positivity)
  have hnn : 0 ≤ Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) := by positivity
  rw [show (1 : ENNReal) + 1 = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_add (by norm_num) hnn,
    ← ENNReal.ofReal_add (by linarith) hnn]
  congr 1
  dsimp only [rsConstant]
  ring

end Helpers

/-- Verbatim statement of `Arxiv.«2607.03582».volume_lpSum_eq_of_isParallelogramAtOrigin` from
`FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean`. -/
theorem volume_lpSum_eq_of_isParallelogramAtOrigin (K : Set ℝ²)
    (hpar : IsParallelogramAtOrigin K) (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K := by
  obtain ⟨a, b, hlin, rfl⟩ := hpar
  have hq_pos : 0 < q := by
    have hp_pos : 0 < p := by linarith
    have h1 : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
    have h2 : 0 < 1 / q := by linarith
    by_contra h
    have : 1 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_not_gt h)
    linarith
  -- Construct linear isomorphism T : ℝ² ≃ₗ[ℝ] ℝ² sending (1, 0) ↦ a, (0, 1) ↦ b
  let T₀ : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun x => x 0 • a + x 1 • b
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun r x => by simp [smul_add, mul_smul] }
  have hT₀_inj : Function.Injective T₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hcomb : ∑ i : Fin 2, x i • (![a, b] i) = 0 := by
      rw [Fin.sum_univ_two]
      exact hx
    have hall := Fintype.linearIndependent_iff.mp hlin x hcomb
    exact ext_R2 (hall 0) (hall 1)
  have hT₀_bij : Function.Bijective T₀ :=
    ⟨hT₀_inj, LinearMap.injective_iff_surjective.mp hT₀_inj⟩
  let T : ℝ² ≃ₗ[ℝ] ℝ² := LinearEquiv.ofBijective T₀ hT₀_bij
  have hTe0 : T (mkR2 1 0) = a := by simp [T, T₀]
  have hTe1 : T (mkR2 0 1) = b := by simp [T, T₀]
  -- T '' unitSquare = convexHull ℝ {0, a, b, a + b}
  have hTK : T '' unitSquare = convexHull ℝ {0, a, b, a + b} := by
    rw [unitSquare_eq_convexHull]
    change T.toLinearMap '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull T.toLinearMap]
    congr 1
    ext y
    simp only [mem_image, mem_insert_iff, mem_singleton_iff, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · left; exact map_zero T
      · right; left; exact hTe0
      · right; right; left; exact hTe1
      · right; right; right; rw [map_add, hTe0, hTe1]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, map_zero T⟩
      · exact ⟨mkR2 1 0, Or.inr (Or.inl rfl), hTe0⟩
      · exact ⟨mkR2 0 1, Or.inr (Or.inr (Or.inl rfl)), hTe1⟩
      · exact ⟨mkR2 1 0 + mkR2 0 1, Or.inr (Or.inr (Or.inr rfl)), by rw [map_add, hTe0, hTe1]⟩
  have hTnegK : T '' (-unitSquare) = -(convexHull ℝ {0, a, b, a + b}) := by
    rw [← hTK]
    ext y
    simp only [mem_image, mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, map_neg T x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, by simpa using hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  -- Adjoint T^* : ℝ² →ₗ[ℝ] ℝ² satisfies inner (T x) u = inner x (T^* u) and is surjective
  let Tadj : ℝ² →ₗ[ℝ] ℝ² := LinearMap.adjoint T.toLinearMap
  have hTadj_surj : Function.Surjective Tadj := by
    rw [← LinearMap.injective_iff_surjective]
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply ext_inner_left ℝ
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    change inner ℝ (T.toLinearMap x) u = inner ℝ (T.toLinearMap x) 0
    rw [← LinearMap.adjoint_inner_right T.toLinearMap x u, hu, inner_zero_right, inner_zero_right]
  have hsupp_img : ∀ (S : Set ℝ²) (u : ℝ²),
      supportFunction (T '' S) u = supportFunction S (Tadj u) := by
    intro S u
    unfold supportFunction
    let e : S ≃ (T '' S : Set ℝ²) :=
      { toFun := fun x => ⟨T x.1, x.1, x.2, rfl⟩
        invFun := fun y => ⟨T.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          rwa [← hxy, LinearEquiv.symm_apply_apply]⟩
        left_inv := fun x => Subtype.ext (LinearEquiv.symm_apply_apply T x.1)
        right_inv := fun y => Subtype.ext (LinearEquiv.apply_symm_apply T y.1) }
    rw [← e.iSup_comp]
    congr 1
    ext x
    exact (LinearMap.adjoint_inner_right T.toLinearMap x.1 u).symm
  -- lpSum p K (-K) = T '' lpSum p unitSquare (-unitSquare)
  have hTlp : lpSum p (convexHull ℝ {0, a, b, a + b}) (-(convexHull ℝ {0, a, b, a + b})) =
      T '' lpSum p unitSquare (-unitSquare) := by
    rw [← hTnegK, ← hTK]
    ext y
    constructor
    · intro hy
      refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
      intro v
      obtain ⟨u, rfl⟩ := hTadj_surj v
      have h := hy u
      rw [hsupp_img, hsupp_img] at h
      have hinn : inner ℝ (T.symm y) (Tadj u) = inner ℝ y u := by
        rw [LinearMap.adjoint_inner_right T.toLinearMap (T.symm y) u]
        simp
      rwa [hinn]
    · rintro ⟨x, hx, rfl⟩ u
      rw [hsupp_img, hsupp_img]
      change inner ℝ (T.toLinearMap x) u ≤ _
      rw [← LinearMap.adjoint_inner_right T.toLinearMap x u]
      exact hx (Tadj u)
  -- Apply Measure.addHaar_image_linearMap to both sides
  rw [hTlp, ← hTK]
  change volume (T.toLinearMap '' lpSum p unitSquare (-unitSquare)) =
    ENNReal.ofReal (rsConstant q) * volume (T.toLinearMap '' unitSquare)
  rw [Measure.addHaar_image_linearMap volume T.toLinearMap,
    Measure.addHaar_image_linearMap volume T.toLinearMap,
    lpSum_unitSquare_eq hp hq, volume_lpUnitBody hq_pos, volume_unitSquare, mul_one, mul_comm]

end Arxiv.«2607.03582»

#print axioms Arxiv.«2607.03582».volume_lpSum_eq_of_isParallelogramAtOrigin
