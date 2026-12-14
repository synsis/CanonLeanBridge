module

public import PaperLib.Combinatorics.PlanarDistance.BisectorEnergy

import Mathlib.Tactic

/-!
# Isotropic Coordinate Pruning, Pointwise Balance, and Multiplicative Fourth-Moment Bound

When `-1` is a square in a finite field `F` of odd characteristic (`∃ ι : F, ι ^ 2 = -1`),
isotropic lines exist and can inflate the raw bisector energy `bisectorEnergy A` well past the
Murphy–Petridis–Pham–Rudnev–Stevens bound (e.g. on an `m × m` grid of full isotropic lines with
`m = p ^ (1 / 4)`). This module repairs the `p ≡ 1 (mod 4)` regime completely in three stages:

1. **Isotropic line pruning (`prune_heavy_isotropic_lines`)**: removing all points of `A` lying on
   any isotropic line with strictly more than `K` points costs at most `6 * |A| ^ 3 / K`
   non-isotropic isosceles triples.
2. **Five-line pointwise balance inequality (`sq_bisectorMult_sub_two_bAvg_le`)**: in isotropic
   coordinates `(u, v) = (x + ι y, x - ι y)`, subtracting `2 * bAvg A' ℓ` from `bisectorMult A' ℓ`
   cancels all four isotropic-diagonal degeneracies (`d(a, c) = 0` or `d(a, d) = 0`) pointwise on
   every non-isotropic line `ℓ`:
   `(bisectorMult A' ℓ - 2 * bAvg A' ℓ) ^ 2 ≤ goodBisectorQuads A' ℓ +`
   `4 * ∑_{x ∈ ℓ} (m(x, ℓ) - μ(x)) ^ 2 + 4 * ∑_{x ≠ y ∈ ℓ} μ(x) μ(y)`.
3. **Multiplicative character fourth-moment bound (`sum_mIso_sub_muIso_sq_le`)**: when every
   isotropic line contains at most `K` points of `A'`, Parseval on `Fˣ` and the linear-in-`v₀`
   fourth-moment identity give `∑_{ℓ non-iso} ∑_{x ∈ ℓ} (m(x, ℓ) - μ(x)) ^ 2 ≤ 8 * |F| * K * |A'|`.
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence

/-! ### 1. Isotropic coordinates and non-isotropic affine lines -/

section IsotropicCoords

variable {F : Type*} [Field F]

/-- First isotropic coordinate `u(x, y) = x + ι * y`. -/
@[expose] def isoU (ι : F) (p : F × F) : F := p.1 + ι * p.2

/-- Second isotropic coordinate `v(x, y) = x - ι * y`. -/
@[expose] def isoV (ι : F) (p : F × F) : F := p.1 - ι * p.2

lemma ne_zero_of_sq_eq_neg_one {ι : F} (hι : ι ^ 2 = -1) : ι ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by norm_num)] at hι
  exact one_ne_zero (neg_eq_zero.mp hι.symm)

/-- Equivalence `(x, y) ↦ (x + ι y, x - ι y)` on `F × F` when `2 ≠ 0` and `ι ^ 2 = -1`. -/
@[expose] def isoEquiv (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) : (F × F) ≃ (F × F) where
  toFun p := (isoU ι p, isoV ι p)
  invFun q := ((q.1 + q.2) / 2, (q.1 - q.2) / (2 * ι))
  left_inv p := by
    have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
    have h2ι : 2 * ι ≠ 0 := mul_ne_zero h2 hι0
    ext <;> simp only [isoU, isoV] <;> field_simp [h2, h2ι] <;> ring
  right_inv q := by
    have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
    have h2ι : 2 * ι ≠ 0 := mul_ne_zero h2 hι0
    ext <;> simp only [isoU, isoV] <;> field_simp [h2, h2ι] <;> ring

@[simp]
lemma isoU_isoEquiv_symm (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (q : F × F) :
    isoU ι ((isoEquiv h2 hι).symm q) = q.1 :=
  congrArg Prod.fst ((isoEquiv h2 hι).apply_symm_apply q)

@[simp]
lemma isoV_isoEquiv_symm (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (q : F × F) :
    isoV ι ((isoEquiv h2 hι).symm q) = q.2 :=
  congrArg Prod.snd ((isoEquiv h2 hι).apply_symm_apply q)

lemma planarNormSq_sub_eq_iso {ι : F} (hι : ι ^ 2 = -1) (a b : F × F) :
    planarNormSq (a - b) = (isoU ι a - isoU ι b) * (isoV ι a - isoV ι b) := by
  simp only [planarNormSq_def, isoU, isoV, Prod.fst_sub, Prod.snd_sub]
  linear_combination (a.2 - b.2) ^ 2 * hι

lemma planarNormSq_sub_eq_zero_iff_iso {ι : F} (hι : ι ^ 2 = -1) (a b : F × F) :
    planarNormSq (a - b) = 0 ↔ isoU ι a = isoU ι b ∨ isoV ι a = isoV ι b := by
  rw [planarNormSq_sub_eq_iso hι, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The affine line `isoU ι p = u₀`, namely `y = ι * x - ι * u₀`. -/
@[expose] def isoLine1 (ι u₀ : F) : AffineLine F :=
  .nonVertical ι (-ι * u₀)

/-- The affine line `isoV ι p = v₀`, namely `y = -ι * x + ι * v₀`. -/
@[expose] def isoLine2 (ι v₀ : F) : AffineLine F :=
  .nonVertical (-ι) (ι * v₀)

lemma mem_isoLine1_iff {ι : F} (hι : ι ^ 2 = -1) (u₀ : F) (p : F × F) :
    (isoLine1 ι u₀).mem p ↔ isoU ι p = u₀ := by
  rw [isoLine1, AffineLine.mem_nonVertical, isoU]
  have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
  constructor
  · intro h
    linear_combination ι * h + (p.1 - u₀) * hι
  · intro h
    have : ι * (p.2 - (ι * p.1 + -ι * u₀)) = 0 := by linear_combination h - (p.1 - u₀) * hι
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hι0)

lemma mem_isoLine2_iff {ι : F} (hι : ι ^ 2 = -1) (v₀ : F) (p : F × F) :
    (isoLine2 ι v₀).mem p ↔ isoV ι p = v₀ := by
  rw [isoLine2, AffineLine.mem_nonVertical, isoV]
  have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
  constructor
  · intro h
    linear_combination -ι * h + (p.1 - v₀) * hι
  · intro h
    have : ι * (p.2 - (-ι * p.1 + ι * v₀)) = 0 := by linear_combination -h + (p.1 - v₀) * hι
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hι0)

/-- An affine line is non-isotropic if its direction is neither `slope ι` nor `slope (-ι)`. -/
@[expose] def isNonIsoLine (ι : F) (ℓ : AffineLine F) : Prop :=
  ℓ.direction ≠ .slope ι ∧ ℓ.direction ≠ .slope (-ι)

instance [DecidableEq F] (ι : F) : DecidablePred (isNonIsoLine ι) := fun _ ↦ by
  dsimp [isNonIsoLine]; infer_instance

lemma isNonIsoLine_perpendicularBisector [DecidableEq F] {ι : F} (hι : ι ^ 2 = -1)
    {a b : F × F} (hab : planarNormSq (a - b) ≠ 0) :
    isNonIsoLine ι (perpendicularBisector a b) := by
  rw [perpendicularBisector_def]
  split_ifs with hdy
  · simp [isNonIsoLine]
  · have hdy' : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hdy
    simp only [isNonIsoLine, AffineLine.direction_nonVertical, ne_eq, Direction.slope.injEq]
    constructor
    · intro h
      have hlin : -(b.1 - a.1) = ι * (b.2 - a.2) := (div_eq_iff hdy').mp h
      apply hab
      rw [planarNormSq_def]
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (a.1 - b.1 + ι * (b.2 - a.2)) * hlin + (b.2 - a.2) ^ 2 * hι
    · intro h
      have hlin : -(b.1 - a.1) = -ι * (b.2 - a.2) := (div_eq_iff hdy').mp h
      apply hab
      rw [planarNormSq_def]
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (a.1 - b.1 - ι * (b.2 - a.2)) * hlin + (b.2 - a.2) ^ 2 * hι

/-- Two points on a non-isotropic line agree iff their `isoU` coordinates agree. -/
lemma eq_of_mem_nonIsoLine_of_isoU_eq {ι : F} (hι : ι ^ 2 = -1) {ℓ : AffineLine F}
    (hℓ : isNonIsoLine ι ℓ) {x y : F × F} (hx : ℓ.mem x) (hy : ℓ.mem y)
    (hu : isoU ι x = isoU ι y) : x = y := by
  by_contra hne
  have h1 : (isoLine1 ι (isoU ι x)).mem x := (mem_isoLine1_iff hι _ x).mpr rfl
  have h2 : (isoLine1 ι (isoU ι x)).mem y := (mem_isoLine1_iff hι _ y).mpr hu.symm
  have heq : ℓ = isoLine1 ι (isoU ι x) := eq_of_mem_of_mem_of_ne hne hx hy h1 h2
  exact hℓ.1 (by rw [heq, isoLine1, AffineLine.direction_nonVertical])

/-- Two points on a non-isotropic line agree iff their `isoV` coordinates agree. -/
lemma eq_of_mem_nonIsoLine_of_isoV_eq {ι : F} (hι : ι ^ 2 = -1) {ℓ : AffineLine F}
    (hℓ : isNonIsoLine ι ℓ) {x y : F × F} (hx : ℓ.mem x) (hy : ℓ.mem y)
    (hv : isoV ι x = isoV ι y) : x = y := by
  by_contra hne
  have h1 : (isoLine2 ι (isoV ι x)).mem x := (mem_isoLine2_iff hι _ x).mpr rfl
  have h2 : (isoLine2 ι (isoV ι x)).mem y := (mem_isoLine2_iff hι _ y).mpr hv.symm
  have heq : ℓ = isoLine2 ι (isoV ι x) := eq_of_mem_of_mem_of_ne hne hx hy h1 h2
  exact hℓ.2 (by rw [heq, isoLine2, AffineLine.direction_nonVertical])

/-- The non-isotropic line through `x` with isotropic-coordinate equation
`isoV ι p - isoV ι x = λ * (isoU ι p - isoU ι x)`. -/
def nonIsoLineAt [DecidableEq F] (ι : F) (x : F × F) (lam : Fˣ) : AffineLine F :=
  if (lam : F) + 1 = 0 then
    .vertical x.1
  else
    .nonVertical (-ι * (1 - (lam : F)) / ((lam : F) + 1))
      (x.2 + ι * (1 - (lam : F)) / ((lam : F) + 1) * x.1)

lemma mem_nonIsoLineAt_iff [DecidableEq F] (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    (x p : F × F) (lam : Fˣ) :
    (nonIsoLineAt ι x lam).mem p ↔
      isoV ι p - isoV ι x = (lam : F) * (isoU ι p - isoU ι x) := by
  have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
  unfold nonIsoLineAt
  split_ifs with h
  · simp only [AffineLine.mem_vertical, isoU, isoV]
    have hlam : (lam : F) = -1 := eq_neg_of_add_eq_zero_left h
    rw [hlam]
    constructor
    · intro hx1; rw [hx1]; ring
    · intro hlin
      have : 2 * (p.1 - x.1) = 0 := by linear_combination hlin
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  · simp only [AffineLine.mem_nonVertical, isoU, isoV]
    constructor
    · intro hmem
      have hmul : ((lam : F) + 1) * (p.2 - x.2) = -ι * (1 - (lam : F)) * (p.1 - x.1) := by
        have h1 : p.2 - x.2 = (-ι * (1 - (lam : F)) / ((lam : F) + 1)) * (p.1 - x.1) := by
          linear_combination hmem
        field_simp [h] at h1
        linear_combination h1
      linear_combination -ι * hmul + (1 - (lam : F)) * (p.1 - x.1) * hι
    · intro hlin
      have hmul : ι * (((lam : F) + 1) * (p.2 - x.2) + ι * (1 - (lam : F)) * (p.1 - x.1)) = 0 := by
        linear_combination -hlin + (1 - (lam : F)) * (p.1 - x.1) * hι
      have h0 : ((lam : F) + 1) * (p.2 - x.2) + ι * (1 - (lam : F)) * (p.1 - x.1) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hι0
      field_simp [h]
      linear_combination h0

lemma isNonIsoLine_nonIsoLineAt [DecidableEq F] (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    (x : F × F) (lam : Fˣ) :
    isNonIsoLine ι (nonIsoLineAt ι x lam) := by
  have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
  unfold nonIsoLineAt
  split_ifs with h
  · simp [isNonIsoLine]
  · simp only [isNonIsoLine, AffineLine.direction_nonVertical, ne_eq, Direction.slope.injEq]
    constructor
    · intro hm
      have h1 : -ι * (1 - (lam : F)) = ι * ((lam : F) + 1) := (div_eq_iff h).mp hm
      have h2' : 2 * ι = 0 := by linear_combination -h1
      exact mul_ne_zero h2 hι0 h2'
    · intro hm
      have h1 : -ι * (1 - (lam : F)) = -ι * ((lam : F) + 1) := (div_eq_iff h).mp hm
      have h2' : 2 * ι * (lam : F) = 0 := by linear_combination h1
      exact mul_ne_zero (mul_ne_zero h2 hι0) lam.ne_zero h2'

lemma nonIsoLineAt_injective [DecidableEq F] (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    (x : F × F) : Function.Injective (nonIsoLineAt ι x) := by
  intro lam₁ lam₂ heq
  -- Evaluate both lines at `p = isoEquiv.symm (isoU ι x + 1, isoV ι x + lam₁)`.
  let p := (isoEquiv h2 hι).symm (isoU ι x + 1, isoV ι x + (lam₁ : F))
  have hp1 : (nonIsoLineAt ι x lam₁).mem p := by
    rw [mem_nonIsoLineAt_iff h2 hι]
    simp [p]
  have hp2 : (nonIsoLineAt ι x lam₂).mem p := heq ▸ hp1
  rw [mem_nonIsoLineAt_iff h2 hι] at hp2
  simp only [p, isoU_isoEquiv_symm, isoV_isoEquiv_symm, add_sub_cancel_left, mul_one] at hp2
  exact Units.ext hp2

/-- First isotropic intersection point `g₁(a, b) = isoEquiv⁻¹ (u(a), v(b))` on `bis(a, b)`. -/
@[expose] def g1Iso (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (a b : F × F) : F × F :=
  (isoEquiv h2 hι).symm (isoU ι a, isoV ι b)

/-- Second isotropic intersection point `g₂(a, b) = isoEquiv⁻¹ (u(b), v(a))` on `bis(a, b)`. -/
@[expose] def g2Iso (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (a b : F × F) : F × F :=
  (isoEquiv h2 hι).symm (isoU ι b, isoV ι a)

lemma mem_perpendicularBisector_g1Iso [DecidableEq F] (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    {a b : F × F} (hab : planarNormSq (a - b) ≠ 0) :
    (perpendicularBisector a b).mem (g1Iso h2 hι a b) := by
  have hne : a ≠ b := fun h ↦ hab (by rw [h, sub_self, planarNormSq_zero])
  rw [mem_perpendicularBisector_iff h2 hne, planarNormSq_sub_eq_iso hι, planarNormSq_sub_eq_iso hι]
  simp [g1Iso]

lemma mem_perpendicularBisector_g2Iso [DecidableEq F] (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    {a b : F × F} (hab : planarNormSq (a - b) ≠ 0) :
    (perpendicularBisector a b).mem (g2Iso h2 hι a b) := by
  have hne : a ≠ b := fun h ↦ hab (by rw [h, sub_self, planarNormSq_zero])
  rw [mem_perpendicularBisector_iff h2 hne, planarNormSq_sub_eq_iso hι, planarNormSq_sub_eq_iso hι]
  simp [g2Iso]

lemma g1Iso_ne_g2Iso (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    {a b : F × F} (hab : planarNormSq (a - b) ≠ 0) :
    g1Iso h2 hι a b ≠ g2Iso h2 hι a b := by
  intro heq
  have hu : isoU ι a = isoU ι b := by
    have := congrArg (isoU ι) heq
    simpa [g1Iso, g2Iso] using this
  apply hab
  rw [planarNormSq_sub_eq_iso hι, hu, sub_self, zero_mul]

end IsotropicCoords

/-! ### 2. Step 0: Pruning heavy isotropic lines (`|A ∩ L| > K`) -/

section PruneIsotropic

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

omit [Finite F] in
/-- Every non-isotropic line meets an isotropic line in at most `1` point. -/
private lemma card_inter_isoLine1_nonIso_le_one [Fintype F] {ι : F} (hι : ι ^ 2 = -1)
    (A : Finset (F × F)) (u₀ : F) {ℓ : AffineLine F} (hℓ : isNonIsoLine ι ℓ) :
    ((A.filter fun p ↦ isoU ι p = u₀) ∩ lineFinset ℓ).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  have hx' := mem_inter.mp hx
  have hy' := mem_inter.mp hy
  exact eq_of_mem_nonIsoLine_of_isoU_eq hι hℓ (mem_lineFinset_iff.mp hx'.2)
    (mem_lineFinset_iff.mp hy'.2) ((mem_filter.mp hx'.1).2.trans (mem_filter.mp hy'.1).2.symm)

omit [Finite F] in
private lemma card_inter_isoLine2_nonIso_le_one [Fintype F] {ι : F} (hι : ι ^ 2 = -1)
    (A : Finset (F × F)) (v₀ : F) {ℓ : AffineLine F} (hℓ : isNonIsoLine ι ℓ) :
    ((A.filter fun p ↦ isoV ι p = v₀) ∩ lineFinset ℓ).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  have hx' := mem_inter.mp hx
  have hy' := mem_inter.mp hy
  exact eq_of_mem_nonIsoLine_of_isoV_eq hι hℓ (mem_lineFinset_iff.mp hx'.2)
    (mem_lineFinset_iff.mp hy'.2) ((mem_filter.mp hx'.1).2.trans (mem_filter.mp hy'.1).2.symm)

/-- Removing all points of `A` lying on isotropic lines with strictly more than `K` points leaves
a subset `A' ⊆ A` with at most `K` points on every isotropic line, at a total cost of at most
`6 * |A| ^ 3 / K` non-isotropic isosceles triples. -/
theorem prune_heavy_isotropic_lines (hF : ringChar F ≠ 2) {ι : F} (hι : ι ^ 2 = -1)
    (A : Finset (F × F)) (K : ℕ) :
    ∃ A' : Finset (F × F), A' ⊆ A ∧
      (∀ u₀ : F, (A'.filter fun p ↦ isoU ι p = u₀).card ≤ K) ∧
      (∀ v₀ : F, (A'.filter fun p ↦ isoV ι p = v₀).card ≤ K) ∧
      isoscelesTriples A A * K ≤ isoscelesTriples A' A' * K + 6 * A.card ^ 3 := by
  let _ : Fintype F := Fintype.ofFinite F
  let U_h : Finset F := Finset.univ.filter fun u₀ ↦ K < (A.filter fun p ↦ isoU ι p = u₀).card
  let V_h : Finset F := Finset.univ.filter fun v₀ ↦ K < (A.filter fun p ↦ isoV ι p = v₀).card
  let A' : Finset (F × F) := A.filter fun p ↦ isoU ι p ∉ U_h ∧ isoV ι p ∉ V_h
  have hA'_sub : A' ⊆ A := filter_subset _ A
  have hU_card : U_h.card * K ≤ A.card := by
    calc U_h.card * K = ∑ _u₀ ∈ U_h, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u₀ ∈ U_h, (A.filter fun p ↦ isoU ι p = u₀).card :=
          sum_le_sum fun u₀ hu₀ ↦ (mem_filter.mp hu₀).2.le
      _ ≤ ∑ u₀ : F, (A.filter fun p ↦ isoU ι p = u₀).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ = A.card := (card_eq_sum_card_fiberwise (f := isoU ι) (fun _ _ ↦ mem_univ _)).symm
  have hV_card : V_h.card * K ≤ A.card := by
    calc V_h.card * K = ∑ _v₀ ∈ V_h, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v₀ ∈ V_h, (A.filter fun p ↦ isoV ι p = v₀).card :=
          sum_le_sum fun v₀ hv₀ ↦ (mem_filter.mp hv₀).2.le
      _ ≤ ∑ v₀ : F, (A.filter fun p ↦ isoV ι p = v₀).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ = A.card := (card_eq_sum_card_fiberwise (f := isoV ι) (fun _ _ ↦ mem_univ _)).symm
  have hU_bound : ∀ u₀ : F, (A'.filter fun p ↦ isoU ι p = u₀).card ≤ K := by
    intro u₀
    by_cases hu : u₀ ∈ U_h
    · have hemp : (A'.filter fun p ↦ isoU ι p = u₀) = ∅ := by
        ext p; simp only [A', mem_filter, notMem_empty, iff_false, not_and]
        rintro ⟨_, hnot, _⟩ rfl; exact hnot hu
      rw [hemp, card_empty]; exact Nat.zero_le _
    · have hle : (A.filter fun p ↦ isoU ι p = u₀).card ≤ K := by
        by_contra hgt; push Not at hgt
        exact hu (mem_filter.mpr ⟨mem_univ _, hgt⟩)
      exact (card_le_card (filter_subset_filter _ hA'_sub)).trans hle
  have hV_bound : ∀ v₀ : F, (A'.filter fun p ↦ isoV ι p = v₀).card ≤ K := by
    intro v₀
    by_cases hv : v₀ ∈ V_h
    · have hemp : (A'.filter fun p ↦ isoV ι p = v₀) = ∅ := by
        ext p; simp only [A', mem_filter, notMem_empty, iff_false, not_and]
        rintro ⟨_, _, hnot⟩ rfl; exact hnot hv
      rw [hemp, card_empty]; exact Nat.zero_le _
    · have hle : (A.filter fun p ↦ isoV ι p = v₀).card ≤ K := by
        by_contra hgt; push Not at hgt
        exact hv (mem_filter.mpr ⟨mem_univ _, hgt⟩)
      exact (card_le_card (filter_subset_filter _ hA'_sub)).trans hle
  -- Bound the removed triples in three groups: apex on a heavy line, `b` on a heavy line (with
  -- `a` off it), or `c` on a heavy line (with `a` off it).
  let Tset (X : Finset (F × F)) :=
    (X ×ˢ (X ×ˢ X)).filter fun t ↦
      planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
        planarNormSq (t.2.1 - t.2.2) ≠ 0
  let T_apex1 (u₀ : F) := (Tset A).filter fun t ↦ isoU ι t.1 = u₀
  let T_apex2 (v₀ : F) := (Tset A).filter fun t ↦ isoV ι t.1 = v₀
  let T_b1 (u₀ : F) := (Tset A).filter fun t ↦ isoU ι t.1 ≠ u₀ ∧ isoU ι t.2.1 = u₀
  let T_b2 (v₀ : F) := (Tset A).filter fun t ↦ isoV ι t.1 ≠ v₀ ∧ isoV ι t.2.1 = v₀
  let T_c1 (u₀ : F) := (Tset A).filter fun t ↦ isoU ι t.1 ≠ u₀ ∧ isoU ι t.2.2 = u₀
  let T_c2 (v₀ : F) := (Tset A).filter fun t ↦ isoV ι t.1 ≠ v₀ ∧ isoV ι t.2.2 = v₀
  have hcov : Tset A ⊆ Tset A' ∪
      U_h.biUnion T_apex1 ∪ V_h.biUnion T_apex2 ∪
      U_h.biUnion T_b1 ∪ V_h.biUnion T_b2 ∪
      U_h.biUnion T_c1 ∪ V_h.biUnion T_c2 := by
    intro ⟨a, b, c⟩ ht
    have hmem := mem_filter.mp ht
    obtain ⟨haA, hbA, hcA⟩ := by simpa only [mem_product] using hmem.1
    by_cases hau : isoU ι a ∈ U_h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨isoU ι a, hau,
          mem_filter.mpr ⟨ht, rfl⟩⟩))))))
    by_cases hav : isoV ι a ∈ V_h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨isoV ι a, hav, mem_filter.mpr ⟨ht, rfl⟩⟩)))))
    by_cases hbu : isoU ι b ∈ U_h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨isoU ι b, hbu,
          mem_filter.mpr ⟨ht, fun h ↦ hau (h ▸ hbu), rfl⟩⟩))))
    by_cases hbv : isoV ι b ∈ V_h
    · exact mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨isoV ι b, hbv,
          mem_filter.mpr ⟨ht, fun h ↦ hav (h ▸ hbv), rfl⟩⟩)))
    by_cases hcu : isoU ι c ∈ U_h
    · exact mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨isoU ι c, hcu,
          mem_filter.mpr ⟨ht, fun h ↦ hau (h ▸ hcu), rfl⟩⟩))
    by_cases hcv : isoV ι c ∈ V_h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨isoV ι c, hcv,
        mem_filter.mpr ⟨ht, fun h ↦ hav (h ▸ hcv), rfl⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨haA, hau, hav⟩, mem_product.mpr ⟨mem_filter.mpr ⟨hbA, hbu, hbv⟩,
          mem_filter.mpr ⟨hcA, hcu, hcv⟩⟩⟩, hmem.2⟩))))))
  -- Each of the 6 per-line fiber sets has cardinality `≤ A.card ^ 2`.
  have hcard_apex1 : ∀ u₀ : F, (T_apex1 u₀).card ≤ A.card ^ 2 := fun u₀ ↦ by
    have hle : (T_apex1 u₀).card ≤ isoscelesTriples (A.filter fun p ↦ isoU ι p = u₀) A := by
      rw [isoscelesTriples_def]
      refine card_le_card fun ⟨a, b, c⟩ ht ↦ ?_
      obtain ⟨htA, hau⟩ := mem_filter.mp ht
      obtain ⟨hprod, hcond⟩ := mem_filter.mp htA
      obtain ⟨haA, hbA, hcA⟩ := by simpa only [mem_product] using hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨haA, hau⟩,
        mem_product.mpr ⟨hbA, hcA⟩⟩, hcond⟩
    calc (T_apex1 u₀).card
        ≤ isoscelesTriples (A.filter fun p ↦ isoU ι p = u₀) A := hle
      _ = ∑ ℓ : AffineLine F, bisectorMult A ℓ *
            ((A.filter fun p ↦ isoU ι p = u₀) ∩ lineFinset ℓ).card :=
          isoscelesTriples_eq_weighted_bisector_incidences hF _ A
      _ ≤ ∑ ℓ : AffineLine F, bisectorMult A ℓ * 1 := by
          refine sum_le_sum fun ℓ _ ↦ ?_
          by_cases h0 : bisectorMult A ℓ = 0
          · simp [h0]
          · rw [bisectorMult_def] at h0
            obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
            have hp' := (mem_filter.mp hp).2
            have hℓ : isNonIsoLine ι ℓ := hp'.2 ▸ isNonIsoLine_perpendicularBisector hι hp'.1
            exact Nat.mul_le_mul_left _ (card_inter_isoLine1_nonIso_le_one hι A u₀ hℓ)
      _ = ∑ ℓ : AffineLine F, bisectorMult A ℓ := by simp
      _ ≤ A.card ^ 2 := sum_bisectorMult_le_sq A
  have hcard_apex2 : ∀ v₀ : F, (T_apex2 v₀).card ≤ A.card ^ 2 := fun v₀ ↦ by
    have hle : (T_apex2 v₀).card ≤ isoscelesTriples (A.filter fun p ↦ isoV ι p = v₀) A := by
      rw [isoscelesTriples_def]
      refine card_le_card fun ⟨a, b, c⟩ ht ↦ ?_
      obtain ⟨htA, hav⟩ := mem_filter.mp ht
      obtain ⟨hprod, hcond⟩ := mem_filter.mp htA
      obtain ⟨haA, hbA, hcA⟩ := by simpa only [mem_product] using hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨haA, hav⟩,
        mem_product.mpr ⟨hbA, hcA⟩⟩, hcond⟩
    calc (T_apex2 v₀).card
        ≤ isoscelesTriples (A.filter fun p ↦ isoV ι p = v₀) A := hle
      _ = ∑ ℓ : AffineLine F, bisectorMult A ℓ *
            ((A.filter fun p ↦ isoV ι p = v₀) ∩ lineFinset ℓ).card :=
          isoscelesTriples_eq_weighted_bisector_incidences hF _ A
      _ ≤ ∑ ℓ : AffineLine F, bisectorMult A ℓ * 1 := by
          refine sum_le_sum fun ℓ _ ↦ ?_
          by_cases h0 : bisectorMult A ℓ = 0
          · simp [h0]
          · rw [bisectorMult_def] at h0
            obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
            have hp' := (mem_filter.mp hp).2
            have hℓ : isNonIsoLine ι ℓ := hp'.2 ▸ isNonIsoLine_perpendicularBisector hι hp'.1
            exact Nat.mul_le_mul_left _ (card_inter_isoLine2_nonIso_le_one hι A v₀ hℓ)
      _ = ∑ ℓ : AffineLine F, bisectorMult A ℓ := by simp
      _ ≤ A.card ^ 2 := sum_bisectorMult_le_sq A
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hcard_b1 : ∀ u₀ : F, (T_b1 u₀).card ≤ A.card ^ 2 := fun u₀ ↦ by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.2)) (fun t ht ↦ ?_) (fun t ht t' ht' heq ↦ ?_)
    · have hprod := (mem_filter.mp (mem_filter.mp ht).1).1
      obtain ⟨haA, -, hcA⟩ := by simpa only [mem_product] using hprod
      exact mem_product.mpr ⟨haA, hcA⟩
    · obtain ⟨htA, hau, hbu⟩ := mem_filter.mp ht
      obtain ⟨ht'A, -, hb'u⟩ := mem_filter.mp ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨ha, hc⟩ := heq
      have hd : planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t'.2.1) := by
        have h1 := (mem_filter.mp htA).2.1
        have h2' := (mem_filter.mp ht'A).2.1
        rw [h1, ha, hc, ← h2', ← ha]
      rw [planarNormSq_sub_eq_iso hι, planarNormSq_sub_eq_iso hι, hbu, hb'u] at hd
      have hne : isoU ι t.1 - u₀ ≠ 0 := sub_ne_zero.mpr hau
      have hv : isoV ι t.2.1 = isoV ι t'.2.1 := by
        have := mul_left_cancel₀ hne hd
        linear_combination -this
      have hb : t.2.1 = t'.2.1 := (isoEquiv h2 hι).injective (Prod.ext (hbu.trans hb'u.symm) hv)
      exact Prod.ext ha (Prod.ext hb hc)
  have hcard_b2 : ∀ v₀ : F, (T_b2 v₀).card ≤ A.card ^ 2 := fun v₀ ↦ by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.2)) (fun t ht ↦ ?_) (fun t ht t' ht' heq ↦ ?_)
    · have hprod := (mem_filter.mp (mem_filter.mp ht).1).1
      obtain ⟨haA, -, hcA⟩ := by simpa only [mem_product] using hprod
      exact mem_product.mpr ⟨haA, hcA⟩
    · obtain ⟨htA, hav, hbv⟩ := mem_filter.mp ht
      obtain ⟨ht'A, -, hb'v⟩ := mem_filter.mp ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨ha, hc⟩ := heq
      have hd : planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t'.2.1) := by
        have h1 := (mem_filter.mp htA).2.1
        have h2' := (mem_filter.mp ht'A).2.1
        rw [h1, ha, hc, ← h2', ← ha]
      rw [planarNormSq_sub_eq_iso hι, planarNormSq_sub_eq_iso hι, hbv, hb'v] at hd
      have hne : isoV ι t.1 - v₀ ≠ 0 := sub_ne_zero.mpr hav
      have hu : isoU ι t.2.1 = isoU ι t'.2.1 := by
        have := mul_right_cancel₀ hne hd
        linear_combination -this
      have hb : t.2.1 = t'.2.1 := (isoEquiv h2 hι).injective (Prod.ext hu (hbv.trans hb'v.symm))
      exact Prod.ext ha (Prod.ext hb hc)
  have hcard_c1 : ∀ u₀ : F, (T_c1 u₀).card ≤ A.card ^ 2 := fun u₀ ↦ by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.1)) (fun t ht ↦ ?_) (fun t ht t' ht' heq ↦ ?_)
    · have hprod := (mem_filter.mp (mem_filter.mp ht).1).1
      obtain ⟨haA, hbA, -⟩ := by simpa only [mem_product] using hprod
      exact mem_product.mpr ⟨haA, hbA⟩
    · obtain ⟨htA, hau, hcu⟩ := mem_filter.mp ht
      obtain ⟨ht'A, -, hc'u⟩ := mem_filter.mp ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨ha, hb⟩ := heq
      have hd : planarNormSq (t.1 - t.2.2) = planarNormSq (t.1 - t'.2.2) := by
        have h1 := (mem_filter.mp htA).2.1
        have h2' := (mem_filter.mp ht'A).2.1
        rw [← h1, ha, hb, h2', ← ha]
      rw [planarNormSq_sub_eq_iso hι, planarNormSq_sub_eq_iso hι, hcu, hc'u] at hd
      have hne : isoU ι t.1 - u₀ ≠ 0 := sub_ne_zero.mpr hau
      have hv : isoV ι t.2.2 = isoV ι t'.2.2 := by
        have := mul_left_cancel₀ hne hd
        linear_combination -this
      have hc : t.2.2 = t'.2.2 := (isoEquiv h2 hι).injective (Prod.ext (hcu.trans hc'u.symm) hv)
      exact Prod.ext ha (Prod.ext hb hc)
  have hcard_c2 : ∀ v₀ : F, (T_c2 v₀).card ≤ A.card ^ 2 := fun v₀ ↦ by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.1)) (fun t ht ↦ ?_) (fun t ht t' ht' heq ↦ ?_)
    · have hprod := (mem_filter.mp (mem_filter.mp ht).1).1
      obtain ⟨haA, hbA, -⟩ := by simpa only [mem_product] using hprod
      exact mem_product.mpr ⟨haA, hbA⟩
    · obtain ⟨htA, hav, hcv⟩ := mem_filter.mp ht
      obtain ⟨ht'A, -, hc'v⟩ := mem_filter.mp ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨ha, hb⟩ := heq
      have hd : planarNormSq (t.1 - t.2.2) = planarNormSq (t.1 - t'.2.2) := by
        have h1 := (mem_filter.mp htA).2.1
        have h2' := (mem_filter.mp ht'A).2.1
        rw [← h1, ha, hb, h2', ← ha]
      rw [planarNormSq_sub_eq_iso hι, planarNormSq_sub_eq_iso hι, hcv, hc'v] at hd
      have hne : isoV ι t.1 - v₀ ≠ 0 := sub_ne_zero.mpr hav
      have hu : isoU ι t.2.2 = isoU ι t'.2.2 := by
        have := mul_right_cancel₀ hne hd
        linear_combination -this
      have hc : t.2.2 = t'.2.2 := (isoEquiv h2 hι).injective (Prod.ext hu (hcv.trans hc'v.symm))
      exact Prod.ext ha (Prod.ext hb hc)
  have hbi : ∀ (S : Finset F) (f : F → Finset ((F × F) × ((F × F) × (F × F)))),
      (∀ z ∈ S, (f z).card ≤ A.card ^ 2) → (S.biUnion f).card ≤ S.card * A.card ^ 2 := fun S f hf ↦
    card_biUnion_le.trans ((sum_le_sum hf).trans (by rw [sum_const, smul_eq_mul]))
  have htot : (Tset A).card ≤ (Tset A').card + 3 * (U_h.card + V_h.card) * A.card ^ 2 := by
    have h1 := card_le_card hcov
    have h2' := card_union_le (Tset A' ∪ U_h.biUnion T_apex1 ∪ V_h.biUnion T_apex2 ∪
      U_h.biUnion T_b1 ∪ V_h.biUnion T_b2 ∪ U_h.biUnion T_c1) (V_h.biUnion T_c2)
    have h3 := card_union_le (Tset A' ∪ U_h.biUnion T_apex1 ∪ V_h.biUnion T_apex2 ∪
      U_h.biUnion T_b1 ∪ V_h.biUnion T_b2) (U_h.biUnion T_c1)
    have h4 := card_union_le (Tset A' ∪ U_h.biUnion T_apex1 ∪ V_h.biUnion T_apex2 ∪
      U_h.biUnion T_b1) (V_h.biUnion T_b2)
    have h5 := card_union_le
      (Tset A' ∪ U_h.biUnion T_apex1 ∪ V_h.biUnion T_apex2) (U_h.biUnion T_b1)
    have h6 := card_union_le (Tset A' ∪ U_h.biUnion T_apex1) (V_h.biUnion T_apex2)
    have h7 := card_union_le (Tset A') (U_h.biUnion T_apex1)
    have ha1 := hbi U_h T_apex1 (fun u _ ↦ hcard_apex1 u)
    have ha2 := hbi V_h T_apex2 (fun v _ ↦ hcard_apex2 v)
    have hb1 := hbi U_h T_b1 (fun u _ ↦ hcard_b1 u)
    have hb2 := hbi V_h T_b2 (fun v _ ↦ hcard_b2 v)
    have hc1 := hbi U_h T_c1 (fun u _ ↦ hcard_c1 u)
    have hc2 := hbi V_h T_c2 (fun v _ ↦ hcard_c2 v)
    nlinarith
  refine ⟨A', hA'_sub, hU_bound, hV_bound, ?_⟩
  rw [isoscelesTriples_def, isoscelesTriples_def]
  change (Tset A).card * K ≤ (Tset A').card * K + 6 * A.card ^ 3
  calc (Tset A).card * K
      ≤ ((Tset A').card + 3 * (U_h.card + V_h.card) * A.card ^ 2) * K :=
        Nat.mul_le_mul_right K htot
    _ = (Tset A').card * K + 3 * (U_h.card * K + V_h.card * K) * A.card ^ 2 := by ring
    _ ≤ (Tset A').card * K + 3 * (A.card + A.card) * A.card ^ 2 := by
        gcongr
    _ = (Tset A').card * K + 6 * A.card ^ 3 := by ring

end PruneIsotropic

/-! ### 3. Pointwise balance inequality and `bAvg` incidence bounds -/

section PointwiseBalance

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The set of non-isotropic affine lines in `F × F`. -/
@[expose] def nonIsoLines (ι : F) : Finset (AffineLine F) :=
  Finset.univ.filter fun ℓ ↦ isNonIsoLine ι ℓ

/-- Number of ordered non-isotropic pairs `(a, b) ∈ A' ×ˢ A'` with bisector `ℓ` and
`g₁(a, b) = x`. -/
@[expose] def mIso (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (A' : Finset (F × F))
    (x : F × F) (ℓ : AffineLine F) : ℕ :=
  ((A' ×ˢ A').filter fun p ↦
    planarNormSq (p.1 - p.2) ≠ 0 ∧ perpendicularBisector p.1 p.2 = ℓ ∧
      g1Iso h2 hι p.1 p.2 = x).card

/-- Ordered bisector quadruples on `ℓ` whose diagonal pairs `(a, c)` and `(a, d)` are both
non-isotropic. -/
@[expose] def goodBisectorQuads (A' : Finset (F × F)) (ℓ : AffineLine F) : ℕ :=
  (((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter fun q ↦
    planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧ planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
      perpendicularBisector q.1.1 q.1.2 = ℓ ∧ perpendicularBisector q.2.1 q.2.2 = ℓ ∧
      planarNormSq (q.1.1 - q.2.1) ≠ 0 ∧ planarNormSq (q.1.1 - q.2.2) ≠ 0).card

/-- Points of `A' \ {x}` on the `+ι`-isotropic line through `x`. -/
@[expose] def rowOff (ι : F) (A' : Finset (F × F)) (x : F × F) : Finset (F × F) :=
  A'.filter fun a ↦ isoU ι a = isoU ι x ∧ a ≠ x

/-- Points of `A' \ {x}` on the `-ι`-isotropic line through `x`. -/
@[expose] def colOff (ι : F) (A' : Finset (F × F)) (x : F × F) : Finset (F × F) :=
  A'.filter fun b ↦ isoV ι b = isoV ι x ∧ b ≠ x

/-- Expected per-line bisector count `μ(x) = |rowOff x| * |colOff x| / (|F| - 1)`. -/
@[expose] noncomputable def μIso (ι : F) (A' : Finset (F × F)) (x : F × F) : ℝ :=
  ((rowOff ι A' x).card : ℝ) * ((colOff ι A' x).card : ℝ) / ((Fintype.card F : ℝ) - 1)

/-- Line-summed baseline `bAvg(ℓ) = ∑_{x ∈ ℓ} μ(x)`. -/
@[expose] noncomputable def bAvg (ι : F) (A' : Finset (F × F)) (ℓ : AffineLine F) : ℝ :=
  ∑ x ∈ lineFinset ℓ, μIso ι A' x

lemma card_nonIsoLines_through (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (x : F × F) :
    ((nonIsoLines ι).filter fun ℓ ↦ ℓ.mem x).card = Fintype.card F - 1 := by
  have hι0 : ι ≠ 0 := ne_zero_of_sq_eq_neg_one hι
  have h12 : isoLine1 ι (isoU ι x) ≠ isoLine2 ι (isoV ι x) := by
    intro heq
    have hdir : (isoLine1 ι (isoU ι x)).direction = (isoLine2 ι (isoV ι x)).direction :=
      congrArg AffineLine.direction heq
    simp only [isoLine1, isoLine2, AffineLine.direction_nonVertical, Direction.slope.injEq] at hdir
    have : 2 * ι = 0 := by linear_combination hdir
    exact mul_ne_zero h2 hι0 this
  let allX := Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem x
  have hpart : ((nonIsoLines ι).filter fun ℓ ↦ ℓ.mem x) =
      (allX.erase (isoLine1 ι (isoU ι x))).erase (isoLine2 ι (isoV ι x)) := by
    ext ℓ
    simp only [nonIsoLines, allX, mem_filter, mem_univ, true_and, mem_erase]
    simp only [isNonIsoLine]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, hx⟩
      refine ⟨fun h ↦ hd2 (by rw [h, isoLine2, AffineLine.direction_nonVertical]),
        fun h ↦ hd1 (by rw [h, isoLine1, AffineLine.direction_nonVertical]), hx⟩
    · rintro ⟨hne2, hne1, hx⟩
      refine ⟨⟨fun hd1 ↦ hne1 ?_, fun hd2 ↦ hne2 ?_⟩, hx⟩
      · cases ℓ with
        | vertical _ => simp at hd1
        | nonVertical m b =>
          simp only [AffineLine.direction_nonVertical, Direction.slope.injEq] at hd1
          subst hd1
          rw [AffineLine.mem_nonVertical] at hx
          rw [isoLine1]
          congr 1; simp only [isoU]; linear_combination -hx + x.2 * hι
      · cases ℓ with
        | vertical _ => simp at hd2
        | nonVertical m b =>
          simp only [AffineLine.direction_nonVertical, Direction.slope.injEq] at hd2
          subst hd2
          rw [AffineLine.mem_nonVertical] at hx
          rw [isoLine2]
          congr 1; simp only [isoV]; linear_combination -hx + x.2 * hι
  have hm1 : isoLine1 ι (isoU ι x) ∈ allX :=
    mem_filter.mpr ⟨mem_univ _, (mem_isoLine1_iff hι _ x).mpr rfl⟩
  have hm2 : isoLine2 ι (isoV ι x) ∈ allX.erase (isoLine1 ι (isoU ι x)) :=
    mem_erase.mpr ⟨h12.symm, mem_filter.mpr ⟨mem_univ _, (mem_isoLine2_iff hι _ x).mpr rfl⟩⟩
  rw [hpart, card_erase_of_mem hm2, card_erase_of_mem hm1]
  have hall : allX.card = Fintype.card F + 1 := card_lines_through x
  omega

/-- Bijection between `Fˣ` and the non-isotropic lines passing through `x`. -/
lemma image_nonIsoLineAt_eq (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (x : F × F) :
    Finset.univ.image (nonIsoLineAt ι x) = (nonIsoLines ι).filter fun ℓ ↦ ℓ.mem x := by
  refine eq_of_subset_of_card_le (fun ℓ hℓ ↦ ?_) ?_
  · obtain ⟨lam, -, rfl⟩ := mem_image.mp hℓ
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, isNonIsoLine_nonIsoLineAt h2 hι x lam⟩,
      (mem_nonIsoLineAt_iff h2 hι x x lam).mpr (by simp)⟩
  · rw [card_image_of_injective _ (nonIsoLineAt_injective h2 hι x),
      card_nonIsoLines_through h2 hι x, card_univ, Fintype.card_units]

lemma sum_μIso_le (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (A' : Finset (F × F)) :
    ∑ x : F × F, μIso ι A' x ≤ (A'.card : ℝ) ^ 2 / ((Fintype.card F : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hsum_nat : ∑ x : F × F, (rowOff ι A' x).card * (colOff ι A' x).card ≤ A'.card ^ 2 := by
    have hle : ∑ x : F × F, (rowOff ι A' x).card * (colOff ι A' x).card ≤
        ∑ x : F × F, (A'.filter fun a ↦ isoU ι a = isoU ι x).card *
          (A'.filter fun b ↦ isoV ι b = isoV ι x).card :=
      sum_le_sum fun x _ ↦ Nat.mul_le_mul
        (card_le_card fun a ha ↦ mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩)
        (card_le_card fun b hb ↦ mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩)
    refine hle.trans_eq ?_
    let g : F × F → ℕ := fun q ↦
      (A'.filter fun a ↦ isoU ι a = q.1).card * (A'.filter fun b ↦ isoV ι b = q.2).card
    have hcomp : (∑ x : F × F, (A'.filter fun a ↦ isoU ι a = isoU ι x).card *
        (A'.filter fun b ↦ isoV ι b = isoV ι x).card) = ∑ q : F × F, g q :=
      (isoEquiv h2 hι).sum_comp g
    rw [hcomp, Fintype.sum_prod_type]
    dsimp only [g]
    have hprod_sum :
        (∑ x : F, ∑ y : F, (A'.filter fun a ↦ isoU ι a = x).card *
          (A'.filter fun b ↦ isoV ι b = y).card) =
        (∑ x : F, (A'.filter fun a ↦ isoU ι a = x).card) *
          (∑ y : F, (A'.filter fun b ↦ isoV ι b = y).card) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hprod_sum]
    have h1 : ∑ u₀ : F, (A'.filter fun a ↦ isoU ι a = u₀).card = A'.card :=
      (card_eq_sum_card_fiberwise (f := isoU ι) (fun _ _ ↦ mem_univ _)).symm
    have h2' : ∑ v₀ : F, (A'.filter fun b ↦ isoV ι b = v₀).card = A'.card :=
      (card_eq_sum_card_fiberwise (f := isoV ι) (fun _ _ ↦ mem_univ _)).symm
    rw [h1, h2', sq]
  calc ∑ x : F × F, μIso ι A' x
      = (∑ x : F × F, ((rowOff ι A' x).card : ℝ) * ((colOff ι A' x).card : ℝ)) /
          ((Fintype.card F : ℝ) - 1) := by
        simp only [μIso, sum_div]
    _ ≤ ((A'.card : ℝ) ^ 2) / ((Fintype.card F : ℝ) - 1) := by
        gcongr
        exact_mod_cast hsum_nat

lemma sum_nonIso_bAvg_le (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (A' : Finset (F × F)) :
    ∑ ℓ ∈ nonIsoLines ι, bAvg ι A' ℓ ≤ (A'.card : ℝ) ^ 2 := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hswap : ∑ ℓ ∈ nonIsoLines ι, bAvg ι A' ℓ =
      ∑ x : F × F, ((Fintype.card F : ℝ) - 1) * μIso ι A' x := by
    simp only [bAvg]
    have h1 : ∀ ℓ ∈ nonIsoLines ι,
        ∑ x ∈ lineFinset ℓ, μIso ι A' x = ∑ x : F × F, if ℓ.mem x then μIso ι A' x else 0 :=
      fun ℓ _ ↦ by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp [mem_lineFinset_iff]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_nonIsoLines_through h2 hι x]
    have hge1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hge1, Nat.cast_one]
  rw [hswap, ← mul_sum]
  have h := sum_μIso_le h2 hι A'
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  calc ((Fintype.card F : ℝ) - 1) * ∑ x : F × F, μIso ι A' x
      ≤ ((Fintype.card F : ℝ) - 1) * ((A'.card : ℝ) ^ 2 / ((Fintype.card F : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = (A'.card : ℝ) ^ 2 := mul_div_cancel₀ _ hpos.ne'

/-- Incidence bound for the baseline term `2 * bAvg`:
`∑_{ℓ non-iso} (|A' ∩ ℓ| - |A'|/|F|) * (2 * bAvg A' ℓ) ≤`
`2 * |A'| ^ 3 / (|F| * (|F| - 1)) + 2 * |A'| ^ 2`. -/
theorem sum_discrepancy_mul_two_bAvg_le (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    (A' : Finset (F × F)) :
    ∑ ℓ ∈ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ)) *
          (2 * bAvg ι A' ℓ) ≤
      2 * (A'.card : ℝ) ^ 3 / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) +
        2 * (A'.card : ℝ) ^ 2 := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hswap :
      ∑ ℓ ∈ nonIsoLines ι,
          (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ)) *
            (2 * bAvg ι A' ℓ) =
        ∑ x : F × F, 2 * μIso ι A' x *
          ∑ ℓ ∈ (nonIsoLines ι).filter (fun ℓ ↦ ℓ.mem x),
            (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ)) := by
    have h1 : ∀ ℓ ∈ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ)) *
            (2 * bAvg ι A' ℓ) =
          ∑ x : F × F, if ℓ.mem x then
            2 * μIso ι A' x *
              (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ))
          else 0 := fun ℓ _ ↦ by
      rw [bAvg, mul_sum, mul_sum, ← sum_filter]
      have hfilt : Finset.univ.filter (fun x : F × F ↦ ℓ.mem x) = lineFinset ℓ := by
        ext x; simp [mem_lineFinset_iff]
      rw [hfilt]
      refine sum_congr rfl fun x _ ↦ by ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, mul_sum]
  rw [hswap]
  have hperx : ∀ x : F × F,
      ∑ ℓ ∈ (nonIsoLines ι).filter (fun ℓ ↦ ℓ.mem x),
          (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ)) ≤
        (A'.card : ℝ) / (Fintype.card F : ℝ) + ((Fintype.card F : ℝ) - 1) := by
    intro x
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_nonIsoLines_through h2 hι x]
    have hge1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hinc : (∑ ℓ ∈ (nonIsoLines ι).filter (fun ℓ ↦ ℓ.mem x), (A' ∩ lineFinset ℓ).card) ≤
        A'.card + (Fintype.card F - 1) := by
      have hcard_eq : ∀ ℓ : AffineLine F,
          (A' ∩ lineFinset ℓ).card = ∑ a ∈ A', if ℓ.mem a then 1 else 0 := fun ℓ ↦ by
        rw [show A' ∩ lineFinset ℓ = A'.filter (fun a ↦ ℓ.mem a) by
          ext a; simp [mem_lineFinset_iff], card_filter]
      simp_rw [hcard_eq]
      rw [sum_comm]
      calc ∑ a ∈ A', ∑ ℓ ∈ (nonIsoLines ι).filter (fun ℓ ↦ ℓ.mem x), (if ℓ.mem a then 1 else 0)
          = ∑ a ∈ A', (((nonIsoLines ι).filter fun ℓ ↦ ℓ.mem x).filter fun ℓ ↦ ℓ.mem a).card :=
            sum_congr rfl fun a _ ↦ (card_filter _ _).symm
        _ ≤ ∑ a ∈ A', (1 + if a = x then Fintype.card F - 2 else 0) := by
            refine sum_le_sum fun a _ ↦ ?_
            by_cases hax : a = x
            · subst hax
              have heq : (((nonIsoLines ι).filter fun ℓ ↦ ℓ.mem a).filter fun ℓ ↦ ℓ.mem a) =
                  (nonIsoLines ι).filter fun ℓ ↦ ℓ.mem a := by ext ℓ; simp
              rw [heq, card_nonIsoLines_through h2 hι a]
              simp only [↓reduceIte]
              have hgt2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
              omega
            · simp only [hax, ↓reduceIte, add_zero]
              refine card_le_one.mpr fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_
              have h1 := mem_filter.mp hℓ₁
              have h2' := mem_filter.mp hℓ₂
              exact eq_of_mem_of_mem_of_ne hax h1.2 (mem_filter.mp h1.1).2
                h2'.2 (mem_filter.mp h2'.1).2
        _ = A'.card + ∑ a ∈ A', (if a = x then Fintype.card F - 2 else 0) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        _ ≤ A'.card + (Fintype.card F - 1) := by
            gcongr
            rw [sum_ite_eq']
            split_ifs <;> omega
    have hincR : (∑ ℓ ∈ (nonIsoLines ι).filter (fun ℓ ↦ ℓ.mem x), ((A' ∩ lineFinset ℓ).card : ℝ)) ≤
        (A'.card : ℝ) + ((Fintype.card F : ℝ) - 1) := by
      have : ((A'.card + (Fintype.card F - 1) : ℕ) : ℝ) =
          (A'.card : ℝ) + ((Fintype.card F : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_sub hge1, Nat.cast_one]
      rw [← this]
      exact_mod_cast hinc
    have hsub : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_one]
    rw [hsub]
    have hmul : ((Fintype.card F : ℝ) - 1) * ((A'.card : ℝ) / (Fintype.card F : ℝ)) =
        (A'.card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ) := by
      field_simp [hq0.ne']
    linarith
  have hμ_nn : ∀ x : F × F, 0 ≤ 2 * μIso ι A' x := fun x ↦ by
    unfold μIso; positivity
  calc ∑ x : F × F, 2 * μIso ι A' x *
        ∑ ℓ ∈ (nonIsoLines ι).filter (fun ℓ ↦ ℓ.mem x),
          (((A' ∩ lineFinset ℓ).card : ℝ) - (A'.card : ℝ) / (Fintype.card F : ℝ))
      ≤ ∑ x : F × F, 2 * μIso ι A' x *
          ((A'.card : ℝ) / (Fintype.card F : ℝ) + ((Fintype.card F : ℝ) - 1)) :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hperx x) (hμ_nn x)
    _ = 2 * ((A'.card : ℝ) / (Fintype.card F : ℝ) + ((Fintype.card F : ℝ) - 1)) *
          ∑ x : F × F, μIso ι A' x := by
        rw [mul_sum]; refine sum_congr rfl fun x _ ↦ by ring
    _ ≤ 2 * ((A'.card : ℝ) / (Fintype.card F : ℝ) + ((Fintype.card F : ℝ) - 1)) *
          ((A'.card : ℝ) ^ 2 / ((Fintype.card F : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_μIso_le h2 hι A') (by positivity)
    _ = 2 * (A'.card : ℝ) ^ 3 / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) +
          2 * (A'.card : ℝ) ^ 2 := by
        field_simp [hq0.ne', hq1.ne']

/-- **Five-line pointwise balance inequality** on every non-isotropic line `ℓ`:
`(bisectorMult A' ℓ - 2 * bAvg A' ℓ) ^ 2 ≤ goodBisectorQuads A' ℓ +`
`4 * ∑_{x ∈ ℓ} (m(x, ℓ) - μ(x)) ^ 2 + 4 * ∑_{x ≠ y ∈ ℓ} μ(x) * μ(y)`. -/
theorem sq_bisectorMult_sub_two_bAvg_le (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    (A' : Finset (F × F)) {ℓ : AffineLine F} (hℓ : isNonIsoLine ι ℓ) :
    ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2 ≤
      (goodBisectorQuads A' ℓ : ℝ) +
        4 * ∑ x ∈ lineFinset ℓ, ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 +
        4 * ∑ x ∈ (lineFinset ℓ).offDiag, μIso ι A' x.1 * μIso ι A' x.2 := by
  let P : Finset ((F × F) × (F × F)) :=
    (A' ×ˢ A').filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0 ∧ perpendicularBisector p.1 p.2 = ℓ
  have hPcard : P.card = bisectorMult A' ℓ := (bisectorMult_def A' ℓ).symm
  have hm1 : ∀ x : F × F, (P.filter fun p ↦ g1Iso h2 hι p.1 p.2 = x).card = mIso h2 hι A' x ℓ :=
    fun x ↦ by
      unfold mIso P
      congr 1; ext p; simp [and_assoc]
  have hm2 : ∀ x : F × F, (P.filter fun p ↦ g2Iso h2 hι p.1 p.2 = x).card = mIso h2 hι A' x ℓ :=
    fun x ↦ by
      rw [← hm1 x]
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [P, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [planarNormSq_sub_comm]; exact hp.1.2.1,
          by rw [perpendicularBisector_comm, hp.1.2.2]⟩, hp.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨b, a⟩ hp
        simp only [P, mem_filter, mem_product] at hp ⊢
        exact ⟨(a, b), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [planarNormSq_sub_comm]; exact hp.1.2.1,
          by rw [perpendicularBisector_comm, hp.1.2.2]⟩, hp.2⟩, rfl⟩
  have hg1_mem : ∀ p ∈ P, g1Iso h2 hι p.1 p.2 ∈ lineFinset ℓ := fun p hp ↦ by
    have hp' := (mem_filter.mp hp).2
    exact mem_lineFinset_iff.mpr (hp'.2 ▸ mem_perpendicularBisector_g1Iso h2 hι hp'.1)
  have hg2_mem : ∀ p ∈ P, g2Iso h2 hι p.1 p.2 ∈ lineFinset ℓ := fun p hp ↦ by
    have hp' := (mem_filter.mp hp).2
    exact mem_lineFinset_iff.mpr (hp'.2 ▸ mem_perpendicularBisector_g2Iso h2 hι hp'.1)
  -- Step (2): `bisectorMult A' ℓ ^ 2 ≤ goodBisectorQuads A' ℓ + 4 * ∑_{x ∈ ℓ} m(x, ℓ) ^ 2`.
  have hstep2_nat : bisectorMult A' ℓ ^ 2 ≤
      goodBisectorQuads A' ℓ + 4 * ∑ x ∈ lineFinset ℓ, mIso h2 hι A' x ℓ ^ 2 := by
    let Qgood := (P ×ˢ P).filter fun q ↦
      planarNormSq (q.1.1 - q.2.1) ≠ 0 ∧ planarNormSq (q.1.1 - q.2.2) ≠ 0
    let Q11 := (P ×ˢ P).filter fun q ↦ g1Iso h2 hι q.1.1 q.1.2 = g1Iso h2 hι q.2.1 q.2.2
    let Q22 := (P ×ˢ P).filter fun q ↦ g2Iso h2 hι q.1.1 q.1.2 = g2Iso h2 hι q.2.1 q.2.2
    let Q12 := (P ×ˢ P).filter fun q ↦ g1Iso h2 hι q.1.1 q.1.2 = g2Iso h2 hι q.2.1 q.2.2
    let Q21 := (P ×ˢ P).filter fun q ↦ g2Iso h2 hι q.1.1 q.1.2 = g1Iso h2 hι q.2.1 q.2.2
    have hQgood_eq : Qgood.card = goodBisectorQuads A' ℓ := by
      unfold goodBisectorQuads Qgood P
      congr 1; ext ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [mem_filter, mem_product]; tauto
    have hcov : P ×ˢ P ⊆ Qgood ∪ Q11 ∪ Q22 ∪ Q12 ∪ Q21 := by
      intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
      obtain ⟨hp1, hp2⟩ := mem_product.mp hq
      by_cases h1 : planarNormSq (a - c) = 0
      · rw [planarNormSq_sub_eq_zero_iff_iso hι] at h1
        rcases h1 with hu | hv
        · have hg : g1Iso h2 hι a b = g1Iso h2 hι c d :=
            eq_of_mem_nonIsoLine_of_isoU_eq hι hℓ (mem_lineFinset_iff.mp (hg1_mem _ hp1))
              (mem_lineFinset_iff.mp (hg1_mem _ hp2)) (by simpa [g1Iso] using hu)
          exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_right _ (mem_filter.mpr ⟨hq, hg⟩))))
        · have hg : g2Iso h2 hι a b = g2Iso h2 hι c d :=
            eq_of_mem_nonIsoLine_of_isoV_eq hι hℓ (mem_lineFinset_iff.mp (hg2_mem _ hp1))
              (mem_lineFinset_iff.mp (hg2_mem _ hp2)) (by simpa [g2Iso] using hv)
          exact mem_union_left _ (mem_union_left _
            (mem_union_right _ (mem_filter.mpr ⟨hq, hg⟩)))
      · by_cases h2' : planarNormSq (a - d) = 0
        · rw [planarNormSq_sub_eq_zero_iff_iso hι] at h2'
          rcases h2' with hu | hv
          · have hg : g1Iso h2 hι a b = g2Iso h2 hι c d :=
              eq_of_mem_nonIsoLine_of_isoU_eq hι hℓ (mem_lineFinset_iff.mp (hg1_mem _ hp1))
                (mem_lineFinset_iff.mp (hg2_mem _ hp2)) (by simpa [g1Iso, g2Iso] using hu)
            exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, hg⟩))
          · have hg : g2Iso h2 hι a b = g1Iso h2 hι c d :=
              eq_of_mem_nonIsoLine_of_isoV_eq hι hℓ (mem_lineFinset_iff.mp (hg2_mem _ hp1))
                (mem_lineFinset_iff.mp (hg1_mem _ hp2)) (by simpa [g1Iso, g2Iso] using hv)
            exact mem_union_right _ (mem_filter.mpr ⟨hq, hg⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨hq, h1, h2'⟩))))
    have hfib : ∀ (f₁ f₂ : ((F × F) × (F × F)) → F × F),
        (∀ p ∈ P, f₁ p ∈ lineFinset ℓ) →
        (∀ x, (P.filter fun p ↦ f₁ p = x).card = mIso h2 hι A' x ℓ) →
        (∀ x, (P.filter fun p ↦ f₂ p = x).card = mIso h2 hι A' x ℓ) →
        ((P ×ˢ P).filter fun q ↦ f₁ q.1 = f₂ q.2).card =
          ∑ x ∈ lineFinset ℓ, mIso h2 hι A' x ℓ ^ 2 := fun f₁ f₂ hf₁ hcf₁ hcf₂ ↦ by
      rw [card_eq_sum_card_fiberwise (f := fun q ↦ f₁ q.1) (t := lineFinset ℓ)
        (fun q hq ↦ hf₁ _ (mem_product.mp (mem_filter.mp hq).1).1)]
      refine sum_congr rfl fun x _ ↦ ?_
      have heq_set :
          ((P ×ˢ P).filter fun q ↦ f₁ q.1 = f₂ q.2).filter (fun q ↦ f₁ q.1 = x) =
            (P.filter fun p ↦ f₁ p = x) ×ˢ (P.filter fun p ↦ f₂ p = x) := by
        ext ⟨p₁, p₂⟩
        simp only [mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨h1, h2'⟩, heq⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2', heq.symm⟩
        · rintro ⟨⟨h1, rfl⟩, h2', heq⟩; exact ⟨⟨⟨h1, h2'⟩, heq.symm⟩, rfl⟩
      rw [heq_set, card_product, hcf₁ x, hcf₂ x, sq]
    have h11 : Q11.card = ∑ x ∈ lineFinset ℓ, mIso h2 hι A' x ℓ ^ 2 :=
      hfib (fun p ↦ g1Iso h2 hι p.1 p.2) (fun p ↦ g1Iso h2 hι p.1 p.2) hg1_mem hm1 hm1
    have h22 : Q22.card = ∑ x ∈ lineFinset ℓ, mIso h2 hι A' x ℓ ^ 2 :=
      hfib (fun p ↦ g2Iso h2 hι p.1 p.2) (fun p ↦ g2Iso h2 hι p.1 p.2) hg2_mem hm2 hm2
    have h12 : Q12.card = ∑ x ∈ lineFinset ℓ, mIso h2 hι A' x ℓ ^ 2 :=
      hfib (fun p ↦ g1Iso h2 hι p.1 p.2) (fun p ↦ g2Iso h2 hι p.1 p.2) hg1_mem hm1 hm2
    have h21 : Q21.card = ∑ x ∈ lineFinset ℓ, mIso h2 hι A' x ℓ ^ 2 :=
      hfib (fun p ↦ g2Iso h2 hι p.1 p.2) (fun p ↦ g1Iso h2 hι p.1 p.2) hg2_mem hm2 hm1
    have hsq : bisectorMult A' ℓ ^ 2 = (P ×ˢ P).card := by rw [card_product, sq, hPcard]
    rw [hsq, ← hQgood_eq]
    have u1 := card_le_card hcov
    have u2 := card_union_le (Qgood ∪ Q11 ∪ Q22 ∪ Q12) Q21
    have u3 := card_union_le (Qgood ∪ Q11 ∪ Q22) Q12
    have u4 := card_union_le (Qgood ∪ Q11) Q22
    have u5 := card_union_le Qgood Q11
    omega
  -- Step (3): `bisectorMult A' ℓ * bAvg ℓ ≥ 2 * ∑_{x ∈ ℓ} m(x, ℓ) * μ(x)`.
  have hstep3 : 2 * ∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) * μIso ι A' x ≤
      (bisectorMult A' ℓ : ℝ) * bAvg ι A' ℓ := by
    have hμ_nn : ∀ x : F × F, 0 ≤ μIso ι A' x := fun x ↦ by
      have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
      unfold μIso; positivity
    have hpair : ∀ p ∈ P,
        μIso ι A' (g1Iso h2 hι p.1 p.2) + μIso ι A' (g2Iso h2 hι p.1 p.2) ≤ bAvg ι A' ℓ := by
      intro p hp
      have hne := g1Iso_ne_g2Iso h2 hι (mem_filter.mp hp).2.1
      have hsub : ({g1Iso h2 hι p.1 p.2, g2Iso h2 hι p.1 p.2} : Finset (F × F)) ⊆ lineFinset ℓ := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hg1_mem p hp
        · rw [mem_singleton.mp hx']; exact hg2_mem p hp
      calc μIso ι A' (g1Iso h2 hι p.1 p.2) + μIso ι A' (g2Iso h2 hι p.1 p.2)
          = ∑ x ∈ ({g1Iso h2 hι p.1 p.2, g2Iso h2 hι p.1 p.2} : Finset (F × F)), μIso ι A' x := by
            rw [sum_pair hne]
        _ ≤ ∑ x ∈ lineFinset ℓ, μIso ι A' x :=
            sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hμ_nn x
    have hsum_g1 : ∑ p ∈ P, μIso ι A' (g1Iso h2 hι p.1 p.2) =
        ∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) * μIso ι A' x := by
      rw [← sum_fiberwise_of_maps_to (g := fun p ↦ g1Iso h2 hι p.1 p.2) hg1_mem]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul, hm1 x]
    have hsum_g2 : ∑ p ∈ P, μIso ι A' (g2Iso h2 hι p.1 p.2) =
        ∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) * μIso ι A' x := by
      rw [← sum_fiberwise_of_maps_to (g := fun p ↦ g2Iso h2 hι p.1 p.2) hg2_mem]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul, hm2 x]
    calc 2 * ∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) * μIso ι A' x
        = ∑ p ∈ P, (μIso ι A' (g1Iso h2 hι p.1 p.2) + μIso ι A' (g2Iso h2 hι p.1 p.2)) := by
          rw [sum_add_distrib, hsum_g1, hsum_g2]; ring
      _ ≤ ∑ _p ∈ P, bAvg ι A' ℓ := sum_le_sum hpair
      _ = (bisectorMult A' ℓ : ℝ) * bAvg ι A' ℓ := by rw [sum_const, nsmul_eq_mul, hPcard]
  -- Step (4): `bAvg ℓ ^ 2 = ∑_{x ∈ ℓ} μ(x) ^ 2 + ∑_{x ≠ y ∈ ℓ} μ(x) * μ(y)`.
  have hstep4 : bAvg ι A' ℓ ^ 2 =
      (∑ x ∈ lineFinset ℓ, μIso ι A' x ^ 2) +
        ∑ x ∈ (lineFinset ℓ).offDiag, μIso ι A' x.1 * μIso ι A' x.2 := by
    rw [bAvg, sq, sum_mul_sum, ← sum_product']
    have hsplit : lineFinset ℓ ×ˢ lineFinset ℓ =
        (lineFinset ℓ).diag ∪ (lineFinset ℓ).offDiag := (diag_union_offDiag _).symm
    rw [hsplit, sum_union (disjoint_diag_offDiag _), sum_diag]
    congr 1; exact sum_congr rfl fun x _ ↦ (sq _).symm
  -- Step (5): combine (2) + (3) + (4).
  have hstep2 : (bisectorMult A' ℓ : ℝ) ^ 2 ≤
      (goodBisectorQuads A' ℓ : ℝ) + 4 * ∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) ^ 2 := by
    exact_mod_cast hstep2_nat
  have hdiff_sq : ∑ x ∈ lineFinset ℓ, ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 =
      (∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) ^ 2) -
        2 * (∑ x ∈ lineFinset ℓ, (mIso h2 hι A' x ℓ : ℝ) * μIso ι A' x) +
        (∑ x ∈ lineFinset ℓ, μIso ι A' x ^ 2) := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [hstep2, hstep3, hstep4, hdiff_sq,
    show ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2 =
      (bisectorMult A' ℓ : ℝ) ^ 2 - 4 * ((bisectorMult A' ℓ : ℝ) * bAvg ι A' ℓ) +
        4 * bAvg ι A' ℓ ^ 2 by ring]

/-- Sum of off-diagonal `μ(x) * μ(y)` over all non-isotropic lines is at most
`|A'| ^ 4 / (|F| - 1) ^ 2`. -/
theorem sum_offDiag_μIso_le (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1) (A' : Finset (F × F)) :
    ∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ (lineFinset ℓ).offDiag, μIso ι A' x.1 * μIso ι A' x.2 ≤
      (A'.card : ℝ) ^ 4 / ((Fintype.card F : ℝ) - 1) ^ 2 := by
  have hμ_nn : ∀ x : F × F, 0 ≤ μIso ι A' x := fun x ↦ by
    have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
    unfold μIso; positivity
  -- Distinct non-isotropic lines have disjoint `offDiag` sets (two distinct points determine a
  -- unique line).
  have hdisj : (nonIsoLines ι : Set (AffineLine F)).PairwiseDisjoint
      (fun ℓ ↦ (lineFinset ℓ).offDiag) := by
    intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint (lineFinset ℓ₁).offDiag (lineFinset ℓ₂).offDiag
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2'
    rw [mem_offDiag, mem_lineFinset_iff, mem_lineFinset_iff] at h1 h2'
    exact hne (eq_of_mem_of_mem_of_ne h1.2.2 h1.1 h1.2.1 h2'.1 h2'.2.1)
  have hsum_le :
      ∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ (lineFinset ℓ).offDiag, μIso ι A' x.1 * μIso ι A' x.2 ≤
        (∑ x : F × F, μIso ι A' x) ^ 2 := by
    rw [← sum_biUnion hdisj, sq, sum_mul_sum, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦
      mul_nonneg (hμ_nn p.1) (hμ_nn p.2)
  have hμ := sum_μIso_le h2 hι A'
  have hsum_nn : 0 ≤ ∑ x : F × F, μIso ι A' x := sum_nonneg fun x _ ↦ hμ_nn x
  calc ∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ (lineFinset ℓ).offDiag, μIso ι A' x.1 * μIso ι A' x.2
      ≤ (∑ x : F × F, μIso ι A' x) ^ 2 := hsum_le
    _ ≤ ((A'.card : ℝ) ^ 2 / ((Fintype.card F : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ hsum_nn hμ 2
    _ = (A'.card : ℝ) ^ 4 / ((Fintype.card F : ℝ) - 1) ^ 2 := by rw [div_pow, ← pow_mul]

end PointwiseBalance

end PlanarDistance
