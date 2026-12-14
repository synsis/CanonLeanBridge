module

public import PaperLib.Combinatorics.PlanarDistance.IsoscelesKinematic
public import PaperLib.Combinatorics.PlanarDistance.RichCurves

/-!
# Kinematic Annulus Characterization for Restricted Rudnev Incidences

Over any field `F` with `(2 : F) ≠ 0`, fix `u₀ : F × F` with `planarNormSq u₀ ≠ 0`.
Suppose `S', T'` are finite sets of segments of `A` of squared length `planarNormSq u₀` with
`2 ≤ #S'`, `2 ≤ #T'`, and `kinPoint u₀ s ⬝ᵥ kinPlane u₀ t = 0` for all `s ∈ S'`, `t ∈ T'`.

For any `s = (a, c) ∈ S'` and `t = (b, d) ∈ T'` forming a non-isotropic bisector quadruple
(`planarNormSq (a - b) ≠ 0`, `planarNormSq (c - d) ≠ 0`, `ℓ := perpendicularBisector a b =
perpendicularBisector c d`, and `planarNormSq (a - d) ≠ 0`), either:
1. **(Parallel lines)** there exist parallel lines `γ₁, γ₂` orthogonal to `ℓ`, each containing at
   least `#S'` points of `A`, with `a, b ∈ γ₁` and `c, d ∈ γ₂`; or
2. **(Concentric circles, at least one non-isotropic)** there exist a center `g ∈ ℓ` and squared
   radii `ρ₁, ρ₂` with `ρ₁ ≠ 0 ∨ ρ₂ ≠ 0`, such that `a, b ∈ C(g, ρ₁)`, `c, d ∈ C(g, ρ₂)`, and
   each of `C(g, ρ₁)`, `C(g, ρ₂)` contains at least `#S'` points of `A`.

## Main declarations

- `PlanarDistance.annulus_of_biclique_kinPoint`
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence
open scoped LinearAlgebra.Projectivization

section AlgebraicIdentities

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Adjoint identity `⟨z, conj e * f⟩ = ⟨z * e, f⟩` for `kinMul`. -/
lemma planarDot_kinMul_kinConj_left (z e f : F × F) :
    planarDot z (kinMul (kinConj e) f) = planarDot (kinMul z e) f := by
  simp only [planarDot_def, kinMul, kinConj]; ring

/-- On the circle `|u|² = |u₀|²`, `u * kinEta u₀ (conj u) = conj u₀ * conj (kinEta u₀ (conj u))`. -/
lemma kinMul_self_kinEta {u₀ u : F × F} (hu : planarNormSq u = planarNormSq u₀) :
    kinMul u (kinEta u₀ (kinConj u)) = kinMul (kinConj u₀) (kinConj (kinEta u₀ (kinConj u))) := by
  unfold kinEta
  split_ifs with h
  · have h1 : u₀.1 + u.1 = 0 := by simpa [kinConj] using congrArg Prod.fst h
    have h2 : u₀.2 - u.2 = 0 := by
      have := congrArg Prod.snd h; simp [kinConj] at this; linear_combination this
    ext <;> simp only [kinMul, kinConj, planarNormSq_def]
    · linear_combination 2 * (u₀.1 ^ 2 + u₀.2 ^ 2) * h2
    · linear_combination 2 * (u₀.1 ^ 2 + u₀.2 ^ 2) * h1
  · rw [planarNormSq_def, planarNormSq_def] at hu
    ext <;> simp only [kinMul, kinConj, Prod.fst_add, Prod.snd_add]
    · linear_combination u₀.1 * hu
    · linear_combination -u₀.2 * hu

omit [DecidableEq F] in
/-- Explicit quadratic expansion of `(x - a) * e × (y - a) * f` with the center coefficient. -/
private def quadBeta (x y e f : F × F) : F × F :=
  (e.1 * f.1 * x.2 - e.1 * f.1 * y.2 - e.1 * f.2 * x.1 - e.1 * f.2 * y.1 +
      e.2 * f.1 * x.1 + e.2 * f.1 * y.1 + e.2 * f.2 * x.2 - e.2 * f.2 * y.2,
    -e.1 * f.1 * x.1 + e.1 * f.1 * y.1 - e.1 * f.2 * x.2 - e.1 * f.2 * y.2 +
      e.2 * f.1 * x.2 + e.2 * f.1 * y.2 - e.2 * f.2 * x.1 + e.2 * f.2 * y.1)

omit [DecidableEq F] in
private def quadGamma (x y e f : F × F) : F :=
  e.1 * f.1 * x.1 * y.2 - e.1 * f.1 * x.2 * y.1 + e.1 * f.2 * x.1 * y.1 +
    e.1 * f.2 * x.2 * y.2 - e.2 * f.1 * x.1 * y.1 - e.2 * f.1 * x.2 * y.2 +
    e.2 * f.2 * x.1 * y.2 - e.2 * f.2 * x.2 * y.1

omit [DecidableEq F] in
private lemma kinMul_cross_eq_quadratic (x y e f a : F × F) :
    (kinMul (x - a) e).1 * (kinMul (y - a) f).2 -
      (kinMul (x - a) e).2 * (kinMul (y - a) f).1 =
        (e.1 * f.2 - e.2 * f.1) * planarNormSq a + planarDot (quadBeta x y e f) a +
          quadGamma x y e f := by
  simp only [kinMul, planarNormSq_def, planarDot_def, quadBeta, quadGamma,
    Prod.fst_sub, Prod.snd_sub]
  ring

omit [DecidableEq F] in
/-- Shifting `(x, y)` by `(u, v)` with `u * e = w * conj e` and `v * f = w * conj f` leaves
`quadBeta` (hence the circle center) unchanged! -/
private lemma quadBeta_add_eq_of_kinMul {x y u v e f w : F × F}
    (hu : kinMul u e = kinMul w (kinConj e)) (hv : kinMul v f = kinMul w (kinConj f)) :
    quadBeta (x + u) (y + v) e f = quadBeta x y e f := by
  have hu1 := congrArg Prod.fst hu
  have hu2 := congrArg Prod.snd hu
  have hv1 := congrArg Prod.fst hv
  have hv2 := congrArg Prod.snd hv
  simp only [kinMul, kinConj] at hu1 hu2 hv1 hv2
  ext
  · simp only [quadBeta, Prod.fst_add, Prod.snd_add]
    linear_combination f.1 * hu2 - f.2 * hu1 - e.1 * hv2 + e.2 * hv1
  · simp only [quadBeta, Prod.fst_add, Prod.snd_add]
    linear_combination -f.1 * hu1 - f.2 * hu2 + e.1 * hv1 + e.2 * hv2

omit [DecidableEq F] in
/-- A quadratic circle equation `κ |a|² + ⟨β, a⟩ + γ = 0` (`κ ≠ 0`, `2 ≠ 0`) is equivalent to
`|a - g|² = |g|² - γ / κ` where `g = -(2 κ)⁻¹ • β`. -/
private lemma planarNormSq_sub_center_of_quadratic (h2 : (2 : F) ≠ 0) {κ γ : F} (hκ : κ ≠ 0)
    (β a : F × F) (h : κ * planarNormSq a + planarDot β a + γ = 0) :
    planarNormSq (a - (-(2 * κ)⁻¹) • β) =
      planarNormSq ((-(2 * κ)⁻¹) • β) - γ / κ := by
  simp only [planarNormSq_def, planarDot_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub] at h ⊢
  field_simp
  linear_combination (4 * κ) * h

omit [DecidableEq F] in
/-- If `x, z, w` are three isotropic vectors (`|x|² = |z|² = |w|² = 0`) with `|x - z|² ≠ 0` and
`|x - w|² ≠ 0`, then `|z - w|² = 0` (because `z` and `w` must both lie on the opposite isotropic
line from `x`). -/
lemma planarNormSq_sub_eq_zero_of_three_isotropic {x z w : F × F}
    (hx : planarNormSq x = 0) (hz : planarNormSq z = 0) (hw : planarNormSq w = 0)
    (hxz : planarNormSq (x - z) ≠ 0) (hxw : planarNormSq (x - w) ≠ 0) :
    planarNormSq (z - w) = 0 := by
  simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at hx hz hw hxz hxw ⊢
  have hx1 : x.1 ≠ 0 := by
    intro h0
    have hx2 : x.2 = 0 := sq_eq_zero_iff.mp (by linear_combination hx - h0 * x.1)
    apply hxz
    linear_combination hz + h0 * (x.1 - 2 * z.1) + hx2 * (x.2 - 2 * z.2)
  set ι : F := x.2 / x.1
  have hx2 : x.2 = ι * x.1 := (div_mul_cancel₀ x.2 hx1).symm
  have hι2 : ι ^ 2 = -1 := by
    have hmul : (x.2 / x.1) ^ 2 + 1 = 0 := by
      field_simp [hx1]; linear_combination hx
    linear_combination hmul
  have hfac : ∀ u : F × F, u.1 ^ 2 + u.2 ^ 2 = 0 → u.2 = ι * u.1 ∨ u.2 = -ι * u.1 := fun u hu ↦ by
    have hprod : (u.2 - ι * u.1) * (u.2 + ι * u.1) = 0 := by
      linear_combination hu - u.1 ^ 2 * hι2
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (by linear_combination h2)
  have hz_neg : z.2 = -ι * z.1 := by
    rcases hfac z hz with hpos | hneg
    · exfalso; apply hxz
      linear_combination (x.1 - z.1) ^ 2 * hι2 + (x.2 - z.2 + ι * (x.1 - z.1)) * (hx2 - hpos)
    · exact hneg
  have hw_neg : w.2 = -ι * w.1 := by
    rcases hfac w hw with hpos | hneg
    · exfalso; apply hxw
      linear_combination (x.1 - w.1) ^ 2 * hι2 + (x.2 - w.2 + ι * (x.1 - w.1)) * (hx2 - hpos)
    · exact hneg
  linear_combination (z.1 - w.1) ^ 2 * hι2 + (z.2 - w.2 - ι * (z.1 - w.1)) * (hz_neg - hw_neg)

omit [DecidableEq F] in
private lemma eq_zero_of_kinMul_eq_zero' {D e : F × F} (he : planarNormSq e ≠ 0)
    (h : kinMul D e = 0) : D = 0 := by
  rw [planarNormSq_def] at he
  simp only [kinMul, Prod.mk_eq_zero] at h
  obtain ⟨h₁, h₂⟩ := h
  refine Prod.ext ?_ ?_
  · have : D.1 * (e.1 ^ 2 + e.2 ^ 2) = 0 := by linear_combination e.1 * h₁ + e.2 * h₂
    exact (mul_eq_zero.mp this).resolve_right he
  · have : D.2 * (e.1 ^ 2 + e.2 ^ 2) = 0 := by linear_combination -e.2 * h₁ + e.1 * h₂
    exact (mul_eq_zero.mp this).resolve_right he

omit [DecidableEq F] in
private lemma kinVec_relations' {a₁ a₂ a e₁ e₂ e : F × F} {α β : F}
    (h : α • kinVec a₁ e₁ + β • kinVec a₂ e₂ = kinVec a e) :
    α • e₁ + β • e₂ = e ∧ α • kinMul a₁ e₁ + β • kinMul a₂ e₂ = kinMul a e := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [kinVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, kinMul, kinConj] at h0 h1 h2 h3
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · simpa using h2
  · simpa using h3
  · simp only [kinMul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination h0
  · simp only [kinMul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -h1

omit [DecidableEq F] in
private lemma kin_case_line' {α β : F} {ax ay as e : F × F} (he : planarNormSq e ≠ 0)
    (hE : α • e + β • e = e) (hZ : α • kinMul ax e + β • kinMul ay e = kinMul as e) :
    as = ax + β • (ay - ax) := by
  have hE1 := congrArg Prod.fst hE
  have hE2 := congrArg Prod.snd hE
  have hZ1 := congrArg Prod.fst hZ
  have hZ2 := congrArg Prod.snd hZ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    kinMul] at hE1 hE2 hZ1 hZ2
  have hab : α + β = 1 := by
    rw [planarNormSq_def] at he
    have : (α + β - 1) * (e.1 ^ 2 + e.2 ^ 2) = 0 := by
      linear_combination e.1 * hE1 + e.2 * hE2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right he)
  have hD := eq_zero_of_kinMul_eq_zero' (D := ax + β • (ay - ax) - as) he (by
    simp only [kinMul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.mk_eq_zero]
    constructor
    · linear_combination hZ1 - (ax.1 * e.1 - ax.2 * e.2) * hab
    · linear_combination hZ2 - (ax.1 * e.2 + ax.2 * e.1) * hab)
  exact (sub_eq_zero.mp hD).symm

omit [DecidableEq F] in
private lemma kin_case_start' {α β : F} {a as ex ey es : F × F} (hes : planarNormSq es ≠ 0)
    (hE : α • ex + β • ey = es) (hZ : α • kinMul a ex + β • kinMul a ey = kinMul as es) :
    as = a := by
  subst hE
  have hD := eq_zero_of_kinMul_eq_zero' (D := as - a) hes (by
    have hZ1 := congrArg Prod.fst hZ
    have hZ2 := congrArg Prod.snd hZ
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      kinMul] at hZ1 hZ2
    simp only [kinMul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.mk_eq_zero]
    constructor
    · linear_combination -hZ1
    · linear_combination -hZ2)
  exact sub_eq_zero.mp hD

omit [DecidableEq F] in
private lemma kin_case_circle' {α β : F} {a ax ay ex ey es : F × F}
    (hE : α • ex + β • ey = es) (hZ : α • kinMul ax ex + β • kinMul ay ey = kinMul a es) :
    α • kinMul (ax - a) ex + β • kinMul (ay - a) ey = 0 := by
  subst hE
  have hZ1 := congrArg Prod.fst hZ
  have hZ2 := congrArg Prod.snd hZ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    kinMul] at hZ1 hZ2
  refine Prod.ext ?_ ?_ <;>
    simp only [kinMul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  · linear_combination hZ1
  · linear_combination hZ2

omit [DecidableEq F] in
private lemma cross_eq_zero_of_smul_add_smul' {α β : F} {X Y : F × F}
    (h : α • X + β • Y = 0) (hαβ : α ≠ 0 ∨ β ≠ 0) : X.1 * Y.2 - X.2 * Y.1 = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  rcases hαβ with hα | hβ
  · have : α * (X.1 * Y.2 - X.2 * Y.1) = 0 := by linear_combination Y.2 * h1 - Y.1 * h2
    exact (mul_eq_zero.mp this).resolve_left hα
  · have : β * (X.1 * Y.2 - X.2 * Y.1) = 0 := by linear_combination -X.2 * h1 + X.1 * h2
    exact (mul_eq_zero.mp this).resolve_left hβ

omit [DecidableEq F] in
private lemma det_eq_zero_of_smul_add_smul' {α β α' β' : F} {X Y : F × F}
    (h : α • X + β • Y = 0) (h' : α' • X + β' • Y = 0) (hXY : X ≠ 0 ∨ Y ≠ 0) :
    α * β' - α' * β = 0 := by
  have c1 := congrArg Prod.fst h
  have c2 := congrArg Prod.snd h
  have c1' := congrArg Prod.fst h'
  have c2' := congrArg Prod.snd h'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at c1 c2 c1' c2'
  have hX : (α * β' - α' * β) • X = 0 := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    · linear_combination β' * c1 - β * c1'
    · linear_combination β' * c2 - β * c2'
  have hY : (α * β' - α' * β) • Y = 0 := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    · linear_combination α * c1' - α' * c1
    · linear_combination α * c2' - α' * c2
  rcases hXY with hX0 | hY0
  · exact (smul_eq_zero.mp hX).resolve_right hX0
  · exact (smul_eq_zero.mp hY).resolve_right hY0

omit [DecidableEq F] in
private lemma cross_eq_zero_of_planarDot_eq_zero' {W u v : F × F} (hW : W ≠ 0)
    (hu : planarDot u W = 0) (hv : planarDot v W = 0) : u.1 * v.2 - u.2 * v.1 = 0 := by
  rw [planarDot_def] at hu hv
  by_cases h1 : W.1 = 0
  · have h2 : W.2 ≠ 0 := fun h ↦ hW (Prod.ext h1 h)
    have : (u.1 * v.2 - u.2 * v.1) * W.2 = 0 := by linear_combination u.1 * hv - v.1 * hu
    exact (mul_eq_zero.mp this).resolve_right h2
  · have : (u.1 * v.2 - u.2 * v.1) * W.1 = 0 := by linear_combination v.2 * hu - u.2 * hv
    exact (mul_eq_zero.mp this).resolve_right h1

private lemma mem_lineThrough_of_cross_eq_zero {p q x : F × F} (hpq : p ≠ q)
    (hcr : (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1) = 0) :
    (lineThrough p q).mem x := by
  rw [lineThrough_def]
  split_ifs with h1
  · rw [AffineLine.mem_vertical]
    have h2 : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (Prod.ext h1.symm h.symm)
    have : (q.2 - p.2) * (x.1 - p.1) = 0 := by
      rw [h1, sub_self, zero_mul, zero_sub, neg_eq_zero] at hcr; exact hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  · rw [AffineLine.mem_nonVertical]
    have hdx : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp [hdx]
    linear_combination hcr

private lemma cross_eq_zero_of_mem_lineThrough {p q x : F × F} (hx : (lineThrough p q).mem x) :
    (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1) = 0 := by
  rw [lineThrough_def] at hx
  split_ifs at hx with h1
  · rw [AffineLine.mem_vertical] at hx
    rw [h1, hx]; ring
  · rw [AffineLine.mem_nonVertical] at hx
    have hdx : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h1
    have hmul : (q.1 - p.1) * (x.2 - p.2) = (q.2 - p.2) * (x.1 - p.1) := by
      have h' : x.2 - p.2 = (q.2 - p.2) / (q.1 - p.1) * (x.1 - p.1) := by linear_combination hx
      field_simp [hdx] at h'
      linear_combination h'
    linear_combination hmul

private lemma direction_perpendicularBisector_eq_perp_lineThrough {a b p q : F × F}
    (hab : a ≠ b) (hpq : p ≠ q)
    (hpar : (q.1 - p.1) * (b.2 - a.2) - (q.2 - p.2) * (b.1 - a.1) = 0) :
    (perpendicularBisector a b).direction = (lineThrough p q).direction.perp := by
  rw [perpendicularBisector_def, lineThrough_def]
  by_cases hdy : b.2 = a.2
  · have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (Prod.ext h.symm hdy.symm)
    have hqy : q.2 = p.2 := by
      have : (q.2 - p.2) * (b.1 - a.1) = 0 := by
        rw [hdy, sub_self, mul_zero, zero_sub, neg_eq_zero] at hpar; exact hpar
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdx)
    have hqx : q.1 ≠ p.1 := fun h ↦ hpq (Prod.ext h.symm hqy.symm)
    simp only [hdy, ↓reduceIte, hqx, AffineLine.direction_vertical,
      AffineLine.direction_nonVertical, Direction.perp]
    have hzero : (q.2 - p.2) / (q.1 - p.1) = 0 := by rw [hqy, sub_self, zero_div]
    simp [hzero]
  · have hdy' : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hdy
    by_cases hqx : q.1 = p.1
    · have hqy : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (Prod.ext hqx.symm h.symm)
      have hbx : b.1 = a.1 := by
        have : (q.2 - p.2) * (b.1 - a.1) = 0 := by
          rw [hqx, sub_self, zero_mul, zero_sub, neg_eq_zero] at hpar; exact hpar
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hqy)
      simp only [hdy, ↓reduceIte, hqx, AffineLine.direction_nonVertical,
        AffineLine.direction_vertical, Direction.perp_vertical, Direction.slope.injEq]
      rw [hbx, sub_self, neg_zero, zero_div]
    · have hqx' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hqx
      have hqy : q.2 - p.2 ≠ 0 := by
        intro h0
        have : (q.1 - p.1) * (b.2 - a.2) = 0 := by
          rw [h0, zero_mul, sub_zero] at hpar; exact hpar
        exact mul_ne_zero hqx' hdy' this
      have hmne : (q.2 - p.2) / (q.1 - p.1) ≠ 0 := div_ne_zero hqy hqx'
      simp only [hdy, ↓reduceIte, hqx, AffineLine.direction_nonVertical, Direction.perp, hmne,
        Direction.slope.injEq]
      field_simp [hdy', hqx', hqy]
      linear_combination hpar

end AlgebraicIdentities

/-! ### Main kinematic annulus theorem -/

section AnnulusTheorem

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Kinematic Annulus Theorem.**
Given a biclique `S' ×ˢ T'` of segments of `A` of squared length `planarNormSq u₀ ≠ 0` with
`#S' ≥ 2`, `#T' ≥ 2`, and `kinPoint u₀ s ⬝ᵥ kinPlane u₀ t = 0` for all `s ∈ S'`, `t ∈ T'`:
for any `s = (a, c) ∈ S'` and `t = (b, d) ∈ T'` forming a non-isotropic bisector quadruple with
`planarNormSq (a - b) ≠ 0`, `planarNormSq (c - d) ≠ 0`, `perpendicularBisector a b =
perpendicularBisector c d`, and `planarNormSq (a - d) ≠ 0`, either:
1. `(a, b)` and `(c, d)` lie on parallel lines `γ₁, γ₂` orthogonal to `perpendicularBisector a b`,
   each holding at least `#S'` points of `A`; or
2. `(a, b)` and `(c, d)` lie on two concentric circles `C(g, ρ₁), C(g, ρ₂)` centered at some
   `g ∈ perpendicularBisector a b`, with `ρ₁ ≠ 0 ∨ ρ₂ ≠ 0`, and each holding at least `#S'` points
   of `A`. -/
theorem annulus_of_biclique_kinPoint (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    {A : Finset (F × F)} {S' T' : Finset ((F × F) × (F × F))}
    (hS' : ∀ s ∈ S', s.1 ∈ A ∧ s.2 ∈ A ∧ planarNormSq (s.2 - s.1) = planarNormSq u₀)
    (hT' : ∀ t ∈ T', t.1 ∈ A ∧ t.2 ∈ A ∧ planarNormSq (t.2 - t.1) = planarNormSq u₀)
    (h2S : 2 ≤ S'.card) (h2T : 2 ≤ T'.card)
    (horth : ∀ s ∈ S', ∀ t ∈ T', kinPoint u₀ s ⬝ᵥ kinPlane u₀ t = 0)
    {s t : (F × F) × (F × F)} (hs : s ∈ S') (ht : t ∈ T')
    (hab : planarNormSq (s.1 - t.1) ≠ 0) (hcd : planarNormSq (s.2 - t.2) ≠ 0)
    (hbis : perpendicularBisector s.1 t.1 = perpendicularBisector s.2 t.2)
    (had : planarNormSq (s.1 - t.2) ≠ 0) :
    (∃ γ₁ γ₂ : AffineLine F,
      γ₁.direction = γ₂.direction ∧
      (perpendicularBisector s.1 t.1).direction = γ₁.direction.perp ∧
      S'.card ≤ (A.filter fun x ↦ γ₁.mem x).card ∧
      S'.card ≤ (A.filter fun x ↦ γ₂.mem x).card ∧
      γ₁.mem s.1 ∧ γ₁.mem t.1 ∧ γ₂.mem s.2 ∧ γ₂.mem t.2) ∨
    (∃ (g : F × F) (ρ₁ ρ₂ : F),
      (perpendicularBisector s.1 t.1).mem g ∧
      (ρ₁ ≠ 0 ∨ ρ₂ ≠ 0) ∧
      S'.card ≤ (A.filter fun x ↦ planarNormSq (x - g) = ρ₁).card ∧
      S'.card ≤ (A.filter fun x ↦ planarNormSq (x - g) = ρ₂).card ∧
      planarNormSq (s.1 - g) = ρ₁ ∧ planarNormSq (t.1 - g) = ρ₁ ∧
      planarNormSq (s.2 - g) = ρ₂ ∧ planarNormSq (t.2 - g) = ρ₂) := by
  classical
  -- First extract collinearity of `P' := S'.image (kinPointP h2 hr)` from the two distinct planes
  -- `t₁, t₂ ∈ T'`.
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := one_lt_card.mp (by omega : 1 < T'.card)
  obtain ⟨sX, hsX, sY, hsY, hsXY⟩ := one_lt_card.mp (by omega : 1 < S'.card)
  have hlenS : ∀ x ∈ S', planarNormSq (kinConj (x.2 - x.1)) = planarNormSq u₀ := fun x hx ↦ by
    rw [planarNormSq_kinConj]; exact (hS' x hx).2.2
  have hNeS : ∀ x ∈ S', planarNormSq (kinEta u₀ (kinConj (x.2 - x.1))) ≠ 0 := fun x hx ↦
    planarNormSq_kinEta_ne_zero h2 hr (hlenS x hx)
  have hNeT : planarNormSq (kinEta u₀ (t.2 - t.1)) ≠ 0 :=
    planarNormSq_kinEta_ne_zero h2 hr (hT' t ht).2.2
  have hft0 : kinEta u₀ (t.2 - t.1) ≠ 0 := kinEta_ne_zero h2 hr (t.2 - t.1)
  have hpXY : kinPointP h2 hr sX ≠ kinPointP h2 hr sY := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
    rw [Units.smul_def] at hc
    exact hsXY (eq_of_smul_kinPoint_eq h2 hr (hS' sX hsX).2.2 (hS' sY hsY).2.2 hc)
  have hq12 : kinPlaneP h2 hr t₁ ≠ kinPlaneP h2 hr t₂ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
    rw [Units.smul_def] at hc
    exact ht12 (eq_of_smul_kinPlane_eq h2 hr (hT' t₁ ht₁).2.2 (hT' t₂ ht₂).2.2 hc)
  -- `P' = S'.image (kinPointP h2 hr)` is collinear because every vector in it is orthogonal to two
  -- linearly independent plane vectors `kinPlane u₀ t₁` and `kinPlane u₀ t₂`.
  have hcol :
      Projectivization.IsCollinear ((S'.image (kinPointP h2 hr) : Set (ℙ F (Fin 4 → F)))) := by
    let φ : (Fin 4 → F) →ₗ[F] (F × F) :=
      LinearMap.prod
        { toFun := fun v ↦ dotProduct v (kinPlane u₀ t₁)
          map_add' := fun u v ↦ add_dotProduct u v _
          map_smul' := fun c v ↦ by simp [smul_dotProduct] }
        { toFun := fun v ↦ dotProduct v (kinPlane u₀ t₂)
          map_add' := fun u v ↦ add_dotProduct u v _
          map_smul' := fun c v ↦ by simp [smul_dotProduct] }
    have hli : LinearIndependent F ![kinPlane u₀ t₁, kinPlane u₀ t₂] := by
      rwa [← Projectivization.independent_mk_iff_LinearIndependent,
        Projectivization.independent_pair_iff_ne]
    refine ⟨(LinearMap.ker φ).projectivization, inferInstance, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      have hsurj : Function.Surjective φ := by
        -- Linear independence of `kinPlane u₀ t₁, kinPlane u₀ t₂` gives a dual basis.
        let b0 : Fin 2 → Fin 4 → F := ![kinPlane u₀ t₁, kinPlane u₀ t₂]
        have hli0 : LinearIndependent F b0 := hli
        -- Extend `b0` to a linear map with right inverse via `exists_leftInverse_of_injective`.
        let T : (Fin 2 → F) →ₗ[F] (Fin 4 → F) := Fintype.linearCombination F b0
        have hTinj : Function.Injective T := fun x y hxy ↦ funext fun i ↦ by
          have h0 : ∑ j : Fin 2, (x j - y j) • b0 j = 0 := by
            simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
            simpa [T, Fintype.linearCombination_apply] using hxy
          exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli0 (x - y) h0 i)
        obtain ⟨L, hLT⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hTinj)
        let ML : Matrix (Fin 2) (Fin 4) F := LinearMap.toMatrix' L
        let MT : Matrix (Fin 4) (Fin 2) F := LinearMap.toMatrix' T
        have hprod : ML * MT = 1 := by rw [← LinearMap.toMatrix'_comp, hLT, LinearMap.toMatrix'_id]
        have hMT : ∀ j : Fin 4, ∀ k : Fin 2, MT j k = b0 k j := fun j k ↦ by
          simp [MT, T, LinearMap.toMatrix'_apply, Fintype.linearCombination_apply,
            Pi.single_apply, Finset.sum_apply, apply_ite (fun f : Fin 4 → F ↦ f j)]
        intro ⟨α, β⟩
        let u : Fin 2 → F := ![α, β]
        refine ⟨ML.transpose.mulVec u, ?_⟩
        have hdot : ∀ k : Fin 2, dotProduct (ML.transpose.mulVec u) (b0 k) = u k := fun k ↦ by
          have hcol_k : (fun j : Fin 4 ↦ MT j k) = b0 k := funext fun j ↦ hMT j k
          rw [← hcol_k, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose]
          have : dotProduct (ML.mulVec fun j ↦ MT j k) u =
              dotProduct (fun i ↦ (ML * MT) i k) u := rfl
          rw [this, hprod]
          simp [dotProduct, Matrix.one_apply]
        exact Prod.ext (hdot 0) (hdot 1)
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
        Module.finrank_self, Module.finrank_fin_fun] at hrk
      change Module.finrank F (LinearMap.ker φ) ≤ 2
      omega
    · intro x hx
      obtain ⟨s', hs', rfl⟩ := mem_image.mp (Finset.mem_coe.mp hx)
      simp only [SetLike.mem_coe]
      exact Prod.ext (horth s' hs' t₁ ht₁) (horth s' hs' t₂ ht₂)
  -- Express every `s' ∈ S'` as a linear combination of `sX` and `sY`.
  set eX := kinEta u₀ (kinConj (sX.2 - sX.1)) with heX
  set eY := kinEta u₀ (kinConj (sY.2 - sY.1)) with heY
  have hcomb : ∀ s' ∈ S', ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
      α • eX + β • eY = kinEta u₀ (kinConj (s'.2 - s'.1)) ∧
      α • kinMul sX.1 eX + β • kinMul sY.1 eY =
        kinMul s'.1 (kinEta u₀ (kinConj (s'.2 - s'.1))) := by
    intro s' hs'
    obtain ⟨α, β, hαβ⟩ := exists_smul_add_smul_of_isCollinear hcol (kinPoint_ne_zero h2 hr sX)
      (kinPoint_ne_zero h2 hr sY) (kinPoint_ne_zero h2 hr s')
      (Finset.mem_coe.mpr (mem_image_of_mem _ hsX))
      (Finset.mem_coe.mpr (mem_image_of_mem _ hsY))
      (Finset.mem_coe.mpr (mem_image_of_mem _ hs')) hpXY
    refine ⟨α, β, ?_, kinVec_relations' hαβ⟩
    by_contra h0; push Not at h0
    apply kinPoint_ne_zero h2 hr s'
    rw [← hαβ, h0.1, h0.2, zero_smul, zero_smul, add_zero]
  have hseg : ∀ x y : (F × F) × (F × F), x.1 = y.1 → x.2 - x.1 = y.2 - y.1 → x = y := by
    intro x y h1 hu
    refine Prod.ext h1 ?_
    have := congrArg (· + x.1) hu
    simp only [sub_add_cancel] at this
    rw [this, h1, sub_add_cancel]
  have hseg2 : ∀ x y : (F × F) × (F × F), x.2 = y.2 → x.2 - x.1 = y.2 - y.1 → x = y := by
    intro x y h2' hu
    refine Prod.ext ?_ h2'
    have h1 : x.1 = x.2 - (x.2 - x.1) := by abel
    have h2'' : y.1 = y.2 - (y.2 - y.1) := by abel
    rw [h1, h2'', hu, h2']
  have hdir : ∀ x ∈ S', ∀ y ∈ S',
      (kinEta u₀ (kinConj (x.2 - x.1))).1 * (kinEta u₀ (kinConj (y.2 - y.1))).2 -
        (kinEta u₀ (kinConj (x.2 - x.1))).2 * (kinEta u₀ (kinConj (y.2 - y.1))).1 = 0 →
      x.2 - x.1 = y.2 - y.1 := fun x hx y hy hc ↦
    kinConj_injective (eq_of_kinEta_cross_eq_zero h2 hr (hlenS x hx) (hlenS y hy) hc)
  have hab_ne : s.1 ≠ t.1 := fun h ↦ hab (by rw [h, sub_self, planarNormSq_zero])
  have hcd_ne : s.2 ≠ t.2 := fun h ↦ hcd (by rw [h, sub_self, planarNormSq_zero])
  -- Split into the 3 cases of `IsoscelesKinematic`.
  by_cases huXY : sX.2 - sX.1 = sY.2 - sY.1
  · -- CASE 1: Parallel lines.
    left
    have heXY : eY = eX := by rw [heX, heY, huXY]
    have hdirX : ∀ s' ∈ S', s'.2 - s'.1 = sX.2 - sX.1 := by
      intro s' hs'
      obtain ⟨α, β, -, hE, -⟩ := hcomb s' hs'
      refine hdir s' hs' sX hsX ?_
      rw [← hE, heXY]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have haXY_ne : sX.1 ≠ sY.1 := fun h ↦ hsXY (hseg sX sY h huXY)
    have hcXY_ne : sX.2 ≠ sY.2 := fun h ↦ hsXY (hseg2 sX sY h huXY)
    have hdiff_eq : sY.2 - sX.2 = sY.1 - sX.1 := by
      have : sX.2 - sX.1 = sY.2 - sY.1 := huXY
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub]
      · have := congrArg Prod.fst this; simp at this; linear_combination -this
      · have := congrArg Prod.snd this; simp at this; linear_combination -this
    let γ₁ : AffineLine F := lineThrough sX.1 sY.1
    let γ₂ : AffineLine F := lineThrough sX.2 sY.2
    have hγ₁_mem : ∀ s' ∈ S', γ₁.mem s'.1 := fun s' hs' ↦ by
      obtain ⟨α, β, -, hE, hZ⟩ := hcomb s' hs'
      have hes : kinEta u₀ (kinConj (s'.2 - s'.1)) = eX := by rw [heX, hdirX s' hs']
      rw [heXY, hes] at hE hZ
      have hpos := kin_case_line' (hNeS sX hsX) hE hZ
      refine mem_lineThrough_of_cross_eq_zero haXY_ne ?_
      rw [hpos]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hγ₂_mem : ∀ s' ∈ S', γ₂.mem s'.2 := fun s' hs' ↦ by
      obtain ⟨α, β, -, hE, hZ⟩ := hcomb s' hs'
      have hes : kinEta u₀ (kinConj (s'.2 - s'.1)) = eX := by rw [heX, hdirX s' hs']
      rw [heXY, hes] at hE hZ
      have hpos := kin_case_line' (hNeS sX hsX) hE hZ
      have hpos2 : s'.2 = sX.2 + β • (sY.2 - sX.2) := by
        have h1 := hdirX s' hs'
        rw [hdiff_eq]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]
        · have h1x := congrArg Prod.fst h1; have hpx := congrArg Prod.fst hpos
          simp at h1x hpx; linear_combination h1x + hpx
        · have h1y := congrArg Prod.snd h1; have hpy := congrArg Prod.snd hpos
          simp at h1y hpy; linear_combination h1y + hpy
      refine mem_lineThrough_of_cross_eq_zero hcXY_ne ?_
      rw [hpos2]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hdir_eq : γ₁.direction = γ₂.direction := by
      dsimp only [γ₁, γ₂]
      rw [lineThrough_def, lineThrough_def]
      have hdx : sY.2.1 - sX.2.1 = sY.1.1 - sX.1.1 := congrArg Prod.fst hdiff_eq
      have hdy : sY.2.2 - sX.2.2 = sY.1.2 - sX.1.2 := congrArg Prod.snd hdiff_eq
      by_cases h1 : sY.1.1 = sX.1.1
      · have h2' : sY.2.1 = sX.2.1 := by linear_combination hdx + h1
        simp [h1, h2']
      · have h2' : sY.2.1 ≠ sX.2.1 := fun h ↦ h1 (by linear_combination -hdx + h)
        simp [h1, h2', hdx, hdy]
    -- Show `t.1 - s.1` is parallel to `sY.1 - sX.1`.
    let W := kinMul (kinConj eX) (kinEta u₀ (t.2 - t.1))
    have hW0 : W ≠ 0 := fun h ↦ by
      have hNW : planarNormSq W = 0 := by rw [h, planarNormSq_zero]
      rw [planarNormSq_kinMul, planarNormSq_kinConj] at hNW
      exact mul_ne_zero (hNeS sX hsX) hNeT hNW
    have hdotX : planarDot (sX.1 - t.1) W = 0 := by
      have := horth sX hsX t ht; rw [kinPoint_dotProduct_kinPlane] at this; exact this
    have hdotY : planarDot (sY.1 - t.1) W = 0 := by
      have := horth sY hsY t ht; rw [kinPoint_dotProduct_kinPlane, ← heY, heXY] at this; exact this
    have hdotS : planarDot (s.1 - t.1) W = 0 := by
      have := horth s hs t ht
      rw [kinPoint_dotProduct_kinPlane, hdirX s hs] at this; exact this
    have hdotXY : planarDot (sY.1 - sX.1) W = 0 := by
      rw [show sY.1 - sX.1 = (sY.1 - t.1) - (sX.1 - t.1) by abel,
        planarDot_sub_left, hdotY, hdotX, sub_self]
    have hpar_ab : (sY.1.1 - sX.1.1) * (t.1.2 - s.1.2) -
        (sY.1.2 - sX.1.2) * (t.1.1 - s.1.1) = 0 := by
      have := cross_eq_zero_of_planarDot_eq_zero' hW0 hdotXY hdotS
      simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
      linear_combination -this
    have hγ₁_t : γ₁.mem t.1 := by
      have hs1 := hγ₁_mem s hs
      -- Both `s.1` and `t.1` have `s.1 - sX.1` and `t.1 - s.1` parallel to `sY.1 - sX.1`.
      refine mem_lineThrough_of_cross_eq_zero haXY_ne ?_
      have hcr_s : (sY.1.1 - sX.1.1) * (s.1.2 - sX.1.2) -
          (sY.1.2 - sX.1.2) * (s.1.1 - sX.1.1) = 0 :=
        cross_eq_zero_of_mem_lineThrough hs1
      linear_combination hcr_s + hpar_ab
    have hbis_dir : (perpendicularBisector s.1 t.1).direction = γ₁.direction.perp :=
      direction_perpendicularBisector_eq_perp_lineThrough hab_ne haXY_ne hpar_ab
    have hpar_cd : (sY.2.1 - sX.2.1) * (t.2.2 - s.2.2) -
        (sY.2.2 - sX.2.2) * (t.2.1 - s.2.1) = 0 := by
      -- Since `bis(s.1, t.1) = bis(s.2, t.2)`, `t.2 - s.2` is parallel to `t.1 - s.1`
      -- and hence to `sY.1 - sX.1`.
      have hbe := (perpendicularBisector_eq_iff h2 s.1 t.1 s.2 t.2).mp hbis
      have hdx : sY.2.1 - sX.2.1 = sY.1.1 - sX.1.1 := congrArg Prod.fst hdiff_eq
      have hdy : sY.2.2 - sX.2.2 = sY.1.2 - sX.1.2 := congrArg Prod.snd hdiff_eq
      rw [hdx, hdy]
      rcases hbe with ⟨h1, h2', -⟩ | ⟨h1, -, hslope, -⟩
      · have hbx : t.1.1 - s.1.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab_ne (Prod.ext h.symm h1.symm)
        have hsy : sY.1.2 - sX.1.2 = 0 := by
          rw [h1, sub_self, mul_zero, zero_sub, neg_eq_zero] at hpar_ab
          exact (mul_eq_zero.mp hpar_ab).resolve_right hbx
        rw [h2', sub_self, mul_zero, hsy, zero_mul, sub_self]
      · have hby : t.1.2 - s.1.2 ≠ 0 := sub_ne_zero.mpr h1
        have : (t.1.2 - s.1.2) *
            ((sY.1.1 - sX.1.1) * (t.2.2 - s.2.2) - (sY.1.2 - sX.1.2) * (t.2.1 - s.2.1)) = 0 := by
          linear_combination (t.2.2 - s.2.2) * hpar_ab + (sY.1.2 - sX.1.2) * hslope
        exact (mul_eq_zero.mp this).resolve_left hby
    have hγ₂_t : γ₂.mem t.2 := by
      refine mem_lineThrough_of_cross_eq_zero hcXY_ne ?_
      have hcr_s : (sY.2.1 - sX.2.1) * (s.2.2 - sX.2.2) -
          (sY.2.2 - sX.2.2) * (s.2.1 - sX.2.1) = 0 :=
        cross_eq_zero_of_mem_lineThrough (hγ₂_mem s hs)
      linear_combination hcr_s + hpar_cd
    refine ⟨γ₁, γ₂, hdir_eq, hbis_dir, ?_, ?_, hγ₁_mem s hs, hγ₁_t, hγ₂_mem s hs, hγ₂_t⟩
    · exact card_le_card_of_injOn Prod.fst
        (fun s' hs' ↦ mem_filter.mpr ⟨(hS' s' hs').1, hγ₁_mem s' hs'⟩)
        (fun x hx y hy h ↦ hseg x y h ((hdirX x hx).trans (hdirX y hy).symm))
    · exact card_le_card_of_injOn Prod.snd
        (fun s' hs' ↦ mem_filter.mpr ⟨(hS' s' hs').2.1, hγ₂_mem s' hs'⟩)
        (fun x hx y hy h ↦ hseg2 x y h ((hdirX x hx).trans (hdirX y hy).symm))
  · have hcr : eX.1 * eY.2 - eX.2 * eY.1 ≠ 0 := fun h ↦ huXY (hdir sX hsX sY hsY h)
    by_cases haXY : sX.1 = sY.1
    · -- CASE 2: Fixed start — impossible since it forces `s.1 = t.1`!
      exfalso
      have hs1 : s.1 = sX.1 := by
        obtain ⟨α, β, -, hE, hZ⟩ := hcomb s hs
        rw [← haXY] at hZ
        exact kin_case_start' (hNeS s hs) hE hZ
      have hdotX : planarDot (sX.1 - t.1) (kinMul (kinConj eX) (kinEta u₀ (t.2 - t.1))) = 0 := by
        have := horth sX hsX t ht; rw [kinPoint_dotProduct_kinPlane] at this; exact this
      have hdotY : planarDot (sX.1 - t.1) (kinMul (kinConj eY) (kinEta u₀ (t.2 - t.1))) = 0 := by
        have := horth sY hsY t ht
        rw [kinPoint_dotProduct_kinPlane, ← heY, ← haXY] at this; exact this
      rw [planarDot_kinMul_kinConj_left] at hdotX hdotY
      have hcr_xy : (kinMul (sX.1 - t.1) eX).1 * (kinMul (sX.1 - t.1) eY).2 -
          (kinMul (sX.1 - t.1) eX).2 * (kinMul (sX.1 - t.1) eY).1 = 0 :=
        cross_eq_zero_of_planarDot_eq_zero' hft0 hdotX hdotY
      have hident : (kinMul (sX.1 - t.1) eX).1 * (kinMul (sX.1 - t.1) eY).2 -
          (kinMul (sX.1 - t.1) eX).2 * (kinMul (sX.1 - t.1) eY).1 =
            planarNormSq (sX.1 - t.1) * (eX.1 * eY.2 - eX.2 * eY.1) := by
        simp only [kinMul, planarNormSq_def, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hident, ← hs1] at hcr_xy
      exact mul_ne_zero hab hcr hcr_xy
    · -- CASE 3: Concentric circles!
      right
      set κ : F := eX.1 * eY.2 - eX.2 * eY.1 with hκdef
      set β₀ : F × F := quadBeta sX.1 sY.1 eX eY with hβ₀def
      set γ₀ : F := quadGamma sX.1 sY.1 eX eY with hγ₀def
      set g : F × F := (-(2 * κ)⁻¹) • β₀ with hgdef
      set ρ₁ : F := planarNormSq g - γ₀ / κ with hρ₁def
      -- Starts lie on `C(g, ρ₁)`, and `s' ↦ s'.1` is injective on `S'`.
      have hrel1 : ∀ s' ∈ S', ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
          α • eX + β • eY = kinEta u₀ (kinConj (s'.2 - s'.1)) ∧
          α • kinMul (sX.1 - s'.1) eX + β • kinMul (sY.1 - s'.1) eY = 0 := by
        intro s' hs'
        obtain ⟨α, β, hαβ, hE, hZ⟩ := hcomb s' hs'
        exact ⟨α, β, hαβ, hE, kin_case_circle' hE hZ⟩
      have hc1_mem : ∀ s' ∈ S', planarNormSq (s'.1 - g) = ρ₁ := fun s' hs' ↦ by
        obtain ⟨α, β, hαβ, -, hZ⟩ := hrel1 s' hs'
        have hq := cross_eq_zero_of_smul_add_smul' hZ hαβ
        rw [kinMul_cross_eq_quadratic] at hq
        exact planarNormSq_sub_center_of_quadratic h2 hcr β₀ s'.1 hq
      -- `t.1` also lies on `C(g, ρ₁)`!
      have ht1_mem : planarNormSq (t.1 - g) = ρ₁ := by
        have hdotX : planarDot (kinMul (sX.1 - t.1) eX) (kinEta u₀ (t.2 - t.1)) = 0 := by
          have := horth sX hsX t ht
          rw [kinPoint_dotProduct_kinPlane, planarDot_kinMul_kinConj_left] at this; exact this
        have hdotY : planarDot (kinMul (sY.1 - t.1) eY) (kinEta u₀ (t.2 - t.1)) = 0 := by
          have := horth sY hsY t ht
          rw [kinPoint_dotProduct_kinPlane, planarDot_kinMul_kinConj_left] at this; exact this
        have hq := cross_eq_zero_of_planarDot_eq_zero' hft0 hdotX hdotY
        rw [kinMul_cross_eq_quadratic] at hq
        exact planarNormSq_sub_center_of_quadratic h2 hcr β₀ t.1 hq
      -- Hence `g ∈ perpendicularBisector s.1 t.1`.
      have hg_mem : (perpendicularBisector s.1 t.1).mem g := by
        rw [mem_perpendicularBisector_iff h2 hab_ne, planarNormSq_sub_comm g s.1,
          planarNormSq_sub_comm g t.1, hc1_mem s hs, ht1_mem]
      -- Now derive the exact linear combination for ends `s'.2 = s'.1 + (s'.2 - s'.1)`.
      have hcomb2 : ∀ s' ∈ S', ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
          α • eX + β • eY = kinEta u₀ (kinConj (s'.2 - s'.1)) ∧
          α • kinMul sX.2 eX + β • kinMul sY.2 eY =
            kinMul s'.2 (kinEta u₀ (kinConj (s'.2 - s'.1))) := by
        intro s' hs'
        obtain ⟨α, β, hαβ, hE, hZ⟩ := hcomb s' hs'
        refine ⟨α, β, hαβ, hE, ?_⟩
        have hadd : ∀ x ∈ S', kinMul x.2 (kinEta u₀ (kinConj (x.2 - x.1))) =
            kinMul x.1 (kinEta u₀ (kinConj (x.2 - x.1))) +
              kinMul (kinConj u₀) (kinConj (kinEta u₀ (kinConj (x.2 - x.1)))) := fun x hx ↦ by
          have hu := kinMul_self_kinEta (hS' x hx).2.2
          rw [← hu]
          ext <;>
            simp only [kinMul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
        rw [hadd sX hsX, hadd sY hsY, hadd s' hs', smul_add, smul_add, add_add_add_comm, hZ]
        congr 1
        rw [← hE, ← heX, ← heY]
        ext <;> simp only [kinMul, kinConj, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] <;> ring
      -- Ends `s'.2` cannot all coincide (otherwise `g = s.2 ∈ bis(s.2, t.2)`, contradicting `hcd`).
      have hcXY : sX.2 ≠ sY.2 := by
        intro heq
        have hs2 : s.2 = sX.2 := by
          obtain ⟨α, β, -, hE, hZ⟩ := hcomb2 s hs
          rw [← heq] at hZ
          exact kin_case_start' (hNeS s hs) hE hZ
        have hβ2 : quadBeta sX.2 sY.2 eX eY = β₀ := by
          have := quadBeta_add_eq_of_kinMul (x := sX.1) (y := sY.1)
            (kinMul_self_kinEta (hS' sX hsX).2.2) (kinMul_self_kinEta (hS' sY hsY).2.2)
          simpa [add_sub_cancel, β₀] using this
        have hβ_eq : quadBeta sX.2 sX.2 eX eY = (-2 * κ) • sX.2 := by
          ext <;> simp only [quadBeta, hκdef, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hg_eq : g = s.2 := by
          rw [hs2, hgdef, ← hβ2, ← heq, hβ_eq, smul_smul]
          have h2κ : 2 * κ ≠ 0 := mul_ne_zero h2 hcr
          have h1 : -(2 * κ)⁻¹ * (-2 * κ) = 1 := by field_simp [h2κ]
          rw [h1, one_smul]
        have hg_bis2 : (perpendicularBisector s.2 t.2).mem s.2 := by
          have hg2 : (perpendicularBisector s.2 t.2).mem g := hbis ▸ hg_mem
          rwa [hg_eq] at hg2
        rw [mem_perpendicularBisector_iff h2 hcd_ne, sub_self, planarNormSq_zero] at hg_bis2
        exact hcd hg_bis2.symm
      -- Ends lie on the concentric circle `C(g, ρ₂)` with the EXACT same center `g`!
      have hβ2 : quadBeta sX.2 sY.2 eX eY = β₀ := by
        have := quadBeta_add_eq_of_kinMul (x := sX.1) (y := sY.1)
          (kinMul_self_kinEta (hS' sX hsX).2.2) (kinMul_self_kinEta (hS' sY hsY).2.2)
        simpa [add_sub_cancel, β₀] using this
      set γ₂ : F := quadGamma sX.2 sY.2 eX eY with hγ₂def
      set ρ₂ : F := planarNormSq g - γ₂ / κ with hρ₂def
      have hrel2 : ∀ s' ∈ S', ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
          α • eX + β • eY = kinEta u₀ (kinConj (s'.2 - s'.1)) ∧
          α • kinMul (sX.2 - s'.2) eX + β • kinMul (sY.2 - s'.2) eY = 0 := by
        intro s' hs'
        obtain ⟨α, β, hαβ, hE, hZ⟩ := hcomb2 s' hs'
        exact ⟨α, β, hαβ, hE, kin_case_circle' hE hZ⟩
      have hc2_mem : ∀ s' ∈ S', planarNormSq (s'.2 - g) = ρ₂ := fun s' hs' ↦ by
        obtain ⟨α, β, hαβ, -, hZ⟩ := hrel2 s' hs'
        have hq := cross_eq_zero_of_smul_add_smul' hZ hαβ
        rw [kinMul_cross_eq_quadratic, hβ2] at hq
        exact planarNormSq_sub_center_of_quadratic h2 hcr β₀ s'.2 hq
      -- `t.2` also lies on `C(g, ρ₂)` because `g ∈ perpendicularBisector s.2 t.2`!
      have ht2_mem : planarNormSq (t.2 - g) = ρ₂ := by
        have hg2 : (perpendicularBisector s.2 t.2).mem g := hbis ▸ hg_mem
        rw [mem_perpendicularBisector_iff h2 hcd_ne, planarNormSq_sub_comm g s.2,
          planarNormSq_sub_comm g t.2] at hg2
        rw [← hg2, hc2_mem s hs]
      -- At least one of `ρ₁, ρ₂` is nonzero (otherwise `planarNormSq (s.2 - t.2) = 0`,
      -- contradicting `hcd`)!
      have hρ_ne : ρ₁ ≠ 0 ∨ ρ₂ ≠ 0 := by
        by_contra h0; push Not at h0
        have hcs : planarNormSq (s.1 - s.2) ≠ 0 := by
          rw [planarNormSq_sub_comm, (hS' s hs).2.2]; exact hr
        have hzero := planarNormSq_sub_eq_zero_of_three_isotropic
          (x := s.1 - g) (z := s.2 - g) (w := t.2 - g)
          (by rw [hc1_mem s hs, h0.1])
          (by rw [hc2_mem s hs, h0.2])
          (by rw [ht2_mem, h0.2])
          (by simpa [sub_sub_sub_cancel_right] using hcs)
          (by simpa [sub_sub_sub_cancel_right] using had)
        exact hcd (by simpa [sub_sub_sub_cancel_right] using hzero)
      -- Injectivity of `Prod.fst` and `Prod.snd` on `S'`.
      have hinj1 : ∀ x ∈ S', ∀ y ∈ S', x.1 = y.1 → x = y := fun x hx y hy h ↦ by
        refine hseg x y h ?_
        obtain ⟨α, β, -, hE, hZ⟩ := hrel1 x hx
        obtain ⟨α', β', -, hE', hZ'⟩ := hrel1 y hy
        rw [← h] at hZ'
        have hXY0 : kinMul (sX.1 - x.1) eX ≠ 0 ∨ kinMul (sY.1 - x.1) eY ≠ 0 := by
          by_contra h0; push Not at h0; apply haXY
          have h1 := sub_eq_zero.mp (eq_zero_of_kinMul_eq_zero' (hNeS sX hsX) h0.1)
          have h2' := sub_eq_zero.mp (eq_zero_of_kinMul_eq_zero' (hNeS sY hsY) h0.2)
          rw [h1, h2']
        have hdet := det_eq_zero_of_smul_add_smul' hZ hZ' hXY0
        refine hdir x hx y hy ?_
        rw [← hE, ← hE']
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination (eX.1 * eY.2 - eX.2 * eY.1) * hdet
      have hinj2 : ∀ x ∈ S', ∀ y ∈ S', x.2 = y.2 → x = y := fun x hx y hy h ↦ by
        refine hseg2 x y h ?_
        obtain ⟨α, β, -, hE, hZ⟩ := hrel2 x hx
        obtain ⟨α', β', -, hE', hZ'⟩ := hrel2 y hy
        rw [← h] at hZ'
        have hXY0 : kinMul (sX.2 - x.2) eX ≠ 0 ∨ kinMul (sY.2 - x.2) eY ≠ 0 := by
          by_contra h0; push Not at h0; apply hcXY
          have h1 := sub_eq_zero.mp (eq_zero_of_kinMul_eq_zero' (hNeS sX hsX) h0.1)
          have h2' := sub_eq_zero.mp (eq_zero_of_kinMul_eq_zero' (hNeS sY hsY) h0.2)
          rw [h1, h2']
        have hdet := det_eq_zero_of_smul_add_smul' hZ hZ' hXY0
        refine hdir x hx y hy ?_
        rw [← hE, ← hE']
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination (eX.1 * eY.2 - eX.2 * eY.1) * hdet
      refine ⟨g, ρ₁, ρ₂, hg_mem, hρ_ne, ?_, ?_, hc1_mem s hs, ht1_mem, hc2_mem s hs, ht2_mem⟩
      · exact card_le_card_of_injOn Prod.fst
          (fun s' hs' ↦ mem_filter.mpr ⟨(hS' s' hs').1, hc1_mem s' hs'⟩) hinj1
      · exact card_le_card_of_injOn Prod.snd
          (fun s' hs' ↦ mem_filter.mpr ⟨(hS' s' hs').2.1, hc2_mem s' hs'⟩) hinj2

end AnnulusTheorem

end PlanarDistance
