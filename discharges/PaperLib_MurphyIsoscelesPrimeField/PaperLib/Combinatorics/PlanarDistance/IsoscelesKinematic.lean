module

public import PaperLib.Combinatorics.PlanarDistance.IsoscelesPruning
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# A Kinematic Map for Segments of Fixed Quadratic Length

Over a field `F` with `(2 : F) ≠ 0`, fix `u₀ : F × F` with `planarNormSq u₀ ≠ 0`. Segments
`(a, c)` with `planarNormSq (c - a) = planarNormSq u₀` map to points of `ℙ F (Fin 4 → F)` and
segments `(b, d)` of the same length map to planes, so that the perpendicular bisector of `a b`
equals that of `c d` only if the point of `(a, c)` lies on the plane of `(b, d)`. The map is
injective, and a projective line meets the image of segments of a set `A` in at most `k + 1`
points when every line and circle holds at most `k` points of `A`.

This is the kinematic (Blaschke–Grünwald) step behind Proposition 12 of
Murphy–Petridis–Pham–Rudnev–Stevens, *On the pinned distances problem in positive
characteristic*, J. Lond. Math. Soc. **105** (2022), 469–499 (arXiv 2003.00510), written with
the complex-number arithmetic `kinMul` on `F × F` so that it holds over any field (no square root
of `-1` is needed, and isotropic directions cause no trouble).

## Main declarations

- `PlanarDistance.kinPoint`, `PlanarDistance.kinPlane`: the two charts.
- `PlanarDistance.kin_incidence`: reflection hypotheses force incidence.
- `PlanarDistance.reflection_of_perpendicularBisector_eq`: equal non-isotropic bisectors give the
  reflection hypotheses.
- `PlanarDistance.eq_of_smul_kinPoint_eq`, `PlanarDistance.eq_of_smul_kinPlane_eq`: injectivity.
- `PlanarDistance.card_le_of_isCollinear_kinPointP`: the collinearity bound.
-/

public section

namespace PlanarDistance

open Finset

section Defs

variable {F : Type*} [Field F]

/-- Multiplication on `F × F` read as `F[i]` with `i ^ 2 = -1`. -/
@[expose] def kinMul (x y : F × F) : F × F := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Conjugation on `F × F` read as `F[i]`. -/
@[expose] def kinConj (x : F × F) : F × F := (x.1, -x.2)

variable [DecidableEq F]

/-- The rotation part of the kinematic map, relative to a reference vector `u₀`: the "half-angle"
`conj u₀ * (u₀ + v)`, or `2 i |u₀|²` in the one direction `v = -u₀` where that vanishes. -/
@[expose] def kinEta (u₀ v : F × F) : F × F :=
  if u₀ + v = 0 then (0, 2 * planarNormSq u₀) else kinMul (kinConj u₀) (u₀ + v)

/-- The point-side vector `(conj (a * e), e)` attached to a start `a` and a rotation `e`. -/
@[expose] def kinVec (a e : F × F) : Fin 4 → F :=
  ![(kinMul (kinConj a) (kinConj e)).1, (kinMul (kinConj a) (kinConj e)).2, e.1, e.2]

/-- The plane-side vector attached to a start `b` and a rotation `e`. -/
def kinVec' (b e : F × F) : Fin 4 → F :=
  ![e.1, -e.2, -(kinMul b (kinConj e)).1, (kinMul b (kinConj e)).2]

/-- The point-side kinematic vector of the segment `s = (a, c)`. -/
@[expose] def kinPoint (u₀ : F × F) (s : (F × F) × (F × F)) : Fin 4 → F :=
  kinVec s.1 (kinEta u₀ (kinConj (s.2 - s.1)))

/-- The plane-side kinematic vector of the segment `s = (b, d)`. -/
def kinPlane (u₀ : F × F) (s : (F × F) × (F × F)) : Fin 4 → F :=
  kinVec' s.1 (kinEta u₀ (s.2 - s.1))

end Defs

section Incidence

variable {F : Type*} [Field F] [DecidableEq F]

theorem kinPoint_dotProduct_kinPlane (u₀ : F × F) (s t : (F × F) × (F × F)) :
    kinPoint u₀ s ⬝ᵥ kinPlane u₀ t =
      planarDot (s.1 - t.1)
        (kinMul (kinConj (kinEta u₀ (kinConj (s.2 - s.1)))) (kinEta u₀ (t.2 - t.1))) := by
  simp only [kinPoint, kinPlane]
  generalize kinEta u₀ (kinConj (s.2 - s.1)) = e
  generalize kinEta u₀ (t.2 - t.1) = e'
  simp only [kinVec, kinVec', dotProduct, Fin.sum_univ_four, kinMul, kinConj, planarDot_def,
    Prod.fst_sub, Prod.snd_sub]
  simp
  ring

/-- **Reflection incidences vanish.** If `(b, d)` is the image of `(a, c)` under the reflection
that maps `a` to `b`, in the algebraic form `h₁`, `h₂`, and `c - a` has the quadratic length of
`u₀`, then the kinematic point of `(a, c)` and the kinematic plane of `(b, d)` are orthogonal. -/
theorem kin_incidence {u₀ a b c d : F × F}
    (hu : planarNormSq (c - a) = planarNormSq u₀)
    (h₁ : (b.1 - a.1) * ((d.2 - b.2) - (c.2 - a.2)) - (b.2 - a.2) * ((d.1 - b.1) - (c.1 - a.1)) = 0)
    (h₂ : planarDot (b - a) ((c - a) + (d - b)) = 0) :
    planarDot (a - b)
      (kinMul (kinConj (kinEta u₀ (kinConj (c - a)))) (kinEta u₀ (d - b))) = 0 := by
  rw [planarNormSq_def, planarNormSq_def] at hu
  rw [planarDot_def] at h₂
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hu h₂
  have hu' : (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 - (u₀.1 ^ 2 + u₀.2 ^ 2) = 0 := by
    linear_combination hu
  unfold kinEta
  split_ifs with hA hB hB
  · have e1 : u₀.1 + (c.1 - a.1) = 0 := by simpa [kinConj] using congrArg Prod.fst hA
    have e2 : u₀.2 - (c.2 - a.2) = 0 := by
      have := congrArg Prod.snd hA; simp [kinConj] at this; linear_combination this
    have f1 : u₀.1 + (d.1 - b.1) = 0 := by simpa using congrArg Prod.fst hB
    have f2 : u₀.2 + (d.2 - b.2) = 0 := by simpa using congrArg Prod.snd hB
    simp only [kinMul, kinConj, planarDot_def, planarNormSq_def, Prod.fst_sub, Prod.snd_sub]
    linear_combination (2 * (u₀.1 ^ 2 + u₀.2 ^ 2) * u₀.1) * h₂ +
      (2 * (u₀.1 ^ 2 + u₀.2 ^ 2) * u₀.2) * h₁ +
      (-2*(u₀.1^2 + u₀.2^2)*((b.1-a.1)*u₀.1 + (b.2-a.2)*u₀.2)) * e1 +
      (-2*(u₀.1^2 + u₀.2^2)*(-a.1*u₀.2 + a.2*u₀.1 + b.1*u₀.2 - b.2*u₀.1)) * e2 +
      (-2*(u₀.1^2 + u₀.2^2)*((b.1-a.1)*u₀.1 - (b.2-a.2)*u₀.2)) * f1 +
      (-2*(u₀.1^2 + u₀.2^2)*((b.1-a.1)*u₀.2 + (b.2-a.2)*u₀.1)) * f2
  · have e1 : u₀.1 + (c.1 - a.1) = 0 := by simpa [kinConj] using congrArg Prod.fst hA
    have e2 : u₀.2 - (c.2 - a.2) = 0 := by
      have := congrArg Prod.snd hA; simp [kinConj] at this; linear_combination this
    simp only [kinMul, kinConj, planarDot_def, planarNormSq_def, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    linear_combination (-2*u₀.1*(u₀.1^2 + u₀.2^2)) * h₁ + (2*u₀.2*(u₀.1^2 + u₀.2^2)) * h₂ +
      (2*(u₀.1^2 + u₀.2^2)*(-(b.1-a.1)*u₀.2 + (b.2-a.2)*u₀.1)) * e1 +
      (2*(u₀.1^2 + u₀.2^2)*((b.1-a.1)*u₀.1 + (b.2-a.2)*u₀.2)) * e2
  · have f1 : u₀.1 + (d.1 - b.1) = 0 := by simpa using congrArg Prod.fst hB
    have f2 : u₀.2 + (d.2 - b.2) = 0 := by simpa using congrArg Prod.snd hB
    simp only [kinMul, kinConj, planarDot_def, planarNormSq_def, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    linear_combination (-2*u₀.1*(u₀.1^2 + u₀.2^2)) * h₁ + (2*u₀.2*(u₀.1^2 + u₀.2^2)) * h₂ +
      (-2*(u₀.1^2 + u₀.2^2)*((b.1-a.1)*u₀.2 + (b.2-a.2)*u₀.1)) * f1 +
      (2*(u₀.1^2 + u₀.2^2)*((b.1-a.1)*u₀.1 - (b.2-a.2)*u₀.2)) * f2
  · simp only [kinMul, kinConj, planarDot_def, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    linear_combination (-(-(c.2-a.2) + u₀.2)*(u₀.1^2 + u₀.2^2)) * h₁ +
      (-((c.1-a.1) + u₀.1)*(u₀.1^2 + u₀.2^2)) * h₂ + ((b.1-a.1)*(u₀.1^2 + u₀.2^2)) * hu'

end Incidence

section Injective

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem planarNormSq_kinMul (x y : F × F) :
    planarNormSq (kinMul x y) = planarNormSq x * planarNormSq y := by
  simp only [planarNormSq_def, kinMul]; ring

omit [DecidableEq F] in
@[simp] theorem planarNormSq_kinConj (x : F × F) : planarNormSq (kinConj x) = planarNormSq x := by
  simp [planarNormSq_def, kinConj]

omit [DecidableEq F] in
theorem kinConj_injective : Function.Injective (kinConj : F × F → F × F) := by
  intro x y h
  simp only [kinConj, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.1 h.2

omit [DecidableEq F] in
/-- If `|v| = |u₀| ≠ 0` and `u₀ + v ≠ 0`, then `u₀ + v` is not isotropic: an isotropic
`u₀ + v` would be orthogonal to `u₀`, hence zero. -/
theorem planarNormSq_add_ne_zero (h2 : (2 : F) ≠ 0) {u₀ v : F × F} (hr : planarNormSq u₀ ≠ 0)
    (hv : planarNormSq v = planarNormSq u₀) (hx : u₀ + v ≠ 0) : planarNormSq (u₀ + v) ≠ 0 := by
  intro h0
  apply hx
  set x := u₀ + v with hxdef
  have hvx : v = x - u₀ := by rw [hxdef]; abel
  rw [hvx, planarNormSq_sub, h0] at hv
  have hd : planarDot x u₀ = 0 := by
    have h2' : (2 : F) * planarDot x u₀ = 0 := by linear_combination -hv
    exact (mul_eq_zero.mp h2').resolve_left h2
  have hc : x.2 * u₀.1 - x.1 * u₀.2 = 0 := by
    have := planarDot_sq_add_cross_sq x u₀
    rw [h0, zero_mul, hd] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination this)
  rw [planarDot_def] at hd
  rw [planarNormSq_def] at hr
  refine Prod.ext ?_ ?_
  · have : (u₀.1 ^ 2 + u₀.2 ^ 2) * x.1 = 0 := by linear_combination u₀.1 * hd - u₀.2 * hc
    exact (mul_eq_zero.mp this).resolve_left hr
  · have : (u₀.1 ^ 2 + u₀.2 ^ 2) * x.2 = 0 := by linear_combination u₀.2 * hd + u₀.1 * hc
    exact (mul_eq_zero.mp this).resolve_left hr

omit [DecidableEq F] in
theorem kinMul_kinMul_kinConj (u x : F × F) :
    kinMul u (kinMul (kinConj u) x) = planarNormSq u • x := by
  ext <;> simp only [kinMul, kinConj, planarNormSq_def, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- `kinEta u₀ v` never vanishes when `|u₀|² ≠ 0`. -/
theorem kinEta_ne_zero (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0) (v : F × F) :
    kinEta u₀ v ≠ 0 := by
  unfold kinEta
  split_ifs with h
  · intro h0
    have := congrArg Prod.snd h0
    simp only [Prod.snd_zero] at this
    exact mul_ne_zero h2 hr this
  · intro h0
    apply h
    have := kinMul_kinMul_kinConj u₀ (u₀ + v)
    rw [h0] at this
    have hz : kinMul u₀ (0 : F × F) = 0 := by ext <;> simp [kinMul]
    rw [hz] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hr

/-- `kinEta u₀ v` is not isotropic when `|v|² = |u₀|² ≠ 0`. -/
theorem planarNormSq_kinEta_ne_zero (h2 : (2 : F) ≠ 0) {u₀ v : F × F}
    (hr : planarNormSq u₀ ≠ 0) (hv : planarNormSq v = planarNormSq u₀) :
    planarNormSq (kinEta u₀ v) ≠ 0 := by
  unfold kinEta
  split_ifs with h
  · rw [planarNormSq_apply]
    have : (0 : F) ^ 2 + (2 * planarNormSq u₀) ^ 2 = (2 * planarNormSq u₀) ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 (mul_ne_zero h2 hr)
  · rw [planarNormSq_kinMul, planarNormSq_kinConj]
    exact mul_ne_zero hr (planarNormSq_add_ne_zero h2 hr hv h)

omit [DecidableEq F] in
/-- On the circle `|v|² = |u₀|²`, the quantity `|u₀ + v|²` is twice `⟨u₀ + v, u₀⟩`. -/
private lemma planarNormSq_add_eq {u₀ v : F × F} (hv : planarNormSq v = planarNormSq u₀) :
    planarNormSq (u₀ + v) = 2 * planarDot (u₀ + v) u₀ := by
  rw [planarNormSq_def, planarNormSq_def] at hv
  rw [planarNormSq_def, planarDot_def]
  simp only [Prod.fst_add, Prod.snd_add]
  linear_combination hv

/-- **The direction of `kinEta` determines `v`.** On the circle `|v|² = |u₀|² ≠ 0`, if
`kinEta u₀ v` and `kinEta u₀ v'` are parallel then `v = v'`. -/
theorem eq_of_kinEta_cross_eq_zero (h2 : (2 : F) ≠ 0) {u₀ v v' : F × F}
    (hr : planarNormSq u₀ ≠ 0) (hv : planarNormSq v = planarNormSq u₀)
    (hv' : planarNormSq v' = planarNormSq u₀)
    (h : (kinEta u₀ v).1 * (kinEta u₀ v').2 - (kinEta u₀ v).2 * (kinEta u₀ v').1 = 0) :
    v = v' := by
  unfold kinEta at h
  split_ifs at h with hA hB hB
  · rw [eq_neg_of_add_eq_zero_right hA, eq_neg_of_add_eq_zero_right hB]
  · exfalso
    apply planarNormSq_add_ne_zero h2 hr hv' hB
    rw [planarNormSq_add_eq hv']
    simp only [kinMul, kinConj, zero_mul, zero_sub, neg_mul, neg_eq_zero] at h
    have h' : (2 * planarNormSq u₀) * planarDot (u₀ + v') u₀ = 0 := by
      rw [planarDot_def]; linear_combination h
    rw [(mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hr), mul_zero]
  · exfalso
    apply planarNormSq_add_ne_zero h2 hr hv hA
    rw [planarNormSq_add_eq hv]
    simp only [kinMul, kinConj, mul_zero, sub_zero] at h
    have h' : (2 * planarNormSq u₀) * planarDot (u₀ + v) u₀ = 0 := by
      rw [planarDot_def]; linear_combination h
    rw [(mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hr), mul_zero]
  · set x := u₀ + v with hx
    set y := u₀ + v' with hy
    have hNx : planarNormSq x ≠ 0 := planarNormSq_add_ne_zero h2 hr hv hA
    have hcr : x.1 * y.2 - x.2 * y.1 = 0 := by
      have e : (kinMul (kinConj u₀) x).1 * (kinMul (kinConj u₀) y).2 -
          (kinMul (kinConj u₀) x).2 * (kinMul (kinConj u₀) y).1 =
            planarNormSq u₀ * (x.1 * y.2 - x.2 * y.1) := by
        simp only [kinMul, kinConj, planarNormSq_def]; ring
      rw [e] at h
      exact (mul_eq_zero.mp h).resolve_left hr
    set c := planarDot x y / planarNormSq x with hc
    have hyx : y = c • x := by
      rw [planarNormSq_def] at hNx
      refine Prod.ext ?_ ?_
      · simp only [hc, Prod.smul_fst, smul_eq_mul, planarDot_def, planarNormSq_def]
        field_simp
        linear_combination (-x.2) * hcr
      · simp only [hc, Prod.smul_snd, smul_eq_mul, planarDot_def, planarNormSq_def]
        field_simp
        linear_combination x.1 * hcr
    have ex := planarNormSq_add_eq hv
    have ey := planarNormSq_add_eq hv'
    rw [← hx] at ex
    rw [← hy, hyx, planarNormSq_smul, planarDot_smul_left] at ey
    have hc1 : c * (c - 1) * planarNormSq x = 0 := by linear_combination ey - c * ex
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hNx) with h0 | h1
    · exact absurd (by rw [hyx, h0, zero_smul]) hB
    · have : c = 1 := by linear_combination h1
      have hxy : x = y := by rw [hyx, this, one_smul]
      rw [hx, hy] at hxy
      exact add_left_cancel hxy

omit [DecidableEq F] in
/-- Cancelling a non-isotropic factor `e` from `conj a * conj e`. -/
private lemma eq_of_kinMul_kinConj_eq {a a' e : F × F} (he : planarNormSq e ≠ 0)
    (h : kinMul (kinConj a) (kinConj e) = kinMul (kinConj a') (kinConj e)) : a = a' := by
  rw [planarNormSq_def] at he
  simp only [kinMul, kinConj, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  refine Prod.ext ?_ ?_
  · have : (a.1 - a'.1) * (e.1 ^ 2 + e.2 ^ 2) = 0 := by
      linear_combination e.1 * h₁ - e.2 * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right he)
  · have : (a.2 - a'.2) * (e.1 ^ 2 + e.2 ^ 2) = 0 := by
      linear_combination -e.2 * h₁ - e.1 * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right he)

theorem kinPoint_ne_zero (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    (s : (F × F) × (F × F)) : kinPoint u₀ s ≠ 0 := by
  intro h
  apply kinEta_ne_zero h2 hr (kinConj (s.2 - s.1))
  have h2' := congrFun h 2
  have h3' := congrFun h 3
  simp only [kinPoint, kinVec, Pi.zero_apply] at h2' h3'
  exact Prod.ext (by simpa using h2') (by simpa using h3')

theorem kinPlane_ne_zero (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    (s : (F × F) × (F × F)) : kinPlane u₀ s ≠ 0 := by
  intro h
  apply kinEta_ne_zero h2 hr (s.2 - s.1)
  have h0' := congrFun h 0
  have h1' := congrFun h 1
  simp only [kinPlane, kinVec', Pi.zero_apply] at h0' h1'
  exact Prod.ext (by simpa using h0') (by simpa using h1')

/-- The kinematic point determines the segment, up to scaling, on segments of length `|u₀|`. -/
theorem eq_of_smul_kinPoint_eq (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    {s t : (F × F) × (F × F)} (hs : planarNormSq (s.2 - s.1) = planarNormSq u₀)
    (ht : planarNormSq (t.2 - t.1) = planarNormSq u₀) {c : F}
    (h : c • kinPoint u₀ t = kinPoint u₀ s) : s = t := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2' := congrFun h 2
  have h3 := congrFun h 3
  simp only [kinPoint, kinVec, Pi.smul_apply, smul_eq_mul] at h0 h1 h2' h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2' h3
  set es := kinEta u₀ (kinConj (s.2 - s.1)) with hes
  set et := kinEta u₀ (kinConj (t.2 - t.1)) with het
  have hu : s.2 - s.1 = t.2 - t.1 := by
    apply kinConj_injective
    refine eq_of_kinEta_cross_eq_zero h2 hr (by rw [planarNormSq_kinConj, hs])
      (by rw [planarNormSq_kinConj, ht]) ?_
    rw [← hes, ← het, ← h2', ← h3]; ring
  have hee : es = et := by rw [hes, het, hu]
  have hNe : planarNormSq et ≠ 0 :=
    planarNormSq_kinEta_ne_zero h2 hr (by rw [planarNormSq_kinConj, ht])
  have hc : c = 1 := by
    rw [hee] at h2' h3
    rw [planarNormSq_def] at hNe
    have : (c - 1) * (et.1 ^ 2 + et.2 ^ 2) = 0 := by
      linear_combination et.1 * h2' + et.2 * h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hNe)
  subst hc
  rw [hee, one_mul] at h0 h1
  have ha : s.1 = t.1 :=
    eq_of_kinMul_kinConj_eq hNe (Prod.ext h0.symm h1.symm)
  refine Prod.ext ha ?_
  have := congrArg (· + s.1) hu
  simp only [sub_add_cancel] at this
  rw [this, ha, sub_add_cancel]

/-- The kinematic plane determines the segment, up to scaling, on segments of length `|u₀|`. -/
theorem eq_of_smul_kinPlane_eq (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    {s t : (F × F) × (F × F)} (hs : planarNormSq (s.2 - s.1) = planarNormSq u₀)
    (ht : planarNormSq (t.2 - t.1) = planarNormSq u₀) {c : F}
    (h : c • kinPlane u₀ t = kinPlane u₀ s) : s = t := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2' := congrFun h 2
  have h3 := congrFun h 3
  simp only [kinPlane, kinVec', Pi.smul_apply, smul_eq_mul] at h0 h1 h2' h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2' h3
  set es := kinEta u₀ (s.2 - s.1) with hes
  set et := kinEta u₀ (t.2 - t.1) with het
  have hu : s.2 - s.1 = t.2 - t.1 := by
    refine eq_of_kinEta_cross_eq_zero h2 hr hs ht ?_
    rw [← hes, ← het]
    linear_combination (-et.2) * h0 - et.1 * h1
  have hee : es = et := by rw [hes, het, hu]
  have hNe : planarNormSq et ≠ 0 := planarNormSq_kinEta_ne_zero h2 hr ht
  have hc : c = 1 := by
    rw [hee] at h0 h1
    rw [planarNormSq_def] at hNe
    have : (c - 1) * (et.1 ^ 2 + et.2 ^ 2) = 0 := by
      linear_combination et.1 * h0 - et.2 * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hNe)
  subst hc
  rw [hee] at h2' h3
  have ha : s.1 = t.1 := by
    rw [planarNormSq_def] at hNe
    simp only [kinMul, kinConj] at h2' h3
    refine Prod.ext ?_ ?_
    · have : (s.1.1 - t.1.1) * (et.1 ^ 2 + et.2 ^ 2) = 0 := by
        linear_combination et.1 * h2' + et.2 * h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hNe)
    · have : (s.1.2 - t.1.2) * (et.1 ^ 2 + et.2 ^ 2) = 0 := by
        linear_combination et.2 * h2' - et.1 * h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hNe)
  refine Prod.ext ha ?_
  have := congrArg (· + s.1) hu
  simp only [sub_add_cancel] at this
  rw [this, ha, sub_add_cancel]

end Injective

section Bisector

variable {F : Type*} [Field F] [DecidableEq F]

/-- Two non-isotropic pairs with the same perpendicular bisector are related by the reflection in
it, in the algebraic form used by `kin_incidence`. -/
theorem reflection_of_perpendicularBisector_eq (h2 : (2 : F) ≠ 0) {a b c d : F × F}
    (hab : planarNormSq (a - b) ≠ 0) (hcd : planarNormSq (c - d) ≠ 0)
    (hbis : perpendicularBisector a b = perpendicularBisector c d) :
    (b.1 - a.1) * ((d.2 - b.2) - (c.2 - a.2)) - (b.2 - a.2) * ((d.1 - b.1) - (c.1 - a.1)) = 0 ∧
      planarDot (b - a) ((c - a) + (d - b)) = 0 := by
  have hne : ∀ {x y : F × F}, planarNormSq (x - y) ≠ 0 → x ≠ y := fun h e ↦
    h (by rw [e, sub_self, planarNormSq_zero])
  set m : F × F := ((a.1 + b.1) / 2, (a.2 + b.2) / 2) with hmdef
  have hm1 : 2 * m.1 - a.1 - b.1 = 0 := by simp only [hmdef]; field_simp; ring
  have hm2 : 2 * m.2 - a.2 - b.2 = 0 := by simp only [hmdef]; field_simp; ring
  set m' : F × F := (m.1 - (b.2 - a.2), m.2 + (b.1 - a.1)) with hm'def
  have hm : (perpendicularBisector a b).mem m := by
    rw [mem_perpendicularBisector_iff h2 (hne hab)]
    simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub]
    linear_combination (b.1 - a.1) * hm1 + (b.2 - a.2) * hm2
  have hm' : (perpendicularBisector a b).mem m' := by
    rw [mem_perpendicularBisector_iff h2 (hne hab)]
    simp only [hm'def, planarNormSq_def, Prod.fst_sub, Prod.snd_sub]
    linear_combination (b.1 - a.1) * hm1 + (b.2 - a.2) * hm2
  rw [hbis, mem_perpendicularBisector_iff h2 (hne hcd)] at hm hm'
  simp only [hm'def, planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at hm hm'
  have h₁ : (b.1 - a.1) * ((d.2 - b.2) - (c.2 - a.2)) -
      (b.2 - a.2) * ((d.1 - b.1) - (c.1 - a.1)) = 0 := by
    have : 2 * ((b.1 - a.1) * ((d.2 - b.2) - (c.2 - a.2)) -
        (b.2 - a.2) * ((d.1 - b.1) - (c.1 - a.1))) = 0 := by
      linear_combination hm' - hm
    exact (mul_eq_zero.mp this).resolve_left h2
  refine ⟨h₁, ?_⟩
  have hδ : (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 ≠ 0 := by
    simpa [planarNormSq_def] using hcd
  have key : ((c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2) *
      ((b.1 - a.1) * ((c.1 - a.1) + (d.1 - b.1)) +
        (b.2 - a.2) * ((c.2 - a.2) + (d.2 - b.2))) = 0 := by
    linear_combination
      (-((d.1 - c.1) * (b.1 - a.1) + (d.2 - c.2) * (b.2 - a.2))) * hm +
      ((d.1 - c.1) * (b.1 - a.1) + (d.2 - c.2) * (b.2 - a.2)) * (d.1 - c.1) * hm1 +
      ((d.1 - c.1) * (b.1 - a.1) + (d.2 - c.2) * (b.2 - a.2)) * (d.2 - c.2) * hm2 -
      ((d.1 - c.1) * (-(a.2 + b.2 - c.2 - d.2)) - (d.2 - c.2) * (-(a.1 + b.1 - c.1 - d.1))) * h₁
  rw [planarDot_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  exact (mul_eq_zero.mp key).resolve_left hδ

end Bisector

section Collinear

open scoped LinearAlgebra.Projectivization

/-- Any point of a collinear set lies on the line through two distinct points of it. -/
theorem exists_smul_add_smul_of_isCollinear {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {S : Set (ℙ K V)} (hS : Projectivization.IsCollinear S) {x y z : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxS : Projectivization.mk K x hx ∈ S)
    (hyS : Projectivization.mk K y hy ∈ S) (hzS : Projectivization.mk K z hz ∈ S)
    (hxy : Projectivization.mk K x hx ≠ Projectivization.mk K y hy) :
    ∃ α β : K, α • x + β • y = z := by
  obtain ⟨M, hMf, hM2, hSM⟩ := hS
  have hind : LinearIndependent K ![x, y] := by
    rwa [← Projectivization.independent_pair_iff_ne,
      Projectivization.independent_mk_iff_LinearIndependent] at hxy
  have hxM : x ∈ M.submodule :=
    (Projectivization.Subspace.mem_submodule_iff M hx).mpr (hSM hxS)
  have hyM : y ∈ M.submodule :=
    (Projectivization.Subspace.mem_submodule_iff M hy).mpr (hSM hyS)
  have hzM : z ∈ M.submodule :=
    (Projectivization.Subspace.mem_submodule_iff M hz).mpr (hSM hzS)
  have hspan : Submodule.span K {x, y} ≤ M.submodule := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · exact hxM
    · exact hyM
  have hfr : Module.finrank K (Submodule.span K {x, y}) = 2 := by
    rw [← Matrix.range_cons_cons_empty x y ![]]
    simp [finrank_span_eq_card hind]
  have hM : Module.finrank K M.submodule = 2 :=
    le_antisymm hM2 (hfr ▸ Submodule.finrank_mono hspan)
  have heq := Projectivization.line_unique' hx hy hind M.submodule hM
    ((Submodule.mk_mem_projectivization_iff _ hx).mpr hxM)
    ((Submodule.mk_mem_projectivization_iff _ hy).mpr hyM)
  rw [heq] at hzM
  exact Submodule.mem_span_pair.mp hzM

variable {F : Type*} [Field F] [DecidableEq F]

/-- The kinematic point of a segment, as a point of `ℙ F (Fin 4 → F)`. -/
@[expose] def kinPointP (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    (s : (F × F) × (F × F)) : ℙ F (Fin 4 → F) :=
  Projectivization.mk F (kinPoint u₀ s) (kinPoint_ne_zero h2 hr s)

/-- The kinematic plane of a segment, as a point of `ℙ F (Fin 4 → F)`. -/
@[expose] def kinPlaneP (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    (s : (F × F) × (F × F)) : ℙ F (Fin 4 → F) :=
  Projectivization.mk F (kinPlane u₀ s) (kinPlane_ne_zero h2 hr s)

omit [DecidableEq F] in
/-- Points satisfying one equation `κ |x|² + ⟨β, x⟩ + γ = 0` with `κ ≠ 0` lie on a circle. -/
theorem onLineOrCircle_of_quadratic (h2 : (2 : F) ≠ 0) {C : Finset (F × F)} {κ : F}
    (hκ : κ ≠ 0) (β : F × F) (γ : F)
    (h : ∀ x ∈ C, κ * planarNormSq x + planarDot β x + γ = 0) : OnLineOrCircle C := by
  right
  refine ⟨(-(2 * κ)⁻¹) • β, planarNormSq ((-(2 * κ)⁻¹) • β) - γ / κ, fun x hx ↦ ?_⟩
  have hx' := h x hx
  simp only [planarNormSq_def, planarDot_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub] at hx' ⊢
  field_simp
  linear_combination (4 * κ) * hx'

omit [DecidableEq F] in
/-- Points `p + μ d` lie on a line. -/
theorem onLineOrCircle_of_line {C : Finset (F × F)} {p d : F × F}
    (h : ∀ x ∈ C, ∃ μ : F, x = p + μ • d) : OnLineOrCircle C := by
  classical
  left
  refine ⟨FiniteFieldIncidence.lineThrough p (p + d), fun x hx ↦ ?_⟩
  obtain ⟨μ, rfl⟩ := h x hx
  rw [FiniteFieldIncidence.lineThrough_def]
  split_ifs with h1
  · simp only [Prod.fst_add, add_eq_left] at h1
    simp [h1]
  · simp only [Prod.fst_add, add_eq_left] at h1
    simp only [FiniteFieldIncidence.AffineLine.mem_nonVertical, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left]
    field_simp
    ring

omit [DecidableEq F] in
private lemma eq_zero_of_kinMul_eq_zero {D e : F × F} (he : planarNormSq e ≠ 0)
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
private lemma kinMul_quadratic (x y e f : F × F) : ∃ (β : F × F) (γ : F), ∀ a : F × F,
    (kinMul (x - a) e).1 * (kinMul (y - a) f).2 - (kinMul (x - a) e).2 * (kinMul (y - a) f).1 =
      (e.1 * f.2 - e.2 * f.1) * planarNormSq a + planarDot β a + γ := by
  refine ⟨(e.1*f.1*x.2 - e.1*f.1*y.2 - e.1*f.2*x.1 - e.1*f.2*y.1 + e.2*f.1*x.1 + e.2*f.1*y.1 +
      e.2*f.2*x.2 - e.2*f.2*y.2,
    -e.1*f.1*x.1 + e.1*f.1*y.1 - e.1*f.2*x.2 - e.1*f.2*y.2 + e.2*f.1*x.2 + e.2*f.1*y.2 -
      e.2*f.2*x.1 + e.2*f.2*y.1),
    e.1*f.1*x.1*y.2 - e.1*f.1*x.2*y.1 + e.1*f.2*x.1*y.1 + e.1*f.2*x.2*y.2 -
      e.2*f.1*x.1*y.1 - e.2*f.1*x.2*y.2 + e.2*f.2*x.1*y.2 - e.2*f.2*x.2*y.1, fun a ↦ ?_⟩
  simp only [kinMul, planarNormSq_def, planarDot_def, Prod.fst_sub, Prod.snd_sub]
  ring

omit [DecidableEq F] in
/-- The two linear relations that a combination `α x + β y = z` of kinematic vectors gives. -/
private lemma kinVec_relations {a₁ a₂ a e₁ e₂ e : F × F} {α β : F}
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
private lemma kin_case_line {α β : F} {ax ay as e : F × F} (he : planarNormSq e ≠ 0)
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
  have hD := eq_zero_of_kinMul_eq_zero (D := ax + β • (ay - ax) - as) he (by
    simp only [kinMul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.mk_eq_zero]
    constructor
    · linear_combination hZ1 - (ax.1 * e.1 - ax.2 * e.2) * hab
    · linear_combination hZ2 - (ax.1 * e.2 + ax.2 * e.1) * hab)
  exact (sub_eq_zero.mp hD).symm

omit [DecidableEq F] in
private lemma kin_case_start {α β : F} {a as ex ey es : F × F} (hes : planarNormSq es ≠ 0)
    (hE : α • ex + β • ey = es) (hZ : α • kinMul a ex + β • kinMul a ey = kinMul as es) :
    as = a := by
  subst hE
  have hD := eq_zero_of_kinMul_eq_zero (D := as - a) hes (by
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
private lemma kin_case_circle {α β : F} {a ax ay ex ey es : F × F}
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
private lemma cross_eq_zero_of_smul_add_smul {α β : F} {X Y : F × F}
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
private lemma det_eq_zero_of_smul_add_smul {α β α' β' : F} {X Y : F × F}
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

/-- **Collinear kinematic points.** If every line and circle holds at most `k` points of `A`, then
at most `k + 1` kinematic points of segments of `A` of length `|u₀|²` are collinear. A projective
line through two image points comes from segments with one fixed direction whose starts lie on a
line, from segments with one fixed start, or from segments whose starts lie on a circle. -/
theorem card_le_of_isCollinear_kinPointP (h2 : (2 : F) ≠ 0) {u₀ : F × F}
    (hr : planarNormSq u₀ ≠ 0) {A : Finset (F × F)} {k : ℕ}
    (hk : ∀ C ⊆ A, OnLineOrCircle C → C.card ≤ k) {S : Finset ((F × F) × (F × F))}
    (hS : ∀ s ∈ S, s.1 ∈ A ∧ s.2 ∈ A ∧ planarNormSq (s.2 - s.1) = planarNormSq u₀)
    {L : Finset (ℙ F (Fin 4 → F))} (hL : ∀ x ∈ L, ∃ s ∈ S, kinPointP h2 hr s = x)
    (hcol : Projectivization.IsCollinear (L : Set (ℙ F (Fin 4 → F)))) : L.card ≤ k + 1 := by
  classical
  set S' := S.filter fun s ↦ kinPointP h2 hr s ∈ L with hS'
  have hLS : L.card ≤ S'.card := by
    refine (card_le_card fun z hz ↦ ?_).trans (card_image_le (f := kinPointP h2 hr))
    obtain ⟨s, hs, rfl⟩ := hL _ hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hs, hz⟩)
  rcases le_or_gt L.card 1 with hL1 | hL1
  · omega
  obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.mp hL1
  obtain ⟨sX, hsX, rfl⟩ := hL _ hX
  obtain ⟨sY, hsY, rfl⟩ := hL _ hY
  have hmemS' : ∀ s ∈ S', s ∈ S := fun s hs ↦ (mem_filter.mp hs).1
  have hlen : ∀ s ∈ S, planarNormSq (kinConj (s.2 - s.1)) = planarNormSq u₀ := fun s hs ↦ by
    rw [planarNormSq_kinConj]; exact (hS s hs).2.2
  have hNe : ∀ s ∈ S, planarNormSq (kinEta u₀ (kinConj (s.2 - s.1))) ≠ 0 := fun s hs ↦
    planarNormSq_kinEta_ne_zero h2 hr (hlen s hs)
  have hseg : ∀ s t : (F × F) × (F × F), s.1 = t.1 → s.2 - s.1 = t.2 - t.1 → s = t := by
    intro s t h1 hu
    refine Prod.ext h1 ?_
    have := congrArg (· + s.1) hu
    simp only [sub_add_cancel] at this
    rw [this, h1, sub_add_cancel]
  have hcomb : ∀ s ∈ S', ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
      α • kinEta u₀ (kinConj (sX.2 - sX.1)) + β • kinEta u₀ (kinConj (sY.2 - sY.1)) =
        kinEta u₀ (kinConj (s.2 - s.1)) ∧
      α • kinMul sX.1 (kinEta u₀ (kinConj (sX.2 - sX.1))) +
          β • kinMul sY.1 (kinEta u₀ (kinConj (sY.2 - sY.1))) =
        kinMul s.1 (kinEta u₀ (kinConj (s.2 - s.1))) := by
    intro s hs
    obtain ⟨α, β, hαβ⟩ := exists_smul_add_smul_of_isCollinear hcol (kinPoint_ne_zero h2 hr sX)
      (kinPoint_ne_zero h2 hr sY) (kinPoint_ne_zero h2 hr s) hX hY (mem_filter.mp hs).2 hXY
    refine ⟨α, β, ?_, kinVec_relations hαβ⟩
    by_contra h0
    push Not at h0
    apply kinPoint_ne_zero h2 hr s
    rw [← hαβ, h0.1, h0.2, zero_smul, zero_smul, add_zero]
  have hdir : ∀ s ∈ S, ∀ t ∈ S,
      (kinEta u₀ (kinConj (s.2 - s.1))).1 * (kinEta u₀ (kinConj (t.2 - t.1))).2 -
        (kinEta u₀ (kinConj (s.2 - s.1))).2 * (kinEta u₀ (kinConj (t.2 - t.1))).1 = 0 →
      s.2 - s.1 = t.2 - t.1 := fun s hs t ht hc ↦
    kinConj_injective (eq_of_kinEta_cross_eq_zero h2 hr (hlen s hs) (hlen t ht) hc)
  have hCA : ∀ f : (F × F) × (F × F) → F × F, (∀ s ∈ S, f s ∈ A) → S'.image f ⊆ A :=
    fun f hf x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      exact hf s (hmemS' s hs)
  suffices hS'k : S'.card ≤ k by omega
  set eX := kinEta u₀ (kinConj (sX.2 - sX.1)) with heX
  set eY := kinEta u₀ (kinConj (sY.2 - sY.1)) with heY
  by_cases huXY : sX.2 - sX.1 = sY.2 - sY.1
  · -- every segment has the direction of `sX`, and the starts lie on a line
    have heXY : eY = eX := by rw [heX, heY, huXY]
    have hdirX : ∀ s ∈ S', s.2 - s.1 = sX.2 - sX.1 := by
      intro s hs
      obtain ⟨α, β, -, hE, -⟩ := hcomb s hs
      refine hdir s (hmemS' s hs) sX hsX ?_
      rw [← hE, heXY]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hCl : OnLineOrCircle (S'.image Prod.fst) := by
      refine onLineOrCircle_of_line (p := sX.1) (d := sY.1 - sX.1) fun x hx ↦ ?_
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      obtain ⟨α, β, -, hE, hZ⟩ := hcomb s hs
      have hes : kinEta u₀ (kinConj (s.2 - s.1)) = eX := by rw [heX, hdirX s hs]
      rw [heXY, hes] at hE hZ
      exact ⟨β, kin_case_line (hNe sX hsX) hE hZ⟩
    have := hk _ (hCA Prod.fst fun s hs ↦ (hS s hs).1) hCl
    rwa [card_image_of_injOn fun s hs t ht h ↦
      hseg s t h ((hdirX s hs).trans (hdirX t ht).symm)] at this
  · have hcr : eX.1 * eY.2 - eX.2 * eY.1 ≠ 0 := fun h ↦ huXY (hdir sX hsX sY hsY h)
    by_cases haXY : sX.1 = sY.1
    · -- every segment starts at `sX.1`, and the ends lie on a circle
      have hstart : ∀ s ∈ S', s.1 = sX.1 := by
        intro s hs
        obtain ⟨α, β, -, hE, hZ⟩ := hcomb s hs
        rw [← haXY] at hZ
        exact kin_case_start (hNe s (hmemS' s hs)) hE hZ
      have hCl : OnLineOrCircle (S'.image Prod.snd) := by
        right
        refine ⟨sX.1, planarNormSq u₀, fun x hx ↦ ?_⟩
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        rw [← hstart s hs]
        exact (hS s (hmemS' s hs)).2.2
      have := hk _ (hCA Prod.snd fun s hs ↦ (hS s hs).2.1) hCl
      rwa [card_image_of_injOn fun s hs t ht h ↦ by
        refine hseg s t ((hstart s hs).trans (hstart t ht).symm) ?_
        rw [h, hstart s hs, hstart t ht]] at this
    · -- the starts lie on a circle, and the start determines the segment
      have hrel : ∀ s ∈ S', ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧
          α • kinEta u₀ (kinConj (sX.2 - sX.1)) + β • kinEta u₀ (kinConj (sY.2 - sY.1)) =
            kinEta u₀ (kinConj (s.2 - s.1)) ∧
          α • kinMul (sX.1 - s.1) eX + β • kinMul (sY.1 - s.1) eY = 0 := by
        intro s hs
        obtain ⟨α, β, hαβ, hE, hZ⟩ := hcomb s hs
        exact ⟨α, β, hαβ, hE, kin_case_circle hE hZ⟩
      have hCl : OnLineOrCircle (S'.image Prod.fst) := by
        obtain ⟨β₀, γ₀, hq⟩ := kinMul_quadratic sX.1 sY.1 eX eY
        refine onLineOrCircle_of_quadratic h2 hcr β₀ γ₀ fun x hx ↦ ?_
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        obtain ⟨α, β, hαβ, -, hZ⟩ := hrel s hs
        rw [← hq]
        exact cross_eq_zero_of_smul_add_smul hZ hαβ
      have := hk _ (hCA Prod.fst fun s hs ↦ (hS s hs).1) hCl
      rwa [card_image_of_injOn fun s hs t ht h ↦ by
        refine hseg s t h ?_
        obtain ⟨α, β, -, hE, hZ⟩ := hrel s hs
        obtain ⟨α', β', -, hE', hZ'⟩ := hrel t ht
        rw [← h] at hZ'
        have hXY0 : kinMul (sX.1 - s.1) eX ≠ 0 ∨ kinMul (sY.1 - s.1) eY ≠ 0 := by
          by_contra h0
          push Not at h0
          apply haXY
          have h1 := sub_eq_zero.mp (eq_zero_of_kinMul_eq_zero (hNe sX hsX) h0.1)
          have h2' := sub_eq_zero.mp (eq_zero_of_kinMul_eq_zero (hNe sY hsY) h0.2)
          rw [h1, h2']
        have hdet := det_eq_zero_of_smul_add_smul hZ hZ' hXY0
        refine hdir s (hmemS' s hs) t (hmemS' t ht) ?_
        rw [← hE, ← hE']
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination (eX.1 * eY.2 - eX.2 * eY.1) * hdet] at this

end Collinear

end PlanarDistance
