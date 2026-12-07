import Papers.arxiv_2412_05190.MysteriousRemark
import Mathlib.Topology.MetricSpace.DilationEquiv

open scoped Finset
open Finset Filter

namespace Erdos91

scoped notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/--
Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points.
-/
noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  #(distanceSet points)

/-- The minimum number of distinct distances determined by a set of `n` points in `X`. -/
noncomputable def minimalDistinctDistances (X : Type*) [MetricSpace X] (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ points : Finset X, #points = n ∧ distinctDistances points = m}

/-- A set $A$ is 'optimal' if it has $n$ points and achieves the minimum distance count. -/
noncomputable def IsOptimal (A : Finset ℝ²) (n : ℕ) : Prop :=
  A.card = n ∧ distinctDistances A = minimalDistinctDistances ℝ² n

/-- Two finite sets of points in $\mathbb{R}^2$ are similar if one can be mapped to the other by a
DilationEquiv. -/
def DilationEquivSimilar (A B : Finset ℝ²) : Prop :=
  ∃ f : ℝ² ≃ᵈ ℝ², (f '' A) = B

/--
The predicate on $n$ asserting all $A, B\subset \mathbb{R}^2$,
with $\lvert A\rvert=n = \lvert B\rvert$, which minimise the number of distinct points for all sets
with $n$ elements are similar.
-/
def UniqueMinimizer (n : ℕ) : Prop :=
  ∀ A B : Finset ℝ², IsOptimal A n → IsOptimal B n → DilationEquivSimilar A B

private lemma coe_distanceSet_eq (A : Finset ℝ²) :
    (distanceSet A : Set ℝ) = (A : Set ℝ²).distances := by
  ext r
  simp only [distanceSet, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag,
    Set.mem_distances_iff]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩

private lemma distinctDistances_eq_ncard_sqDistances (A : Finset ℝ²) :
    distinctDistances A = (A : Set ℝ²).sqDistances.ncard := by
  rw [← Set.ncard_distances_eq_ncard_sqDistances, ← coe_distanceSet_eq,
    Set.ncard_coe_finset, distinctDistances]

private lemma inner_eq_coord (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_eq_coord (u : ℝ²) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma orth_2x2 {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h3 : a * c + b * d = 0) : (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  have hdet : (a * d - b * c) ^ 2 = 1 := by
    linear_combination (c ^ 2 + d ^ 2) * h1 + h2 - (a * c + b * d) * h3
  rcases sq_eq_one_iff.mp hdet with hd | hd
  · left
    have hsum : (c + b) ^ 2 + (d - a) ^ 2 = 0 := by
      linear_combination h1 + h2 - 2 * hd
    constructor <;> nlinarith [sq_nonneg (c + b), sq_nonneg (d - a)]
  · right
    have hsum : (c - b) ^ 2 + (d + a) ^ 2 = 0 := by
      linear_combination h1 + h2 + 2 * hd
    constructor <;> nlinarith [sq_nonneg (c - b), sq_nonneg (d + a)]

private lemma orth_2x2_recon {a b c d x y : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h3 : a * c + b * d = 0) :
    (x * a + y * b) * a + (x * c + y * d) * c = x ∧
    (x * a + y * b) * b + (x * c + y * d) * d = y := by
  rcases orth_2x2 h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by linear_combination x * h1, by linear_combination y * h1⟩
  · exact ⟨by linear_combination x * h1, by linear_combination y * h1⟩

private noncomputable def affineDilationOfOrthonormal (p₀ q₀ w₀ w₁ : ℝ²) (r : NNReal) (hr : r ≠ 0)
    (hw00 : inner ℝ w₀ w₀ = 1) (hw11 : inner ℝ w₁ w₁ = 1) (hw01 : inner ℝ w₀ w₁ = 0) :
    ℝ² ≃ᵈ ℝ² := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hw10 : inner ℝ w₁ w₀ = 0 := by rw [real_inner_comm, hw01]
  have hw00_c : w₀ 0 ^ 2 + w₀ 1 ^ 2 = 1 := by
    rw [← norm_sq_eq_coord, ← real_inner_self_eq_norm_sq, hw00]
  have hw11_c : w₁ 0 ^ 2 + w₁ 1 ^ 2 = 1 := by
    rw [← norm_sq_eq_coord, ← real_inner_self_eq_norm_sq, hw11]
  have hw01_c : w₀ 0 * w₁ 0 + w₀ 1 * w₁ 1 = 0 := by
    rwa [inner_eq_coord] at hw01
  let L : ℝ² → ℝ² := fun z ↦ z 0 • w₀ + z 1 • w₁
  let Linv : ℝ² → ℝ² := fun z ↦
    Papers.arxiv_2412_05190.pt (inner ℝ z w₀) (inner ℝ z w₁)
  have hL_left : ∀ z, Linv (L z) = z := fun z ↦ by
    ext i
    fin_cases i
    · change inner ℝ (z 0 • w₀ + z 1 • w₁) w₀ = z 0
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hw00, hw10]
      ring
    · change inner ℝ (z 0 • w₀ + z 1 • w₁) w₁ = z 1
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hw01, hw11]
      ring
  have hL_right : ∀ z, L (Linv z) = z := fun z ↦ by
    have hrec := orth_2x2_recon (x := z 0) (y := z 1) hw00_c hw11_c hw01_c
    ext i
    fin_cases i
    · change inner ℝ z w₀ * w₀ 0 + inner ℝ z w₁ * w₁ 0 = z 0
      rw [inner_eq_coord, inner_eq_coord]
      exact hrec.1
    · change inner ℝ z w₀ * w₀ 1 + inner ℝ z w₁ * w₁ 1 = z 1
      rw [inner_eq_coord, inner_eq_coord]
      exact hrec.2
  have hL_norm : ∀ z, ‖L z‖ = ‖z‖ := fun z ↦ by
    have hsq : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, norm_sq_eq_coord]
      simp only [L, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hw00, hw11, hw01, hw10]
      ring
    nlinarith [norm_nonneg (L z), norm_nonneg z]
  have hL_sub : ∀ x y, L (x - y) = L x - L y := fun x y ↦ by
    ext i; fin_cases i <;> simp [L] <;> ring
  exact
    { toFun := fun p ↦ q₀ + (r : ℝ)⁻¹ • L (p - p₀)
      invFun := fun q ↦ p₀ + Linv ((r : ℝ) • (q - q₀))
      left_inv := fun p ↦ by
        simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr_ne, one_smul,
          hL_left, add_sub_cancel]
      right_inv := fun q ↦ by
        simp only [add_sub_cancel_left, hL_right, smul_smul, inv_mul_cancel₀ hr_ne,
          one_smul, add_sub_cancel]
      edist_eq' := ⟨r⁻¹, inv_ne_zero hr, fun x y ↦ by
        have hdiff : (q₀ + (r : ℝ)⁻¹ • L (x - p₀)) - (q₀ + (r : ℝ)⁻¹ • L (y - p₀)) =
            (r : ℝ)⁻¹ • L (x - y) := by
          simp only [add_sub_add_left_eq_sub, ← smul_sub, ← hL_sub, sub_sub_sub_cancel_right]
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hdiff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hL_norm,
          ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le), ← NNReal.coe_inv,
          ENNReal.ofReal_coe_nnreal]⟩ }

private lemma eq_coord_lincomb_of_orthonormal {w₀ w₁ u v : ℝ²}
    (hw00 : inner ℝ w₀ w₀ = 1) (hw11 : inner ℝ w₁ w₁ = 1) (hw01 : inner ℝ w₀ w₁ = 0)
    (hnorm : ‖v‖ = ‖u‖) (h0 : inner ℝ v w₀ = u 0) (h1 : inner ℝ v w₁ = u 1) :
    v = u 0 • w₀ + u 1 • w₁ := by
  have hw10 : inner ℝ w₁ w₀ = 0 := by rw [real_inner_comm, hw01]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq : ‖v - (u 0 • w₀ + u 1 • w₁)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm, norm_sq_eq_coord]
    have hl : ‖u 0 • w₀ + u 1 • w₁‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hw00, hw11, hw01, hw10]
      ring
    have hi : inner ℝ v (u 0 • w₀ + u 1 • w₁) = u 0 ^ 2 + u 1 ^ 2 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
      ring
    rw [hl, hi]
    ring
  nlinarith [norm_nonneg (v - (u 0 • w₀ + u 1 • w₁))]

private lemma exists_dilationEquiv_of_areSimilar_regularPentagon
    {A : Finset ℝ²}
    (hsim : Papers.arxiv_2412_05190.regularPentagonSet.AreSimilar (A : Set ℝ²)) :
    ∃ f : ℝ² ≃ᵈ ℝ², f '' Papers.arxiv_2412_05190.regularPentagonSet = (A : Set ℝ²) := by
  obtain ⟨e, r, hr, hdist⟩ := hsim
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hd : ∀ x y : Papers.arxiv_2412_05190.regularPentagonSet,
      dist x.1 y.1 = (r : ℝ) * dist (e x).1 (e y).1 := fun x y ↦ by
    have hed := congrArg ENNReal.toReal (hdist x y)
    simpa [ENNReal.toReal_mul, edist_dist] using hed
  let p₀ : Papers.arxiv_2412_05190.regularPentagonSet :=
    ⟨Papers.arxiv_2412_05190.regularPentagonVertex 0, ⟨0, rfl⟩⟩
  let p₁ : Papers.arxiv_2412_05190.regularPentagonSet :=
    ⟨Papers.arxiv_2412_05190.regularPentagonVertex 1, ⟨1, rfl⟩⟩
  let p₂ : Papers.arxiv_2412_05190.regularPentagonSet :=
    ⟨Papers.arxiv_2412_05190.regularPentagonVertex 4, ⟨4, rfl⟩⟩
  set c : ℝ := Real.cos (2 * Real.pi / 5)
  set s : ℝ := Real.sin (2 * Real.pi / 5)
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc_lt : c < 1 := by nlinarith [sq_nonneg (c - 1)]
  set α : ℝ := 2 * (c - 1)
  set β : ℝ := 2 * s
  have hα : α ≠ 0 := by linarith
  have hβ : β ≠ 0 := by linarith
  have hp₀_coord : p₀.1 0 = 1 ∧ p₀.1 1 = 0 := by
    change Papers.arxiv_2412_05190.regularPentagonVertex 0 0 = 1 ∧
      Papers.arxiv_2412_05190.regularPentagonVertex 0 1 = 0
    rw [Papers.arxiv_2412_05190.regularPentagonVertex_def]
    simp
  have hp₁_coord : p₁.1 0 = c ∧ p₁.1 1 = s := by
    change Papers.arxiv_2412_05190.regularPentagonVertex 1 0 = c ∧
      Papers.arxiv_2412_05190.regularPentagonVertex 1 1 = s
    rw [Papers.arxiv_2412_05190.regularPentagonVertex_def]
    simp [c, s]
  have hp₂_coord : p₂.1 0 = c ∧ p₂.1 1 = -s := by
    change Papers.arxiv_2412_05190.regularPentagonVertex 4 0 = c ∧
      Papers.arxiv_2412_05190.regularPentagonVertex 4 1 = -s
    rw [Papers.arxiv_2412_05190.regularPentagonVertex_def]
    simp only [Papers.arxiv_2412_05190.pt_zero, Papers.arxiv_2412_05190.pt_one]
    have h4 : (((4 : Fin 5) : ℕ) : ℝ) = 4 := by norm_num
    have hang : 2 * Real.pi * (((4 : Fin 5) : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
      rw [h4]; ring
    rw [hang, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    exact ⟨rfl, rfl⟩
  let q₀ : ℝ² := (e p₀).1
  let V : Papers.arxiv_2412_05190.regularPentagonSet → ℝ² :=
    fun x ↦ (r : ℝ) • ((e x).1 - q₀)
  have hV_norm_sub : ∀ x y, ‖V x - V y‖ = ‖x.1 - y.1‖ := fun x y ↦ by
    have hsub : V x - V y = (r : ℝ) • ((e x).1 - (e y).1) := by
      simp only [V, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg hr_pos.le, ← dist_eq_norm, ← dist_eq_norm, hd x y]
  have hV_p₀ : V p₀ = 0 := by simp [V, q₀]
  have hV_norm : ∀ x, ‖V x‖ = ‖x.1 - p₀.1‖ := fun x ↦ by
    simpa [hV_p₀] using hV_norm_sub x p₀
  have hV_inner : ∀ x y, inner ℝ (V x) (V y) = inner ℝ (x.1 - p₀.1) (y.1 - p₀.1) := fun x y ↦ by
    have h1 := norm_sub_sq_real (V x) (V y)
    have h2 := norm_sub_sq_real (x.1 - p₀.1) (y.1 - p₀.1)
    have hxy : (x.1 - p₀.1) - (y.1 - p₀.1) = x.1 - y.1 := by abel
    rw [hxy] at h2
    rw [hV_norm_sub x y, hV_norm x, hV_norm y] at h1
    linarith
  set w₀ : ℝ² := α⁻¹ • (V p₁ + V p₂) with hw₀_def
  set w₁ : ℝ² := β⁻¹ • (V p₁ - V p₂) with hw₁_def
  have h_u1u2_add : (p₁.1 - p₀.1) 0 + (p₂.1 - p₀.1) 0 = α ∧
      (p₁.1 - p₀.1) 1 + (p₂.1 - p₀.1) 1 = 0 := by
    simp only [PiLp.sub_apply, hp₀_coord.1, hp₀_coord.2, hp₁_coord.1, hp₁_coord.2,
      hp₂_coord.1, hp₂_coord.2, α]
    constructor <;> ring
  have h_u1u2_sub : (p₁.1 - p₀.1) 0 - (p₂.1 - p₀.1) 0 = 0 ∧
      (p₁.1 - p₀.1) 1 - (p₂.1 - p₀.1) 1 = β := by
    simp only [PiLp.sub_apply, hp₀_coord.1, hp₀_coord.2, hp₁_coord.1, hp₁_coord.2,
      hp₂_coord.1, hp₂_coord.2, β]
    constructor <;> ring
  have h_inner_w0 : ∀ x, inner ℝ (V x) w₀ = (x.1 - p₀.1) 0 := fun x ↦ by
    rw [hw₀_def, inner_smul_right, inner_add_right, hV_inner, hV_inner, inner_eq_coord,
      inner_eq_coord]
    have hlin : (x.1 - p₀.1) 0 * (p₁.1 - p₀.1) 0 + (x.1 - p₀.1) 1 * (p₁.1 - p₀.1) 1 +
        ((x.1 - p₀.1) 0 * (p₂.1 - p₀.1) 0 + (x.1 - p₀.1) 1 * (p₂.1 - p₀.1) 1) =
        (x.1 - p₀.1) 0 * ((p₁.1 - p₀.1) 0 + (p₂.1 - p₀.1) 0) +
        (x.1 - p₀.1) 1 * ((p₁.1 - p₀.1) 1 + (p₂.1 - p₀.1) 1) := by ring
    rw [hlin, h_u1u2_add.1, h_u1u2_add.2]
    field_simp [hα]
    ring
  have h_inner_w1 : ∀ x, inner ℝ (V x) w₁ = (x.1 - p₀.1) 1 := fun x ↦ by
    rw [hw₁_def, inner_smul_right, inner_sub_right, hV_inner, hV_inner, inner_eq_coord,
      inner_eq_coord]
    have hlin : (x.1 - p₀.1) 0 * (p₁.1 - p₀.1) 0 + (x.1 - p₀.1) 1 * (p₁.1 - p₀.1) 1 -
        ((x.1 - p₀.1) 0 * (p₂.1 - p₀.1) 0 + (x.1 - p₀.1) 1 * (p₂.1 - p₀.1) 1) =
        (x.1 - p₀.1) 0 * ((p₁.1 - p₀.1) 0 - (p₂.1 - p₀.1) 0) +
        (x.1 - p₀.1) 1 * ((p₁.1 - p₀.1) 1 - (p₂.1 - p₀.1) 1) := by ring
    rw [hlin, h_u1u2_sub.1, h_u1u2_sub.2]
    field_simp [hβ]
    ring
  have hw00 : inner ℝ w₀ w₀ = 1 := by
    conv_lhs => rw [hw₀_def]
    rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, h_inner_w0 p₁, h_inner_w0 p₂,
      h_u1u2_add.1, inv_mul_cancel₀ hα]
  have hw11 : inner ℝ w₁ w₁ = 1 := by
    conv_lhs => rw [hw₁_def]
    rw [inner_smul_left, inner_sub_left, RCLike.conj_to_real, h_inner_w1 p₁, h_inner_w1 p₂,
      h_u1u2_sub.2, inv_mul_cancel₀ hβ]
  have hw01 : inner ℝ w₀ w₁ = 0 := by
    conv_lhs => rw [hw₀_def]
    rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, h_inner_w1 p₁, h_inner_w1 p₂,
      h_u1u2_add.2, mul_zero]
  let f : ℝ² ≃ᵈ ℝ² := affineDilationOfOrthonormal p₀.1 q₀ w₀ w₁ r hr hw00 hw11 hw01
  have hf_apply : ∀ x : Papers.arxiv_2412_05190.regularPentagonSet, f x.1 = (e x).1 := fun x ↦ by
    have hVx : V x = (x.1 - p₀.1) 0 • w₀ + (x.1 - p₀.1) 1 • w₁ :=
      eq_coord_lincomb_of_orthonormal hw00 hw11 hw01 (hV_norm x) (h_inner_w0 x) (h_inner_w1 x)
    change q₀ + (r : ℝ)⁻¹ • ((x.1 - p₀.1) 0 • w₀ + (x.1 - p₀.1) 1 • w₁) = (e x).1
    rw [← hVx]
    simp only [V, smul_smul, inv_mul_cancel₀ hr_ne, one_smul, add_sub_cancel]
  refine ⟨f, ?_⟩
  ext q
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hf_apply ⟨p, hp⟩]
    exact (e ⟨p, hp⟩).2
  · intro hq
    let x := e.symm ⟨q, hq⟩
    refine ⟨x.1, x.2, ?_⟩
    rw [hf_apply x]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)

private lemma areSimilar_regularPentagon_of_isOptimal {A : Finset ℝ²} (hA : IsOptimal A 5) :
    (A : Set ℝ²).AreSimilar Papers.arxiv_2412_05190.regularPentagonSet := by
  refine Papers.arxiv_2412_05190.five_point_min_distances_areSimilar_regularPentagon
    A.finite_toSet (by rw [Set.ncard_coe_finset]; exact hA.1) ?_
  intro S hSfin hScard
  let S' : Finset ℝ² := hSfin.toFinset
  have hS'_coe : (S' : Set ℝ²) = S := Set.Finite.coe_toFinset hSfin
  have hS'_card : S'.card = 5 := by
    rw [← Set.ncard_coe_finset, hS'_coe]
    exact hScard
  rw [← distinctDistances_eq_ncard_sqDistances A, hA.2, ← hS'_coe,
    ← distinctDistances_eq_ncard_sqDistances S']
  exact Nat.sInf_le ⟨S', hS'_card, rfl⟩

/--
For $n = 5$ the regular pentagon is the unique such set (which has two distinct distances).
Erdős mysteriously remarks in [Er90] this was proved by 'a colleague'. (In [Er87b] this is
described as 'a colleague from Zagreb (unfortunately I do not have his letter)'.)
A published proof of this fact is provided by Kovács [Ko24c].
-/
theorem erdos_91.variants.five : UniqueMinimizer 5 := by
  intro A B hA hB
  obtain ⟨fA, hfA⟩ := exists_dilationEquiv_of_areSimilar_regularPentagon
    (areSimilar_regularPentagon_of_isOptimal hA).symm
  obtain ⟨fB, hfB⟩ := exists_dilationEquiv_of_areSimilar_regularPentagon
    (areSimilar_regularPentagon_of_isOptimal hB).symm
  refine ⟨fA.symm.trans fB, ?_⟩
  ext q
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : a ∈ fA '' Papers.arxiv_2412_05190.regularPentagonSet := by
      rw [hfA]; exact ha
    obtain ⟨p, hp, rfl⟩ := ha'
    change fB (fA.symm (fA p)) ∈ (B : Set ℝ²)
    rw [fA.symm_apply_apply, ← hfB]
    exact ⟨p, hp, rfl⟩
  · intro hq
    have hq' : q ∈ fB '' Papers.arxiv_2412_05190.regularPentagonSet := by
      rw [hfB]; exact hq
    obtain ⟨p, hp, rfl⟩ := hq'
    refine ⟨fA p, ?_, ?_⟩
    · have : fA p ∈ (A : Set ℝ²) := by rw [← hfA]; exact ⟨p, hp, rfl⟩
      exact this
    · change fB (fA.symm (fA p)) = fB p
      rw [fA.symm_apply_apply]

end Erdos91

#print axioms Erdos91.erdos_91.variants.five
