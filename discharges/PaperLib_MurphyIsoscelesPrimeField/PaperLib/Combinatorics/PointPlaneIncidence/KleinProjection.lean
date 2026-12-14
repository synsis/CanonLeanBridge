module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Constructions

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Klein–Stereographic Line Projection and Balanced Reduction for Rudnev's Theorem

This module provides the geometric reduction of three-dimensional projective point–plane incidences
to bipartite intersections between two families of pairwise-skew lines in `ℙ³(K)` over an
algebraically closed field `K`, together with the balanced and large-characteristic partitioning
reduction.

## Main declarations

- `Projectivization.ProjLine`, `Projectivization.ProjLine.Meets`,
  `Projectivization.ProjLine.ofBasis`, `Projectivization.ProjLine.meets_ofBasis_iff`:
  projective lines in `ℙ³(K)` represented as 2-dimensional subspaces of `Fin 4 → K` and
  determinantal intersection criterion.
- `Projectivization.exists_skew_projLines_of_point_plane`:
  over any infinite field `K`, generic `GL₄(K)` coordinate change followed by the Klein quadric
  hyperplane section `{p₀₁ + p₂₃ = 0}` and stereographic projection produces pairwise-skew line
  families `𝒜, ℬ` in `ℙ³(K)` preserving incidences and common-neighbor collinearity bounds.
- `Projectivization.rudnev_of_balanced_skew_lines`:
  reduces Rudnev's point–plane incidence theorem over arbitrary fields `F` of characteristic `p`
  with `#P ≤ #Q` and `p ≠ 0 → #P < p ^ 2` to the balanced (`#ℬ ≤ #𝒜`), algebraically closed,
  large-characteristic (`p = 0 ∨ M₀ * #𝒜 < p ^ 2`) skew-line intersection bound.
-/

@[expose] public section

open Finset

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### Projective lines in `ℙ³(K)` -/

/-- A projective line in `ℙ³(K)`, represented as a 2-dimensional subspace of `Fin 4 → K`. -/
abbrev ProjLine (K : Type*) [Field K] :=
  {L : Submodule K (Fin 4 → K) // Module.finrank K L = 2}

namespace ProjLine

variable {K : Type*} [Field K]

/-- Two projective lines in `ℙ³(K)` meet if their underlying 2-dimensional subspaces have
nontrivial intersection. -/
def Meets (L₁ L₂ : ProjLine K) : Prop :=
  (L₁.1 ⊓ L₂.1) ≠ ⊥

lemma meets_iff_exists_ne_zero {L₁ L₂ : ProjLine K} :
    L₁.Meets L₂ ↔ ∃ v : Fin 4 → K, v ≠ 0 ∧ v ∈ L₁.1 ∧ v ∈ L₂.1 := by
  simp only [Meets, ne_eq, Submodule.eq_bot_iff, not_forall]
  constructor
  · rintro ⟨v, hv, hv0⟩; exact ⟨v, hv0, hv.1, hv.2⟩
  · rintro ⟨v, hv0, h1, h2⟩; exact ⟨v, ⟨h1, h2⟩, hv0⟩

lemma meets_comm {L₁ L₂ : ProjLine K} : L₁.Meets L₂ ↔ L₂.Meets L₁ := by
  simp only [Meets, inf_comm]

@[simp]
lemma meets_self (L : ProjLine K) : L.Meets L := by
  rw [Meets, inf_idem]
  intro hbot
  have h0 : Module.finrank K L.1 = 0 := by rw [hbot]; exact finrank_bot K (Fin 4 → K)
  have h2 := L.2
  omega

lemma ne_of_not_meets {L₁ L₂ : ProjLine K} (h : ¬ L₁.Meets L₂) : L₁ ≠ L₂ :=
  fun heq ↦ h (heq ▸ meets_self L₁)

/-- Construct a projective line from two linearly independent vectors in `Fin 4 → K`. -/
noncomputable def ofBasis {u v : Fin 4 → K} (h : LinearIndependent K ![u, v]) : ProjLine K :=
  ⟨Submodule.span K (Set.range ![u, v]), by
    rw [finrank_span_eq_card h, Fintype.card_fin]⟩

@[simp]
lemma mem_ofBasis_left {u v : Fin 4 → K} (h : LinearIndependent K ![u, v]) :
    u ∈ (ofBasis h).1 :=
  Submodule.subset_span ⟨0, rfl⟩

@[simp]
lemma mem_ofBasis_right {u v : Fin 4 → K} (h : LinearIndependent K ![u, v]) :
    v ∈ (ofBasis h).1 :=
  Submodule.subset_span ⟨1, rfl⟩

lemma mem_ofBasis_iff {u v : Fin 4 → K} (h : LinearIndependent K ![u, v]) {x : Fin 4 → K} :
    x ∈ (ofBasis h).1 ↔ ∃ s t : K, s • u + t • v = x := by
  have hrange : Set.range ![u, v] = {u, v} := by
    ext z; simp [or_comm, eq_comm]
  change x ∈ Submodule.span K (Set.range ![u, v]) ↔ _
  rw [hrange, Submodule.mem_span_pair]

/-- Two projective lines spanned by linearly independent pairs `(u₁, u₂)` and `(w₁, w₂)` meet if
and only if the `4 × 4` matrix with rows `u₁, u₂, w₁, w₂` has determinant `0`. -/
theorem meets_ofBasis_iff {u₁ u₂ w₁ w₂ : Fin 4 → K}
    (hu : LinearIndependent K ![u₁, u₂]) (hw : LinearIndependent K ![w₁, w₂]) :
    (ofBasis hu).Meets (ofBasis hw) ↔
      Matrix.det (Matrix.of ![u₁, u₂, w₁, w₂]) = 0 := by
  rw [meets_iff_exists_ne_zero]
  constructor
  · rintro ⟨x, hx0, hx1, hx2⟩
    rw [mem_ofBasis_iff] at hx1 hx2
    obtain ⟨s₁, s₂, rfl⟩ := hx1
    obtain ⟨t₁, t₂, ht⟩ := hx2
    have hcomb : Matrix.vecMul ![s₁, s₂, -t₁, -t₂] (Matrix.of ![u₁, u₂, w₁, w₂]) = 0 := by
      ext j
      have hj := congr_fun ht j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hj ⊢
      linear_combination -hj
    have hvec_ne : (![s₁, s₂, -t₁, -t₂] : Fin 4 → K) ≠ 0 := by
      intro h0
      have hs₁ : s₁ = 0 := by simpa using congr_fun h0 0
      have hs₂ : s₂ = 0 := by simpa using congr_fun h0 1
      apply hx0; simp [hs₁, hs₂]
    exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, hvec_ne, hcomb⟩
  · intro hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    let x : Fin 4 → K := c 0 • u₁ + c 1 • u₂
    have hx_eq : (-c 2) • w₁ + (-c 3) • w₂ = x := by
      ext j
      have hj := congr_fun hc j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, x] at hj ⊢
      linear_combination -hj
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h01 : c 0 = 0 ∧ c 1 = 0 := by
        have hlin := Fintype.linearIndependent_iff.mp hu ![c 0, c 1]
        have hsum : ∑ i : Fin 2, ![c 0, c 1] i • ![u₁, u₂] i = 0 := by
          simpa [Fin.sum_univ_two, x] using hx0
        exact ⟨hlin hsum 0, hlin hsum 1⟩
      have h23 : c 2 = 0 ∧ c 3 = 0 := by
        have hlin := Fintype.linearIndependent_iff.mp hw ![-c 2, -c 3]
        have hsum : ∑ i : Fin 2, ![-c 2, -c 3] i • ![w₁, w₂] i = 0 := by
          simpa [Fin.sum_univ_two, hx0] using hx_eq
        exact ⟨neg_eq_zero.mp (hlin hsum 0), neg_eq_zero.mp (hlin hsum 1)⟩
      apply hc0; ext i; fin_cases i <;> simp [h01.1, h01.2, h23.1, h23.2]
    refine ⟨x, hx_ne, (mem_ofBasis_iff hu).mpr ⟨c 0, c 1, rfl⟩,
      (mem_ofBasis_iff hw).mpr ⟨-c 2, -c 3, hx_eq⟩⟩

end ProjLine

/-! ### Generic matrix existence and Klein–stereographic projection -/

section KleinMap

variable {K : Type*} [Field K]

private def kleinU1 (p : Fin 4 → K) : Fin 4 → K :=
  ![p 0 * p 3, p 0 * p 0, 0, -(p 3 * p 3)]

private def kleinU2 (p : Fin 4 → K) : Fin 4 → K :=
  ![-(p 0 * p 2), 0, p 0 * p 0, p 0 * p 1 + p 2 * p 3]

private def kleinW1 (q : Fin 4 → K) : Fin 4 → K :=
  ![q 0 * q 3, -(q 3 * q 3), q 2 * q 3 - q 0 * q 1, q 0 * q 0]

private def kleinW2 (q : Fin 4 → K) : Fin 4 → K :=
  ![q 1 * q 3, 0, -(q 1 * q 1), q 0 * q 1 + q 2 * q 3]

private lemma linearIndependent_kleinU {p : Fin 4 → K} (hp0 : p 0 ≠ 0) :
    LinearIndependent K ![kleinU1 p, kleinU2 p] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congr_fun hg 1
  have h2 := congr_fun hg 2
  simp [Fin.sum_univ_two, kleinU1, kleinU2] at h1 h2
  have hg0 : g 0 = 0 := h1.resolve_right hp0
  have hg1 : g 1 = 0 := h2.resolve_right hp0
  intro i; fin_cases i <;> assumption

private lemma linearIndependent_kleinW {q : Fin 4 → K} (hq1 : q 1 ≠ 0) (hq3 : q 3 ≠ 0) :
    LinearIndependent K ![kleinW1 q, kleinW2 q] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congr_fun hg 1
  have h0 := congr_fun hg 0
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, kleinW1, kleinW2, Pi.zero_apply,
    mul_zero, add_zero] at h1 h0
  have hg0 : g 0 = 0 := (mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr (mul_ne_zero hq3 hq3))
  rw [hg0, zero_mul, zero_add] at h0
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hq1 hq3)
  intro i; fin_cases i <;> assumption

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) K) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have h1 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h2 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h3 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h4 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h5 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h6 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h7 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h8 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h9 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have h10 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2, Fin.succAbove_zero, Fin.val_zero, Fin.val_one,
    Fin.val_two, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

private lemma det_kleinU_kleinW (p q : Fin 4 → K) :
    Matrix.det (Matrix.of ![kleinU1 p, kleinU2 p, kleinW1 q, kleinW2 q]) =
      p 0 ^ 2 * q 3 ^ 2 * (p 3 * q 1 + p 0 * q 2) *
        (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) := by
  rw [det_fin4]
  simp only [Matrix.of_apply, kleinU1, kleinU2, kleinW1, kleinW2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det_kleinU_kleinU (p₁ p₂ : Fin 4 → K) :
    Matrix.det (Matrix.of ![kleinU1 p₁, kleinU2 p₁, kleinU1 p₂, kleinU2 p₂]) =
      p₁ 0 ^ 2 * p₂ 0 ^ 2 *
        (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 + p₁ 2 * p₂ 3 - p₁ 3 * p₂ 2) *
        (p₁ 0 * p₂ 3 - p₁ 3 * p₂ 0) := by
  rw [det_fin4]
  simp only [Matrix.of_apply, kleinU1, kleinU2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det_kleinW_kleinW (q₁ q₂ : Fin 4 → K) :
    Matrix.det (Matrix.of ![kleinW1 q₁, kleinW2 q₁, kleinW1 q₂, kleinW2 q₂]) =
      q₁ 3 ^ 2 * q₂ 3 ^ 2 *
        (q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0 + q₁ 2 * q₂ 3 - q₁ 3 * q₂ 2) *
        (q₁ 2 * q₂ 1 - q₁ 1 * q₂ 2) := by
  rw [det_fin4]
  simp only [Matrix.of_apply, kleinW1, kleinW2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma exists_linearEquiv_map_pair {v₁ v₂ : Fin 4 → K}
    (h : LinearIndependent K ![v₁, v₂]) (i j : Fin 4) (hij : i ≠ j) :
    ∃ e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K),
      e v₁ = Pi.single i 1 ∧ e v₂ = Pi.single j 1 := by
  classical
  let s : Set (Fin 4 → K) := {v₁, v₂}
  have hli_s : LinearIndepOn K id s := by
    have hvne : v₁ ≠ v₂ := fun heq ↦ by
      have := h.injective (show (![v₁, v₂] : Fin 2 → _) 0 = ![v₁, v₂] 1 by simpa using heq)
      exact Fin.zero_ne_one this
    let e2 : Fin 2 ≃ s :=
      { toFun := fun k ↦ ⟨![v₁, v₂] k, by fin_cases k <;> simp [s]⟩
        invFun := fun x ↦ if x.1 = v₁ then 0 else 1
        left_inv := fun k ↦ by fin_cases k <;> simp [hvne.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases hx with rfl | rfl <;> simp [hvne.symm] }
    have hcomp : ((↑) : s → Fin 4 → K) ∘ e2 = ![v₁, v₂] := by
      ext k; fin_cases k <;> rfl
    change LinearIndependent K ((↑) : s → Fin 4 → K)
    exact (linearIndependent_equiv (f := ((↑) : s → Fin 4 → K)) e2).mp (by rwa [hcomp])
  let B := Module.Basis.extend hli_s
  let extS := hli_s.extend (Set.subset_univ s)
  let u₁ : extS := ⟨v₁, Module.Basis.subset_extend hli_s (by simp [s])⟩
  let u₂ : extS := ⟨v₂, Module.Basis.subset_extend hli_s (by simp [s])⟩
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
    have hv : v₁ = v₂ := congr_arg Subtype.val heq
    exact Fin.zero_ne_one (h.injective (by simpa using hv))
  have hcardB : Fintype.card extS = Fintype.card (Fin 4) := by
    have := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at this
    simpa [extS] using this.symm
  let e0 : extS ≃ Fin 4 := Fintype.equivOfCardEq hcardB
  let σ1 : Equiv.Perm (Fin 4) := Equiv.swap (e0 u₁) i
  let e1 : extS ≃ Fin 4 := e0.trans σ1
  have he1_u1 : e1 u₁ = i := by simp [e1, σ1]
  have he1_u2_ne : e1 u₂ ≠ i := by
    rw [← he1_u1]; exact e1.injective.ne hu_ne.symm
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap (e1 u₂) j
  let e2 : extS ≃ Fin 4 := e1.trans σ2
  have he2_u1 : e2 u₁ = i := by
    simp [e2, σ2, he1_u1, Equiv.swap_apply_of_ne_of_ne he1_u2_ne.symm hij]
  have he2_u2 : e2 u₂ = j := by simp [e2, σ2]
  let B' : Module.Basis (Fin 4) K (Fin 4 → K) := B.reindex e2
  let eqv : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) := B'.equivFun
  refine ⟨eqv, ?_, ?_⟩
  · have : v₁ = B' i := by
      rw [← he2_u1]; simp [B', B, u₁]
    rw [this]; ext k; simp [eqv, Pi.single_apply, eq_comm]
  · have : v₂ = B' j := by
      rw [← he2_u2]; simp [B', B, u₂]
    rw [this]; ext k; simp [eqv, Pi.single_apply, eq_comm]

private lemma exists_linearEquiv_map_single {v : Fin 4 → K} (hv : v ≠ 0) (i : Fin 4) :
    ∃ e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K), e v = Pi.single i 1 := by
  have hlt : Module.finrank K (Submodule.span K ({v} : Set (Fin 4 → K))) <
      Module.finrank K (Fin 4 → K) := by
    rw [Module.finrank_fin_fun]
    exact (finrank_span_le_card ({v} : Set (Fin 4 → K))).trans_lt (by norm_num)
  have hne_top : Submodule.span K ({v} : Set (Fin 4 → K)) ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → K, w ∉ Submodule.span K ({v} : Set (Fin 4 → K)) := by
    by_contra hall; push Not at hall
    exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hpair : LinearIndependent K ![v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hwmem : w ∈ Submodule.span K ({v} : Set (Fin 4 → K)) := by
        rw [Submodule.mem_span_singleton]
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have h2 : g 1 • w = -(g 0 • v) := eq_neg_of_add_eq_zero_right hsum
        calc (-(g 1)⁻¹ * g 0) • v = (g 1)⁻¹ • (-(g 0 • v)) := by
              rw [smul_neg, ← mul_smul]; simp [neg_mul]
          _ = (g 1)⁻¹ • (g 1 • w) := by rw [← h2]
          _ = w := inv_smul_smul₀ h1 w
      exact hw hwmem
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hsum
      exact hsum.resolve_right hv
    intro k; fin_cases k <;> assumption
  let j : Fin 4 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  obtain ⟨e, he1, _⟩ := exists_linearEquiv_map_pair hpair i j hij
  exact ⟨e, he1⟩

private lemma toMatrix'_linearEquiv_det_ne_zero (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) :
    (LinearMap.toMatrix' e.toLinearMap).det ≠ 0 := by
  have hm : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : e.toLinearMap * e.symm.toLinearMap = 1 := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_one]
  intro hd
  have := congr_arg Matrix.det hm
  rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

private lemma exists_dual_matrix_of_linearEquiv (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) :
    ∃ A : Matrix (Fin 4) (Fin 4) K, A.det ≠ 0 ∧
      ∀ v : Fin 4 → K, A.transpose.adjugate.mulVec v = A.det • e v := by
  let B : Matrix (Fin 4) (Fin 4) K := LinearMap.toMatrix' e.toLinearMap
  have hBdet : B.det ≠ 0 := toMatrix'_linearEquiv_det_ne_zero e
  let A : Matrix (Fin 4) (Fin 4) K := B⁻¹.transpose
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    simpa using inv_ne_zero hBdet
  have hAadj : A.transpose.adjugate = A.det • B := by
    have hAt : A.transpose = B⁻¹ := by simp [A]
    rw [hAt]
    have h1' := Matrix.mul_adjugate B⁻¹
    have h2 := congr_arg (B * ·) h1'
    have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet)
    rw [← Matrix.mul_assoc, hBBinv, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    rw [← Matrix.det_transpose, hAt]
    exact h2
  refine ⟨A, hAdet, fun v ↦ ?_⟩
  rw [hAadj, Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- Generic `4 × 4` matrix of variables in `MvPolynomial (Fin 4 × Fin 4) K`. -/
private noncomputable def genMat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

private lemma eval_genMat (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    MvPolynomial.eval (Function.uncurry A) (genMat (K := K) i j) = A i j := by
  simp [genMat, Function.uncurry]

private lemma eval_genMat_det (A : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.eval (Function.uncurry A) (genMat (K := K)).det = A.det := by
  have h := RingHom.map_det (MvPolynomial.eval (Function.uncurry A)) (genMat (K := K))
  have hmat : (genMat (K := K)).map (MvPolynomial.eval (Function.uncurry A)) = A := by
    ext i j; exact eval_genMat A i j
  simpa [hmat] using h

/-- Polynomial matrix `adjugate (genMatᵀ)` acting on dual vectors `q`: at any invertible `A`,
evaluating at `A` gives `A.det • (A⁻¹)ᵀ q`. -/
private noncomputable def genDualMat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) K) :=
  (genMat (K := K)).transpose.adjugate

private lemma eval_genDualMat (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    MvPolynomial.eval (Function.uncurry A) (genDualMat (K := K) i j) =
      A.transpose.adjugate i j := by
  have h := RingHom.map_adjugate (MvPolynomial.eval (Function.uncurry A))
    (genMat (K := K)).transpose
  have hmat : ((genMat (K := K)).transpose.map (MvPolynomial.eval (Function.uncurry A))) =
      A.transpose := by
    ext r c; exact eval_genMat A c r
  have h' : ((genMat (K := K)).transpose.adjugate.map (MvPolynomial.eval (Function.uncurry A))) =
      A.transpose.adjugate := by
    simpa [RingHom.mapMatrix_apply, hmat] using h
  exact congr_fun (congr_fun h' i) j

private noncomputable def genMulVec (v : Fin 4 → K) (i : Fin 4) :
    MvPolynomial (Fin 4 × Fin 4) K :=
  ∑ j : Fin 4, genMat i j * MvPolynomial.C (v j)

private noncomputable def genDualMulVec (q : Fin 4 → K) (i : Fin 4) :
    MvPolynomial (Fin 4 × Fin 4) K :=
  ∑ j : Fin 4, genDualMat i j * MvPolynomial.C (q j)

private lemma eval_genMulVec (A : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) (i : Fin 4) :
    MvPolynomial.eval (Function.uncurry A) (genMulVec v i) = (A.mulVec v) i := by
  simp [genMulVec, Matrix.mulVec, dotProduct, eval_genMat]

private lemma eval_genDualMulVec (A : Matrix (Fin 4) (Fin 4) K) (q : Fin 4 → K) (i : Fin 4) :
    MvPolynomial.eval (Function.uncurry A) (genDualMulVec q i) =
      (A.transpose.adjugate.mulVec q) i := by
  simp [genDualMulVec, Matrix.mulVec, dotProduct, eval_genDualMat]

private lemma dotProduct_mulVec_adjugate (A : Matrix (Fin 4) (Fin 4) K) (p q : Fin 4 → K) :
    dotProduct (A.mulVec p) (A.transpose.adjugate.mulVec q) = A.det * dotProduct p q := by
  calc dotProduct (A.mulVec p) (A.transpose.adjugate.mulVec q)
      = dotProduct (A.transpose.adjugate.mulVec q) (A.mulVec p) := dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul (A.transpose.adjugate.mulVec q) A) p :=
        Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (A.transpose.mulVec (A.transpose.adjugate.mulVec q)) p := by
        rw [Matrix.mulVec_transpose]
    _ = dotProduct p ((A.transpose * A.transpose.adjugate).mulVec q) := by
        rw [Matrix.mulVec_mulVec, dotProduct_comm]
    _ = dotProduct p ((A.transpose.det • (1 : Matrix (Fin 4) (Fin 4) K)).mulVec q) := by
        rw [Matrix.mul_adjugate]
    _ = A.det * dotProduct p q := by
        rw [Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul]

private lemma exists_matrix_good_pair_pq {p q : Fin 4 → K} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ A : Matrix (Fin 4) (Fin 4) K, A.det ≠ 0 ∧
      (A.mulVec p) 3 * (A.transpose.adjugate.mulVec q) 1 +
        (A.mulVec p) 0 * (A.transpose.adjugate.mulVec q) 2 ≠ 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_single hp 0
  let A₀ : Matrix (Fin 4) (Fin 4) K := LinearMap.toMatrix' e.toLinearMap
  have hA₀_det : A₀.det ≠ 0 := toMatrix'_linearEquiv_det_ne_zero e
  have hA₀p : A₀.mulVec p = Pi.single 0 1 := by
    rw [LinearMap.toMatrix'_mulVec]; exact he
  let q' : Fin 4 → K := A₀.transpose.adjugate.mulVec q
  have hq'_ne : q' ≠ 0 := by
    intro h0
    have h1 := congr_arg (A₀.transpose.mulVec) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero, smul_eq_zero] at h1
    exact hq (h1.resolve_left hA₀_det)
  by_cases h123 : q' 1 ≠ 0 ∨ q' 2 ≠ 0 ∨ q' 3 ≠ 0
  · have hperm : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ q' (σ.symm 2) ≠ 0 := by
      rcases h123 with h1 | h2 | h3
      · exact ⟨Equiv.swap 1 2, by decide, by simpa using h1⟩
      · exact ⟨Equiv.refl _, rfl, by simpa using h2⟩
      · exact ⟨Equiv.swap 3 2, by decide, by simpa using h3⟩
    obtain ⟨σ, hσ0, hqσ⟩ := hperm
    let eP : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) := LinearEquiv.funCongrLeft K K σ.symm
    let P : Matrix (Fin 4) (Fin 4) K := LinearMap.toMatrix' eP.toLinearMap
    have hPdet : P.det ≠ 0 := toMatrix'_linearEquiv_det_ne_zero eP
    have hPmulVec : ∀ v : Fin 4 → K, P.mulVec v = fun i ↦ v (σ.symm i) := by
      intro v; rw [LinearMap.toMatrix'_mulVec]; rfl
    have hPPt : P * P.transpose = 1 := by
      ext i j
      have hPij : ∀ a b : Fin 4, P a b = if σ.symm a = b then 1 else 0 := by
        intro a b
        have := congr_fun (hPmulVec (Pi.single b 1)) a
        simpa [Matrix.mulVec_single, Pi.single_apply, eq_comm] using this
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hPij, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Equiv.apply_eq_iff_eq]
    let A : Matrix (Fin 4) (Fin 4) K := P * A₀
    have hAdet : A.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hPdet hA₀_det
    have hAp : A.mulVec p = Pi.single 0 1 := by
      rw [← Matrix.mulVec_mulVec, hA₀p, hPmulVec]
      ext i
      simp [Pi.single_apply, Equiv.symm_apply_eq, hσ0]
    have hPadj : P.transpose.adjugate = P.det • P := by
      have h2 := Matrix.mul_adjugate P.transpose
      rw [Matrix.det_transpose] at h2
      have h3 := congr_arg (P * ·) h2
      simp only [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one] at h3
      rw [hPPt, Matrix.one_mul] at h3
      exact h3
    have hAq : A.transpose.adjugate.mulVec q = P.det • (P.mulVec q') := by
      rw [Matrix.transpose_mul, Matrix.adjugate_mul_distrib, hPadj, Matrix.smul_mul,
        Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    refine ⟨A, hAdet, ?_⟩
    rw [hAp, hAq, hPmulVec]
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add,
      Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hPdet hqσ
  · push Not at h123
    have hq0 : q' 0 ≠ 0 := by
      intro h0; apply hq'_ne; ext i; fin_cases i
      · exact h0
      · exact h123.1
      · exact h123.2.1
      · exact h123.2.2
    let E : Matrix (Fin 4) (Fin 4) K := 1 + Matrix.single 0 2 1
    let Einv : Matrix (Fin 4) (Fin 4) K := 1 - Matrix.single 0 2 1
    have hEEinv : E * Einv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E, Einv, Matrix.mul_apply, Matrix.single, Fin.sum_univ_four]
    have hEdet : E.det = 1 := by
      rw [det_fin4]; simp [E, Matrix.single]
    let A : Matrix (Fin 4) (Fin 4) K := E * A₀
    have hAdet : A.det ≠ 0 := by rw [Matrix.det_mul, hEdet, one_mul]; exact hA₀_det
    have hAp : A.mulVec p = Pi.single 0 1 := by
      rw [← Matrix.mulVec_mulVec, hA₀p]
      ext i; fin_cases i <;>
        simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.single]
    have hEadj : E.transpose.adjugate = Einv.transpose := by
      have h1 := Matrix.mul_adjugate E.transpose
      rw [Matrix.det_transpose, hEdet, one_smul] at h1
      have h2 : Einv.transpose * E.transpose = 1 := by
        rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
      calc E.transpose.adjugate = (Einv.transpose * E.transpose) * E.transpose.adjugate := by
            rw [h2, Matrix.one_mul]
        _ = Einv.transpose * (E.transpose * E.transpose.adjugate) := Matrix.mul_assoc _ _ _
        _ = Einv.transpose := by rw [h1, Matrix.mul_one]
    have hAq : A.transpose.adjugate.mulVec q = Einv.transpose.mulVec q' := by
      rw [Matrix.transpose_mul, Matrix.adjugate_mul_distrib, hEadj, Matrix.mulVec_mulVec]
    refine ⟨A, hAdet, ?_⟩
    rw [hAp, hAq]
    have h2 : (Einv.transpose.mulVec q') 2 = -q' 0 := by
      simp [Einv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.single, h123.2.1]
    simp [h2, hq0]

/-- Map-returning form of the Klein–stereographic projection: over any infinite field `K`, any two
finite point/plane sets `P, Q` in `ℙ³(K)` admit injective maps `mapP, mapQ` into `ProjLine K`
sending `P` and `Q` to pairwise-skew families of lines such that `(mapP p).Meets (mapQ q)` iff
`p.orthogonal q`. -/
theorem exists_skew_projLines_maps_of_point_plane [Infinite K]
    (P Q : Finset (ℙ K (Fin 4 → K))) :
    ∃ (mapP mapQ : ℙ K (Fin 4 → K) → ProjLine K),
      Set.InjOn mapP P ∧ Set.InjOn mapQ Q ∧
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ¬ (mapP p₁).Meets (mapP p₂)) ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ¬ (mapQ q₁).Meets (mapQ q₂)) ∧
      (∀ p ∈ P, ∀ q ∈ Q, (mapP p).Meets (mapQ q) ↔ p.orthogonal q) := by
  classical
  let repP (p : ℙ K (Fin 4 → K)) : Fin 4 → K := p.rep
  let repQ (q : ℙ K (Fin 4 → K)) : Fin 4 → K := q.rep
  have hrepP_ne : ∀ p : ℙ K (Fin 4 → K), repP p ≠ 0 := Projectivization.rep_ne_zero
  have hrepQ_ne : ∀ q : ℙ K (Fin 4 → K), repQ q ≠ 0 := Projectivization.rep_ne_zero
  have hli_of_ne : ∀ {x y : ℙ K (Fin 4 → K)}, x ≠ y → LinearIndependent K ![x.rep, y.rep] := by
    intro x y hxy
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • x.rep + g 1 • y.rep = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hmk : y = x := by
        rw [← Projectivization.mk_rep y, ← Projectivization.mk_rep x,
          Projectivization.mk_eq_mk_iff']
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have h2 : g 1 • y.rep = -(g 0 • x.rep) := eq_neg_of_add_eq_zero_right hsum
        calc (-(g 1)⁻¹ * g 0) • x.rep = (g 1)⁻¹ • (-(g 0 • x.rep)) := by
              rw [smul_neg, ← mul_smul]; simp [neg_mul]
          _ = (g 1)⁻¹ • (g 1 • y.rep) := by rw [← h2]
          _ = y.rep := inv_smul_smul₀ h1 _
      exact hxy hmk.symm
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hsum
      exact hsum.resolve_right (Projectivization.rep_ne_zero x)
    intro i; fin_cases i <;> assumption
  let polyDet : MvPolynomial (Fin 4 × Fin 4) K := (genMat (K := K)).det
  have hpolyDet : polyDet ≠ 0 := by
    intro h0
    have := congr_arg (MvPolynomial.eval (Function.uncurry (1 : Matrix (Fin 4) (Fin 4) K))) h0
    rw [eval_genMat_det, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  let polyP0 : MvPolynomial (Fin 4 × Fin 4) K := ∏ p ∈ P, genMulVec (repP p) 0
  have hpolyP0 : polyP0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ ?_
    obtain ⟨e, he⟩ := exists_linearEquiv_map_single (hrepP_ne p) 0
    let A := LinearMap.toMatrix' e.toLinearMap
    have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h0
    have hAp : A.mulVec (repP p) = Pi.single 0 1 := by
      rw [LinearMap.toMatrix'_mulVec]; exact he
    rw [eval_genMulVec, hAp, map_zero] at hval
    simp at hval
  let polyQ13 : MvPolynomial (Fin 4 × Fin 4) K :=
    ∏ q ∈ Q, (genDualMulVec (repQ q) 1 * genDualMulVec (repQ q) 3)
  have hpolyQ13 : polyQ13 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q _ h0 ↦ ?_
    rcases mul_eq_zero.mp h0 with h1 | h3
    · obtain ⟨e, he⟩ := exists_linearEquiv_map_single (hrepQ_ne q) 1
      obtain ⟨A, hAdet, hA⟩ := exists_dual_matrix_of_linearEquiv e
      have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h1
      rw [eval_genDualMulVec, hA, he, map_zero] at hval
      exact hAdet (by simpa using hval)
    · obtain ⟨e, he⟩ := exists_linearEquiv_map_single (hrepQ_ne q) 3
      obtain ⟨A, hAdet, hA⟩ := exists_dual_matrix_of_linearEquiv e
      have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h3
      rw [eval_genDualMulVec, hA, he, map_zero] at hval
      exact hAdet (by simpa using hval)
  let polyPP : MvPolynomial (Fin 4 × Fin 4) K :=
    ∏ x ∈ P.offDiag,
      ((genMulVec (repP x.1) 0 * genMulVec (repP x.2) 1 -
          genMulVec (repP x.1) 1 * genMulVec (repP x.2) 0 +
        genMulVec (repP x.1) 2 * genMulVec (repP x.2) 3 -
          genMulVec (repP x.1) 3 * genMulVec (repP x.2) 2) *
       (genMulVec (repP x.1) 0 * genMulVec (repP x.2) 3 -
          genMulVec (repP x.1) 3 * genMulVec (repP x.2) 0))
  have hpolyPP : polyPP ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ⟨p₁, p₂⟩ hx h0 ↦ ?_
    have hne : p₁ ≠ p₂ := (Finset.mem_offDiag.mp hx).2.2
    have hli := hli_of_ne hne
    rcases mul_eq_zero.mp h0 with h1 | h2
    · obtain ⟨e, he1, he2⟩ := exists_linearEquiv_map_pair hli 0 1 (by decide)
      let A := LinearMap.toMatrix' e.toLinearMap
      have hA1 : A.mulVec (repP p₁) = Pi.single 0 1 := by
        rw [LinearMap.toMatrix'_mulVec]; exact he1
      have hA2 : A.mulVec (repP p₂) = Pi.single 1 1 := by
        rw [LinearMap.toMatrix'_mulVec]; exact he2
      have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h1
      simp only [map_sub, map_add, map_mul, eval_genMulVec, hA1, hA2, map_zero] at hval
      simp at hval
    · obtain ⟨e, he1, he2⟩ := exists_linearEquiv_map_pair hli 0 3 (by decide)
      let A := LinearMap.toMatrix' e.toLinearMap
      have hA1 : A.mulVec (repP p₁) = Pi.single 0 1 := by
        rw [LinearMap.toMatrix'_mulVec]; exact he1
      have hA2 : A.mulVec (repP p₂) = Pi.single 3 1 := by
        rw [LinearMap.toMatrix'_mulVec]; exact he2
      have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h2
      simp only [map_sub, map_mul, eval_genMulVec, hA1, hA2, map_zero] at hval
      simp at hval
  let polyQQ : MvPolynomial (Fin 4 × Fin 4) K :=
    ∏ x ∈ Q.offDiag,
      ((genDualMulVec (repQ x.1) 0 * genDualMulVec (repQ x.2) 1 -
          genDualMulVec (repQ x.1) 1 * genDualMulVec (repQ x.2) 0 +
        genDualMulVec (repQ x.1) 2 * genDualMulVec (repQ x.2) 3 -
          genDualMulVec (repQ x.1) 3 * genDualMulVec (repQ x.2) 2) *
       (genDualMulVec (repQ x.1) 2 * genDualMulVec (repQ x.2) 1 -
          genDualMulVec (repQ x.1) 1 * genDualMulVec (repQ x.2) 2))
  have hpolyQQ : polyQQ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ⟨q₁, q₂⟩ hx h0 ↦ ?_
    have hne : q₁ ≠ q₂ := (Finset.mem_offDiag.mp hx).2.2
    have hli := hli_of_ne hne
    rcases mul_eq_zero.mp h0 with h1 | h2
    · obtain ⟨e, he1, he2⟩ := exists_linearEquiv_map_pair hli 0 1 (by decide)
      obtain ⟨A, hAdet, hA⟩ := exists_dual_matrix_of_linearEquiv e
      have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h1
      simp only [map_sub, map_add, map_mul, eval_genDualMulVec, hA, map_zero] at hval
      dsimp only [repQ] at hval
      rw [he1, he2] at hval
      have : A.det * A.det = 0 := by simpa using hval
      exact mul_ne_zero hAdet hAdet this
    · obtain ⟨e, he1, he2⟩ := exists_linearEquiv_map_pair hli 2 1 (by decide)
      obtain ⟨A, hAdet, hA⟩ := exists_dual_matrix_of_linearEquiv e
      have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h2
      simp only [map_sub, map_mul, eval_genDualMulVec, hA, map_zero] at hval
      dsimp only [repQ] at hval
      rw [he1, he2] at hval
      have : A.det * A.det = 0 := by simpa using hval
      exact mul_ne_zero hAdet hAdet this
  let polyPQ : MvPolynomial (Fin 4 × Fin 4) K :=
    ∏ x ∈ P ×ˢ Q,
      (genMulVec (repP x.1) 3 * genDualMulVec (repQ x.2) 1 +
        genMulVec (repP x.1) 0 * genDualMulVec (repQ x.2) 2)
  have hpolyPQ : polyPQ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ⟨p, q⟩ _ h0 ↦ ?_
    obtain ⟨A, -, hne⟩ := exists_matrix_good_pair_pq (hrepP_ne p) (hrepQ_ne q)
    have hval := congr_arg (MvPolynomial.eval (Function.uncurry A)) h0
    simp only [map_add, map_mul, eval_genMulVec, eval_genDualMulVec, map_zero] at hval
    exact hne hval
  let polyAll : MvPolynomial (Fin 4 × Fin 4) K :=
    polyDet * polyP0 * polyQ13 * polyPP * polyQQ * polyPQ
  have hpolyAll : polyAll ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpolyDet hpolyP0)
      hpolyQ13) hpolyPP) hpolyQQ) hpolyPQ
  have hex : ∃ f : Fin 4 × Fin 4 → K, MvPolynomial.eval f polyAll ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpolyAll (MvPolynomial.funext fun f ↦ by rw [hall f, map_zero])
  obtain ⟨f, hf⟩ := hex
  let A : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ f (i, j)
  have hfA : Function.uncurry A = f := by ext ⟨i, j⟩; rfl
  rw [← hfA] at hf
  have hAdet : A.det ≠ 0 := by
    intro h0; apply hf; simp [polyAll, polyDet, eval_genMat_det, h0]
  have hP0 : ∀ p ∈ P, (A.mulVec (repP p)) 0 ≠ 0 := by
    intro p hp h0; apply hf
    have hprod : MvPolynomial.eval (Function.uncurry A) polyP0 = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hp (by rw [eval_genMulVec, h0])
    simp [polyAll, hprod]
  have hQ1 : ∀ q ∈ Q, (A.transpose.adjugate.mulVec (repQ q)) 1 ≠ 0 := by
    intro q hq h0; apply hf
    have hprod : MvPolynomial.eval (Function.uncurry A) polyQ13 = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hq (by simp [eval_genDualMulVec, h0])
    simp [polyAll, hprod]
  have hQ3 : ∀ q ∈ Q, (A.transpose.adjugate.mulVec (repQ q)) 3 ≠ 0 := by
    intro q hq h0; apply hf
    have hprod : MvPolynomial.eval (Function.uncurry A) polyQ13 = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hq (by simp [eval_genDualMulVec, h0])
    simp [polyAll, hprod]
  -- Define the maps p ↦ L_p and q ↦ M_q
  let mapP (p : ℙ K (Fin 4 → K)) : ProjLine K :=
    if h : p ∈ P then ProjLine.ofBasis (linearIndependent_kleinU (hP0 p h))
    else ProjLine.ofBasis (linearIndependent_kleinU (p := Pi.single 0 1) (by simp))
  let mapQ (q : ℙ K (Fin 4 → K)) : ProjLine K :=
    if h : q ∈ Q then ProjLine.ofBasis (linearIndependent_kleinW (hQ1 q h) (hQ3 q h))
    else ProjLine.ofBasis (linearIndependent_kleinW (q := Pi.single 1 1 + Pi.single 3 1)
      (by simp) (by simp))
  have hskewP : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ¬ (mapP p₁).Meets (mapP p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [mapP, hp₁, hp₂, ↓reduceDIte, ProjLine.meets_ofBasis_iff, det_kleinU_kleinU]
    have hprod_ne : MvPolynomial.eval (Function.uncurry A) polyPP ≠ 0 := fun h0 ↦
      hf (by simp [polyAll, h0])
    have hfac := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at hprod_ne)
      (p₁, p₂) (Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne⟩)
    simp only [map_mul, map_sub, map_add, eval_genMulVec] at hfac
    have ha1 := hP0 p₁ hp₁; have ha2 := hP0 p₂ hp₂
    intro h0
    have h0' : (A.mulVec (repP p₁) 0 ^ 2 * A.mulVec (repP p₂) 0 ^ 2) *
        ((A.mulVec (repP p₁) 0 * A.mulVec (repP p₂) 1 -
          A.mulVec (repP p₁) 1 * A.mulVec (repP p₂) 0 +
          A.mulVec (repP p₁) 2 * A.mulVec (repP p₂) 3 -
          A.mulVec (repP p₁) 3 * A.mulVec (repP p₂) 2) *
         (A.mulVec (repP p₁) 0 * A.mulVec (repP p₂) 3 -
          A.mulVec (repP p₁) 3 * A.mulVec (repP p₂) 0)) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h0' with hsq | hrest
    · exact mul_ne_zero (pow_ne_zero 2 ha1) (pow_ne_zero 2 ha2) hsq
    · exact hfac hrest
  have hskewQ : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ¬ (mapQ q₁).Meets (mapQ q₂) := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [mapQ, hq₁, hq₂, ↓reduceDIte, ProjLine.meets_ofBasis_iff, det_kleinW_kleinW]
    have hprod_ne : MvPolynomial.eval (Function.uncurry A) polyQQ ≠ 0 := fun h0 ↦
      hf (by simp [polyAll, h0])
    have hfac := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at hprod_ne)
      (q₁, q₂) (Finset.mem_offDiag.mpr ⟨hq₁, hq₂, hne⟩)
    simp only [map_mul, map_sub, map_add, eval_genDualMulVec] at hfac
    have hd1 := hQ3 q₁ hq₁; have hd2 := hQ3 q₂ hq₂
    intro h0
    have h0' : (A.transpose.adjugate.mulVec (repQ q₁) 3 ^ 2 *
        A.transpose.adjugate.mulVec (repQ q₂) 3 ^ 2) *
        ((A.transpose.adjugate.mulVec (repQ q₁) 0 * A.transpose.adjugate.mulVec (repQ q₂) 1 -
          A.transpose.adjugate.mulVec (repQ q₁) 1 * A.transpose.adjugate.mulVec (repQ q₂) 0 +
          A.transpose.adjugate.mulVec (repQ q₁) 2 * A.transpose.adjugate.mulVec (repQ q₂) 3 -
          A.transpose.adjugate.mulVec (repQ q₁) 3 * A.transpose.adjugate.mulVec (repQ q₂) 2) *
         (A.transpose.adjugate.mulVec (repQ q₁) 2 * A.transpose.adjugate.mulVec (repQ q₂) 1 -
          A.transpose.adjugate.mulVec (repQ q₁) 1 *
            A.transpose.adjugate.mulVec (repQ q₂) 2)) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp h0' with hsq | hrest
    · exact mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2) hsq
    · exact hfac hrest
  have hmeetsPQ : ∀ p ∈ P, ∀ q ∈ Q, (mapP p).Meets (mapQ q) ↔ p.orthogonal q := by
    intro p hp q hq
    simp only [mapP, mapQ, hp, hq, ↓reduceDIte, ProjLine.meets_ofBasis_iff, det_kleinU_kleinW]
    have hprod_ne : MvPolynomial.eval (Function.uncurry A) polyPQ ≠ 0 := fun h0 ↦
      hf (by simp [polyAll, h0])
    have hfac := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at hprod_ne)
      (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    simp only [map_add, map_mul, eval_genMulVec, eval_genDualMulVec] at hfac
    have hdot : (A.mulVec (repP p) 0 * A.transpose.adjugate.mulVec (repQ q) 0 +
        A.mulVec (repP p) 1 * A.transpose.adjugate.mulVec (repQ q) 1 +
        A.mulVec (repP p) 2 * A.transpose.adjugate.mulVec (repQ q) 2 +
        A.mulVec (repP p) 3 * A.transpose.adjugate.mulVec (repQ q) 3) =
        A.det * dotProduct (repP p) (repQ q) := by
      simpa [dotProduct, Fin.sum_univ_four] using dotProduct_mulVec_adjugate A (repP p) (repQ q)
    rw [hdot]
    have horth : p.orthogonal q ↔ dotProduct (repP p) (repQ q) = 0 := by
      have hp' := Projectivization.mk_rep p
      have hq' := Projectivization.mk_rep q
      conv_lhs => rw [← hp', ← hq']
      rw [Projectivization.orthogonal_mk]
    rw [horth]
    have hpre : A.mulVec (repP p) 0 ^ 2 * A.transpose.adjugate.mulVec (repQ q) 3 ^ 2 *
        (A.mulVec (repP p) 3 * A.transpose.adjugate.mulVec (repQ q) 1 +
          A.mulVec (repP p) 0 * A.transpose.adjugate.mulVec (repQ q) 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hP0 p hp)) (pow_ne_zero 2 (hQ3 q hq))) hfac
    rw [mul_eq_zero, or_iff_right hpre, mul_eq_zero, or_iff_right hAdet]
  have hinjP : Set.InjOn mapP P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    by_contra hne
    exact hskewP p₁ hp₁ p₂ hp₂ hne (heq ▸ ProjLine.meets_self _)
  have hinjQ : Set.InjOn mapQ Q := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    by_contra hne
    exact hskewQ q₁ hq₁ q₂ hq₂ hne (heq ▸ ProjLine.meets_self _)
  exact ⟨mapP, mapQ, hinjP, hinjQ, hskewP, hskewQ, hmeetsPQ⟩

/-- **Klein–stereographic projection theorem**: over any infinite field `K`, any two finite
point/plane sets `P, Q` in `ℙ³(K)` with at most `k` points of `P` on any projective line can be
mapped by the Klein–stereographic construction (after a generic `GL₄(K)` change of coordinates) to
two families `𝒜, ℬ` of pairwise-skew projective lines in `ℙ³(K)` preserving cardinality, incidences,
and pairwise common-neighbor collinearity bounds. -/
theorem exists_skew_projLines_of_point_plane [Infinite K]
    (P Q : Finset (ℙ K (Fin 4 → K))) (k : ℕ)
    (hk : ∀ L : Finset (ℙ K (Fin 4 → K)), L ⊆ P → IsCollinear (L : Set (ℙ K (Fin 4 → K))) →
      #L ≤ k) :
    ∃ (𝒜 ℬ : Finset (ProjLine K)),
      #𝒜 = #P ∧ #ℬ = #Q ∧
      (∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂) ∧
      (∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂) ∧
      (∀ [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2]
         [DecidablePred fun x : ℙ K (Fin 4 → K) × ℙ K (Fin 4 → K) ↦ x.1.orthogonal x.2],
        #{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2} = #{x ∈ P ×ˢ Q | x.1.orthogonal x.2}) ∧
      (∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ →
        ∀ [DecidablePred fun L : ProjLine K ↦ L.Meets M₁ ∧ L.Meets M₂],
        #{L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂} ≤ k) := by
  classical
  obtain ⟨mapP, mapQ, hinjP, hinjQ, hskewP, hskewQ, hmeetsPQ⟩ :=
    exists_skew_projLines_maps_of_point_plane P Q
  let repQ (q : ℙ K (Fin 4 → K)) : Fin 4 → K := q.rep
  have hli_of_ne : ∀ {x y : ℙ K (Fin 4 → K)}, x ≠ y → LinearIndependent K ![x.rep, y.rep] := by
    intro x y hxy
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • x.rep + g 1 • y.rep = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hmk : y = x := by
        rw [← Projectivization.mk_rep y, ← Projectivization.mk_rep x,
          Projectivization.mk_eq_mk_iff']
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have h2 : g 1 • y.rep = -(g 0 • x.rep) := eq_neg_of_add_eq_zero_right hsum
        calc (-(g 1)⁻¹ * g 0) • x.rep = (g 1)⁻¹ • (-(g 0 • x.rep)) := by
              rw [smul_neg, ← mul_smul]; simp [neg_mul]
          _ = (g 1)⁻¹ • (g 1 • y.rep) := by rw [← h2]
          _ = y.rep := inv_smul_smul₀ h1 _
      exact hxy hmk.symm
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hsum
      exact hsum.resolve_right (Projectivization.rep_ne_zero x)
    intro i; fin_cases i <;> assumption
  let 𝒜 : Finset (ProjLine K) := P.image mapP
  let ℬ : Finset (ProjLine K) := Q.image mapQ
  refine ⟨𝒜, ℬ, Finset.card_image_of_injOn hinjP, Finset.card_image_of_injOn hinjQ,
    ?_, ?_, ?_, ?_⟩
  · intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hL₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hL₂
    exact hskewP p₁ hp₁ p₂ hp₂ (fun h ↦ hne (congr_arg mapP h))
  · intro M₁ hM₁ M₂ hM₂ hne
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hM₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hM₂
    exact hskewQ q₁ hq₁ q₂ hq₂ (fun h ↦ hne (congr_arg mapQ h))
  · intro _ _
    refine Finset.card_bij (fun x _ ↦ (mapP x.1, mapQ x.2)) ?_ ?_ ?_ |>.symm
    · rintro ⟨p, q⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨Finset.mem_image_of_mem _ hx.1.1, Finset.mem_image_of_mem _ hx.1.2⟩,
        (hmeetsPQ p hx.1.1 q hx.1.2).mpr hx.2⟩
    · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hinjP h₁.1.1 h₂.1.1 heq.1) (hinjQ h₁.1.2 h₂.1.2 heq.2)
    · rintro ⟨L, M⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx.1.1
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx.1.2
      exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩,
        (hmeetsPQ p hp q hq).mp hx.2⟩, rfl⟩
  · intro M₁ hM₁ M₂ hM₂ hne _
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hM₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hM₂
    have hqne : q₁ ≠ q₂ := fun h ↦ hne (congr_arg mapQ h)
    let S : Finset (ℙ K (Fin 4 → K)) := {p ∈ P | p.orthogonal q₁ ∧ p.orthogonal q₂}
    have hcard_eq : #{L ∈ 𝒜 | L.Meets (mapQ q₁) ∧ L.Meets (mapQ q₂)} = #S := by
      refine (Finset.card_bij (fun p _ ↦ mapP p) ?_ ?_ ?_).symm
      · intro p hp
        simp only [S, Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_image_of_mem _ hp.1,
          (hmeetsPQ p hp.1 q₁ hq₁).mpr hp.2.1, (hmeetsPQ p hp.1 q₂ hq₂).mpr hp.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact hinjP (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
      · intro L hL
        simp only [Finset.mem_filter] at hL
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL.1
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, (hmeetsPQ p hp q₁ hq₁).mp hL.2.1,
          (hmeetsPQ p hp q₂ hq₂).mp hL.2.2⟩, rfl⟩
    rw [hcard_eq]
    refine hk S (Finset.filter_subset _ P) ?_
    let φ : (Fin 4 → K) →ₗ[K] (K × K) :=
      LinearMap.prod
        { toFun := fun v ↦ dotProduct v (repQ q₁)
          map_add' := fun u v ↦ add_dotProduct u v _
          map_smul' := fun c v ↦ by simp [smul_dotProduct] }
        { toFun := fun v ↦ dotProduct v (repQ q₂)
          map_add' := fun u v ↦ add_dotProduct u v _
          map_smul' := fun c v ↦ by simp [smul_dotProduct] }
    let W : Submodule K (Fin 4 → K) := LinearMap.ker φ
    refine ⟨W.projectivization, inferInstance, ?_, ?_⟩
    · rw [Subspace.submodule.apply_symm_apply]
      have hsurj : Function.Surjective φ := by
        obtain ⟨e, he1, he2⟩ := exists_linearEquiv_map_pair (hli_of_ne hqne) 0 1 (by decide)
        let B := LinearMap.toMatrix' e.toLinearMap
        have hB1 : B.mulVec (repQ q₁) = Pi.single 0 1 := by
          rw [LinearMap.toMatrix'_mulVec]; exact he1
        have hB2 : B.mulVec (repQ q₂) = Pi.single 1 1 := by
          rw [LinearMap.toMatrix'_mulVec]; exact he2
        intro ⟨a, b⟩
        let u : Fin 4 → K := a • Pi.single 0 1 + b • Pi.single 1 1
        refine ⟨B.transpose.mulVec u, ?_⟩
        have hdot1 : dotProduct (B.transpose.mulVec u) (repQ q₁) = a := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm, hB1]
          simp [u, dotProduct, Fin.sum_univ_four]
        have hdot2 : dotProduct (B.transpose.mulVec u) (repQ q₂) = b := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm, hB2]
          simp [u, dotProduct, Fin.sum_univ_four]
        exact Prod.ext hdot1 hdot2
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
        Module.finrank_self, Module.finrank_fin_fun] at hrk
      change Module.finrank K (LinearMap.ker φ) ≤ 2
      omega
    · intro p hp
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hp
      induction p using Projectivization.ind with | h v hv =>
      simp only [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
      have h1 : dotProduct v (repQ q₁) = 0 := by
        have := hp.2.1; rw [← Projectivization.mk_rep q₁, Projectivization.orthogonal_mk] at this
        exact this
      have h2 : dotProduct v (repQ q₂) = 0 := by
        have := hp.2.2; rw [← Projectivization.mk_rep q₂, Projectivization.orthogonal_mk] at this
        exact this
      exact Prod.ext h1 h2

end KleinMap

/-! ### Field extension lift and balanced large-characteristic partitioning reduction -/

section Reduction

universe u

private def mapFin4 (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (Fin 4 → F) →ₛₗ[algebraMap F K] (Fin 4 → K) where
  toFun v i := algebraMap F K (v i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul _ _ _

private lemma mapFin4_injective (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Injective (mapFin4 F K) :=
  fun _ _ h ↦ funext fun i ↦ (algebraMap F K).injective (congr_fun h i)

private lemma map_mapFin4_injective (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Injective (Projectivization.map (mapFin4 F K) (mapFin4_injective F K)) := by
  intro x y hxy
  induction x using Projectivization.ind with | h u hu =>
  induction y using Projectivization.ind with | h v hv =>
  rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at hxy
  obtain ⟨c, hc⟩ := hxy
  have hv_ex : ∃ i : Fin 4, v i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hv_ex
  have hc_eq : c = algebraMap F K (u i₀ / v i₀) := by
    have h0 := congr_fun hc i₀
    simp only [Pi.smul_apply, smul_eq_mul, mapFin4, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hvi0 : algebraMap F K (v i₀) ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hi₀
    rw [map_div₀]
    exact eq_div_of_mul_eq hvi0 h0
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨u i₀ / v i₀, funext fun j ↦ (algebraMap F K).injective ?_⟩
  have hj := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul, mapFin4, LinearMap.coe_mk, AddHom.coe_mk,
    hc_eq] at hj
  simpa [map_mul] using hj

private lemma isCollinear_of_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    {S : Set (ℙ F (Fin 4 → F))}
    (hS : IsCollinear (Projectivization.map (mapFin4 F K) (mapFin4_injective F K) '' S)) :
    IsCollinear S := by
  let ι : (Fin 4 → F) → (Fin 4 → K) := mapFin4 F K
  have hι_inj : Function.Injective ι := mapFin4_injective F K
  let V : Submodule F (Fin 4 → F) := Submodule.span F {v : Fin 4 → F | ∃ h : v ≠ 0, mk F v h ∈ S}
  refine ⟨V.projectivization, inferInstance, ?_, ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]
    by_contra hgt
    push Not at hgt
    obtain ⟨M, _, hMrank, hSM⟩ := hS
    have hex3 : ∃ (v : Fin 3 → Fin 4 → F),
        (∀ i, ∃ h : v i ≠ 0, mk F (v i) h ∈ S) ∧ LinearIndependent F v := by
      let G : Set (Fin 4 → F) := {v | ∃ h : v ≠ 0, mk F v h ∈ S}
      obtain ⟨I, hIG, hIspan, hIli⟩ := exists_linearIndependent F G
      have hVeq : Submodule.span F I = V := hIspan
      let b := Module.Basis.span hIli
      have hfin : Finite I := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 F _)
      classical
      let _ : Fintype I := Fintype.ofFinite I
      have hcard_ge : 3 ≤ Fintype.card I := by
        have hfr := finrank_span_eq_card hIli
        rw [Subtype.range_coe, hVeq] at hfr
        have hceq : Fintype.card I = Module.finrank F V := hfr.symm
        omega
      obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcard_ge :
        Fintype.card (Fin 3) ≤ Fintype.card I)
      refine ⟨fun i ↦ (f i).1, fun i ↦ hIG (f i).2, hIli.comp f hf⟩
    obtain ⟨v, hvS, hvli⟩ := hex3
    have hKli : LinearIndependent K (fun i : Fin 3 ↦ ι (v i)) := by
      let T : (Fin 3 → F) →ₗ[F] (Fin 4 → F) := Fintype.linearCombination F v
      have hTinj : Function.Injective T := fun x y hxy ↦ funext fun i ↦ by
        have h0 : ∑ j : Fin 3, (x j - y j) • v j = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
          simpa [T, Fintype.linearCombination_apply] using hxy
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hvli (x - y) h0 i)
      obtain ⟨L, hLT⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hTinj)
      let M_L : Matrix (Fin 3) (Fin 4) F := LinearMap.toMatrix' L
      let M_T : Matrix (Fin 4) (Fin 3) F := LinearMap.toMatrix' T
      have hprod : M_L * M_T = 1 := by
        rw [← LinearMap.toMatrix'_comp, hLT, LinearMap.toMatrix'_id]
      have hprodK : (M_L.map (algebraMap F K)) * (M_T.map (algebraMap F K)) = 1 := by
        rw [← Matrix.map_mul, hprod, Matrix.map_one (algebraMap F K) (map_zero _) (map_one _)]
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hMT_entry : ∀ j : Fin 4, ∀ k : Fin 3, M_T j k = v k j := by
        intro j k
        simp [M_T, T, LinearMap.toMatrix'_apply, Fintype.linearCombination_apply,
          Pi.single_apply, Finset.sum_apply, apply_ite (fun f : Fin 4 → F ↦ f j)]
      have hmul : (M_T.map (algebraMap F K)).mulVec c = 0 := by
        ext j
        have hj := congr_fun hc j
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, Matrix.map_apply, hMT_entry, ι, mapFin4, LinearMap.coe_mk,
          AddHom.coe_mk] at hj ⊢
        simpa [mul_comm] using hj
      have hc0 : c = 0 := by
        calc c = (1 : Matrix (Fin 3) (Fin 3) K).mulVec c := (Matrix.one_mulVec c).symm
          _ = ((M_L.map (algebraMap F K)) * (M_T.map (algebraMap F K))).mulVec c := by rw [hprodK]
          _ = (M_L.map (algebraMap F K)).mulVec ((M_T.map (algebraMap F K)).mulVec c) :=
            (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      intro i; rw [hc0]; rfl
    have hmemM : ∀ i : Fin 3, ι (v i) ∈ M.submodule := by
      intro i
      obtain ⟨hvi0, hviS⟩ := hvS i
      have hι0 : ι (v i) ≠ 0 := fun h0 ↦ hvi0 (hι_inj (by
        have hzero : ι 0 = 0 := map_zero (mapFin4 F K)
        exact h0.trans hzero.symm))
      have hmkM : mk K (ι (v i)) hι0 ∈ M := by
        have := hSM ⟨mk F (v i) hvi0, hviS, rfl⟩
        simpa [Projectivization.map_mk, ι] using this
      exact (Subspace.mem_submodule_iff M hι0).mpr hmkM
    have hle2 : Module.finrank K (Submodule.span K (Set.range fun i : Fin 3 ↦ ι (v i))) ≤ 2 :=
      (Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmemM))).trans hMrank
    rw [finrank_span_eq_card hKli, Fintype.card_fin] at hle2
    omega
  · intro x hx
    induction x using Projectivization.ind with | h v hv =>
    simp only [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    exact Submodule.subset_span ⟨hv, hx⟩

private lemma finset_card_filter_union_left_le {α β : Type*} [DecidableEq α]
    (P : α × β → Prop) [DecidablePred P] (A₁ A₂ : Finset α) (B : Finset β) :
    #{x ∈ (A₁ ∪ A₂) ×ˢ B | P x} ≤
      #{x ∈ A₁ ×ˢ B | P x} + #{x ∈ A₂ ×ˢ B | P x} := by
  classical
  calc #{x ∈ (A₁ ∪ A₂) ×ˢ B | P x}
      = #{x ∈ (A₁ ×ˢ B) ∪ (A₂ ×ˢ B) | P x} := by rw [Finset.union_product]
    _ = #({x ∈ A₁ ×ˢ B | P x} ∪ {x ∈ A₂ ×ˢ B | P x}) := by rw [Finset.filter_union]
    _ ≤ #{x ∈ A₁ ×ˢ B | P x} + #{x ∈ A₂ ×ˢ B | P x} := Finset.card_union_le _ _

private lemma finset_card_filter_union_right_le {α β : Type*} [DecidableEq β]
    (P : α × β → Prop) [DecidablePred P] (A : Finset α) (B₁ B₂ : Finset β) :
    #{x ∈ A ×ˢ (B₁ ∪ B₂) | P x} ≤
      #{x ∈ A ×ˢ B₁ | P x} + #{x ∈ A ×ˢ B₂ | P x} := by
  classical
  calc #{x ∈ A ×ˢ (B₁ ∪ B₂) | P x}
      = #{x ∈ (A ×ˢ B₁) ∪ (A ×ˢ B₂) | P x} := by rw [Finset.product_union]
    _ = #({x ∈ A ×ˢ B₁ | P x} ∪ {x ∈ A ×ˢ B₂ | P x}) := by rw [Finset.filter_union]
    _ ≤ #{x ∈ A ×ˢ B₁ | P x} + #{x ∈ A ×ˢ B₂ | P x} := Finset.card_union_le _ _

private lemma finset_subadditive_partition {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf0 : f ∅ ≤ 0) (hfu : ∀ A B, f (A ∪ B) ≤ f A + f B)
    {B : ℝ} (hB : 0 ≤ B) {m : ℕ} :
    ∀ {t : ℕ} {S : Finset α}, #S ≤ t * m → (∀ T ⊆ S, #T ≤ m → f T ≤ B) → f S ≤ (t : ℝ) * B
  | 0, S, hcard, _ => by
    simp only [zero_mul, nonpos_iff_eq_zero, Finset.card_eq_zero] at hcard
    subst hcard; simpa using hf0
  | t + 1, S, hcard, hsmall => by
    by_cases hSm : #S ≤ m
    · exact (hsmall S Subset.rfl hSm).trans
        ((one_mul B).symm.trans_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos t) hB))
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt (not_le.mp hSm))
      have hsdiff : #(S \ T) ≤ t * m := by
        rw [Finset.card_sdiff_of_subset hTS, hTcard]; rw [Nat.succ_mul] at hcard; omega
      have hrec := finset_subadditive_partition hf0 hfu hB hsdiff
        fun U hUS hUm ↦ hsmall U (hUS.trans Finset.sdiff_subset) hUm
      calc f S = f (T ∪ (S \ T)) := by rw [Finset.union_sdiff_of_subset hTS]
        _ ≤ f T + f (S \ T) := hfu T (S \ T)
        _ ≤ B + (t : ℝ) * B := add_le_add (hsmall T hTS hTcard.le) hrec
        _ = ((t + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- Reduction of Rudnev's point–plane incidence theorem over arbitrary fields `F : Type u` to the
balanced (`#ℬ ≤ #𝒜`), algebraically closed, large-characteristic (`p = 0 ∨ M₀ * #𝒜 < p ^ 2`)
bipartite skew-line incidence bound in `ℙ³(K)`. -/
theorem rudnev_of_balanced_skew_lines (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hLines : ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
      (𝒜 ℬ : Finset (ProjLine K)) (k : ℕ),
      #ℬ ≤ #𝒜 → (p = 0 ∨ M₀ * #𝒜 < p ^ 2) →
      (∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂) →
      (∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂) →
      (∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ →
        ∀ [DecidablePred fun L : ProjLine K ↦ L.Meets M₁ ∧ L.Meets M₂],
        #{L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂} ≤ k) →
      ∀ [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2],
        (#{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2} : ℝ) ≤
          C₀ * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ) + (k : ℝ) * (#𝒜 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (P Q : Finset (ℙ F (Fin 4 → F))) (k : ℕ),
        #P ≤ #Q → (p ≠ 0 → #P < p ^ 2) →
        (∀ L : Finset (ℙ F (Fin 4 → F)), L ⊆ P → IsCollinear (L : Set (ℙ F (Fin 4 → F))) →
          #L ≤ k) →
        ∀ [DecidablePred fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ x.1.orthogonal x.2],
          (#{x ∈ P ×ˢ Q | x.1.orthogonal x.2} : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (k : ℝ) * (#Q : ℝ)) := by
  let C : ℝ := max (2 * (M₀ : ℝ) + 2) (4 * C₀ * (M₀ : ℝ))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro F _ p _ P Q k hPQ hpP hk _
  classical
  set R : ℝ := (#Q : ℝ) * Real.sqrt (#P : ℝ) + (k : ℝ) * (#Q : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  by_cases hPsmall : #P ≤ 4 * M₀
  · have htriv : (#{x ∈ P ×ˢ Q | x.1.orthogonal x.2} : ℝ) ≤ (#P : ℝ) * (#Q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product P Q)
    have hsqrtP : Real.sqrt (#P : ℝ) ≤ 2 * (M₀ : ℝ) + 2 := by
      have h1 : (#P : ℝ) ≤ (2 * (M₀ : ℝ) + 2) ^ 2 := by
        have hle : (#P : ℝ) ≤ 4 * (M₀ : ℝ) := by exact_mod_cast hPsmall
        have hM : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
        nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (M₀ : ℝ) + 2)]
      exact Real.sqrt_le_sqrt h1
    have hPmul : (#P : ℝ) ≤ (2 * (M₀ : ℝ) + 2) * Real.sqrt (#P : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg #P)).symm.trans_le
        (mul_le_mul_of_nonneg_right hsqrtP (Real.sqrt_nonneg _))
    calc (#{x ∈ P ×ˢ Q | x.1.orthogonal x.2} : ℝ)
        ≤ (#P : ℝ) * (#Q : ℝ) := htriv
      _ ≤ ((2 * (M₀ : ℝ) + 2) * Real.sqrt (#P : ℝ)) * (#Q : ℝ) :=
          mul_le_mul_of_nonneg_right hPmul (Nat.cast_nonneg _)
      _ = (2 * (M₀ : ℝ) + 2) * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by ring
      _ ≤ C * R := mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
          (by positivity) (by positivity)
  · have hPgt : 4 * M₀ < #P := not_le.mp hPsmall
    let m : ℕ := #P / (2 * M₀) + 1
    have hm_mul : M₀ * m < #P := by
      have h1 : (#P / (2 * M₀)) * (2 * M₀) ≤ #P := Nat.div_mul_le_self #P (2 * M₀)
      have h2 : M₀ * m = M₀ * (#P / (2 * M₀)) + M₀ := by dsimp [m]; ring
      nlinarith
    have hP_le_2Mm : #P ≤ (2 * M₀) * m :=
      (Nat.lt_mul_div_succ #P (by omega : 0 < 2 * M₀)).le
    have hbal : ∀ (S : Finset (ℙ F (Fin 4 → F))) (T : Finset (ℙ F (Fin 4 → F))),
        S ⊆ P → #S ≤ m → #T ≤ #S →
        (#{x ∈ S ×ˢ T | x.1.orthogonal x.2} : ℝ) ≤
          C₀ * ((#S : ℝ) * Real.sqrt (#S : ℝ) + (k : ℝ) * (#S : ℝ)) := by
      intro S T hSP hSm hTS
      let K := AlgebraicClosure F
      have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
      let emb : ℙ F (Fin 4 → F) ↪ ℙ K (Fin 4 → K) :=
        ⟨Projectivization.map (mapFin4 F K) (mapFin4_injective F K),
          map_mapFin4_injective F K⟩
      let S' : Finset (ℙ K (Fin 4 → K)) := S.map emb
      let T' : Finset (ℙ K (Fin 4 → K)) := T.map emb
      have hkS' : ∀ L' : Finset (ℙ K (Fin 4 → K)), L' ⊆ S' →
          IsCollinear (L' : Set (ℙ K (Fin 4 → K))) → #L' ≤ k := by
        intro L' hL'S' hL'col
        let L : Finset (ℙ F (Fin 4 → F)) := {x ∈ S | emb x ∈ L'}
        have hLmap : L.map emb = L' := by
          ext y; simp only [Finset.mem_map, L, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hxL'⟩, rfl⟩; exact hxL'
          · intro hy
            obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (hL'S' hy)
            exact ⟨x, ⟨hxS, hy⟩, rfl⟩
        rw [← hLmap, Finset.card_map]
        refine hk L ((Finset.filter_subset _ S).trans hSP) ?_
        apply isCollinear_of_map_algebraMap (K := K)
        have hcoe : Projectivization.map (mapFin4 F K) (mapFin4_injective F K) '' (L : Set _) =
            (L' : Set _) := by
          rw [← hLmap, Finset.coe_map]; rfl
        rw [hcoe]
        exact hL'col
      obtain ⟨𝒜, ℬ, h𝒜card, hℬcard, hskewA, hskewB, hincEq, hcommon⟩ :=
        exists_skew_projLines_of_point_plane S' T' k hkS'
      have hS'card : #S' = #S := Finset.card_map emb
      have hT'card : #T' = #T := Finset.card_map emb
      have hcharCond : p = 0 ∨ M₀ * #𝒜 < p ^ 2 := by
        by_cases hp0 : p = 0
        · exact Or.inl hp0
        · right
          rw [h𝒜card, hS'card]
          calc M₀ * #S ≤ M₀ * m := Nat.mul_le_mul_left M₀ hSm
            _ < #P := hm_mul
            _ < p ^ 2 := hpP hp0
      have hlineBound := hLines K p 𝒜 ℬ k (by rw [hℬcard, h𝒜card, hT'card, hS'card]; exact hTS)
        hcharCond hskewA hskewB hcommon
      have horth_iff : ∀ (a b : ℙ F (Fin 4 → F)), (emb a).orthogonal (emb b) ↔ a.orthogonal b := by
        intro a b
        induction a using Projectivization.ind with | h u hu =>
        induction b using Projectivization.ind with | h v hv =>
        change (Projectivization.map (mapFin4 F K) (mapFin4_injective F K) (mk F u hu)).orthogonal
          (Projectivization.map (mapFin4 F K) (mapFin4_injective F K) (mk F v hv)) ↔ _
        rw [Projectivization.map_mk, Projectivization.map_mk,
          Projectivization.orthogonal_mk, Projectivization.orthogonal_mk]
        simp only [dotProduct, mapFin4, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum : (∑ i : Fin 4, algebraMap F K (u i) * algebraMap F K (v i)) =
            algebraMap F K (∑ i : Fin 4, u i * v i) := by rw [map_sum]; simp [map_mul]
        rw [hsum, map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective]
      have hincST : #{x ∈ S ×ˢ T | x.1.orthogonal x.2} =
          #{x ∈ S' ×ˢ T' | x.1.orthogonal x.2} := by
        refine Finset.card_bij (fun x _ ↦ (emb x.1, emb x.2)) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hx
          simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
          exact ⟨⟨Finset.mem_map_of_mem _ hx.1.1, Finset.mem_map_of_mem _ hx.1.2⟩,
            (horth_iff a b).mpr hx.2⟩
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (emb.injective heq.1) (emb.injective heq.2)
        · rintro ⟨a', b'⟩ hx
          simp only [Finset.mem_filter, Finset.mem_product] at hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx.1.1
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx.1.2
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
            (horth_iff a b).mp hx.2⟩, rfl⟩
      rw [hincST, ← hincEq]
      simpa [h𝒜card, hS'card] using hlineBound
    have hpiece : ∀ S ⊆ P, #S ≤ m →
        (#{x ∈ S ×ˢ Q | x.1.orthogonal x.2} : ℝ) ≤
          2 * C₀ * ((#Q : ℝ) * Real.sqrt (#S : ℝ) + (k : ℝ) * (#Q : ℝ)) := by
      intro S hSP hSm
      rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
      · rw [Finset.card_eq_zero.mp hS0]
        simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty,
          Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
        positivity
      · let t : ℕ := #Q / #S + 1
        have hQle : #Q ≤ t * #S :=
          (Nat.lt_mul_div_succ #Q hSpos).le.trans_eq (Nat.mul_comm #S t)
        have hpartQ := finset_subadditive_partition
          (f := fun T ↦ (#{x ∈ S ×ˢ T | x.1.orthogonal x.2} : ℝ))
          (by simp)
          (fun T₁ T₂ ↦ by
            have hle := finset_card_filter_union_right_le
              (fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ x.1.orthogonal x.2) S T₁ T₂
            exact_mod_cast hle)
          (B := C₀ * ((#S : ℝ) * Real.sqrt (#S : ℝ) + (k : ℝ) * (#S : ℝ)))
          (by positivity) hQle (fun T _ hTS ↦ hbal S T hSP hSm hTS)
        have hSQ : #S ≤ #Q := (Finset.card_le_card hSP).trans hPQ
        have htS : (t : ℝ) * (#S : ℝ) ≤ 2 * (#Q : ℝ) := by
          have h1 : t * #S = #Q / #S * #S + #S := by rw [add_mul, one_mul]
          have h2 : #Q / #S * #S ≤ #Q := Nat.div_mul_le_self #Q #S
          exact_mod_cast (show t * #S ≤ 2 * #Q by omega)
        calc (#{x ∈ S ×ˢ Q | x.1.orthogonal x.2} : ℝ)
            ≤ (t : ℝ) * (C₀ * ((#S : ℝ) * Real.sqrt (#S : ℝ) + (k : ℝ) * (#S : ℝ))) := hpartQ
          _ = C₀ * ((t : ℝ) * (#S : ℝ)) * (Real.sqrt (#S : ℝ) + (k : ℝ)) := by ring
          _ ≤ C₀ * (2 * (#Q : ℝ)) * (Real.sqrt (#S : ℝ) + (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htS hC₀.le) (by positivity)
          _ = 2 * C₀ * ((#Q : ℝ) * Real.sqrt (#S : ℝ) + (k : ℝ) * (#Q : ℝ)) := by ring
    let fQ : Finset (ℙ F (Fin 4 → F)) → ℝ := fun S ↦
      (#{x ∈ S ×ˢ Q | x.1.orthogonal x.2} : ℝ)
    have hfQ0 : fQ ∅ ≤ 0 := by simp [fQ]
    have hfQu : ∀ S₁ S₂, fQ (S₁ ∪ S₂) ≤ fQ S₁ + fQ S₂ := fun S₁ S₂ ↦ by
      have hle := finset_card_filter_union_left_le
        (fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ x.1.orthogonal x.2) S₁ S₂ Q
      dsimp only [fQ]
      exact_mod_cast hle
    have hpieceR : ∀ S ⊆ P, #S ≤ m → fQ S ≤ 2 * C₀ * R := by
      intro S hSP hSm
      have hcard_le : (#S : ℝ) ≤ (#P : ℝ) := by exact_mod_cast Finset.card_le_card hSP
      have hsqrt_le : Real.sqrt (#S : ℝ) ≤ Real.sqrt (#P : ℝ) := Real.sqrt_le_sqrt hcard_le
      have h1 : (#Q : ℝ) * Real.sqrt (#S : ℝ) + (k : ℝ) * (#Q : ℝ) ≤ R :=
        add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)) le_rfl
      exact (hpiece S hSP hSm).trans
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hC₀.le))
    have hB_nn : 0 ≤ 2 * C₀ * R := mul_nonneg (mul_nonneg zero_le_two hC₀.le) hR_nn
    have hP_part : fQ P ≤ ((2 * M₀ : ℕ) : ℝ) * (2 * C₀ * R) :=
      finset_subadditive_partition hfQ0 hfQu hB_nn hP_le_2Mm hpieceR
    calc fQ P
        ≤ ((2 * M₀ : ℕ) : ℝ) * (2 * C₀ * R) := hP_part
      _ = (4 * C₀ * (M₀ : ℝ)) * R := by push_cast; ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nn

end Reduction

end Projectivization
