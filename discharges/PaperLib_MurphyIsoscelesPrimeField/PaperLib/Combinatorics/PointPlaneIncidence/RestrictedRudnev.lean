module

public import PaperLib.Combinatorics.PointPlaneIncidence.KleinProjection
public import PaperLib.Combinatorics.PointPlaneIncidence.SurfaceIncidence

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Restricted Rudnev Point–Plane Incidence Theorem

This module extends Rudnev's point–plane incidence theorem (`RudnevProof.lean`) to restricted
incidences `R : ℙ³(F) → ℙ³(F) → Prop` with `R p q → p.orthogonal q` (Theorem 11 / Theorem 2.4 of
Murphy–Petridis–Pham–Rudnev–Stevens, *J. Lond. Math. Soc.* **105** (2022), 469–499).

The key observation is that in the Guth–Katz / Rudnev surface-decomposition proof, the collinearity
bound `k` is used *only* on irreducible quadric components (`deg g = 2`), where the lines of `𝒜_g`
meeting two distinct skew lines `M₁, M₂ ∈ ℬ_g` form one ruling and meet *every* line of `ℬ_g`
(which lies in the opposite ruling). Thus any biclique bound `#{x ∈ P₀ ×ˢ Q₀ | R x.1 x.2} ≤ μ * #Q₀`
on orthogonal bicliques `P₀ ×ˢ Q₀` with `#P₀ ≥ 2, #Q₀ ≥ 2` yields the restricted incidence bound
`I_R(P, Q) ≤ C * (#Q * √#P + μ * #Q)`.

## Main declarations

- `Projectivization.card_meets_deg_two_restricted_le`
- `Projectivization.rudnev_point_plane_incidence_restricted`
-/

open scoped Finset LinearAlgebra.Projectivization

namespace Projectivization

universe u

/-! ### 1. Restricted incidence bound on an irreducible quadric -/

section QuadricRestricted

variable {K : Type*} [Field K]

/-- On an irreducible quadric (`deg g = 2`), a sub-relation `R` of line intersection between a
family `𝒜` and a pairwise-skew family `ℬ` contained in `{g = 0}` satisfies
`I_R(𝒜, ℬ) ≤ μ * #ℬ + #ℬ + #𝒜` whenever every complete meeting biclique `𝒜' ×ˢ ℬ'` with
`#𝒜' ≥ 2` and `#ℬ' ≥ 2` has at most `μ * #ℬ'` restricted incidences. -/
public theorem card_meets_deg_two_restricted_le {g : MvPolynomial (Fin 4) K}
    (hg2 : g.IsHomogeneous 2) (hIrr : Irreducible g)
    (𝒜 ℬ : Finset (ProjLine K)) (R : ProjLine K → ProjLine K → Prop) (μ : ℕ)
    (hR_sub : ∀ L ∈ 𝒜, ∀ M ∈ ℬ, R L M → L.Meets M)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h𝒜_van : ∀ L ∈ 𝒜, VanishesOnLine g L)
    (hℬ_van : ∀ M ∈ ℬ, VanishesOnLine g M)
    (hbiclique : ∀ (𝒜' ℬ' : Finset (ProjLine K)),
      𝒜' ⊆ 𝒜 → ℬ' ⊆ ℬ → 2 ≤ #𝒜' → 2 ≤ #ℬ' →
      (∀ L ∈ 𝒜', ∀ M ∈ ℬ', L.Meets M) →
      ∀ [DecidablePred fun x : ProjLine K × ProjLine K ↦ R x.1 x.2],
        #{x ∈ 𝒜' ×ˢ ℬ' | R x.1 x.2} ≤ μ * #ℬ')
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ R x.1 x.2] :
    #{x ∈ 𝒜 ×ˢ ℬ | R x.1 x.2} ≤ μ * #ℬ + #ℬ + #𝒜 := by
  classical
  by_cases hℬ1 : #ℬ ≤ 1
  · calc #{x ∈ 𝒜 ×ˢ ℬ | R x.1 x.2}
        ≤ #(𝒜 ×ˢ ℬ) := Finset.card_filter_le _ _
      _ = #𝒜 * #ℬ := Finset.card_product 𝒜 ℬ
      _ ≤ #𝒜 * 1 := Nat.mul_le_mul_left #𝒜 hℬ1
      _ ≤ μ * #ℬ + #ℬ + #𝒜 := by omega
  have hℬ2 : 2 ≤ #ℬ := by omega
  obtain ⟨M₁, hM₁, M₂, hM₂, hMne⟩ := Finset.one_lt_card.mp (by omega : 1 < #ℬ)
  have hskew12 : ¬ M₁.Meets M₂ := hℬ_skew M₁ hM₁ M₂ hM₂ hMne
  obtain ⟨e, he1, he2⟩ := exists_linearEquiv_skew_lines hskew12
  let M_symm := LinearMap.toMatrix' e.symm.toLinearMap
  let M_fwd := LinearMap.toMatrix' e.toLinearMap
  have hMM : M_symm * M_fwd = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have : e.symm.toLinearMap * e.toLinearMap = 1 := by ext v; simp
    rw [this, LinearMap.toMatrix'_one]
  have hMM' : M_fwd * M_symm = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have : e.toLinearMap * e.symm.toLinearMap = 1 := by ext v; simp
    rw [this, LinearMap.toMatrix'_one]
  let g' : MvPolynomial (Fin 4) K := MvPolynomial.linearSubst M_symm g
  have hg'2 : g'.IsHomogeneous 2 := hg2.linearSubst M_symm
  have hg'Irr : Irreducible g' := by
    let eqv : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
      AlgEquiv.ofAlgHom (MvPolynomial.linearSubst M_symm) (MvPolynomial.linearSubst M_fwd)
        (by rw [← MvPolynomial.linearSubst_mul, hMM', MvPolynomial.linearSubst_one])
        (by rw [← MvPolynomial.linearSubst_mul, hMM, MvPolynomial.linearSubst_one])
    exact (MulEquiv.irreducible_iff eqv.toMulEquiv).mpr hIrr
  have hg'1 : ∀ x : Fin 4 → K, x 2 = 0 → x 3 = 0 → MvPolynomial.eval x g' = 0 := fun x h2 h3 ↦
    vanishesOnLine_iff.mp ((vanishesOnLine_linearSubst_symm_iff e g M₁).mpr (hℬ_van M₁ hM₁)) x
      ((he1 x).mpr ⟨h2, h3⟩)
  have hg'2' : ∀ x : Fin 4 → K, x 0 = 0 → x 1 = 0 → MvPolynomial.eval x g' = 0 := fun x h0 h1 ↦
    vanishesOnLine_iff.mp ((vanishesOnLine_linearSubst_symm_iff e g M₂).mpr (hℬ_van M₂ hM₂)) x
      ((he2 x).mpr ⟨h0, h1⟩)
  obtain ⟨A, hAdet, hg'eval⟩ := bil_form_of_deg_two_vanish_axes hg'2 hg'Irr hg'1 hg'2'
  let J : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![-1, 0]]
  let S_mat : Matrix (Fin 2) (Fin 2) K := A⁻¹ * J
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet)
  have hSdet : S_mat.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hJdet : J.det = 1 := by rw [Matrix.det_fin_two]; simp [J]
    rw [hJdet, mul_one]
    exact inv_ne_zero hAdet
  have hprop_orth : ∀ (r y₀ y₁ : Fin 2 → K), r ≠ 0 → y₀ ≠ 0 →
      dotProduct r y₀ = 0 → dotProduct r y₁ = 0 → ∃ c : K, y₁ = c • y₀ := by
    intro r y₀ y₁ hr0 hy₀0 hr_y₀ hr_y₁
    have hr01 : r 0 * y₀ 0 + r 1 * y₀ 1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using hr_y₀
    have hr11 : r 0 * y₁ 0 + r 1 * y₁ 1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using hr_y₁
    have hdet0 : y₀ 0 * y₁ 1 - y₀ 1 * y₁ 0 = 0 := by
      by_cases hr0' : r 0 ≠ 0
      · have : r 0 * (y₀ 0 * y₁ 1 - y₀ 1 * y₁ 0) =
            y₁ 1 * (r 0 * y₀ 0 + r 1 * y₀ 1) - y₀ 1 * (r 0 * y₁ 0 + r 1 * y₁ 1) := by ring
        rw [hr01, hr11, mul_zero, mul_zero, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_left hr0'
      · push Not at hr0'
        have hr1' : r 1 ≠ 0 := fun h1' ↦ hr0 (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hr0', zero_mul, zero_add] at hr01 hr11
        have hy01 : y₀ 1 = 0 := (mul_eq_zero.mp hr01).resolve_left hr1'
        have hy11 : y₁ 1 = 0 := (mul_eq_zero.mp hr11).resolve_left hr1'
        simp [hy01, hy11]
    by_cases hy00 : y₀ 0 ≠ 0
    · refine ⟨y₁ 0 / y₀ 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ hy00]
      · change y₁ 1 = (y₁ 0 / y₀ 0) * y₀ 1
        rw [div_mul_eq_mul_div, eq_div_iff hy00]
        linear_combination hdet0
    · push Not at hy00
      have hy01 : y₀ 1 ≠ 0 := fun h1' ↦ hy₀0 (funext fun i ↦ by fin_cases i <;> assumption)
      have hy10 : y₁ 0 = 0 := by
        rw [hy00, zero_mul, zero_sub, neg_eq_zero] at hdet0
        exact (mul_eq_zero.mp hdet0).resolve_left hy01
      refine ⟨y₁ 1 / y₀ 1, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [hy00, hy10]
      · simp [div_mul_cancel₀ _ hy01]
  have hvecMul_ne : ∀ x : Fin 2 → K, x ≠ 0 → A.vecMul x ≠ 0 := fun x hx0 h0 ↦ hx0 <| by
    have h1 : A.transpose.mulVec x = 0 := by simpa [Matrix.mulVec_transpose] using h0
    have hAt : A.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hAdet
    have hAtinv : A.transpose⁻¹ * A.transpose = 1 :=
      Matrix.nonsing_inv_mul A.transpose (isUnit_iff_ne_zero.mpr hAt)
    calc x = (1 : Matrix (Fin 2) (Fin 2) K).mulVec x := (Matrix.one_mulVec _).symm
      _ = (A.transpose⁻¹ * A.transpose).mulVec x := by rw [hAtinv]
      _ = A.transpose⁻¹.mulVec (A.transpose.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  have hbilinear : ∀ (L : ProjLine K), VanishesOnLine g L →
      L = M₂ ∨ (L.Meets M₁ ∧ L.Meets M₂) ∨
      ∃ lam : K, ∀ v : Fin 4 → K, v ∈ (L.mapEquiv e).1 ↔
        ![v 2, v 3] = lam • S_mat.mulVec ![v 0, v 1] := by
    intro L hLvan
    have hL'van : VanishesOnLine g' (L.mapEquiv e) :=
      (vanishesOnLine_linearSubst_symm_iff e g L).mpr hLvan
    by_cases hLM2 : L.Meets M₂
    · by_cases hEq2 : L = M₂
      · exact Or.inl hEq2
      · right; left; refine ⟨?_, hLM2⟩
        rw [← ProjLine.meets_mapEquiv_iff e]
        obtain ⟨w, hw0, hwL, hwM2⟩ := ProjLine.meets_iff_exists_ne_zero.mp
          ((ProjLine.meets_mapEquiv_iff e L M₂).mpr hLM2)
        have ⟨hw0_0, hw0_1⟩ := (he2 w).mp hwM2
        have hex_not : ∃ v ∈ (L.mapEquiv e).1, ¬ (v 0 = 0 ∧ v 1 = 0) := by
          by_contra hall; push Not at hall
          have hle : (L.mapEquiv e).1 ≤ (M₂.mapEquiv e).1 := fun v hv ↦ (he2 v).mpr (hall v hv)
          have heq' : (L.mapEquiv e).1 = (M₂.mapEquiv e).1 :=
            Submodule.eq_of_le_of_finrank_eq hle (by rw [(L.mapEquiv e).2, (M₂.mapEquiv e).2])
          exact hEq2 (ProjLine.mapEquiv_injective e (Subtype.ext heq'))
        obtain ⟨v, hvL, hv_not⟩ := hex_not
        let y₀ : Fin 2 → K := ![w 2, w 3]
        let x₁ : Fin 2 → K := ![v 0, v 1]
        let y₁ : Fin 2 → K := ![v 2, v 3]
        have hy₀0 : y₀ ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦ by
          fin_cases i
          · exact hw0_0
          · exact hw0_1
          · exact congrFun h0 0
          · exact congrFun h0 1)
        have hx₁0 : x₁ ≠ 0 := fun h0 ↦ hv_not ⟨congrFun h0 0, congrFun h0 1⟩
        have hv_eval : dotProduct x₁ (A.mulVec y₁) = 0 := by
          have := vanishesOnLine_iff.mp hL'van v hvL
          rw [hg'eval] at this
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, x₁, y₁] using this
        have hvw_eval : dotProduct x₁ (A.mulVec y₀) = 0 := by
          have := vanishesOnLine_iff.mp hL'van (v + w) ((L.mapEquiv e).1.add_mem hvL hwL)
          rw [hg'eval] at this
          have h0 : (v + w) 0 = v 0 := by simp [hw0_0]
          have h1 : (v + w) 1 = v 1 := by simp [hw0_1]
          rw [h0, h1] at this
          have hsub : x₁ 0 * (A 0 0 * y₀ 0 + A 0 1 * y₀ 1) +
              x₁ 1 * (A 1 0 * y₀ 0 + A 1 1 * y₀ 1) = 0 := by
            have hv' : x₁ 0 * (A 0 0 * y₁ 0 + A 0 1 * y₁ 1) +
                x₁ 1 * (A 1 0 * y₁ 0 + A 1 1 * y₁ 1) = 0 := by
              simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hv_eval
            have hvw' : x₁ 0 * (A 0 0 * (y₁ 0 + y₀ 0) + A 0 1 * (y₁ 1 + y₀ 1)) +
                x₁ 1 * (A 1 0 * (y₁ 0 + y₀ 0) + A 1 1 * (y₁ 1 + y₀ 1)) = 0 := by
              simpa [x₁, y₁, y₀] using this
            linear_combination hvw' - hv'
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hsub
        obtain ⟨c, hc⟩ := hprop_orth (A.vecMul x₁) y₀ y₁ (hvecMul_ne x₁ hx₁0) hy₀0
          (by rw [Matrix.dotProduct_mulVec] at hvw_eval; exact hvw_eval)
          (by rw [Matrix.dotProduct_mulVec] at hv_eval; exact hv_eval)
        let z : Fin 4 → K := v - c • w
        refine ProjLine.meets_iff_exists_ne_zero.mpr ⟨z, ?_,
          (L.mapEquiv e).1.sub_mem hvL ((L.mapEquiv e).1.smul_mem c hwL), ?_⟩
        · intro hz0
          apply hv_not
          have h0 := congrFun hz0 0; have h1 := congrFun hz0 1
          exact ⟨by simpa [z, hw0_0] using h0, by simpa [z, hw0_1] using h1⟩
        · rw [he1]
          have h2 : y₁ 0 = c * y₀ 0 := congrFun hc 0
          have h3 : y₁ 1 = c * y₀ 1 := congrFun hc 1
          simp [z, show v 2 = y₁ 0 from rfl, show w 2 = y₀ 0 from rfl,
            show v 3 = y₁ 1 from rfl, show w 3 = y₀ 1 from rfl, h2, h3]
    · right; right
      let π₁ : (L.mapEquiv e).1 →ₗ[K] (Fin 2 → K) :=
        { toFun := fun v ↦ ![v.1 0, v.1 1]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun r v ↦ by ext i; fin_cases i <;> rfl }
      have hπ_inj : Function.Injective π₁ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨v, hvL⟩ hvker
        apply Subtype.ext
        by_contra hv0
        have hv00 : v 0 = 0 := congrFun hvker 0
        have hv01 : v 1 = 0 := congrFun hvker 1
        apply hLM2
        rw [← ProjLine.meets_mapEquiv_iff e]
        exact ProjLine.meets_iff_exists_ne_zero.mpr ⟨v, hv0, hvL, (he2 v).mpr ⟨hv00, hv01⟩⟩
      have hπ_bij : Function.Bijective π₁ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [(L.mapEquiv e).2, Module.finrank_fin_fun])).mp hπ_inj |> fun hs ↦ ⟨hπ_inj, hs⟩
      let πEquiv : (L.mapEquiv e).1 ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofBijective π₁ hπ_bij
      let π₂ : (L.mapEquiv e).1 →ₗ[K] (Fin 2 → K) :=
        { toFun := fun v ↦ ![v.1 2, v.1 3]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun r v ↦ by ext i; fin_cases i <;> rfl }
      let B : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix' (π₂.comp πEquiv.symm.toLinearMap)
      have hL_graph : ∀ v : Fin 4 → K,
          v ∈ (L.mapEquiv e).1 ↔ ![v 2, v 3] = B.mulVec ![v 0, v 1] := by
        intro v
        constructor
        · intro hv
          have h1 : πEquiv ⟨v, hv⟩ = ![v 0, v 1] := rfl
          have h2 : B.mulVec ![v 0, v 1] = π₂ (πEquiv.symm ![v 0, v 1]) :=
            LinearMap.toMatrix'_mulVec _ _
          rw [h2, ← h1, πEquiv.symm_apply_apply]; rfl
        · intro hB
          let w := (πEquiv.symm ![v 0, v 1]).1
          have hwL : w ∈ (L.mapEquiv e).1 := (πEquiv.symm ![v 0, v 1]).2
          have hw01 : ![w 0, w 1] = ![v 0, v 1] := πEquiv.apply_symm_apply ![v 0, v 1]
          have hw23 : ![w 2, w 3] = B.mulVec ![v 0, v 1] :=
            (LinearMap.toMatrix'_mulVec (π₂.comp πEquiv.symm.toLinearMap) ![v 0, v 1]).symm
          have hvw : v = w := funext fun i ↦ by
            fin_cases i
            · exact (congrFun hw01 0).symm
            · exact (congrFun hw01 1).symm
            · exact (congrFun (hB.trans hw23.symm) 0)
            · exact (congrFun (hB.trans hw23.symm) 1)
          exact hvw ▸ hwL
      have hquad : ∀ x : Fin 2 → K, dotProduct x ((A * B).mulVec x) = 0 := fun x ↦ by
        let y := B.mulVec x
        let v : Fin 4 → K := ![x 0, x 1, y 0, y 1]
        have hvL : v ∈ (L.mapEquiv e).1 := (hL_graph v).mpr (by ext i; fin_cases i <;> rfl)
        have hv0 := vanishesOnLine_iff.mp hL'van v hvL
        rw [hg'eval] at hv0
        have : dotProduct x (A.mulVec (B.mulVec x)) = 0 := by
          simpa [v, y, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hv0
        rwa [← Matrix.mulVec_mulVec]
      let lam : K := (A * B) 0 1
      have hAB_eq : A * B = lam • J := by
        have h00 : (A * B) 0 0 = 0 := by
          have := hquad ![1, 0]; simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
        have h11 : (A * B) 1 1 = 0 := by
          have := hquad ![0, 1]; simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
        have hsum : (A * B) 0 1 + (A * B) 1 0 = 0 := by
          have := hquad ![1, 1]
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h11] using this
        ext i j; rw [Matrix.smul_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;>
          simp [J, lam, h00, h11, eq_neg_of_add_eq_zero_right hsum]
      have hB_eq : B = lam • S_mat := by
        have hAinv' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)
        calc B = 1 * B := (Matrix.one_mul B).symm
          _ = (A⁻¹ * A) * B := by rw [hAinv']
          _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
          _ = A⁻¹ * (lam • J) := by rw [hAB_eq]
          _ = lam • S_mat := by simp [S_mat]
      refine ⟨lam, fun v ↦ ?_⟩
      rw [hL_graph v, hB_eq, Matrix.smul_mulVec]
  -- Every line in `𝒜_com` meets every line in `ℬ` (opposite rulings of the quadric).
  let 𝒜_com := {L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂}
  have hcom_meets_all : ∀ L ∈ 𝒜_com, ∀ M ∈ ℬ, L.Meets M := by
    intro L hL M hM
    have ⟨hLA, hLM1, hLM2⟩ := Finset.mem_filter.mp hL
    by_cases hMM2 : M = M₂
    · exact hMM2 ▸ hLM2
    · have hM_skew2 : ¬ M.Meets M₂ := hℬ_skew M hM M₂ hM₂ hMM2
      rcases hbilinear M (hℬ_van M hM) with hMeq | ⟨_, hMM2'⟩ | ⟨lam, hMlam⟩
      · exact (hMM2 hMeq).elim
      · exact (hM_skew2 hMM2').elim
      · rw [← ProjLine.meets_mapEquiv_iff e]
        obtain ⟨u, hu0, huL, huM1⟩ := ProjLine.meets_iff_exists_ne_zero.mp
          ((ProjLine.meets_mapEquiv_iff e L M₁).mpr hLM1)
        obtain ⟨w, hw0, hwL, hwM2⟩ := ProjLine.meets_iff_exists_ne_zero.mp
          ((ProjLine.meets_mapEquiv_iff e L M₂).mpr hLM2)
        have ⟨hu2, hu3⟩ := (he1 u).mp huM1
        have ⟨hw0', hw1'⟩ := (he2 w).mp hwM2
        let x₀ : Fin 2 → K := ![u 0, u 1]
        let y₀ : Fin 2 → K := ![w 2, w 3]
        have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hu0 (funext fun i ↦ by
          fin_cases i
          · exact congrFun h0 0
          · exact congrFun h0 1
          · exact hu2
          · exact hu3)
        have hy₀0 : y₀ ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦ by
          fin_cases i
          · exact hw0'
          · exact hw1'
          · exact congrFun h0 0
          · exact congrFun h0 1)
        have hL'van : VanishesOnLine g' (L.mapEquiv e) :=
          (vanishesOnLine_linearSubst_symm_iff e g L).mpr (h𝒜_van L hLA)
        have huw_eval : dotProduct (A.vecMul x₀) y₀ = 0 := by
          have := vanishesOnLine_iff.mp hL'van (u + w) ((L.mapEquiv e).1.add_mem huL hwL)
          rw [hg'eval] at this
          have h0 : (u + w) 0 = x₀ 0 := by simp [x₀, hw0']
          have h1 : (u + w) 1 = x₀ 1 := by simp [x₀, hw1']
          have h2 : (u + w) 2 = y₀ 0 := by simp [y₀, hu2]
          have h3 : (u + w) 3 = y₀ 1 := by simp [y₀, hu3]
          rw [h0, h1, h2, h3] at this
          rw [← Matrix.dotProduct_mulVec]
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
        let y₁ : Fin 2 → K := S_mat.mulVec x₀
        have hy₁_orth : dotProduct (A.vecMul x₀) y₁ = 0 := by
          rw [← Matrix.dotProduct_mulVec]
          have hAy1 : A.mulVec y₁ = J.mulVec x₀ := by
            dsimp only [y₁, S_mat]
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAinv, Matrix.one_mul]
          rw [hAy1]
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, J]
          ring
        obtain ⟨c, hc⟩ := hprop_orth (A.vecMul x₀) y₀ y₁ (hvecMul_ne x₀ hx₀0) hy₀0 huw_eval hy₁_orth
        let z : Fin 4 → K := u + (lam * c) • w
        refine ProjLine.meets_iff_exists_ne_zero.mpr ⟨z, ?_,
          (L.mapEquiv e).1.add_mem huL ((L.mapEquiv e).1.smul_mem (lam * c) hwL), ?_⟩
        · intro hz0
          apply hx₀0
          ext i; fin_cases i
          · have := congrFun hz0 0; simpa [z, x₀, hw0'] using this
          · have := congrFun hz0 1; simpa [z, x₀, hw1'] using this
        · rw [hMlam]
          have hz01 : ![z 0, z 1] = x₀ := by
            ext i; fin_cases i <;> simp [z, x₀, hw0', hw1']
          rw [hz01]
          ext i; fin_cases i
          · have hc0 : y₁ 0 = c * y₀ 0 := congrFun hc 0
            change u 2 + (lam * c) * w 2 = lam * (S_mat.mulVec x₀) 0
            rw [hu2, zero_add, show (S_mat.mulVec x₀) 0 = y₁ 0 from rfl, hc0,
              show y₀ 0 = w 2 from rfl]
            ring
          · have hc1 : y₁ 1 = c * y₀ 1 := congrFun hc 1
            change u 3 + (lam * c) * w 3 = lam * (S_mat.mulVec x₀) 1
            rw [hu3, zero_add, show (S_mat.mulVec x₀) 1 = y₁ 1 from rfl, hc1,
              show y₀ 1 = w 3 from rfl]
            ring
  -- Every line `L ∈ 𝒜 \ 𝒜_com` meets at most `1` line of `ℬ`.
  have hdeg_rest : ∀ L ∈ 𝒜, ¬ (L.Meets M₁ ∧ L.Meets M₂) →
      #{M ∈ ℬ | L.Meets M} ≤ 1 := by
    intro L hL hnot
    refine Finset.card_le_one.mpr fun N₁ hN₁ N₂ hN₂ ↦ ?_
    rw [Finset.mem_filter] at hN₁ hN₂
    rcases hbilinear L (h𝒜_van L hL) with hLM2_eq | hcom | ⟨lam, hLlam⟩
    · by_contra hne
      have h1 : N₁ = M₂ := by
        by_contra h1ne
        exact hℬ_skew N₁ hN₁.1 M₂ hM₂ h1ne (ProjLine.meets_comm.mp (hLM2_eq ▸ hN₁.2))
      have h2 : N₂ = M₂ := by
        by_contra h2ne
        exact hℬ_skew N₂ hN₂.1 M₂ hM₂ h2ne (ProjLine.meets_comm.mp (hLM2_eq ▸ hN₂.2))
      exact hne (h1.trans h2.symm)
    · exact (hnot hcom).elim
    · have hEqL : ∀ N ∈ ℬ, L.Meets N → N = L := by
        intro N hN hLN
        have hNnot2 : N ≠ M₂ := by
          intro hNM2
          obtain ⟨v, hv0, hvL, hvM2⟩ := ProjLine.meets_iff_exists_ne_zero.mp
            ((ProjLine.meets_mapEquiv_iff e L M₂).mpr (hNM2 ▸ hLN))
          have ⟨h0, h1⟩ := (he2 v).mp hvM2
          have h23 := (hLlam v).mp hvL
          rw [h0, h1] at h23
          have h2 : v 2 = 0 := by simpa [Matrix.mulVec] using congrFun h23 0
          have h3 : v 3 = 0 := by simpa [Matrix.mulVec] using congrFun h23 1
          exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)
        have hN_skew2 : ¬ N.Meets M₂ := hℬ_skew N hN M₂ hM₂ hNnot2
        rcases hbilinear N (hℬ_van N hN) with hNM2_eq | ⟨_, hNM2⟩ | ⟨mu, hNmu⟩
        · exact (hNnot2 hNM2_eq).elim
        · exact (hN_skew2 hNM2).elim
        · obtain ⟨v, hv0, hvL, hvN⟩ := ProjLine.meets_iff_exists_ne_zero.mp
            ((ProjLine.meets_mapEquiv_iff e L N).mpr hLN)
          have hx0 : ![v 0, v 1] ≠ 0 := fun h0 ↦ hv0 <| by
            have h23 := (hLlam v).mp hvL
            rw [h0, Matrix.mulVec_zero, smul_zero] at h23
            exact funext fun i ↦ by
              fin_cases i
              · exact congrFun h0 0
              · exact congrFun h0 1
              · exact congrFun h23 0
              · exact congrFun h23 1
          have hSx0 : S_mat.mulVec ![v 0, v 1] ≠ 0 := fun h0 ↦ hx0 <| by
            have hSinv : S_mat⁻¹ * S_mat = 1 :=
              Matrix.nonsing_inv_mul S_mat (isUnit_iff_ne_zero.mpr hSdet)
            calc ![v 0, v 1] = (1 : Matrix (Fin 2) (Fin 2) K).mulVec ![v 0, v 1] :=
                (Matrix.one_mulVec _).symm
              _ = (S_mat⁻¹ * S_mat).mulVec ![v 0, v 1] := by rw [hSinv]
              _ = S_mat⁻¹.mulVec (S_mat.mulVec ![v 0, v 1]) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          have hsmul : (lam - mu) • S_mat.mulVec ![v 0, v 1] = 0 := by
            rw [sub_smul, ← (hLlam v).mp hvL, ← (hNmu v).mp hvN, sub_self]
          have hlm : lam = mu := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hSx0)
          apply ProjLine.mapEquiv_injective e
          apply Subtype.ext; ext w
          rw [hNmu w, hLlam w, hlm]
      exact (hEqL N₁ hN₁.1 hN₁.2).trans (hEqL N₂ hN₂.1 hN₂.2).symm
  -- Split `I_R(𝒜, ℬ)` over `𝒜_com` and `𝒜 \ 𝒜_com`.
  let 𝒜_rest := 𝒜.filter fun L ↦ ¬ (L.Meets M₁ ∧ L.Meets M₂)
  have hsplit : #{x ∈ 𝒜 ×ˢ ℬ | R x.1 x.2} ≤
      #{x ∈ 𝒜_com ×ˢ ℬ | R x.1 x.2} + #{x ∈ 𝒜_rest ×ˢ ℬ | R x.1 x.2} := by
    have hsub : {x ∈ 𝒜 ×ˢ ℬ | R x.1 x.2} ⊆
        {x ∈ 𝒜_com ×ˢ ℬ | R x.1 x.2} ∪ {x ∈ 𝒜_rest ×ˢ ℬ | R x.1 x.2} := by
      intro ⟨L, M⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      by_cases hc : L.Meets M₁ ∧ L.Meets M₂
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx.1.1, hc⟩,
            hx.1.2⟩, hx.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx.1.1, hc⟩,
            hx.1.2⟩, hx.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : #{x ∈ 𝒜_com ×ˢ ℬ | R x.1 x.2} ≤ μ * #ℬ + #ℬ := by
    by_cases hAcom1 : #𝒜_com ≤ 1
    · calc #{x ∈ 𝒜_com ×ˢ ℬ | R x.1 x.2}
          ≤ #(𝒜_com ×ˢ ℬ) := Finset.card_filter_le _ _
        _ = #𝒜_com * #ℬ := Finset.card_product 𝒜_com ℬ
        _ ≤ 1 * #ℬ := Nat.mul_le_mul_right #ℬ hAcom1
        _ ≤ μ * #ℬ + #ℬ := by omega
    · have hAcom2 : 2 ≤ #𝒜_com := by omega
      have hb := hbiclique 𝒜_com ℬ (Finset.filter_subset _ 𝒜) Finset.Subset.rfl hAcom2 hℬ2
        hcom_meets_all
      omega
  have h2 : #{x ∈ 𝒜_rest ×ˢ ℬ | R x.1 x.2} ≤ #𝒜 := by
    have hsum_eq : #{x ∈ 𝒜_rest ×ˢ ℬ | R x.1 x.2} =
        ∑ L ∈ 𝒜_rest, #{M ∈ ℬ | R L M} := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases h : R L M <;> simp [h]
    rw [hsum_eq]
    calc ∑ L ∈ 𝒜_rest, #{M ∈ ℬ | R L M}
        ≤ ∑ L ∈ 𝒜_rest, #{M ∈ ℬ | L.Meets M} := by
          refine Finset.sum_le_sum fun L hL ↦ Finset.card_le_card fun M hM ↦ ?_
          rw [Finset.mem_filter] at hM ⊢
          exact ⟨hM.1, hR_sub L (Finset.mem_filter.mp hL).1 M hM.1 hM.2⟩
      _ ≤ ∑ _L ∈ 𝒜_rest, 1 := Finset.sum_le_sum fun L hL ↦
          hdeg_rest L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
      _ = #𝒜_rest := by simp
      _ ≤ #𝒜 := Finset.card_filter_le _ _
  omega

end QuadricRestricted

/-! ### 2. Balanced skew-line restricted incidence bound -/

section BalancedSkewRestricted

private lemma sum_pow_le_pow_sum_r {ι : Type*} (s : Finset ι) (f : ι → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ s, f i ^ m ≤ (∑ i ∈ s, f i) ^ m := by
  have hterm : ∀ i ∈ s, f i ^ m ≤ f i * (∑ j ∈ s, f j) ^ (m - 1) := fun i hi ↦ by
    have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    calc f i ^ m = f i * f i ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ f i * (∑ j ∈ s, f j) ^ (m - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
  calc ∑ i ∈ s, f i ^ m
      ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ (m - 1) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) ^ (m - 1) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ s, f i) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]

private lemma sum_card_on_factors_le_r {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {D : ℕ} (hcharD : p = 0 ∨ D < p)
    (G : Finset (MvPolynomial (Fin 4) K))
    (hG_irr : ∀ g ∈ G, Irreducible g ∧ g.IsHomogeneous g.totalDegree ∧ 1 ≤ g.totalDegree)
    (hG_ndvd : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ g₁ ∣ g₂)
    (hG_sum : ∑ g ∈ G, g.totalDegree ≤ D)
    (ℒ : Finset (ProjLine K))
    [∀ g : MvPolynomial (Fin 4) K, DecidablePred fun L : ProjLine K ↦ VanishesOnLine g L] :
    (∑ g ∈ G, #{L ∈ ℒ | VanishesOnLine g L} ≤ #ℒ + D ^ 2) ∧
    (∑ g ∈ G, g.totalDegree * #{L ∈ ℒ | VanishesOnLine g L} ≤ D * #ℒ + D ^ 3) := by
  classical
  let ℒ_uniq : MvPolynomial (Fin 4) K → Finset (ProjLine K) := fun g ↦
    ℒ.filter fun L ↦ VanishesOnLine g L ∧ ∀ g' ∈ G, g' ≠ g → ¬ VanishesOnLine g' L
  let ℒ_mult : MvPolynomial (Fin 4) K → Finset (ProjLine K) := fun g ↦
    ℒ.filter fun L ↦ VanishesOnLine g L ∧ ∃ g' ∈ G, g' ≠ g ∧ VanishesOnLine g' L
  have huniq_disj : (G : Set (MvPolynomial (Fin 4) K)).PairwiseDisjoint ℒ_uniq := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (ℒ_uniq g₁) (ℒ_uniq g₂)
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    simp only [ℒ_uniq, Finset.mem_filter] at hL1 hL2
    exact hL1.2.2 g₂ hg₂ hne.symm hL2.2.1
  have huniq_sum : ∑ g ∈ G, #(ℒ_uniq g) ≤ #ℒ := by
    rw [← Finset.card_biUnion huniq_disj]
    refine Finset.card_le_card fun L hL ↦ ?_
    obtain ⟨g, _, hLg⟩ := Finset.mem_biUnion.mp hL
    exact (Finset.mem_filter.mp hLg).1
  have hmult_le : ∀ g ∈ G, #(ℒ_mult g) ≤ g.totalDegree * D := by
    intro g hg
    obtain ⟨hg_irr, hg_hom, hg_pos⟩ := hG_irr g hg
    have hg_le_D : g.totalDegree ≤ D :=
      (Finset.single_le_sum (f := fun h : MvPolynomial (Fin 4) K ↦ h.totalDegree)
        (fun _ _ ↦ Nat.zero_le _) hg).trans hG_sum
    have hcov : ℒ_mult g ⊆ (G.erase g).biUnion
        (fun g' ↦ ℒ.filter fun L ↦ VanishesOnLine g L ∧ VanishesOnLine g' L) := by
      intro L hL
      simp only [ℒ_mult, Finset.mem_filter] at hL
      obtain ⟨g', hg'G, hne, hvg'⟩ := hL.2.2
      exact Finset.mem_biUnion.mpr ⟨g', Finset.mem_erase.mpr ⟨hne, hg'G⟩,
        Finset.mem_filter.mpr ⟨hL.1, hL.2.1, hvg'⟩⟩
    calc #(ℒ_mult g)
        ≤ #((G.erase g).biUnion
            (fun g' ↦ ℒ.filter fun L ↦ VanishesOnLine g L ∧ VanishesOnLine g' L)) :=
          Finset.card_le_card hcov
      _ ≤ ∑ g' ∈ G.erase g, #{L ∈ ℒ | VanishesOnLine g L ∧ VanishesOnLine g' L} :=
          Finset.card_biUnion_le
      _ ≤ ∑ g' ∈ G.erase g, g.totalDegree * g'.totalDegree := by
          refine Finset.sum_le_sum fun g' hg' ↦ ?_
          have hne : g' ≠ g := (Finset.mem_erase.mp hg').1
          have hg'G : g' ∈ G := (Finset.mem_erase.mp hg').2
          exact card_lines_on_surface_inter_le hg_pos (hcharD.imp id fun h ↦ by omega)
            hg_hom hg_irr (hG_irr g' hg'G).2.1 (hG_ndvd g hg g' hg'G hne.symm)
            (ℒ.filter fun L ↦ VanishesOnLine g L ∧ VanishesOnLine g' L)
            (fun L hL ↦ (Finset.mem_filter.mp hL).2)
      _ = g.totalDegree * ∑ g' ∈ G.erase g, g'.totalDegree := (Finset.mul_sum _ _ _).symm
      _ ≤ g.totalDegree * ∑ g' ∈ G, g'.totalDegree :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.erase_subset g G))
      _ ≤ g.totalDegree * D := Nat.mul_le_mul_left _ hG_sum
  have hsplit : ∀ g ∈ G, #{L ∈ ℒ | VanishesOnLine g L} ≤ #(ℒ_uniq g) + g.totalDegree * D := by
    intro g hg
    have hsub : {L ∈ ℒ | VanishesOnLine g L} ⊆ ℒ_uniq g ∪ ℒ_mult g := by
      intro L hL
      rw [Finset.mem_filter] at hL
      by_cases hex : ∃ g' ∈ G, g' ≠ g ∧ VanishesOnLine g' L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL.1, hL.2, hex⟩)
      · push Not at hex
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL.1, hL.2, hex⟩)
    calc #{L ∈ ℒ | VanishesOnLine g L}
        ≤ #(ℒ_uniq g ∪ ℒ_mult g) := Finset.card_le_card hsub
      _ ≤ #(ℒ_uniq g) + #(ℒ_mult g) := Finset.card_union_le _ _
      _ ≤ #(ℒ_uniq g) + g.totalDegree * D := Nat.add_le_add_left (hmult_le g hg) _
  constructor
  · calc ∑ g ∈ G, #{L ∈ ℒ | VanishesOnLine g L}
        ≤ ∑ g ∈ G, (#(ℒ_uniq g) + g.totalDegree * D) := Finset.sum_le_sum hsplit
      _ = (∑ g ∈ G, #(ℒ_uniq g)) + (∑ g ∈ G, g.totalDegree) * D := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ #ℒ + D * D := Nat.add_le_add huniq_sum (Nat.mul_le_mul_right D hG_sum)
      _ = #ℒ + D ^ 2 := by ring
  · have hdeg_le : ∀ g ∈ G, g.totalDegree ≤ D := fun g hg ↦
      (Finset.single_le_sum (f := fun h : MvPolynomial (Fin 4) K ↦ h.totalDegree)
        (fun _ _ ↦ Nat.zero_le _) hg).trans hG_sum
    have hsum_sq : ∑ g ∈ G, g.totalDegree ^ 2 ≤ D ^ 2 :=
      (sum_pow_le_pow_sum_r G (fun g ↦ g.totalDegree) (by omega)).trans
        (Nat.pow_le_pow_left hG_sum 2)
    calc ∑ g ∈ G, g.totalDegree * #{L ∈ ℒ | VanishesOnLine g L}
        ≤ ∑ g ∈ G, g.totalDegree * (#(ℒ_uniq g) + g.totalDegree * D) :=
          Finset.sum_le_sum fun g hg ↦ Nat.mul_le_mul_left _ (hsplit g hg)
      _ = (∑ g ∈ G, g.totalDegree * #(ℒ_uniq g)) +
            (∑ g ∈ G, g.totalDegree ^ 2) * D := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ ↦ by ring
      _ ≤ (∑ g ∈ G, D * #(ℒ_uniq g)) + D ^ 2 * D :=
          Nat.add_le_add
            (Finset.sum_le_sum fun g hg ↦ Nat.mul_le_mul_right _ (hdeg_le g hg))
            (Nat.mul_le_mul_right D hsum_sq)
      _ = D * (∑ g ∈ G, #(ℒ_uniq g)) + D ^ 3 := by rw [← Finset.mul_sum]; ring
      _ ≤ D * #ℒ + D ^ 3 := Nat.add_le_add_right (Nat.mul_le_mul_left D huniq_sum) _

private lemma real_bound_of_balanced_nat {A D μ I : ℕ} (hApos : 0 < A) (hD_sq_le : D ^ 2 ≤ 26 * A)
    (hI_nat : I ≤ 801 * D * A + 1200 * D ^ 3 + μ * (A + D ^ 2) + 2 * (A + D ^ 2)) :
    (I : ℝ) ≤ (200000 : ℝ) * ((A : ℝ) * Real.sqrt (A : ℝ) + (μ : ℝ) * (A : ℝ)) := by
  have hA_real_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hApos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA_real_ge1
  have hD_sq_real : (D : ℝ) ^ 2 ≤ 26 * (A : ℝ) := by exact_mod_cast hD_sq_le
  have hD_real : (D : ℝ) ≤ 6 * Real.sqrt (A : ℝ) := by
    have h1 : (D : ℝ) ^ 2 ≤ (6 * Real.sqrt (A : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg A)]
      nlinarith
    have hnn : 0 ≤ 6 * Real.sqrt (A : ℝ) := by positivity
    nlinarith [sq_nonneg ((D : ℝ) - 6 * Real.sqrt (A : ℝ)), Nat.cast_nonneg (α := ℝ) D, hnn]
  have hD_cube_real : (D : ℝ) ^ 3 ≤ 156 * ((A : ℝ) * Real.sqrt (A : ℝ)) := by
    have h1 : (D : ℝ) ^ 3 = (D : ℝ) ^ 2 * (D : ℝ) := by ring
    rw [h1]
    have h2 : (D : ℝ) ^ 2 * (D : ℝ) ≤ (26 * (A : ℝ)) * (6 * Real.sqrt (A : ℝ)) :=
      mul_le_mul hD_sq_real hD_real (Nat.cast_nonneg D) (by positivity)
    linarith
  have hI_real : (I : ℝ) ≤
      801 * (D : ℝ) * (A : ℝ) + 1200 * (D : ℝ) ^ 3 +
        (μ : ℝ) * ((A : ℝ) + (D : ℝ) ^ 2) + 2 * ((A : ℝ) + (D : ℝ) ^ 2) := by
    exact_mod_cast hI_nat
  have hA_le_Asqrt : (A : ℝ) ≤ (A : ℝ) * Real.sqrt (A : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg A) hsqrt_ge1
  have hterm1 : 801 * (D : ℝ) * (A : ℝ) ≤ 4806 * ((A : ℝ) * Real.sqrt (A : ℝ)) := by
    nlinarith [hD_real, Nat.cast_nonneg (α := ℝ) A]
  have hterm2 : 1200 * (D : ℝ) ^ 3 ≤ 187200 * ((A : ℝ) * Real.sqrt (A : ℝ)) := by
    linarith [hD_cube_real]
  have hterm3 : (μ : ℝ) * ((A : ℝ) + (D : ℝ) ^ 2) ≤ 27 * ((μ : ℝ) * (A : ℝ)) := by
    have hle : (A : ℝ) + (D : ℝ) ^ 2 ≤ 27 * (A : ℝ) := by linarith [hD_sq_real]
    have hμ_nn : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
    nlinarith
  have hterm4 : 2 * ((A : ℝ) + (D : ℝ) ^ 2) ≤ 54 * ((A : ℝ) * Real.sqrt (A : ℝ)) := by
    nlinarith [hD_sq_real, hA_le_Asqrt]
  have hsqrt_nn : 0 ≤ (A : ℝ) * Real.sqrt (A : ℝ) := by positivity
  have hμA_nn : 0 ≤ (μ : ℝ) * (A : ℝ) := by positivity
  linarith

private theorem card_meets_balanced_skew_lines_restricted_le
    (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (𝒜 ℬ : Finset (ProjLine K)) (R : ProjLine K → ProjLine K → Prop) (μ : ℕ)
    (hBA : #ℬ ≤ #𝒜) (hchar : p = 0 ∨ 5000 * #𝒜 < p ^ 2)
    (hR_sub : ∀ L ∈ 𝒜, ∀ M ∈ ℬ, R L M → L.Meets M)
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (hbiclique : ∀ (𝒜' ℬ' : Finset (ProjLine K)),
      𝒜' ⊆ 𝒜 → ℬ' ⊆ ℬ → 2 ≤ #𝒜' → 2 ≤ #ℬ' →
      (∀ L ∈ 𝒜', ∀ M ∈ ℬ', L.Meets M) →
      ∀ [DecidablePred fun x : ProjLine K × ProjLine K ↦ R x.1 x.2],
        #{x ∈ 𝒜' ×ˢ ℬ' | R x.1 x.2} ≤ μ * #ℬ')
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ R x.1 x.2] :
    (#{x ∈ 𝒜 ×ˢ ℬ | R x.1 x.2} : ℝ) ≤
      (200000 : ℝ) * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ) + (μ : ℝ) * (#𝒜 : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos #𝒜 with hA0 | hApos
  · have hB0 : #ℬ = 0 := Nat.le_zero.mp (hBA.trans_eq hA0)
    rw [Finset.card_eq_zero.mp hA0, Finset.card_eq_zero.mp hB0]
    simp
  let D : ℕ := Nat.sqrt (12 * #𝒜) + 1
  have hD_sq_gt : 12 * #𝒜 < D ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (12 * #𝒜)
    simpa [D, sq] using hlt
  have hD_sq_le : D ^ 2 ≤ 26 * #𝒜 := by
    set s := Nat.sqrt (12 * #𝒜)
    have hs2 : s ^ 2 ≤ 12 * #𝒜 := by simpa [sq] using Nat.sqrt_le (12 * #𝒜)
    have h2s : 2 * s ≤ s ^ 2 + 1 := by
      cases s with
      | zero => simp
      | succ m => nlinarith
    have hD2 : D ^ 2 = s ^ 2 + 2 * s + 1 := by dsimp only [D]; ring
    omega
  have hchar10D : p = 0 ∨ 10 * D < p := by
    rcases hchar with rfl | hlt
    · exact Or.inl rfl
    · right
      by_contra hle
      push Not at hle
      have hsq : p ^ 2 ≤ (10 * D) ^ 2 := Nat.pow_le_pow_left hle 2
      have h100 : (10 * D) ^ 2 = 100 * D ^ 2 := by ring
      omega
  have hparam : 6 * #(𝒜 ∪ ℬ) < (D + 3) * (D + 2) := by
    have hu : #(𝒜 ∪ ℬ) ≤ 2 * #𝒜 := (Finset.card_union_le 𝒜 ℬ).trans (by omega)
    have hD2_lt : D ^ 2 < (D + 3) * (D + 2) := by nlinarith
    omega
  obtain ⟨f, hf0, hfD, hf_van⟩ := exists_homogeneous_vanishesOnLine (𝒜 ∪ ℬ) D hparam
  obtain ⟨G, hG_irr, hG_ndvd, hG_sum, hG_cov⟩ :=
    exists_irreducible_factors_of_isHomogeneous D f hf0 hfD
  let I_R := (𝒜 ×ˢ ℬ).filter fun x ↦ R x.1 x.2
  let I_same := I_R.filter fun x ↦ ∃ g ∈ G, VanishesOnLine g x.1 ∧ VanishesOnLine g x.2
  let I_cross := I_R.filter fun x ↦ ∀ g ∈ G, ¬ (VanishesOnLine g x.1 ∧ VanishesOnLine g x.2)
  have hI_split : #I_R ≤ #I_same + #I_cross := by
    have hsub : I_R ⊆ I_same ∪ I_cross := by
      intro x hx
      by_cases h : ∃ g ∈ G, VanishesOnLine g x.1 ∧ VanishesOnLine g x.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hx, fun g hg hvg ↦ h ⟨g, hg, hvg⟩⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Cross-component bound: `I_cross ⊆ I_cross_all`, so `#I_cross ≤ D * #𝒜`.
  have hM_cov : ∀ M : ℬ, ∃ g ∈ G, VanishesOnLine g M.1 := fun M ↦
    hG_cov M.1 (hf_van M.1 (Finset.mem_union_right 𝒜 M.2))
  choose gOf hgOf_mem hgOf_van using hM_cov
  have hI_cross_le : #I_cross ≤ D * #𝒜 := by
    have hsub_cross : I_cross ⊆ (𝒜 ×ˢ ℬ).filter
        (fun x ↦ x.1.Meets x.2 ∧ ∀ g ∈ G, ¬ (VanishesOnLine g x.1 ∧ VanishesOnLine g x.2)) := by
      intro ⟨L, M⟩ hx
      simp only [I_cross, I_R, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨hx.1.1, hR_sub L hx.1.1.1 M hx.1.1.2 hx.1.2, hx.2⟩
    have hsum_L : #((𝒜 ×ˢ ℬ).filter
        (fun x ↦ x.1.Meets x.2 ∧ ∀ g ∈ G, ¬ (VanishesOnLine g x.1 ∧ VanishesOnLine g x.2))) =
        ∑ L ∈ 𝒜, #{M ∈ ℬ | L.Meets M ∧ ∀ g ∈ G, ¬ (VanishesOnLine g L ∧ VanishesOnLine g M)} := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    calc #I_cross
        ≤ ∑ L ∈ 𝒜, #{M ∈ ℬ | L.Meets M ∧ ∀ g ∈ G, ¬ (VanishesOnLine g L ∧ VanishesOnLine g M)} :=
          (Finset.card_le_card hsub_cross).trans_eq hsum_L
      _ ≤ ∑ _L ∈ 𝒜, D := by
          refine Finset.sum_le_sum fun L _ ↦ ?_
          let ℬ_L := {M ∈ ℬ | L.Meets M ∧ ∀ g ∈ G, ¬ (VanishesOnLine g L ∧ VanishesOnLine g M)}
          let G_notL := G.filter fun g ↦ ¬ VanishesOnLine g L
          have hcov_L : ℬ_L ⊆ G_notL.biUnion
              (fun g ↦ {M ∈ ℬ.filter (fun M ↦ VanishesOnLine g M) | L.Meets M}) := by
            intro M hM
            simp only [ℬ_L, Finset.mem_filter] at hM
            let g := gOf ⟨M, hM.1⟩
            have hgG : g ∈ G := hgOf_mem ⟨M, hM.1⟩
            have hgv : VanishesOnLine g M := hgOf_van ⟨M, hM.1⟩
            have hnv : ¬ VanishesOnLine g L := fun hL ↦ hM.2.2 g hgG ⟨hL, hgv⟩
            exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hgG, hnv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hM.1, hgv⟩, hM.2.1⟩⟩
          calc #ℬ_L
              ≤ #(G_notL.biUnion
                  (fun g ↦ {M ∈ ℬ.filter (fun M ↦ VanishesOnLine g M) | L.Meets M})) :=
                Finset.card_le_card hcov_L
            _ ≤ ∑ g ∈ G_notL, #{M ∈ ℬ.filter (fun M ↦ VanishesOnLine g M) | L.Meets M} :=
                Finset.card_biUnion_le
            _ ≤ ∑ g ∈ G_notL, g.totalDegree := by
                refine Finset.sum_le_sum fun g hg ↦ ?_
                rw [Finset.mem_filter] at hg
                exact card_meets_of_not_vanishesOnLine_le (hG_irr g hg.1).2.1 hg.2
                  (ℬ.filter fun M ↦ VanishesOnLine g M)
                  (fun M₁ hM₁ M₂ hM₂ ↦
                    hℬ_skew M₁ (Finset.mem_filter.mp hM₁).1 M₂ (Finset.mem_filter.mp hM₂).1)
                  (fun M hM ↦ (Finset.mem_filter.mp hM).2)
            _ ≤ ∑ g ∈ G, g.totalDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ G)
            _ ≤ D := hG_sum
      _ = #𝒜 * D := by simp
      _ = D * #𝒜 := Nat.mul_comm _ _
  -- Same-component bound via degree 1, degree 2 (restricted), and degree `≥ 3` surface bounds.
  let 𝒜_on : MvPolynomial (Fin 4) K → Finset (ProjLine K) :=
    fun g ↦ 𝒜.filter fun L ↦ VanishesOnLine g L
  let ℬ_on : MvPolynomial (Fin 4) K → Finset (ProjLine K) :=
    fun g ↦ ℬ.filter fun M ↦ VanishesOnLine g M
  have hI_same_cov : I_same ⊆ G.biUnion
      (fun g ↦ (𝒜_on g ×ˢ ℬ_on g).filter fun x ↦ R x.1 x.2) := by
    intro ⟨L, M⟩ hx
    simp only [I_same, I_R, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨g, hgG, hvL, hvM⟩ := hx.2
    exact Finset.mem_biUnion.mpr ⟨g, hgG, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx.1.1.1, hvL⟩,
        Finset.mem_filter.mpr ⟨hx.1.1.2, hvM⟩⟩, hx.1.2⟩⟩
  have hcomp_bound : ∀ g ∈ G,
      #((𝒜_on g ×ˢ ℬ_on g).filter fun x ↦ R x.1 x.2) ≤
        400 * (g.totalDegree * (#(𝒜_on g) + #(ℬ_on g)) + g.totalDegree ^ 3) +
          μ * #(ℬ_on g) + #(ℬ_on g) + #(𝒜_on g) := by
    intro g hg
    obtain ⟨hg_irr, hg_hom, hg_pos⟩ := hG_irr g hg
    have hg_le_D : g.totalDegree ≤ D :=
      (Finset.single_le_sum (f := fun h : MvPolynomial (Fin 4) K ↦ h.totalDegree)
        (fun _ _ ↦ Nat.zero_le _) hg).trans hG_sum
    have hA_sk : ∀ L₁ ∈ 𝒜_on g, ∀ L₂ ∈ 𝒜_on g, L₁ ≠ L₂ → ¬ L₁.Meets L₂ :=
      fun L₁ h1 L₂ h2 ↦ h𝒜_skew L₁ (Finset.mem_filter.mp h1).1 L₂ (Finset.mem_filter.mp h2).1
    have hB_sk : ∀ M₁ ∈ ℬ_on g, ∀ M₂ ∈ ℬ_on g, M₁ ≠ M₂ → ¬ M₁.Meets M₂ :=
      fun M₁ h1 M₂ h2 ↦ hℬ_skew M₁ (Finset.mem_filter.mp h1).1 M₂ (Finset.mem_filter.mp h2).1
    have hA_v : ∀ L ∈ 𝒜_on g, VanishesOnLine g L := fun L h ↦ (Finset.mem_filter.mp h).2
    have hB_v : ∀ M ∈ ℬ_on g, VanishesOnLine g M := fun M h ↦ (Finset.mem_filter.mp h).2
    have hR_le_meets : #((𝒜_on g ×ˢ ℬ_on g).filter fun x ↦ R x.1 x.2) ≤
        #((𝒜_on g ×ˢ ℬ_on g).filter fun x ↦ x.1.Meets x.2) := by
      refine Finset.card_le_card fun ⟨L, M⟩ hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨hx.1, hR_sub L (Finset.mem_filter.mp hx.1.1).1 M (Finset.mem_filter.mp hx.1.2).1 hx.2⟩
    by_cases h1 : g.totalDegree = 1
    · have hbd := card_meets_deg_one_le hg_irr.ne_zero (h1 ▸ hg_hom) (𝒜_on g) (ℬ_on g)
        hA_sk hB_sk hA_v hB_v
      have hpow : 1 ≤ g.totalDegree ^ 3 := by rw [h1]; norm_num
      omega
    · by_cases h2 : g.totalDegree = 2
      · have hbd := card_meets_deg_two_restricted_le (h2 ▸ hg_hom) hg_irr (𝒜_on g) (ℬ_on g) R μ
          (fun L hL M hM ↦ hR_sub L (Finset.mem_filter.mp hL).1 M (Finset.mem_filter.mp hM).1)
          hB_sk hA_v hB_v
          (fun 𝒜' ℬ' h𝒜' hℬ' h2A h2B hmeet ↦
            hbiclique 𝒜' ℬ' (h𝒜'.trans (Finset.filter_subset _ 𝒜))
              (hℬ'.trans (Finset.filter_subset _ ℬ)) h2A h2B hmeet)
        omega
      · have hge3 : 3 ≤ g.totalDegree := by omega
        have hchar_g : p = 0 ∨ 10 * g.totalDegree < p := hchar10D.imp id fun h ↦ by omega
        have hbd := card_meets_deg_ge_three_le hge3 hchar_g hg_hom hg_irr (𝒜_on g) (ℬ_on g)
          hA_sk hB_sk hA_v hB_v
        omega
  obtain ⟨hsumA1, hsumA_deg⟩ :=
    sum_card_on_factors_le_r (hchar10D.imp id fun h ↦ by omega) G hG_irr hG_ndvd hG_sum 𝒜
  obtain ⟨hsumB1, hsumB_deg⟩ :=
    sum_card_on_factors_le_r (hchar10D.imp id fun h ↦ by omega) G hG_irr hG_ndvd hG_sum ℬ
  have hsum_cube : ∑ g ∈ G, g.totalDegree ^ 3 ≤ D ^ 3 :=
    (sum_pow_le_pow_sum_r G (fun g ↦ g.totalDegree) (by omega)).trans
      (Nat.pow_le_pow_left hG_sum 3)
  have hI_same_le : #I_same ≤
      800 * D * #𝒜 + 1200 * D ^ 3 + μ * (#𝒜 + D ^ 2) + 2 * (#𝒜 + D ^ 2) := by
    have h1 : #I_same ≤ ∑ g ∈ G,
        (400 * (g.totalDegree * (#(𝒜_on g) + #(ℬ_on g)) + g.totalDegree ^ 3) +
          μ * #(ℬ_on g) + #(ℬ_on g) + #(𝒜_on g)) :=
      ((Finset.card_le_card hI_same_cov).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum hcomp_bound)
    have hexp : ∑ g ∈ G,
          (400 * (g.totalDegree * (#(𝒜_on g) + #(ℬ_on g)) + g.totalDegree ^ 3) +
            μ * #(ℬ_on g) + #(ℬ_on g) + #(𝒜_on g)) =
        400 * ((∑ g ∈ G, g.totalDegree * #(𝒜_on g)) +
            (∑ g ∈ G, g.totalDegree * #(ℬ_on g)) + (∑ g ∈ G, g.totalDegree ^ 3)) +
          μ * (∑ g ∈ G, #(ℬ_on g)) + (∑ g ∈ G, #(ℬ_on g)) + (∑ g ∈ G, #(𝒜_on g)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp] at h1
    have hB1' : ∑ g ∈ G, #(ℬ_on g) ≤ #𝒜 + D ^ 2 := hsumB1.trans (Nat.add_le_add_right hBA _)
    have hBdeg' : ∑ g ∈ G, g.totalDegree * #(ℬ_on g) ≤ D * #𝒜 + D ^ 3 :=
      hsumB_deg.trans (Nat.add_le_add_right (Nat.mul_le_mul_left D hBA) _)
    nlinarith [h1, hsumA1, hsumA_deg, hB1', hBdeg', hsum_cube]
  have hI_nat : #I_R ≤ 801 * D * #𝒜 + 1200 * D ^ 3 + μ * (#𝒜 + D ^ 2) + 2 * (#𝒜 + D ^ 2) := by
    nlinarith [hI_split, hI_same_le, hI_cross_le]
  exact real_bound_of_balanced_nat hApos hD_sq_le hI_nat

end BalancedSkewRestricted

/-! ### 3. Restricted Rudnev point–plane incidence theorem over arbitrary fields -/

section RestrictedPointPlane

private def mapFin4R (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (Fin 4 → F) →ₛₗ[algebraMap F K] (Fin 4 → K) where
  toFun v i := algebraMap F K (v i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul _ _ _

private lemma mapFin4R_injective (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Injective (mapFin4R F K) :=
  fun _ _ h ↦ funext fun i ↦ (algebraMap F K).injective (congr_fun h i)

private lemma map_mapFin4R_injective (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Injective (Projectivization.map (mapFin4R F K) (mapFin4R_injective F K)) := by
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
    simp only [Pi.smul_apply, smul_eq_mul, mapFin4R, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hvi0 : algebraMap F K (v i₀) ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hi₀
    rw [map_div₀]
    exact eq_div_of_mul_eq hvi0 h0
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨u i₀ / v i₀, funext fun j ↦ (algebraMap F K).injective ?_⟩
  have hj := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul, mapFin4R, LinearMap.coe_mk, AddHom.coe_mk, hc_eq] at hj
  simpa [map_mul] using hj

private lemma finset_card_filter_union_left_le_r {α β : Type*} [DecidableEq α]
    (P : α × β → Prop) [DecidablePred P] (A₁ A₂ : Finset α) (B : Finset β) :
    #{x ∈ (A₁ ∪ A₂) ×ˢ B | P x} ≤
      #{x ∈ A₁ ×ˢ B | P x} + #{x ∈ A₂ ×ˢ B | P x} := by
  classical
  calc #{x ∈ (A₁ ∪ A₂) ×ˢ B | P x}
      = #{x ∈ (A₁ ×ˢ B) ∪ (A₂ ×ˢ B) | P x} := by rw [Finset.union_product]
    _ = #({x ∈ A₁ ×ˢ B | P x} ∪ {x ∈ A₂ ×ˢ B | P x}) := by rw [Finset.filter_union]
    _ ≤ #{x ∈ A₁ ×ˢ B | P x} + #{x ∈ A₂ ×ˢ B | P x} := Finset.card_union_le _ _

private lemma finset_card_filter_union_right_le_r {α β : Type*} [DecidableEq β]
    (P : α × β → Prop) [DecidablePred P] (A : Finset α) (B₁ B₂ : Finset β) :
    #{x ∈ A ×ˢ (B₁ ∪ B₂) | P x} ≤
      #{x ∈ A ×ˢ B₁ | P x} + #{x ∈ A ×ˢ B₂ | P x} := by
  classical
  calc #{x ∈ A ×ˢ (B₁ ∪ B₂) | P x}
      = #{x ∈ (A ×ˢ B₁) ∪ (A ×ˢ B₂) | P x} := by rw [Finset.product_union]
    _ = #({x ∈ A ×ˢ B₁ | P x} ∪ {x ∈ A ×ˢ B₂ | P x}) := by rw [Finset.filter_union]
    _ ≤ #{x ∈ A ×ˢ B₁ | P x} + #{x ∈ A ×ˢ B₂ | P x} := Finset.card_union_le _ _

private lemma finset_subadditive_partition_r {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf0 : f ∅ ≤ 0) (hfu : ∀ A B, f (A ∪ B) ≤ f A + f B)
    {B : ℝ} (hB : 0 ≤ B) {m : ℕ} :
    ∀ {t : ℕ} {S : Finset α}, #S ≤ t * m → (∀ T ⊆ S, #T ≤ m → f T ≤ B) → f S ≤ (t : ℝ) * B
  | 0, S, hcard, _ => by
    simp only [zero_mul, nonpos_iff_eq_zero, Finset.card_eq_zero] at hcard
    subst hcard; simpa using hf0
  | t + 1, S, hcard, hsmall => by
    by_cases hSm : #S ≤ m
    · exact (hsmall S Finset.Subset.rfl hSm).trans
        ((one_mul B).symm.trans_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos t) hB))
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt (not_le.mp hSm))
      have hsdiff : #(S \ T) ≤ t * m := by
        rw [Finset.card_sdiff_of_subset hTS, hTcard]; rw [Nat.succ_mul] at hcard; omega
      have hrec := finset_subadditive_partition_r hf0 hfu hB hsdiff
        fun U hUS hUm ↦ hsmall U (hUS.trans Finset.sdiff_subset) hUm
      calc f S = f (T ∪ (S \ T)) := by rw [Finset.union_sdiff_of_subset hTS]
        _ ≤ f T + f (S \ T) := hfu T (S \ T)
        _ ≤ B + (t : ℝ) * B := add_le_add (hsmall T hTS hTcard.le) hrec
        _ = ((t + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- **Restricted Rudnev point–plane incidence theorem** over arbitrary fields `F : Type u`:
if `R` is a sub-relation of orthogonality on `P ×ˢ Q` (`#P ≤ #Q`, `p ≠ 0 → #P < p ^ 2`) such that
every complete orthogonal biclique `P₀ ×ˢ Q₀ ⊆ P ×ˢ Q` with `#P₀ ≥ 2, #Q₀ ≥ 2` contains at most
`μ * #Q₀` pairs satisfying `R`, then `#{x ∈ P ×ˢ Q | R x.1 x.2} ≤ C * (#Q * √#P + μ * #Q)`. -/
public theorem rudnev_point_plane_incidence_restricted :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (P Q : Finset (ℙ F (Fin 4 → F)))
        (R : ℙ F (Fin 4 → F) → ℙ F (Fin 4 → F) → Prop) (μ : ℕ),
        #P ≤ #Q → (p ≠ 0 → #P < p ^ 2) →
        (∀ x ∈ P, ∀ y ∈ Q, R x y → x.orthogonal y) →
        (∀ (P₀ Q₀ : Finset (ℙ F (Fin 4 → F))),
          P₀ ⊆ P → Q₀ ⊆ Q → 2 ≤ #P₀ → 2 ≤ #Q₀ →
          (∀ x ∈ P₀, ∀ y ∈ Q₀, x.orthogonal y) →
          ∀ [DecidablePred fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ R x.1 x.2],
            #{x ∈ P₀ ×ˢ Q₀ | R x.1 x.2} ≤ μ * #Q₀) →
        ∀ [DecidablePred fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ R x.1 x.2],
          (#{x ∈ P ×ˢ Q | R x.1 x.2} : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (μ : ℝ) * (#Q : ℝ)) := by
  let M₀ : ℕ := 5000
  let C₀ : ℝ := 200000
  let C : ℝ := max (2 * (M₀ : ℝ) + 2) (4 * C₀ * (M₀ : ℝ))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro F _ p _ P Q R μ hPQ hpP hR_sub hbiclique _
  classical
  set RHS : ℝ := (#Q : ℝ) * Real.sqrt (#P : ℝ) + (μ : ℝ) * (#Q : ℝ)
  have hRHS_nn : 0 ≤ RHS := by positivity
  by_cases hPsmall : #P ≤ 4 * M₀
  · have htriv : (#{x ∈ P ×ˢ Q | R x.1 x.2} : ℝ) ≤ (#P : ℝ) * (#Q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product P Q)
    have hsqrtP : Real.sqrt (#P : ℝ) ≤ 2 * (M₀ : ℝ) + 2 := by
      have h1 : (#P : ℝ) ≤ (2 * (M₀ : ℝ) + 2) ^ 2 := by
        have hle : (#P : ℝ) ≤ 4 * (M₀ : ℝ) := by exact_mod_cast hPsmall
        have hM : (1 : ℝ) ≤ (M₀ : ℝ) := by norm_num [M₀]
        nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (M₀ : ℝ) + 2)]
      exact Real.sqrt_le_sqrt h1
    have hPmul : (#P : ℝ) ≤ (2 * (M₀ : ℝ) + 2) * Real.sqrt (#P : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg #P)).symm.trans_le
        (mul_le_mul_of_nonneg_right hsqrtP (Real.sqrt_nonneg _))
    calc (#{x ∈ P ×ˢ Q | R x.1 x.2} : ℝ)
        ≤ (#P : ℝ) * (#Q : ℝ) := htriv
      _ ≤ ((2 * (M₀ : ℝ) + 2) * Real.sqrt (#P : ℝ)) * (#Q : ℝ) :=
          mul_le_mul_of_nonneg_right hPmul (Nat.cast_nonneg _)
      _ = (2 * (M₀ : ℝ) + 2) * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by ring
      _ ≤ C * RHS := mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
          (by positivity) (by positivity)
  · have hPgt : 4 * M₀ < #P := not_le.mp hPsmall
    let m : ℕ := #P / (2 * M₀) + 1
    have hm_mul : M₀ * m < #P := by
      have h1 : (#P / (2 * M₀)) * (2 * M₀) ≤ #P := Nat.div_mul_le_self #P (2 * M₀)
      have h2 : M₀ * m = M₀ * (#P / (2 * M₀)) + M₀ := by dsimp [m]; ring
      omega
    have hP_le_2Mm : #P ≤ (2 * M₀) * m :=
      (Nat.lt_mul_div_succ #P (by omega : 0 < 2 * M₀)).le
    have hbal : ∀ (S : Finset (ℙ F (Fin 4 → F))) (T : Finset (ℙ F (Fin 4 → F))),
        S ⊆ P → T ⊆ Q → #S ≤ m → #T ≤ #S →
        (#{x ∈ S ×ˢ T | R x.1 x.2} : ℝ) ≤
          C₀ * ((#S : ℝ) * Real.sqrt (#S : ℝ) + (μ : ℝ) * (#S : ℝ)) := by
      intro S T hSP hTQ hSm hTS
      let K := AlgebraicClosure F
      have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
      let emb : ℙ F (Fin 4 → F) ↪ ℙ K (Fin 4 → K) :=
        ⟨Projectivization.map (mapFin4R F K) (mapFin4R_injective F K),
          map_mapFin4R_injective F K⟩
      let S' : Finset (ℙ K (Fin 4 → K)) := S.map emb
      let T' : Finset (ℙ K (Fin 4 → K)) := T.map emb
      have horth_iff : ∀ (a b : ℙ F (Fin 4 → F)), (emb a).orthogonal (emb b) ↔ a.orthogonal b := by
        intro a b
        induction a using Projectivization.ind with | h u hu =>
        induction b using Projectivization.ind with | h v hv =>
        change (Projectivization.map (mapFin4R F K) (mapFin4R_injective F K) (mk F u hu)).orthogonal
          (Projectivization.map (mapFin4R F K) (mapFin4R_injective F K) (mk F v hv)) ↔ _
        rw [Projectivization.map_mk, Projectivization.map_mk,
          Projectivization.orthogonal_mk, Projectivization.orthogonal_mk]
        simp only [dotProduct, mapFin4R, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum : (∑ i : Fin 4, algebraMap F K (u i) * algebraMap F K (v i)) =
            algebraMap F K (∑ i : Fin 4, u i * v i) := by rw [map_sum]; simp [map_mul]
        rw [hsum, map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective]
      obtain ⟨mapP, mapQ, hinjP, hinjQ, hskewP, hskewQ, hmeetsPQ⟩ :=
        exists_skew_projLines_maps_of_point_plane S' T'
      let 𝒜 : Finset (ProjLine K) := S'.image mapP
      let ℬ : Finset (ProjLine K) := T'.image mapQ
      have h𝒜card : #𝒜 = #S := by rw [Finset.card_image_of_injOn hinjP, Finset.card_map]
      have hℬcard : #ℬ = #T := by rw [Finset.card_image_of_injOn hinjQ, Finset.card_map]
      -- Push the relation `R` forward along `mapP ∘ emb` and `mapQ ∘ emb`.
      let R_L : ProjLine K → ProjLine K → Prop := fun L M ↦
        ∃ a ∈ S, ∃ b ∈ T, mapP (emb a) = L ∧ mapQ (emb b) = M ∧ R a b
      have hRL_iff : ∀ a ∈ S, ∀ b ∈ T, R_L (mapP (emb a)) (mapQ (emb b)) ↔ R a b := by
        intro a ha b hb
        constructor
        · rintro ⟨a', ha', b', hb', hL, hM, hRab⟩
          have ha_eq : a' = a := emb.injective
            (hinjP (Finset.mem_map_of_mem _ ha') (Finset.mem_map_of_mem _ ha) hL)
          have hb_eq : b' = b := emb.injective
            (hinjQ (Finset.mem_map_of_mem _ hb') (Finset.mem_map_of_mem _ hb) hM)
          exact ha_eq ▸ hb_eq ▸ hRab
        · intro hRab
          exact ⟨a, ha, b, hb, rfl, rfl, hRab⟩
      have hRL_sub : ∀ L ∈ 𝒜, ∀ M ∈ ℬ, R_L L M → L.Meets M := by
        rintro L _ M _ ⟨a, ha, b, hb, rfl, rfl, hRab⟩
        rw [hmeetsPQ (emb a) (Finset.mem_map_of_mem _ ha) (emb b) (Finset.mem_map_of_mem _ hb),
          horth_iff]
        exact hR_sub a (hSP ha) b (hTQ hb) hRab
      have hskewA : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂ := by
        intro L₁ hL₁ L₂ hL₂ hne
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hL₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hL₂
        exact hskewP p₁ hp₁ p₂ hp₂ (fun h ↦ hne (congr_arg mapP h))
      have hskewB : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂ := by
        intro M₁ hM₁ M₂ hM₂ hne
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hM₁
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hM₂
        exact hskewQ q₁ hq₁ q₂ hq₂ (fun h ↦ hne (congr_arg mapQ h))
      have hbiclique_L : ∀ (𝒜' ℬ' : Finset (ProjLine K)),
          𝒜' ⊆ 𝒜 → ℬ' ⊆ ℬ → 2 ≤ #𝒜' → 2 ≤ #ℬ' →
          (∀ L ∈ 𝒜', ∀ M ∈ ℬ', L.Meets M) →
          ∀ [DecidablePred fun x : ProjLine K × ProjLine K ↦ R_L x.1 x.2],
            #{x ∈ 𝒜' ×ˢ ℬ' | R_L x.1 x.2} ≤ μ * #ℬ' := by
        intro 𝒜' ℬ' h𝒜' hℬ' h2A h2B hmeet _
        let P₀ : Finset (ℙ F (Fin 4 → F)) := {a ∈ S | mapP (emb a) ∈ 𝒜'}
        let Q₀ : Finset (ℙ F (Fin 4 → F)) := {b ∈ T | mapQ (emb b) ∈ ℬ'}
        have hP₀_card : #P₀ = #𝒜' := by
          refine Finset.card_bij (fun a _ ↦ mapP (emb a)) ?_ ?_ ?_
          · intro a ha; exact (Finset.mem_filter.mp ha).2
          · intro a₁ ha₁ a₂ ha₂ heq
            exact emb.injective (hinjP (Finset.mem_map_of_mem _ (Finset.mem_filter.mp ha₁).1)
              (Finset.mem_map_of_mem _ (Finset.mem_filter.mp ha₂).1) heq)
          · intro L hL
            obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp (h𝒜' hL)
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp'
            exact ⟨a, Finset.mem_filter.mpr ⟨ha, hL⟩, rfl⟩
        have hQ₀_card : #Q₀ = #ℬ' := by
          refine Finset.card_bij (fun b _ ↦ mapQ (emb b)) ?_ ?_ ?_
          · intro b hb; exact (Finset.mem_filter.mp hb).2
          · intro b₁ hb₁ b₂ hb₂ heq
            exact emb.injective (hinjQ (Finset.mem_map_of_mem _ (Finset.mem_filter.mp hb₁).1)
              (Finset.mem_map_of_mem _ (Finset.mem_filter.mp hb₂).1) heq)
          · intro M hM
            obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp (hℬ' hM)
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq'
            exact ⟨b, Finset.mem_filter.mpr ⟨hb, hM⟩, rfl⟩
        have horth0 : ∀ a ∈ P₀, ∀ b ∈ Q₀, a.orthogonal b := by
          intro a ha b hb
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          rw [← horth_iff, ← hmeetsPQ (emb a) (Finset.mem_map_of_mem _ ha'.1)
            (emb b) (Finset.mem_map_of_mem _ hb'.1)]
          exact hmeet _ ha'.2 _ hb'.2
        have hinc_eq : #{x ∈ 𝒜' ×ˢ ℬ' | R_L x.1 x.2} = #{x ∈ P₀ ×ˢ Q₀ | R x.1 x.2} := by
          refine (Finset.card_bij (fun x _ ↦ (mapP (emb x.1), mapQ (emb x.2))) ?_ ?_ ?_).symm
          · rintro ⟨a, b⟩ hx
            simp only [Finset.mem_filter, Finset.mem_product, P₀, Q₀] at hx ⊢
            exact ⟨⟨hx.1.1.2, hx.1.2.2⟩, (hRL_iff a hx.1.1.1 b hx.1.2.1).mpr hx.2⟩
          · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [Finset.mem_filter, Finset.mem_product, P₀, Q₀] at h₁ h₂
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext
              (emb.injective (hinjP (Finset.mem_map_of_mem _ h₁.1.1.1)
                (Finset.mem_map_of_mem _ h₂.1.1.1) heq.1))
              (emb.injective (hinjQ (Finset.mem_map_of_mem _ h₁.1.2.1)
                (Finset.mem_map_of_mem _ h₂.1.2.1) heq.2))
          · rintro ⟨L, M⟩ hx
            simp only [Finset.mem_filter, Finset.mem_product] at hx
            obtain ⟨a, ha, b, hb, rfl, rfl, hRab⟩ := hx.2
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨ha, hx.1.1⟩, Finset.mem_filter.mpr ⟨hb, hx.1.2⟩⟩, hRab⟩, rfl⟩
        rw [hinc_eq, ← hQ₀_card]
        exact hbiclique P₀ Q₀ ((Finset.filter_subset _ S).trans hSP)
          ((Finset.filter_subset _ T).trans hTQ) (hP₀_card.symm ▸ h2A) (hQ₀_card.symm ▸ h2B) horth0
      have hcharCond : p = 0 ∨ M₀ * #𝒜 < p ^ 2 := by
        by_cases hp0 : p = 0
        · exact Or.inl hp0
        · right
          rw [h𝒜card]
          calc M₀ * #S ≤ M₀ * m := Nat.mul_le_mul_left M₀ hSm
            _ < #P := hm_mul
            _ < p ^ 2 := hpP hp0
      have hlineBound := card_meets_balanced_skew_lines_restricted_le K p 𝒜 ℬ R_L μ
        (by rw [hℬcard, h𝒜card]; exact hTS) hcharCond hRL_sub hskewA hskewB hbiclique_L
      have hincST : #{x ∈ S ×ˢ T | R x.1 x.2} = #{x ∈ 𝒜 ×ˢ ℬ | R_L x.1 x.2} := by
        refine Finset.card_bij (fun x _ ↦ (mapP (emb x.1), mapQ (emb x.2))) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hx
          simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
          exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_map_of_mem _ hx.1.1),
            Finset.mem_image_of_mem _ (Finset.mem_map_of_mem _ hx.1.2)⟩,
            (hRL_iff a hx.1.1 b hx.1.2).mpr hx.2⟩
        · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext
            (emb.injective (hinjP (Finset.mem_map_of_mem _ h₁.1.1)
              (Finset.mem_map_of_mem _ h₂.1.1) heq.1))
            (emb.injective (hinjQ (Finset.mem_map_of_mem _ h₁.1.2)
              (Finset.mem_map_of_mem _ h₂.1.2) heq.2))
        · rintro ⟨L, M⟩ hx
          simp only [Finset.mem_filter, Finset.mem_product] at hx
          obtain ⟨a, ha, b, hb, rfl, rfl, hRab⟩ := hx.2
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hRab⟩, rfl⟩
      rw [hincST]
      simpa [h𝒜card, C₀] using hlineBound
    have hpiece : ∀ S ⊆ P, #S ≤ m →
        (#{x ∈ S ×ˢ Q | R x.1 x.2} : ℝ) ≤
          2 * C₀ * ((#Q : ℝ) * Real.sqrt (#S : ℝ) + (μ : ℝ) * (#Q : ℝ)) := by
      intro S hSP hSm
      rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
      · rw [Finset.card_eq_zero.mp hS0]
        simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty,
          Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
        positivity
      · let t : ℕ := #Q / #S + 1
        have hQle : #Q ≤ t * #S :=
          (Nat.lt_mul_div_succ #Q hSpos).le.trans_eq (Nat.mul_comm #S t)
        have hpartQ := finset_subadditive_partition_r
          (f := fun T ↦ (#{x ∈ S ×ˢ T | R x.1 x.2} : ℝ))
          (by simp)
          (fun T₁ T₂ ↦ by
            have hle := finset_card_filter_union_right_le_r
              (fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ R x.1 x.2) S T₁ T₂
            exact_mod_cast hle)
          (B := C₀ * ((#S : ℝ) * Real.sqrt (#S : ℝ) + (μ : ℝ) * (#S : ℝ)))
          (by positivity) hQle (fun T hTQ hTS ↦ hbal S T hSP hTQ hSm hTS)
        have hSQ : #S ≤ #Q := (Finset.card_le_card hSP).trans hPQ
        have htS : (t : ℝ) * (#S : ℝ) ≤ 2 * (#Q : ℝ) := by
          have h1 : t * #S = #Q / #S * #S + #S := by rw [add_mul, one_mul]
          have h2 : #Q / #S * #S ≤ #Q := Nat.div_mul_le_self #Q #S
          exact_mod_cast (show t * #S ≤ 2 * #Q by omega)
        calc (#{x ∈ S ×ˢ Q | R x.1 x.2} : ℝ)
            ≤ (t : ℝ) * (C₀ * ((#S : ℝ) * Real.sqrt (#S : ℝ) + (μ : ℝ) * (#S : ℝ))) := hpartQ
          _ = C₀ * ((t : ℝ) * (#S : ℝ)) * (Real.sqrt (#S : ℝ) + (μ : ℝ)) := by ring
          _ ≤ C₀ * (2 * (#Q : ℝ)) * (Real.sqrt (#S : ℝ) + (μ : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htS (by positivity))
                (by positivity)
          _ = 2 * C₀ * ((#Q : ℝ) * Real.sqrt (#S : ℝ) + (μ : ℝ) * (#Q : ℝ)) := by ring
    let fQ : Finset (ℙ F (Fin 4 → F)) → ℝ := fun S ↦
      (#{x ∈ S ×ˢ Q | R x.1 x.2} : ℝ)
    have hfQ0 : fQ ∅ ≤ 0 := by simp [fQ]
    have hfQu : ∀ S₁ S₂, fQ (S₁ ∪ S₂) ≤ fQ S₁ + fQ S₂ := fun S₁ S₂ ↦ by
      have hle := finset_card_filter_union_left_le_r
        (fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ R x.1 x.2) S₁ S₂ Q
      dsimp only [fQ]
      exact_mod_cast hle
    have hpieceR : ∀ S ⊆ P, #S ≤ m → fQ S ≤ 2 * C₀ * RHS := by
      intro S hSP hSm
      have hcard_le : (#S : ℝ) ≤ (#P : ℝ) := by exact_mod_cast Finset.card_le_card hSP
      have hsqrt_le : Real.sqrt (#S : ℝ) ≤ Real.sqrt (#P : ℝ) := Real.sqrt_le_sqrt hcard_le
      have h1 : (#Q : ℝ) * Real.sqrt (#S : ℝ) + (μ : ℝ) * (#Q : ℝ) ≤ RHS :=
        add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)) le_rfl
      exact (hpiece S hSP hSm).trans
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hB_nn : 0 ≤ 2 * C₀ * RHS := by positivity
    have hP_part : fQ P ≤ ((2 * M₀ : ℕ) : ℝ) * (2 * C₀ * RHS) :=
      finset_subadditive_partition_r hfQ0 hfQu hB_nn hP_le_2Mm hpieceR
    calc fQ P
        ≤ ((2 * M₀ : ℕ) : ℝ) * (2 * C₀ * RHS) := hP_part
      _ = (4 * C₀ * (M₀ : ℝ)) * RHS := by push_cast; ring
      _ ≤ C * RHS := mul_le_mul_of_nonneg_right (le_max_right _ _) hRHS_nn

end RestrictedPointPlane

end Projectivization
