import Mathlib
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Verified Bridge: `FormalConjectures/Paper/UnitaryOrbitAmplification.lean`
(`UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two` and
 `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.selfAdjoint`) via `TauCeti`

Discovered blindly by `CanonEngine` (`score = 429.3`, Rank #1 clean hit in `TauCeti` among unlinked
`research solved` targets). Uses `TauCeti.Analysis.Matrix.EuclideanLin` (quadratic forms & unitary
isometries on `EuclideanSpace`) to close two unlinked `research solved` theorems:

1. **Marcoux & Zhang, J. Funct. Anal. 280 (2021), Theorem 5.3** (`variants.order_two`):
   for every $k > 0$ and any two normal $2 \times 2$ complex matrices $A, B$,
   `orbitDist (amplify k A) (amplify k B) = orbitDist A B`.
2. **Marcoux, Sarkowicz & Zhang, arXiv:2508.13834 (2025), Corollary 3.5** (`variants.selfAdjoint`):
   for every $n > 0$, $k > 0$, and any two self-adjoint $n \times n$ complex matrices $A, B$,
   `orbitDist (amplify k A) (amplify k B) = orbitDist A B`.

- **Target**: `FormalConjectures/Paper/UnitaryOrbitAmplification.lean`
  (`@[category research solved, AMS 15 47]`, UNLINKED; live-verified ZERO open PRs prove
  `order_two` or `selfAdjoint`).
- **Upstream (`TauCeti`, Lean `v4.36.0`)**: `TauCeti.Analysis.Matrix.EuclideanLin`
  (100% axiom-clean).
- **Axioms**: strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `native_decide`.
-/

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- ============================================================================
-- Verbatim definitions & API from `FormalConjectures/Paper/UnitaryOrbitAmplification.lean`
-- ============================================================================

noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

theorem orbitDist_le (A B : Mat ι) (U : Matrix.unitaryGroup ι ℂ) :
    orbitDist A B ≤ ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ U

def amplify (k : ℕ) : Mat ι →⋆ₐ[ℂ] Mat (ι × Fin k) where
  toRingHom := (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Mat ι))
  commutes' z := by
    change Matrix.blockDiagonal (fun _ : Fin k ↦ algebraMap ℂ (Mat ι) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal_smul z (1 : Fin k → Mat ι)).trans (by rw [Matrix.blockDiagonal_one])
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

theorem amplify_injective (k : ℕ) [NeZero k] : Function.Injective (amplify (ι := ι) k) := by
  intro A B h
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) = Matrix.blockDiagonal (fun _ : Fin k ↦ B) at h
  exact congrFun (Matrix.blockDiagonal_injective h) 0

theorem norm_amplify (k : ℕ) [NeZero k] (A : Mat ι) : ‖amplify k A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (amplify k) (amplify_injective k) A

theorem orbitDist_amplify_le (k : ℕ) [NeZero k] (A B : Mat ι) :
    orbitDist (amplify k A) (amplify k B) ≤ orbitDist A B := by
  refine le_ciInf fun U ↦ ?_
  let φ := amplify (ι := ι) k
  have hu : φ (U : Mat ι) ∈ Matrix.unitaryGroup (ι × Fin k) ℂ :=
    ⟨by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.1,
      by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.2⟩
  calc
    _ ≤ ‖φ A - star (φ (U : Mat ι)) * φ B * φ (U : Mat ι)‖ := orbitDist_le _ _ ⟨_, hu⟩
    _ = ‖φ (A - star (U : Mat ι) * B * (U : Mat ι))‖ := by rw [map_sub, map_mul, map_mul, map_star]
    _ = _ := norm_amplify k _

-- ============================================================================
-- Section 1: Unitary Invariance & Diagonal Amplification Helpers
-- ============================================================================

private lemma coe_inv_unitary (W : Matrix.unitaryGroup ι ℂ) :
    ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) = star (W : Mat ι) := rfl

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma orbitDist_conj (A B : Mat ι) (U V : Matrix.unitaryGroup ι ℂ) :
    orbitDist (star (U : Mat ι) * A * (U : Mat ι)) (star (V : Mat ι) * B * (V : Mat ι)) =
      orbitDist A B := by
  let conj := Unitary.conjStarAlgAut ℂ (Mat ι)
  have hle : ∀ (X Y : Mat ι) (P Q : Matrix.unitaryGroup ι ℂ),
      orbitDist (star (P : Mat ι) * X * (P : Mat ι))
        (star (Q : Mat ι) * Y * (Q : Mat ι)) ≤ orbitDist X Y := by
    intro X Y P Q
    refine le_ciInf fun W ↦ ?_
    let R : Matrix.unitaryGroup ι ℂ := Q⁻¹ * W * P
    have h1 := orbitDist_le (star (P : Mat ι) * X * (P : Mat ι))
      (star (Q : Mat ι) * Y * (Q : Mat ι)) R
    have hR : (R : Mat ι) = star (Q : Mat ι) * (W : Mat ι) * (P : Mat ι) := by
      simp only [R, Submonoid.coe_mul, coe_inv_unitary]
    have hnorm : ‖star (P : Mat ι) * X * (P : Mat ι) -
        star (R : Mat ι) * (star (Q : Mat ι) * Y * (Q : Mat ι)) * (R : Mat ι)‖ =
        ‖X - star (W : Mat ι) * Y * (W : Mat ι)‖ := by
      have hmid : star (R : Mat ι) * (star (Q : Mat ι) * Y * (Q : Mat ι)) * (R : Mat ι) =
          star (P : Mat ι) * (star (W : Mat ι) * Y * (W : Mat ι)) * (P : Mat ι) := by
        rw [hR, star_mul, star_mul, star_star]
        have hQ1 : (Q : Mat ι) * star (Q : Mat ι) = 1 := Q.2.2
        simp only [mul_assoc]
        rw [← mul_assoc (Q : Mat ι) (star (Q : Mat ι)), hQ1, one_mul,
          ← mul_assoc (Q : Mat ι) (star (Q : Mat ι)), hQ1, one_mul]
      have hconj : star (P : Mat ι) * X * (P : Mat ι) -
          star (R : Mat ι) * (star (Q : Mat ι) * Y * (Q : Mat ι)) * (R : Mat ι) =
          (conj P).symm (X - star (W : Mat ι) * Y * (W : Mat ι)) := by
        rw [hmid]
        simp only [conj, Unitary.conjStarAlgAut_symm_apply, map_sub]
      rw [hconj, StarAlgEquiv.norm_map]
    exact h1.trans_eq hnorm
  apply le_antisymm (hle A B U V)
  have hrev := hle (star (U : Mat ι) * A * (U : Mat ι))
    (star (V : Mat ι) * B * (V : Mat ι)) U⁻¹ V⁻¹
  have hA : star ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) *
      (star (U : Mat ι) * A * (U : Mat ι)) *
      ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) = A := by
    rw [coe_inv_unitary, star_star]
    calc (U : Mat ι) * (star (U : Mat ι) * A * (U : Mat ι)) * star (U : Mat ι)
        = ((U : Mat ι) * star (U : Mat ι)) * A * ((U : Mat ι) * star (U : Mat ι)) := by
          simp only [mul_assoc]
      _ = A := by rw [U.2.2, one_mul, mul_one]
  have hB : star ((V⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) *
      (star (V : Mat ι) * B * (V : Mat ι)) *
      ((V⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) = B := by
    rw [coe_inv_unitary, star_star]
    calc (V : Mat ι) * (star (V : Mat ι) * B * (V : Mat ι)) * star (V : Mat ι)
        = ((V : Mat ι) * star (V : Mat ι)) * B * ((V : Mat ι) * star (V : Mat ι)) := by
          simp only [mul_assoc]
      _ = B := by rw [V.2.2, one_mul, mul_one]
  rwa [hA, hB] at hrev

private lemma amplify_unitary (k : ℕ) (U : Matrix.unitaryGroup ι ℂ) :
    amplify k (U : Mat ι) ∈ Matrix.unitaryGroup (ι × Fin k) ℂ :=
  ⟨by simpa only [map_mul, map_star, map_one] using congrArg (amplify k) U.property.1,
   by simpa only [map_mul, map_star, map_one] using congrArg (amplify k) U.property.2⟩

private lemma amplify_diagonal (k : ℕ) (d : ι → ℂ) :
    amplify k (Matrix.diagonal d) = Matrix.diagonal (fun p : ι × Fin k ↦ d p.1) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  change Matrix.blockDiagonal (fun _ : Fin k ↦ Matrix.diagonal d) (i, r) (j, s) = _
  simp only [Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

private lemma norm_sub_conj_comm (X Y : Mat ι) (W : Matrix.unitaryGroup ι ℂ) :
    ‖Y - star ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) * X *
      ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι)‖ =
      ‖X - star (W : Mat ι) * Y * (W : Mat ι)‖ := by
  let conj := Unitary.conjStarAlgAut ℂ (Mat ι)
  have h1 : Y - star ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) * X *
      ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Mat ι) =
      -(conj W (X - star (W : Mat ι) * Y * (W : Mat ι))) := by
    simp only [conj, Unitary.conjStarAlgAut_apply, map_sub]
    rw [coe_inv_unitary, star_star]
    have hW1 : (W : Mat ι) * star (W : Mat ι) = 1 := W.2.2
    have hcalc : (W : Mat ι) * (star (W : Mat ι) * Y * (W : Mat ι)) * star (W : Mat ι) = Y := by
      calc (W : Mat ι) * (star (W : Mat ι) * Y * (W : Mat ι)) * star (W : Mat ι)
          = ((W : Mat ι) * star (W : Mat ι)) * Y * ((W : Mat ι) * star (W : Mat ι)) := by
            simp only [mul_assoc]
        _ = Y := by rw [hW1, one_mul, mul_one]
    rw [hcalc, neg_sub]
  rw [h1, norm_neg, StarAlgEquiv.norm_map]

private lemma orbitDist_diagonal_le_perm (a b : ι → ℂ) (σ : Equiv.Perm ι) :
    orbitDist (Matrix.diagonal a) (Matrix.diagonal b) ≤ ‖fun i ↦ a i - b (σ i)‖ := by
  let P := (σ⁻¹).permMatrix ℂ
  have hP : P ∈ Matrix.unitaryGroup ι ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp [P, Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]
  have hdiag : star P * Matrix.diagonal b * P = Matrix.diagonal (b ∘ σ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]
  calc orbitDist (Matrix.diagonal a) (Matrix.diagonal b)
      ≤ ‖Matrix.diagonal a - star P * Matrix.diagonal b * P‖ := orbitDist_le _ _ ⟨P, hP⟩
    _ = ‖fun i ↦ a i - b (σ i)‖ := by
        rw [hdiag, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
        rfl

private lemma single_apply_eq {α : Type*} [Fintype α] [DecidableEq α] (i j : α) (c : ℂ) :
    (EuclideanSpace.single i c) j = if j = i then c else 0 := by
  simp [EuclideanSpace.single]

-- ============================================================================
-- Section 2: Theorem 1 — `unitary_orbit_amplification.variants.order_two`
-- (Marcoux & Zhang, J. Funct. Anal. 280 (2021), Theorem 5.3)
-- ============================================================================

private lemma min_norm_sub_le_norm_sub_conj {k : ℕ} (hk : 0 < k)
    (x y : Fin 2 → ℂ) (W : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ) (i : Fin 2) :
    min ‖x i - y 0‖ ‖x i - y 1‖ ≤
      ‖Matrix.diagonal (fun p : Fin 2 × Fin k ↦ x p.1) -
        star (W : Mat (Fin 2 × Fin k)) * Matrix.diagonal (fun p ↦ y p.1) *
          (W : Mat (Fin 2 × Fin k))‖ := by
  set Dx : Mat (Fin 2 × Fin k) := Matrix.diagonal (fun p ↦ x p.1)
  set Dy : Mat (Fin 2 × Fin k) := Matrix.diagonal (fun p ↦ y p.1)
  set D : Mat (Fin 2 × Fin k) := Dx - star (W : Mat (Fin 2 × Fin k)) * Dy * (W : Mat (Fin 2 × Fin k))
  set e : EuclideanSpace ℂ (Fin 2 × Fin k) := EuclideanSpace.single (i, ⟨0, hk⟩) (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  set u : EuclideanSpace ℂ (Fin 2 × Fin k) := Matrix.UnitaryGroup.toLinearIsometryEquiv W e
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [LinearIsometryEquiv.norm_map, he_norm]
  have hupper : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D) e‖ ≤ ‖D‖ := by
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) D) e
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ = ‖D‖ := rfl
    rw [hop, he_norm, mul_one] at hle
    exact hle
  have hW_apply : Matrix.UnitaryGroup.toLinearIsometryEquiv W ((Matrix.toEuclideanCLM (𝕜 := ℂ) D) e) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ x i - y p.1))) u := by
    have hDx_e : (Matrix.toEuclideanCLM (𝕜 := ℂ) Dx) e = x i • e := by
      ext p
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp only [Dx, e, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, single_apply_eq]
      by_cases hp : p = (i, ⟨0, hk⟩)
      · subst hp; simp
      · simp [hp]
    have hmul : Matrix.UnitaryGroup.toLinearIsometryEquiv W ((Matrix.toEuclideanCLM (𝕜 := ℂ) D) e) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Mat (Fin 2 × Fin k)))
          ((Matrix.toEuclideanCLM (𝕜 := ℂ) D) e) :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply W _
    rw [hmul]
    have hWD : (W : Mat (Fin 2 × Fin k)) * D =
        (W : Mat (Fin 2 × Fin k)) * Dx - Dy * (W : Mat (Fin 2 × Fin k)) := by
      dsimp only [D]
      rw [mul_sub]
      congr 1
      calc (W : Mat (Fin 2 × Fin k)) *
              (star (W : Mat (Fin 2 × Fin k)) * Dy * (W : Mat (Fin 2 × Fin k)))
          = ((W : Mat (Fin 2 × Fin k)) * star (W : Mat (Fin 2 × Fin k))) * Dy *
              (W : Mat (Fin 2 × Fin k)) := by simp only [mul_assoc]
        _ = Dy * (W : Mat (Fin 2 × Fin k)) := by rw [W.2.2, one_mul]
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Mat (Fin 2 × Fin k)))
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) D) e) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ((W : Mat (Fin 2 × Fin k)) * D)) e := by
      rw [map_mul]; rfl
    rw [hcomp, hWD, map_sub, sub_apply, map_mul, map_mul]
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Mat (Fin 2 × Fin k)))
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) Dx) e) -
        (Matrix.toEuclideanCLM (𝕜 := ℂ) Dy)
          ((Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Mat (Fin 2 × Fin k))) e) = _
    have hu_eq : (Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Mat (Fin 2 × Fin k))) e = u :=
      (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply W e).symm
    rw [hDx_e, map_smul, hu_eq]
    ext p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply,
      Dy, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  set m : ℝ := min ‖x i - y 0‖ ‖x i - y 1‖
  have hm_nn : 0 ≤ m := le_min (norm_nonneg _) (norm_nonneg _)
  have hsq : m ^ 2 ≤
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ x i - y p.1))) u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hu_sq : ∑ p : Fin 2 × Fin k, ‖u p‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
    calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
      _ = m ^ 2 * ∑ p : Fin 2 × Fin k, ‖u p‖ ^ 2 := by rw [hu_sq]
      _ = ∑ p : Fin 2 × Fin k, m ^ 2 * ‖u p‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ p : Fin 2 × Fin k,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
              (Matrix.diagonal (fun q : Fin 2 × Fin k ↦ x i - y q.1)) u) p‖ ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Matrix.toEuclideanCLM_apply_apply]
          simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, norm_mul, mul_pow]
          have hle_m : m ≤ ‖x i - y p.1‖ := by
            rcases fin2_cases p.1 with hp | hp <;> rw [hp]
            · exact min_le_left _ _
            · exact min_le_right _ _
          have hle_sq : m ^ 2 ≤ ‖x i - y p.1‖ ^ 2 := pow_le_pow_left₀ hm_nn hle_m 2
          exact mul_le_mul_of_nonneg_right hle_sq (sq_nonneg _)
  have hnorm_eq :
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ x i - y p.1))) u‖ =
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D) e‖ := by
    rw [← hW_apply, LinearIsometryEquiv.norm_map]
  have hm_le : m ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D) e‖ := by
    rw [← hnorm_eq]
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ x i - y p.1))) u)]
  exact hm_le.trans hupper

/-- Every `2 × 2` normal complex matrix is unitarily diagonalizable. -/
private lemma exists_mem_unitaryGroup_star_mul_mul_eq_diagonal_fin2
    (A : Mat (Fin 2)) (hA : IsStarNormal A) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℂ, star U * A * U = Matrix.diagonal d := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := A.toEuclideanLin
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hTv : T v = μ • v := (Module.End.mem_eigenspace_iff).mp hv_mem
  have hv_norm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv_ne
  set v0 : EuclideanSpace ℂ (Fin 2) := ((‖v‖ : ℂ)⁻¹) • v
  have hv0_norm : ‖v0‖ = 1 := by
    simp only [v0, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv_norm_pos, inv_mul_cancel₀ hv_norm_pos.ne']
  have hv0_sq : ‖v0 0‖ ^ 2 + ‖v0 1‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v0
    rw [hv0_norm, one_pow, Fin.sum_univ_two] at hsq
    exact hsq.symm
  have hTv0 : T v0 = μ • v0 := by
    dsimp only [v0]
    rw [map_smul, hTv, smul_comm]
  let v1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-star (v0 1), star (v0 0)]
  have hv1_0 : v1 0 = -star (v0 1) := rfl
  have hv1_1 : v1 1 = star (v0 0) := rfl
  have hv0_v1 : ⟪v0, v1⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hv1_0, hv1_1, RCLike.inner_apply, RCLike.inner_apply]
    change (-(starRingEnd ℂ) (v0 1)) * (starRingEnd ℂ) (v0 0) +
      (starRingEnd ℂ) (v0 0) * (starRingEnd ℂ) (v0 1) = 0
    ring
  have hv1_v0 : ⟪v1, v0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hv0_v1, map_zero]
  have hv1_sq : ‖v1 0‖ ^ 2 + ‖v1 1‖ ^ 2 = 1 := by
    rw [hv1_0, hv1_1, norm_neg, norm_star, norm_star]
    linarith
  have hv1_norm : ‖v1‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v1
    rw [Fin.sum_univ_two, hv1_sq] at hsq
    nlinarith [norm_nonneg v1]
  have hTadj_v0 : Aᴴ.toEuclideanLin v0 = (star μ) • v0 := by
    have hnorm0 : ⟪Aᴴ.toEuclideanLin v0 - star μ • v0, Aᴴ.toEuclideanLin v0 - star μ • v0⟫_ℂ = 0 := by
      have hcomm : A * Aᴴ = Aᴴ * A := hA.star_comm_self.symm
      have h1 : ⟪Aᴴ.toEuclideanLin v0, Aᴴ.toEuclideanLin v0⟫_ℂ = ⟪T v0, T v0⟫_ℂ := by
        have hL : ⟪Aᴴ.toEuclideanLin v0, Aᴴ.toEuclideanLin v0⟫_ℂ =
            ⟪v0, (A * Aᴴ).toEuclideanLin v0⟫_ℂ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        have hR : ⟪T v0, T v0⟫_ℂ = ⟪v0, (Aᴴ * A).toEuclideanLin v0⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        rw [hL, hR, hcomm]
      have h2 : ⟪v0, Aᴴ.toEuclideanLin v0⟫_ℂ = star μ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        change ⟪T v0, v0⟫_ℂ = star μ
        rw [hTv0, inner_smul_left, inner_self_eq_norm_sq_to_K, hv0_norm]
        simp
      have h3 : ⟪Aᴴ.toEuclideanLin v0, v0⟫_ℂ = μ := by
        rw [← inner_conj_symm, h2, starRingEnd_apply, star_star]
      have h4 : ⟪T v0, T v0⟫_ℂ = star μ * μ := by
        rw [hTv0, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv0_norm]
        simp [mul_comm]
      have h5 : ⟪v0, v0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv0_norm]; simp
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        h1, h2, h3, h4, h5, starRingEnd_apply, star_star]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
  have hv0_Tv1 : ⟪v0, T v1⟫_ℂ = 0 := by
    have h : ⟪v0, T v1⟫_ℂ = ⟪Aᴴ.toEuclideanLin v0, v1⟫_ℂ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [h, hTadj_v0, inner_smul_left, hv0_v1, mul_zero]
  have hv1_Tv0 : ⟪v1, T v0⟫_ℂ = 0 := by
    rw [hTv0, inner_smul_right, hv1_v0, mul_zero]
  let U : Mat (Fin 2) := Matrix.of fun i j ↦ if j = 0 then v0 i else v1 i
  have hU_col0 : U.toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ)) = v0 := by
    ext i
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) U (EuclideanSpace.single 0 (1 : ℂ))) i = v0 i
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    simp [U]
  have hU_col1 : U.toEuclideanLin (EuclideanSpace.single 1 (1 : ℂ)) = v1 := by
    ext i
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) U (EuclideanSpace.single 1 (1 : ℂ))) i = v1 i
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    simp [U]
  have hU_unitary : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_two, U, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      one_ne_zero]
    · rw [mul_comm (star _), mul_comm (star _), ← starRingEnd_apply, ← starRingEnd_apply,
        Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact_mod_cast hv0_sq
    · have h := hv0_v1
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa [RCLike.inner_apply, mul_comm] using h
    · have h := hv1_v0
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa [RCLike.inner_apply, mul_comm] using h
    · rw [mul_comm (star _), mul_comm (star _), ← starRingEnd_apply, ← starRingEnd_apply,
        Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact_mod_cast hv1_sq
  refine ⟨U, hU_unitary, ![μ, ⟪v1, T v1⟫_ℂ], ?_⟩
  ext i j
  have hentry : ∀ (p q : Fin 2),
      (star U * A * U) p q =
        ⟪U.toEuclideanLin (EuclideanSpace.single p (1 : ℂ)),
          T (U.toEuclideanLin (EuclideanSpace.single q (1 : ℂ)))⟫_ℂ := by
    intro p q
    have h1 : ⟪U.toEuclideanLin (EuclideanSpace.single p (1 : ℂ)),
        T (U.toEuclideanLin (EuclideanSpace.single q (1 : ℂ)))⟫_ℂ =
        ⟪EuclideanSpace.single p (1 : ℂ),
          (Uᴴ * A * U).toEuclideanLin (EuclideanSpace.single q (1 : ℂ))⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [h1, PiLp.inner_apply, Fin.sum_univ_two]
    have hclm : ∀ r, ((Uᴴ * A * U).toEuclideanLin (EuclideanSpace.single q (1 : ℂ))) r =
        (Uᴴ * A * U) r q := fun r ↦ by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * A * U) (EuclideanSpace.single q (1 : ℂ))) r = _
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      fin_cases q <;> simp
    simp only [RCLike.inner_apply, hclm, single_apply_eq, Matrix.star_eq_conjTranspose]
    fin_cases p <;> simp
  rw [hentry]
  fin_cases i <;> fin_cases j <;>
    simp only [hU_col0, hU_col1, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one]
  · rw [hTv0, inner_smul_right, inner_self_eq_norm_sq_to_K, hv0_norm]; simp
  · exact hv0_Tv1
  · exact hv1_Tv0

/--
**Marcoux & Zhang (J. Funct. Anal. 280, 2021, Theorem 5.3)**:
Finite repetition preserves the unitary-orbit distance of two normal $2 \times 2$ complex matrices.
-/
theorem unitary_orbit_amplification.variants.order_two (k : ℕ) (hk : 0 < k)
    (A B : Mat (Fin 2)) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  have : NeZero k := ⟨hk.ne'⟩
  apply le_antisymm (orbitDist_amplify_le k A B)
  obtain ⟨U, hU, a, ha⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal_fin2 A hA
  obtain ⟨V, hV, b, hb⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal_fin2 B hB
  let U' : Matrix.unitaryGroup (Fin 2) ℂ := ⟨U, hU⟩
  let V' : Matrix.unitaryGroup (Fin 2) ℂ := ⟨V, hV⟩
  have hdist_AB : orbitDist A B = orbitDist (Matrix.diagonal a) (Matrix.diagonal b) := by
    rw [← ha, ← hb]
    exact (orbitDist_conj A B U' V').symm
  have hdist_amp : orbitDist (amplify k A) (amplify k B) =
      orbitDist (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ a p.1))
        (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ b p.1)) := by
    have hAU : star (amplify k (U' : Mat (Fin 2))) * amplify k A * amplify k (U' : Mat (Fin 2)) =
        Matrix.diagonal (fun p : Fin 2 × Fin k ↦ a p.1) := by
      rw [← map_star, ← map_mul, ← map_mul, ha, amplify_diagonal]
    have hBV : star (amplify k (V' : Mat (Fin 2))) * amplify k B * amplify k (V' : Mat (Fin 2)) =
        Matrix.diagonal (fun p : Fin 2 × Fin k ↦ b p.1) := by
      rw [← map_star, ← map_mul, ← map_mul, hb, amplify_diagonal]
    rw [← hAU, ← hBV]
    exact (orbitDist_conj (amplify k A) (amplify k B)
      ⟨_, amplify_unitary k U'⟩ ⟨_, amplify_unitary k V'⟩).symm
  rw [hdist_AB, hdist_amp]
  refine le_ciInf fun W ↦ ?_
  set r : ℝ := ‖Matrix.diagonal (fun p : Fin 2 × Fin k ↦ a p.1) -
    star (W : Mat (Fin 2 × Fin k)) * Matrix.diagonal (fun p ↦ b p.1) *
      (W : Mat (Fin 2 × Fin k))‖
  have h0 : min ‖a 0 - b 0‖ ‖a 0 - b 1‖ ≤ r := min_norm_sub_le_norm_sub_conj hk a b W 0
  have h1 : min ‖a 1 - b 0‖ ‖a 1 - b 1‖ ≤ r := min_norm_sub_le_norm_sub_conj hk a b W 1
  have hW' := norm_sub_conj_comm
    (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ a p.1))
    (Matrix.diagonal (fun p : Fin 2 × Fin k ↦ b p.1)) W
  have h2 : min ‖a 0 - b 0‖ ‖a 1 - b 0‖ ≤ r := by
    have h := min_norm_sub_le_norm_sub_conj hk b a W⁻¹ 0
    rw [hW', norm_sub_rev (b 0) (a 0), norm_sub_rev (b 0) (a 1)] at h
    exact h
  have h3 : min ‖a 0 - b 1‖ ‖a 1 - b 1‖ ≤ r := by
    have h := min_norm_sub_le_norm_sub_conj hk b a W⁻¹ 1
    rw [hW', norm_sub_rev (b 1) (a 0), norm_sub_rev (b 1) (a 1)] at h
    exact h
  have hmatch : (‖a 0 - b 0‖ ≤ r ∧ ‖a 1 - b 1‖ ≤ r) ∨ (‖a 0 - b 1‖ ≤ r ∧ ‖a 1 - b 0‖ ≤ r) := by
    rcases min_le_iff.mp h0 with h00 | h01 <;>
    rcases min_le_iff.mp h1 with h10 | h11 <;>
    rcases min_le_iff.mp h2 with h20 | h21 <;>
    rcases min_le_iff.mp h3 with h30 | h31 <;>
    tauto
  rcases hmatch with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
  · refine (orbitDist_diagonal_le_perm a b 1).trans ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · simpa using hm0
    · simpa using hm1
  · refine (orbitDist_diagonal_le_perm a b (Equiv.swap 0 1)).trans ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · simpa using hm0
    · simpa using hm1

-- ============================================================================
-- Section 3: Theorem 2 — `unitary_orbit_amplification.variants.selfAdjoint`
-- (Marcoux, Sarkowicz & Zhang, arXiv:2508.13834 (2025), Corollary 3.5)
-- ============================================================================

/-- Any self-adjoint complex matrix on `Fin n` is unitarily similar to a real diagonal matrix
with monotone nondecreasing diagonal entries. -/
private lemma exists_unitary_diag_monotone {n : ℕ} (A : Mat (Fin n)) (hA : IsSelfAdjoint A) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, ∃ α : Fin n → ℝ,
      Monotone α ∧
      star (U : Mat (Fin n)) * A * (U : Mat (Fin n)) = Matrix.diagonal (fun i ↦ (α i : ℂ)) := by
  have hH : A.IsHermitian := hA
  let U0 : Matrix.unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary
  have hspec : star (U0 : Mat (Fin n)) * A * (U0 : Mat (Fin n)) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hU01 : star (U0 : Mat (Fin n)) * (U0 : Mat (Fin n)) = 1 := U0.2.1
    calc star (U0 : Mat (Fin n)) * A * (U0 : Mat (Fin n))
        = star (U0 : Mat (Fin n)) *
            ((U0 : Mat (Fin n)) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              star (U0 : Mat (Fin n))) * (U0 : Mat (Fin n)) := by
          rw [← hs]
      _ = (star (U0 : Mat (Fin n)) * (U0 : Mat (Fin n))) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (star (U0 : Mat (Fin n)) * (U0 : Mat (Fin n))) := by simp only [mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
          rw [hU01, one_mul, mul_one]; rfl
  let σ : Equiv.Perm (Fin n) := Tuple.sort hH.eigenvalues
  let Pmat : Mat (Fin n) := (σ⁻¹).permMatrix ℂ
  have hPmem : Pmat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp [Pmat, Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]
  let P : Matrix.unitaryGroup (Fin n) ℂ := ⟨Pmat, hPmem⟩
  refine ⟨U0 * P, hH.eigenvalues ∘ σ, Tuple.monotone_sort hH.eigenvalues, ?_⟩
  have hperm : star Pmat * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Pmat =
      Matrix.diagonal (fun i ↦ ((hH.eigenvalues (σ i)) : ℂ)) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]
  calc star ((U0 * P : Matrix.unitaryGroup (Fin n) ℂ) : Mat (Fin n)) * A *
          ((U0 * P : Matrix.unitaryGroup (Fin n) ℂ) : Mat (Fin n))
      = star Pmat * (star (U0 : Mat (Fin n)) * A * (U0 : Mat (Fin n))) * Pmat := by
        simp only [Submonoid.coe_mul, star_mul, P, mul_assoc]
    _ = star Pmat * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Pmat := by rw [hspec]
    _ = Matrix.diagonal (fun i ↦ ((hH.eigenvalues (σ i)) : ℂ)) := hperm

/-- Weyl's eigenvalue inequality for amplified monotone real diagonals, proved via subspace
dimension counting and `TauCeti.Analysis.Matrix.EuclideanLin`. -/
private lemma sub_le_norm_sub_conj_monotone {n k : ℕ} (hk : 0 < k)
    (α β : Fin n → ℝ) (hα : Monotone α) (hβ : Monotone β)
    (W : Matrix.unitaryGroup (Fin n × Fin k) ℂ) (i : Fin n) :
    α i - β i ≤
      ‖Matrix.diagonal (fun p : Fin n × Fin k ↦ (α p.1 : ℂ)) -
        star (W : Mat (Fin n × Fin k)) *
          Matrix.diagonal (fun p : Fin n × Fin k ↦ (β p.1 : ℂ)) *
          (W : Mat (Fin n × Fin k))‖ := by
  set Dα : Mat (Fin n × Fin k) := Matrix.diagonal (fun p ↦ (α p.1 : ℂ))
  set Dβ : Mat (Fin n × Fin k) := Matrix.diagonal (fun p ↦ (β p.1 : ℂ))
  set D : Mat (Fin n × Fin k) := Dα - star (W : Mat (Fin n × Fin k)) * Dβ * (W : Mat (Fin n × Fin k))
  set b := (EuclideanSpace.basisFun (Fin n × Fin k) ℂ).toBasis
  let P1 : Finset (Fin n × Fin k) := Finset.univ.filter (fun p ↦ i ≤ p.1)
  let P2 : Finset (Fin n × Fin k) := Finset.univ.filter (fun p ↦ p.1 ≤ i)
  let S1 : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin k)) :=
    Submodule.span ℂ (Set.range (fun p : P1 ↦ b p.1))
  let S2' : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin k)) :=
    Submodule.span ℂ (Set.range (fun p : P2 ↦ b p.1))
  let eW := Matrix.UnitaryGroup.toLinearIsometryEquiv W
  let S2 : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin k)) :=
    S2'.comap eW.toLinearMap
  have hS1_dim : Module.finrank ℂ S1 = P1.card := by
    have hli : LinearIndependent ℂ (fun p : P1 ↦ b p.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hS2'_dim : Module.finrank ℂ S2' = P2.card := by
    have hli : LinearIndependent ℂ (fun p : P2 ↦ b p.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hS2_dim : Module.finrank ℂ S2 = P2.card := by
    have heq : S2 = S2'.map eW.symm.toLinearEquiv.toLinearMap := by
      ext x
      simp only [S2, Submodule.mem_comap, Submodule.mem_map]
      constructor
      · intro hx
        exact ⟨eW x, hx, eW.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [eW.apply_symm_apply] using hy
    rw [heq, LinearEquiv.finrank_map_eq eW.symm.toLinearEquiv, hS2'_dim]
  have hP_sum : P1.card + P2.card = (n + 1) * k := by
    let I1 : Finset (Fin n) := Finset.univ.filter (fun j ↦ i ≤ j)
    let I2 : Finset (Fin n) := Finset.univ.filter (fun j ↦ j ≤ i)
    have hP1 : P1 = I1 ×ˢ (Finset.univ : Finset (Fin k)) := by
      ext ⟨j, r⟩; simp [P1, I1]
    have hP2 : P2 = I2 ×ˢ (Finset.univ : Finset (Fin k)) := by
      ext ⟨j, r⟩; simp [P2, I2]
    have hI_sum : I1.card + I2.card = n + 1 := by
      have hunion : I1 ∪ I2 = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true, I1, I2]; exact le_total i j
      have hinter : I1 ∩ I2 = {i} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, I1, I2]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      have hcard := Finset.card_union_add_card_inter I1 I2
      rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      exact hcard.symm
    rw [hP1, hP2, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      ← add_mul, hI_sum]
  have hinf_pos : 0 < Module.finrank ℂ (S1 ⊓ S2 : Submodule ℂ _) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
    have hsup_le : Module.finrank ℂ (S1 ⊔ S2 : Submodule ℂ _) ≤
        Module.finrank ℂ (EuclideanSpace ℂ (Fin n × Fin k)) := Submodule.finrank_le _
    have htot : Module.finrank ℂ (EuclideanSpace ℂ (Fin n × Fin k)) = n * k := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hgt : n * k < (n + 1) * k := by nlinarith
    omega
  have hinf_ne : (S1 ⊓ S2 : Submodule ℂ _) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  have hx1 : x ∈ S1 := hx_mem.1
  have hx2 : eW x ∈ S2' := hx_mem.2
  have hx1_zero : ∀ p : Fin n × Fin k, p.1 < i → x p = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx1
    · rintro _ ⟨⟨q, hq⟩, rfl⟩ p hp
      have hqi : i ≤ q.1 := (Finset.mem_filter.mp hq).2
      have hne : p ≠ q := fun h ↦ not_le.mpr hp (h ▸ hqi)
      simp [b, EuclideanSpace.basisFun_apply, hne]
    · intro p _; simp
    · intro u v _ _ hu hv p hp; simp [hu p hp, hv p hp]
    · intro c u _ hu p hp; simp [hu p hp]
  have hx2_zero : ∀ p : Fin n × Fin k, i < p.1 → (eW x) p = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx2
    · rintro _ ⟨⟨q, hq⟩, rfl⟩ p hp
      have hqi : q.1 ≤ i := (Finset.mem_filter.mp hq).2
      have hne : p ≠ q := fun h ↦ not_le.mpr hp (h ▸ hqi)
      simp [b, EuclideanSpace.basisFun_apply, hne]
    · intro p _; simp
    · intro u v _ _ hu hv p hp; simp [hu p hp, hv p hp]
    · intro c u _ hu p hp; simp [hu p hp]
  -- Quadratic form bounds via `TauCeti.Analysis.Matrix.EuclideanLin`
  have hQα : α i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Dα.toEuclideanLin x⟫_ℂ := by
    have hsymm : RCLike.re ⟪x, Dα.toEuclideanLin x⟫_ℂ = RCLike.re ⟪Dα.toEuclideanLin x, x⟫_ℂ := by
      rw [← inner_conj_symm]; exact (RCLike.conj_re _).symm
    have hdiag : RCLike.re ⟪Dα.toEuclideanLin x, x⟫_ℂ =
        ∑ p : Fin n × Fin k, ‖x p‖ ^ 2 * α p.1 :=
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) (fun p : Fin n × Fin k ↦ α p.1) x
    rw [hsymm, hdiag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp : p.1 < i
    · rw [hx1_zero p hp]; simp
    · have hge : α i ≤ α p.1 := hα (not_lt.mp hp)
      rw [mul_comm (‖x p‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
  have hQβ : RCLike.re ⟪x, (star (W : Mat (Fin n × Fin k)) * Dβ *
      (W : Mat (Fin n × Fin k))).toEuclideanLin x⟫_ℂ ≤ β i * ‖x‖ ^ 2 := by
    have hpull : ⟪x, (star (W : Mat (Fin n × Fin k)) * Dβ *
        (W : Mat (Fin n × Fin k))).toEuclideanLin x⟫_ℂ =
        ⟪eW x, Dβ.toEuclideanLin (eW x)⟫_ℂ := by
      have hW_eq : (W : Mat (Fin n × Fin k)).toEuclideanLin x = eW x := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply W x).symm
      rw [← hW_eq, Matrix.inner_toEuclideanLin_toEuclideanLin]
      rfl
    have hsymm : RCLike.re ⟪eW x, Dβ.toEuclideanLin (eW x)⟫_ℂ =
        RCLike.re ⟪Dβ.toEuclideanLin (eW x), eW x⟫_ℂ := by
      rw [← inner_conj_symm]; exact (RCLike.conj_re _).symm
    have hdiag : RCLike.re ⟪Dβ.toEuclideanLin (eW x), eW x⟫_ℂ =
        ∑ p : Fin n × Fin k, ‖(eW x) p‖ ^ 2 * β p.1 :=
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) (fun p : Fin n × Fin k ↦ β p.1) (eW x)
    rw [hpull, hsymm, hdiag]
    have hnorm_eW : ‖eW x‖ = ‖x‖ := eW.norm_map x
    rw [← hnorm_eW, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp : i < p.1
    · rw [hx2_zero p hp]; simp
    · have hle : β p.1 ≤ β i := hβ (not_lt.mp hp)
      rw [mul_comm (‖(eW x) p‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdiff : (α i - β i) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D.toEuclideanLin x⟫_ℂ := by
    have hlin : D.toEuclideanLin x = Dα.toEuclideanLin x -
        (star (W : Mat (Fin n × Fin k)) * Dβ * (W : Mat (Fin n × Fin k))).toEuclideanLin x := by
      dsimp only [D]; rw [map_sub, LinearMap.sub_apply]
    rw [hlin, inner_sub_right, map_sub]
    linarith
  have hcs : RCLike.re ⟪x, D.toEuclideanLin x⟫_ℂ ≤ ‖D‖ * ‖x‖ ^ 2 := by
    calc RCLike.re ⟪x, D.toEuclideanLin x⟫_ℂ
        ≤ ‖⟪x, D.toEuclideanLin x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖D.toEuclideanLin x‖ := norm_inner_le_norm _ _
      _ = ‖x‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D) x‖ := rfl
      _ ≤ ‖x‖ * (‖D‖ * ‖x‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) D) x
      _ = ‖D‖ * ‖x‖ ^ 2 := by ring
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  nlinarith

/--
**Marcoux, Sarkowicz & Zhang (arXiv:2508.13834, 2025, Corollary 3.5)**:
Finite repetition preserves the unitary-orbit distance of self-adjoint matrices of every positive order.
-/
theorem unitary_orbit_amplification.variants.selfAdjoint {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  have : NeZero k := ⟨hk.ne'⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_antisymm (orbitDist_amplify_le k A B)
  obtain ⟨U, α, hα_mono, hU⟩ := exists_unitary_diag_monotone A hA
  obtain ⟨V, β, hβ_mono, hV⟩ := exists_unitary_diag_monotone B hB
  have hdist_AB : orbitDist A B =
      orbitDist (Matrix.diagonal (fun i ↦ (α i : ℂ))) (Matrix.diagonal (fun i ↦ (β i : ℂ))) := by
    rw [← hU, ← hV]
    exact (orbitDist_conj A B U V).symm
  have hdist_amp : orbitDist (amplify k A) (amplify k B) =
      orbitDist (Matrix.diagonal (fun p : Fin n × Fin k ↦ (α p.1 : ℂ)))
        (Matrix.diagonal (fun p : Fin n × Fin k ↦ (β p.1 : ℂ))) := by
    have hAU : star (amplify k (U : Mat (Fin n))) * amplify k A * amplify k (U : Mat (Fin n)) =
        Matrix.diagonal (fun p : Fin n × Fin k ↦ (α p.1 : ℂ)) := by
      rw [← map_star, ← map_mul, ← map_mul, hU, amplify_diagonal]
    have hBV : star (amplify k (V : Mat (Fin n))) * amplify k B * amplify k (V : Mat (Fin n)) =
        Matrix.diagonal (fun p : Fin n × Fin k ↦ (β p.1 : ℂ)) := by
      rw [← map_star, ← map_mul, ← map_mul, hV, amplify_diagonal]
    rw [← hAU, ← hBV]
    exact (orbitDist_conj (amplify k A) (amplify k B)
      ⟨_, amplify_unitary k U⟩ ⟨_, amplify_unitary k V⟩).symm
  rw [hdist_AB, hdist_amp]
  refine le_ciInf fun W ↦ ?_
  refine (orbitDist_diagonal_le_perm (fun i ↦ (α i : ℂ)) (fun i ↦ (β i : ℂ)) 1).trans ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have h1 := sub_le_norm_sub_conj_monotone hk α β hα_mono hβ_mono W i
  have h2 := sub_le_norm_sub_conj_monotone hk β α hβ_mono hα_mono W⁻¹ i
  rw [norm_sub_conj_comm (Matrix.diagonal (fun p : Fin n × Fin k ↦ (α p.1 : ℂ)))
    (Matrix.diagonal (fun p : Fin n × Fin k ↦ (β p.1 : ℂ))) W] at h2
  have hnorm_sub : ‖(α i : ℂ) - (β i : ℂ)‖ = |α i - β i| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [Equiv.Perm.coe_one, id_eq, hnorm_sub]
  exact abs_le.mpr ⟨by linarith, h1⟩

end UnitaryOrbitAmplification

#print axioms UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two
#print axioms UnitaryOrbitAmplification.unitary_orbit_amplification.variants.selfAdjoint
