import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Pure-Mathlib Bridge for `FormalConjectures/Paper/KaplanskyUInvariant.lean` (`not_five` & `not_seven`)

Closes two unlinked `research solved` theorems (0 open PRs) in `Paper/KaplanskyUInvariant.lean`:
- `KaplanskyUInvariant.u_invariant_values.variants.not_five`: `¬ IsUInvariant 5` (Kneser 1953 / Lam Prop. XI.6.8)
- `KaplanskyUInvariant.u_invariant_values.variants.not_seven`: `¬ IsUInvariant 7` (Elman–Lam 1973 / Lam Prop. XI.6.8 / EKM Cor. 36.4)

Proof architecture (100% pure Mathlib, characteristic ≠ 2):
1. **Diagonalization & determinant invariance**: every nondegenerate quadratic form on `Fin n → F`
   is isometric to `weightedSumSquares F w` with `∀ i, w i ≠ 0`, and isometric diagonal forms have
   determinants differing by a nonzero square (`det (Mᵀ D₂ M) = (det M)^2 det D₂`).
2. **Orthogonal splitting & universality**: any nonzero value `a` represented by a nondegenerate
   diagonal form splits off as `⟨a⟩ ⊥ Q'`; any isotropic nondegenerate form is universal and splits
   off a hyperbolic plane `⟨1, -1⟩`.
3. **Witt cancellation** (via reflections `r_u(x) = x - (B(x, u)/Q(u)) • u`): canceling `⟨a⟩`
   from `⟨a⟩ ⊥ Q₁ ≃ ⟨a⟩ ⊥ Q₂`, and hence canceling hyperbolic planes `⟨1, -1⟩`.
4. **Quaternion norm multiplicativity** for 2-fold Pfister forms `π = ⟨1, x, y, xy⟩`: if `π`
   represents `c ≠ 0` then `c • π ≃ π` via explicit left quaternion multiplication; if `π` is
   isotropic then `π ≃ ⟨1, -1, 1, -1⟩`, so again `c • π ≃ π`.
5. **`¬ IsUInvariant 5`**: a 5-dim anisotropic form `φ` with `u(F) = 5` represents `det φ`, giving
   a 5-dim anisotropic `⟨e⟩ ⊥ π` (`π` 2-fold Pfister). Then `⟨1, x, y, xy, e, ex⟩` is isotropic
   (dim 6), giving `π(u) + e (s^2 + x t^2) = 0`, and the 2-variable quaternion identity yields a
   nontrivial zero of `⟨e⟩ ⊥ π`.
6. **`¬ IsUInvariant 7`**: with `u(F) = 7`, every 2-fold Pfister form `π` satisfies `c • π ≃ π`
   for all `c ≠ 0` (from `π ⊥ (-c) • π` isotropic in dim 8). A 7-dim anisotropic form `φ`
   represents `-det φ`, splitting as `φ ≃ ⟨-δ⟩ ⊥ ψ` with `ψ` 6-dim of determinant `-1` (mod squares).
   Then `ψ ⊥ ⟨t, -t⟩ ≃ q₁ ⊥ q₂` splits into two scaled 2-fold Pfister forms, so `c • ψ ⊥ ⟨1, -1⟩ ≃ ψ ⊥ ⟨1, -1⟩`
   for every `c ≠ 0`. Witt cancellation yields `c • ψ ≃ ψ`, making `ψ` universal; thus `ψ`
   represents `δ`, contradicting `φ = ⟨-δ⟩ ⊥ ψ` anisotropic.
-/

open Finset QuadraticMap Matrix

namespace BridgeKaplanskyUInvariant

/-! ### Verbatim definitions from `FormalConjecturesForMathlib` and `Paper/KaplanskyUInvariant.lean` -/

namespace QuadraticForm

variable (F : Type*) [Field F]

def anisotropicDims : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}

end QuadraticForm

namespace KaplanskyUInvariant

open BridgeKaplanskyUInvariant.QuadraticForm

def IsUInvariant (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (anisotropicDims F) n

/-! ### 1. Basic helpers for diagonal forms in characteristic ≠ 2 -/

section Helpers

variable {F : Type*} [Field F] [Invertible (2 : F)]

private lemma two_ne_zero' : (2 : F) ≠ 0 := by
  intro h
  have h1 := congrArg (⅟(2 : F) * ·) h
  rw [invOf_mul_self, mul_zero] at h1
  exact one_ne_zero h1

private lemma anisotropic_nondegenerate {M : Type*} [AddCommGroup M] [Module F M]
    {Q : QuadraticForm F M} (hQ : Q.Anisotropic) : Q.Nondegenerate :=
  nondegenerate_iff_radical_eq_bot.mpr
    ((Submodule.eq_bot_iff _).mpr fun m hm => hQ m (mem_radical_iff'.mp hm).1)

private lemma mem_anisotropicDims_iff {n : ℕ} :
    n ∈ anisotropicDims F ↔ ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic :=
  ⟨fun ⟨Q, hQ, _⟩ => ⟨Q, hQ⟩, fun ⟨Q, hQ⟩ => ⟨Q, hQ, anisotropic_nondegenerate hQ⟩⟩

omit [Invertible (2 : F)] in
private lemma isometryEquiv_anisotropic_iff {M M' : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup M'] [Module F M'] {Q : QuadraticForm F M} {Q' : QuadraticForm F M'}
    (e : Q.IsometryEquiv Q') : Q.Anisotropic ↔ Q'.Anisotropic := by
  constructor
  · intro hQ y hy
    have hx : e.symm y = 0 := hQ (e.symm y) (by simpa [e.symm.map_app] using hy)
    simpa using congrArg e hx
  · intro hQ' x hx
    have hy : e x = 0 := hQ' (e x) (by simpa [e.map_app] using hx)
    simpa using congrArg e.symm hy

omit [Invertible (2 : F)] in
private lemma weightedSumSquares_apply' {n : ℕ} (w : Fin n → F) (v : Fin n → F) :
    weightedSumSquares F w v = ∑ i : Fin n, w i * (v i * v i) := by
  simp [weightedSumSquares_apply, smul_eq_mul]

private lemma associated_weightedSumSquares_apply {n : ℕ} (w : Fin n → F) (u v : Fin n → F) :
    associated (R := F) (weightedSumSquares F w) u v = ∑ i : Fin n, w i * (u i * v i) := by
  rw [associated_apply]
  simp only [weightedSumSquares_apply', Pi.add_apply]
  have hsum : ∑ i : Fin n, w i * ((u i + v i) * (u i + v i)) -
      ∑ i : Fin n, w i * (u i * u i) - ∑ i : Fin n, w i * (v i * v i) =
      2 * ∑ i : Fin n, w i * (u i * v i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  change ⅟2 * (2 * ∑ i : Fin n, w i * (u i * v i)) = ∑ i : Fin n, w i * (u i * v i)
  rw [← mul_assoc, invOf_mul_self, one_mul]

private lemma associated_weightedSumSquares_single {n : ℕ} (w : Fin n → F) (i j : Fin n) :
    associated (R := F) (weightedSumSquares F w) (Pi.single i 1) (Pi.single j 1) =
      if i = j then w i else 0 := by
  rw [associated_weightedSumSquares_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hki]

private lemma exists_diagonal_of_anisotropic {n : ℕ} {Q : QuadraticForm F (Fin n → F)}
    (hQ : Q.Anisotropic) :
    ∃ w : Fin n → F, (∀ i, w i ≠ 0) ∧ Nonempty (Q.IsometryEquiv (weightedSumSquares F w)) := by
  have hsep : (associated (R := F) Q).SeparatingLeft := fun x hx =>
    hQ x (by simpa [associated_eq_self_apply] using hx x)
  obtain ⟨u, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hsep
  have hfin : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let eqFin : Fin (Module.finrank F (Fin n → F)) ≃ Fin n := finCongr hfin
  let w : Fin n → F := fun i => (u (eqFin.symm i) : F)
  refine ⟨w, fun i => (u (eqFin.symm i)).ne_zero, ⟨e.trans ?_⟩⟩
  refine
    { toLinearEquiv := LinearEquiv.funCongrLeft F F eqFin.symm
      map_app' := fun v => ?_ }
  change weightedSumSquares F w (fun j => v (eqFin.symm j)) = weightedSumSquares F (fun i => (u i : F)) v
  simp only [weightedSumSquares_apply']
  exact (Fintype.sum_equiv eqFin
    (fun i => (u i : F) * (v i * v i))
    (fun j => w j * (v (eqFin.symm j) * v (eqFin.symm j)))
    fun i => by simp [w, eqFin.symm_apply_apply]).symm

/-- **Determinant invariance up to nonzero squares** for isometric diagonal forms. -/
private lemma prod_eq_sq_mul_prod_of_isometryEquiv {n : ℕ} {w₁ w₂ : Fin n → F}
    (e : (weightedSumSquares F w₁).IsometryEquiv (weightedSumSquares F w₂)) :
    ∃ s : F, s ≠ 0 ∧ ∏ i : Fin n, w₁ i = s ^ 2 * ∏ i : Fin n, w₂ i := by
  let M : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.toLinearMap
  let N : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmat : Mᵀ * Matrix.diagonal w₂ * M = Matrix.diagonal w₁ := by
    ext i j
    have hB : associated (R := F) (weightedSumSquares F w₂) (e (Pi.single i 1)) (e (Pi.single j 1)) =
        associated (R := F) (weightedSumSquares F w₁) (Pi.single i 1) (Pi.single j 1) := by
      simp only [associated_apply]
      rw [← map_add, e.map_app, e.map_app, e.map_app]
    rw [associated_weightedSumSquares_apply, associated_weightedSumSquares_single] at hB
    have hcol : ∀ k l : Fin n, e (Pi.single l 1) k = M k l := fun k l =>
      (LinearMap.toMatrix'_apply e.toLinearMap k l).symm
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hL : ∑ x : Fin n, (∑ k : Fin n, M k i * (if k = x then w₂ k else 0)) * M x j =
        ∑ x : Fin n, w₂ x * (e (Pi.single i 1) x * e (Pi.single j 1) x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, hcol]; ring
      · intro k _ hkx; simp [hkx]
      · intro h; exact (h (Finset.mem_univ x)).elim
    rw [hL, hB]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet
  exact ⟨M.det, hdet_ne, by linear_combination -hdet⟩

omit [Invertible (2 : F)] in
/-- Scaling an anisotropic / diagonal form by a nonzero scalar `c`. -/
private lemma smul_weightedSumSquares {n : ℕ} (c : F) (w : Fin n → F) :
    c • weightedSumSquares F w = weightedSumSquares F (fun i => c * w i) := by
  ext v
  simp only [smul_apply, smul_eq_mul, weightedSumSquares_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [Invertible (2 : F)] in
/-- Permuting coordinates of a diagonal form gives an isometry. -/
private def isometryEquiv_reindex {n m : ℕ} (σ : Fin n ≃ Fin m) (w : Fin m → F) :
    (weightedSumSquares F (w ∘ σ)).IsometryEquiv (weightedSumSquares F w) where
  toLinearEquiv := LinearEquiv.funCongrLeft F F σ.symm
  map_app' v := by
    change weightedSumSquares F w (fun j => v (σ.symm j)) = weightedSumSquares F (w ∘ σ) v
    simp only [weightedSumSquares_apply', Function.comp_apply]
    exact (Fintype.sum_equiv σ
      (fun i => w (σ i) * (v i * v i))
      (fun j => w j * (v (σ.symm j) * v (σ.symm j)))
      fun i => by simp [σ.symm_apply_apply]).symm

omit [Invertible (2 : F)] in
/-- Scaling individual diagonal entries by nonzero squares preserves isometry. -/
private def isometryEquiv_scaleCoords {n : ℕ} (w s : Fin n → F) (hs : ∀ i, s i ≠ 0) :
    (weightedSumSquares F (fun i => w i * s i ^ 2)).IsometryEquiv (weightedSumSquares F w) where
  toLinearEquiv :=
    { toFun := fun v i => s i * v i
      invFun := fun v i => (s i)⁻¹ * v i
      map_add' := fun u v => by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c v => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun v => by ext i; field_simp [hs i]
      right_inv := fun v => by ext i; field_simp [hs i] }
  map_app' v := by
    change weightedSumSquares F w (fun i => s i * v i) = weightedSumSquares F (fun i => w i * s i ^ 2) v
    simp only [weightedSumSquares_apply']
    refine Finset.sum_congr rfl fun i _ => by ring

omit [Invertible (2 : F)] in
/-- Direct sum of two diagonal forms via `Fin.append`. -/
private def isometryEquiv_append {m n : ℕ} {w₁ w₁' : Fin m → F} {w₂ w₂' : Fin n → F}
    (e₁ : (weightedSumSquares F w₁).IsometryEquiv (weightedSumSquares F w₁'))
    (e₂ : (weightedSumSquares F w₂).IsometryEquiv (weightedSumSquares F w₂')) :
    (weightedSumSquares F (Fin.append w₁ w₂)).IsometryEquiv
      (weightedSumSquares F (Fin.append w₁' w₂')) := by
  let splitEquiv : (Fin (m + n) → F) ≃ₗ[F] (Fin m → F) × (Fin n → F) :=
    { toFun := fun v => (fun i => v (Fin.castAdd n i), fun j => v (Fin.natAdd m j))
      invFun := fun p => Fin.append p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  refine
    { toLinearEquiv := splitEquiv.trans ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans splitEquiv.symm)
      map_app' := fun v => ?_ }
  change weightedSumSquares F (Fin.append w₁' w₂')
      (Fin.append (e₁ (fun i => v (Fin.castAdd n i))) (e₂ (fun j => v (Fin.natAdd m j)))) =
    weightedSumSquares F (Fin.append w₁ w₂) v
  simp only [weightedSumSquares_apply', Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [← weightedSumSquares_apply', ← weightedSumSquares_apply', e₁.map_app, e₂.map_app,
    weightedSumSquares_apply', weightedSumSquares_apply']

omit [Invertible (2 : F)] in
/-- Transport an isometry along an equality of weight vectors. -/
private def isometryEquiv_cast {n : ℕ} {w₁ w₂ : Fin n → F} (h : w₁ = w₂) :
    (weightedSumSquares F w₁).IsometryEquiv (weightedSumSquares F w₂) :=
  h ▸ IsometryEquiv.refl _

omit [Invertible (2 : F)] in
/-- Scaling an isometry by a scalar `c`. -/
private def isometryEquiv_smul {n : ℕ} (c : F) {w₁ w₂ : Fin n → F}
    (e : (weightedSumSquares F w₁).IsometryEquiv (weightedSumSquares F w₂)) :
    (weightedSumSquares F (fun i => c * w₁ i)).IsometryEquiv
      (weightedSumSquares F (fun i => c * w₂ i)) where
  toLinearEquiv := e.toLinearEquiv
  map_app' v := by
    have h := congrArg (c * ·) (e.map_app v)
    simp only [← smul_weightedSumSquares, smul_apply, smul_eq_mul]
    exact h

/-! ### 2. Orthogonal splitting and hyperbolic plane -/

/-- Splitting off a represented nonzero value `a` from a nondegenerate diagonal form. -/
private lemma split_represented {n : ℕ} {w : Fin (n + 1) → F} (hw : ∀ i, w i ≠ 0)
    {a : F} (ha : a ≠ 0) {v : Fin (n + 1) → F} (hv : weightedSumSquares F w v = a) :
    ∃ w' : Fin n → F, (∀ i, w' i ≠ 0) ∧
      Nonempty ((weightedSumSquares F w).IsometryEquiv (weightedSumSquares F (Fin.cons a w'))) := by
  let Q := weightedSumSquares F w
  let B := associated (R := F) Q
  let φ : (Fin (n + 1) → F) →ₗ[F] F := B v
  let W : Submodule F (Fin (n + 1) → F) := LinearMap.ker φ
  have hBv : φ v = a := by
    change B v v = a
    rw [associated_eq_self_apply]
    exact hv
  have hφ_surj : Function.Surjective φ := fun c => ⟨(c / a) • v, by
    rw [map_smul, smul_eq_mul, hBv]; field_simp [ha]⟩
  have hW_dim : Module.finrank F W = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    dsimp only [W]
    omega
  obtain ⟨u, ⟨eW⟩⟩ := QuadraticForm.equivalent_weightedSumSquares (Q.comp W.subtype)
  let eqFin : Fin (Module.finrank F W) ≃ Fin n := finCongr hW_dim
  let w' : Fin n → F := fun i => u (eqFin.symm i)
  let eW' : (Q.comp W.subtype).IsometryEquiv (weightedSumSquares F w') :=
    eW.trans
      { toLinearEquiv := LinearEquiv.funCongrLeft F F eqFin.symm
        map_app' := fun x => by
          change weightedSumSquares F w' (fun j => x (eqFin.symm j)) = weightedSumSquares F u x
          simp only [weightedSumSquares_apply']
          exact (Fintype.sum_equiv eqFin
            (fun i => u i * (x i * x i))
            (fun j => w' j * (x (eqFin.symm j) * x (eqFin.symm j)))
            fun i => by simp [w', eqFin.symm_apply_apply]).symm }
  let projW : (Fin (n + 1) → F) →ₗ[F] W :=
    { toFun := fun x => ⟨x - (φ x / a) • v, by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hBv]
        field_simp [ha]; ring⟩
      map_add' := fun x y => by
        apply Subtype.ext; simp only [map_add, add_div, add_smul, Submodule.coe_add]; abel
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [map_smul, smul_eq_mul, mul_div_assoc, smul_smul, SetLike.val_smul,
          RingHom.id_apply, smul_sub] }
  let toLin : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) :=
    { toFun := fun x => Fin.cons (φ x / a) (eW' (projW x))
      invFun := fun y => y 0 • v + (eW'.symm (Fin.tail y) : Fin (n + 1) → F)
      map_add' := fun x y => by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [Fin.cons_zero, add_div]
        · simp [Fin.cons_succ]
      map_smul' := fun c x => by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [Fin.cons_zero, mul_div_assoc]
        · simp [Fin.cons_succ]
      left_inv := fun x => by
        dsimp only
        simp only [Fin.cons_zero, Fin.tail_cons, eW'.symm_apply_apply]
        dsimp only [projW, LinearMap.coe_mk, AddHom.coe_mk]
        abel
      right_inv := fun y => by
        have hmem : (eW'.symm (Fin.tail y) : Fin (n + 1) → F) ∈ W := (eW'.symm (Fin.tail y)).2
        have hφ0 : φ (eW'.symm (Fin.tail y) : Fin (n + 1) → F) = 0 := LinearMap.mem_ker.mp hmem
        have hφy : φ (y 0 • v + (eW'.symm (Fin.tail y) : Fin (n + 1) → F)) / a = y 0 := by
          rw [map_add, map_smul, smul_eq_mul, hBv, hφ0, add_zero]
          field_simp [ha]
        have hproj : projW (y 0 • v + (eW'.symm (Fin.tail y) : Fin (n + 1) → F)) = eW'.symm (Fin.tail y) := by
          apply Subtype.ext
          change (y 0 • v + (eW'.symm (Fin.tail y) : Fin (n + 1) → F)) -
              (φ (y 0 • v + (eW'.symm (Fin.tail y) : Fin (n + 1) → F)) / a) • v =
            (eW'.symm (Fin.tail y) : Fin (n + 1) → F)
          rw [hφy]
          abel
        dsimp only
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [Fin.cons_zero]
          exact hφy
        · simp [Fin.cons_succ, hproj, eW'.apply_symm_apply, Fin.tail] }
  let iso : Q.IsometryEquiv (weightedSumSquares F (Fin.cons a w')) :=
    { toLinearEquiv := toLin
      map_app' := fun x => by
        have hdecomp : x = (φ x / a) • v + (projW x : Fin (n + 1) → F) := by
          change x = (φ x / a) • v + (x - (φ x / a) • v); abel
        have horth : B v (projW x : Fin (n + 1) → F) = 0 := LinearMap.mem_ker.mp (projW x).2
        have hQx : Q x = (φ x / a) ^ 2 * a + Q (projW x : Fin (n + 1) → F) := by
          conv_lhs => rw [hdecomp]
          have h1 : Q ((φ x / a) • v + (projW x : Fin (n + 1) → F)) =
              (φ x / a) ^ 2 * Q v + 2 * (φ x / a) * B v (projW x : Fin (n + 1) → F) +
              Q (projW x : Fin (n + 1) → F) := by
            simp only [Q, B, weightedSumSquares_apply', associated_weightedSumSquares_apply,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, hv, horth]; ring
        have hWval : weightedSumSquares F w' (eW' (projW x)) = Q (projW x : Fin (n + 1) → F) :=
          eW'.map_app (projW x)
        change weightedSumSquares F (Fin.cons a w') (Fin.cons (φ x / a) (eW' (projW x))) = Q x
        rw [weightedSumSquares_apply', Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← weightedSumSquares_apply', hWval, hQx]
        ring }
  have hw'_ne : ∀ i : Fin n, w' i ≠ 0 := by
    obtain ⟨s, _, hdet⟩ := prod_eq_sq_mul_prod_of_isometryEquiv iso
    have hprod_ne : ∏ i : Fin (n + 1), w i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hw i
    have hprod'_ne : ∏ i : Fin (n + 1), Fin.cons a w' i ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet; exact hprod_ne hdet
    rw [Fin.prod_univ_succ] at hprod'_ne
    simp only [Fin.cons_zero, Fin.cons_succ] at hprod'_ne
    have hprod_w' : ∏ i : Fin n, w' i ≠ 0 := (mul_ne_zero_iff.mp hprod'_ne).2
    exact fun i => (Finset.prod_ne_zero_iff.mp hprod_w') i (Finset.mem_univ i)
  exact ⟨w', hw'_ne, ⟨iso⟩⟩

/-- Scaling a hyperbolic plane: `⟨c, -c⟩ ≃ ⟨1, -1⟩` for any `c ≠ 0`. -/
private def isometryEquiv_hyperbolic_scale {c : F} (hc : c ≠ 0) :
    (weightedSumSquares F ![c, -c]).IsometryEquiv (weightedSumSquares F ![(1 : F), -1]) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  refine
    { toLinearEquiv :=
        { toFun := fun v => ![((c + 1) * v 0 + (c - 1) * v 1) / 2, ((c - 1) * v 0 + (c + 1) * v 1) / 2]
          invFun := fun u => ![((c + 1) * u 0 - (c - 1) * u 1) / (2 * c), (-(c - 1) * u 0 + (c + 1) * u 1) / (2 * c)]
          map_add' := fun u v => by
            ext k; fin_cases k <;> simp <;> ring
          map_smul' := fun r v => by
            ext k; fin_cases k <;> simp <;> ring
          left_inv := fun v => by
            ext k; fin_cases k <;> simp <;> field_simp [h2, hc] <;> ring
          right_inv := fun u => by
            ext k; fin_cases k <;> simp <;> field_simp [h2, hc] <;> ring }
      map_app' := fun v => by
        change weightedSumSquares F ![(1 : F), -1]
            ![((c + 1) * v 0 + (c - 1) * v 1) / 2, ((c - 1) * v 0 + (c + 1) * v 1) / 2] =
          weightedSumSquares F ![c, -c] v
        simp [Fin.sum_univ_two]
        field_simp [h2]
        ring }

/-- Splitting off a hyperbolic plane `⟨1, -1⟩` from any isotropic nondegenerate diagonal form. -/
private lemma split_hyperbolic_of_isotropic {n : ℕ} {w : Fin (n + 2) → F} (hw : ∀ i, w i ≠ 0)
    (hiso : ¬ (weightedSumSquares F w).Anisotropic) :
    ∃ w' : Fin n → F, (∀ i, w' i ≠ 0) ∧
      Nonempty ((weightedSumSquares F w).IsometryEquiv (weightedSumSquares F (Fin.cons 1 (Fin.cons (-1) w')))) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  obtain ⟨v, hvQ, hv_ne⟩ : ∃ v : Fin (n + 2) → F, weightedSumSquares F w v = 0 ∧ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hiso hall
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 2), v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  let Q := weightedSumSquares F w
  let B := associated (R := F) Q
  let u₀ : Fin (n + 2) → F := Pi.single i₀ 1
  have hBu₀ : B v u₀ = w i₀ * v i₀ := by
    rw [associated_weightedSumSquares_apply, Finset.sum_eq_single i₀]
    · simp [u₀]
    · intro k _ hk; simp [u₀, Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hBu₀_ne : B v u₀ ≠ 0 := by rw [hBu₀]; exact mul_ne_zero (hw i₀) hi₀
  let u₁ : Fin (n + 2) → F := (B v u₀)⁻¹ • u₀
  have hBu₁ : B v u₁ = 1 := by
    change B v ((B v u₀)⁻¹ • u₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hBu₀_ne]
  let u : Fin (n + 2) → F := u₁ - (Q u₁ / 2) • v
  have hBu : B v u = 1 := by
    have hBvv : B v v = 0 := by rw [associated_eq_self_apply]; exact hvQ
    have hsub : B v u = B v u₁ - (Q u₁ / 2) * B v v := by
      have h1 : B v (u₁ - (Q u₁ / 2) • v) = B v u₁ - B v ((Q u₁ / 2) • v) := map_sub (B v) u₁ _
      have h2' : B v ((Q u₁ / 2) • v) = (Q u₁ / 2) * B v v := by
        rw [map_smul, smul_eq_mul]
      exact h1.trans (by rw [h2'])
    rw [hsub, hBu₁, hBvv]; ring
  have hQu : Q u = 0 := by
    have h1 : Q (u₁ - (Q u₁ / 2) • v) =
        Q u₁ - 2 * (Q u₁ / 2) * B v u₁ + (Q u₁ / 2) ^ 2 * Q v := by
      simp only [Q, B, weightedSumSquares_apply', associated_weightedSumSquares_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    change Q (u₁ - (Q u₁ / 2) • v) = 0
    rw [h1, hBu₁, hvQ]; field_simp [h2]; ring
  let e₁ : Fin (n + 2) → F := (2⁻¹ : F) • v + u
  let e₂ : Fin (n + 2) → F := (-(2⁻¹ : F)) • v + u
  have hQe₁ : Q e₁ = 1 := by
    have h1 : Q ((2⁻¹ : F) • v + u) = (2⁻¹ : F) ^ 2 * Q v + 2 * (2⁻¹ : F) * B v u + Q u := by
      simp only [Q, B, weightedSumSquares_apply', associated_weightedSumSquares_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    change Q ((2⁻¹ : F) • v + u) = 1
    rw [h1, hvQ, hBu, hQu]; field_simp [h2]; ring
  have hQe₂ : Q e₂ = -1 := by
    have h1 : Q ((-(2⁻¹ : F)) • v + u) = (-(2⁻¹ : F)) ^ 2 * Q v + 2 * (-(2⁻¹ : F)) * B v u + Q u := by
      simp only [Q, B, weightedSumSquares_apply', associated_weightedSumSquares_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    change Q ((-(2⁻¹ : F)) • v + u) = -1
    rw [h1, hvQ, hBu, hQu]; field_simp [h2]; ring
  have hBe₁e₂ : B e₁ e₂ = 0 := by
    have hBvv : B v v = 0 := by rw [associated_eq_self_apply]; exact hvQ
    have hBuu : B u u = 0 := by rw [associated_eq_self_apply]; exact hQu
    have hBuv : B u v = 1 := by rw [associated_isSymm F Q u v]; exact hBu
    simp only [e₁, e₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBvv, hBuu, hBu, hBuv]
    ring
  let φ₁ : (Fin (n + 2) → F) →ₗ[F] F := B e₁
  let W₁ : Submodule F (Fin (n + 2) → F) := LinearMap.ker φ₁
  have hφ₁e₁ : φ₁ e₁ = 1 := by change B e₁ e₁ = 1; rw [associated_eq_self_apply]; exact hQe₁
  have hφ₁_surj : Function.Surjective φ₁ := fun c => ⟨c • e₁, by rw [map_smul, smul_eq_mul, hφ₁e₁, mul_one]⟩
  have hW₁_dim : Module.finrank F W₁ = n + 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ₁
    rw [LinearMap.range_eq_top.mpr hφ₁_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    dsimp only [W₁]
    omega
  obtain ⟨uW, ⟨eW⟩⟩ := QuadraticForm.equivalent_weightedSumSquares (Q.comp W₁.subtype)
  let eqFin : Fin (Module.finrank F W₁) ≃ Fin (n + 1) := finCongr hW₁_dim
  let w₁' : Fin (n + 1) → F := fun i => uW (eqFin.symm i)
  let eW' : (Q.comp W₁.subtype).IsometryEquiv (weightedSumSquares F w₁') :=
    eW.trans
      { toLinearEquiv := LinearEquiv.funCongrLeft F F eqFin.symm
        map_app' := fun x => by
          change weightedSumSquares F w₁' (fun j => x (eqFin.symm j)) = weightedSumSquares F uW x
          simp only [weightedSumSquares_apply']
          exact (Fintype.sum_equiv eqFin
            (fun i => uW i * (x i * x i))
            (fun j => w₁' j * (x (eqFin.symm j) * x (eqFin.symm j)))
            fun i => by simp [w₁', eqFin.symm_apply_apply]).symm }
  let projW₁ : (Fin (n + 2) → F) →ₗ[F] W₁ :=
    { toFun := fun x => ⟨x - φ₁ x • e₁, by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφ₁e₁, mul_one, sub_self]⟩
      map_add' := fun x y => by apply Subtype.ext; simp only [map_add, add_smul, Submodule.coe_add]; abel
      map_smul' := fun c x => by
        apply Subtype.ext; simp only [map_smul, smul_eq_mul, smul_smul, SetLike.val_smul, RingHom.id_apply, smul_sub] }
  let iso1 : Q.IsometryEquiv (weightedSumSquares F (Fin.cons 1 w₁')) :=
    { toLinearEquiv :=
        { toFun := fun x => Fin.cons (φ₁ x) (eW' (projW₁ x))
          invFun := fun y => y 0 • e₁ + (eW'.symm (Fin.tail y) : Fin (n + 2) → F)
          map_add' := fun x y => by
            ext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp [Fin.cons_zero, Fin.cons_succ]
          map_smul' := fun c x => by
            ext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp [Fin.cons_zero, Fin.cons_succ]
          left_inv := fun x => by
            dsimp only
            simp only [Fin.cons_zero, Fin.tail_cons, eW'.symm_apply_apply]
            change φ₁ x • e₁ + (x - φ₁ x • e₁) = x; abel
          right_inv := fun y => by
            have h0 : φ₁ (eW'.symm (Fin.tail y) : Fin (n + 2) → F) = 0 :=
              LinearMap.mem_ker.mp (eW'.symm (Fin.tail y)).2
            have hφy : φ₁ (y 0 • e₁ + (eW'.symm (Fin.tail y) : Fin (n + 2) → F)) = y 0 := by
              rw [map_add, map_smul, smul_eq_mul, hφ₁e₁, mul_one, h0, add_zero]
            have hpr : projW₁ (y 0 • e₁ + (eW'.symm (Fin.tail y) : Fin (n + 2) → F)) = eW'.symm (Fin.tail y) := by
              apply Subtype.ext
              change (y 0 • e₁ + (eW'.symm (Fin.tail y) : Fin (n + 2) → F)) -
                  φ₁ (y 0 • e₁ + (eW'.symm (Fin.tail y) : Fin (n + 2) → F)) • e₁ =
                (eW'.symm (Fin.tail y) : Fin (n + 2) → F)
              rw [hφy]; abel
            dsimp only
            ext k; refine Fin.cases ?_ (fun i => ?_) k
            · simp [Fin.cons_zero, hφy]
            · simp [Fin.cons_succ, hpr, eW'.apply_symm_apply, Fin.tail] }
      map_app' := fun x => by
        have hdecomp : x = φ₁ x • e₁ + (projW₁ x : Fin (n + 2) → F) := by
          change x = φ₁ x • e₁ + (x - φ₁ x • e₁); abel
        have horth : B e₁ (projW₁ x : Fin (n + 2) → F) = 0 := LinearMap.mem_ker.mp (projW₁ x).2
        have hQx : Q x = (φ₁ x) ^ 2 + Q (projW₁ x : Fin (n + 2) → F) := by
          conv_lhs => rw [hdecomp]
          have h1 : Q (φ₁ x • e₁ + (projW₁ x : Fin (n + 2) → F)) =
              (φ₁ x) ^ 2 * Q e₁ + 2 * φ₁ x * B e₁ (projW₁ x : Fin (n + 2) → F) +
              Q (projW₁ x : Fin (n + 2) → F) := by
            simp only [Q, B, weightedSumSquares_apply', associated_weightedSumSquares_apply,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, hQe₁, horth]; ring
        have hWval : weightedSumSquares F w₁' (eW' (projW₁ x)) = Q (projW₁ x : Fin (n + 2) → F) :=
          eW'.map_app (projW₁ x)
        change weightedSumSquares F (Fin.cons 1 w₁') (Fin.cons (φ₁ x) (eW' (projW₁ x))) = Q x
        rw [weightedSumSquares_apply', Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← weightedSumSquares_apply', hWval, hQx]; ring }
  have hw₁'_ne : ∀ i : Fin (n + 1), w₁' i ≠ 0 := by
    obtain ⟨s, _, hdet⟩ := prod_eq_sq_mul_prod_of_isometryEquiv iso1
    have hprod_ne : ∏ i : Fin (n + 2), w i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hw i
    have hprod'_ne : ∏ i : Fin (n + 2), Fin.cons 1 w₁' i ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet; exact hprod_ne hdet
    rw [Fin.prod_univ_succ] at hprod'_ne
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul] at hprod'_ne
    exact fun i => (Finset.prod_ne_zero_iff.mp hprod'_ne) i (Finset.mem_univ i)
  have he₂_mem : e₂ ∈ W₁ := LinearMap.mem_ker.mpr hBe₁e₂
  have he₂_val : weightedSumSquares F w₁' (eW' ⟨e₂, he₂_mem⟩) = -1 := by
    rw [eW'.map_app]; exact hQe₂
  obtain ⟨w', hw'_ne, ⟨iso2⟩⟩ := split_represented hw₁'_ne (neg_ne_zero.mpr one_ne_zero) he₂_val
  refine ⟨w', hw'_ne, ⟨iso1.trans ?_⟩⟩
  -- Extend iso2 : w₁' ≃ cons (-1) w' to cons 1 w₁' ≃ cons 1 (cons (-1) w')
  refine
    { toLinearEquiv :=
        { toFun := fun y => Fin.cons (y 0) (iso2 (Fin.tail y))
          invFun := fun y => Fin.cons (y 0) (iso2.symm (Fin.tail y))
          map_add' := fun x y => by
            have hta : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
            ext k; refine Fin.cases ?_ (fun i => ?_) k
            · simp [Fin.cons_zero]
            · simp [Fin.cons_succ, hta, map_add]
          map_smul' := fun c x => by
            have hts : Fin.tail (c • x) = c • Fin.tail x := rfl
            ext k; refine Fin.cases ?_ (fun i => ?_) k
            · simp [Fin.cons_zero]
            · simp [Fin.cons_succ, hts, map_smul]
          left_inv := fun y => by
            dsimp only
            ext k; refine Fin.cases ?_ (fun i => ?_) k
            · simp [Fin.cons_zero]
            · simp [Fin.cons_succ, Fin.tail_cons, iso2.symm_apply_apply, Fin.tail]
          right_inv := fun y => by
            dsimp only
            ext k; refine Fin.cases ?_ (fun i => ?_) k
            · simp [Fin.cons_zero]
            · simp [Fin.cons_succ, Fin.tail_cons, iso2.apply_symm_apply, Fin.tail] }
      map_app' := fun y => by
        change weightedSumSquares F (Fin.cons 1 (Fin.cons (-1 : F) w')) (Fin.cons (y 0) (iso2 (Fin.tail y))) =
          weightedSumSquares F (Fin.cons 1 w₁') y
        rw [weightedSumSquares_apply', weightedSumSquares_apply']
        conv_lhs => rw [Fin.sum_univ_succ]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have htail : ∑ i : Fin (n + 1), (Fin.cons (-1 : F) w' : Fin (n + 1) → F) i *
              (iso2 (Fin.tail y) i * iso2 (Fin.tail y) i) =
            ∑ i : Fin (n + 1), w₁' i * (y i.succ * y i.succ) := by
          have h := iso2.map_app (Fin.tail y)
          simp only [weightedSumSquares_apply', Fin.tail] at h
          exact h
        rw [htail] }

/-! ### 3. Witt cancellation via reflections -/

/-- Reflection across a non-isotropic vector `u` (`Q u ≠ 0`). -/
private noncomputable def reflectionIso {n : ℕ} (w : Fin n → F) (u : Fin n → F)
    (hu : weightedSumSquares F w u ≠ 0) :
    (weightedSumSquares F w).IsometryEquiv (weightedSumSquares F w) := by
  let Q := weightedSumSquares F w
  let B := associated (R := F) Q
  let r : (Fin n → F) →ₗ[F] (Fin n → F) :=
    LinearMap.id - ((2 / Q u) • B u).smulRight u
  have hr_apply : ∀ x, r x = x - (2 * B u x / Q u) • u := by
    intro x
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  have huQ : Q u ≠ 0 := hu
  have hr_inv : ∀ x, r (r x) = x := by
    intro x
    have hBuu : B u u = Q u := associated_eq_self_apply F Q u
    rw [hr_apply, hr_apply, map_sub, map_smul, smul_eq_mul, hBuu]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [huQ]; ring
  have hr_iso : ∀ x, Q (r x) = Q x := by
    intro x
    rw [hr_apply]
    have h1 : Q (x - (2 * B u x / Q u) • u) =
        Q x - 2 * (2 * B u x / Q u) * B u x + (2 * B u x / Q u) ^ 2 * Q u := by
      simp only [Q, B, weightedSumSquares_apply', associated_weightedSumSquares_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    field_simp [huQ]; ring
  exact
    { toLinearEquiv := LinearEquiv.ofInvolutive r hr_inv
      map_app' := hr_iso }

private lemma reflectionIso_apply {n : ℕ} (w : Fin n → F) (u : Fin n → F)
    (hu : weightedSumSquares F w u ≠ 0) (x : Fin n → F) :
    reflectionIso w u hu x =
      x - (2 * associated (R := F) (weightedSumSquares F w) u x / weightedSumSquares F w u) • u := by
  let Q := weightedSumSquares F w
  let B := associated (R := F) Q
  let r : (Fin n → F) →ₗ[F] (Fin n → F) := LinearMap.id - ((2 / Q u) • B u).smulRight u
  change r x = x - (2 * B u x / Q u) • u
  simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div]

/-- **Witt cancellation** of a 1-dimensional diagonal summand `⟨a⟩` (`a ≠ 0`). -/
private lemma witt_cancel_one {n : ℕ} {a : F} (ha : a ≠ 0) {w₁ w₂ : Fin n → F}
    (e : (weightedSumSquares F (Fin.cons a w₁)).IsometryEquiv
      (weightedSumSquares F (Fin.cons a w₂))) :
    Nonempty ((weightedSumSquares F w₁).IsometryEquiv (weightedSumSquares F w₂)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  let Q₁ := weightedSumSquares F (Fin.cons a w₁)
  let Q₂ := weightedSumSquares F (Fin.cons a w₂)
  let B₁ := associated (R := F) Q₁
  let B₂ := associated (R := F) Q₂
  let e₀ : Fin (n + 1) → F := Pi.single 0 1
  have hQe₀₁ : Q₁ e₀ = a := by
    simp [Q₁, e₀, Fin.sum_univ_succ]
  have hQe₀₂ : Q₂ e₀ = a := by
    simp [Q₂, e₀, Fin.sum_univ_succ]
  let y : Fin (n + 1) → F := e e₀
  have hQy : Q₂ y = a := by rw [e.map_app, hQe₀₁]
  have hpar : Q₂ (y - e₀) + Q₂ (y + e₀) = 4 * a := by
    have h1 : Q₂ (y - e₀) + Q₂ (y + e₀) = 2 * Q₂ y + 2 * Q₂ e₀ := by
      simp only [Q₂, weightedSumSquares_apply', Pi.sub_apply, Pi.add_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hQy, hQe₀₂]; ring
  have h4a_ne : 4 * a ≠ 0 := mul_ne_zero (by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2) ha
  have hg_exists : ∃ g : Q₁.IsometryEquiv Q₂, g e₀ = e₀ := by
    by_cases hsub : Q₂ (y - e₀) ≠ 0
    · let r := reflectionIso (Fin.cons a w₂) (y - e₀) hsub
      refine ⟨e.trans r, ?_⟩
      change r y = e₀
      have hB : 2 * B₂ (y - e₀) y = Q₂ (y - e₀) := by
        have h1 : Q₂ (y - e₀) = Q₂ y - 2 * B₂ y e₀ + Q₂ e₀ := by
          simp only [Q₂, B₂, weightedSumSquares_apply', associated_weightedSumSquares_apply,
            Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2' : B₂ (y - e₀) y = Q₂ y - B₂ y e₀ := by
          simp only [Q₂, B₂, weightedSumSquares_apply', associated_weightedSumSquares_apply,
            Pi.sub_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2', hQy, hQe₀₂]; ring
      rw [reflectionIso_apply]
      change y - (2 * B₂ (y - e₀) y / Q₂ (y - e₀)) • (y - e₀) = e₀
      rw [hB, div_self hsub, one_smul]
      abel
    · push Not at hsub
      have hadd : Q₂ (y + e₀) ≠ 0 := by
        intro h0; rw [hsub, h0, add_zero] at hpar; exact h4a_ne hpar.symm
      let r := reflectionIso (Fin.cons a w₂) (y + e₀) hadd
      let negIso : Q₂.IsometryEquiv Q₂ :=
        { toLinearEquiv := LinearEquiv.neg F
          map_app' := fun x => by simp [Q₂] }
      refine ⟨(e.trans r).trans negIso, ?_⟩
      change -(r y) = e₀
      have hB : 2 * B₂ (y + e₀) y = Q₂ (y + e₀) := by
        have h1 : Q₂ (y + e₀) = Q₂ y + 2 * B₂ y e₀ + Q₂ e₀ := by
          simp only [Q₂, B₂, weightedSumSquares_apply', associated_weightedSumSquares_apply,
            Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2' : B₂ (y + e₀) y = Q₂ y + B₂ y e₀ := by
          simp only [Q₂, B₂, weightedSumSquares_apply', associated_weightedSumSquares_apply,
            Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2', hQy, hQe₀₂]; ring
      rw [reflectionIso_apply]
      change -(y - (2 * B₂ (y + e₀) y / Q₂ (y + e₀)) • (y + e₀)) = e₀
      rw [hB, div_self hadd, one_smul]
      abel
  obtain ⟨g, hge₀⟩ := hg_exists
  have hg_zero : ∀ x : Fin n → F, g (Fin.cons 0 x) 0 = 0 := by
    intro x
    have hB1 : B₁ e₀ (Fin.cons 0 x) = 0 := by
      rw [associated_weightedSumSquares_apply, Fin.sum_univ_succ]
      simp [e₀]
    have hB2 : B₂ e₀ (g (Fin.cons 0 x)) = a * g (Fin.cons 0 x) 0 := by
      rw [associated_weightedSumSquares_apply, Fin.sum_univ_succ]
      simp [e₀]
    have heq : B₂ e₀ (g (Fin.cons 0 x)) = B₁ e₀ (Fin.cons 0 x) := by
      conv_lhs => rw [← hge₀]
      simp only [B₁, B₂, associated_apply]
      rw [← map_add, g.map_app, g.map_app, g.map_app]
    rw [hB2, hB1] at heq
    exact (mul_eq_zero.mp heq).resolve_left ha
  have hgsymm_zero : ∀ x : Fin n → F, g.symm (Fin.cons 0 x) 0 = 0 := by
    intro x
    have hgsymme₀ : g.symm e₀ = e₀ := by
      have h := congrArg g.symm hge₀
      simpa using h.symm
    have hB2 : B₂ e₀ (Fin.cons 0 x) = 0 := by
      rw [associated_weightedSumSquares_apply, Fin.sum_univ_succ]
      simp [e₀]
    have hB1 : B₁ e₀ (g.symm (Fin.cons 0 x)) = a * g.symm (Fin.cons 0 x) 0 := by
      rw [associated_weightedSumSquares_apply, Fin.sum_univ_succ]
      simp [e₀]
    have heq : B₁ e₀ (g.symm (Fin.cons 0 x)) = B₂ e₀ (Fin.cons 0 x) := by
      conv_lhs => rw [← hgsymme₀]
      simp only [B₁, B₂, associated_apply]
      rw [← map_add, g.symm.map_app, g.symm.map_app, g.symm.map_app]
    rw [hB1, hB2] at heq
    exact (mul_eq_zero.mp heq).resolve_left ha
  refine ⟨
    { toLinearEquiv :=
        { toFun := fun x => Fin.tail (g (Fin.cons 0 x))
          invFun := fun x => Fin.tail (g.symm (Fin.cons 0 x))
          map_add' := fun x y => by
            ext i; simp only [Fin.tail, Pi.add_apply]
            have hcons : (Fin.cons (0 : F) (x + y) : Fin (n + 1) → F) =
                Fin.cons (0 : F) x + Fin.cons (0 : F) y := by
              ext k; refine Fin.cases ?_ (fun j => ?_) k
              · simp
              · simp
            rw [hcons, map_add]; rfl
          map_smul' := fun c x => by
            ext i; simp only [Fin.tail, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hcons : (Fin.cons (0 : F) (c • x) : Fin (n + 1) → F) =
                c • Fin.cons (0 : F) x := by
              ext k; refine Fin.cases ?_ (fun j => ?_) k
              · simp
              · simp
            rw [hcons, map_smul]; rfl
          left_inv := fun x => by
            have hcons : Fin.cons (0 : F) (Fin.tail (g (Fin.cons 0 x))) = g (Fin.cons 0 x) := by
              ext k; refine Fin.cases ?_ (fun j => ?_) k
              · simp [hg_zero x]
              · simp [Fin.tail]
            dsimp only
            rw [hcons, g.symm_apply_apply]; ext i; simp [Fin.tail]
          right_inv := fun x => by
            have hcons : Fin.cons (0 : F) (Fin.tail (g.symm (Fin.cons 0 x))) = g.symm (Fin.cons 0 x) := by
              ext k; refine Fin.cases ?_ (fun j => ?_) k
              · simp [hgsymm_zero x]
              · simp [Fin.tail]
            dsimp only
            rw [hcons, g.apply_symm_apply]; ext i; simp [Fin.tail] }
      map_app' := fun x => by
        have h1 := g.map_app (Fin.cons 0 x)
        change weightedSumSquares F (Fin.cons a w₂) (g (Fin.cons 0 x)) =
          weightedSumSquares F (Fin.cons a w₁) (Fin.cons 0 x) at h1
        rw [weightedSumSquares_apply', weightedSumSquares_apply', Fin.sum_univ_succ,
          Fin.sum_univ_succ] at h1
        simp only [Fin.cons_zero, Fin.cons_succ, hg_zero x, mul_zero, zero_add] at h1
        simpa [weightedSumSquares_apply', Fin.tail] using h1 }⟩

/-! ### 4. 2-fold Pfister forms and quaternion norm multiplicativity -/

private def pfister2 (x y : F) : Fin 4 → F := ![1, x, y, x * y]

omit [Invertible (2 : F)] in
/-- Explicit left quaternion multiplication gives `c • π ≃ π` whenever `π a = c ≠ 0`. -/
private def pfister2_scale_of_rep {x y c : F} (hc : c ≠ 0) {a : Fin 4 → F}
    (ha : weightedSumSquares F (pfister2 x y) a = c) :
    (weightedSumSquares F (fun i => c * pfister2 x y i)).IsometryEquiv
      (weightedSumSquares F (pfister2 x y)) := by
  let L : (Fin 4 → F) → (Fin 4 → F) → (Fin 4 → F) := fun q u =>
    ![q 0 * u 0 - x * q 1 * u 1 - y * q 2 * u 2 - x * y * q 3 * u 3,
      q 0 * u 1 + q 1 * u 0 + y * q 2 * u 3 - y * q 3 * u 2,
      q 0 * u 2 + q 2 * u 0 - x * q 1 * u 3 + x * q 3 * u 1,
      q 0 * u 3 + q 3 * u 0 + q 1 * u 2 - q 2 * u 1]
  let abar : Fin 4 → F := ![a 0, -a 1, -a 2, -a 3]
  have ha_exp : a 0 * a 0 + x * (a 1 * a 1) + y * (a 2 * a 2) + x * y * (a 3 * a 3) = c := by
    simpa [pfister2, weightedSumSquares_apply', Fin.sum_univ_four] using ha
  refine
    { toLinearEquiv :=
        { toFun := L a
          invFun := fun u => c⁻¹ • L abar u
          map_add' := fun u v => by ext k; fin_cases k <;> simp [L] <;> ring
          map_smul' := fun r u => by ext k; fin_cases k <;> simp [L] <;> ring
          left_inv := fun u => by
            ext k
            fin_cases k
            · simp [L, abar]; field_simp [hc]; linear_combination u 0 * ha_exp
            · simp [L, abar]; field_simp [hc]; linear_combination u 1 * ha_exp
            · simp [L, abar]; field_simp [hc]; linear_combination u 2 * ha_exp
            · simp [L, abar]; field_simp [hc]; linear_combination u 3 * ha_exp
          right_inv := fun u => by
            ext k
            fin_cases k
            · simp [L, abar]; field_simp [hc]; linear_combination u 0 * ha_exp
            · simp [L, abar]; field_simp [hc]; linear_combination u 1 * ha_exp
            · simp [L, abar]; field_simp [hc]; linear_combination u 2 * ha_exp
            · simp [L, abar]; field_simp [hc]; linear_combination u 3 * ha_exp }
      map_app' := fun u => by
        simp [pfister2, Fin.sum_univ_four, L]
        linear_combination (u 0 * u 0 + x * (u 1 * u 1) + y * (u 2 * u 2) + x * y * (u 3 * u 3)) * ha_exp }

/-- An isotropic 2-fold Pfister form is hyperbolic: `π ≃ ⟨1, -1, 1, -1⟩`. -/
private lemma pfister2_hyperbolic_of_isotropic {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hiso : ¬ (weightedSumSquares F (pfister2 x y)).Anisotropic) :
    Nonempty ((weightedSumSquares F (pfister2 x y)).IsometryEquiv
      (weightedSumSquares F ![(1 : F), -1, 1, -1])) := by
  have hw_ne : ∀ i : Fin 4, pfister2 x y i ≠ 0 := by
    intro i; fin_cases i
    · exact one_ne_zero
    · exact hx
    · exact hy
    · exact mul_ne_zero hx hy
  obtain ⟨w', hw'_ne, ⟨iso1⟩⟩ := split_hyperbolic_of_isotropic hw_ne hiso
  obtain ⟨s, hs_ne, hdet⟩ := prod_eq_sq_mul_prod_of_isometryEquiv iso1
  have hdet' : 1 * x * y * (x * y) = s ^ 2 * (1 * (-1 * (w' 0 * w' 1))) := by
    have hL : ∏ i : Fin 4, pfister2 x y i = 1 * x * y * (x * y) := by
      simp [pfister2, Fin.prod_univ_four]
    have hR : ∏ i : Fin 4, Fin.cons (1 : F) (Fin.cons (-1 : F) w') i = 1 * (-1 * (w' 0 * w' 1)) := by
      rw [Fin.prod_univ_four]
      change (1 : F) * (-1) * w' 0 * w' 1 = 1 * (-1 * (w' 0 * w' 1))
      ring
    rw [hL, hR] at hdet
    exact hdet
  have hw'1 : w' 1 = (-w' 0) * (x * y / (s * w' 0)) ^ 2 := by
    have hr : w' 0 ≠ 0 := hw'_ne 0
    field_simp [hs_ne, hr]
    linear_combination hdet'
  let t : F := x * y / (s * w' 0)
  have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero hx hy) (mul_ne_zero hs_ne (hw'_ne 0))
  have h2iso : Nonempty ((weightedSumSquares F w').IsometryEquiv (weightedSumSquares F ![(1 : F), -1])) := by
    let u0 : Fin 2 → F := ![w' 0, -w' 0]
    have hw'_eq : w' = fun i => u0 i * (![1, t] i) ^ 2 := by
      ext i; fin_cases i
      · simp [u0]
      · simp [u0, hw'1, t]
    let eScale : (weightedSumSquares F w').IsometryEquiv (weightedSumSquares F u0) :=
      (isometryEquiv_cast hw'_eq).trans (isometryEquiv_scaleCoords u0 ![1, t] fun i => by
        fin_cases i
        · exact one_ne_zero
        · exact ht_ne)
    exact ⟨eScale.trans (isometryEquiv_hyperbolic_scale (hw'_ne 0))⟩
  obtain ⟨iso2⟩ := h2iso
  have hcons_eq : Fin.cons (1 : F) (Fin.cons (-1) w') = Fin.append ![(1 : F), -1] w' := by
    ext i; fin_cases i <;> rfl
  have htarget_eq : Fin.append ![(1 : F), -1] ![(1 : F), -1] = ![(1 : F), -1, 1, -1] := by
    ext i; fin_cases i <;> rfl
  exact ⟨iso1.trans ((isometryEquiv_cast hcons_eq).trans
    ((isometryEquiv_append (IsometryEquiv.refl _) iso2).trans (isometryEquiv_cast htarget_eq)))⟩

/-- Any 2-fold Pfister form over a field with `u(F) ≤ 7` satisfies `c • π ≃ π` for all `c ≠ 0`. -/
private lemma pfister2_scale_of_u_le_seven (h8 : 8 ∉ anisotropicDims F)
    {x y c : F} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    Nonempty ((weightedSumSquares F (fun i => c * pfister2 x y i)).IsometryEquiv
      (weightedSumSquares F (pfister2 x y))) := by
  by_cases hiso : (weightedSumSquares F (pfister2 x y)).Anisotropic
  · -- Consider 8-dim form π ⊥ (-c)•π, which must be isotropic since 8 ∉ anisotropicDims F!
    let w8 : Fin 8 → F := Fin.append (pfister2 x y) (fun i => (-c) * pfister2 x y i)
    have hnot : ¬ (weightedSumSquares F w8).Anisotropic := fun h => h8 (mem_anisotropicDims_iff.mpr ⟨_, h⟩)
    obtain ⟨z, hzQ, hz_ne⟩ : ∃ z : Fin 8 → F, weightedSumSquares F w8 z = 0 ∧ z ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot hall
    let u : Fin 4 → F := fun i => z (Fin.castAdd 4 i)
    let v : Fin 4 → F := fun i => z (Fin.natAdd 4 i)
    have hz_split : weightedSumSquares F (pfister2 x y) u - c * weightedSumSquares F (pfister2 x y) v = 0 := by
      have h1 : weightedSumSquares F w8 z =
          weightedSumSquares F (pfister2 x y) u + (-c) * weightedSumSquares F (pfister2 x y) v := by
        simp only [w8, weightedSumSquares_apply', Fin.sum_univ_add, Fin.append_left, Fin.append_right,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      linear_combination hzQ - h1
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hQv0 : weightedSumSquares F (pfister2 x y) v = 0 := by rw [hv0, map_zero]
      have hQu0 : weightedSumSquares F (pfister2 x y) u = 0 := by
        linear_combination hz_split + c * hQv0
      have hu0 : u = 0 := hiso u hQu0
      apply hz_ne
      ext k
      exact Fin.addCases (motive := fun k => z k = 0)
        (fun i => congrFun hu0 i) (fun j => congrFun hv0 j) k
    have hQv_ne : weightedSumSquares F (pfister2 x y) v ≠ 0 := fun h0 => hv_ne (hiso v h0)
    let Lu_v : Fin 4 → F :=
      ![u 0 * v 0 - x * u 1 * v 1 - y * u 2 * v 2 - x * y * u 3 * v 3,
        u 0 * v 1 + u 1 * v 0 + y * u 2 * v 3 - y * u 3 * v 2,
        u 0 * v 2 + u 2 * v 0 - x * u 1 * v 3 + x * u 3 * v 1,
        u 0 * v 3 + u 3 * v 0 + u 1 * v 2 - u 2 * v 1]
    have hmult : weightedSumSquares F (pfister2 x y) Lu_v =
        weightedSumSquares F (pfister2 x y) u * weightedSumSquares F (pfister2 x y) v := by
      simp [pfister2, Lu_v, Fin.sum_univ_four]
      ring
    have hrep : weightedSumSquares F (pfister2 x y) ((weightedSumSquares F (pfister2 x y) v)⁻¹ • Lu_v) = c := by
      rw [QuadraticMap.map_smul, smul_eq_mul, hmult]
      have hQu : weightedSumSquares F (pfister2 x y) u = c * weightedSumSquares F (pfister2 x y) v := by
        linear_combination hz_split
      rw [hQu]
      field_simp [hQv_ne]
    exact ⟨pfister2_scale_of_rep hc hrep⟩
  · obtain ⟨iso⟩ := pfister2_hyperbolic_of_isotropic hx hy hiso
    have h1 : (fun i => c * (![(1 : F), -1, 1, -1] : Fin 4 → F) i) =
        Fin.append ![c, -c] ![c, -c] := by
      ext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
    have h2 : Fin.append ![(1 : F), -1] ![(1 : F), -1] = ![(1 : F), -1, 1, -1] := by
      ext i; fin_cases i <;> rfl
    let hsc : (weightedSumSquares F (fun i => c * (![(1 : F), -1, 1, -1] : Fin 4 → F) i)).IsometryEquiv
        (weightedSumSquares F ![(1 : F), -1, 1, -1]) :=
      (isometryEquiv_cast h1).trans
        ((isometryEquiv_append (isometryEquiv_hyperbolic_scale hc) (isometryEquiv_hyperbolic_scale hc)).trans
          (isometryEquiv_cast h2))
    exact ⟨(isometryEquiv_smul c iso).trans (hsc.trans iso.symm)⟩

omit [Invertible (2 : F)] in
/-- Any 4-dim nondegenerate form `w` of square determinant is isometric to `w 0 • pfister2 x y`. -/
private lemma four_dim_sq_det_iso_pfister2 {w : Fin 4 → F} (hw : ∀ i, w i ≠ 0)
    {s : F} (hs : s ≠ 0) (hdet : ∏ i : Fin 4, w i = s ^ 2) :
    let x := w 1 / w 0
    let y := w 2 / w 0
    x ≠ 0 ∧ y ≠ 0 ∧
    Nonempty ((weightedSumSquares F w).IsometryEquiv
      (weightedSumSquares F (fun i => w 0 * pfister2 x y i))) := by
  intro x y
  have hw0 : w 0 ≠ 0 := hw 0
  have hw1 : w 1 ≠ 0 := hw 1
  have hw2 : w 2 ≠ 0 := hw 2
  have hx : x ≠ 0 := div_ne_zero hw1 hw0
  have hy : y ≠ 0 := div_ne_zero hw2 hw0
  refine ⟨hx, hy, ?_⟩
  let t : F := s / (w 1 * w 2)
  have ht : t ≠ 0 := div_ne_zero hs (mul_ne_zero hw1 hw2)
  have hw3 : w 3 = (w 0 * (x * y)) * t ^ 2 := by
    simp only [Fin.prod_univ_four] at hdet
    dsimp only [x, y, t]
    field_simp [hw0, hw1, hw2]
    linear_combination hdet
  let target : Fin 4 → F := fun i => w 0 * pfister2 x y i
  have hweq : w = fun i => target i * (![1, 1, 1, t] i) ^ 2 := by
    ext i; fin_cases i
    · simp [target, pfister2]
    · simp [target, pfister2, x]; field_simp [hw0]
    · simp [target, pfister2, y]; field_simp [hw0]
    · simp [target, pfister2, hw3]
  have hscale : (weightedSumSquares F (fun i => target i * (![1, 1, 1, t] i) ^ 2)).IsometryEquiv
      (weightedSumSquares F target) :=
    isometryEquiv_scaleCoords target ![1, 1, 1, t] fun i => by
      fin_cases i <;> first | exact one_ne_zero | exact ht
  rw [← hweq] at hscale
  exact ⟨hscale⟩

end Helpers

/-! ### 5. Main Theorem 1: `u_invariant_values.variants.not_five` -/

theorem u_invariant_values.variants.not_five : ¬ IsUInvariant 5 := by
  rintro ⟨F, _, _, h5_mem, h5_max⟩
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  have h6_not : 6 ∉ anisotropicDims F := fun h6 => by
    have := h5_max h6; omega
  obtain ⟨Q, hQ_aniso, _⟩ := h5_mem
  obtain ⟨w, hw_ne, ⟨isoQ⟩⟩ := exists_diagonal_of_anisotropic hQ_aniso
  have hw_aniso : (weightedSumSquares F w).Anisotropic := (isometryEquiv_anisotropic_iff isoQ).mp hQ_aniso
  let δ : F := ∏ i : Fin 5, w i
  have hδ_ne : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hw_ne i
  -- Step 1: φ ⊥ ⟨-δ⟩ has dimension 6, so it is isotropic, hence φ represents δ.
  have hrep_δ : ∃ v : Fin 5 → F, weightedSumSquares F w v = δ := by
    let w6 : Fin 6 → F := Fin.cons (-δ) w
    have hnot : ¬ (weightedSumSquares F w6).Anisotropic := fun h => h6_not (mem_anisotropicDims_iff.mpr ⟨_, h⟩)
    obtain ⟨z, hzQ, hz_ne⟩ : ∃ z : Fin 6 → F, weightedSumSquares F w6 z = 0 ∧ z ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot hall
    rw [weightedSumSquares_apply', Fin.sum_univ_succ] at hzQ
    simp only [w6, Fin.cons_zero, Fin.cons_succ] at hzQ
    have hz0_ne : z 0 ≠ 0 := by
      intro hz0
      rw [hz0, mul_zero, mul_zero, zero_add] at hzQ
      have htail : Fin.tail z = 0 := hw_aniso (Fin.tail z) (by simpa [weightedSumSquares_apply', Fin.tail] using hzQ)
      apply hz_ne
      ext k; refine Fin.cases hz0 (fun i => congrFun htail i) k
    refine ⟨(z 0)⁻¹ • Fin.tail z, ?_⟩
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have htail_val : weightedSumSquares F w (Fin.tail z) = δ * (z 0 * z 0) := by
      simp only [weightedSumSquares_apply', Fin.tail]
      linear_combination hzQ
    rw [htail_val]; field_simp [hz0_ne]
  obtain ⟨vδ, hvδ⟩ := hrep_δ
  -- Step 2: Split off δ: φ ≃ ⟨δ⟩ ⊥ b where det b is a nonzero square, so b ≃ b₀ • π.
  obtain ⟨b, hb_ne, ⟨isoSplit⟩⟩ := split_represented hw_ne hδ_ne hvδ
  obtain ⟨s, hs_ne, hdet⟩ := prod_eq_sq_mul_prod_of_isometryEquiv isoSplit
  rw [Fin.prod_univ_succ (f := Fin.cons δ b)] at hdet
  simp only [Fin.cons_zero, Fin.cons_succ] at hdet
  have hb_det : ∏ i : Fin 4, b i = (s⁻¹) ^ 2 := by
    have h1 : δ * (1 - s ^ 2 * ∏ i : Fin 4, b i) = 0 := by linear_combination hdet
    have h2 : s ^ 2 * ∏ i : Fin 4, b i = 1 := by
      have := (mul_eq_zero.mp h1).resolve_left hδ_ne
      linear_combination -this
    field_simp [hs_ne]; linear_combination h2
  obtain ⟨_, _, ⟨isoPf⟩⟩ := four_dim_sq_det_iso_pfister2 hb_ne (inv_ne_zero hs_ne) hb_det
  set x : F := b 1 / b 0
  set y : F := b 2 / b 0
  set e : F := δ / b 0
  have hb0_ne : b 0 ≠ 0 := hb_ne 0
  have heπ_aniso : (weightedSumSquares F (Fin.cons e (pfister2 x y))).Anisotropic := by
    have hcons_aniso : (weightedSumSquares F (Fin.cons δ b)).Anisotropic :=
      (isometryEquiv_anisotropic_iff isoSplit).mp hw_aniso
    have hiso5 : (weightedSumSquares F (Fin.cons δ b)).IsometryEquiv
        (weightedSumSquares F (Fin.cons δ (fun i => b 0 * pfister2 x y i))) := by
      have h1 : Fin.cons δ b = Fin.append ![δ] b := by ext k; fin_cases k <;> rfl
      have h2 : Fin.append ![δ] (fun i => b 0 * pfister2 x y i) =
          Fin.cons δ (fun i => b 0 * pfister2 x y i) := by
        ext k; fin_cases k <;> rfl
      exact (isometryEquiv_cast h1).trans
        ((isometryEquiv_append (IsometryEquiv.refl _) isoPf).trans (isometryEquiv_cast h2))
    have hscaled : (weightedSumSquares F (Fin.cons δ (fun i => b 0 * pfister2 x y i))).Anisotropic :=
      (isometryEquiv_anisotropic_iff hiso5).mp hcons_aniso
    intro v hv
    apply hscaled v
    have hmul : weightedSumSquares F (Fin.cons δ (fun i => b 0 * pfister2 x y i)) v =
        b 0 * weightedSumSquares F (Fin.cons e (pfister2 x y)) v := by
      rw [weightedSumSquares_apply', weightedSumSquares_apply']
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, e]
      have h0 : b 0 * (δ / b 0 * (v 0 * v 0)) = δ * (v 0 * v 0) := by field_simp [hb0_ne]
      rw [mul_add, h0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hv, mul_zero]
  let w6 : Fin 6 → F := Fin.append (pfister2 x y) ![e, e * x]
  have hnot6 : ¬ (weightedSumSquares F w6).Anisotropic := fun h => h6_not (mem_anisotropicDims_iff.mpr ⟨_, h⟩)
  obtain ⟨z, hzQ, hz_ne⟩ : ∃ z : Fin 6 → F, weightedSumSquares F w6 z = 0 ∧ z ≠ 0 := by
    by_contra hall; push Not at hall; exact hnot6 hall
  let u : Fin 4 → F := fun i => z (Fin.castAdd 2 i)
  let s₀ : F := z (Fin.natAdd 4 (0 : Fin 2))
  let t₀ : F := z (Fin.natAdd 4 (1 : Fin 2))
  have hz_eq : weightedSumSquares F (pfister2 x y) u + e * (s₀ ^ 2 + x * t₀ ^ 2) = 0 := by
    have h1 : weightedSumSquares F w6 z =
        weightedSumSquares F (pfister2 x y) u + e * (s₀ ^ 2 + x * t₀ ^ 2) := by
      rw [weightedSumSquares_apply', weightedSumSquares_apply']
      rw [Fin.sum_univ_add (a := 4) (b := 2)]
      simp only [w6, Fin.append_left, Fin.append_right, Fin.sum_univ_two, u, s₀, t₀]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    linear_combination hzQ - h1
  have hπ_aniso : (weightedSumSquares F (pfister2 x y)).Anisotropic := by
    intro v hv
    have h0 := heπ_aniso (Fin.cons 0 v) (by
      rw [weightedSumSquares_apply', Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
      exact hv)
    ext i; exact congrFun h0 i.succ
  let q : F := s₀ ^ 2 + x * t₀ ^ 2
  have hq_ne : q ≠ 0 := by
    intro hq0
    by_cases hst : s₀ = 0 ∧ t₀ = 0
    · have hq0' : s₀ ^ 2 + x * t₀ ^ 2 = 0 := hq0
      rw [hq0', mul_zero, add_zero] at hz_eq
      have hu0 : u = 0 := hπ_aniso u hz_eq
      apply hz_ne
      ext k
      refine Fin.addCases (m := 4) (n := 2) (motive := fun k => z k = 0)
        (fun i => congrFun hu0 i) (fun j => ?_) k
      fin_cases j
      · exact hst.1
      · exact hst.2
    · have hst0 : ![s₀, t₀, (0 : F), 0] = 0 := hπ_aniso ![s₀, t₀, 0, 0] (by
        simp [pfister2, Fin.sum_univ_four]
        linear_combination hq0)
      exact hst ⟨congrFun hst0 0, congrFun hst0 1⟩
  let witness : Fin 5 → F :=
    Fin.cons q ![s₀ * u 0 - x * t₀ * u 1, s₀ * u 1 + t₀ * u 0,
                 s₀ * u 2 - x * t₀ * u 3, s₀ * u 3 + t₀ * u 2]
  have hwit_zero : weightedSumSquares F (Fin.cons e (pfister2 x y)) witness = 0 := by
    have hπu : u 0 * u 0 + x * (u 1 * u 1) + y * (u 2 * u 2) + x * y * (u 3 * u 3) = -e * q := by
      have h1 : weightedSumSquares F (pfister2 x y) u =
          u 0 * u 0 + x * (u 1 * u 1) + y * (u 2 * u 2) + x * y * (u 3 * u 3) := by
        simp [pfister2, Fin.sum_univ_four]
      linear_combination hz_eq - h1
    simp [witness, pfister2, Fin.sum_univ_succ]
    linear_combination q * hπu
  have hwit_eq0 := heπ_aniso witness hwit_zero
  exact hq_ne (congrFun hwit_eq0 0)

/-! ### 6. Main Theorem 2: `u_invariant_values.variants.not_seven` -/

theorem u_invariant_values.variants.not_seven : ¬ IsUInvariant 7 := by
  rintro ⟨F, _, _, h7_mem, h7_max⟩
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  have h8_not : 8 ∉ anisotropicDims F := fun h8 => by
    have := h7_max h8; omega
  obtain ⟨Q, hQ_aniso, _⟩ := h7_mem
  obtain ⟨w, hw_ne, ⟨isoQ⟩⟩ := exists_diagonal_of_anisotropic hQ_aniso
  have hw_aniso : (weightedSumSquares F w).Anisotropic := (isometryEquiv_anisotropic_iff isoQ).mp hQ_aniso
  let δ : F := ∏ i : Fin 7, w i
  have hδ_ne : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hw_ne i
  -- Step 1: φ ⊥ ⟨δ⟩ has dim 8, so it is isotropic, hence φ represents -δ!
  have hrep_neg_δ : ∃ v : Fin 7 → F, weightedSumSquares F w v = -δ := by
    let w8 : Fin 8 → F := Fin.cons δ w
    have hnot : ¬ (weightedSumSquares F w8).Anisotropic := fun h => h8_not (mem_anisotropicDims_iff.mpr ⟨_, h⟩)
    obtain ⟨z, hzQ, hz_ne⟩ : ∃ z : Fin 8 → F, weightedSumSquares F w8 z = 0 ∧ z ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot hall
    rw [weightedSumSquares_apply', Fin.sum_univ_succ] at hzQ
    simp only [w8, Fin.cons_zero, Fin.cons_succ] at hzQ
    have hz0_ne : z 0 ≠ 0 := by
      intro hz0
      rw [hz0, mul_zero, mul_zero, zero_add] at hzQ
      have htail : Fin.tail z = 0 := hw_aniso (Fin.tail z) (by simpa [weightedSumSquares_apply', Fin.tail] using hzQ)
      apply hz_ne
      ext k; refine Fin.cases hz0 (fun i => congrFun htail i) k
    refine ⟨(z 0)⁻¹ • Fin.tail z, ?_⟩
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have htail_val : weightedSumSquares F w (Fin.tail z) = -δ * (z 0 * z 0) := by
      simp only [weightedSumSquares_apply', Fin.tail]
      linear_combination hzQ
    rw [htail_val]; field_simp [hz0_ne]
  obtain ⟨vδ, hvδ⟩ := hrep_neg_δ
  -- Step 2: Split φ ≃ ⟨-δ⟩ ⊥ ψ where ψ : Fin 6 → F has det ψ = -(s⁻¹)^2.
  obtain ⟨ψ, hψ_ne, ⟨isoSplit⟩⟩ := split_represented hw_ne (neg_ne_zero.mpr hδ_ne) hvδ
  have hψ_aniso : (weightedSumSquares F (Fin.cons (-δ) ψ)).Anisotropic :=
    (isometryEquiv_anisotropic_iff isoSplit).mp hw_aniso
  obtain ⟨s, hs_ne, hdet⟩ := prod_eq_sq_mul_prod_of_isometryEquiv isoSplit
  rw [Fin.prod_univ_succ (f := Fin.cons (-δ) ψ)] at hdet
  simp only [Fin.cons_zero, Fin.cons_succ] at hdet
  have hψ_det : ∏ i : Fin 6, ψ i = -((s⁻¹) ^ 2) := by
    have h1 : δ * (1 + s ^ 2 * ∏ i : Fin 6, ψ i) = 0 := by linear_combination hdet
    have h2 : s ^ 2 * ∏ i : Fin 6, ψ i = -1 := by
      have := (mul_eq_zero.mp h1).resolve_left hδ_ne
      linear_combination this
    field_simp [hs_ne]; linear_combination h2
  -- Step 3: Split ψ ⊥ ⟨t, -t⟩ into two 4-dim forms of square determinant:
  -- q₁ = ![ψ 0, ψ 1, ψ 2, t] (det = t^2) and q₂ = ![-t, ψ 3, ψ 4, ψ 5] (det = (s⁻¹)^2)!
  let t : F := ψ 0 * ψ 1 * ψ 2
  have ht_ne : t ≠ 0 := mul_ne_zero (mul_ne_zero (hψ_ne 0) (hψ_ne 1)) (hψ_ne 2)
  let q₁ : Fin 4 → F := ![ψ 0, ψ 1, ψ 2, t]
  let q₂ : Fin 4 → F := ![-t, ψ 3, ψ 4, ψ 5]
  have hq₁_ne : ∀ i : Fin 4, q₁ i ≠ 0 := fun i => by
    fin_cases i
    · exact hψ_ne 0
    · exact hψ_ne 1
    · exact hψ_ne 2
    · exact ht_ne
  have hq₂_ne : ∀ i : Fin 4, q₂ i ≠ 0 := fun i => by
    fin_cases i
    · exact neg_ne_zero.mpr ht_ne
    · exact hψ_ne 3
    · exact hψ_ne 4
    · exact hψ_ne 5
  have hq₁_det : ∏ i : Fin 4, q₁ i = t ^ 2 := by
    simp [q₁, Fin.prod_univ_four, t]
    ring
  have hq₂_det : ∏ i : Fin 4, q₂ i = (s⁻¹) ^ 2 := by
    have hL : ∏ i : Fin 4, q₂ i = -(ψ 0 * ψ 1 * ψ 2 * ψ 3 * ψ 4 * ψ 5) := by
      simp [q₂, Fin.prod_univ_four, t]
    have h6 : ∏ i : Fin 6, ψ i = ψ 0 * ψ 1 * ψ 2 * ψ 3 * ψ 4 * ψ 5 := by
      simp [Fin.prod_univ_six]
    rw [hL, ← h6, hψ_det]; exact neg_neg _
  obtain ⟨hx₁, hy₁, ⟨isoq₁⟩⟩ := four_dim_sq_det_iso_pfister2 hq₁_ne ht_ne hq₁_det
  obtain ⟨hx₂, hy₂, ⟨isoq₂⟩⟩ := four_dim_sq_det_iso_pfister2 hq₂_ne (inv_ne_zero hs_ne) hq₂_det
  -- Step 4: Choose c = δ / ψ 0 ≠ 0. By Step 4 (pfister2_scale_of_u_le_seven), c • q₁ ≃ q₁ and c • q₂ ≃ q₂!
  let c : F := δ / ψ 0
  have hc_ne : c ≠ 0 := div_ne_zero hδ_ne (hψ_ne 0)
  obtain ⟨ePf₁⟩ := pfister2_scale_of_u_le_seven h8_not hx₁ hy₁ hc_ne
  obtain ⟨ePf₂⟩ := pfister2_scale_of_u_le_seven h8_not hx₂ hy₂ hc_ne
  have hcq₁ : Nonempty ((weightedSumSquares F (fun i => c * q₁ i)).IsometryEquiv (weightedSumSquares F q₁)) := by
    have hcomm : (fun i => c * (q₁ 0 * pfister2 (q₁ 1 / q₁ 0) (q₁ 2 / q₁ 0) i)) =
        fun i => q₁ 0 * (c * pfister2 (q₁ 1 / q₁ 0) (q₁ 2 / q₁ 0) i) := by ext i; ring
    have e1 := isometryEquiv_smul c isoq₁
    rw [hcomm] at e1
    exact ⟨e1.trans ((isometryEquiv_smul (q₁ 0) ePf₁).trans isoq₁.symm)⟩
  have hcq₂ : Nonempty ((weightedSumSquares F (fun i => c * q₂ i)).IsometryEquiv (weightedSumSquares F q₂)) := by
    have hcomm : (fun i => c * (q₂ 0 * pfister2 (q₂ 1 / q₂ 0) (q₂ 2 / q₂ 0) i)) =
        fun i => q₂ 0 * (c * pfister2 (q₂ 1 / q₂ 0) (q₂ 2 / q₂ 0) i) := by ext i; ring
    have e2 := isometryEquiv_smul c isoq₂
    rw [hcomm] at e2
    exact ⟨e2.trans ((isometryEquiv_smul (q₂ 0) ePf₂).trans isoq₂.symm)⟩
  obtain ⟨ecq₁⟩ := hcq₁
  obtain ⟨ecq₂⟩ := hcq₂
  -- Permutation relating Fin.append ![t, -t] ψ and Fin.append q₁ q₂!
  let σ : Fin 8 ≃ Fin 8 :=
    { toFun := ![3, 4, 0, 1, 2, 5, 6, 7]
      invFun := ![2, 3, 4, 0, 1, 5, 6, 7]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hperm : (Fin.append q₁ q₂) ∘ σ = Fin.append ![t, -t] ψ := by
    ext i; fin_cases i <;> rfl
  have hperm_c : (fun i => c * Fin.append q₁ q₂ i) ∘ σ = Fin.append ![c * t, -(c * t)] (fun i => c * ψ i) := by
    ext i
    change c * ((Fin.append q₁ q₂ ∘ σ) i) = Fin.append ![c * t, -(c * t)] (fun i => c * ψ i) i
    rw [hperm]
    fin_cases i
    · rfl
    · change c * (-t) = -(c * t); ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hq_append_c : Fin.append (fun i => c * q₁ i) (fun i => c * q₂ i) =
      fun i => c * Fin.append q₁ q₂ i := by
    ext i; fin_cases i <;> rfl
  let ePerm : (weightedSumSquares F (Fin.append ![t, -t] ψ)).IsometryEquiv
      (weightedSumSquares F (Fin.append q₁ q₂)) :=
    (isometryEquiv_cast hperm.symm).trans (isometryEquiv_reindex σ (Fin.append q₁ q₂))
  let ePerm_c : (weightedSumSquares F (Fin.append ![c * t, -(c * t)] (fun i => c * ψ i))).IsometryEquiv
      (weightedSumSquares F (Fin.append (fun i => c * q₁ i) (fun i => c * q₂ i))) :=
    (isometryEquiv_cast hperm_c.symm).trans
      ((isometryEquiv_reindex σ (fun i => c * Fin.append q₁ q₂ i)).trans (isometryEquiv_cast hq_append_c.symm))
  let eHyp_ct : (weightedSumSquares F (Fin.append ![(1 : F), -1] (fun i => c * ψ i))).IsometryEquiv
      (weightedSumSquares F (Fin.append ![c * t, -(c * t)] (fun i => c * ψ i))) :=
    isometryEquiv_append (isometryEquiv_hyperbolic_scale (mul_ne_zero hc_ne ht_ne)).symm (IsometryEquiv.refl _)
  let eHyp_t : (weightedSumSquares F (Fin.append ![t, -t] ψ)).IsometryEquiv
      (weightedSumSquares F (Fin.append ![(1 : F), -1] ψ)) :=
    isometryEquiv_append (isometryEquiv_hyperbolic_scale ht_ne) (IsometryEquiv.refl _)
  let eBig : (weightedSumSquares F (Fin.append ![(1 : F), -1] (fun i => c * ψ i))).IsometryEquiv
      (weightedSumSquares F (Fin.append ![(1 : F), -1] ψ)) :=
    eHyp_ct.trans (ePerm_c.trans ((isometryEquiv_append ecq₁ ecq₂).trans (ePerm.symm.trans eHyp_t)))
  have hcons_lhs : Fin.cons (1 : F) (Fin.cons (-1 : F) (fun i => c * ψ i)) =
      Fin.append ![(1 : F), -1] (fun i => c * ψ i) := by ext i; fin_cases i <;> rfl
  have hcons_rhs : Fin.append ![(1 : F), -1] ψ = Fin.cons (1 : F) (Fin.cons (-1 : F) ψ) := by
    ext i; fin_cases i <;> rfl
  let eBig' := (isometryEquiv_cast hcons_lhs).trans (eBig.trans (isometryEquiv_cast hcons_rhs))
  obtain ⟨eMid⟩ := witt_cancel_one one_ne_zero eBig'
  obtain ⟨eFinal⟩ := witt_cancel_one (neg_ne_zero.mpr one_ne_zero) eMid
  -- Step 6: Since (c • ψ) represents c * ψ 0 = δ, ψ also represents δ, contradicting ⟨-δ⟩ ⊥ ψ anisotropic!
  let v₀ : Fin 6 → F := eFinal (Pi.single 0 1)
  have hv₀ : weightedSumSquares F ψ v₀ = δ := by
    rw [eFinal.map_app]
    simp only [weightedSumSquares_apply', Fin.sum_univ_six, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 6) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 6) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 6) ≠ 0),
      Pi.single_eq_of_ne (by decide : (4 : Fin 6) ≠ 0),
      Pi.single_eq_of_ne (by decide : (5 : Fin 6) ≠ 0),
      mul_one, mul_zero, add_zero, c]
    field_simp [hψ_ne 0]
  have hcontra := hψ_aniso (Fin.cons 1 v₀) (by
    rw [weightedSumSquares_apply', Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one]
    have : ∑ i : Fin 6, ψ i * (v₀ i * v₀ i) = δ := by simpa [weightedSumSquares_apply'] using hv₀
    rw [this]; ring)
  exact one_ne_zero (congrFun hcontra 0)

end KaplanskyUInvariant

end BridgeKaplanskyUInvariant

#print axioms BridgeKaplanskyUInvariant.KaplanskyUInvariant.u_invariant_values.variants.not_five
#print axioms BridgeKaplanskyUInvariant.KaplanskyUInvariant.u_invariant_values.variants.not_seven
