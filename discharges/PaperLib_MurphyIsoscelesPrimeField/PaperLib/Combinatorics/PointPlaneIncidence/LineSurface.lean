module

public import PaperLib.Combinatorics.PointPlaneIncidence.KleinProjection
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Lines on Projective Surfaces in `ℙ³(K)`

This module develops the foundational interface between projective lines
(`Projectivization.ProjLine`) and homogeneous polynomials in `MvPolynomial (Fin 4) K`:

* `Projectivization.ProjLine.exists_basis`, `Projectivization.ProjLine.mapEquiv`,
  `Projectivization.exists_linearEquiv_skew_lines`: basis extraction and `GL₄(K)` action on lines.
* `Projectivization.VanishesOnLine` and `Projectivization.linePoly`: line vanishing and univariate
  restriction `p(T) = f(u + T v)`.
* `Projectivization.card_meets_of_not_vanishesOnLine_le`: a line not lying on a degree-`D` surface
  meets at most `D` pairwise-skew lines contained in the surface.
* `Projectivization.exists_homogeneous_vanishesOnLine`: parameter counting produces a nonzero
  homogeneous polynomial of degree `D` vanishing on a finite set `ℒ` of lines whenever
  `6 * #ℒ < (D + 3) * (D + 2)`.
* `Projectivization.exists_irreducible_factors_of_isHomogeneous`: factorization of a nonzero
  homogeneous polynomial into pairwise non-dividing irreducible homogeneous factors of total
  degree `≤ D`, covering every line in its zero locus.
* `Projectivization.card_meets_deg_one_le` and `Projectivization.card_meets_deg_two_le`: incidence
  bounds for pairwise-skew line families on planes (`deg = 1`) and irreducible quadrics (`deg = 2`).
-/

public section

open scoped Finset
open MvPolynomial

namespace Projectivization

/-! ### 1. Basis extraction, `GL₄` action, and vanishing on lines -/

section LineVanishing

variable {K : Type*} [Field K]

/-- Every projective line in `ℙ³(K)` is spanned by two linearly independent vectors. -/
theorem ProjLine.exists_basis (L : ProjLine K) :
    ∃ (u v : Fin 4 → K) (h : LinearIndependent K ![u, v]), L = ProjLine.ofBasis h := by
  let b : Module.Basis (Fin 2) K L.1 := Module.finBasisOfFinrankEq K L.1 L.2
  let u : Fin 4 → K := (b 0).1
  let v : Fin 4 → K := (b 1).1
  have hli : LinearIndependent K ![u, v] := by
    have h1 : LinearIndependent K (fun i : Fin 2 ↦ (b i).1) :=
      b.linearIndependent.map' L.1.subtype (Submodule.ker_subtype L.1)
    have heq : (fun i : Fin 2 ↦ (b i).1) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h1
  refine ⟨u, v, hli, Subtype.ext ?_⟩
  change L.1 = Submodule.span K (Set.range ![u, v])
  apply le_antisymm
  · intro x hx
    have hrepr := b.sum_repr ⟨x, hx⟩
    have hx_eq : x = (b.repr ⟨x, hx⟩ 0) • u + (b.repr ⟨x, hx⟩ 1) • v := by
      have h1 : (∑ i : Fin 2, (b.repr ⟨x, hx⟩ i) • (b i).1) = x := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hrepr
      simpa [Fin.sum_univ_two, u, v] using h1.symm
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (b 0).2
    · exact (b 1).2

/-- Action of a linear equivalence `e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)` on projective lines. -/
noncomputable def ProjLine.mapEquiv (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (L : ProjLine K) :
    ProjLine K :=
  ⟨L.1.map e.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq, L.2]⟩

@[simp]
lemma ProjLine.mem_mapEquiv_iff (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (L : ProjLine K)
    {x : Fin 4 → K} : x ∈ (L.mapEquiv e).1 ↔ e.symm x ∈ L.1 := by
  change x ∈ L.1.map e.toLinearMap ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨e.symm x, h, by simp⟩

@[simp]
lemma ProjLine.mapEquiv_symm (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (L : ProjLine K) :
    (L.mapEquiv e).mapEquiv e.symm = L := by
  ext x; simp

@[simp]
lemma ProjLine.mapEquiv_refl (L : ProjLine K) :
    L.mapEquiv (LinearEquiv.refl K (Fin 4 → K)) = L := by
  ext x; simp

lemma ProjLine.mapEquiv_injective (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) :
    Function.Injective (ProjLine.mapEquiv e) := fun L₁ L₂ h ↦ by
  have := congrArg (ProjLine.mapEquiv e.symm) h
  simpa using this

@[simp]
lemma ProjLine.meets_mapEquiv_iff (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (L₁ L₂ : ProjLine K) :
    (L₁.mapEquiv e).Meets (L₂.mapEquiv e) ↔ L₁.Meets L₂ := by
  simp only [ProjLine.meets_iff_exists_ne_zero, ProjLine.mem_mapEquiv_iff]
  constructor
  · rintro ⟨v, hv0, h1, h2⟩
    exact ⟨e.symm v, (map_ne_zero_iff e.symm (LinearEquiv.injective _)).mpr hv0, h1, h2⟩
  · rintro ⟨v, hv0, h1, h2⟩
    refine ⟨e v, (map_ne_zero_iff e (LinearEquiv.injective _)).mpr hv0, ?_, ?_⟩
    · simpa using h1
    · simpa using h2

/-- A polynomial `f ∈ K[X₀, X₁, X₂, X₃]` vanishes on a projective line `L` if `f(v) = 0` for all
vectors `v ∈ L.1`. -/
def VanishesOnLine (f : MvPolynomial (Fin 4) K) (L : ProjLine K) : Prop :=
  ∀ v ∈ L.1, MvPolynomial.eval v f = 0

lemma vanishesOnLine_iff {f : MvPolynomial (Fin 4) K} {L : ProjLine K} :
    VanishesOnLine f L ↔ ∀ v ∈ L.1, MvPolynomial.eval v f = 0 := Iff.rfl

@[simp]
lemma vanishesOnLine_zero (L : ProjLine K) : VanishesOnLine (0 : MvPolynomial (Fin 4) K) L :=
  fun _ _ ↦ by simp

lemma vanishesOnLine_of_dvd {f g : MvPolynomial (Fin 4) K} {L : ProjLine K} (hd : g ∣ f)
    (hg : VanishesOnLine g L) : VanishesOnLine f L := by
  obtain ⟨q, rfl⟩ := hd
  intro v hv
  rw [map_mul, hg v hv, zero_mul]

/-- The matrix linear equivalence induced by `e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)` satisfies
`VanishesOnLine (linearSubst (toMatrix' e.symm) f) (L.mapEquiv e) ↔ VanishesOnLine f L`. -/
lemma vanishesOnLine_linearSubst_symm_iff (e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K))
    (f : MvPolynomial (Fin 4) K) (L : ProjLine K) :
    VanishesOnLine (MvPolynomial.linearSubst (LinearMap.toMatrix' e.symm.toLinearMap) f)
      (L.mapEquiv e) ↔ VanishesOnLine f L := by
  have hmul : ∀ v : Fin 4 → K, (LinearMap.toMatrix' e.symm.toLinearMap).mulVec v = e.symm v :=
    fun v ↦ LinearMap.toMatrix'_mulVec e.symm.toLinearMap v
  constructor
  · intro h w hw
    have h0 := h (e w) (by simp [hw])
    rw [MvPolynomial.eval_linearSubst, hmul, e.symm_apply_apply] at h0
    exact h0
  · intro h v hv
    rw [ProjLine.mem_mapEquiv_iff] at hv
    rw [MvPolynomial.eval_linearSubst, hmul]
    exact h (e.symm v) hv

/-- Construct a linear equivalence `e` sending two skew lines `L₁, L₂` to `{x₂ = x₃ = 0}` and
`{x₀ = x₁ = 0}`. -/
theorem exists_linearEquiv_skew_lines {L₁ L₂ : ProjLine K} (hskew : ¬ L₁.Meets L₂) :
    ∃ e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K),
      (∀ x, x ∈ (L₁.mapEquiv e).1 ↔ x 2 = 0 ∧ x 3 = 0) ∧
      (∀ x, x ∈ (L₂.mapEquiv e).1 ↔ x 0 = 0 ∧ x 1 = 0) := by
  obtain ⟨u₁, u₂, hu, rfl⟩ := L₁.exists_basis
  obtain ⟨w₁, w₂, hw, rfl⟩ := L₂.exists_basis
  let vecs : Fin 4 → Fin 4 → K := ![u₁, u₂, w₁, w₂]
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 • u₁ + c 1 • u₂) + (c 2 • w₁ + c 3 • w₂) = 0 := by
      simpa [Fin.sum_univ_four, vecs, add_assoc] using hc
    have hu_mem : c 0 • u₁ + c 1 • u₂ ∈ (ProjLine.ofBasis hu).1 :=
      (ProjLine.mem_ofBasis_iff hu).mpr ⟨c 0, c 1, rfl⟩
    have hw_mem : c 0 • u₁ + c 1 • u₂ ∈ (ProjLine.ofBasis hw).1 := by
      have heq : c 0 • u₁ + c 1 • u₂ = (-c 2) • w₁ + (-c 3) • w₂ := by
        rw [neg_smul, neg_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_left hsum
      exact (ProjLine.mem_ofBasis_iff hw).mpr ⟨-c 2, -c 3, heq.symm⟩
    have h0 : c 0 • u₁ + c 1 • u₂ = 0 := by
      by_contra hne
      exact hskew (ProjLine.meets_iff_exists_ne_zero.mpr ⟨_, hne, hu_mem, hw_mem⟩)
    have h0' : c 2 • w₁ + c 3 • w₂ = 0 := by rw [h0, zero_add] at hsum; exact hsum
    have hc01 := Fintype.linearIndependent_iff.mp hu ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using h0)
    have hc23 := Fintype.linearIndependent_iff.mp hw ![c 2, c 3]
      (by simpa [Fin.sum_univ_two] using h0')
    intro i; fin_cases i
    · exact hc01 0
    · exact hc01 1
    · exact hc23 0
    · exact hc23 1
  let B : Module.Basis (Fin 4) K (Fin 4 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  let e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) := B.equivFun
  have he_vecs : ∀ i : Fin 4, e (vecs i) = Pi.single i 1 := fun i ↦ by
    have hBi : vecs i = B i := by simp [B]
    rw [hBi]; ext j; simp [e, Pi.single_apply, eq_comm]
  refine ⟨e, ?_, ?_⟩
  · intro x
    rw [ProjLine.mem_mapEquiv_iff, ProjLine.mem_ofBasis_iff hu]
    constructor
    · rintro ⟨s, t, hst⟩
      have hx : x = e (s • u₁ + t • u₂) := by rw [hst, e.apply_symm_apply]
      rw [hx, map_add, map_smul, map_smul]
      have h0 : e u₁ = Pi.single 0 1 := he_vecs 0
      have h1 : e u₂ = Pi.single 1 1 := he_vecs 1
      simp [h0, h1]
    · rintro ⟨hx2, hx3⟩
      refine ⟨x 0, x 1, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, map_add, map_smul, map_smul,
        show e u₁ = Pi.single 0 1 from he_vecs 0, show e u₂ = Pi.single 1 1 from he_vecs 1]
      ext i; fin_cases i <;> simp [hx2, hx3]
  · intro x
    rw [ProjLine.mem_mapEquiv_iff, ProjLine.mem_ofBasis_iff hw]
    constructor
    · rintro ⟨s, t, hst⟩
      have hx : x = e (s • w₁ + t • w₂) := by rw [hst, e.apply_symm_apply]
      rw [hx, map_add, map_smul, map_smul]
      have h2 : e w₁ = Pi.single 2 1 := he_vecs 2
      have h3 : e w₂ = Pi.single 3 1 := he_vecs 3
      simp [h2, h3]
    · rintro ⟨hx0, hx1⟩
      refine ⟨x 2, x 3, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, map_add, map_smul, map_smul,
        show e w₁ = Pi.single 2 1 from he_vecs 2, show e w₂ = Pi.single 3 1 from he_vecs 3]
      ext i; fin_cases i <;> simp [hx0, hx1]

/-- Univariate restriction `p(T) = f(u + T v)` of `f ∈ K[X₀, X₁, X₂, X₃]` to a line spanned by
`u, v`. -/
noncomputable def linePoly (u v : Fin 4 → K) : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 4 ↦ Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)

@[simp]
lemma eval_linePoly (u v : Fin 4 → K) (f : MvPolynomial (Fin 4) K) (t : K) :
    (linePoly u v f).eval t = MvPolynomial.eval (u + t • v) f := by
  rw [linePoly, MvPolynomial.eval_aeval_C_add_C_mul_X]

lemma natDegree_linePoly_le {D : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous D)
    (u v : Fin 4 → K) : (linePoly u v f).natDegree ≤ D := by
  have h1 := MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le f (RingHom.id K) u v
  exact h1.trans hf.totalDegree_le

lemma coeff_linePoly_top {D : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous D)
    (u v : Fin 4 → K) : (linePoly u v f).coeff D = MvPolynomial.eval v f := by
  have h1 := MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le f (RingHom.id K) u v
    hf.totalDegree_le
  have hcomp : homogeneousComponent D f = f := MvPolynomial.homogeneousComponent_eq_self hf
  simpa [linePoly, MvPolynomial.aeval_def, MvPolynomial.eval_eq', hcomp] using h1

lemma vanishesOnLine_iff_linePoly_eq_zero [Infinite K] {D : ℕ} {f : MvPolynomial (Fin 4) K}
    (hf : f.IsHomogeneous D) {u v : Fin 4 → K} (h : LinearIndependent K ![u, v]) :
    VanishesOnLine f (ProjLine.ofBasis h) ↔ linePoly u v f = 0 := by
  constructor
  · intro hvan; apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.univ) (fun t _ ↦ ?_) Set.infinite_univ
    change (linePoly u v f).eval t = 0
    rw [eval_linePoly]
    exact hvan (u + t • v) ((ProjLine.mem_ofBasis_iff h).mpr ⟨1, t, by simp⟩)
  · intro hp x hx
    obtain ⟨s, t, rfl⟩ := (ProjLine.mem_ofBasis_iff h).mp hx
    rcases eq_or_ne s 0 with rfl | hs0
    · have hv0 : MvPolynomial.eval v f = 0 := by
        rw [← coeff_linePoly_top hf u v, hp, Polynomial.coeff_zero]
      have heq : (0 : K) • u + t • v = t • v := by simp
      rw [heq, hf.eval_smul, hv0, mul_zero]
    · have heq : s • u + t • v = s • (u + (s⁻¹ * t) • v) := by
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ hs0]
      rw [heq, hf.eval_smul, ← eval_linePoly, hp, Polynomial.eval_zero, mul_zero]

private lemma eq_C_of_isHomogeneous_zero {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  apply MvPolynomial.ext
  intro s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs0
  · subst hs0; rfl
  · by_contra hne
    have hdeg := hf hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    apply hs0; ext i
    have hle : s i ≤ ∑ j : Fin 4, s j :=
      Finset.single_le_sum (f := fun j : Fin 4 ↦ s j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hi : s i = 0 := by omega
    exact hi.symm

private lemma exists_basis_with_right {L : ProjLine K} {v : Fin 4 → K}
    (hvL : v ∈ L.1) (hv0 : v ≠ 0) :
    ∃ (u : Fin 4 → K) (h : LinearIndependent K ![u, v]), L = ProjLine.ofBasis h := by
  obtain ⟨u₀, v₀, h₀, rfl⟩ := L.exists_basis
  obtain ⟨s, t, rfl⟩ := (ProjLine.mem_ofBasis_iff h₀).mp hvL
  have hspan_eq {u : Fin 4 → K} (hu : u ∈ (ProjLine.ofBasis h₀).1)
      (hli : LinearIndependent K ![u, s • u₀ + t • v₀]) :
      ProjLine.ofBasis h₀ = ProjLine.ofBasis hli := by
    apply Subtype.ext
    have hle : (ProjLine.ofBasis hli).1 ≤ (ProjLine.ofBasis h₀).1 := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hu
      · exact (ProjLine.mem_ofBasis_iff h₀).mpr ⟨s, t, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [(ProjLine.ofBasis hli).2, (ProjLine.ofBasis h₀).2])).symm
  by_cases hs : s = 0
  · subst hs
    have ht0 : t ≠ 0 := fun ht ↦ hv0 (by simp [ht])
    have hli : LinearIndependent K ![u₀, (0 : K) • u₀ + t • v₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • u₀ + (c 1 * t) • v₀ = 0 := by
        simpa [Fin.sum_univ_two, smul_smul] using hc
      have h01 := Fintype.linearIndependent_iff.mp h₀ ![c 0, c 1 * t]
        (by simpa [Fin.sum_univ_two] using hsum)
      intro i; fin_cases i
      · exact h01 0
      · exact (mul_eq_zero.mp (h01 1)).resolve_right ht0
    exact ⟨u₀, hli, hspan_eq (ProjLine.mem_ofBasis_left h₀) hli⟩
  · have hli : LinearIndependent K ![v₀, s • u₀ + t • v₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : (c 1 * s) • u₀ + (c 0 + c 1 * t) • v₀ = 0 := by
        have h1 : c 0 • v₀ + c 1 • (s • u₀ + t • v₀) = 0 := by
          simpa [Fin.sum_univ_two] using hc
        rw [smul_add, smul_smul, smul_smul] at h1
        have h2 : (c 1 * s) • u₀ + (c 0 • v₀ + (c 1 * t) • v₀) = 0 := by
          rw [← h1]; abel
        rwa [← add_smul] at h2
      have h01 := Fintype.linearIndependent_iff.mp h₀ ![c 1 * s, c 0 + c 1 * t]
        (by simpa [Fin.sum_univ_two] using hsum)
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (h01 0)).resolve_right hs
      have hc0 : c 0 = 0 := by simpa [hc1] using h01 1
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    exact ⟨v₀, hli, hspan_eq (ProjLine.mem_ofBasis_right h₀) hli⟩

/-- If a homogeneous polynomial `f` of degree `D` does not vanish on a line `L`, then `L` meets at
most `D` lines from any pairwise-skew family `ℬ` of lines on which `f` vanishes. -/
theorem card_meets_of_not_vanishesOnLine_le {D : ℕ} {f : MvPolynomial (Fin 4) K}
    (hf : f.IsHomogeneous D) {L : ProjLine K} (hL : ¬ VanishesOnLine f L)
    (ℬ : Finset (ProjLine K))
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (hℬ_van : ∀ M ∈ ℬ, VanishesOnLine f M)
    [DecidablePred fun M : ProjLine K ↦ L.Meets M] :
    #{M ∈ ℬ | L.Meets M} ≤ D := by
  classical
  have hex_ne : ∃ v ∈ L.1, MvPolynomial.eval v f ≠ 0 := by
    by_contra hall; push Not at hall; exact hL hall
  obtain ⟨v, hvL, hv_ne⟩ := hex_ne
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have hfc : f = MvPolynomial.C (f.coeff 0) := eq_C_of_isHomogeneous_zero hf
    have hc0 : f.coeff 0 ≠ 0 := by rw [hfc] at hv_ne; simpa using hv_ne
    have hempty : {M ∈ ℬ | L.Meets M} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      have hMvan := hℬ_van M (Finset.mem_filter.mp hM).1
      have h0 := hMvan 0 M.1.zero_mem
      rw [hfc] at h0
      exact hc0 (by simpa using h0)
    simp [hempty]
  have hv0 : v ≠ 0 := fun h0 ↦ hv_ne <| by
    simpa [h0, zero_pow hDpos.ne'] using hf.eval_smul (0 : K) (0 : Fin 4 → K)
  obtain ⟨u, hli, rfl⟩ := exists_basis_with_right hvL hv0
  let p : Polynomial K := linePoly u v f
  have hp_ne : p ≠ 0 := fun hp0 ↦ hv_ne <| by
    have htop := coeff_linePoly_top hf u v
    change p.coeff D = _ at htop
    rw [← htop, hp0, Polynomial.coeff_zero]
  have hroot_exists : ∀ M ∈ {M ∈ ℬ | (ProjLine.ofBasis hli).Meets M},
      ∃ t : K, u + t • v ∈ M.1 ∧ p.IsRoot t := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨w, hw0, hwL, hwM⟩ := ProjLine.meets_iff_exists_ne_zero.mp hM.2
    obtain ⟨s, t, rfl⟩ := (ProjLine.mem_ofBasis_iff hli).mp hwL
    have hs0 : s ≠ 0 := by
      rintro rfl
      have ht0 : t ≠ 0 := fun ht ↦ hw0 (by simp [ht])
      have hvM : v ∈ M.1 := by
        have h1 : t • v ∈ M.1 := by simpa using hwM
        simpa [inv_smul_smul₀ ht0] using M.1.smul_mem t⁻¹ h1
      exact hv_ne (hℬ_van M hM.1 v hvM)
    refine ⟨s⁻¹ * t, ?_, ?_⟩
    · have h1 : s⁻¹ • (s • u + t • v) = u + (s⁻¹ * t) • v := by
        rw [smul_add, inv_smul_smul₀ hs0, smul_smul]
      rw [← h1]
      exact M.1.smul_mem s⁻¹ hwM
    · rw [Polynomial.IsRoot.def, eval_linePoly]
      have h1 : s⁻¹ • (s • u + t • v) = u + (s⁻¹ * t) • v := by
        rw [smul_add, inv_smul_smul₀ hs0, smul_smul]
      exact hℬ_van M hM.1 _ (h1 ▸ M.1.smul_mem s⁻¹ hwM)
  let S := {M ∈ ℬ | (ProjLine.ofBasis hli).Meets M}
  choose tVal htMem htRoot using fun (M : S) ↦ hroot_exists M.1 M.2
  have hinj : Function.Injective tVal := fun M₁ M₂ hEq ↦ by
    apply Subtype.ext
    by_contra hne
    have hmeet : M₁.1.Meets M₂.1 := by
      refine ProjLine.meets_iff_exists_ne_zero.mpr ⟨u + tVal M₁ • v, ?_, htMem M₁, hEq ▸ htMem M₂⟩
      intro h0
      have := Fintype.linearIndependent_iff.mp hli ![1, tVal M₁]
        (by simpa [Fin.sum_univ_two] using h0) 0
      exact one_ne_zero this
    exact hℬ_skew M₁.1 (Finset.mem_filter.mp M₁.2).1 M₂.1 (Finset.mem_filter.mp M₂.2).1 hne hmeet
  have hmem_roots : ∀ M : S, tVal M ∈ p.roots.toFinset := fun M ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (htRoot M))
  have hcard1 : Fintype.card S ≤ p.roots.toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun M ↦ ⟨tVal M, hmem_roots M⟩)
      (fun M₁ M₂ h ↦ hinj (congrArg Subtype.val h))
  calc #{M ∈ ℬ | (ProjLine.ofBasis hli).Meets M}
      = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ p.roots.toFinset.card := hcard1
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ D := natDegree_linePoly_le hf u v

end LineVanishing

/-! ### 2. Parameter counting for homogeneous surfaces containing a set of lines -/

section ParameterCounting

variable {K : Type*} [Field K]

private def monomTriples (D : ℕ) : Finset (Fin (D + 1) × Fin (D + 1) × Fin (D + 1)) :=
  Finset.univ.filter fun t ↦ t.1.1 + t.2.1.1 + t.2.2.1 ≤ D

private lemma card_pairs_sum_eq (m : ℕ) :
    2 * #(Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1.1 + p.2.1 ≤ m) =
      (m + 2) * (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let S := Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦ p.1.1 + p.2.1 ≤ m + 1
    let S_lt := S.filter fun p ↦ p.1.1 + p.2.1 ≤ m
    let S_eq := S.filter fun p ↦ p.1.1 + p.2.1 = m + 1
    have hdisj : Disjoint S_lt S_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : S = S_lt ∪ S_eq := by
      ext p; simp only [S_lt, S_eq, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    have hcard_lt : #S_lt =
        #(Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1.1 + p.2.1 ≤ m) := by
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.1.1, by simp [S_lt, S] at hp; omega⟩,
          ⟨p.2.1, by simp [S_lt, S] at hp; omega⟩)) ?_ ?_ ?_
      · intro p hp; simp only [S_lt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by ext <;> rfl⟩
        simp only [S_lt, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        omega
    have hcard_eq : #S_eq = m + 2 := by
      have hbij : #S_eq = #(Finset.univ : Finset (Fin (m + 2))) := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [S_eq, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (Fin.ext (by omega))
        · intro i _
          refine ⟨(i, ⟨m + 1 - i.1, by omega⟩), ?_, rfl⟩
          simp only [S_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simpa using hbij
    have hadd : #S = #S_lt + #S_eq := by rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [show #(Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦ p.1.1 + p.2.1 ≤ m + 1) =
      #S from rfl, hadd, hcard_lt, hcard_eq]
    linarith

private lemma six_mul_card_monomTriples (D : ℕ) :
    6 * #(monomTriples D) = (D + 3) * (D + 2) * (D + 1) := by
  induction D with
  | zero => decide
  | succ D ih =>
    let S := monomTriples (D + 1)
    let S_lt := S.filter fun t ↦ t.1.1 + t.2.1.1 + t.2.2.1 ≤ D
    let S_eq := S.filter fun t ↦ t.1.1 + t.2.1.1 + t.2.2.1 = D + 1
    have hdisj : Disjoint S_lt S_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : S = S_lt ∪ S_eq := by
      ext t; simp only [S_lt, S_eq, S, monomTriples, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    have hcard_lt : #S_lt = #(monomTriples D) := by
      refine Finset.card_bij
        (fun t ht ↦ (⟨t.1.1, by simp [S_lt, S, monomTriples] at ht; omega⟩,
          ⟨t.2.1.1, by simp [S_lt, S, monomTriples] at ht; omega⟩,
          ⟨t.2.2.1, by simp [S_lt, S, monomTriples] at ht; omega⟩)) ?_ ?_ ?_
      · intro t ht; simp only [S_lt, S, monomTriples, Finset.mem_filter, Finset.mem_univ,
          true_and] at ht ⊢
        exact ht.2
      · intro t₁ _ t₂ _ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
      · intro q hq
        simp only [monomTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.1.castSucc, q.2.1.castSucc, q.2.2.castSucc), ?_, by ext <;> rfl⟩
        simp only [S_lt, S, monomTriples, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_castSucc]
        omega
    have hcard_eq : 2 * #S_eq = (D + 3) * (D + 2) := by
      have hbij : #S_eq =
          #(Finset.univ.filter fun p : Fin (D + 2) × Fin (D + 2) ↦ p.1.1 + p.2.1 ≤ D + 1) := by
        refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1)) ?_ ?_ ?_
        · intro t ht
          simp only [S_eq, S, monomTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          omega
        · intro t₁ ht₁ t₂ ht₂ h
          simp only [S_eq, S, monomTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2 (Fin.ext (by omega)))
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨(p.1, p.2, ⟨D + 1 - p.1.1 - p.2.1, by omega⟩), ?_, rfl⟩
          simp only [S_eq, S, monomTriples, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij]
      exact card_pairs_sum_eq (D + 1)
    have hadd : #S = #S_lt + #S_eq := by rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hS : #(monomTriples (D + 1)) = #S := rfl
    rw [hS, hadd, hcard_lt]
    linarith

private noncomputable def tripleToFinsupp (D : ℕ) (t : monomTriples D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![t.1.1.1, t.1.2.1.1, t.1.2.2.1, D - t.1.1.1 - t.1.2.1.1 - t.1.2.2.1]

private lemma tripleToFinsupp_apply (D : ℕ) (t : monomTriples D) (i : Fin 4) :
    tripleToFinsupp D t i =
      ![t.1.1.1, t.1.2.1.1, t.1.2.2.1, D - t.1.1.1 - t.1.2.1.1 - t.1.2.2.1] i := rfl

private lemma tripleToFinsupp_weight (D : ℕ) (t : monomTriples D) :
    (Finsupp.weight 1) (tripleToFinsupp D t) = D := by
  have ht : t.1.1.1 + t.1.2.1.1 + t.1.2.2.1 ≤ D := (Finset.mem_filter.mp t.2).2
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  change t.1.1.1 + t.1.2.1.1 + t.1.2.2.1 + (D - t.1.1.1 - t.1.2.1.1 - t.1.2.2.1) = D
  omega

private lemma tripleToFinsupp_injective (D : ℕ) : Function.Injective (tripleToFinsupp D) := by
  intro t₁ t₂ h
  apply Subtype.ext
  have h0 : tripleToFinsupp D t₁ 0 = tripleToFinsupp D t₂ 0 := congrArg (fun f ↦ f 0) h
  have h1 : tripleToFinsupp D t₁ 1 = tripleToFinsupp D t₂ 1 := congrArg (fun f ↦ f 1) h
  have h2 : tripleToFinsupp D t₁ 2 = tripleToFinsupp D t₂ 2 := congrArg (fun f ↦ f 2) h
  simp only [tripleToFinsupp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1 h2
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

private lemma exists_triple_of_weight_eq {D : ℕ} {s : Fin 4 →₀ ℕ}
    (hs : (Finsupp.weight 1) s = D) :
    ∃ t : monomTriples D, tripleToFinsupp D t = s := by
  have hsum : s 0 + s 1 + s 2 + s 3 = D := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four] at hs
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hs
    omega
  let t0 : Fin (D + 1) × Fin (D + 1) × Fin (D + 1) :=
    (⟨s 0, by omega⟩, ⟨s 1, by omega⟩, ⟨s 2, by omega⟩)
  have ht0 : t0 ∈ monomTriples D := by
    simp only [monomTriples, Finset.mem_filter, Finset.mem_univ, true_and, t0]; omega
  refine ⟨⟨t0, ht0⟩, ?_⟩
  ext i
  rw [tripleToFinsupp_apply]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change D - s 0 - s 1 - s 2 = s 3; omega

/-- Dimension of the space of homogeneous degree-`D` polynomials in 4 variables:
`6 * dim (homogeneousSubmodule (Fin 4) K D) = (D + 3)(D + 2)(D + 1)`. -/
theorem six_mul_finrank_homogeneousSubmodule_fin4 (D : ℕ) :
    6 * Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 4) K D) =
      (D + 3) * (D + 2) * (D + 1) := by
  let v : monomTriples D → MvPolynomial.homogeneousSubmodule (Fin 4) K D :=
    fun t ↦ ⟨MvPolynomial.monomial (tripleToFinsupp D t) (1 : K),
      MvPolynomial.isHomogeneous_monomial (1 : K)
        (by rw [Finsupp.degree_eq_weight_one]; exact tripleToFinsupp_weight D t)⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have h0 := congrArg (fun p : MvPolynomial.homogeneousSubmodule (Fin 4) K D ↦
      p.1.coeff (tripleToFinsupp D t)) hc
    simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, v,
      MvPolynomial.coeff_monomial] at h0
    have hzero : (0 : MvPolynomial (Fin 4) K).coeff (tripleToFinsupp D t) = 0 := by
      simp [AddMonoidAlgebra.coeff_zero]
    rw [hzero] at h0
    rw [Finset.sum_eq_single t] at h0
    · simpa using h0
    · intro t' _ hne
      have : tripleToFinsupp D t' ≠ tripleToFinsupp D t := (tripleToFinsupp_injective D).ne hne
      simp [this]
    · intro hnot; exact (hnot (Finset.mem_univ t)).elim
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ _
    have hpeq : p = ∑ s ∈ p.support, p.coeff s • MvPolynomial.monomial s (1 : K) := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hsub' : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) K D) =
        ∑ s ∈ p.support.attach, p.coeff s.1 •
          ⟨MvPolynomial.monomial s.1 (1 : K),
            MvPolynomial.isHomogeneous_monomial (1 : K)
              (by rw [Finsupp.degree_eq_weight_one]
                  exact hp (MvPolynomial.mem_support_iff.mp s.2))⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp_rw [SetLike.val_smul]
      rw [Finset.sum_attach p.support (fun s ↦ p.coeff s • MvPolynomial.monomial s (1 : K))]
      exact hpeq
    rw [hsub']
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨t, ht⟩ := exists_triple_of_weight_eq (hp (MvPolynomial.mem_support_iff.mp s.2))
    refine Submodule.subset_span ⟨t, Subtype.ext ?_⟩
    simp [v, ht]
  let B : Module.Basis (monomTriples D) K (MvPolynomial.homogeneousSubmodule (Fin 4) K D) :=
    Module.Basis.mk hli (by rw [hspan])
  rw [Module.finrank_eq_card_basis B, Fintype.card_coe]
  exact six_mul_card_monomTriples D

/-- **Parameter counting for lines in `ℙ³(K)`.** If `ℒ` is a finite set of projective lines and
`6 * #ℒ < (D + 3) * (D + 2)`, then there exists a nonzero homogeneous polynomial of degree `D`
vanishing on every line in `ℒ`. -/
theorem exists_homogeneous_vanishesOnLine [Infinite K] (ℒ : Finset (ProjLine K)) (D : ℕ)
    (hD : 6 * #ℒ < (D + 3) * (D + 2)) :
    ∃ f : MvPolynomial (Fin 4) K,
      f ≠ 0 ∧ f.IsHomogeneous D ∧ ∀ L ∈ ℒ, VanishesOnLine f L := by
  classical
  let V := MvPolynomial.homogeneousSubmodule (Fin 4) K D
  have hfinV : Module.Finite K V :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 4) (R := K) D)
  choose uL vL hliL hEqL using fun L : ℒ ↦ L.1.exists_basis
  let Φ : V →ₗ[K] (ℒ → Fin (D + 1) → K) :=
    { toFun := fun f L k ↦ (linePoly (uL L) (vL L) f.1).coeff k.1
      map_add' := fun f g ↦ by ext L k; simp [map_add]
      map_smul' := fun c f ↦ by ext L k; simp [map_smul] }
  have hlt : Module.finrank K (ℒ → Fin (D + 1) → K) < Module.finrank K V := by
    have hcod : Module.finrank K (ℒ → Fin (D + 1) → K) = #ℒ * (D + 1) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Module.finrank_fin_fun, smul_eq_mul]
    have hdom : 6 * Module.finrank K V = (D + 3) * (D + 2) * (D + 1) :=
      six_mul_finrank_homogeneousSubmodule_fin4 (K := K) D
    have hmul : 6 * (#ℒ * (D + 1)) < (D + 3) * (D + 2) * (D + 1) := by
      calc 6 * (#ℒ * (D + 1)) = (6 * #ℒ) * (D + 1) := by ring
        _ < ((D + 3) * (D + 2)) * (D + 1) := Nat.mul_lt_mul_of_pos_right hD (Nat.succ_pos D)
    rw [hcod]
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero] at hrk
    have hle : Module.finrank K (LinearMap.range Φ) ≤ Module.finrank K (ℒ → Fin (D + 1) → K) :=
      Submodule.finrank_le (LinearMap.range Φ)
    omega
  obtain ⟨f, hfker, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨f.1, fun h0 ↦ hfne (Subtype.ext h0), f.2, fun L hL ↦ ?_⟩
  have hLeq : L = ProjLine.ofBasis (hliL ⟨L, hL⟩) := hEqL ⟨L, hL⟩
  rw [hLeq, vanishesOnLine_iff_linePoly_eq_zero f.2 (hliL ⟨L, hL⟩)]
  ext k
  by_cases hk : k < D + 1
  · have := congrFun (congrFun hfker ⟨L, hL⟩) ⟨k, hk⟩
    simpa [Φ] using this
  · rw [Polynomial.coeff_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_linePoly_le f.2 (uL ⟨L, hL⟩) (vL ⟨L, hL⟩)) (by omega)

end ParameterCounting

/-! ### 3. Factorization of homogeneous polynomials into distinct irreducibles -/

section HomogeneousFactorization

variable {K : Type*} [Field K]

lemma vanishesOnLine_mul_iff [Infinite K] {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin 4) K}
    (hf₁ : f₁.IsHomogeneous d₁) (hf₂ : f₂.IsHomogeneous d₂) (L : ProjLine K) :
    VanishesOnLine (f₁ * f₂) L ↔ VanishesOnLine f₁ L ∨ VanishesOnLine f₂ L := by
  obtain ⟨u, v, hli, rfl⟩ := L.exists_basis
  rw [vanishesOnLine_iff_linePoly_eq_zero (hf₁.mul hf₂) hli,
    vanishesOnLine_iff_linePoly_eq_zero hf₁ hli,
    vanishesOnLine_iff_linePoly_eq_zero hf₂ hli,
    map_mul, mul_eq_zero]

/-- Any nonzero homogeneous polynomial `f` of degree `D` over an infinite field `K` admits a finite
set `G` of pairwise non-dividing irreducible homogeneous factors of total degree `≤ D` covering all
lines on which `f` vanishes. -/
theorem exists_irreducible_factors_of_isHomogeneous [Infinite K] :
    ∀ (D : ℕ) (f : MvPolynomial (Fin 4) K), f ≠ 0 → f.IsHomogeneous D →
      ∃ G : Finset (MvPolynomial (Fin 4) K),
        (∀ g ∈ G, Irreducible g ∧ g.IsHomogeneous g.totalDegree ∧ 1 ≤ g.totalDegree) ∧
        (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ (g₁ ∣ g₂)) ∧
        (∑ g ∈ G, g.totalDegree ≤ D) ∧
        (∀ L : ProjLine K, VanishesOnLine f L → ∃ g ∈ G, VanishesOnLine g L) := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro f hf0 hf_hom
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · refine ⟨∅, by simp, by simp, by simp, fun L hvan ↦ ?_⟩
      have hfc : f = MvPolynomial.C (f.coeff 0) := eq_C_of_isHomogeneous_zero hf_hom
      have hc0 : f.coeff 0 ≠ 0 := by rw [hfc] at hf0; simpa using hf0
      have h0 := hvan 0 L.1.zero_mem
      rw [hfc] at h0
      exact (hc0 (by simpa using h0)).elim
    by_cases hIrr : Irreducible f
    · have htot : f.totalDegree = D := hf_hom.totalDegree hf0
      refine ⟨{f}, ?_, ?_, ?_, fun L hvan ↦ ⟨f, Finset.mem_singleton_self f, hvan⟩⟩
      · intro g hg
        rw [Finset.mem_singleton.mp hg]
        exact ⟨hIrr, htot ▸ hf_hom, by omega⟩
      · intro g₁ hg₁ g₂ hg₂ hne
        rw [Finset.mem_singleton.mp hg₁, Finset.mem_singleton.mp hg₂] at hne
        exact (hne rfl).elim
      · simp [htot]
    · have hnu : ¬ IsUnit f := by
        intro hu
        have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hf0).mp hu
        have htot := hf_hom.totalDegree hf0
        omega
      have hex_fac : ∃ f₁ f₂ : MvPolynomial (Fin 4) K, f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ := by
        by_contra hall
        push Not at hall
        apply hIrr
        refine ⟨hnu, fun a b hab ↦ ?_⟩
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · exact Or.inr (hall a b hab ha)
      obtain ⟨f₁, f₂, rfl, hnu₁, hnu₂⟩ := hex_fac
      have hf₁0 : f₁ ≠ 0 := left_ne_zero_of_mul hf0
      have hf₂0 : f₂ ≠ 0 := right_ne_zero_of_mul hf0
      have hhom₁ : f₁.IsHomogeneous f₁.totalDegree := hf_hom.of_mul_left hf₂0
      have hhom₂ : f₂.IsHomogeneous f₂.totalDegree := hf_hom.of_mul_right hf₁0
      have hd₁_pos : 1 ≤ f₁.totalDegree := by
        by_contra hlt
        have h0 : f₁.totalDegree = 0 := by omega
        exact hnu₁ ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hf₁0).mpr h0)
      have hd₂_pos : 1 ≤ f₂.totalDegree := by
        by_contra hlt
        have h0 : f₂.totalDegree = 0 := by omega
        exact hnu₂ ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hf₂0).mpr h0)
      have hsumD : f₁.totalDegree + f₂.totalDegree = D := by
        have hmul_hom : (f₁ * f₂).IsHomogeneous (f₁.totalDegree + f₂.totalDegree) :=
          hhom₁.mul hhom₂
        rw [← hmul_hom.totalDegree hf0, hf_hom.totalDegree hf0]
      obtain ⟨G₁, hG₁_irr, hG₁_ndvd, hG₁_deg, hG₁_cov⟩ :=
        ih f₁.totalDegree (by omega) f₁ hf₁0 hhom₁
      obtain ⟨G₂, hG₂_irr, hG₂_ndvd, hG₂_deg, hG₂_cov⟩ :=
        ih f₂.totalDegree (by omega) f₂ hf₂0 hhom₂
      let G₂' := G₂.filter fun g ↦ ∀ g₁ ∈ G₁, ¬ (g₁ ∣ g)
      let G := G₁ ∪ G₂'
      have hdisj : Disjoint G₁ G₂' := Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
        (Finset.mem_filter.mp hg₂).2 g hg₁ dvd_rfl
      refine ⟨G, ?_, ?_, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_union.mp hg with hg₁ | hg₂
        · exact hG₁_irr g hg₁
        · exact hG₂_irr g (Finset.mem_filter.mp hg₂).1
      · intro g₁ hg₁ g₂ hg₂ hne
        rcases Finset.mem_union.mp hg₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp hg₂ with h2 | h2
        · exact hG₁_ndvd g₁ h1 g₂ h2 hne
        · exact (Finset.mem_filter.mp h2).2 g₁ h1
        · intro hdvd
          have hIrr₁ := (hG₂_irr g₁ (Finset.mem_filter.mp h1).1).1
          have hIrr₂ := (hG₁_irr g₂ h2).1
          have hassoc : Associated g₁ g₂ := hIrr₁.associated_of_dvd hIrr₂ hdvd
          exact (Finset.mem_filter.mp h1).2 g₂ h2 hassoc.symm.dvd
        · exact hG₂_ndvd g₁ (Finset.mem_filter.mp h1).1 g₂ (Finset.mem_filter.mp h2).1 hne
      · calc ∑ g ∈ G, g.totalDegree
            = (∑ g ∈ G₁, g.totalDegree) + (∑ g ∈ G₂', g.totalDegree) :=
              Finset.sum_union hdisj
          _ ≤ (∑ g ∈ G₁, g.totalDegree) + (∑ g ∈ G₂, g.totalDegree) :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.filter_subset _ G₂)) _
          _ ≤ f₁.totalDegree + f₂.totalDegree := Nat.add_le_add hG₁_deg hG₂_deg
          _ = D := hsumD
      · intro L hvan
        rcases (vanishesOnLine_mul_iff hhom₁ hhom₂ L).mp hvan with h1 | h2
        · obtain ⟨g, hg, hgv⟩ := hG₁_cov L h1
          exact ⟨g, Finset.mem_union_left _ hg, hgv⟩
        · obtain ⟨g, hg, hgv⟩ := hG₂_cov L h2
          by_cases hex : ∃ g₁ ∈ G₁, g₁ ∣ g
          · obtain ⟨g₁, hg₁, hdvd⟩ := hex
            have hassoc : Associated g₁ g :=
              (hG₁_irr g₁ hg₁).1.associated_of_dvd (hG₂_irr g hg).1 hdvd
            exact ⟨g₁, Finset.mem_union_left _ hg₁, vanishesOnLine_of_dvd hassoc.symm.dvd hgv⟩
          · push Not at hex
            exact ⟨g, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hex⟩), hgv⟩

end HomogeneousFactorization

/-! ### 4. Incidence bounds on planes (`deg = 1`) and irreducible quadrics (`deg = 2`) -/

section LowDegreeSurfaces

variable {K : Type*} [Field K]

/-- On a plane (`deg g = 1`, `g ≠ 0`), any two lines meet, so a pairwise-skew family has size `≤ 1`
and two pairwise-skew families have at most `1` incidence. -/
theorem card_meets_deg_one_le {g : MvPolynomial (Fin 4) K} (hg0 : g ≠ 0) (hg1 : g.IsHomogeneous 1)
    (𝒜 ℬ : Finset (ProjLine K))
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h𝒜_van : ∀ L ∈ 𝒜, VanishesOnLine g L)
    (hℬ_van : ∀ M ∈ ℬ, VanishesOnLine g M)
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2] :
    #{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2} ≤ 1 := by
  let c : Fin 4 → K := fun i ↦ g.coeff (Finsupp.single i 1)
  have hgeq : g = ∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i := by
    have h1 := MvPolynomial.homogeneousComponent_one_eq_sum g
    rw [MvPolynomial.homogeneousComponent_eq_self hg1] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
  let ℓ : (Fin 4 → K) →ₗ[K] K :=
    { toFun := fun v ↦ ∑ i : Fin 4, c i * v i
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hℓ_eval : ∀ v : Fin 4 → K, ℓ v = MvPolynomial.eval v g := fun v ↦ by
    rw [hgeq, map_sum]; simp [ℓ]
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ hg0 <| by
    rw [hgeq]
    have hc0 : ∀ i : Fin 4, c i = 0 := fun i ↦ by
      have := congrFun (congrArg DFunLike.coe h0) (Pi.single i 1)
      simpa [ℓ, Pi.single_apply] using this
    simp [hc0]
  have hker_dim : Module.finrank K (LinearMap.ker ℓ) = 3 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [Module.finrank_fin_fun] at hrk
    have hrg : Module.finrank K (LinearMap.range ℓ) = 1 := by
      have hne_bot : LinearMap.range ℓ ≠ ⊥ := by
        intro hbot; apply hℓ_ne
        apply LinearMap.ext; intro v
        have hv : ℓ v ∈ LinearMap.range ℓ := ⟨v, rfl⟩
        rw [hbot] at hv; exact hv
      have hle : Module.finrank K (LinearMap.range ℓ) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range ℓ)
      have hpos : 0 < Module.finrank K (LinearMap.range ℓ) :=
        (Submodule.finrank_eq_zero.not.mpr hne_bot) |> Nat.pos_of_ne_zero
      omega
    omega
  have hmeet_on_plane : ∀ {L₁ L₂ : ProjLine K},
      VanishesOnLine g L₁ → VanishesOnLine g L₂ → L₁.Meets L₂ := by
    intro L₁ L₂ h1 h2
    have hL₁ : L₁.1 ≤ LinearMap.ker ℓ := fun v hv ↦ by
      rw [LinearMap.mem_ker, hℓ_eval]; exact h1 v hv
    have hL₂ : L₂.1 ≤ LinearMap.ker ℓ := fun v hv ↦ by
      rw [LinearMap.mem_ker, hℓ_eval]; exact h2 v hv
    have hsup : Module.finrank K ↥(L₁.1 ⊔ L₂.1) ≤ 3 :=
      (Submodule.finrank_mono (sup_le hL₁ hL₂)).trans_eq hker_dim
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁.1 L₂.1
    rw [L₁.2, L₂.2] at hsum
    have hinf_pos : 0 < Module.finrank K ↥(L₁.1 ⊓ L₂.1) := by omega
    have hinf_ne : L₁.1 ⊓ L₂.1 ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hinf_pos; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    exact ProjLine.meets_iff_exists_ne_zero.mpr ⟨v, hv0, hv.1, hv.2⟩
  have h𝒜1 : #𝒜 ≤ 1 := Finset.card_le_one.mpr fun L₁ h1 L₂ h2 ↦ by
    by_contra hne
    exact h𝒜_skew L₁ h1 L₂ h2 hne (hmeet_on_plane (h𝒜_van L₁ h1) (h𝒜_van L₂ h2))
  have hℬ1 : #ℬ ≤ 1 := Finset.card_le_one.mpr fun M₁ h1 M₂ h2 ↦ by
    by_contra hne
    exact hℬ_skew M₁ h1 M₂ h2 hne (hmeet_on_plane (hℬ_van M₁ h1) (hℬ_van M₂ h2))
  calc #{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2}
      ≤ #(𝒜 ×ˢ ℬ) := Finset.card_filter_le _ _
    _ = #𝒜 * #ℬ := Finset.card_product 𝒜 ℬ
    _ ≤ 1 * 1 := Nat.mul_le_mul h𝒜1 hℬ1
    _ = 1 := one_mul 1

private lemma coeff_pair_eq_zero_of_eval_zero {g : MvPolynomial (Fin 4) K}
    (hg2 : g.IsHomogeneous 2) {i j : Fin 4} (hij : i ≠ j)
    (hi : MvPolynomial.eval (Pi.single i 1) g = 0)
    (hj : MvPolynomial.eval (Pi.single j 1) g = 0)
    (hij_eval : MvPolynomial.eval (Pi.single i 1 + Pi.single j 1) g = 0) :
    g.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
  have hci : g.coeff (Finsupp.single i 2) = 0 := by
    rw [MvPolynomial.IsHomogeneous.coeff_single_eq_eval hg2 i, hi]
  have hcj : g.coeff (Finsupp.single j 2) = 0 := by
    rw [MvPolynomial.IsHomogeneous.coeff_single_eq_eval hg2 j, hj]
  let v : Fin 4 → K := Pi.single i 1 + Pi.single j 1
  change MvPolynomial.eval v g = 0 at hij_eval
  rw [MvPolynomial.eval_eq'] at hij_eval
  let sij : Fin 4 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hterm : ∀ t ∈ g.support,
      t ≠ sij → g.coeff t * (∏ k : Fin 4, (v k) ^ t k) = 0 := by
    intro t ht hne
    by_cases hout : ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ t k ≠ 0
    · obtain ⟨k, hki, hkj, htk⟩ := hout
      have hk0 : (v k) ^ t k = 0 := by
        simp [v, hki, hkj, zero_pow htk]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk0, mul_zero]
    · push Not at hout
      have htdeg := hg2 (MvPolynomial.mem_support_iff.mp ht)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at htdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at htdeg
      have hsum2 : t i + t j = 2 := by
        have hsplit : ∑ k : Fin 4, t k = t i + t j := by
          rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)
            (fun k _ hk ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              exact hout k hk.1 hk.2)]
          rw [Finset.sum_pair hij]
        omega
      have ht_cases : t = Finsupp.single i 2 ∨ t = Finsupp.single j 2 ∨ t = sij := by
        by_cases hti2 : t i = 2
        · left; ext k
          by_cases hki : k = i
          · subst hki; simp [hti2]
          · by_cases hkj : k = j
            · subst hkj; simp [hij.symm]; omega
            · simp [hki, hout k hki hkj]
        · by_cases htj2 : t j = 2
          · right; left; ext k
            by_cases hkj : k = j
            · subst hkj; simp [htj2]
            · by_cases hki : k = i
              · subst hki; simp [hij]; omega
              · simp [hkj, hout k hki hkj]
          · right; right; ext k
            by_cases hki : k = i
            · subst hki; simp [sij, hij]; omega
            · by_cases hkj : k = j
              · subst hkj; simp [sij, hij.symm]; omega
              · simp [sij, hki, hkj, hout k hki hkj]
      rcases ht_cases with rfl | rfl | rfl
      · rw [hci, zero_mul]
      · rw [hcj, zero_mul]
      · exact (hne rfl).elim
  by_contra hne
  have hsij : sij ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
  have hv' : ∑ t ∈ g.support, g.coeff t * (∏ k : Fin 4, (v k) ^ t k) = 0 := by
    simpa [Finsupp.prod_fintype] using hij_eval
  rw [Finset.sum_eq_single sij (fun t ht hne' ↦ hterm t ht hne')
    (fun hnot ↦ (hnot hsij).elim)] at hv'
  have hprod1 : ∏ k : Fin 4, (v k) ^ sij k = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [v, sij, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [v, sij, hij.symm]
      · simp [sij, hki, hkj]
  rw [hprod1, mul_one] at hv'
  exact hne hv'

private lemma not_isUnit_of_isHomogeneous_one (f : MvPolynomial (Fin 4) K)
    (hf : f.IsHomogeneous 1) : ¬ IsUnit f := fun hu ↦ by
  have hne : f ≠ 0 := hu.ne_zero
  have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hne).mp hu
  have h1 := hf.totalDegree hne
  omega

private lemma det_ne_zero_of_irreducible_bilinear {g : MvPolynomial (Fin 4) K}
    (hIrr : Irreducible g) (A : Matrix (Fin 2) (Fin 2) K)
    (hg_poly : g =
      MvPolynomial.X 0 * (MvPolynomial.C (A 0 0) * MvPolynomial.X 2 +
        MvPolynomial.C (A 0 1) * MvPolynomial.X 3) +
      MvPolynomial.X 1 * (MvPolynomial.C (A 1 0) * MvPolynomial.X 2 +
        MvPolynomial.C (A 1 1) * MvPolynomial.X 3)) :
    A.det ≠ 0 := by
  intro hdet0
  rw [Matrix.det_fin_two] at hdet0
  have hfac : ∃ (α β γ δ : K),
      g = (MvPolynomial.C α * MvPolynomial.X (0 : Fin 4) + MvPolynomial.C β * MvPolynomial.X 1) *
          (MvPolynomial.C γ * MvPolynomial.X (2 : Fin 4) +
            MvPolynomial.C δ * MvPolynomial.X 3) := by
    by_cases h00 : A 0 0 ≠ 0
    · refine ⟨1, A 1 0 / A 0 0, A 0 0, A 0 1, ?_⟩
      rw [hg_poly]
      have h11 : A 1 1 = (A 1 0 / A 0 0) * A 0 1 := by
        have heq : A 0 0 * A 1 1 = A 0 1 * A 1 0 := sub_eq_zero.mp hdet0
        rw [div_mul_eq_mul_div, eq_div_iff h00]
        linear_combination heq
      have hCmul : (MvPolynomial.C (A 1 0 / A 0 0) * MvPolynomial.C (A 0 0) :
          MvPolynomial (Fin 4) K) = MvPolynomial.C (A 1 0) := by
        rw [← map_mul, div_mul_cancel₀ _ h00]
      rw [h11, map_mul]
      calc MvPolynomial.X (0 : Fin 4) * (MvPolynomial.C (A 0 0) * MvPolynomial.X 2 +
            MvPolynomial.C (A 0 1) * MvPolynomial.X 3) +
          MvPolynomial.X 1 * (MvPolynomial.C (A 1 0) * MvPolynomial.X 2 +
            MvPolynomial.C (A 1 0 / A 0 0) * MvPolynomial.C (A 0 1) * MvPolynomial.X 3)
          = MvPolynomial.X (0 : Fin 4) * (MvPolynomial.C (A 0 0) * MvPolynomial.X 2 +
              MvPolynomial.C (A 0 1) * MvPolynomial.X 3) +
            MvPolynomial.X 1 * (MvPolynomial.C (A 1 0 / A 0 0) * MvPolynomial.C (A 0 0) *
              MvPolynomial.X 2 + MvPolynomial.C (A 1 0 / A 0 0) * MvPolynomial.C (A 0 1) *
              MvPolynomial.X 3) := by rw [hCmul]
        _ = (MvPolynomial.C 1 * MvPolynomial.X (0 : Fin 4) + MvPolynomial.C (A 1 0 / A 0 0) *
              MvPolynomial.X 1) * (MvPolynomial.C (A 0 0) * MvPolynomial.X 2 +
              MvPolynomial.C (A 0 1) * MvPolynomial.X 3) := by rw [map_one, one_mul]; ring
    · push Not at h00
      by_cases h01 : A 0 1 ≠ 0
      · have h10 : A 1 0 = 0 := by
          have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := hdet0
          rw [h00, zero_mul, zero_sub, neg_eq_zero] at this
          exact (mul_eq_zero.mp this).resolve_left h01
        refine ⟨A 0 1, A 1 1, 0, 1, ?_⟩
        rw [hg_poly, h00, h10]; simp only [map_zero, zero_mul, zero_add, map_one, one_mul]; ring
      · push Not at h01
        refine ⟨0, 1, A 1 0, A 1 1, ?_⟩
        rw [hg_poly, h00, h01]; simp only [map_zero, zero_mul, add_zero, mul_zero, zero_add,
          map_one, one_mul]
  obtain ⟨α, β, γ, δ, hg_eq⟩ := hfac
  have hhom_l : (MvPolynomial.C α * MvPolynomial.X (0 : Fin 4) +
      MvPolynomial.C β * MvPolynomial.X 1).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_C _ α |>.mul (MvPolynomial.isHomogeneous_X _ 0)).add
      (MvPolynomial.isHomogeneous_C _ β |>.mul (MvPolynomial.isHomogeneous_X _ 1))
  have hhom_r : (MvPolynomial.C γ * MvPolynomial.X (2 : Fin 4) +
      MvPolynomial.C δ * MvPolynomial.X 3).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_C _ γ |>.mul (MvPolynomial.isHomogeneous_X _ 2)).add
      (MvPolynomial.isHomogeneous_C _ δ |>.mul (MvPolynomial.isHomogeneous_X _ 3))
  rcases hIrr.isUnit_or_isUnit hg_eq with hl | hr
  · exact not_isUnit_of_isHomogeneous_one _ hhom_l hl
  · exact not_isUnit_of_isHomogeneous_one _ hhom_r hr

lemma bil_form_of_deg_two_vanish_axes {g : MvPolynomial (Fin 4) K}
    (hg2 : g.IsHomogeneous 2) (hIrr : Irreducible g)
    (h1 : ∀ x : Fin 4 → K, x 2 = 0 → x 3 = 0 → MvPolynomial.eval x g = 0)
    (h2 : ∀ x : Fin 4 → K, x 0 = 0 → x 1 = 0 → MvPolynomial.eval x g = 0) :
    ∃ (A : Matrix (Fin 2) (Fin 2) K), A.det ≠ 0 ∧
      ∀ x : Fin 4 → K, MvPolynomial.eval x g =
        x 0 * (A 0 0 * x 2 + A 0 1 * x 3) + x 1 * (A 1 0 * x 2 + A 1 1 * x 3) := by
  let c : Fin 4 → Fin 4 → K := fun i j ↦
    g.coeff (Finsupp.single i 1 + Finsupp.single j 1)
  have hcoeff0 : ∀ s ∈ g.support,
      s = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
      s = Finsupp.single 0 1 + Finsupp.single 3 1 ∨
      s = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
      s = Finsupp.single 1 1 + Finsupp.single 3 1 := by
    intro s hs
    have hsum_fin : ∑ m : Fin 4, s m = 2 := by
      have hdeg := hg2 (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdeg
    have hsum : s 0 + s 1 + s 2 + s 3 = 2 := by
      simpa only [Fin.sum_univ_four] using hsum_fin
    have h00 : g.coeff (Finsupp.single 0 2) = 0 := by
      rw [MvPolynomial.IsHomogeneous.coeff_single_eq_eval hg2 0]; exact h1 _ (by simp) (by simp)
    have h11 : g.coeff (Finsupp.single 1 2) = 0 := by
      rw [MvPolynomial.IsHomogeneous.coeff_single_eq_eval hg2 1]; exact h1 _ (by simp) (by simp)
    have h22 : g.coeff (Finsupp.single 2 2) = 0 := by
      rw [MvPolynomial.IsHomogeneous.coeff_single_eq_eval hg2 2]; exact h2 _ (by simp) (by simp)
    have h33 : g.coeff (Finsupp.single 3 2) = 0 := by
      rw [MvPolynomial.IsHomogeneous.coeff_single_eq_eval hg2 3]; exact h2 _ (by simp) (by simp)
    have h01 : g.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 :=
      coeff_pair_eq_zero_of_eval_zero hg2 (by decide)
        (h1 _ (by simp) (by simp)) (h1 _ (by simp) (by simp)) (h1 _ (by simp) (by simp))
    have h23 : g.coeff (Finsupp.single 2 1 + Finsupp.single 3 1) = 0 :=
      coeff_pair_eq_zero_of_eval_zero hg2 (by decide)
        (h2 _ (by simp) (by simp)) (h2 _ (by simp) (by simp)) (h2 _ (by simp) (by simp))
    have hne : g.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hpair {i j : Fin 4} (hij : i ≠ j) (hi : s i = 1) (hj : s j = 1) :
        s = Finsupp.single i 1 + Finsupp.single j 1 := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [hi, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hij.symm]
        · simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hki, Ne.symm hkj,
            ↓reduceIte, add_zero]
          have hle : ∑ m ∈ ({i, j, k} : Finset (Fin 4)), s m ≤ ∑ m : Fin 4, s m :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_insert (by simp [hij, Ne.symm hki]),
            Finset.sum_insert (by simp [Ne.symm hkj]), Finset.sum_singleton, hsum_fin] at hle
          omega
    have hsingle {i : Fin 4} (hi : s i = 2) : s = Finsupp.single i 2 := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [hi]
      · simp only [Finsupp.single_apply, Ne.symm hki, ↓reduceIte]
        have hle : ∑ m ∈ ({i, k} : Finset (Fin 4)), s m ≤ ∑ m : Fin 4, s m :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair (Ne.symm hki), hsum_fin] at hle
        omega
    have hs0_ne2 : s 0 ≠ 2 := fun h ↦ hne (hsingle h ▸ h00)
    have hs1_ne2 : s 1 ≠ 2 := fun h ↦ hne (hsingle h ▸ h11)
    have hs2_ne2 : s 2 ≠ 2 := fun h ↦ hne (hsingle h ▸ h22)
    have hs3_ne2 : s 3 ≠ 2 := fun h ↦ hne (hsingle h ▸ h33)
    have h01_ne : ¬ (s 0 = 1 ∧ s 1 = 1) := fun ⟨a, b⟩ ↦ hne (hpair (by decide) a b ▸ h01)
    have h23_ne : ¬ (s 2 = 1 ∧ s 3 = 1) := fun ⟨a, b⟩ ↦ hne (hpair (by decide) a b ▸ h23)
    by_cases h02 : s 0 = 1 ∧ s 2 = 1
    · exact Or.inl (hpair (by decide) h02.1 h02.2)
    · by_cases h03 : s 0 = 1 ∧ s 3 = 1
      · exact Or.inr (Or.inl (hpair (by decide) h03.1 h03.2))
      · by_cases h12 : s 1 = 1 ∧ s 2 = 1
        · exact Or.inr (Or.inr (Or.inl (hpair (by decide) h12.1 h12.2)))
        · exact Or.inr (Or.inr (Or.inr (hpair (by decide) (by omega) (by omega))))
  let A : Matrix (Fin 2) (Fin 2) K := ![![c 0 2, c 0 3], ![c 1 2, c 1 3]]
  have hA00 : A 0 0 = c 0 2 := rfl
  have hA01 : A 0 1 = c 0 3 := rfl
  have hA10 : A 1 0 = c 1 2 := rfl
  have hA11 : A 1 1 = c 1 3 := rfl
  have hg_poly : g =
      MvPolynomial.X 0 * (MvPolynomial.C (A 0 0) * MvPolynomial.X 2 +
        MvPolynomial.C (A 0 1) * MvPolynomial.X 3) +
      MvPolynomial.X 1 * (MvPolynomial.C (A 1 0) * MvPolynomial.X 2 +
        MvPolynomial.C (A 1 1) * MvPolynomial.X 3) := by
    have hmon (i j : Fin 4) :
        MvPolynomial.X i * (MvPolynomial.C (c i j) * MvPolynomial.X j) =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) (c i j) := by
      rw [mul_left_comm, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        mul_one, MvPolynomial.C_mul_monomial, mul_one]
    have hrhs :
        (MvPolynomial.X (0 : Fin 4) * (MvPolynomial.C (A 0 0) * MvPolynomial.X 2 +
          MvPolynomial.C (A 0 1) * MvPolynomial.X 3) +
        MvPolynomial.X 1 * (MvPolynomial.C (A 1 0) * MvPolynomial.X 2 +
          MvPolynomial.C (A 1 1) * MvPolynomial.X 3) : MvPolynomial (Fin 4) K) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1) (c 0 2) +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 3 1) (c 0 3) +
        MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (c 1 2) +
        MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (c 1 3) := by
      rw [hA00, hA01, hA10, hA11, mul_add, mul_add, hmon 0 2, hmon 0 3, hmon 1 2, hmon 1 3]
      ring
    rw [hrhs]
    let s02 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
    let s03 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1
    let s12 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
    let s13 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
    have hsub : g.support ⊆ ({s02, s03, s12, s13} : Finset (Fin 4 →₀ ℕ)) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hcoeff0 s hs
    have hsum_eq : g = ∑ s ∈ ({s02, s03, s12, s13} : Finset (Fin 4 →₀ ℕ)),
        MvPolynomial.monomial s (g.coeff s) := by
      conv_lhs => rw [g.as_sum]
      exact Finset.sum_subset hsub fun s _ hs ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
    have hne02_03 : s02 ≠ s03 := fun h ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp [s02, s03] at this
    have hne02_12 : s02 ≠ s12 := fun h ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [s02, s12] at this
    have hne02_13 : s02 ≠ s13 := fun h ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [s02, s13] at this
    have hne03_12 : s03 ≠ s12 := fun h ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [s03, s12] at this
    have hne03_13 : s03 ≠ s13 := fun h ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [s03, s13] at this
    have hne12_13 : s12 ≠ s13 := fun h ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp [s12, s13] at this
    rw [hsum_eq, Finset.sum_insert (by simp [hne02_03, hne02_12, hne02_13]),
      Finset.sum_insert (by simp [hne03_12, hne03_13]),
      Finset.sum_insert (by simp [hne12_13]), Finset.sum_singleton]
    dsimp only [c, s02, s03, s12, s13]
    ring
  refine ⟨A, det_ne_zero_of_irreducible_bilinear hIrr A hg_poly, fun x ↦ ?_⟩
  rw [hg_poly]; simp

/-- On an irreducible quadric (`deg g = 2`), two pairwise-skew families `𝒜, ℬ` of lines with at
most `k` lines in `𝒜` meeting any two distinct lines of `ℬ` satisfy
`I(𝒜, ℬ) ≤ k * #ℬ + #𝒜`. -/
theorem card_meets_deg_two_le {g : MvPolynomial (Fin 4) K}
    (hg2 : g.IsHomogeneous 2) (hIrr : Irreducible g)
    (𝒜 ℬ : Finset (ProjLine K)) (k : ℕ)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h𝒜_van : ∀ L ∈ 𝒜, VanishesOnLine g L)
    (hℬ_van : ∀ M ∈ ℬ, VanishesOnLine g M)
    (hcommon : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ →
      ∀ [DecidablePred fun L : ProjLine K ↦ L.Meets M₁ ∧ L.Meets M₂],
        #{L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂} ≤ k)
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2] :
    #{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2} ≤ k * #ℬ + #𝒜 := by
  classical
  by_cases hℬ1 : #ℬ ≤ 1
  · calc #{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2}
        ≤ #(𝒜 ×ˢ ℬ) := Finset.card_filter_le _ _
      _ = #𝒜 * #ℬ := Finset.card_product 𝒜 ℬ
      _ ≤ #𝒜 * 1 := Nat.mul_le_mul_left #𝒜 hℬ1
      _ ≤ k * #ℬ + #𝒜 := by omega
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
    ((vanishesOnLine_linearSubst_symm_iff e g M₁).mpr (hℬ_van M₁ hM₁)) x ((he1 x).mpr ⟨h2, h3⟩)
  have hg'2' : ∀ x : Fin 4 → K, x 0 = 0 → x 1 = 0 → MvPolynomial.eval x g' = 0 := fun x h0 h1 ↦
    ((vanishesOnLine_linearSubst_symm_iff e g M₂).mpr (hℬ_van M₂ hM₂)) x ((he2 x).mpr ⟨h0, h1⟩)
  obtain ⟨A, hAdet, hg'eval⟩ := bil_form_of_deg_two_vanish_axes hg'2 hg'Irr hg'1 hg'2'
  let J : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![-1, 0]]
  let S_mat : Matrix (Fin 2) (Fin 2) K := A⁻¹ * J
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet)
  have hSdet : S_mat.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hJdet : J.det = 1 := by
      rw [Matrix.det_fin_two]; simp [J]
    rw [hJdet, mul_one]
    exact inv_ne_zero hAdet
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
          have := hL'van v hvL
          rw [hg'eval] at this
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, x₁, y₁] using this
        have hvw_eval : dotProduct x₁ (A.mulVec y₀) = 0 := by
          have := hL'van (v + w) ((L.mapEquiv e).1.add_mem hvL hwL)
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
        let r : Fin 2 → K := A.vecMul x₁
        have hr0 : r ≠ 0 := fun h0 ↦ hx₁0 <| by
          have h1 : A.transpose.mulVec x₁ = 0 := by simpa [r, Matrix.mulVec_transpose] using h0
          have hAt : A.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hAdet
          have hAtinv : A.transpose⁻¹ * A.transpose = 1 :=
            Matrix.nonsing_inv_mul A.transpose (isUnit_iff_ne_zero.mpr hAt)
          calc x₁ = (1 : Matrix (Fin 2) (Fin 2) K).mulVec x₁ := (Matrix.one_mulVec _).symm
            _ = (A.transpose⁻¹ * A.transpose).mulVec x₁ := by rw [hAtinv]
            _ = A.transpose⁻¹.mulVec (A.transpose.mulVec x₁) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h1, Matrix.mulVec_zero]
        have hr_y₀ : dotProduct r y₀ = 0 := by
          rw [Matrix.dotProduct_mulVec] at hvw_eval; exact hvw_eval
        have hr_y₁ : dotProduct r y₁ = 0 := by
          rw [Matrix.dotProduct_mulVec] at hv_eval; exact hv_eval
        have hprop : ∃ c : K, y₁ = c • y₀ := by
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
        obtain ⟨c, hc⟩ := hprop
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
        have hvL : v ∈ (L.mapEquiv e).1 := (hL_graph v).mpr (by
          ext i; fin_cases i <;> rfl)
        have hv0 := hL'van v hvL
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
  -- Partition `𝒜` into `𝒜_com` (meeting both `M₁` and `M₂`) and `𝒜_rest`.
  let 𝒜_com := {L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂}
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
    · -- Any `N ∈ ℬ` meeting `L` must equal `L`!
      have hEqL : ∀ N ∈ ℬ, L.Meets N → N = L := by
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
  have hsum_eq : #{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2} =
      ∑ L ∈ 𝒜, #{M ∈ ℬ | L.Meets M} := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases h : L.Meets M <;> simp [h]
  rw [hsum_eq]
  have hsplit : ∑ L ∈ 𝒜, #{M ∈ ℬ | L.Meets M} =
      (∑ L ∈ 𝒜_com, #{M ∈ ℬ | L.Meets M}) +
      (∑ L ∈ 𝒜.filter (fun L ↦ ¬ (L.Meets M₁ ∧ L.Meets M₂)), #{M ∈ ℬ | L.Meets M}) := by
    exact (Finset.sum_filter_add_sum_filter_not 𝒜 (fun L ↦ L.Meets M₁ ∧ L.Meets M₂) _).symm
  rw [hsplit]
  have h1 : ∑ L ∈ 𝒜_com, #{M ∈ ℬ | L.Meets M} ≤ k * #ℬ := by
    calc ∑ L ∈ 𝒜_com, #{M ∈ ℬ | L.Meets M}
        ≤ ∑ _L ∈ 𝒜_com, #ℬ := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
      _ = #𝒜_com * #ℬ := by simp
      _ ≤ k * #ℬ := Nat.mul_le_mul_right #ℬ (hcommon M₁ hM₁ M₂ hM₂ hMne)
  have h2 : ∑ L ∈ 𝒜.filter (fun L ↦ ¬ (L.Meets M₁ ∧ L.Meets M₂)), #{M ∈ ℬ | L.Meets M} ≤ #𝒜 := by
    calc ∑ L ∈ 𝒜.filter (fun L ↦ ¬ (L.Meets M₁ ∧ L.Meets M₂)), #{M ∈ ℬ | L.Meets M}
        ≤ ∑ _L ∈ 𝒜.filter (fun L ↦ ¬ (L.Meets M₁ ∧ L.Meets M₂)), 1 :=
          Finset.sum_le_sum fun L hL ↦
            hdeg_rest L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
      _ = #(𝒜.filter (fun L ↦ ¬ (L.Meets M₁ ∧ L.Meets M₂))) := by simp
      _ ≤ #𝒜 := Finset.card_filter_le _ _
  exact Nat.add_le_add h1 h2

end LowDegreeSurfaces

end Projectivization
