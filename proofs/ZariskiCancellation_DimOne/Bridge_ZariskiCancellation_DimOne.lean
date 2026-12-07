import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Verified Proof for `FormalConjectures/Arxiv/2208.14736/ZariskiCancellation.lean` (`dim_one`)

Proves the verbatim `FormalConjectures` theorem
`Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`
(`@[category research solved, AMS 13 14]`, unlinked `sorry`, 0 open PRs):

> The single variable polynomial ring `k[X]` is cancellative over any field `k` in any
> characteristic (Abhyankar–Eakin–Heinzer 1972).

Proof architecture (100% pure Mathlib, characteristic-free, zero external dependencies):
1. From `e : k[X][X] ≃ₐ[k] B[X]`, deduce that `B` is an integrally closed `k`-domain (since
   `B[X] ≃ k[X][X]` is a UFD and `B` is a retract of `B[X]` via `eval 0`), and `e.symm (C b₀)`
   is nonconstant for some `b₀ : B` (otherwise `B ≃ k` and `k[X][X] ≃ B[X] ≃ k[X]` would be a
   PID, contradicting that `(C X, X)` is not principal in `k[X][X]`).
2. Specialize `k[X][X] →ₐ[k] k[X]` by `X ↦ X ^ N` (`N` larger than all inner degrees of
   `e.symm (C b₀)`) to get `ι : B →ₐ[k] k[X]` with `1 ≤ (ι b₀).natDegree`. Prove `ι` is
   injective via a 3-variable vs 2-variable `finrank` pigeonhole producing an algebraic relation
   `F(b₀, c) = 0` in `B` for any `c ∈ ker ι \ {0}`, dividing out the highest power of `V`, and
   applying `ι`.
3. Prove Lüroth's theorem over an arbitrary field `k`: any intermediate field
   `K : IntermediateField k (FractionRing k[X])` containing a nonconstant polynomial `g` satisfies
   `K = k(u)` for some `u ∈ K` (via `minpoly K X` and Gauss's lemma in `k[X][T]`).
4. Apply degree-reduction Möbius transformations to `u = P / Q` (`P, Q ∈ k[X]` coprime) to find
   `w ∈ k[X]` with `1 ≤ w.natDegree`, `K = k(w)`, and `ι(B) ⊆ k[w]`.
5. Since `ι(b₀) ∈ k[w] \ k`, `w` is integral over `ι(B)`. Because `B ≃ ι(B)` is integrally closed
   in its fraction field `K`, `w ∈ ι(B)`, whence `ι(B) = k[w] ≃ₐ[k] k[X]` and `k[X] ≃ₐ[k] B`.
-/

namespace Arxiv.«2208.14736»

open Polynomial

/-- Verbatim from `FormalConjectures/Arxiv/2208.14736/ZariskiCancellation.lean`. -/
def IsCancellative (k A : Type*) [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : Prop := ∀ {B : Type*}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B], Nonempty (A[X] ≃ₐ[k] B[X]) →
    Nonempty (A ≃ₐ[k] B)

section Helpers

variable {k : Type*} [Field k]

/-! ### Step 1: Algebraic properties of `k[X][X]` and `B` -/

private lemma isUnit_of_mul_eq_one' {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma algebraMap_frac_ne_zero {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0) :
    algebraMap R (FractionRing R) a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr ha

private lemma natDegree_sum_le_of_forall {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (M : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ M) : (∑ i ∈ s, f i).natDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma natDegree_sum_lt_of_forall {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (M : ℕ) (hM : 0 < M) (h : ∀ i ∈ s, (f i).natDegree < M) : (∑ i ∈ s, f i).natDegree < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma aeval_X_frac (r : k[X]) :
    Polynomial.aeval (algebraMap k[X] (FractionRing k[X]) Polynomial.X) r =
      algebraMap k[X] (FractionRing k[X]) r := by
  rw [Polynomial.aeval_eq_sum_range]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  congr 1

/-- `aeval q` on `k[X]` is injective whenever `1 ≤ q.natDegree`. -/
private lemma aeval_injective_of_natDegree_pos {q : k[X]} (hq : 1 ≤ q.natDegree) :
    Function.Injective (Polynomial.aeval q : k[X] →ₐ[k] k[X]) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hcomp : Polynomial.aeval q f = f.comp q := by
    rw [Polynomial.aeval_def, Polynomial.comp]
    rfl
  rw [hcomp] at hf
  have hdeg : (f.comp q).natDegree = f.natDegree * q.natDegree := Polynomial.natDegree_comp
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hq; omega
  by_cases hfd : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hfd, Polynomial.C_comp] at hf
    exact hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hfd]; exact hf)
  · have hpos : 0 < (f.comp q).natDegree := by
      rw [hdeg]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hfd) (by omega)
    rw [hf, Polynomial.natDegree_zero] at hpos
    omega

/-- The ideal `(C X, X)` in `k[X][X]` is not principal, so `k[X][X]` is not a PID. -/
private lemma not_isPrincipalIdealRing_poly_poly : ¬ IsPrincipalIdealRing k[X][X] := by
  intro hpid
  let I : Ideal k[X][X] := Ideal.span {Polynomial.C (Polynomial.X : k[X]), Polynomial.X}
  obtain ⟨g, hg⟩ := hpid.principal I
  have hCX : Polynomial.C (Polynomial.X : k[X]) ∈ I := Ideal.subset_span (by simp)
  have hX : (Polynomial.X : k[X][X]) ∈ I := Ideal.subset_span (by simp)
  rw [hg, Ideal.mem_span_singleton] at hCX hX
  obtain ⟨a, ha⟩ := hCX
  obtain ⟨b, hb⟩ := hX
  -- From g * a = C X, g has outer natDegree 0, so g = C g₀ with g₀ ∣ X in k[X]
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hb; exact Polynomial.X_ne_zero hb
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha
    have hCX0 : Polynomial.C (Polynomial.X : k[X]) = Polynomial.C (0 : k[X]) := by
      rw [ha, map_zero]
    exact Polynomial.X_ne_zero (Polynomial.C_injective hCX0)
  have hdeg_ga : (g * a).natDegree = 0 := by rw [← ha]; exact Polynomial.natDegree_C _
  rw [Polynomial.natDegree_mul hg_ne ha_ne] at hdeg_ga
  have hg_deg0 : g.natDegree = 0 := by omega
  set g₀ : k[X] := g.coeff 0
  have hg_eq : g = Polynomial.C g₀ := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
  -- Also from g * b = X, coefficient 1 gives g₀ * b.coeff 1 = 1, so g₀ is a unit in k[X]
  have hb1 : g₀ * b.coeff 1 = 1 := by
    have h1 := congrArg (fun p : k[X][X] => p.coeff 1) hb
    rw [hg_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_one] at h1
    exact h1.symm
  have hg_unit : IsUnit g := by
    rw [hg_eq]
    exact (isUnit_of_mul_eq_one' g₀ (b.coeff 1) hb1).map Polynomial.C
  -- Hence 1 ∈ I
  have h1I : (1 : k[X][X]) ∈ I := by
    rw [hg, Ideal.mem_span_singleton]
    exact hg_unit.dvd
  -- Contradiction: evaluating both variables at 0 kills I but sends 1 to 1
  let ev : k[X][X] →+* k := (Polynomial.evalRingHom (0 : k)).comp (Polynomial.evalRingHom (0 : k[X]))
  have hI_ker : I ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [ev]
  have h10 : ev 1 = 0 := hI_ker h1I
  rw [map_one] at h10
  exact one_ne_zero h10

/-- If `B[X] ≃ₐ[k] k[X][X]`, then `B` is an integrally closed domain. -/
private lemma isIntegrallyClosed_of_poly_algEquiv {B : Type*} [CommRing B] [Algebra k B]
    [IsDomain B] (e : k[X][X] ≃ₐ[k] B[X]) :
    IsIntegrallyClosed B := by
  have hicK : IsIntegrallyClosed k[X][X] := UniqueFactorizationMonoid.instIsIntegrallyClosed
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro x hx
  -- Embed FractionRing B into FractionRing k[X][X] via e.symm ∘ C
  let f : B →+* FractionRing k[X][X] :=
    (algebraMap k[X][X] (FractionRing k[X][X])).comp (e.symm.toRingHom.comp Polynomial.C)
  have hf_inj : Function.Injective f :=
    (IsFractionRing.injective k[X][X] (FractionRing k[X][X])).comp
      (e.symm.injective.comp Polynomial.C_injective)
  let φ : FractionRing B →+* FractionRing k[X][X] :=
    IsLocalization.lift (M := nonZeroDivisors B) (g := f) fun y => by
      have hy0 : (y : B) ≠ 0 := nonZeroDivisors.ne_zero y.2
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f hf_inj).mpr hy0)
  have hφ_map : ∀ b : B, φ (algebraMap B (FractionRing B) b) =
      algebraMap k[X][X] (FractionRing k[X][X]) (e.symm (Polynomial.C b)) := fun b =>
    IsLocalization.lift_eq _ b
  -- φ x is integral over k[X][X]
  have hxK : IsIntegral k[X][X] (φ x) := by
    obtain ⟨p, hpmonic, hpeval⟩ := hx
    let gB : B →+* k[X][X] := e.symm.toRingHom.comp Polynomial.C
    refine ⟨p.map gB, hpmonic.map gB, ?_⟩
    have hev : Polynomial.eval₂ (algebraMap k[X][X] (FractionRing k[X][X])) (φ x) (p.map gB) =
        φ (Polynomial.eval₂ (algebraMap B (FractionRing B)) x p) := by
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
      ext b
      exact (hφ_map b).symm
    rw [hev, hpeval, map_zero]
  obtain ⟨qK, hqK⟩ := (isIntegrallyClosed_iff (FractionRing k[X][X])).mp hicK hxK
  let q : B[X] := e qK
  have hq : algebraMap k[X][X] (FractionRing k[X][X]) (e.symm q) = φ x := by
    simpa [q] using hqK
  obtain ⟨⟨a, d⟩, hxd⟩ := IsLocalization.surj (nonZeroDivisors B) x
  have hd0 : (d : B) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmul_BX : q * Polynomial.C (d : B) = Polynomial.C a := by
    apply e.symm.injective
    apply IsFractionRing.injective k[X][X] (FractionRing k[X][X])
    rw [map_mul, map_mul, hq, ← hφ_map (d : B), ← map_mul, hxd, hφ_map a]
  have hmul_B : q.eval 0 * (d : B) = a := by
    have h0 := congrArg (Polynomial.eval (0 : B)) hmul_BX
    simpa using h0
  refine ⟨q.eval 0, ?_⟩
  apply mul_right_cancel₀ (algebraMap_frac_ne_zero hd0)
  rw [← map_mul, hmul_B, hxd]

/-- There exists `b₀ : B` whose image `e.symm (C b₀)` is not a constant in `k`. -/
private lemma exists_nonconst_image {B : Type*} [CommRing B] [Algebra k B]
    (e : k[X][X] ≃ₐ[k] B[X]) :
    ∃ b₀ : B, e.symm (Polynomial.C b₀) ∉ Set.range (algebraMap k k[X][X]) := by
  by_contra hall
  push Not at hall
  -- Every b ∈ B lies in the image of algebraMap k B, so algebraMap k B is surjective
  have hsurj : Function.Surjective (algebraMap k B) := by
    intro b
    obtain ⟨c, hc⟩ := hall b
    refine ⟨c, ?_⟩
    have h1 : Polynomial.C (algebraMap k B c) = Polynomial.C b := by
      have h2 : e (e.symm (Polynomial.C b)) = Polynomial.C b := e.apply_symm_apply _
      rw [← hc, AlgEquiv.commutes] at h2
      simpa [Polynomial.algebraMap_eq] using h2
    exact Polynomial.C_injective h1
  have hinj : Function.Injective (algebraMap k B) := by
    have hntBX : Nontrivial B[X] := e.injective.nontrivial
    have hntB : Nontrivial B := @Polynomial.nontrivial_iff B _ |>.mp hntBX
    exact @RingHom.injective k B _ _ _ hntB (algebraMap k B)
  let eBk : k ≃ₐ[k] B := AlgEquiv.ofBijective (Algebra.ofId k B) ⟨hinj, hsurj⟩
  let ePoly : k[X] ≃ₐ[k] B[X] := Polynomial.mapAlgEquiv eBk
  let eIso : k[X][X] ≃ₐ[k] k[X] := e.trans ePoly.symm
  -- Transport PID from k[X] to k[X][X]
  have hpid : IsPrincipalIdealRing k[X][X] := by
    refine ⟨fun I => ?_⟩
    let J : Ideal k[X] := I.map eIso.toRingEquiv.toRingHom
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
    refine ⟨eIso.symm g, ?_⟩
    ext x
    rw [Ideal.mem_span_singleton]
    have hmem : eIso x ∈ J ↔ x ∈ I := by
      dsimp only [J]
      rw [Ideal.mem_map_iff_of_surjective eIso.toRingEquiv.toRingHom eIso.surjective]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← eIso.injective hyx], fun hx => ⟨x, hx, rfl⟩⟩
    rw [← hmem, hg, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨eIso.symm r, ?_⟩
      apply eIso.injective
      simpa using hr
    · rintro ⟨r, hr⟩
      refine ⟨eIso r, ?_⟩
      simpa using congrArg eIso hr
  exact not_isPrincipalIdealRing_poly_poly hpid

/-! ### Step 2: Specialization embedding `ι : B →ₐ[k] k[X]` and pigeonhole injectivity -/

/-- A `k`-algebra map `π : k[X][X] →ₐ[k] k[X]` sending `P₀ ∉ k` to a nonconstant polynomial. -/
private lemma exists_specialization_nonconst (P₀ : k[X][X])
    (hP₀ : P₀ ∉ Set.range (algebraMap k k[X][X])) :
    ∃ π : k[X][X] →ₐ[k] k[X], 1 ≤ (π P₀).natDegree := by
  by_cases hd : P₀.natDegree = 0
  · -- P₀ = C p with p ∈ k[X] \ k, so evaluate outer X ↦ 0
    refine ⟨(Polynomial.aeval (R := k[X]) (0 : k[X])).restrictScalars k, ?_⟩
    set p : k[X] := P₀.coeff 0
    have hPeq : P₀ = Polynomial.C p := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra h0
      have hpd0 : p.natDegree = 0 := by omega
      apply hP₀
      refine ⟨p.coeff 0, ?_⟩
      rw [hPeq, Polynomial.eq_C_of_natDegree_eq_zero hpd0]
      simp [Polynomial.algebraMap_eq]
    have heval : (Polynomial.aeval (R := k[X]) (0 : k[X])).restrictScalars k P₀ = p := by
      rw [hPeq]
      simp [Polynomial.aeval_C]
    rw [heval]
    exact hp_deg
  · -- P₀ has outer degree m ≥ 1; pick N strictly larger than all inner degrees of P₀
    let m : ℕ := P₀.natDegree
    have hm : 1 ≤ m := by omega
    let N : ℕ := (∑ i ∈ P₀.support, (P₀.coeff i).natDegree) + 1
    have hN_pos : 1 ≤ N := by omega
    let π : k[X][X] →ₐ[k] k[X] := (Polynomial.aeval (R := k[X]) ((Polynomial.X : k[X]) ^ N)).restrictScalars k
    refine ⟨π, ?_⟩
    have hπ_eq : π P₀ = ∑ i ∈ Finset.range (m + 1), P₀.coeff i * (Polynomial.X : k[X]) ^ (i * N) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [π, AlgHom.restrictScalars_apply, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, ← pow_mul, mul_comm N i]
      rfl
    have htop_ne : P₀.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; exact hd rfl)
    have htop_deg : (P₀.coeff m * (Polynomial.X : k[X]) ^ (m * N)).natDegree =
        (P₀.coeff m).natDegree + m * N := by
      rw [Polynomial.natDegree_mul htop_ne (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
    have hlower : (∑ i ∈ Finset.range m, P₀.coeff i * (Polynomial.X : k[X]) ^ (i * N)).natDegree <
        (P₀.coeff m * (Polynomial.X : k[X]) ^ (m * N)).natDegree := by
      rw [htop_deg]
      have hmN_pos : 0 < (P₀.coeff m).natDegree + m * N := by
        have : 1 * 1 ≤ m * N := Nat.mul_le_mul hm hN_pos
        omega
      refine natDegree_sum_lt_of_forall (Finset.range m) _ _ hmN_pos fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hci : P₀.coeff i = 0
      · simp only [hci, zero_mul, Polynomial.natDegree_zero]
        exact hmN_pos
      · rw [Polynomial.natDegree_mul hci (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow]
        have hi_supp : i ∈ P₀.support := Polynomial.mem_support_iff.mpr hci
        have hdeg_le : (P₀.coeff i).natDegree < N := by
          have := Finset.single_le_sum (f := fun j => (P₀.coeff j).natDegree)
            (fun _ _ => Nat.zero_le _) hi_supp
          omega
        have him : (i + 1) * N ≤ m * N := Nat.mul_le_mul_right N hi
        have : i * N + N = (i + 1) * N := by ring
        omega
    rw [hπ_eq, Finset.sum_range_succ, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlower,
      htop_deg]
    have : 1 * 1 ≤ m * N := Nat.mul_le_mul hm hN_pos
    omega

/-- Total coordinate degree bound on `k[X][X]`: `deg2 P ≤ D` means `P.natDegree ≤ D` and every
coefficient has `natDegree ≤ D`. -/
private noncomputable def maxCoordDeg (P : k[X][X]) : ℕ :=
  max P.natDegree (P.support.sup fun i => (P.coeff i).natDegree)

private lemma natDegree_le_maxCoordDeg (P : k[X][X]) : P.natDegree ≤ maxCoordDeg P :=
  le_max_left _ _

private lemma coeff_natDegree_le_maxCoordDeg (P : k[X][X]) (i : ℕ) :
    (P.coeff i).natDegree ≤ maxCoordDeg P := by
  by_cases h : P.coeff i = 0
  · simp [h]
  · exact le_trans (Finset.le_sup (f := fun j => (P.coeff j).natDegree)
      (Polynomial.mem_support_iff.mpr h)) (le_max_right _ _)

private lemma maxCoordDeg_mul_le (P Q : k[X][X]) :
    maxCoordDeg (P * Q) ≤ maxCoordDeg P + maxCoordDeg Q := by
  refine max_le ?_ ?_
  · exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_le_maxCoordDeg P)
      (natDegree_le_maxCoordDeg Q))
  · rw [Finset.sup_le_iff]
    intro i _
    rw [Polynomial.coeff_mul]
    exact natDegree_sum_le_of_forall _ _ _ fun jk _ =>
      le_trans Polynomial.natDegree_mul_le
        (add_le_add (coeff_natDegree_le_maxCoordDeg P jk.1) (coeff_natDegree_le_maxCoordDeg Q jk.2))

private lemma maxCoordDeg_pow_le (P : k[X][X]) :
    ∀ n : ℕ, maxCoordDeg (P ^ n) ≤ n * maxCoordDeg P
  | 0 => by
    simp only [pow_zero, zero_mul, maxCoordDeg, Polynomial.natDegree_one]
    refine max_le le_rfl ?_
    rw [Finset.sup_le_iff]
    intro i hi
    rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hi
    split_ifs at hi with h
    · subst h; simp
    · exact absurd rfl hi
  | n + 1 => by
    rw [pow_succ, add_mul, one_mul]
    exact le_trans (maxCoordDeg_mul_le _ _) (Nat.add_le_add_right (maxCoordDeg_pow_le P n) _)

private lemma finrank_span_finset_le {V : Type*} [AddCommGroup V] [Module k V] (S : Finset V) :
    Module.finrank k (Submodule.span k (S : Set V)) ≤ S.card := by
  classical
  have h := finrank_span_le_card (R := k) (S : Set V)
  have heq : (S : Set V).toFinset = S := by ext x; simp
  rwa [heq] at h

/-- The `k`-subspace of `k[X][X]` spanned by monomials `C (X^i) * X^j` with `i, j ≤ M` is
finite-dimensional of `finrank ≤ (M + 1)^2` and contains every `Q` with `maxCoordDeg Q ≤ M`. -/
private lemma exists_bounded_coordDeg_submodule (M : ℕ) :
    ∃ W : Submodule k k[X][X], Module.Finite k W ∧ Module.finrank k W ≤ (M + 1) ^ 2 ∧
      ∀ Q : k[X][X], maxCoordDeg Q ≤ M → Q ∈ W := by
  classical
  let S : Finset k[X][X] :=
    (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).image
      fun p : ℕ × ℕ => Polynomial.C ((Polynomial.X : k[X]) ^ p.1) * (Polynomial.X : k[X][X]) ^ p.2
  refine ⟨Submodule.span k (S : Set k[X][X]), Module.Finite.span_of_finite k S.finite_toSet, ?_, ?_⟩
  · calc Module.finrank k (Submodule.span k (S : Set k[X][X]))
        ≤ S.card := finrank_span_finset_le S
      _ ≤ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).card := Finset.card_image_le
      _ = (M + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
  · intro Q hQ
    rw [Polynomial.as_sum_range_C_mul_X_pow Q]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjM : j ≤ M := le_trans (Nat.lt_succ_iff.mp hj) (le_trans (natDegree_le_maxCoordDeg Q) hQ)
    rw [Polynomial.as_sum_range_C_mul_X_pow (Q.coeff j), map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hiM : i ≤ M := le_trans (Nat.lt_succ_iff.mp hi)
      (le_trans (coeff_natDegree_le_maxCoordDeg Q j) hQ)
    have hsmul : Polynomial.C (Polynomial.C ((Q.coeff j).coeff i) * (Polynomial.X : k[X]) ^ i) *
        (Polynomial.X : k[X][X]) ^ j =
        ((Q.coeff j).coeff i) •
          (Polynomial.C ((Polynomial.X : k[X]) ^ i) * (Polynomial.X : k[X][X]) ^ j) := by
      rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] k[X][X],
        Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, mul_assoc]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, rfl⟩

/-- Abstract pigeonhole linear dependence inside a finite-dimensional submodule `W ≤ V`. -/
private lemma exists_linear_dep_of_mem_submodule {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (W : Submodule k V) [Module.Finite k W]
    (f : ι → V) (hf : ∀ t, f t ∈ W) (hcard : Module.finrank k W < Fintype.card ι) :
    ∃ g : ι → k, (∑ t, g t • f t = 0) ∧ ∃ t₀, g t₀ ≠ 0 := by
  let v : ι → W := fun t => ⟨f t, hf t⟩
  have hnotli : ¬ LinearIndependent k v := fun hli =>
    not_lt_of_ge hli.fintype_card_le_finrank hcard
  have hnotli' : ¬ (∀ g : ι → k, ∑ t : ι, g t • v t = 0 → ∀ t : ι, g t = 0) :=
    fun h => hnotli (Fintype.linearIndependent_iff.mpr h)
  push Not at hnotli'
  obtain ⟨g, hsum0, t₀, hgne⟩ := hnotli'
  refine ⟨g, ?_, t₀, hgne⟩
  have := congrArg W.subtype hsum0
  simpa [v] using this

/-- Given explicit bounds `D, m, M` with `3 * D * m ≤ M` and `(M + 1)^2 < (m + 1)^3`, any three
polynomials in `k[X][X]` of `maxCoordDeg ≤ D` satisfy a nontrivial `k`-linear relation among
their monomials `P₁^i * P₂^j * P₃^l`. -/
private lemma exists_triple_linear_dep_of_bound (P₁ P₂ P₃ : k[X][X]) (D m M : ℕ)
    (h1 : maxCoordDeg P₁ ≤ D) (h2 : maxCoordDeg P₂ ≤ D) (h3 : maxCoordDeg P₃ ≤ D)
    (hM : 3 * D * m ≤ M) (hstrict : (M + 1) ^ 2 < (m + 1) ^ 3) :
    ∃ (g : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → k),
      (∑ t, g t • (P₁ ^ (t.1 : ℕ) * P₂ ^ (t.2.1 : ℕ) * P₃ ^ (t.2.2 : ℕ)) = 0) ∧
      ∃ t₀, g t₀ ≠ 0 := by
  obtain ⟨W, hfinW, hrankW, hmemW⟩ := exists_bounded_coordDeg_submodule (k := k) M
  let ι := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)
  have hdeg_mon : ∀ t : ι, maxCoordDeg (P₁ ^ (t.1 : ℕ) * P₂ ^ (t.2.1 : ℕ) * P₃ ^ (t.2.2 : ℕ)) ≤ M := by
    intro ⟨i, j, l⟩
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.2
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
    have hl : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
    have hmul1 := maxCoordDeg_mul_le (P₁ ^ (i : ℕ) * P₂ ^ (j : ℕ)) (P₃ ^ (l : ℕ))
    have hmul2 := maxCoordDeg_mul_le (P₁ ^ (i : ℕ)) (P₂ ^ (j : ℕ))
    have hp1 := maxCoordDeg_pow_le P₁ (i : ℕ)
    have hp2 := maxCoordDeg_pow_le P₂ (j : ℕ)
    have hp3 := maxCoordDeg_pow_le P₃ (l : ℕ)
    have hb1 := Nat.mul_le_mul hi h1
    have hb2 := Nat.mul_le_mul hj h2
    have hb3 := Nat.mul_le_mul hl h3
    linarith
  have hcard : Module.finrank k W < Fintype.card ι := by
    have hcard_eq : Fintype.card ι = (m + 1) ^ 3 := by
      simp only [ι, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hcard_eq]
    exact lt_of_le_of_lt hrankW hstrict
  exact exists_linear_dep_of_mem_submodule W
    (fun t : ι => P₁ ^ (t.1 : ℕ) * P₂ ^ (t.2.1 : ℕ) * P₃ ^ (t.2.2 : ℕ))
    (fun t => hmemW _ (hdeg_mon t)) hcard

/-- Any three polynomials in `k[X][X]` satisfy a nontrivial `k`-linear relation among their
monomials `P₁^i * P₂^j * P₃^l`. -/
private lemma exists_triple_linear_dep (P₁ P₂ P₃ : k[X][X]) :
    ∃ (m : ℕ) (g : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → k),
      (∑ t, g t • (P₁ ^ (t.1 : ℕ) * P₂ ^ (t.2.1 : ℕ) * P₃ ^ (t.2.2 : ℕ)) = 0) ∧
      ∃ t₀, g t₀ ≠ 0 := by
  let D : ℕ := max (maxCoordDeg P₁) (max (maxCoordDeg P₂) (maxCoordDeg P₃)) + 1
  let m : ℕ := 9 * D ^ 2 + 10 * D + 10
  let M : ℕ := 3 * D * m
  have hD1 : 1 ≤ D := by omega
  have hstrict : (M + 1) ^ 2 < (m + 1) ^ 3 := by
    dsimp only [M, m]
    nlinarith
  obtain ⟨g, hval, ht₀⟩ := exists_triple_linear_dep_of_bound P₁ P₂ P₃ D m M
    (by omega) (by omega) (by omega) le_rfl hstrict
  exact ⟨m, g, hval, ht₀⟩

/-- Any two elements of `B` (where `B[X] ≃ₐ[k] k[X][X]`) are algebraically dependent over `k`. -/
private lemma exists_nonzero_poly_relation {B : Type*} [CommRing B] [Algebra k B]
    (e : k[X][X] ≃ₐ[k] B[X]) (b₀ c : B) :
    ∃ F : k[X][X], F ≠ 0 ∧ (F.map (Polynomial.aeval (R := k) b₀).toRingHom).eval c = 0 := by
  classical
  obtain ⟨m, g, hval, ⟨⟨i₀, j₀, l₀⟩, hgne⟩⟩ :=
    exists_triple_linear_dep (e.symm (Polynomial.C b₀)) (e.symm (Polynomial.C c)) (e.symm Polynomial.X)
  -- Map back to B[X] via e
  have hsumB : ∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      g t • (Polynomial.C (b₀ ^ (t.1 : ℕ) * c ^ (t.2.1 : ℕ)) *
      (Polynomial.X : B[X]) ^ (t.2.2 : ℕ)) = 0 := by
    have he := congrArg e hval
    simp only [map_sum, map_smul, map_mul, map_pow, map_zero,
      AlgEquiv.apply_symm_apply] at he
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [map_mul, map_pow]
  -- Extract coefficient of X ^ l₀ in B[X]
  have hcoeff0 : ∑ p : Fin (m + 1) × Fin (m + 1),
      g (p.1, p.2, l₀) • (b₀ ^ (p.1 : ℕ) * c ^ (p.2 : ℕ)) = 0 := by
    have hc0 := congrArg (fun q : B[X] => q.coeff (l₀ : ℕ)) hsumB
    rw [Polynomial.coeff_zero, coeff_finset_sum] at hc0
    have hsplit : ∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        (g t • (Polynomial.C (b₀ ^ (t.1 : ℕ) * c ^ (t.2.1 : ℕ)) *
        (Polynomial.X : B[X]) ^ (t.2.2 : ℕ))).coeff (l₀ : ℕ) =
        ∑ p : Fin (m + 1) × Fin (m + 1), ∑ l : Fin (m + 1),
          (g (p.1, p.2, l) • (Polynomial.C (b₀ ^ (p.1 : ℕ) * c ^ (p.2 : ℕ)) *
            (Polynomial.X : B[X]) ^ (l : ℕ))).coeff (l₀ : ℕ) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hsplit] at hc0
    refine Eq.trans ?_ hc0
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
    rw [Finset.sum_eq_single l₀]
    · rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro l _ hl
      have hne : (l₀ : ℕ) ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (fun h => absurd h hne), smul_zero]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  -- Package as F(U, V) ∈ k[U][V]
  let F : k[X][X] := ∑ j : Fin (m + 1),
    Polynomial.C (∑ i : Fin (m + 1), Polynomial.C (g (i, j, l₀)) * (Polynomial.X : k[X]) ^ (i : ℕ)) *
      (Polynomial.X : k[X][X]) ^ (j : ℕ)
  refine ⟨F, ?_, ?_⟩
  · intro hF0
    have hcoeff_j : F.coeff (j₀ : ℕ) = 0 := by rw [hF0, Polynomial.coeff_zero]
    have hFj : F.coeff (j₀ : ℕ) =
        ∑ i : Fin (m + 1), Polynomial.C (g (i, j₀, l₀)) * (Polynomial.X : k[X]) ^ (i : ℕ) := by
      dsimp only [F]
      rw [coeff_finset_sum, Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_C_mul_X_pow]
        simp
      · intro j _ hj
        have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => absurd h hne)]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hFj] at hcoeff_j
    have hci : (∑ i : Fin (m + 1), Polynomial.C (g (i, j₀, l₀)) *
        (Polynomial.X : k[X]) ^ (i : ℕ)).coeff (i₀ : ℕ) = 0 := by
      rw [hcoeff_j, Polynomial.coeff_zero]
    rw [coeff_finset_sum, Finset.sum_eq_single i₀] at hci
    · simp only [Polynomial.coeff_C_mul_X_pow, ite_true] at hci
      exact hgne hci
    · intro i _ hi
      have hne : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · dsimp only [F]
    change Polynomial.evalRingHom c
      ((∑ j : Fin (m + 1), Polynomial.C (∑ i : Fin (m + 1),
          Polynomial.C (g (i, j, l₀)) * (Polynomial.X : k[X]) ^ (i : ℕ)) *
        (Polynomial.X : k[X][X]) ^ (j : ℕ)).map (Polynomial.aeval (R := k) b₀).toRingHom) = 0
    rw [Polynomial.map_sum, map_sum, ← hcoeff0, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    change Polynomial.aeval (R := k) b₀
      (∑ i : Fin (m + 1), Polynomial.C (g (i, j, l₀)) * (Polynomial.X : k[X]) ^ (i : ℕ)) *
        c ^ (j : ℕ) = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def, mul_assoc]

/-- The specialization `ι : B →ₐ[k] k[X]` is injective whenever `1 ≤ (ι b₀).natDegree`. -/
private lemma specialization_injective {B : Type*} [CommRing B] [Algebra k B] [IsDomain B]
    (e : k[X][X] ≃ₐ[k] B[X]) (ι : B →ₐ[k] k[X]) (b₀ : B) (hb₀ : 1 ≤ (ι b₀).natDegree) :
    Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hc0
  -- Get a nonzero polynomial F ∈ k[X][X] with (F.map (aeval b₀)).eval c = 0
  obtain ⟨F₀, hF₀_ne, hF₀_eval⟩ := exists_nonzero_poly_relation e b₀ c
  -- Pick F with minimal natDegree among nonzero F satisfying (F.map (aeval b₀)).eval c = 0
  let P : ℕ → Prop := fun d => ∃ F : k[X][X], F ≠ 0 ∧ F.natDegree = d ∧
    (F.map (Polynomial.aeval (R := k) b₀).toRingHom).eval c = 0
  have hPex : ∃ d, P d := ⟨F₀.natDegree, F₀, hF₀_ne, rfl, hF₀_eval⟩
  classical
  let d := Nat.find hPex
  obtain ⟨F, hF_ne, hF_deg, hF_eval⟩ := Nat.find_spec hPex
  have hF0_ne : F.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨G, hFG⟩ := Polynomial.X_dvd_iff.mpr h0
    have hG_ne : G ≠ 0 := by intro hG0; rw [hG0, mul_zero] at hFG; exact hF_ne hFG
    have hG_deg : G.natDegree < d := by
      dsimp only [d]
      rw [← hF_deg, hFG, Polynomial.natDegree_X_mul hG_ne]
      omega
    have hG_eval : (G.map (Polynomial.aeval (R := k) b₀).toRingHom).eval c = 0 := by
      have hmul : c * (G.map (Polynomial.aeval (R := k) b₀).toRingHom).eval c = 0 := by
        have := hF_eval
        rw [hFG, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at this
        exact this
      exact (mul_eq_zero.mp hmul).resolve_left hc0
    exact Nat.find_min hPex hG_deg ⟨G, hG_ne, rfl, hG_eval⟩
  have hmap_eval : Polynomial.aeval (ι b₀) (F.coeff 0) = 0 := by
    have h1 := congrArg ι hF_eval
    rw [map_zero] at h1
    have h2 : ι ((F.map (Polynomial.aeval (R := k) b₀).toRingHom).eval c) =
        (F.map (ι.toRingHom.comp (Polynomial.aeval (R := k) b₀).toRingHom)).eval (ι c) := by
      rw [Polynomial.eval_map, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ F (Polynomial.aeval (R := k) b₀).toRingHom ι.toRingHom c
    rw [h2, hc, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
    have hcomp : ι.toRingHom.comp (Polynomial.aeval (R := k) b₀).toRingHom =
        (Polynomial.aeval (R := k) (ι b₀)).toRingHom := by
      ext r
      · simp
      · simp
    rw [hcomp] at h1
    exact h1
  exact hF0_ne ((injective_iff_map_eq_zero _).mp (aeval_injective_of_natDegree_pos hb₀) _ hmap_eval)

/-! ### Step 3: Lüroth's theorem over an arbitrary field `k` -/

/-- The maximum of `natDegree` of `P` and `Q` for `P, Q ∈ k[X]`. -/
private noncomputable def maxDeg (P Q : k[X]) : ℕ := max P.natDegree Q.natDegree

/-- Any element `u ∈ FractionRing k[X]` can be written as `algebraMap P / algebraMap Q` with
`P, Q ∈ k[X]` coprime and `Q ≠ 0`. -/
private lemma exists_coprime_num_denom (u : FractionRing k[X]) :
    ∃ P Q : k[X], Q ≠ 0 ∧ IsCoprime P Q ∧
      u = algebraMap k[X] (FractionRing k[X]) P / algebraMap k[X] (FractionRing k[X]) Q := by
  classical
  obtain ⟨⟨p, q⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors k[X]) u
  have hq0 : (q : k[X]) ≠ 0 := nonZeroDivisors.ne_zero q.2
  let g : k[X] := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun hg0 => hq0 (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_right p q))
  obtain ⟨P, hP⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_right p q
  have hQ0 : Q ≠ 0 := fun h0 => hq0 (by rw [hQ, h0, mul_zero])
  have hcop : IsCoprime P Q := by
    have hbez : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA p q * P + EuclideanDomain.gcdB p q * Q)
        = (g * P) * EuclideanDomain.gcdA p q + (g * Q) * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hP, ← hQ]
      _ = g * 1 := by rw [← hbez, mul_one]
  refine ⟨P, Q, hQ0, hcop, ?_⟩
  have hQ_neF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
    algebraMap_frac_ne_zero hQ0
  have hg_neF : algebraMap k[X] (FractionRing k[X]) g ≠ 0 :=
    algebraMap_frac_ne_zero hg_ne
  rw [eq_div_iff hQ_neF]
  apply mul_left_cancel₀ hg_neF
  calc algebraMap k[X] (FractionRing k[X]) g * (u * algebraMap k[X] (FractionRing k[X]) Q)
      = u * (algebraMap k[X] (FractionRing k[X]) g * algebraMap k[X] (FractionRing k[X]) Q) := by ring
    _ = u * algebraMap k[X] (FractionRing k[X]) (q : k[X]) := by rw [← map_mul, ← hQ]
    _ = algebraMap k[X] (FractionRing k[X]) p := hu
    _ = algebraMap k[X] (FractionRing k[X]) g * algebraMap k[X] (FractionRing k[X]) P := by
        rw [hP, map_mul]

/-- If `P, Q ∈ k[X]` are coprime with `1 ≤ maxDeg P Q`, then `P` and `Q` are `k`-linearly
independent, hence any `h ∈ k[T]` dividing `P(T) * Q(X) - Q(T) * P(X)` in `k[X][T]` is a unit. -/
private lemma unit_of_dvd_luroth_poly {P Q : k[X]} (hcop : IsCoprime P Q)
    (hdeg : 1 ≤ maxDeg P Q) {h : k[X]}
    (hdvd : Polynomial.map Polynomial.C h ∣
      (P.map Polynomial.C * Polynomial.C Q - Q.map Polynomial.C * Polynomial.C P)) :
    IsUnit h := by
  -- Work by looking at coefficients in X (i.e. swap variables via eval₂ or coefficient extraction)
  -- For any r, the coeff of X^r in P(T)*Q(X) - Q(T)*P(X) is Q.coeff r • P(T) - P.coeff r • Q(T)
  -- First show there exist r, s with Q.coeff r * P.coeff s - P.coeff r * Q.coeff s ≠ 0
  have hlinind : ∃ r s : ℕ, Q.coeff r * P.coeff s - P.coeff r * Q.coeff s ≠ 0 := by
    by_contra hdep
    push Not at hdep
    -- Either Q = 0 (then P is a unit, contradicting hdeg) or Q ≠ 0 and P = c • Q
    by_cases hQ0 : Q = 0
    · rw [hQ0, isCoprime_zero_right] at hcop
      have hPdeg : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
      simp [maxDeg, hQ0, hPdeg] at hdeg
    · let r₀ := Q.natDegree
      have hQr₀ : Q.coeff r₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      let c : k := P.coeff r₀ / Q.coeff r₀
      have hPQ : P = Polynomial.C c * Q := by
        ext s
        rw [Polynomial.coeff_C_mul]
        have hs := hdep r₀ s
        have heq1 : Q.coeff r₀ * P.coeff s = P.coeff r₀ * Q.coeff s := sub_eq_zero.mp hs
        dsimp only [c]
        field_simp [hQr₀]
        linear_combination heq1
      rw [hPQ] at hcop
      have hQunit : IsUnit Q := by
        obtain ⟨a, b, hab⟩ := hcop
        refine isUnit_of_mul_eq_one' Q (a * Polynomial.C c + b) ?_
        linear_combination hab
      have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQunit
      have hPdeg : P.natDegree ≤ 0 := by
        rw [hPQ]
        exact le_trans (Polynomial.natDegree_C_mul_le c Q) (by omega)
      simp [maxDeg, hQdeg, show P.natDegree = 0 by omega] at hdeg
  obtain ⟨r, s, hdet⟩ := hlinind
  -- Define ring hom extracting the X^n coefficient of each T-coefficient: k[X][T] → k[T]
  -- Namely coeffX n (∑_i a_i(X) T^i) = ∑_i (a_i.coeff n) T^i
  let coeffX : ℕ → k[X][X] → k[X] := fun n G =>
    ∑ i ∈ G.support, Polynomial.C ((G.coeff i).coeff n) * (Polynomial.X : k[X]) ^ i
  have hcoeff_cx : ∀ (n : ℕ) (G : k[X][X]) (t : ℕ), (coeffX n G).coeff t = (G.coeff t).coeff n := by
    intro n G t
    dsimp only [coeffX]
    rw [coeff_finset_sum]
    by_cases ht : t ∈ G.support
    · rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro h; exact absurd ht h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp ht, Polynomial.coeff_zero]
      · intro i hi
        have hne : t ≠ i := fun h => ht (h ▸ hi)
        simp [hne]
  have hcoeffX_C_mul : ∀ n (f : k[X]) (R : k[X][X]),
      coeffX n (Polynomial.map Polynomial.C f * R) = f * coeffX n R := by
    intro n f R
    ext t
    rw [hcoeff_cx, Polynomial.coeff_mul, Polynomial.coeff_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hcoeff_cx]
  have hcoeffX_G : ∀ n, coeffX n (P.map Polynomial.C * Polynomial.C Q -
      Q.map Polynomial.C * Polynomial.C P) =
      Polynomial.C (Q.coeff n) * P - Polynomial.C (P.coeff n) * Q := by
    intro n
    ext t
    rw [hcoeff_cx]
    simp [Polynomial.coeff_mul_C, Polynomial.coeff_map, mul_comm]
  obtain ⟨R, hR⟩ := hdvd
  have hdvd_n : ∀ n, h ∣ Polynomial.C (Q.coeff n) * P - Polynomial.C (P.coeff n) * Q := by
    intro n
    refine ⟨coeffX n R, ?_⟩
    rw [← hcoeffX_C_mul, ← hR, hcoeffX_G]
  have hd1 := hdvd_n r
  have hd2 := hdvd_n s
  have hdP : h ∣ Polynomial.C (Q.coeff r * P.coeff s - P.coeff r * Q.coeff s) * P := by
    have hcomb : Polynomial.C (Q.coeff r * P.coeff s - P.coeff r * Q.coeff s) * P =
        Polynomial.C (P.coeff s) * (Polynomial.C (Q.coeff r) * P - Polynomial.C (P.coeff r) * Q) -
        Polynomial.C (P.coeff r) * (Polynomial.C (Q.coeff s) * P - Polynomial.C (P.coeff s) * Q) := by
      simp only [map_sub, map_mul]; ring
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hdQ : h ∣ Polynomial.C (Q.coeff r * P.coeff s - P.coeff r * Q.coeff s) * Q := by
    have hcomb : Polynomial.C (Q.coeff r * P.coeff s - P.coeff r * Q.coeff s) * Q =
        Polynomial.C (Q.coeff s) * (Polynomial.C (Q.coeff r) * P - Polynomial.C (P.coeff r) * Q) -
        Polynomial.C (Q.coeff r) * (Polynomial.C (Q.coeff s) * P - Polynomial.C (P.coeff s) * Q) := by
      simp only [map_sub, map_mul]; ring
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hdet_u : IsUnit (Polynomial.C (Q.coeff r * P.coeff s - P.coeff r * Q.coeff s)) :=
    (isUnit_iff_ne_zero.mpr hdet).map Polynomial.C
  have h_dvd_P : h ∣ P := hdet_u.dvd_mul_left.mp hdP
  have h_dvd_Q : h ∣ Q := hdet_u.dvd_mul_left.mp hdQ
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : h ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right h_dvd_P a) (dvd_mul_of_dvd_right h_dvd_Q b)
  exact isUnit_of_dvd_one h1

/-- Every polynomial `G ∈ k[X][X]` has `T`-degree and `X`-degree; here `X` is the inner variable
(`k[X]`) and `T` is the outer variable (`k[X][X]`). Define `innerDeg G = sup_i (G.coeff i).natDegree`. -/
private noncomputable def innerDeg (G : k[X][X]) : ℕ :=
  G.support.sup fun i => (G.coeff i).natDegree

private lemma coeff_natDegree_le_innerDeg (G : k[X][X]) (i : ℕ) :
    (G.coeff i).natDegree ≤ innerDeg G := by
  by_cases h : G.coeff i = 0
  · simp [h]
  · exact Finset.le_sup (f := fun j => (G.coeff j).natDegree) (Polynomial.mem_support_iff.mpr h)

/-- `innerDeg (F * H) = innerDeg F + innerDeg H` for nonzero `F, H ∈ k[X][X]` (by viewing `k[X][X]`
with variables swapped, i.e., as a polynomial ring in the inner variable `X` over `k[T]`!). -/
private lemma innerDeg_mul {F H : k[X][X]} (hF : F ≠ 0) (hH : H ≠ 0) :
    innerDeg (F * H) = innerDeg F + innerDeg H := by
  let swapHom : k[X][X] →+* k[X][X] :=
    Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)
  have hswap_coeff : ∀ (G : k[X][X]) (n t : ℕ), ((swapHom G).coeff n).coeff t = (G.coeff t).coeff n := by
    intro G
    induction G using Polynomial.induction_on' with
    | add p q hp hq =>
      intro n t
      simp [map_add, hp, hq]
    | monomial m a =>
      intro n t
      have hm : swapHom (Polynomial.monomial m a) =
          a.map Polynomial.C * Polynomial.C ((Polynomial.X : k[X]) ^ m) := by
        change Polynomial.eval₂ (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)
            (Polynomial.monomial m a) = _
        rw [Polynomial.eval₂_monomial, Polynomial.coe_mapRingHom, map_pow]
      rw [hm, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_mul_X_pow',
        Polynomial.coeff_monomial]
      by_cases hmt : m = t
      · subst hmt; simp
      · by_cases hle : m ≤ t
        · have hsub : t - m ≠ 0 := by omega
          simp [hmt, hle, Polynomial.coeff_C, hsub]
        · simp [hmt, hle]
  have hswap_deg : ∀ G : k[X][X], (swapHom G).natDegree = innerDeg G := by
    intro G
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      ext t
      rw [hswap_coeff, Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (coeff_natDegree_le_innerDeg G t) hn)
    · dsimp only [innerDeg]
      rw [Finset.sup_le_iff]
      intro t ht
      by_cases h0 : (G.coeff t).natDegree = 0
      · omega
      · apply Polynomial.le_natDegree_of_ne_zero
        intro hzero
        have hc := congrArg (fun p : k[X] => p.coeff t) hzero
        rw [hswap_coeff, Polynomial.coeff_zero] at hc
        exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp ht) hc
  have hswap_ne : ∀ G : k[X][X], G ≠ 0 → swapHom G ≠ 0 := by
    intro G hG h0
    apply hG
    ext t n
    have := congrArg (fun Q : k[X][X] => (Q.coeff n).coeff t) h0
    rwa [hswap_coeff, Polynomial.coeff_zero, Polynomial.coeff_zero] at this
  rw [← hswap_deg, map_mul, Polynomial.natDegree_mul (hswap_ne F hF) (hswap_ne H hH),
    hswap_deg, hswap_deg]

/-- For coprime `P, Q ∈ k[X]`, `innerDeg (P(T) Q(X) - Q(T) P(X)) ≤ maxDeg P Q` and
`natDegree (P(T) Q(X) - Q(T) P(X)) = maxDeg P Q` when `1 ≤ maxDeg P Q`. -/
private lemma luroth_poly_degrees {P Q : k[X]} (hcop : IsCoprime P Q) (hdeg : 1 ≤ maxDeg P Q) :
    innerDeg (P.map Polynomial.C * Polynomial.C Q - Q.map Polynomial.C * Polynomial.C P) ≤ maxDeg P Q ∧
      (P.map Polynomial.C * Polynomial.C Q - Q.map Polynomial.C * Polynomial.C P).natDegree = maxDeg P Q := by
  set G : k[X][X] := P.map Polynomial.C * Polynomial.C Q - Q.map Polynomial.C * Polynomial.C P
  have hG_coeff : ∀ i, G.coeff i = P.coeff i • Q - Q.coeff i • P := by
    intro i
    dsimp only [G]
    simp [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def,
      Polynomial.algebraMap_eq]
  constructor
  · dsimp only [innerDeg]
    rw [Finset.sup_le_iff]
    intro i _
    rw [hG_coeff]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_smul_le (P.coeff i) Q) (le_max_right _ _)
    · exact le_trans (Polynomial.natDegree_smul_le (Q.coeff i) P) (le_max_left _ _)
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hG_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hi),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hi)]
      simp
    · -- Top coefficient at d = maxDeg P Q is nonzero because P, Q are coprime and d ≥ 1
      let d := maxDeg P Q
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hG_coeff]
      intro hzero
      have hPQ : P.coeff d • Q = Q.coeff d • P := sub_eq_zero.mp hzero
      by_cases hPd : P.natDegree = d
      · have hPc : P.coeff d ≠ 0 := by
          rw [← hPd]
          exact Polynomial.leadingCoeff_ne_zero.mpr (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hPd; omega)
        have hQ_eq : Q = Polynomial.C ((P.coeff d)⁻¹ * Q.coeff d) * P := by
          have h1 := congrArg ((P.coeff d)⁻¹ • ·) hPQ
          simp only [smul_smul, inv_mul_cancel₀ hPc, one_smul] at h1
          simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using h1
        rw [hQ_eq] at hcop
        have hPunit : IsUnit P := by
          obtain ⟨a, b, hab⟩ := hcop
          refine isUnit_of_mul_eq_one' P (a + b * Polynomial.C ((P.coeff d)⁻¹ * Q.coeff d)) ?_
          linear_combination hab
        have := Polynomial.natDegree_eq_zero_of_isUnit hPunit
        omega
      · have hQd : Q.natDegree = d := by dsimp only [d, maxDeg] at *; omega
        have hQc : Q.coeff d ≠ 0 := by
          rw [← hQd]
          exact Polynomial.leadingCoeff_ne_zero.mpr (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hQd; omega)
        have hP_eq : P = Polynomial.C ((Q.coeff d)⁻¹ * P.coeff d) * Q := by
          have h1 := congrArg ((Q.coeff d)⁻¹ • ·) hPQ.symm
          simp only [smul_smul, inv_mul_cancel₀ hQc, one_smul] at h1
          simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using h1
        rw [hP_eq] at hcop
        have hQunit : IsUnit Q := by
          obtain ⟨a, b, hab⟩ := hcop
          refine isUnit_of_mul_eq_one' Q (a * Polynomial.C ((Q.coeff d)⁻¹ * P.coeff d) + b) ?_
          linear_combination hab
        have := Polynomial.natDegree_eq_zero_of_isUnit hQunit
        omega

/-- Helper: clearing denominators of a nonzero polynomial in `(FractionRing k[X])[T]` yields a
primitive polynomial in `k[X][T]` with the same `natDegree`. -/
private lemma exists_primitive_associated (f : (FractionRing k[X])[X]) (hf : f ≠ 0) :
    ∃ (F : k[X][X]) (c : FractionRing k[X]), c ≠ 0 ∧ F.IsPrimitive ∧
      F.map (algebraMap k[X] (FractionRing k[X])) = Polynomial.C c * f := by
  classical
  -- Clear denominators of all coefficients of f
  let D : k[X] := ∏ i ∈ f.support, (IsLocalization.sec (nonZeroDivisors k[X]) (f.coeff i)).2
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors k[X]) (f.coeff i)).2.2
  have hclear : ∀ i, ∃ a : k[X], algebraMap k[X] (FractionRing k[X]) a =
      algebraMap k[X] (FractionRing k[X]) D * f.coeff i := by
    intro i
    by_cases hi : i ∈ f.support
    · let s := IsLocalization.sec (nonZeroDivisors k[X]) (f.coeff i)
      let D' : k[X] := ∏ j ∈ f.support.erase i,
        (IsLocalization.sec (nonZeroDivisors k[X]) (f.coeff j)).2
      have hD_split : D = (s.2 : k[X]) * D' := by
        dsimp only [D, D', s]
        rw [← Finset.mul_prod_erase f.support _ hi]
      refine ⟨s.1 * D', ?_⟩
      have hsec : algebraMap k[X] (FractionRing k[X]) s.1 =
          algebraMap k[X] (FractionRing k[X]) (s.2 : k[X]) * f.coeff i :=
        IsLocalization.sec_spec' _ (f.coeff i)
      rw [hD_split, map_mul, map_mul, hsec]
      ring
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]
  let F₀ : k[X][X] := ∑ i ∈ f.support, Polynomial.C (Classical.choose (hclear i)) * Polynomial.X ^ i
  have hF₀_map : F₀.map (algebraMap k[X] (FractionRing k[X])) =
      Polynomial.C (algebraMap k[X] (FractionRing k[X]) D) * f := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [F₀]
    rw [coeff_finset_sum]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
        exact Classical.choose_spec (hclear i)
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]
      · intro j hj
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [hne]
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hF₀_map
    have hD_F : algebraMap k[X] (FractionRing k[X]) D ≠ 0 :=
      algebraMap_frac_ne_zero hD_ne
    have hCD : Polynomial.C (algebraMap k[X] (FractionRing k[X]) D) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hD_F
    exact (mul_ne_zero hCD hf) hF₀_map.symm
  -- Divide F₀ by its content (Finset.gcd of coefficients)
  let g : k[X] := F₀.content
  have hg_ne : g ≠ 0 := by
    intro h0
    exact hF₀_ne (Polynomial.content_eq_zero_iff.mp h0)
  have hg_dvd : Polynomial.C g ∣ F₀ := Polynomial.C_content_dvd F₀
  obtain ⟨F, hF_eq⟩ := hg_dvd
  have hF_prim : F.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_content_eq_one]
    have hcont := congrArg Polynomial.content hF_eq
    rw [Polynomial.content_C_mul] at hcont
    -- normalize g * F.content = g
    have hnorm_g : normalize g = g := Polynomial.normalize_content
    rw [hnorm_g] at hcont
    exact mul_left_cancel₀ hg_ne (by rw [← hcont, mul_one])
  refine ⟨F, (algebraMap k[X] (FractionRing k[X]) g)⁻¹ *
      algebraMap k[X] (FractionRing k[X]) D, ?_, hF_prim, ?_⟩
  · exact mul_ne_zero (inv_ne_zero (algebraMap_frac_ne_zero hg_ne))
      (algebraMap_frac_ne_zero hD_ne)
  · have hgF : algebraMap k[X] (FractionRing k[X]) g ≠ 0 :=
      algebraMap_frac_ne_zero hg_ne
    have hmap_eq : Polynomial.C (algebraMap k[X] (FractionRing k[X]) g) *
        F.map (algebraMap k[X] (FractionRing k[X])) =
        Polynomial.C (algebraMap k[X] (FractionRing k[X]) D) * f := by
      rw [← hF₀_map, hF_eq, Polynomial.map_mul, Polynomial.map_C]
    calc F.map (algebraMap k[X] (FractionRing k[X]))
        = Polynomial.C ((algebraMap k[X] (FractionRing k[X]) g)⁻¹) *
            (Polynomial.C (algebraMap k[X] (FractionRing k[X]) g) *
              F.map (algebraMap k[X] (FractionRing k[X]))) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hgF, map_one, one_mul]
      _ = Polynomial.C ((algebraMap k[X] (FractionRing k[X]) g)⁻¹ *
            algebraMap k[X] (FractionRing k[X]) D) * f := by
            rw [hmap_eq, ← mul_assoc, map_mul]

/-- Helper for Lüroth's theorem: if `L ≤ K ≤ FractionRing k[X]` with `x` algebraic over both,
`L(x) = K(x) = FractionRing k[X]`, and `deg(minpoly L x) ≤ deg(minpoly K x)`, then `L = K`. -/
private lemma intermediateField_eq_of_minpoly_le
    (L K : IntermediateField k (FractionRing k[X])) (hLK : L ≤ K)
    (hx_alg_K : IsIntegral K (algebraMap k[X] (FractionRing k[X]) Polynomial.X))
    (hx_alg_L : IsIntegral L (algebraMap k[X] (FractionRing k[X]) Polynomial.X))
    (hmin_le : (minpoly L (algebraMap k[X] (FractionRing k[X]) Polynomial.X)).natDegree ≤
      (minpoly K (algebraMap k[X] (FractionRing k[X]) Polynomial.X)).natDegree) :
    L = K := by
  let x : FractionRing k[X] := algebraMap k[X] (FractionRing k[X]) Polynomial.X
  have hadj : ∀ (M : IntermediateField k (FractionRing k[X])),
      IntermediateField.adjoin M ({x} : Set (FractionRing k[X])) = ⊤ := by
    intro M
    rw [eq_top_iff]
    intro y _
    obtain ⟨p, q, _, _, hy⟩ := exists_coprime_num_denom y
    rw [hy]
    have hpoly : ∀ r : k[X], algebraMap k[X] (FractionRing k[X]) r ∈
        IntermediateField.adjoin M ({x} : Set (FractionRing k[X])) := by
      intro r
      rw [Polynomial.as_sum_range_C_mul_X_pow r, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_mul, map_pow]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self M x) i)
      have hcr : algebraMap k[X] (FractionRing k[X]) (Polynomial.C (r.coeff i)) =
          algebraMap M (FractionRing k[X]) (algebraMap k M (r.coeff i)) := by
        simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
      rw [hcr]
      exact IntermediateField.algebraMap_mem _ _
    exact div_mem (hpoly p) (hpoly q)
  have hadjL : IntermediateField.adjoin L {x} = ⊤ := hadj L
  have hadjK : IntermediateField.adjoin K {x} = ⊤ := hadj K
  have hfinL_eq : Module.finrank L (FractionRing k[X]) = (minpoly L x).natDegree := by
    have h1 := IntermediateField.adjoin.finrank hx_alg_L
    have h2 : Module.finrank L (IntermediateField.adjoin L {x}) =
        Module.finrank L (FractionRing k[X]) := by
      rw [hadjL]
      exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← h2, h1]
  have hfinK_eq : Module.finrank K (FractionRing k[X]) = (minpoly K x).natDegree := by
    have h1 := IntermediateField.adjoin.finrank hx_alg_K
    have h2 : Module.finrank K (IntermediateField.adjoin K {x}) =
        Module.finrank K (FractionRing k[X]) := by
      rw [hadjK]
      exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← h2, h1]
  let : Algebra L K := (Subsemiring.inclusion hLK).toAlgebra
  have : IsScalarTower L K (FractionRing k[X]) := IsScalarTower.of_algebraMap_eq' rfl
  have hfin_pos_K : 0 < Module.finrank K (FractionRing k[X]) := by
    rw [hfinK_eq]
    exact minpoly.natDegree_pos hx_alg_K
  have hfin_top : FiniteDimensional L (⊤ : IntermediateField L (FractionRing k[X])) := by
    rw [← hadjL]
    exact IntermediateField.adjoin.finiteDimensional hx_alg_L
  have hfin_LF : FiniteDimensional L (FractionRing k[X]) :=
    Module.Finite.equiv (IntermediateField.topEquiv (F := L) (E := FractionRing k[X])).toLinearEquiv
  have hfin_LK : FiniteDimensional L K :=
    FiniteDimensional.left L K (FractionRing k[X])
  have hfin_KF : FiniteDimensional K (FractionRing k[X]) :=
    FiniteDimensional.right L K (FractionRing k[X])
  have hmul_rank : Module.finrank L K * Module.finrank K (FractionRing k[X]) =
      Module.finrank L (FractionRing k[X]) :=
    Module.finrank_mul_finrank L K (FractionRing k[X])
  have hrank_LK_le : Module.finrank L K ≤ 1 := by
    have hprod_le : Module.finrank L K * Module.finrank K (FractionRing k[X]) ≤
        1 * Module.finrank K (FractionRing k[X]) := by
      rw [one_mul, hmul_rank, hfinL_eq, hfinK_eq]
      exact hmin_le
    exact Nat.le_of_mul_le_mul_right hprod_le hfin_pos_K
  have hrank_LK_pos : 0 < Module.finrank L K := Module.finrank_pos
  have hrank_LK_eq : Module.finrank L K = 1 := by omega
  refine le_antisymm hLK ?_
  intro y hy
  have hsurj : Function.Surjective (algebraMap L K) := by
    have hrange_top : LinearMap.range (Algebra.linearMap L K) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (algebraMap L K).injective, Module.finrank_self,
        hrank_LK_eq]
    intro z
    have hz : z ∈ LinearMap.range (Algebra.linearMap L K) := by rw [hrange_top]; trivial
    exact hz
  obtain ⟨⟨z, hzL⟩, hz⟩ := hsurj ⟨y, hy⟩
  have : z = y := congrArg Subtype.val hz
  rwa [← this]

/-- **Lüroth's Theorem**: every intermediate field `K` of `FractionRing k[X] / k` containing a
nonconstant polynomial `g` is simple: `K = k(u)` for some `u ∈ K`. -/
private lemma luroth_theorem (K : IntermediateField k (FractionRing k[X]))
    (g : k[X]) (hg_deg : 1 ≤ g.natDegree)
    (hg_mem : algebraMap k[X] (FractionRing k[X]) g ∈ K) :
    ∃ u : FractionRing k[X], u ∈ K ∧ IntermediateField.adjoin k {u} = K := by
  let x : FractionRing k[X] := algebraMap k[X] (FractionRing k[X]) Polynomial.X
  -- Step 1: x is algebraic over K (root of g(T) - g ∈ K[T])
  have hx_alg : IsIntegral K x := by
    let p : K[X] := g.map (algebraMap k K) - Polynomial.C ⟨algebraMap k[X] (FractionRing k[X]) g, hg_mem⟩
    have hp_ne : p ≠ 0 := by
      intro h0
      have hdeg_p : p.natDegree = g.natDegree := by
        dsimp only [p]
        have h1 : (g.map (algebraMap k K)).natDegree = g.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective g
        have h2 : (Polynomial.C (⟨algebraMap k[X] (FractionRing k[X]) g, hg_mem⟩ : K)).natDegree <
            (g.map (algebraMap k K)).natDegree := by
          rw [Polynomial.natDegree_C, h1]; omega
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
      rw [h0, Polynomial.natDegree_zero] at hdeg_p
      omega
    refine IsAlgebraic.isIntegral ⟨p, hp_ne, ?_⟩
    -- eval₂ (algebraMap K (FractionRing k[X])) x p = 0
    have hmap : Polynomial.aeval x p = 0 := by
      dsimp only [p]
      rw [map_sub, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap, aeval_X_frac]
      exact sub_self _
    exact hmap
  let f : K[X] := minpoly K x
  have hf_monic : f.Monic := minpoly.monic hx_alg
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  -- Map f to (FractionRing k[X])[X]
  let fF : (FractionRing k[X])[X] := f.map (algebraMap K (FractionRing k[X]))
  have hfF_monic : fF.Monic := hf_monic.map _
  have hfF_ne : fF ≠ 0 := hfF_monic.ne_zero
  -- Not all coefficients of f lie in k (otherwise x would be algebraic over k!)
  have hexists_nonconst : ∃ i : ℕ, ((f.coeff i : FractionRing k[X])) ∉ Set.range (algebraMap k (FractionRing k[X])) := by
    by_contra hall
    push Not at hall
    choose c hc using hall
    let f₀ : k[X] := ∑ i ∈ f.support, Polynomial.C (c i) * Polynomial.X ^ i
    have hf₀_map : f₀.map (algebraMap k (FractionRing k[X])) = fF := by
      ext i
      rw [Polynomial.coeff_map]
      dsimp only [f₀, fF]
      rw [coeff_finset_sum, Polynomial.coeff_map]
      by_cases hi : i ∈ f.support
      · rw [Finset.sum_eq_single i]
        · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
          exact hc i
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hi, map_zero, map_zero]
        · intro j hj
          have hne : i ≠ j := fun h => hi (h ▸ hj)
          simp [hne]
    have hf₀_ne : f₀ ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hf₀_map; exact hfF_ne hf₀_map.symm
    have hf₀_eval : algebraMap k[X] (FractionRing k[X]) f₀ = 0 := by
      have hev : Polynomial.aeval x f₀ = 0 := by
        have h1 : Polynomial.aeval x f₀ = Polynomial.eval x fF := by
          rw [← hf₀_map, Polynomial.aeval_def, Polynomial.eval_map]
        rw [h1]
        have h2 := minpoly.aeval K x
        simpa [f, fF, Polynomial.aeval_def, Polynomial.eval_map] using h2
      rwa [aeval_X_frac] at hev
    exact hf₀_ne ((injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective k[X] (FractionRing k[X])) f₀ hf₀_eval)
  obtain ⟨i₀, hi₀⟩ := hexists_nonconst
  obtain ⟨u, hu_eq_f⟩ : ∃ u : FractionRing k[X], u = (f.coeff i₀ : FractionRing k[X]) := ⟨_, rfl⟩
  have hu_mem : u ∈ K := hu_eq_f ▸ (f.coeff i₀).2
  obtain ⟨P, Q, hQ_ne, hcop, hu_eq⟩ := exists_coprime_num_denom u
  have hPQ_deg : 1 ≤ maxDeg P Q := by
    by_contra h0
    have hP0 : P.natDegree = 0 := by dsimp only [maxDeg] at h0; omega
    have hQ0 : Q.natDegree = 0 := by dsimp only [maxDeg] at h0; omega
    apply hi₀
    refine ⟨P.coeff 0 / Q.coeff 0, ?_⟩
    have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP0
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
    rw [← hu_eq_f, hu_eq, hPc, hQc, map_div₀]
    congr 1 <;> simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]),
      Polynomial.algebraMap_eq]
  -- Now prove IntermediateField.adjoin k {u} = K via Gauss's lemma
  obtain ⟨L, hL_def⟩ : ∃ L : IntermediateField k (FractionRing k[X]),
      L = IntermediateField.adjoin k {u} := ⟨_, rfl⟩
  have hLK : L ≤ K := hL_def ▸ IntermediateField.adjoin_le_iff.mpr (by simpa using hu_mem)
  -- Clear denominators of fF to get primitive F ∈ k[X][T]
  obtain ⟨F, c, hc_ne, hF_prim, hF_map⟩ := exists_primitive_associated fF hfF_ne
  have hF_ne : F ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hF_map
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hfF_ne) hF_map.symm
  -- G(X, T) = P(T) * Q(X) - Q(T) * P(X) ∈ k[X][T]
  let G : k[X][X] := P.map Polynomial.C * Polynomial.C Q - Q.map Polynomial.C * Polynomial.C P
  -- In (FractionRing k[X])[T], fF ∣ G.map algebraMap
  have hfF_dvd_G : fF ∣ G.map (algebraMap k[X] (FractionRing k[X])) := by
    -- Look at G_K(T) = P(T) - u * Q(T) ∈ K[T]
    let GK : K[X] := P.map (algebraMap k K) - Polynomial.C ⟨u, hu_mem⟩ * Q.map (algebraMap k K)
    have hGK_eval : Polynomial.aeval x GK = 0 := by
      dsimp only [GK]
      rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap,
        Polynomial.aeval_map_algebraMap, aeval_X_frac, aeval_X_frac]
      change algebraMap k[X] (FractionRing k[X]) P - u * algebraMap k[X] (FractionRing k[X]) Q = 0
      have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
        algebraMap_frac_ne_zero hQ_ne
      rw [hu_eq, div_mul_cancel₀ _ hQF, sub_self]
    have hf_dvd_GK : f ∣ GK := minpoly.dvd K x hGK_eval
    have hfF_dvd_GKF : fF ∣ GK.map (algebraMap K (FractionRing k[X])) :=
      Polynomial.map_dvd (algebraMap K (FractionRing k[X])) hf_dvd_GK
    have hG_eq : G.map (algebraMap k[X] (FractionRing k[X])) =
        Polynomial.C (algebraMap k[X] (FractionRing k[X]) Q) *
          GK.map (algebraMap K (FractionRing k[X])) := by
      dsimp only [G, GK]
      have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
        algebraMap_frac_ne_zero hQ_ne
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
      have hcomp1 : (algebraMap k[X] (FractionRing k[X])).comp Polynomial.C =
          (algebraMap K (FractionRing k[X])).comp (algebraMap k K) := by
        ext r
        simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
      rw [hcomp1]
      have huQ : Polynomial.C (algebraMap k[X] (FractionRing k[X]) Q) * Polynomial.C u =
          Polynomial.C (algebraMap k[X] (FractionRing k[X]) P) := by
        rw [← map_mul, hu_eq, mul_div_cancel₀ _ hQF]
      change P.map _ * Polynomial.C _ - Q.map _ * Polynomial.C _ =
        Polynomial.C _ * (P.map _ - Polynomial.C u * Q.map _)
      rw [mul_sub, ← mul_assoc, huQ]
      ring
    rw [hG_eq]
    exact dvd_mul_of_dvd_right hfF_dvd_GKF _
  -- By Gauss's lemma, F ∣ G in k[X][T]!
  have hF_dvd_GF : F.map (algebraMap k[X] (FractionRing k[X])) ∣
      G.map (algebraMap k[X] (FractionRing k[X])) := by
    rw [hF_map]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)).mul_left_dvd.mpr hfF_dvd_G
  have hF_dvd_G : F ∣ G :=
    (hF_prim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing k[X])).mpr hF_dvd_GF
  obtain ⟨H, hGH⟩ := hF_dvd_G
  have hG_degs : innerDeg G ≤ maxDeg P Q ∧ G.natDegree = maxDeg P Q :=
    luroth_poly_degrees hcop hPQ_deg
  have hG_ne : G ≠ 0 := by
    intro h0; have := hG_degs.2; rw [h0, Polynomial.natDegree_zero] at this; omega
  have hH_ne : H ≠ 0 := fun h0 => hG_ne (by rw [hGH, h0, mul_zero])
  -- Show maxDeg P Q ≤ innerDeg F
  have hinner_F : maxDeg P Q ≤ innerDeg F := by
    -- From F.map algebraMap = C c * fF, at i₀ and n = f.natDegree:
    -- F.coeff i₀ / F.coeff n = u = P / Q in FractionRing k[X]
    let n := f.natDegree
    have hFn : algebraMap k[X] (FractionRing k[X]) (F.coeff n) = c := by
      have h1 := congrArg (fun q => q.coeff n) hF_map
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h1
      have hlead : fF.coeff n = 1 := by
        dsimp only [fF, n]
        rw [Polynomial.coeff_map, hf_monic.coeff_natDegree, map_one]
      rw [hlead, mul_one] at h1
      exact h1
    have hFi₀ : algebraMap k[X] (FractionRing k[X]) (F.coeff i₀) = c * u := by
      have h1 := congrArg (fun q => q.coeff i₀) hF_map
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h1
      have hc0 : fF.coeff i₀ = u := by
        dsimp only [fF]
        rw [Polynomial.coeff_map, hu_eq_f]
        rfl
      rw [hc0] at h1
      exact h1
    have hcross : F.coeff i₀ * Q = F.coeff n * P := by
      apply IsFractionRing.injective k[X] (FractionRing k[X])
      have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
        algebraMap_frac_ne_zero hQ_ne
      rw [map_mul, map_mul, hFi₀, hFn, hu_eq]
      field_simp [hQF]
    have hP_dvd : P ∣ F.coeff i₀ := hcop.dvd_of_dvd_mul_right ⟨F.coeff n, by rw [hcross, mul_comm]⟩
    have hQ_dvd : Q ∣ F.coeff n := hcop.symm.dvd_of_dvd_mul_right ⟨F.coeff i₀, by rw [← hcross, mul_comm]⟩
    have hFn_ne : F.coeff n ≠ 0 := fun h0 => hc_ne (by rw [← hFn, h0, map_zero])
    have hQ_le : Q.natDegree ≤ (F.coeff n).natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd hFn_ne
    have hP_le : P.natDegree ≤ innerDeg F := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hFi₀_ne : F.coeff i₀ ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hcross
          exact (mul_ne_zero hFn_ne hP0) hcross.symm
        exact le_trans (Polynomial.natDegree_le_of_dvd hP_dvd hFi₀_ne) (coeff_natDegree_le_innerDeg F i₀)
    exact max_le hP_le (le_trans hQ_le (coeff_natDegree_le_innerDeg F n))
  -- Compare innerDeg: innerDeg F + innerDeg H = innerDeg G ≤ maxDeg P Q ≤ innerDeg F ⇒ innerDeg H = 0
  have hinner_H : innerDeg H = 0 := by
    have h1 := innerDeg_mul hF_ne hH_ne
    rw [← hGH] at h1
    have h2 := hG_degs.1
    omega
  -- So H = h.map C for some h ∈ k[X]
  let h : k[X] := ∑ i ∈ H.support, Polynomial.C ((H.coeff i).coeff 0) * Polynomial.X ^ i
  have hH_eq : H = h.map Polynomial.C := by
    ext i j
    refine congrArg (fun p : k[X] => p.coeff j) ?_
    rw [Polynomial.coeff_map]
    dsimp only [h]
    rw [coeff_finset_sum]
    by_cases hi : i ∈ H.support
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
        have hd0 : (H.coeff i).natDegree = 0 := by
          have := coeff_natDegree_le_innerDeg H i; omega
        exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      · intro j' _ hj'; simp [hj'.symm]
      · intro h'; exact absurd hi h'
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
      · intro j' hj'
        have hne : i ≠ j' := fun h' => hi (h' ▸ hj')
        simp [hne]
  have hh_unit : IsUnit h := unit_of_dvd_luroth_poly hcop hPQ_deg
    ⟨F, by change G = h.map Polynomial.C * F; rw [← hH_eq, mul_comm, ← hGH]⟩
  have hH_deg0 : H.natDegree = 0 := by
    rw [hH_eq, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
    exact Polynomial.natDegree_eq_zero_of_isUnit hh_unit
  -- Hence f.natDegree = F.natDegree = G.natDegree = maxDeg P Q
  have hf_deg_eq : f.natDegree = maxDeg P Q := by
    have h1 : F.natDegree = G.natDegree := by
      have := congrArg Polynomial.natDegree hGH
      rw [Polynomial.natDegree_mul hF_ne hH_ne, hH_deg0, add_zero] at this
      exact this.symm
    have h2 : F.natDegree = fF.natDegree := by
      have hmap_deg : (F.map (algebraMap k[X] (FractionRing k[X]))).natDegree = F.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (FractionRing k[X])) F
      rw [← hmap_deg, hF_map, Polynomial.natDegree_C_mul hc_ne]
    have h3 : fF.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K (FractionRing k[X])).injective f
    rw [← h3, ← h2, h1, hG_degs.2]
  -- Now show L = K by comparing finrank over L and over K of FractionRing k[X]
  -- x is a root of GL(T) = P(T) - u * Q(T) ∈ L[T] of degree ≤ maxDeg P Q = f.natDegree
  have huL : u ∈ L := hL_def ▸ IntermediateField.mem_adjoin_simple_self k u
  let GL : L[X] := P.map (algebraMap k L) - Polynomial.C ⟨u, huL⟩ * Q.map (algebraMap k L)
  have hGL_ne : GL ≠ 0 := by
    intro h0
    have hmap0 := congrArg (Polynomial.map (algebraMap L (FractionRing k[X]))) h0
    rw [Polynomial.map_zero] at hmap0
    have hGQ : G.map (algebraMap k[X] (FractionRing k[X])) =
        Polynomial.C (algebraMap k[X] (FractionRing k[X]) Q) *
          GL.map (algebraMap L (FractionRing k[X])) := by
      dsimp only [G, GL]
      have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
        algebraMap_frac_ne_zero hQ_ne
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
      have hcomp1 : (algebraMap k[X] (FractionRing k[X])).comp Polynomial.C =
          (algebraMap L (FractionRing k[X])).comp (algebraMap k L) := by
        ext r
        simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
      rw [hcomp1]
      have huQ : Polynomial.C (algebraMap k[X] (FractionRing k[X]) Q) * Polynomial.C u =
          Polynomial.C (algebraMap k[X] (FractionRing k[X]) P) := by
        rw [← map_mul, hu_eq, mul_div_cancel₀ _ hQF]
      change P.map _ * Polynomial.C _ - Q.map _ * Polynomial.C _ =
        Polynomial.C _ * (P.map _ - Polynomial.C u * Q.map _)
      rw [mul_sub, ← mul_assoc, huQ]
      ring
    rw [hmap0, mul_zero] at hGQ
    exact hG_ne ((Polynomial.map_injective _ (IsFractionRing.injective k[X] (FractionRing k[X])))
      (by simpa using hGQ))
  have hGL_eval : Polynomial.aeval x GL = 0 := by
    dsimp only [GL]
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_map_algebraMap, aeval_X_frac, aeval_X_frac]
    change algebraMap k[X] (FractionRing k[X]) P - u * algebraMap k[X] (FractionRing k[X]) Q = 0
    have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
      algebraMap_frac_ne_zero hQ_ne
    rw [hu_eq, div_mul_cancel₀ _ hQF, sub_self]
  have hGL_deg : GL.natDegree ≤ maxDeg P Q := by
    have hsub : GL.natDegree ≤ max (P.map (algebraMap k L)).natDegree
        (Polynomial.C (⟨u, huL⟩ : L) * Q.map (algebraMap k L)).natDegree :=
      Polynomial.natDegree_sub_le _ _
    have hP_deg : (P.map (algebraMap k L)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective P
    have hQ_deg : (Q.map (algebraMap k L)).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective Q
    have hCQ_deg : (Polynomial.C (⟨u, huL⟩ : L) * Q.map (algebraMap k L)).natDegree ≤
        (Q.map (algebraMap k L)).natDegree :=
      Polynomial.natDegree_C_mul_le (⟨u, huL⟩ : L) (Q.map (algebraMap k L))
    dsimp only [maxDeg]
    omega
  have hx_alg_L : IsIntegral L x := IsAlgebraic.isIntegral ⟨GL, hGL_ne, hGL_eval⟩
  have hminL_le : (minpoly L x).natDegree ≤ f.natDegree := by
    rw [hf_deg_eq]
    have hdvd_L : minpoly L x ∣ GL := minpoly.dvd L x hGL_eval
    exact le_trans (Polynomial.natDegree_le_of_dvd hdvd_L hGL_ne) hGL_deg
  exact ⟨u, hu_mem, hL_def ▸ intermediateField_eq_of_minpoly_le L K hLK hx_alg hx_alg_L hminL_le⟩

/-! ### Step 4: Degree-reduction Möbius step on `k(u)` containing a nonconstant polynomial -/

/-- Every element of `IntermediateField.adjoin k {u}` has the form `aeval u A / aeval u C`
with `A, C ∈ k[X]` coprime and `aeval u C ≠ 0`. -/
private lemma mem_adjoin_simple_eq_div {u : FractionRing k[X]} {y : FractionRing k[X]}
    (hy : y ∈ IntermediateField.adjoin k ({u} : Set (FractionRing k[X]))) :
    ∃ A C : k[X], IsCoprime A C ∧ Polynomial.aeval u C ≠ 0 ∧
      y = Polynomial.aeval u A / Polynomial.aeval u C := by
  classical
  -- The set of ratios {aeval u A / aeval u C | aeval u C ≠ 0} is a subfield containing k and u
  let S : Set (FractionRing k[X]) :=
    {z | ∃ A C : k[X], Polynomial.aeval u C ≠ 0 ∧ z = Polynomial.aeval u A / Polynomial.aeval u C}
  let F : IntermediateField k (FractionRing k[X]) :=
    { carrier := S
      mul_mem' := by
        rintro _ _ ⟨A₁, C₁, hC₁, rfl⟩ ⟨A₂, C₂, hC₂, rfl⟩
        exact ⟨A₁ * A₂, C₁ * C₂, by rw [map_mul]; exact mul_ne_zero hC₁ hC₂, by
          rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A₁, C₁, hC₁, rfl⟩ ⟨A₂, C₂, hC₂, rfl⟩
        exact ⟨A₁ * C₂ + A₂ * C₁, C₁ * C₂, by rw [map_mul]; exact mul_ne_zero hC₁ hC₂, by
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hC₁ hC₂]; ring⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨A, C, hC, rfl⟩
        by_cases hA : Polynomial.aeval u A = 0
        · refine ⟨0, 1, by simp, ?_⟩
          rw [hA, zero_div, inv_zero, map_zero, zero_div]
        · exact ⟨C, A, hA, by rw [inv_div]⟩
      algebraMap_mem' := fun r => ⟨Polynomial.C r, 1, by simp, by simp⟩ }
  have hle : IntermediateField.adjoin k ({u} : Set (FractionRing k[X])) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  obtain ⟨A₀, C₀, hC₀, hy_eq⟩ := hle hy
  let g : k[X] := EuclideanDomain.gcd A₀ C₀
  have hg_ne : Polynomial.aeval u g ≠ 0 := by
    intro hg0
    obtain ⟨C, hC⟩ := EuclideanDomain.gcd_dvd_right A₀ C₀
    apply hC₀
    rw [hC, map_mul, hg0, zero_mul]
  have hg_ne0 : g ≠ 0 := fun h0 => hg_ne (by rw [h0, map_zero])
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left A₀ C₀
  obtain ⟨C, hC⟩ := EuclideanDomain.gcd_dvd_right A₀ C₀
  have hcop : IsCoprime A C := by
    have hbez : g = A₀ * EuclideanDomain.gcdA A₀ C₀ + C₀ * EuclideanDomain.gcdB A₀ C₀ :=
      EuclideanDomain.gcd_eq_gcd_ab A₀ C₀
    refine ⟨EuclideanDomain.gcdA A₀ C₀, EuclideanDomain.gcdB A₀ C₀, ?_⟩
    apply mul_left_cancel₀ hg_ne0
    calc g * (EuclideanDomain.gcdA A₀ C₀ * A + EuclideanDomain.gcdB A₀ C₀ * C)
        = (g * A) * EuclideanDomain.gcdA A₀ C₀ + (g * C) * EuclideanDomain.gcdB A₀ C₀ := by ring
      _ = A₀ * EuclideanDomain.gcdA A₀ C₀ + C₀ * EuclideanDomain.gcdB A₀ C₀ := by rw [← hA, ← hC]
      _ = g * 1 := by rw [← hbez, mul_one]
  have hC_ne : Polynomial.aeval u C ≠ 0 := fun h0 => hC₀ (by rw [hC, map_mul, h0, mul_zero])
  refine ⟨A, C, hcop, hC_ne, ?_⟩
  have hA' : A₀ = g * A := hA
  have hC' : C₀ = g * C := hC
  rw [hy_eq, hA', hC', map_mul, map_mul, mul_div_mul_left _ _ hg_ne]

/-- Homogeneous evaluation of `A ∈ k[T]` of degree `≤ d` at `(P, Q) ∈ k[X]²`:
`homEval d A P Q = ∑ i ∈ range (d + 1), C (A.coeff i) * P ^ i * Q ^ (d - i)`. -/
private noncomputable def homEval (d : ℕ) (A P Q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (A.coeff i) * P ^ i * Q ^ (d - i)

private lemma homEval_algebraMap (d : ℕ) (A P Q : k[X]) (hAd : A.natDegree ≤ d) (hQ : Q ≠ 0) :
    algebraMap k[X] (FractionRing k[X]) (homEval d A P Q) =
      (algebraMap k[X] (FractionRing k[X]) Q) ^ d *
        Polynomial.aeval (algebraMap k[X] (FractionRing k[X]) P /
          algebraMap k[X] (FractionRing k[X]) Q) A := by
  have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
    algebraMap_frac_ne_zero hQ
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hAd), Finset.mul_sum]
  dsimp only [homEval]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp hi
  rw [map_mul, map_mul, map_pow, map_pow, Algebra.smul_def, div_pow]
  have hC : algebraMap k[X] (FractionRing k[X]) (Polynomial.C (A.coeff i)) =
      algebraMap k (FractionRing k[X]) (A.coeff i) := by
    simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
  rw [hC]
  have hQsplit : (algebraMap k[X] (FractionRing k[X]) Q) ^ d =
      (algebraMap k[X] (FractionRing k[X]) Q) ^ i *
        (algebraMap k[X] (FractionRing k[X]) Q) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hid]
  rw [hQsplit]
  have hQpow_ne : (algebraMap k[X] (FractionRing k[X]) Q) ^ i ≠ 0 := pow_ne_zero i hQF
  field_simp [hQpow_ne]

/-- If `Q ≠ 0` and `Q.natDegree < P.natDegree` and `C ≠ 0` with `C.natDegree ≤ d`, then
`(homEval d C P Q).natDegree = C.natDegree * P.natDegree + (d - C.natDegree) * Q.natDegree`. -/
private lemma homEval_natDegree_of_gt' {d : ℕ} {C P Q : k[X]} (hC : C ≠ 0) (hQ : Q ≠ 0)
    (hCd : C.natDegree ≤ d) (hPQ : Q.natDegree < P.natDegree) :
    (homEval d C P Q).natDegree = C.natDegree * P.natDegree + (d - C.natDegree) * Q.natDegree := by
  have hP0 : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hPQ; omega
  let m := C.natDegree
  have hsum_eq : homEval d C P Q =
      (∑ i ∈ Finset.range m, Polynomial.C (C.coeff i) * P ^ i * Q ^ (d - i)) +
        Polynomial.C (C.coeff m) * P ^ m * Q ^ (d - m) := by
    dsimp only [homEval]
    have hsplit : Finset.range (d + 1) = Finset.range (m + 1) ∪ (Finset.range (d + 1) \ Finset.range (m + 1)) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_succ hCd))).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range (d + 1) \ Finset.range (m + 1),
        Polynomial.C (C.coeff i) * P ^ i * Q ^ (d - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      have hgt : m < i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul, zero_mul]
    rw [hzero, add_zero]
  have hcm_ne : C.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hC
  have htop_deg : (Polynomial.C (C.coeff m) * P ^ m * Q ^ (d - m)).natDegree =
      m * P.natDegree + (d - m) * Q.natDegree := by
    have h1 : Polynomial.C (C.coeff m) * P ^ m ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hcm_ne) (pow_ne_zero m hP0)
    rw [Polynomial.natDegree_mul h1 (pow_ne_zero _ hQ),
      Polynomial.natDegree_C_mul hcm_ne, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
  rw [hsum_eq]
  by_cases hm0 : m = 0
  · have hC0 : C.natDegree = 0 := hm0
    simp only [hm0, hC0, Finset.range_zero, Finset.sum_empty, zero_add] at htop_deg ⊢
    exact htop_deg
  · have hlt : (∑ i ∈ Finset.range m, Polynomial.C (C.coeff i) * P ^ i * Q ^ (d - i)).natDegree <
        (Polynomial.C (C.coeff m) * P ^ m * Q ^ (d - m)).natDegree := by
      rw [htop_deg]
      have hpos : 0 < m * P.natDegree + (d - m) * Q.natDegree := by
        have : 1 ≤ m := by omega
        have : 1 ≤ P.natDegree := by omega
        nlinarith
      refine natDegree_sum_lt_of_forall _ _ _ hpos fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hci : C.coeff i = 0
      · simp only [hci, map_zero, zero_mul, Polynomial.natDegree_zero]; exact hpos
      · have h1 : Polynomial.C (C.coeff i) * P ^ i ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr hci) (pow_ne_zero i hP0)
        rw [Polynomial.natDegree_mul h1 (pow_ne_zero _ hQ),
          Polynomial.natDegree_C_mul hci, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
        have hmi : i < m := hi
        have hid : i ≤ d := le_trans (le_of_lt hmi) hCd
        have hdiff : (d - i) = (d - m) + (m - i) := by omega
        rw [hdiff, add_mul]
        have hstrict : (m - i) * Q.natDegree < (m - i) * P.natDegree :=
          Nat.mul_lt_mul_of_pos_left hPQ (by omega)
        have hm_eq : m * P.natDegree = i * P.natDegree + (m - i) * P.natDegree := by
          rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hmi)]
        omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, htop_deg]

/-- If `A, C ∈ k[T]` are coprime with `d = maxDeg A C ≥ 1`, and `P, Q ∈ k[X]` are coprime,
then `homEval d A P Q` and `homEval d C P Q` are coprime in `k[X]`. -/
private lemma isCoprime_homEval {A C P Q : k[X]} (hAC : IsCoprime A C) (hPQ : IsCoprime P Q)
    (hQ : Q ≠ 0) :
    let d := maxDeg A C
    IsCoprime (homEval d A P Q) (homEval d C P Q) := by
  classical
  intro d
  -- Any irreducible q dividing both homEval d A P Q and homEval d C P Q must divide Q and P!
  -- Show EuclideanDomain.gcd (homEval d A P Q) (homEval d C P Q) is a unit.
  let g := EuclideanDomain.gcd (homEval d A P Q) (homEval d C P Q)
  have hgA : g ∣ homEval d A P Q := EuclideanDomain.gcd_dvd_left _ _
  have hgC : g ∣ homEval d C P Q := EuclideanDomain.gcd_dvd_right _ _
  have hgu : IsUnit g := by
    by_contra hnu
    have hg0 : g ≠ 0 := by
      intro h0
      have hA0 : homEval d A P Q = 0 := zero_dvd_iff.mp (h0 ▸ hgA)
      have hC0 : homEval d C P Q = 0 := zero_dvd_iff.mp (h0 ▸ hgC)
      obtain ⟨S, R, hSR⟩ := hAC
      have hAQ := homEval_algebraMap d A P Q (le_max_left _ _) hQ
      have hCQ := homEval_algebraMap d C P Q (le_max_right _ _) hQ
      rw [hA0, map_zero] at hAQ
      rw [hC0, map_zero] at hCQ
      have hQF : (algebraMap k[X] (FractionRing k[X]) Q) ^ d ≠ 0 :=
        pow_ne_zero d (algebraMap_frac_ne_zero hQ)
      set u := algebraMap k[X] (FractionRing k[X]) P / algebraMap k[X] (FractionRing k[X]) Q
      have haA : Polynomial.aeval u A = 0 := (mul_eq_zero.mp hAQ.symm).resolve_left hQF
      have haC : Polynomial.aeval u C = 0 := (mul_eq_zero.mp hCQ.symm).resolve_left hQF
      have h1 := congrArg (Polynomial.aeval u) hSR
      simp only [map_add, map_mul, map_one, haA, haC, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    obtain ⟨q, hq_irred, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
    have hqA : q ∣ homEval d A P Q := dvd_trans hqg hgA
    have hqC : q ∣ homEval d C P Q := dvd_trans hqg hgC
    -- Step 1: q ∣ Q (from Bézout S*A + R*C = 1 evaluated at P/Q and cleared by Q^N)
    have ⟨S, R, hSR⟩ := hAC
    let e := max S.natDegree R.natDegree
    have hQpow : homEval e S P Q * homEval d A P Q + homEval e R P Q * homEval d C P Q = Q ^ (e + d) := by
      apply IsFractionRing.injective k[X] (FractionRing k[X])
      rw [map_add, map_mul, map_mul, map_pow,
        homEval_algebraMap e S P Q (le_max_left _ _) hQ,
        homEval_algebraMap d A P Q (le_max_left _ _) hQ,
        homEval_algebraMap e R P Q (le_max_right _ _) hQ,
        homEval_algebraMap d C P Q (le_max_right _ _) hQ]
      set u := algebraMap k[X] (FractionRing k[X]) P / algebraMap k[X] (FractionRing k[X]) Q
      have h1 := congrArg (Polynomial.aeval u) hSR
      simp only [map_add, map_mul, map_one] at h1
      calc (algebraMap k[X] (FractionRing k[X]) Q) ^ e * Polynomial.aeval u S *
              ((algebraMap k[X] (FractionRing k[X]) Q) ^ d * Polynomial.aeval u A) +
            (algebraMap k[X] (FractionRing k[X]) Q) ^ e * Polynomial.aeval u R *
              ((algebraMap k[X] (FractionRing k[X]) Q) ^ d * Polynomial.aeval u C)
          = (algebraMap k[X] (FractionRing k[X]) Q) ^ (e + d) *
              (Polynomial.aeval u S * Polynomial.aeval u A +
                Polynomial.aeval u R * Polynomial.aeval u C) := by rw [pow_add]; ring
        _ = (algebraMap k[X] (FractionRing k[X]) Q) ^ (e + d) := by rw [h1, mul_one]
    have hq_dvd_Qpow : q ∣ Q ^ (e + d) := by
      rw [← hQpow]
      exact dvd_add (dvd_mul_of_dvd_right hqA _) (dvd_mul_of_dvd_right hqC _)
    have hqQ : q ∣ Q := hq_prime.dvd_of_dvd_pow hq_dvd_Qpow
    -- Step 2: Modulo Q, homEval d A P Q ≡ C (A.coeff d) * P^d and homEval d C P Q ≡ C (C.coeff d) * P^d
    have hhom_mod_Q : ∀ (B : k[X]), q ∣ homEval d B P Q → q ∣ Polynomial.C (B.coeff d) * P ^ d := by
      intro B hqB
      have hsplit : homEval d B P Q =
          (∑ i ∈ Finset.range d, Polynomial.C (B.coeff i) * P ^ i * Q ^ (d - i)) +
            Polynomial.C (B.coeff d) * P ^ d := by
        dsimp only [homEval]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hq_sum : q ∣ ∑ i ∈ Finset.range d, Polynomial.C (B.coeff i) * P ^ i * Q ^ (d - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact dvd_mul_of_dvd_right (dvd_trans hqQ (dvd_pow_self Q (by omega))) _
      rw [hsplit] at hqB
      exact (dvd_add_right hq_sum).mp hqB
    have hqAd : q ∣ Polynomial.C (A.coeff d) * P ^ d := hhom_mod_Q A hqA
    have hqCd : q ∣ Polynomial.C (C.coeff d) * P ^ d := hhom_mod_Q C hqC
    have hqP : q ∣ P := by
      by_cases hAd0 : A.coeff d ≠ 0
      · have hPpow : q ∣ P ^ d := (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hAd0)).dvd_mul_left.mp hqAd
        exact hq_prime.dvd_of_dvd_pow hPpow
      · push Not at hAd0
        have hCd0 : C.coeff d ≠ 0 := by
          by_cases hAd : A.natDegree = d
          · by_cases hA0 : A = 0
            · -- A = 0 implies C is a unit, so d = 0 and C.coeff 0 ≠ 0
              have hCu : IsUnit C := isCoprime_zero_left.mp (hA0 ▸ hAC)
              have hC0 : C ≠ 0 := hCu.ne_zero
              have hCd0' : C.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hCu
              have hd0 : d = 0 := by dsimp only [d, maxDeg]; rw [hA0, Polynomial.natDegree_zero, hCd0']; simp
              rw [hd0, ← hCd0']
              exact Polynomial.leadingCoeff_ne_zero.mpr hC0
            · exact absurd (Polynomial.leadingCoeff_ne_zero.mpr hA0)
                (by rw [Polynomial.leadingCoeff, hAd]; exact not_not.mpr hAd0)
          · have hCd' : C.natDegree = d := by dsimp only [d, maxDeg] at *; omega
            have hC0 : C ≠ 0 := by
              intro h0; rw [h0, Polynomial.natDegree_zero] at hCd'
              have : A.natDegree = 0 := by dsimp only [d, maxDeg] at hCd'; omega
              exact hAd (by omega)
            rw [← hCd']
            exact Polynomial.leadingCoeff_ne_zero.mpr hC0
        have hPpow : q ∣ P ^ d := (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hCd0)).dvd_mul_left.mp hqCd
        exact hq_prime.dvd_of_dvd_pow hPpow
    -- Contradiction with IsCoprime P Q!
    obtain ⟨a, b, hab⟩ := hPQ
    have hq1 : q ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hqP a) (dvd_mul_of_dvd_right hqQ b)
    exact hq_irred.not_isUnit (isUnit_of_dvd_one hq1)
  obtain ⟨u, hu⟩ := hgu
  let uinv : k[X] := ↑(u⁻¹)
  refine ⟨uinv * EuclideanDomain.gcdA (homEval d A P Q) (homEval d C P Q),
    uinv * EuclideanDomain.gcdB (homEval d A P Q) (homEval d C P Q), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (homEval d A P Q) (homEval d C P Q)
  calc uinv * EuclideanDomain.gcdA (homEval d A P Q) (homEval d C P Q) * homEval d A P Q +
        uinv * EuclideanDomain.gcdB (homEval d A P Q) (homEval d C P Q) * homEval d C P Q
      = uinv * (homEval d A P Q * EuclideanDomain.gcdA (homEval d A P Q) (homEval d C P Q) +
          homEval d C P Q * EuclideanDomain.gcdB (homEval d A P Q) (homEval d C P Q)) := by ring
    _ = uinv * g := by rw [← hbez]
    _ = ↑(u⁻¹) * (u : k[X]) := by rw [← hu]
    _ = 1 := Units.inv_mul u

/-- **Polynomial Lüroth generator**: if `K = IntermediateField.adjoin k {u}` contains a
nonconstant polynomial `g ∈ k[X]`, then there exists `w ∈ k[X]` with `1 ≤ w.natDegree`,
`IntermediateField.adjoin k {algebraMap w} = K`, and every `f ∈ k[X]` with `algebraMap f ∈ K`
belongs to `Algebra.adjoin k {w}`. -/
private lemma exists_poly_generator_of_luroth (K : IntermediateField k (FractionRing k[X]))
    (g : k[X]) (hg_deg : 1 ≤ g.natDegree)
    (hg_mem : algebraMap k[X] (FractionRing k[X]) g ∈ K) :
    ∃ w : k[X], 1 ≤ w.natDegree ∧
      algebraMap k[X] (FractionRing k[X]) w ∈ K ∧
      (∀ f : k[X], algebraMap k[X] (FractionRing k[X]) f ∈ K → f ∈ Algebra.adjoin k ({w} : Set k[X])) := by
  obtain ⟨u, hu_mem, hu_eq_K⟩ := luroth_theorem K g hg_deg hg_mem
  obtain ⟨P₀, Q₀, hQ₀, hcop₀, hu₀⟩ := exists_coprime_num_denom u
  -- Helper: find u' with adjoin k {u'} = K and coprime P, Q with Q.natDegree < P.natDegree
  have hexists_gt : ∃ (u' : FractionRing k[X]) (P Q : k[X]),
      Q ≠ 0 ∧ IsCoprime P Q ∧ Q.natDegree < P.natDegree ∧
      u' = algebraMap k[X] (FractionRing k[X]) P / algebraMap k[X] (FractionRing k[X]) Q ∧
      IntermediateField.adjoin k ({u'} : Set (FractionRing k[X])) = K := by
    have hu_not_k : u ∉ Set.range (algebraMap k (FractionRing k[X])) := by
      rintro ⟨c, hc⟩
      have hKbot : K = ⊥ := by
        rw [← hu_eq_K, eq_bot_iff, IntermediateField.adjoin_le_iff]
        intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz
        rw [← hc]; exact IntermediateField.algebraMap_mem _ c
      rw [hKbot] at hg_mem
      obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp hg_mem
      have hg_eq : g = Polynomial.C c' := by
        apply IsFractionRing.injective k[X] (FractionRing k[X])
        rw [← hc']
        simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
      rw [hg_eq, Polynomial.natDegree_C] at hg_deg
      omega
    rcases lt_trichotomy Q₀.natDegree P₀.natDegree with hlt | heq | hgt
    · exact ⟨u, P₀, Q₀, hQ₀, hcop₀, hlt, hu₀, hu_eq_K⟩
    · -- Equal degrees: subtract r = lc(P₀)/lc(Q₀), then invert!
      have hP₀ : P₀ ≠ 0 := by
        intro h0
        apply hu_not_k
        refine ⟨0, ?_⟩
        simp [hu₀, h0]
      let r : k := P₀.leadingCoeff / Q₀.leadingCoeff
      let P₁ : k[X] := P₀ - Polynomial.C r * Q₀
      have hP₁_ne : P₁ ≠ 0 := by
        intro h0
        apply hu_not_k
        refine ⟨r, ?_⟩
        have hPeq : P₀ = Polynomial.C r * Q₀ := sub_eq_zero.mp h0
        have hQF : algebraMap k[X] (FractionRing k[X]) Q₀ ≠ 0 :=
          algebraMap_frac_ne_zero hQ₀
        rw [hu₀, hPeq, map_mul, mul_div_cancel_right₀ _ hQF]
        simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
      have hP₁_lt : P₁.natDegree < Q₀.natDegree := by
        have hcoeff_top : P₁.coeff Q₀.natDegree = 0 := by
          dsimp only [P₁, r]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, heq, Polynomial.coeff_natDegree,
            ← heq, Polynomial.coeff_natDegree]
          have hQlc : Q₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₀
          field_simp [hQlc]
          ring
        have hle_deg : P₁.natDegree ≤ Q₀.natDegree := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) ?_)
          exact Polynomial.natDegree_C_mul_le r Q₀
        by_contra hge
        have heq1 : P₁.natDegree = Q₀.natDegree := by omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne (by rw [← heq1] at hcoeff_top; exact hcoeff_top)
      have hcop₁ : IsCoprime Q₀ P₁ := by
        obtain ⟨a, b, hab⟩ := hcop₀
        refine ⟨b + a * Polynomial.C r, a, ?_⟩
        dsimp only [P₁]
        linear_combination hab
      let u₁ : FractionRing k[X] := (u - algebraMap k (FractionRing k[X]) r)⁻¹
      have hu₁_eq : u₁ = algebraMap k[X] (FractionRing k[X]) Q₀ /
          algebraMap k[X] (FractionRing k[X]) P₁ := by
        have hQF : algebraMap k[X] (FractionRing k[X]) Q₀ ≠ 0 :=
          algebraMap_frac_ne_zero hQ₀
        have hsub : u - algebraMap k (FractionRing k[X]) r =
            algebraMap k[X] (FractionRing k[X]) P₁ / algebraMap k[X] (FractionRing k[X]) Q₀ := by
          dsimp only [P₁]
          rw [hu₀, map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hQF]
          simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
        rw [show u₁ = (u - algebraMap k (FractionRing k[X]) r)⁻¹ from rfl, hsub, inv_div]
      have hadj_u₁ : IntermediateField.adjoin k ({u₁} : Set (FractionRing k[X])) = K := by
        rw [← hu_eq_K]
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz
          exact inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self k u)
            (IntermediateField.algebraMap_mem _ r))
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz; simp only [Set.mem_singleton_iff] at hz; rw [hz]
          have hu_rec : u = u₁⁻¹ + algebraMap k (FractionRing k[X]) r := by
            dsimp only [u₁]
            rw [inv_inv, sub_add_cancel]
          rw [hu_rec]
          exact add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self k u₁))
            (IntermediateField.algebraMap_mem _ r)
      exact ⟨u₁, Q₀, P₁, hP₁_ne, hcop₁, hP₁_lt, hu₁_eq, hadj_u₁⟩
    · -- P₀.natDegree < Q₀.natDegree: invert u!
      have hP₀ : P₀ ≠ 0 := by
        intro h0; apply hu_not_k; refine ⟨0, ?_⟩
        simp [hu₀, h0]
      let u₁ : FractionRing k[X] := u⁻¹
      have hu₁_eq : u₁ = algebraMap k[X] (FractionRing k[X]) Q₀ /
          algebraMap k[X] (FractionRing k[X]) P₀ := by
        rw [show u₁ = u⁻¹ from rfl, hu₀, inv_div]
      have hadj_u₁ : IntermediateField.adjoin k ({u₁} : Set (FractionRing k[X])) = K := by
        rw [← hu_eq_K]
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz; simp only [Set.mem_singleton_iff] at hz; rw [hz]
          exact inv_mem (IntermediateField.mem_adjoin_simple_self k u)
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz; simp only [Set.mem_singleton_iff] at hz; rw [hz]
          have hu_rec : u = u₁⁻¹ := (inv_inv u).symm
          rw [hu_rec]
          exact inv_mem (IntermediateField.mem_adjoin_simple_self k u₁)
      exact ⟨u₁, Q₀, P₀, hP₀, hcop₀.symm, hgt, hu₁_eq, hadj_u₁⟩
  obtain ⟨u', P, Q, hQ_ne, hcopPQ, hPQ_lt, hu'_eq, hu'_K⟩ := hexists_gt
  -- Show Q.natDegree = 0 using g ∈ K = adjoin k {u'}!
  have hg_adj : algebraMap k[X] (FractionRing k[X]) g ∈
      IntermediateField.adjoin k ({u'} : Set (FractionRing k[X])) := by
    rwa [hu'_K]
  obtain ⟨A, C, hcopAC, hCu_ne, hg_div⟩ := mem_adjoin_simple_eq_div hg_adj
  have hC_ne : C ≠ 0 := fun h0 => hCu_ne (by rw [h0, map_zero])
  let d := maxDeg A C
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hA0 : A.natDegree = 0 := by dsimp only [d, maxDeg] at h0; omega
    have hC0 : C.natDegree = 0 := by dsimp only [d, maxDeg] at h0; omega
    have hg_const : g = Polynomial.C (A.coeff 0 / C.coeff 0) := by
      apply IsFractionRing.injective k[X] (FractionRing k[X])
      rw [hg_div, Polynomial.eq_C_of_natDegree_eq_zero hA0,
        Polynomial.eq_C_of_natDegree_eq_zero hC0, Polynomial.aeval_C, Polynomial.aeval_C,
        ← map_div₀]
      simp [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]), Polynomial.algebraMap_eq]
    rw [hg_const, Polynomial.natDegree_C] at hg_deg
    omega
  have hhom_eq : g * homEval d C P Q = homEval d A P Q := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    rw [map_mul, homEval_algebraMap d C P Q (le_max_right _ _) hQ_ne,
      homEval_algebraMap d A P Q (le_max_left _ _) hQ_ne, ← hu'_eq, hg_div]
    field_simp [hCu_ne]
  have hcop_hom : IsCoprime (homEval d A P Q) (homEval d C P Q) :=
    isCoprime_homEval hcopAC hcopPQ hQ_ne
  have hChom_unit : IsUnit (homEval d C P Q) := by
    obtain ⟨a, b, hab⟩ := hcop_hom
    refine isUnit_of_mul_eq_one' (homEval d C P Q) (a * g + b) ?_
    linear_combination hab + a * hhom_eq
  have hChom_deg0 : (homEval d C P Q).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hChom_unit
  have hChom_deg := homEval_natDegree_of_gt' (d := d) hC_ne hQ_ne
    (le_max_right A.natDegree C.natDegree) hPQ_lt
  have hQ_deg0 : Q.natDegree = 0 := by
    have h1 : C.natDegree * P.natDegree + (d - C.natDegree) * Q.natDegree = 0 := by
      rw [← hChom_deg, hChom_deg0]
    have hC_deg_le : C.natDegree ≤ d := le_max_right _ _
    by_cases hC0 : C.natDegree = 0
    · rw [hC0, Nat.sub_zero, zero_mul, zero_add] at h1
      exact (Nat.mul_eq_zero.mp h1).resolve_left (by omega)
    · have : 1 ≤ C.natDegree := by omega
      have : 1 ≤ P.natDegree := by omega
      nlinarith
  -- Now w = C (Q.coeff 0)⁻¹ * P ∈ k[X] satisfies algebraMap w = u' ∈ K!
  have hq0_ne : Q.coeff 0 ≠ 0 := fun h0 => hQ_ne (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0, h0, map_zero])
  let w : k[X] := Polynomial.C (Q.coeff 0)⁻¹ * P
  have hw_map : algebraMap k[X] (FractionRing k[X]) w = u' := by
    have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
    have hQF : algebraMap k[X] (FractionRing k[X]) Q ≠ 0 :=
      algebraMap_frac_ne_zero hQ_ne
    rw [hu'_eq, eq_div_iff hQF]
    dsimp only [w]
    rw [← map_mul]
    congr 1
    calc Polynomial.C (Q.coeff 0)⁻¹ * P * Q
        = Polynomial.C (Q.coeff 0)⁻¹ * P * Polynomial.C (Q.coeff 0) := by rw [← hQeq]
      _ = Polynomial.C ((Q.coeff 0)⁻¹ * Q.coeff 0) * P := by rw [map_mul]; ring
      _ = P := by rw [inv_mul_cancel₀ hq0_ne, map_one, one_mul]
  have hw_deg : 1 ≤ w.natDegree := by
    rw [show w = Polynomial.C (Q.coeff 0)⁻¹ * P from rfl,
      Polynomial.natDegree_C_mul (inv_ne_zero hq0_ne)]
    omega
  have hw_mem : algebraMap k[X] (FractionRing k[X]) w ∈ K := by
    rw [hw_map, ← hu'_K]
    exact IntermediateField.mem_adjoin_simple_self k u'
  refine ⟨w, hw_deg, hw_mem, ?_⟩
  -- For any f ∈ k[X] with algebraMap f ∈ K = adjoin k {u'}, show f ∈ Algebra.adjoin k {w}
  intro f hfK
  rw [← hu'_K] at hfK
  obtain ⟨A', C', hcopA'C', hC'u_ne, hf_div⟩ := mem_adjoin_simple_eq_div hfK
  have hcomp_map : ∀ R : k[X], Polynomial.aeval u' R =
      algebraMap k[X] (FractionRing k[X]) (R.comp w) := by
    intro R
    have hcw : R.comp w = Polynomial.aeval w R := by
      rw [Polynomial.aeval_def, Polynomial.comp]
      rfl
    rw [hcw, ← hw_map]
    exact Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom k k[X] (FractionRing k[X])) w R
  have hmul_f : f * C'.comp w = A'.comp w := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    rw [map_mul, ← hcomp_map, ← hcomp_map, hf_div, div_mul_cancel₀ _ hC'u_ne]
  have hcop_comp : IsCoprime (A'.comp w) (C'.comp w) := by
    obtain ⟨S, R, hSR⟩ := hcopA'C'
    refine ⟨S.comp w, R.comp w, ?_⟩
    have h1 := congrArg (fun p : k[X] => p.comp w) hSR
    simpa [Polynomial.add_comp, Polynomial.mul_comp] using h1
  have hC'w_unit : IsUnit (C'.comp w) := by
    obtain ⟨a, b, hab⟩ := hcop_comp
    refine isUnit_of_mul_eq_one' (C'.comp w) (a * f + b) ?_
    linear_combination hab + a * hmul_f
  have hC'w_deg0 : (C'.comp w).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hC'w_unit
  rw [Polynomial.natDegree_comp] at hC'w_deg0
  have hC'_deg0 : C'.natDegree = 0 := (Nat.mul_eq_zero.mp hC'w_deg0).resolve_right (by omega)
  have hC'0_ne : C'.coeff 0 ≠ 0 := fun h0 => hC'u_ne (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hC'_deg0, h0, map_zero, map_zero])
  have hf_eq_comp : f = (Polynomial.C (C'.coeff 0)⁻¹ * A').comp w := by
    have hCw : C'.comp w = Polynomial.C (C'.coeff 0) := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hC'_deg0]
      exact Polynomial.C_comp
    rw [hCw] at hmul_f
    rw [Polynomial.mul_comp, Polynomial.C_comp]
    calc f = Polynomial.C (C'.coeff 0)⁻¹ * (f * Polynomial.C (C'.coeff 0)) := by
            rw [mul_comm f, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hC'0_ne, map_one, one_mul]
      _ = Polynomial.C (C'.coeff 0)⁻¹ * A'.comp w := by rw [hmul_f]
  rw [hf_eq_comp]
  have hcomp_aeval : (Polynomial.C (C'.coeff 0)⁻¹ * A').comp w =
      Polynomial.aeval w (Polynomial.C (C'.coeff 0)⁻¹ * A') := by
    rw [Polynomial.aeval_def, Polynomial.comp]
    rfl
  rw [hcomp_aeval, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨_, rfl⟩

end Helpers

/-- Verbatim statement of `Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`
from `FormalConjectures/Arxiv/2208.14736/ZariskiCancellation.lean` (unlinked `sorry`). -/
theorem zariski_cancellation_problem.variants.dim_one
    {k : Type*} [Field k] : IsCancellative k k[X] := by
  intro B _ _ _ ⟨e⟩
  have hdomBX : IsDomain B[X] := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hdomB : IsDomain B := Function.Injective.isDomain (Polynomial.C : B →+* B[X]) Polynomial.C_injective
  have hicB : IsIntegrallyClosed B := isIntegrallyClosed_of_poly_algEquiv e
  -- Step 1 & 2: Construct injective ι : B →ₐ[k] k[X] with 1 ≤ (ι b₀).natDegree
  obtain ⟨b₀, hb₀⟩ := exists_nonconst_image e
  obtain ⟨π, hπ⟩ := exists_specialization_nonconst (e.symm (Polynomial.C b₀)) hb₀
  let ι : B →ₐ[k] k[X] := π.comp (e.symm.toAlgHom.comp ((Algebra.ofId B B[X]).restrictScalars k))
  have hι_b₀ : 1 ≤ (ι b₀).natDegree := by
    simpa [ι, Polynomial.algebraMap_eq] using hπ
  have hι_inj : Function.Injective ι := specialization_injective e ι b₀ hι_b₀
  -- Step 3 & 4: Consider the fraction subfield K = Frac(ι(B)) inside FractionRing k[X]
  let fB : B →ₐ[k] FractionRing k[X] := (IsScalarTower.toAlgHom k k[X] (FractionRing k[X])).comp ι
  have hfB_inj : Function.Injective fB :=
    (IsFractionRing.injective k[X] (FractionRing k[X])).comp hι_inj
  let K : IntermediateField k (FractionRing k[X]) :=
    { carrier := {z | ∃ a b : B, b ≠ 0 ∧ z = fB a / fB b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          rw [map_add, map_mul, map_mul, map_mul,
            div_add_div _ _ ((map_ne_zero_iff fB hfB_inj).mpr hb₁)
              ((map_ne_zero_iff fB hfB_inj).mpr hb₂)]
          ring⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [ha]
        · exact ⟨b, a, ha, by rw [inv_div]⟩
      algebraMap_mem' := fun r => ⟨algebraMap k B r, 1, one_ne_zero, by simp⟩ }
  have hb₀_mem : algebraMap k[X] (FractionRing k[X]) (ι b₀) ∈ K :=
    ⟨b₀, 1, one_ne_zero, by simp [fB]⟩
  obtain ⟨w, hw_deg, hw_memK, hsub_adjoin⟩ := exists_poly_generator_of_luroth K (ι b₀) hι_b₀ hb₀_mem
  -- Step 5: Show w ∈ Set.range ι using integrality of w over ι(B) and integral closure of B!
  have hι_sub_adjoin : ∀ b : B, ι b ∈ Algebra.adjoin k ({w} : Set k[X]) :=
    fun b => hsub_adjoin (ι b) ⟨b, 1, one_ne_zero, by simp [fB]⟩
  -- Since ι b₀ ∈ k[w] and 1 ≤ (ι b₀).natDegree, write ι b₀ = aeval w h with h.natDegree ≥ 1
  have hb₀_in_w := hι_sub_adjoin b₀
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb₀_in_w
  obtain ⟨h, hh_eq⟩ := hb₀_in_w
  have hh_eq' : Polynomial.aeval w h = ι b₀ := hh_eq
  have hh_deg : 1 ≤ h.natDegree := by
    by_contra h0
    have hhd0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hhd0, Polynomial.aeval_C] at hh_eq'
    rw [← hh_eq', Polynomial.algebraMap_eq, Polynomial.natDegree_C] at hι_b₀
    omega
  have hhlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hh_deg; omega)
  -- Express w as fB a / fB b (since algebraMap w ∈ K), so x = a / b ∈ FractionRing B maps to w
  obtain ⟨aW, bW, hbW_ne, hw_frac⟩ := hw_memK
  let xW : FractionRing B := algebraMap B (FractionRing B) aW / algebraMap B (FractionRing B) bW
  -- Lift fB to φ : FractionRing B →+* FractionRing k[X]
  let φ : FractionRing B →+* FractionRing k[X] :=
    IsLocalization.lift (M := nonZeroDivisors B) (g := fB.toRingHom) fun y =>
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff fB hfB_inj).mpr (nonZeroDivisors.ne_zero y.2))
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_map : ∀ b : B, φ (algebraMap B (FractionRing B) b) = fB b := fun b =>
    IsLocalization.lift_eq _ b
  have hφ_xW : φ xW = algebraMap k[X] (FractionRing k[X]) w := by
    dsimp only [xW]
    rw [map_div₀, hφ_map, hφ_map, ← hw_frac]
  -- xW is integral over B via the monic polynomial C (h.leadingCoeff⁻¹) * (h.map (algebraMap k B) - C b₀)
  let P_int : B[X] := Polynomial.C (algebraMap k B h.leadingCoeff⁻¹) *
    (h.map (algebraMap k B) - Polynomial.C b₀)
  have hP_monic : P_int.Monic := by
    have hdeg_sub : (h.map (algebraMap k B) - Polynomial.C b₀).natDegree = h.natDegree := by
      have h1 : (h.map (algebraMap k B)).natDegree = h.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap k B).injective h
      have h2 : (Polynomial.C b₀).natDegree < (h.map (algebraMap k B)).natDegree := by
        rw [Polynomial.natDegree_C, h1]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
    have hlc_sub : (h.map (algebraMap k B) - Polynomial.C b₀).leadingCoeff =
        algebraMap k B h.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_sub, Polynomial.coeff_sub, Polynomial.coeff_map,
        Polynomial.coeff_C, ite_eq_right (fun h0 => by omega), sub_zero]
      rfl
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    dsimp only [P_int]
    have hdeg_P : (Polynomial.C (algebraMap k B h.leadingCoeff⁻¹) *
        (h.map (algebraMap k B) - Polynomial.C b₀)).natDegree = h.natDegree := by
      rw [Polynomial.natDegree_C_mul ((map_ne_zero_iff (algebraMap k B)
        (algebraMap k B).injective).mpr (inv_ne_zero hhlc_ne)), hdeg_sub]
    rw [hdeg_P, Polynomial.coeff_C_mul]
    rw [← hdeg_sub, ← Polynomial.leadingCoeff, hlc_sub, ← map_mul, inv_mul_cancel₀ hhlc_ne, map_one]
  have hP_eval : Polynomial.eval₂ (algebraMap B (FractionRing B)) xW P_int = 0 := by
    apply hφ_inj
    rw [map_zero, Polynomial.hom_eval₂, hφ_xW]
    have hcomp_φ : φ.comp (algebraMap B (FractionRing B)) = fB.toRingHom := by
      ext b; exact hφ_map b
    rw [hcomp_φ]
    dsimp only [P_int]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_map]
    have hcomp_k : fB.toRingHom.comp (algebraMap k B) =
        (algebraMap k[X] (FractionRing k[X])).comp (algebraMap k k[X]) := by
      ext r; simp [fB, IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X])]
    rw [hcomp_k, ← Polynomial.hom_eval₂]
    have hev_h : Polynomial.eval₂ (algebraMap k k[X]) w h = ι b₀ := by
      simpa [Polynomial.aeval_def] using hh_eq
    rw [hev_h]
    change fB (algebraMap k B h.leadingCoeff⁻¹) *
      (algebraMap k[X] (FractionRing k[X]) (ι b₀) - fB b₀) = 0
    simp [fB]
  have hxW_int : IsIntegral B xW := ⟨P_int, hP_monic, hP_eval⟩
  obtain ⟨bW', hbW'⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp hicB hxW_int
  have hι_bW' : ι bW' = w := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    have := congrArg φ hbW'
    rw [hφ_map, hφ_xW] at this
    exact this
  -- Therefore the range of ι equals Algebra.adjoin k {w} = range (aeval w)!
  -- Construct k[X] ≃ₐ[k] B via b ↦ (aeval w)⁻¹ (ι b), i.e. compose (aeval w) with ι⁻¹!
  have hsurj_w : ∀ b : B, ∃ p : k[X], Polynomial.aeval w p = ι b := by
    intro b
    have hb := hι_sub_adjoin b
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hb
  have hmem_range_ι : ∀ p : k[X], Polynomial.aeval w p ∈ Set.range ι := by
    intro p
    refine ⟨Polynomial.aeval bW' p, ?_⟩
    have hcomp : ι.comp (Polynomial.aeval bW') = Polynomial.aeval (ι bW') := by ext; simp
    have h1 := AlgHom.congr_fun hcomp p
    simpa [hι_bW'] using h1
  let ψ : k[X] →ₐ[k] B := Polynomial.aeval bW'
  have hψ_bij : Function.Bijective ψ := by
    have hcomp : ι.comp ψ = Polynomial.aeval w := by ext; simp [ψ, hι_bW']
    constructor
    · intro p₁ p₂ hp
      apply aeval_injective_of_natDegree_pos hw_deg
      have := congrArg ι hp
      simpa [← AlgHom.congr_fun hcomp] using this
    · intro b
      obtain ⟨p, hp⟩ := hsurj_w b
      refine ⟨p, ?_⟩
      apply hι_inj
      simpa [← AlgHom.congr_fun hcomp] using hp
  exact ⟨AlgEquiv.ofBijective ψ hψ_bij⟩

end Arxiv.«2208.14736»

#print axioms Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one

