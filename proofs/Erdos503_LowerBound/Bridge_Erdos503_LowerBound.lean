import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos503.erdos_503.variants.lower_bound`

Target: `FormalConjectures/ErdosProblems/503.lean#L94-L97`
(`Erdos503.erdos_503.variants.lower_bound`, `@[category research solved, AMS 51]`).

Proof: Alweiss's construction of $\binom{n+1}{2}$ points in $\mathbb{R}^n$ via the vectors
$e_i + e_j - \frac{2}{n+1}\mathbf{1}$ in the $n$-dimensional hyperplane
$\{x \in \mathbb{R}^{n+1} : \sum_k x_k = 0\} \cong \mathbb{R}^n$.
Any two distinct points are at distance $\sqrt{2}$ or $2$, so every triple forms an
isosceles triangle.
-/

-- Verbatim definitions from FormalConjecturesForMathlib
scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Set
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z
end Set

def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) :=
  Nonempty A ∧ A.Triplewise (IsIsosceles · · ·)

namespace Erdos503

open scoped EuclideanGeometry

private def sumCoord (n : ℕ) : ℝ^(n + 1) →ₗ[ℝ] ℝ where
  toFun x := ∑ k : Fin (n + 1), x k
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

private lemma alweiss_dist_eq {n : ℕ} {S T : Finset (Fin (n + 1))}
    (hS : S.card = 2) (hT : T.card = 2) (hST : S ≠ T) :
    let v : Finset (Fin (n + 1)) → ℝ^(n + 1) := fun U =>
      WithLp.toLp 2 (fun k : Fin (n + 1) => (if k ∈ U then (1 : ℝ) else 0) - 2 / (n + 1 : ℝ))
    dist (v S) (v T) = Real.sqrt 2 ∨ dist (v S) (v T) = 2 := by
  intro v
  have hsq : dist (v S) (v T) ^ 2 = ((S \ T).card + (T \ S).card : ℝ) := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : ∀ k : Fin (n + 1),
        dist (v S k) (v T k) ^ 2 =
          (if k ∈ S \ T then (1 : ℝ) else 0) + (if k ∈ T \ S then (1 : ℝ) else 0) := by
      intro k
      simp only [v, Real.dist_eq, Finset.mem_sdiff]
      by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T <;> simp [hkS, hkT]
      right; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hST_lt : (S ∩ T).card < 2 := by
    by_contra hge
    have hge' : 2 ≤ (S ∩ T).card := Nat.le_of_not_lt hge
    have hEqS : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hEqT : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hST (hEqS.symm.trans hEqT)
  have hsdiff1 : (S \ T).card + (S ∩ T).card = 2 := by
    rw [Finset.card_sdiff_add_card_inter, hS]
  have hsdiff2 : (T \ S).card + (S ∩ T).card = 2 := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hT]
  have hcases : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 := by omega
  rcases hcases with h0 | h1
  · right
    have h4 : dist (v S) (v T) ^ 2 = 4 := by
      rw [hsq]
      have : (S \ T).card + (T \ S).card = 4 := by omega
      exact_mod_cast this
    have hnn : 0 ≤ dist (v S) (v T) := dist_nonneg
    nlinarith
  · left
    have h2 : dist (v S) (v T) ^ 2 = 2 := by
      rw [hsq]
      have : (S \ T).card + (T \ S).card = 2 := by omega
      exact_mod_cast this
    have hnn : 0 ≤ dist (v S) (v T) := dist_nonneg
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith

private lemma exists_hyperplane_isometry (n : ℕ) :
    Nonempty ((LinearMap.ker (sumCoord n)) ≃ₗᵢ[ℝ] ℝ^n) := by
  have hφ_surj : Function.Surjective (sumCoord n) := by
    intro r
    refine ⟨WithLp.toLp 2 (fun k : Fin (n + 1) => if k = 0 then r else 0), ?_⟩
    simp [sumCoord]
  have hker : Module.finrank ℝ (LinearMap.ker (sumCoord n)) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker (sumCoord n)
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h
    omega
  exact ⟨((stdOrthonormalBasis ℝ (LinearMap.ker (sumCoord n))).reindex (finCongr hker)).repr⟩

set_option linter.unusedVariables false in
theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨({(0 : ℝ^0)} : Set (ℝ^0)).ncard, ⟨{0}, ?_, rfl⟩, ?_⟩
    · refine ⟨⟨⟨0, Set.mem_singleton 0⟩⟩, fun x hx y hy z hz hxy _ _ => ?_⟩
      simp only [Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · simp
  · obtain ⟨e⟩ := exists_hyperplane_isometry n
    let v : Finset (Fin (n + 1)) → ℝ^(n + 1) := fun U =>
      WithLp.toLp 2 (fun k : Fin (n + 1) => (if k ∈ U then (1 : ℝ) else 0) - 2 / (n + 1 : ℝ))
    have hv_mem : ∀ U : Finset (Fin (n + 1)), U.card = 2 → v U ∈ LinearMap.ker (sumCoord n) := by
      intro U hU
      rw [LinearMap.mem_ker]
      simp only [sumCoord, LinearMap.coe_mk, AddHom.coe_mk, v, Finset.sum_sub_distrib,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hU, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hne ⊢
      field_simp [hne]
      ring
    let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
    let f : {U // U ∈ P} → ℝ^n := fun U => e ⟨v U.1, hv_mem U.1 (Finset.mem_powersetCard.mp U.2).2⟩
    have hf_dist : ∀ U V : {U // U ∈ P}, U ≠ V →
        dist (f U) (f V) = Real.sqrt 2 ∨ dist (f U) (f V) = 2 := by
      intro U V hUV
      have hne : U.1 ≠ V.1 := fun h => hUV (Subtype.ext h)
      have hdist : dist (f U) (f V) = dist (v U.1) (v V.1) := by
        simp only [f, e.dist_map]
        rfl
      rw [hdist]
      exact alweiss_dist_eq (Finset.mem_powersetCard.mp U.2).2
        (Finset.mem_powersetCard.mp V.2).2 hne
    have hf_inj : Function.Injective f := by
      intro U V hEq
      by_contra hne
      have hd0 : dist (f U) (f V) = 0 := by rw [hEq, dist_self]
      rcases hf_dist U V hne with h1 | h2
      · rw [hd0] at h1
        have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      · rw [hd0] at h2
        norm_num at h2
    let A : Set (ℝ^n) := Set.range f
    have hA_card : A.ncard = (n + 1).choose 2 := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
      simp [P]
    have hA_nonempty : Nonempty A := by
      have hpos : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
      have hPne : P.Nonempty := Finset.card_pos.mp (by simpa [P] using hpos)
      obtain ⟨U, hU⟩ := hPne
      exact ⟨⟨f ⟨U, hU⟩, ⟨⟨U, hU⟩, rfl⟩⟩⟩
    have hA_iso : A.IsIsosceles := by
      refine ⟨hA_nonempty, ?_⟩
      rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ _ ⟨W, rfl⟩ hUV hVW hUW
      have hUV' : U ≠ V := fun h => hUV (congrArg f h)
      have hVW' : V ≠ W := fun h => hVW (congrArg f h)
      have hWU' : W ≠ U := fun h => hUW (congrArg f h.symm)
      rcases hf_dist U V hUV' with h1 | h1 <;>
        rcases hf_dist V W hVW' with h2 | h2 <;>
        rcases hf_dist W U hWU' with h3 | h3 <;>
        simp [IsIsosceles, h1, h2, h3]
    exact ⟨A.ncard, ⟨A, hA_iso, rfl⟩, hA_card.ge⟩

end Erdos503

#print axioms Erdos503.erdos_503.variants.lower_bound
