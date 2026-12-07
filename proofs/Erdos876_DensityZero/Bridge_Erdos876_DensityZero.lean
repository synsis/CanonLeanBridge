import Mathlib

/-!
# Verified Bridge: `FormalConjectures/ErdosProblems/876.lean` (`Erdos876.erdos_876.variants.density_zero`)

Proves Erdős's 1962 Theorem I ([Er62c], restated as [DEM99, Theorem 1]):
every infinite subset-sum-free set `A ⊆ ℕ` (where no element `a ∈ A` is a finite sum of distinct
smaller elements of `A`) has natural density `0` (`A.HasDensity 0`).

- **Target**: `FormalConjectures/ErdosProblems/876.lean` (`@[category research solved, AMS 11]`, UNLINKED;
  verified live: ZERO open PRs cover `density_zero` — PR `#8873` only touches `parts.i`).
- **Axioms**: strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `native_decide`.
-/

open Filter
open scoped Topology

-- ============================================================================
-- Verbatim definitions from FormalConjecturesForMathlib
-- ============================================================================

section VerbatimDefs

/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

@[inline]
noncomputable abbrev Set.partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

def Set.HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end VerbatimDefs

namespace Erdos876

/-- Verbatim definition from `FormalConjectures/ErdosProblems/876.lean`. -/
def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

-- ============================================================================
-- Proof via Prefix-Sum Disjoint Translates (Erdős 1962, Theorem I)
-- ============================================================================

private lemma exists_strictMono_mem (A : Set ℕ) (hA : A.Infinite) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, a i ∈ A :=
  ⟨Nat.nth (· ∈ A), Nat.nth_strictMono hA, fun i => Nat.nth_mem_of_infinite hA i⟩

private lemma partialDensity_nat_eq (A : Set ℕ) (N : ℕ) :
    A.partialDensity Set.univ N = ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
  simp [Set.partialDensity]

private lemma card_tail_le_div (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ M S : ℕ, ∀ N : ℕ, (k + 1) * (A ∩ Set.Iio N).ncard ≤ (k + 1) * (M + 1) + (N + S) := by
  classical
  obtain ⟨a, ha_mono, ha_mem⟩ := exists_strictMono_mem A hA
  let M : ℕ := a (k - 1)
  let s : ℕ → ℕ := fun j => ∑ t ∈ Finset.range j, a t
  let S : ℕ := s k
  refine ⟨M, S, fun N => ?_⟩
  let F : Finset ℕ := (Finset.range N).filter (fun x => x ∈ A)
  let F_lo : Finset ℕ := F.filter (fun x => x ≤ M)
  let F_hi : Finset ℕ := F.filter (fun x => M < x)
  have hF_card : (A ∩ Set.Iio N).ncard = F.card := by
    have hEq : (A ∩ Set.Iio N) = (F : Set ℕ) := by
      ext x
      simp [F, Set.mem_Iio, and_comm]
    rw [hEq, Set.ncard_coe_finset]
  have hF_split : F.card = F_lo.card + F_hi.card := by
    have hdisj_lh : Disjoint F_lo F_hi := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : F_lo ∪ F_hi = F := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, F_lo, F_hi]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : x ≤ M
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj_lh]
  have hFlo_le : F_lo.card ≤ M + 1 := by
    have hsub : F_lo ⊆ Finset.range (M + 1) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Key step: the `k + 1` translates `{x + s j | x ∈ F_hi}` for `j ∈ Finset.range (k + 1)`
  -- are pairwise disjoint subsets of `Finset.range (N + S)`.
  have hdisj :
      ((Finset.range (k + 1)) : Set ℕ).PairwiseDisjoint
        (fun j => F_hi.image (fun x => x + s j)) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzi hzj
    obtain ⟨x, hx_hi, hx_z⟩ := Finset.mem_image.mp hzi
    obtain ⟨y, hy_hi, hy_z⟩ := Finset.mem_image.mp hzj
    have hxy : x + s i = y + s j := hx_z.trans hy_z.symm
    clear hzi hzj hx_z hy_z
    wlog hlt : i < j generalizing i j x y
    · exact this hj hi hij.symm y hy_hi x hx_hi hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    -- Now `i < j ≤ k` and `x + s i = y + s j`, so `x = y + ∑ t ∈ Ico i j, a t`.
    have hx_mem : x ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx_hi).1).2
    have hy_mem : y ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_hi).1).2
    have hy_gt : M < y := (Finset.mem_filter.mp hy_hi).2
    have hi_le_j : i ≤ j := hlt.le
    have hj_le_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hs_split : s j = s i + ∑ t ∈ Finset.Ico i j, a t := by
      dsimp [s]
      rw [← Finset.sum_range_add_sum_Ico a hi_le_j]
    have hx_eq : x = y + ∑ t ∈ Finset.Ico i j, a t := by omega
    have hsum_pos : 0 < ∑ t ∈ Finset.Ico i j, a t := by
      have hi_mem : i ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
      have ha_pos : 0 < a i := (hs (a i) (ha_mem i)).1
      exact lt_of_lt_of_le ha_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem)
    have hy_lt_x : y < x := by omega
    let B0 : Finset ℕ := (Finset.Ico i j).image a
    have hy_notMem_B0 : y ∉ B0 := by
      intro hyB
      obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp hyB
      have ht_lt : t < j := (Finset.mem_Ico.mp ht).2
      have ht_le : t ≤ k - 1 := by omega
      have h_le_M : a t ≤ M := ha_mono.monotone ht_le
      omega
    let B : Finset ℕ := insert y B0
    have hB_sub : (B : Set ℕ) ⊆ A ∩ Set.Iio x := by
      intro u hu
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu0
      · exact ⟨hy_mem, hy_lt_x⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu0
        have ht_le : t ≤ k - 1 := by
          have := (Finset.mem_Ico.mp ht).2; omega
        have h_le_M : a t ≤ M := ha_mono.monotone ht_le
        exact ⟨ha_mem t, lt_trans (lt_of_le_of_lt h_le_M hy_gt) hy_lt_x⟩
    have hB_sum : ∑ u ∈ B, u = x := by
      rw [Finset.sum_insert hy_notMem_B0, Finset.sum_image (fun u _ v _ h => ha_mono.injective h), ← hx_eq]
    exact (hs x hx_mem).2 ⟨B, hB_sub, hB_sum.symm⟩
  have hbi_sub : (Finset.range (k + 1)).biUnion (fun j => F_hi.image (fun x => x + s j)) ⊆
      Finset.range (N + S) := by
    intro z hz
    obtain ⟨j, hj, hz_im⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x, hx_hi, rfl⟩ := Finset.mem_image.mp hz_im
    have hx_lt : x < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx_hi).1).1
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsj_le : s j ≤ S := by
      dsimp [S, s]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hj_le)
    exact Finset.mem_range.mpr (by omega)
  have hcard_bi :
      ((Finset.range (k + 1)).biUnion (fun j => F_hi.image (fun x => x + s j))).card =
        (k + 1) * F_hi.card := by
    rw [Finset.card_biUnion hdisj]
    have himg : ∀ j ∈ Finset.range (k + 1), (F_hi.image (fun x => x + s j)).card = F_hi.card := by
      intro j _
      exact Finset.card_image_of_injective F_hi (add_left_injective (s j))
    rw [Finset.sum_congr rfl himg, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hFhi_bound : (k + 1) * F_hi.card ≤ N + S := by
    rw [← hcard_bi]
    exact (Finset.card_le_card hbi_sub).trans (by simp)
  rw [hF_card, hF_split, mul_add]
  have h1 : (k + 1) * F_lo.card ≤ (k + 1) * (M + 1) := Nat.mul_le_mul_left _ hFlo_le
  omega

/--
**Erdős [Er62c, Theorem I]** (restated as [DEM99, Theorem 1]):
Every infinite subset-sum-free set `A ⊆ ℕ` has natural density `0`.
-/
theorem erdos_876.variants.density_zero (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    A.HasDensity 0 := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (2 / ε)
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    have : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
    linarith
  obtain ⟨M, S, hbound⟩ := card_tail_le_div A hA hs k hk1
  let C : ℕ := (k + 1) * (M + 1) + S
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (C : ℝ)) / ((k + 1 : ℝ) * ε) + 1)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, partialDensity_nat_eq]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    positivity
  have hnonneg : 0 ≤ ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by positivity
  rw [abs_of_nonneg hnonneg]
  have hb_real :
      ((k + 1 : ℕ) : ℝ) * ((A ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) + (C : ℝ) := by
    have hnat := hbound N
    have hnat' : (k + 1) * (A ∩ Set.Iio N).ncard ≤ N + C := by dsimp [C]; omega
    exact_mod_cast hnat'
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv1 : ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤
      1 / ((k : ℝ) + 1) + (C : ℝ) / (((k : ℝ) + 1) * (N : ℝ)) := by
    have hb' : ((k : ℝ) + 1) * ((A ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) + (C : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hb_real
    rw [div_le_iff₀ hN_pos]
    have hden : (0 : ℝ) < ((k : ℝ) + 1) * (N : ℝ) := mul_pos hk_pos hN_pos
    have hcalc : (1 / ((k : ℝ) + 1) + (C : ℝ) / (((k : ℝ) + 1) * (N : ℝ))) * (N : ℝ) =
        ((N : ℝ) + (C : ℝ)) / ((k : ℝ) + 1) := by
      field_simp
    rw [hcalc, le_div_iff₀ hk_pos]
    linarith
  have hterm1 : 1 / ((k : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have : 2 / ε < (k : ℝ) + 1 := by linarith
    have := (div_lt_iff₀ hε).mp this
    linarith
  have hterm2 : (C : ℝ) / (((k : ℝ) + 1) * (N : ℝ)) < ε / 2 := by
    have hN_gt : (2 * (C : ℝ)) / ((k + 1 : ℝ) * ε) < (N : ℝ) := by
      have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
      linarith
    have hden : (0 : ℝ) < ((k : ℝ) + 1) * (N : ℝ) := mul_pos hk_pos hN_pos
    rw [div_lt_iff₀ hden]
    have hke : (0 : ℝ) < ((k : ℝ) + 1) * ε := mul_pos hk_pos hε
    have hmul := (div_lt_iff₀ hke).mp hN_gt
    linarith
  linarith

end Erdos876

#print axioms Erdos876.erdos_876.variants.density_zero
