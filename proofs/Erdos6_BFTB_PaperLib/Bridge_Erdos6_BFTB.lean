import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Nth

/-!
# Bridge: PaperLib (`CongruentPrimes`) -> FormalConjectures/ErdosProblems/6

This file reproduces verbatim the definition `primeGap` (from
`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`) and BOTH unlinked `research solved`
theorem statements from `FormalConjectures/ErdosProblems/6.lean` (zero open PRs touching either
variant!):
1. `Erdos6.erdos_6.variants.increasing` (`@[category research solved, AMS 11]`): for all `m`,
   infinitely many `n` satisfy `primeGap n < primeGap (n + 1) < ... < primeGap (n + m)`.
2. `Erdos6.erdos_6.variants.decreasing` (`@[category research solved, AMS 11]`): for all `m`,
   infinitely many `n` satisfy `primeGap n > primeGap (n + 1) > ... > primeGap (n + m)`.

Both are proved via the Banks–Freiberg–Turnage-Butterbaugh (2015) consecutive-primes-in-tuples
method combining PaperLib's unconditional Maynard–Tao progression clusters
(`Nat.maynard_tao_admissible_prime_clusters_modEq`) with PaperLib's intermediate-composite CRT
sieve (`Nat.exists_bftb_composite_sieve_modulus`) applied to super-increasing / super-decreasing
`K!`-divisible admissible tuples `{K! * (3^j - 1)}` and `{K! * (3^(K-1) - 3^(K-1-j))}`.

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean
-- ============================================================================

noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace Erdos6

-- ============================================================================
-- Helper lemmas: super-increasing / super-decreasing admissible tuples + BFTB
-- ============================================================================

private lemma isPrimeAdmissible_of_forall_factorial_dvd {H : Finset ℕ}
    (hdvd : ∀ h ∈ H, H.card.factorial ∣ h) : H.IsPrimeAdmissible := by
  rw [Finset.isPrimeAdmissible_iff_le_card]
  intro p hp hp_prime
  have hsub : H.image (· % p) ⊆ {0} := by
    intro r hr
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_singleton]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_factorial hp_prime.pos (Finset.mem_Icc.mp hp).2).trans (hdvd h hh))
  calc (H.image (· % p)).card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton 0
    _ < p := hp_prime.one_lt

/-- General BFTB consecutive-primes-in-a-tuple extraction: given a prime-admissible finset `H`
containing `0` with `2 ≤ H.card` and `m + 2 ≤` primes forced in `x + H`, there are infinitely many
indices `n` such that the `m + 2` consecutive primes `p_n, ..., p_{n + m + 1}` all have shifts
`p_{n + j} - x ∈ H` for a common base `x`. -/
private lemma frequently_consecutive_primes_in_tuple {m : ℕ}
    (H_of : ∀ K ≥ 2, ∃ H : Finset ℕ, H.card = K ∧ H.IsPrimeAdmissible ∧ 0 ∈ H ∧
      ∀ a b c : ℕ, a ∈ H → b ∈ H → c ∈ H → a < b → b < c →
        (b - a < c - b)) :
    {n | ∀ i ∈ Finset.range m, primeGap (n + i) < primeGap (n + i + 1)}.Infinite := by
  obtain ⟨K, hK_ge, hMT⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq (m + 2)
  have hK2 : 2 ≤ K := by omega
  obtain ⟨H, hHcard, hadm, h0H, hgap⟩ := H_of K hK2
  have hH2 : 2 ≤ H.card := hHcard ▸ hK2
  obtain ⟨W₀, b₀, P_max, hW₀, _, _, hb₀cop, hcomp⟩ :=
    Nat.exists_bftb_composite_sieve_modulus (q := 1) (a := 0) le_rfl (Nat.coprime_one_right 0)
      h0H hH2 (fun _ _ => one_dvd _)
  have hnth_mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount_nth : ∀ r : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime r) = r := fun r =>
    hnth_mono.injective (Nat.nth_count (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r))
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  let M_thr := max (Nat.nth Nat.Prime (N₀ + 1) + 1) P_max
  obtain ⟨x, hxM, hxb₀, hprime_card⟩ := hMT H hHcard hadm hW₀ hb₀cop M_thr
  have hx_gt : Nat.nth Nat.Prime (N₀ + 1) < x :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hxM)
  have hx_ge_P : P_max ≤ x := (le_max_right _ _).trans hxM
  let h_max := H.max' ⟨0, h0H⟩
  let P_x := (Finset.Icc x (x + h_max)).filter Nat.Prime
  have himg_sub : (H.filter (fun h => (x + h).Prime)).image (x + ·) ⊆ P_x := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hhH, hxh_pr⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right x h, Nat.add_le_add_left (H.le_max' h hhH) x⟩, hxh_pr⟩
  have hm2_Px : m + 2 ≤ P_x.card := by
    calc m + 2 ≤ (H.filter (fun h => (x + h).Prime)).card := hprime_card
      _ = ((H.filter (fun h => (x + h).Prime)).image (x + ·)).card :=
          (Finset.card_image_of_injective _ (fun _ _ heq => Nat.add_left_cancel heq)).symm
      _ ≤ P_x.card := Finset.card_le_card himg_sub
  let n₀ := Nat.count Nat.Prime x
  have hN₀_lt : N₀ < n₀ := by
    have hle : N₀ + 1 ≤ n₀ := by
      dsimp only [n₀]
      rw [← hcount_nth (N₀ + 1), Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hx_gt.le))
    omega
  have hmem_Px : ∀ j < m + 2, Nat.nth Nat.Prime (n₀ + j) ∈ P_x := by
    intro j hj
    set q_j := Nat.nth Nat.Prime (n₀ + j)
    have hq_j_pr : q_j.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n₀ + j)
    have hcnt_qj : Nat.count Nat.Prime q_j = n₀ + j := hcount_nth (n₀ + j)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq_j_pr⟩
    · by_contra! hlt_x
      have hsub : insert q_j ((Finset.range q_j).filter Nat.Prime) ⊆
          (Finset.range x).filter Nat.Prime := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu_r
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_x, hq_j_pr⟩
        · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu_r
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu_lt).trans hlt_x), hu_pr⟩
      have hnotMem : q_j ∉ (Finset.range q_j).filter Nat.Prime := fun hm =>
        Nat.lt_irrefl q_j (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotMem, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard
      omega
    · by_contra! hgt
      have hsub : ((Finset.range x).filter Nat.Prime) ∪ P_x ⊆
          (Finset.range q_j).filter Nat.Prime := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu_lt).trans (by omega)), hu_pr⟩
        · obtain ⟨hu_Icc, hu_pr⟩ := Finset.mem_filter.mp hu2
          have hu_le := (Finset.mem_Icc.mp hu_Icc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hu_le hgt), hu_pr⟩
      have hdisj : Disjoint ((Finset.range x).filter Nat.Prime) P_x := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu2).1).1
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard
      omega
  refine ⟨n₀, fun i hi => ?_, hN₀_lt⟩
  have hi_lt : i < m := Finset.mem_range.mp hi
  have hp0 := hmem_Px i (by omega)
  have hp1 := hmem_Px (i + 1) (by omega)
  have hp2 := hmem_Px (i + 2) (by omega)
  have h0_mem : Nat.nth Nat.Prime (n₀ + i) - x ∈ H :=
    hcomp hx_ge_P hxb₀ (Finset.mem_filter.mp hp0).1 (Finset.mem_filter.mp hp0).2
  have h1_mem : Nat.nth Nat.Prime (n₀ + (i + 1)) - x ∈ H :=
    hcomp hx_ge_P hxb₀ (Finset.mem_filter.mp hp1).1 (Finset.mem_filter.mp hp1).2
  have h2_mem : Nat.nth Nat.Prime (n₀ + (i + 2)) - x ∈ H :=
    hcomp hx_ge_P hxb₀ (Finset.mem_filter.mp hp2).1 (Finset.mem_filter.mp hp2).2
  have hx0 : x ≤ Nat.nth Nat.Prime (n₀ + i) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp0).1).1
  have hx1 : x ≤ Nat.nth Nat.Prime (n₀ + (i + 1)) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
  have hx2 : x ≤ Nat.nth Nat.Prime (n₀ + (i + 2)) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
  have hlt01 : Nat.nth Nat.Prime (n₀ + i) < Nat.nth Nat.Prime (n₀ + (i + 1)) :=
    hnth_mono (by omega)
  have hlt12 : Nat.nth Nat.Prime (n₀ + (i + 1)) < Nat.nth Nat.Prime (n₀ + (i + 2)) :=
    hnth_mono (by omega)
  have hstep := hgap _ _ _ h0_mem h1_mem h2_mem (by omega) (by omega)
  dsimp only [primeGap]
  have heq1 : n₀ + i + 1 = n₀ + (i + 1) := by omega
  have heq2 : n₀ + i + 1 + 1 = n₀ + (i + 2) := by omega
  rw [heq2, heq1]
  omega

private lemma frequently_consecutive_primes_in_tuple_dec {m : ℕ}
    (H_of : ∀ K ≥ 2, ∃ H : Finset ℕ, H.card = K ∧ H.IsPrimeAdmissible ∧ 0 ∈ H ∧
      ∀ a b c : ℕ, a ∈ H → b ∈ H → c ∈ H → a < b → b < c →
        (c - b < b - a)) :
    {n | ∀ i ∈ Finset.range m, primeGap (n + i) > primeGap (n + i + 1)}.Infinite := by
  obtain ⟨K, hK_ge, hMT⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq (m + 2)
  have hK2 : 2 ≤ K := by omega
  obtain ⟨H, hHcard, hadm, h0H, hgap⟩ := H_of K hK2
  have hH2 : 2 ≤ H.card := hHcard ▸ hK2
  obtain ⟨W₀, b₀, P_max, hW₀, _, _, hb₀cop, hcomp⟩ :=
    Nat.exists_bftb_composite_sieve_modulus (q := 1) (a := 0) le_rfl (Nat.coprime_one_right 0)
      h0H hH2 (fun _ _ => one_dvd _)
  have hnth_mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount_nth : ∀ r : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime r) = r := fun r =>
    hnth_mono.injective (Nat.nth_count (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r))
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  let M_thr := max (Nat.nth Nat.Prime (N₀ + 1) + 1) P_max
  obtain ⟨x, hxM, hxb₀, hprime_card⟩ := hMT H hHcard hadm hW₀ hb₀cop M_thr
  have hx_gt : Nat.nth Nat.Prime (N₀ + 1) < x :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hxM)
  have hx_ge_P : P_max ≤ x := (le_max_right _ _).trans hxM
  let h_max := H.max' ⟨0, h0H⟩
  let P_x := (Finset.Icc x (x + h_max)).filter Nat.Prime
  have himg_sub : (H.filter (fun h => (x + h).Prime)).image (x + ·) ⊆ P_x := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hhH, hxh_pr⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right x h, Nat.add_le_add_left (H.le_max' h hhH) x⟩, hxh_pr⟩
  have hm2_Px : m + 2 ≤ P_x.card := by
    calc m + 2 ≤ (H.filter (fun h => (x + h).Prime)).card := hprime_card
      _ = ((H.filter (fun h => (x + h).Prime)).image (x + ·)).card :=
          (Finset.card_image_of_injective _ (fun _ _ heq => Nat.add_left_cancel heq)).symm
      _ ≤ P_x.card := Finset.card_le_card himg_sub
  let n₀ := Nat.count Nat.Prime x
  have hN₀_lt : N₀ < n₀ := by
    have hle : N₀ + 1 ≤ n₀ := by
      dsimp only [n₀]
      rw [← hcount_nth (N₀ + 1), Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hx_gt.le))
    omega
  have hmem_Px : ∀ j < m + 2, Nat.nth Nat.Prime (n₀ + j) ∈ P_x := by
    intro j hj
    set q_j := Nat.nth Nat.Prime (n₀ + j)
    have hq_j_pr : q_j.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n₀ + j)
    have hcnt_qj : Nat.count Nat.Prime q_j = n₀ + j := hcount_nth (n₀ + j)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq_j_pr⟩
    · by_contra! hlt_x
      have hsub : insert q_j ((Finset.range q_j).filter Nat.Prime) ⊆
          (Finset.range x).filter Nat.Prime := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu_r
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_x, hq_j_pr⟩
        · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu_r
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu_lt).trans hlt_x), hu_pr⟩
      have hnotMem : q_j ∉ (Finset.range q_j).filter Nat.Prime := fun hm =>
        Nat.lt_irrefl q_j (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotMem, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard
      omega
    · by_contra! hgt
      have hsub : ((Finset.range x).filter Nat.Prime) ∪ P_x ⊆
          (Finset.range q_j).filter Nat.Prime := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · obtain ⟨hu_lt, hu_pr⟩ := Finset.mem_filter.mp hu1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu_lt).trans (by omega)), hu_pr⟩
        · obtain ⟨hu_Icc, hu_pr⟩ := Finset.mem_filter.mp hu2
          have hu_le := (Finset.mem_Icc.mp hu_Icc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hu_le hgt), hu_pr⟩
      have hdisj : Disjoint ((Finset.range x).filter Nat.Prime) P_x := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu2).1).1
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard
      omega
  refine ⟨n₀, fun i hi => ?_, hN₀_lt⟩
  have hi_lt : i < m := Finset.mem_range.mp hi
  have hp0 := hmem_Px i (by omega)
  have hp1 := hmem_Px (i + 1) (by omega)
  have hp2 := hmem_Px (i + 2) (by omega)
  have h0_mem : Nat.nth Nat.Prime (n₀ + i) - x ∈ H :=
    hcomp hx_ge_P hxb₀ (Finset.mem_filter.mp hp0).1 (Finset.mem_filter.mp hp0).2
  have h1_mem : Nat.nth Nat.Prime (n₀ + (i + 1)) - x ∈ H :=
    hcomp hx_ge_P hxb₀ (Finset.mem_filter.mp hp1).1 (Finset.mem_filter.mp hp1).2
  have h2_mem : Nat.nth Nat.Prime (n₀ + (i + 2)) - x ∈ H :=
    hcomp hx_ge_P hxb₀ (Finset.mem_filter.mp hp2).1 (Finset.mem_filter.mp hp2).2
  have hx0 : x ≤ Nat.nth Nat.Prime (n₀ + i) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp0).1).1
  have hx1 : x ≤ Nat.nth Nat.Prime (n₀ + (i + 1)) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
  have hx2 : x ≤ Nat.nth Nat.Prime (n₀ + (i + 2)) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
  have hlt01 : Nat.nth Nat.Prime (n₀ + i) < Nat.nth Nat.Prime (n₀ + (i + 1)) :=
    hnth_mono (by omega)
  have hlt12 : Nat.nth Nat.Prime (n₀ + (i + 1)) < Nat.nth Nat.Prime (n₀ + (i + 2)) :=
    hnth_mono (by omega)
  have hstep := hgap _ _ _ h0_mem h1_mem h2_mem (by omega) (by omega)
  dsimp only [primeGap]
  have heq1 : n₀ + i + 1 = n₀ + (i + 1) := by omega
  have heq2 : n₀ + i + 1 + 1 = n₀ + (i + 2) := by omega
  rw [heq2, heq1]
  omega

-- ============================================================================
-- Target theorems (verbatim signatures from FormalConjectures/ErdosProblems/6.lean)
-- ============================================================================

/--
For all $m$, there are infinitely many $n$ such that $d_n < d_{n+1} < \dots < d_{n+m}$,
where $d$ denotes the prime gap function.

Proved by Banks, Freiberg, and Turnage-Butterbaugh [BFT15] with an application of the
Maynard-Tao machinery concerning bounded gaps between primes [Ma15]
-/
theorem erdos_6.variants.increasing (m : ℕ) :
    {n | ∀ i ∈ Finset.range m, primeGap (n + i) < primeGap (n + i + 1)}.Infinite := by
  refine frequently_consecutive_primes_in_tuple fun K hK => ?_
  let M := K.factorial
  have hM_pos : 0 < M := Nat.factorial_pos K
  let f : ℕ → ℕ := fun j => M * (3 ^ j - 1)
  have hf_mono : StrictMono f := by
    intro i j hij
    dsimp only [f]
    have hpow : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
    have h1 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by norm_num)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos
  let H : Finset ℕ := (Finset.range K).image f
  have hHcard : H.card = K := by
    rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_range]
  have h0H : 0 ∈ H := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [f]⟩
  have hadm : H.IsPrimeAdmissible := isPrimeAdmissible_of_forall_factorial_dvd fun h hh => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    rw [hHcard]
    exact dvd_mul_right M _
  refine ⟨H, hHcard, hadm, h0H, fun a b c ha hb hc hab hbc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  have hij : i < j := hf_mono.lt_iff_lt.mp hab
  have hjr : j < r := hf_mono.lt_iff_lt.mp hbc
  have h3_le : 3 * 3 ^ j ≤ 3 ^ r := by
    calc 3 * 3 ^ j = 3 ^ (j + 1) := by rw [pow_succ']
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hjr
  have h1i : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by norm_num)
  have h1j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
  have h1r : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
  have h3i_lt : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
  have hsub1 : f j - f i = M * (3 ^ j - 3 ^ i) := by
    dsimp only [f]
    rw [← Nat.mul_sub_left_distrib]
    congr 1; omega
  have hsub2 : f r - f j = M * (3 ^ r - 3 ^ j) := by
    dsimp only [f]
    rw [← Nat.mul_sub_left_distrib]
    congr 1; omega
  have hpos_r : 0 < 3 ^ (K - 1 - r) := by positivity
  rw [hsub1, hsub2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos

/--
For all $m$, there are infinitely many $n$ such that $d_n > d_{n+1} > \dots > d_{n+m}$,
where $d$ denotes the prime gap function.

Proved by Banks, Freiberg, and Turnage-Butterbaugh [BFT15] with an application of the
Maynard-Tao machinery concerning bounded gaps between primes [Ma15]
-/
theorem erdos_6.variants.decreasing (m : ℕ) :
    {n | ∀ i ∈ Finset.range m, primeGap (n + i) > primeGap (n + i + 1)}.Infinite := by
  refine frequently_consecutive_primes_in_tuple_dec fun K hK => ?_
  let M := K.factorial
  have hM_pos : 0 < M := Nat.factorial_pos K
  let f : ℕ → ℕ := fun j => M * (3 ^ (K - 1) - 3 ^ (K - 1 - j))
  have hf_inj : Set.InjOn f (Finset.range K : Set ℕ) := by
    intro i hi j hj heq
    have hiK : i < K := Finset.mem_range.mp hi
    have hjK : j < K := Finset.mem_range.mp hj
    have heq' : 3 ^ (K - 1) - 3 ^ (K - 1 - i) = 3 ^ (K - 1) - 3 ^ (K - 1 - j) :=
      Nat.eq_of_mul_eq_mul_left hM_pos heq
    have hle_i : 3 ^ (K - 1 - i) ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle_j : 3 ^ (K - 1 - j) ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_eq : 3 ^ (K - 1 - i) = 3 ^ (K - 1 - j) := by omega
    have hexp_eq : K - 1 - i = K - 1 - j := Nat.pow_right_injective (by norm_num) hpow_eq
    omega
  let H : Finset ℕ := (Finset.range K).image f
  have hHcard : H.card = K := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have h0H : 0 ∈ H := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [f]⟩
  have hadm : H.IsPrimeAdmissible := isPrimeAdmissible_of_forall_factorial_dvd fun h hh => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    rw [hHcard]
    exact dvd_mul_right M _
  refine ⟨H, hHcard, hadm, h0H, fun a b c ha hb hc hab hbc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  have hiK : i < K := Finset.mem_range.mp hi
  have hjK : j < K := Finset.mem_range.mp hj
  have hrK : r < K := Finset.mem_range.mp hr
  have hle_i : 3 ^ (K - 1 - i) ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle_j : 3 ^ (K - 1 - j) ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle_r : 3 ^ (K - 1 - r) ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt_ji : 3 ^ (K - 1 - j) < 3 ^ (K - 1 - i) := by
    have h1 : 3 ^ (K - 1) - 3 ^ (K - 1 - i) < 3 ^ (K - 1) - 3 ^ (K - 1 - j) :=
      Nat.lt_of_mul_lt_mul_left (a := M) hab
    omega
  have hlt_rj : 3 ^ (K - 1 - r) < 3 ^ (K - 1 - j) := by
    have h1 : 3 ^ (K - 1) - 3 ^ (K - 1 - j) < 3 ^ (K - 1) - 3 ^ (K - 1 - r) :=
      Nat.lt_of_mul_lt_mul_left (a := M) hbc
    omega
  have hij : i < j := by
    by_contra! hge
    have : 3 ^ (K - 1 - i) ≤ 3 ^ (K - 1 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3_le : 3 * 3 ^ (K - 1 - j) ≤ 3 ^ (K - 1 - i) := by
    calc 3 * 3 ^ (K - 1 - j) = 3 ^ (K - 1 - j + 1) := by rw [pow_succ']
      _ ≤ 3 ^ (K - 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub1 : f j - f i = M * (3 ^ (K - 1 - i) - 3 ^ (K - 1 - j)) := by
    dsimp only [f]
    rw [← Nat.mul_sub_left_distrib]
    congr 1; omega
  have hsub2 : f r - f j = M * (3 ^ (K - 1 - j) - 3 ^ (K - 1 - r)) := by
    dsimp only [f]
    rw [← Nat.mul_sub_left_distrib]
    congr 1; omega
  have hpos_r : 0 < 3 ^ (K - 1 - r) := by positivity
  rw [hsub1, hsub2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos

#print axioms erdos_6.variants.increasing
#print axioms erdos_6.variants.decreasing

end Erdos6
