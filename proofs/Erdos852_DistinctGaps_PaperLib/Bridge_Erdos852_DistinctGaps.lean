import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Nth

/-!
# Bridge: PaperLib (`CongruentPrimes`) -> FormalConjectures/ErdosProblems/852

This file reproduces verbatim the definitions `primeGap` (from
`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`), `Erdos852.DistinctGapRun`, and the
unlinked `research solved` theorem statement `Erdos852.erdos_852.variants.tendsto_atTop` from
`FormalConjectures/ErdosProblems/852.lean` (zero open PRs!).

As noted in `ErdosProblems/852.lean`, `erdos_852.variants.tendsto_atTop` follows directly from
the existence of arbitrarily long runs of strictly increasing consecutive prime gaps (Banks–
Freiberg–Turnage-Butterbaugh 2015), proved unconditionally via PaperLib's Maynard–Tao progression
clusters (`Nat.maynard_tao_admissible_prime_clusters_modEq`) and BFTB intermediate-composite CRT
sieve (`Nat.exists_bftb_composite_sieve_modulus`).

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean
-- ============================================================================

noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

open Filter

namespace Erdos852

-- ============================================================================
-- Verbatim definition & theorem from FormalConjectures/ErdosProblems/852.lean
-- ============================================================================

def DistinctGapRun (n H : ℕ) : Prop :=
  Set.InjOn primeGap (Set.Ico n (n + H))

private lemma exists_strictly_increasing_gaps (m : ℕ) :
    ∃ n : ℕ, ∀ i < m, primeGap (n + i) < primeGap (n + i + 1) := by
  obtain ⟨K, hK_ge, hMT⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq (m + 2)
  have hK2 : 2 ≤ K := by omega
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
  have hadm : H.IsPrimeAdmissible := by
    rw [Finset.isPrimeAdmissible_iff_le_card]
    intro p hp hp_prime
    have hsub : H.image (· % p) ⊆ {0} := by
      intro r hr
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_singleton]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
      have hdiv : p ∣ M := Nat.dvd_factorial hp_prime.pos (by rw [← hHcard]; exact (Finset.mem_Icc.mp hp).2)
      exact Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right M _))
    calc (H.image (· % p)).card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
      _ < p := hp_prime.one_lt
  have hH2 : 2 ≤ H.card := hHcard ▸ hK2
  obtain ⟨W₀, b₀, P_max, hW₀, _, _, hb₀cop, hcomp⟩ :=
    Nat.exists_bftb_composite_sieve_modulus (q := 1) (a := 0) le_rfl (Nat.coprime_one_right 0)
      h0H hH2 (fun _ _ => one_dvd _)
  have hnth_mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount_nth : ∀ r : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime r) = r := fun r =>
    hnth_mono.injective (Nat.nth_count (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r))
  obtain ⟨x, hxP, hxb₀, hprime_card⟩ := hMT H hHcard hadm hW₀ hb₀cop P_max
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
  refine ⟨n₀, fun i hi => ?_⟩
  have hp0 := hmem_Px i (by omega)
  have hp1 := hmem_Px (i + 1) (by omega)
  have hp2 := hmem_Px (i + 2) (by omega)
  have h0_mem : Nat.nth Nat.Prime (n₀ + i) - x ∈ H :=
    hcomp hxP hxb₀ (Finset.mem_filter.mp hp0).1 (Finset.mem_filter.mp hp0).2
  have h1_mem : Nat.nth Nat.Prime (n₀ + (i + 1)) - x ∈ H :=
    hcomp hxP hxb₀ (Finset.mem_filter.mp hp1).1 (Finset.mem_filter.mp hp1).2
  have h2_mem : Nat.nth Nat.Prime (n₀ + (i + 2)) - x ∈ H :=
    hcomp hxP hxb₀ (Finset.mem_filter.mp hp2).1 (Finset.mem_filter.mp hp2).2
  have hx0 : x ≤ Nat.nth Nat.Prime (n₀ + i) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp0).1).1
  have hx1 : x ≤ Nat.nth Nat.Prime (n₀ + (i + 1)) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
  have hx2 : x ≤ Nat.nth Nat.Prime (n₀ + (i + 2)) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
  have hlt01 : Nat.nth Nat.Prime (n₀ + i) < Nat.nth Nat.Prime (n₀ + (i + 1)) :=
    hnth_mono (by omega)
  have hlt12 : Nat.nth Nat.Prime (n₀ + (i + 1)) < Nat.nth Nat.Prime (n₀ + (i + 2)) :=
    hnth_mono (by omega)
  obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp h0_mem
  obtain ⟨b, _, hb_eq⟩ := Finset.mem_image.mp h1_mem
  obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp h2_mem
  have hab : a < b := hf_mono.lt_iff_lt.mp (by omega)
  have hbc : b < c := hf_mono.lt_iff_lt.mp (by omega)
  have h3_le : 3 * 3 ^ b ≤ 3 ^ c := by
    calc 3 * 3 ^ b = 3 ^ (b + 1) := by rw [pow_succ']
      _ ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) hbc
  have h1a : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
  have h1b : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
  have h1c : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by norm_num)
  have h3a_lt : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hsub1 : f b - f a = M * (3 ^ b - 3 ^ a) := by
    dsimp only [f]; rw [← Nat.mul_sub_left_distrib]; congr 1; omega
  have hsub2 : f c - f b = M * (3 ^ c - 3 ^ b) := by
    dsimp only [f]; rw [← Nat.mul_sub_left_distrib]; congr 1; omega
  have hstep : f b - f a < f c - f b := by
    rw [hsub1, hsub2]; exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos
  dsimp only [primeGap]
  have heq1 : n₀ + i + 1 = n₀ + (i + 1) := by omega
  have heq2 : n₀ + i + 1 + 1 = n₀ + (i + 2) := by omega
  rw [heq2, heq1]
  omega

/--
Brun's sieve implies $h(x) \to \infty$ as $x \to \infty$ (remark on
[erdosproblems.com/852](https://www.erdosproblems.com/852)).

This also follows from `Erdos6.erdos_6.variants.increasing`, because strictly increasing prime
gaps are distinct.
-/
theorem erdos_852.variants.tendsto_atTop :
    ∀ H : ℕ, ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, (n : ℝ) < x ∧ DistinctGapRun n H := by
  intro H
  obtain ⟨n, hinc⟩ := exists_strictly_increasing_gaps H
  have hmono : ∀ a b : ℕ, n ≤ a → a < b → b < n + H → primeGap a < primeGap b := by
    intro a b hna hab hbH
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    subst hk
    induction k with
    | zero =>
      have hi : a - n < H := by omega
      have ha_eq : n + (a - n) = a := by omega
      have hstep := hinc (a - n) hi
      rwa [ha_eq] at hstep
    | succ k ih =>
      have h1 : primeGap a < primeGap (a + (k + 1)) := ih (by omega) (by omega)
      have hi : a + (k + 1) - n < H := by omega
      have hstep := hinc (a + (k + 1) - n) hi
      have heq : n + (a + (k + 1) - n) = a + (k + 1) := by omega
      rw [heq] at hstep
      exact lt_trans h1 hstep
  have hrun : DistinctGapRun n H := by
    intro a ha b hb hab
    simp only [Set.mem_Ico] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ne_of_lt (hmono a b ha.1 hlt hb.2))
    · rfl
    · exact absurd hab (ne_of_gt (hmono b a hb.1 hgt ha.2))
  filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
  exact ⟨n, hx, hrun⟩

#print axioms erdos_852.variants.tendsto_atTop

end Erdos852
