import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Verified Proof for `FormalConjectures/ErdosProblems/1141.lean` (`erdos_1141.variants.mertens_third`)

Proves the verbatim `FormalConjectures` theorem `Erdos1141.erdos_1141.variants.mertens_third`
(`@[category research solved, AMS 11]`, unlinked `sorry`):

$$\forall n \ge 3,\qquad \frac{1}{3 \log n} \le \prod_{p \le n} \left(1 - \frac{1}{p}\right).$$

Proof method:
1. For $3 \le n \le 17$, direct verification over the seven primes $\le 17$ using `Real.log_two_gt_d9`
   and `Real.log_three_gt_d9`.
2. For $n \ge 18$, split the product at $17$:
   - Apply $-\log(1 - 1/p) = \log(p / (p - 1)) \le 1/(p - 1) = 1/p + (1/(p - 1) - 1/p)$ for primes
     $18 \le p \le n$, telescoping the tail $\sum_{18 \le m \le n} (1/(m - 1) - 1/m) \le 1/17$.
   - Bound $\sum_{18 \le p \le n} 1/p$ via discrete Abel summation on
     `S(m) = ArithmeticFunction.mertensFirstSum m ≤ Real.log m`
     (`ArithmeticFunction.mertensFirstSum_le_log` from
     `PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens`) and the elementary telescope
     $1 - \frac{\log m}{\log(m + 1)} \le \log(\log(m + 1)) - \log(\log m)$.
   - Combine with rational bounds on $\log p$ for $p \in \{2, 3, 5, 7, 11, 13, 17\}$ to obtain
     $-\log \prod_{p \le n} (1 - 1/p) \le \log 3 + \log(\log n)$.
-/

namespace Erdos1141

private lemma filter_range_succ_eq_Icc (n : ℕ) :
    (Finset.range (n + 1)).filter Nat.Prime = (Finset.Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨h1, hp⟩ ↦ ⟨⟨hp.one_le, Nat.lt_succ_iff.mp h1⟩, hp⟩,
    fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le h2, hp⟩⟩

private lemma prod_one_sub_inv_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have hlt : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

private lemma neg_log_one_sub_inv_le {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrewrite : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
    rw [h1, inv_div]
  have hlog : -Real.log (1 - 1 / (p : ℝ)) = Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Real.log_inv, hrewrite]
  rw [hlog]
  have hstep := Real.log_le_sub_one_of_pos (div_pos hp_pos hp1_pos)
  have hsub : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by field_simp; ring
  linarith

private lemma sum_Icc_18_telescope (n : ℕ) (hn : 18 ≤ n) :
    ∑ m ∈ Finset.Icc 18 n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 / 17 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ k hk ih =>
    rw [show Finset.Icc 18 (k + 1) = insert (k + 1) (Finset.Icc 18 k) by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    push_cast
    ring

private lemma sum_tail_inv_le (n : ℕ) (hn : 18 ≤ n) :
    ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 / 17 := by
  have hle1 :
      ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
        ∑ m ∈ Finset.Icc 18 n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ ↦ ?_
    have hm18 : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h1 : 1 / (m : ℝ) ≤ 1 / ((m : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have htel := sum_Icc_18_telescope n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

private lemma one_sub_log_div_log_succ_le {m : ℕ} (hm : 2 ≤ m) :
    1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm1' : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have ha : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hb : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos hm1'
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  linarith

private lemma sum_abel_Icc_18_le (n : ℕ) (hn : 18 ≤ n) :
    ∑ m ∈ Finset.Icc 18 n,
        (ArithmeticFunction.mertensFirstSum m - ArithmeticFunction.mertensFirstSum (m - 1)) /
          Real.log (m : ℝ) ≤
      ArithmeticFunction.mertensFirstSum n / Real.log (n : ℝ) -
        ArithmeticFunction.mertensFirstSum 17 / Real.log 18 +
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 18)) := by
  let S : ℕ → ℝ := ArithmeticFunction.mertensFirstSum
  change ∑ m ∈ Finset.Icc 18 n, (S m - S (m - 1)) / Real.log (m : ℝ) ≤
    S n / Real.log (n : ℝ) - S 17 / Real.log 18 +
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 18))
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num
    ring_nf
    exact le_rfl
  | succ k hk ih =>
    rw [show Finset.Icc 18 (k + 1) = insert (k + 1) (Finset.Icc 18 k) by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1]
    have hk2 : 2 ≤ k := by omega
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
        (by exact_mod_cast (by omega : k ≤ k + 1))
    have hinv_diff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hlogk_pos hlog_le
      linarith
    have hSk_le : S k ≤ Real.log (k : ℝ) := ArithmeticFunction.mertensFirstSum_le_log hk2
    have hSk_mul :
        S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hSk_le hinv_diff_nn
      have h2 :
          Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
            1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [hlogk_pos.ne', hlogk1_pos.ne']
      linarith
    have htele := one_sub_log_div_log_succ_le hk2
    have hring :
        (S (k + 1) - S k) / Real.log ((k + 1 : ℕ) : ℝ) + S k / Real.log (k : ℝ) =
          S (k + 1) / Real.log ((k + 1 : ℕ) : ℝ) +
            S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      ring
    linarith

private lemma sum_primes_Icc_18_inv_le (n : ℕ) (hn : 18 ≤ n) :
    ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 / (p : ℝ)) ≤
      1 - ArithmeticFunction.mertensFirstSum 17 / Real.log 18 +
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 18)) := by
  have hstep_sum :
      ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 / (p : ℝ)) =
        ∑ m ∈ Finset.Icc 18 n,
          (ArithmeticFunction.mertensFirstSum m - ArithmeticFunction.mertensFirstSum (m - 1)) /
            Real.log (m : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm18 : 18 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [hsub]
    have hlogm_ne : Real.log ((r + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < r + 1))).ne'
    by_cases hp : (r + 1).Prime
    · simp only [hp, ite_true]
      rw [ArithmeticFunction.mertensFirstSum_succ_of_prime hp, add_sub_cancel_left]
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hlogm_ne ⊢
      field_simp [hlogm_ne]
    · simp only [hp, ite_false]
      rw [ArithmeticFunction.mertensFirstSum_succ_of_not_prime hp, sub_self, zero_div]
  rw [hstep_sum]
  have habel := sum_abel_Icc_18_le n hn
  have hn2 : 2 ≤ n := by omega
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hSn_div : ArithmeticFunction.mertensFirstSum n / Real.log (n : ℝ) ≤ 1 :=
    (div_le_one hlogn_pos).mpr (ArithmeticFunction.mertensFirstSum_le_log hn2)
  linarith

private lemma log_lower_of_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b + (1 - b / a) ≤ Real.log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  linarith

private lemma log_upper_of_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b + (a / b - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

private lemma primes_le_17_eq :
    (Finset.Icc 1 17).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17} := by
  decide

private lemma mertensFirstSum_17_eq :
    ArithmeticFunction.mertensFirstSum 17 =
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
        Real.log 11 / 11 + Real.log 13 / 13 + Real.log 17 / 17 := by
  rw [ArithmeticFunction.mertensFirstSum_def, primes_le_17_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num
  ring

private lemma prod_le_17_eq :
    ∏ p ∈ (Finset.Icc 1 17).filter Nat.Prime, (1 - 1 / (p : ℝ)) = 3072 / 17017 := by
  rw [primes_le_17_eq]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num

private lemma const_17_le_log_three :
    -Real.log (3072 / 17017 : ℝ) + 1 - ArithmeticFunction.mertensFirstSum 17 / Real.log 18 -
      Real.log (Real.log 18) + 1 / 17 ≤ Real.log 3 := by
  have hl2_lo : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hl3_lo : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hl3_hi : Real.log 3 < (1098612289 / 1000000000 : ℝ) := by
    linarith [Real.log_three_lt_d9]
  have hl5_lo : (3 * Real.log 2 + Real.log 3 + 1 / 25) / 2 ≤ Real.log 5 := by
    have h25 := log_lower_of_div (a := (25 : ℝ)) (b := (24 : ℝ)) (by norm_num) (by norm_num)
    have hlog25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog24 : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
      rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    linarith
  have hl7_lo : (4 * Real.log 2 + Real.log 3 + 1 / 49) / 2 ≤ Real.log 7 := by
    have h49 := log_lower_of_div (a := (49 : ℝ)) (b := (48 : ℝ)) (by norm_num) (by norm_num)
    have hlog49 : Real.log (49 : ℝ) = 2 * Real.log 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
      rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    linarith
  have hl11_lo : 5 * Real.log 2 - Real.log 3 + 1 / 33 ≤ Real.log 11 := by
    have h11 := log_lower_of_div (a := (11 : ℝ)) (b := (32 / 3 : ℝ)) (by norm_num) (by norm_num)
    have hlog323 : Real.log (32 / 3 : ℝ) = 5 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
        Real.log_pow]; norm_num
    linarith
  have hl13_lo : 2 * Real.log 2 + Real.log 3 + 1 / 13 ≤ Real.log 13 := by
    have h13 := log_lower_of_div (a := (13 : ℝ)) (b := (12 : ℝ)) (by norm_num) (by norm_num)
    have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    linarith
  have hl17_lo : 4 * Real.log 2 + 1 / 17 ≤ Real.log 17 := by
    have h17 := log_lower_of_div (a := (17 : ℝ)) (b := (16 : ℝ)) (by norm_num) (by norm_num)
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hl18_eq : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have hl18_lo : (28903 / 10000 : ℝ) < Real.log 18 := by linarith
  have hl18_hi : Real.log 18 < (28904 / 10000 : ℝ) := by linarith
  have hlogP_hi : -Real.log (3072 / 17017 : ℝ) ≤ 4 * Real.log 2 - Real.log 3 + 633 / 16384 := by
    have hinv : -Real.log (3072 / 17017 : ℝ) = Real.log (17017 / 3072 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    have hup := log_upper_of_div (a := (17017 / 3072 : ℝ)) (b := (16 / 3 : ℝ))
      (by norm_num) (by norm_num)
    have hlog163 : Real.log (16 / 3 : ℝ) = 4 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
        Real.log_pow]; norm_num
    linarith
  have hll18_lo : Real.log 3 + (1 - 3 / (28903 / 10000 : ℝ)) ≤ Real.log (Real.log 18) := by
    have h := log_lower_of_div (a := Real.log 18) (b := (3 : ℝ)) (by linarith) (by norm_num)
    have hdiv : 3 / Real.log 18 ≤ 3 / (28903 / 10000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl18_lo.le
    linarith
  have hS17_lo : (189 / 100 : ℝ) ≤ ArithmeticFunction.mertensFirstSum 17 := by
    rw [mertensFirstSum_17_eq]
    linarith
  have hS17_div : (189 / 100 : ℝ) / (28904 / 10000 : ℝ) ≤
      ArithmeticFunction.mertensFirstSum 17 / Real.log 18 := by
    have h1 : (189 / 100 : ℝ) / Real.log 18 ≤
        ArithmeticFunction.mertensFirstSum 17 / Real.log 18 :=
      div_le_div_of_nonneg_right hS17_lo (by linarith)
    have h2 : (189 / 100 : ℝ) / (28904 / 10000 : ℝ) ≤ (189 / 100 : ℝ) / Real.log 18 :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hl18_hi.le
    linarith
  linarith

private lemma mertens_third_ge_18 (n : ℕ) (hn : 18 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  rw [filter_range_succ_eq_Icc]
  have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
      (Finset.Icc 1 17).filter Nat.Prime ∪ (Finset.Icc 18 n).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h17 : p ≤ 17
      · exact Or.inl ⟨⟨h1, h17⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 17).filter Nat.Prime) ((Finset.Icc 18 n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  set P := ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hP_pos : 0 < P :=
    prod_one_sub_inv_pos _ fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hP_eq : P = (3072 / 17017 : ℝ) *
      ∏ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    dsimp only [P]
    rw [hsplit, Finset.prod_union hdisj, prod_le_17_eq]
  have htail_pos : 0 < ∏ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
    prod_one_sub_inv_pos _ fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hneg_log_P :
      -Real.log P = -Real.log (3072 / 17017 : ℝ) +
        ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (-Real.log (1 - 1 / (p : ℝ))) := by
    rw [hP_eq, Real.log_mul (by norm_num) htail_pos.ne', Real.log_prod]
    · rw [Finset.sum_neg_distrib]; ring
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  have hsum_bound :
      ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (-Real.log (1 - 1 / (p : ℝ))) ≤
        (∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 / (p : ℝ))) +
          ∑ p ∈ (Finset.Icc 18 n).filter Nat.Prime, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ neg_log_one_sub_inv_le (Finset.mem_filter.mp hp).2.two_le
  have hinv_b := sum_primes_Icc_18_inv_le n hn
  have htail_b := sum_tail_inv_le n hn
  have hc_b := const_17_le_log_three
  have hlog_ineq : -Real.log P ≤ Real.log (3 * Real.log (n : ℝ)) := by
    rw [Real.log_mul (by norm_num) hlogn_pos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_neg, Real.exp_log hP_pos, Real.exp_log (by positivity)] at hexp
  have hinv_le : (3 * Real.log (n : ℝ))⁻¹ ≤ P :=
    (inv_le_comm₀ (by positivity) hP_pos).mpr hexp
  simpa only [one_div] using hinv_le

/-- Verbatim statement of `Erdos1141.erdos_1141.variants.mertens_third` from
`FormalConjectures/ErdosProblems/1141.lean` (unlinked `sorry`). -/
theorem erdos_1141.variants.mertens_third (n : ℕ) (hn : 3 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  by_cases h18 : 18 ≤ n
  · exact mertens_third_ge_18 n h18
  · have hl3 : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by
      linarith [Real.log_three_gt_d9]
    have hl2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlog_ge : ∀ m : ℕ, 3 ≤ m → (109 / 100 : ℝ) ≤ Real.log (m : ℝ) := fun m hm ↦
      le_trans (by linarith) (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hm))
    have hcase : ∀ m ∈ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ),
        n = m →
        1 / (3 * Real.log n) ≤
          ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      intro m hm hnm
      subst hnm
      have hlog5 : (158 / 100 : ℝ) ≤ Real.log (5 : ℝ) := by
        have h := log_lower_of_div (a := (5 : ℝ)) (b := (4 : ℝ)) (by norm_num) (by norm_num)
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hlog7 : (19 / 10 : ℝ) ≤ Real.log (7 : ℝ) := by
        have h := log_lower_of_div (a := (7 : ℝ)) (b := (6 : ℝ)) (by norm_num) (by norm_num)
        have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith
      have hlog11 : (23 / 10 : ℝ) ≤ Real.log (11 : ℝ) := by
        have h := log_lower_of_div (a := (11 : ℝ)) (b := (9 : ℝ)) (by norm_num) (by norm_num)
        have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hlog13 : (25 / 10 : ℝ) ≤ Real.log (13 : ℝ) := by
        have h := log_lower_of_div (a := (13 : ℝ)) (b := (12 : ℝ)) (by norm_num) (by norm_num)
        have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
          rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; norm_num
        linarith
      have hlog17 : (28 / 10 : ℝ) ≤ Real.log (17 : ℝ) := by
        have h := log_lower_of_div (a := (17 : ℝ)) (b := (16 : ℝ)) (by norm_num) (by norm_num)
        have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        linarith
      fin_cases hm <;> push_cast
      · rw [show (Finset.range 4).filter Nat.Prime = {2, 3} by decide]
        simp only [Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
          Nat.reduceEqDiff, not_false_eq_true]
        rw [div_le_iff₀ (by positivity)]; norm_num; linarith
      · rw [show (Finset.range 5).filter Nat.Prime = {2, 3} by decide]
        simp only [Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
          Nat.reduceEqDiff, not_false_eq_true]
        have h4 : (109 / 100 : ℝ) ≤ Real.log (4 : ℝ) := by simpa using hlog_ge 4 (by omega)
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 6).filter Nat.Prime = {2, 3, 5} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 7).filter Nat.Prime = {2, 3, 5} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h6 : (158 / 100 : ℝ) ≤ Real.log (6 : ℝ) :=
          le_trans hlog5 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 8).filter Nat.Prime = {2, 3, 5, 7} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 9).filter Nat.Prime = {2, 3, 5, 7} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h8 : (19 / 10 : ℝ) ≤ Real.log (8 : ℝ) :=
          le_trans hlog7 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 10).filter Nat.Prime = {2, 3, 5, 7} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h9 : (19 / 10 : ℝ) ≤ Real.log (9 : ℝ) :=
          le_trans hlog7 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 11).filter Nat.Prime = {2, 3, 5, 7} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h10 : (19 / 10 : ℝ) ≤ Real.log (10 : ℝ) :=
          le_trans hlog7 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 12).filter Nat.Prime = {2, 3, 5, 7, 11} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 13).filter Nat.Prime = {2, 3, 5, 7, 11} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h12 : (23 / 10 : ℝ) ≤ Real.log (12 : ℝ) :=
          le_trans hlog11 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 14).filter Nat.Prime = {2, 3, 5, 7, 11, 13} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 15).filter Nat.Prime = {2, 3, 5, 7, 11, 13} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h14 : (25 / 10 : ℝ) ≤ Real.log (14 : ℝ) :=
          le_trans hlog13 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 16).filter Nat.Prime = {2, 3, 5, 7, 11, 13} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h15 : (25 / 10 : ℝ) ≤ Real.log (15 : ℝ) :=
          le_trans hlog13 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 17).filter Nat.Prime = {2, 3, 5, 7, 11, 13} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        have h16 : (25 / 10 : ℝ) ≤ Real.log (16 : ℝ) :=
          le_trans hlog13 (Real.log_le_log (by norm_num) (by norm_num))
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
      · rw [show (Finset.range 18).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17} by decide]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    refine hcase n ?_ rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end Erdos1141

#print axioms Erdos1141.erdos_1141.variants.mertens_third
