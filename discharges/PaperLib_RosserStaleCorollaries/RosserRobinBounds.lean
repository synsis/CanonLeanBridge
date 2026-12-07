module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FinitePrimeCert
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RobinElementaryBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPrimeStep
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rosser–Schoenfeld $n$-th Prime Upper Bound and Robin's Distinct Prime Factor Bound

This module proves the explicit $n$-th prime upper bound of Rosser–Schoenfeld (1962, 1975),
Robin (1983), and Dusart (1999) and Robin's (1983) five-decimal upper bound on the distinct prime
factor counting function $\omega(n)$ unconditionally under standard Lean axioms on top of
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin`:

1. **Base-case witnesses and hypothesis-sharpness counterexamples** (under standard Lean axioms)
   (`Nat.nth_prime_six_lt_seven_mul_log_add_log_log`,
   `Nat.nth_prime_seven_lt_eight_mul_log_add_log_log`,
   `Nat.exists_lt_six_not_nth_prime_upper_bound`, `Nat.cardDistinctFactors_le_robin_of_eq_one`,
   `Nat.cardDistinctFactors_thirty_le_robin`, `Nat.not_robin_bound_two`,
   `Nat.not_forall_two_le_robin_bound`): unconditional checks at $n = 7, 8$, prime powers $n \ge 3$
   with $\omega(n) = 1$, and $n = 30$, together with threshold failures at $n = 5$ (below $n \ge 6$)
   and $n = 2$ (below $n \ge 3$).
2. **Main bounds** (under standard Lean axioms): `Nat.rosserSchoenfeldNthPrimeUpperBound` and
   `Nat.robinPrimeFactorUpperBound`.
3. **Unconditional standard corollaries**: direct one-indexed and zero-indexed prime and
   prime-logarithm upper bounds, parameterized Robin monotonicity from $\frac{138402}{100000}$,
   the logarithmic bound $\omega(b) < \log b$ for $6 \le \omega(b)$, and the combined
   $p_{\omega(b) - 1} \le \frac{157681}{100000} \log b$ bound.

## Main declarations

- `Nat.nth_prime_six_lt_seven_mul_log_add_log_log`,
  `Nat.nth_prime_seven_lt_eight_mul_log_add_log_log`,
  `Nat.exists_lt_six_not_nth_prime_upper_bound`,
  `Nat.cardDistinctFactors_le_robin_of_eq_one`, `Nat.cardDistinctFactors_thirty_le_robin`,
  `Nat.not_robin_bound_two`, `Nat.not_forall_two_le_robin_bound`
- `Nat.rosserSchoenfeldNthPrimeUpperBound`, `Nat.robinPrimeFactorUpperBound`
- `Nat.nth_prime_sub_one_le_mul_log_add_log_log`, `Nat.nth_prime_le_mul_log_add_log_log`,
  `Nat.log_nth_prime_sub_one_le`, `Nat.log_nth_prime_le`, `Nat.hasRobinPrimeFactorBound_of_le`,
  `Nat.cardDistinctFactors_le_robin`, `Nat.cardDistinctFactors_lt_log_of_six_le`,
  `Nat.cardDistinctFactors_le_log_of_six_le`, `Nat.nth_prime_cardDistinctFactors_sub_one_le`,
  `Nat.nth_prime_cardDistinctFactors_sub_one_le_mul_log`
-/

@[expose] public section

namespace Nat

section BaseCasesAndSharpness

private lemma log_gt_of_div_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - (b / a - 1) ≤ Real.log a := by
  have hlog_div : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog_div
  linarith

/-- Base case (under standard Lean axioms) of the Rosser–Schoenfeld $n$-th prime upper bound at $n =
7$:
$p_{7 - 1} = 17 < 7(\log 7 + \log \log 7)$. -/
theorem nth_prime_six_lt_seven_mul_log_add_log_log :
    (Nat.nth Nat.Prime (7 - 1) : ℝ) < 7 * (Real.log 7 + Real.log (Real.log 7)) := by
  have hp6 : Nat.nth Nat.Prime 6 = 17 := by
    have hp17 : Nat.Prime 17 := by decide
    have hc17 : Nat.count Nat.Prime 17 = 6 := by decide
    exact hc17 ▸ Nat.nth_count hp17
  have hp6_real : (Nat.nth Nat.Prime (7 - 1) : ℝ) = 17 := by
    norm_num [hp6]
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog7_gt : 193 / 100 < Real.log (7 : ℝ) := by
    have h1 := log_gt_of_div_bound (a := (7 : ℝ)) (b := 8) (by norm_num) (by norm_num)
    linarith [hlog8, Real.log_two_gt_d9]
  have hlog193_gt : 65 / 100 < Real.log (193 / 100 : ℝ) := by
    have h1 := log_gt_of_div_bound (a := (193 / 100 : ℝ)) (b := 2) (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have hll7_gt : 65 / 100 < Real.log (Real.log (7 : ℝ)) :=
    hlog193_gt.trans (Real.log_lt_log (by norm_num) hlog7_gt)
  linarith

/-- Base case (under standard Lean axioms) of the Rosser–Schoenfeld $n$-th prime upper bound at $n =
8$:
$p_{8 - 1} = 19 < 8(\log 8 + \log \log 8)$. -/
theorem nth_prime_seven_lt_eight_mul_log_add_log_log :
    (Nat.nth Nat.Prime (8 - 1) : ℝ) < 8 * (Real.log 8 + Real.log (Real.log 8)) := by
  have hp7 : Nat.nth Nat.Prime 7 = 19 := by
    have hp19 : Nat.Prime 19 := by decide
    have hc19 : Nat.count Nat.Prime 19 = 7 := by decide
    exact hc19 ▸ Nat.nth_count hp19
  have hp7_real : (Nat.nth Nat.Prime (8 - 1) : ℝ) = 19 := by
    norm_num [hp7]
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog8_gt : 2 < Real.log (8 : ℝ) := by
    linarith [hlog8, Real.log_two_gt_d9]
  have hll8_gt : 69 / 100 < Real.log (Real.log (8 : ℝ)) := by
    have hlt : Real.log (2 : ℝ) < Real.log (Real.log (8 : ℝ)) :=
      Real.log_lt_log (by norm_num) hlog8_gt
    linarith [Real.log_two_gt_d9]
  linarith

/-- Under standard Lean axioms, threshold-sharpness counterexample for
`Nat.RosserSchoenfeldNthPrimeUpperBound`:
there exists $1 \le n < 6$ (namely $n = 5$) where $p_{n - 1} \le n(\log n + \log \log n)$ fails. -/
theorem exists_lt_six_not_nth_prime_upper_bound :
    ∃ n : ℕ, 1 ≤ n ∧ n < 6 ∧
      ¬ (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n)) :=
  ⟨5, by decide, by decide, by simpa using five_mul_log_add_log_log_lt_nth_prime_four.not_ge⟩

/-- Under standard Lean axioms, infinite base-case family for `Nat.RobinPrimeFactorUpperBound`:
every integer $n \ge 3$
with $\omega(n) = 1$ (in particular every prime $p \ge 3$ and every prime power $p^k \ge 3$)
satisfies $\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$. -/
theorem cardDistinctFactors_le_robin_of_eq_one {n : ℕ} (hn : 3 ≤ n)
    (hw : ArithmeticFunction.cardDistinctFactors n = 1) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log n / Real.log (Real.log n) := by
  rw [hw, Nat.cast_one]
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 < Real.log (n : ℝ) := by
    have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp3.trans_le hn_real)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [le_div_iff₀ hll_pos]
  nlinarith

/-- Under standard Lean axioms, concrete base case of `Nat.RobinPrimeFactorUpperBound` at the
third primorial $n = 30$:
$\omega(30) \le \frac{138402}{100000}\frac{\log 30}{\log \log 30}$. -/
theorem cardDistinctFactors_thirty_le_robin :
    (ArithmeticFunction.cardDistinctFactors 30 : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log 30 / Real.log (Real.log 30) := by
  have hw30 : (ArithmeticFunction.cardDistinctFactors 30 : ℝ) = 3 := by
    exact_mod_cast cardDistinctFactors_thirty
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog30_gt : 339 / 100 < Real.log (30 : ℝ) := by
    have h1 := log_gt_of_div_bound (a := (30 : ℝ)) (b := 32) (by norm_num) (by norm_num)
    linarith [hlog32, Real.log_two_gt_d9]
  have hlog30_lt4 : Real.log (30 : ℝ) < 4 := by
    have hlt : Real.log (30 : ℝ) < Real.log (32 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith [hlog32, Real.log_two_lt_d9]
  have hll30_pos : 0 < Real.log (Real.log (30 : ℝ)) := Real.log_pos (by linarith)
  have hll30_lt : Real.log (Real.log (30 : ℝ)) < 139 / 100 := by
    have hlt : Real.log (Real.log (30 : ℝ)) < Real.log (4 : ℝ) :=
      Real.log_lt_log (by linarith) hlog30_lt4
    linarith [hlog4, Real.log_two_lt_d9]
  rw [hw30, le_div_iff₀ hll30_pos]
  nlinarith

/-- Under standard Lean axioms, threshold-sharpness failure of Robin's inequality at $n = 2$:
since
$0 < \log 2 < 1$, we have $\log \log 2 < 0$, so the right-hand side is strictly negative whereas
$\omega(2) = 1 > 0$. -/
theorem not_robin_bound_two :
    ¬ ((ArithmeticFunction.cardDistinctFactors 2 : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log 2 / Real.log (Real.log 2)) := by
  have hw2 : (ArithmeticFunction.cardDistinctFactors 2 : ℝ) = 1 := by
    exact_mod_cast ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log (2 : ℝ) < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hll2_neg : Real.log (Real.log (2 : ℝ)) < 0 := Real.log_neg hlog2_pos hlog2_lt
  have hrhs_neg : (138402 / 100000 : ℝ) * Real.log 2 / Real.log (Real.log 2) < 0 :=
    div_neg_of_pos_of_neg (mul_pos (by norm_num) hlog2_pos) hll2_neg
  linarith

/-- Sharpness (under standard Lean axioms) of the threshold $n \ge 3$ in
`Nat.RobinPrimeFactorUpperBound`: the bound
$\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$ does not hold for all $n \ge 2$. -/
theorem not_forall_two_le_robin_bound :
    ¬ ∀ n : ℕ, 2 ≤ n →
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
        (138402 / 100000 : ℝ) * Real.log n / Real.log (Real.log n) := by
  intro h
  exact not_robin_bound_two (by simpa using h 2 le_rfl)

end BaseCasesAndSharpness

section MainBounds

/-- **Rosser–Schoenfeld $n$-th prime upper bound** (Rosser–Schoenfeld 1962, 1975; Robin 1983;
Dusart 1999): for every natural number $n \ge 6$, the one-indexed $n$-th prime satisfies
$p_{n - 1} \le n(\log n + \log \log n)$. -/
theorem rosserSchoenfeldNthPrimeUpperBound : RosserSchoenfeldNthPrimeUpperBound :=
  rosserSchoenfeldNthPrimeUpperBound_iff.mpr fun n hn ↦ by
    by_cases hle : n ≤ 20000
    · exact Nat.ExplicitPrimeAbundancy.rosserSchoenfeld_le_20000 hn hle
    · exact Nat.ExplicitPrimeAbundancy.rosserSchoenfeld_gt_20000 (by omega)

/-- **Robin's distinct prime factor upper bound** (Robin 1983): for every natural number $n \ge 3$,
the number of distinct prime divisors satisfies
$\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$. -/
theorem robinPrimeFactorUpperBound : RobinPrimeFactorUpperBound :=
  robinPrimeFactorUpperBound_elementary

end MainBounds

section Corollaries

/-- Unconditional one-indexed Rosser–Schoenfeld $n$-th prime upper bound: for every $n \ge 6$,
$p_{n - 1} \le n(\log n + \log \log n)$. -/
theorem nth_prime_sub_one_le_mul_log_add_log_log {n : ℕ} (hn : 6 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n)) :=
  nth_prime_sub_one_le_of_rosserSchoenfeldUpper rosserSchoenfeldNthPrimeUpperBound hn

/-- Unconditional zero-indexed Rosser–Schoenfeld $k$-th prime upper bound: for every $k \ge 5$,
$p_k \le (k + 1)\bigl(\log(k + 1) + \log \log(k + 1)\bigr)$. -/
theorem nth_prime_le_mul_log_add_log_log {k : ℕ} (hk : 5 ≤ k) :
    (Nat.nth Nat.Prime k : ℝ) ≤
      (k + 1 : ℝ) * (Real.log (k + 1 : ℝ) + Real.log (Real.log (k + 1 : ℝ))) :=
  nth_prime_le_of_rosserSchoenfeldUpper rosserSchoenfeldNthPrimeUpperBound hk

/-- Unconditional one-indexed prime logarithm upper bound: for every $n \ge 6$,
$\log p_{n - 1} \le \log n + \log(\log n + \log \log n)$. -/
theorem log_nth_prime_sub_one_le {n : ℕ} (hn : 6 ≤ n) :
    Real.log (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      Real.log n + Real.log (Real.log n + Real.log (Real.log n)) :=
  log_nth_prime_sub_one_le_of_rosserSchoenfeldUpper rosserSchoenfeldNthPrimeUpperBound hn

/-- Unconditional zero-indexed prime logarithm upper bound: for every $k \ge 5$,
$\log p_k \le \log(k + 1) + \log\bigl(\log(k + 1) + \log \log(k + 1)\bigr)$. -/
theorem log_nth_prime_le {k : ℕ} (hk : 5 ≤ k) :
    Real.log (Nat.nth Nat.Prime k : ℝ) ≤
      Real.log (k + 1 : ℝ) +
        Real.log (Real.log (k + 1 : ℝ) + Real.log (Real.log (k + 1 : ℝ))) :=
  log_nth_prime_le_of_rosserSchoenfeldUpper rosserSchoenfeldNthPrimeUpperBound hk

/-- Parameterized Robin distinct-prime-factor upper bound for every constant
$c \ge \frac{138402}{100000}$. -/
theorem hasRobinPrimeFactorBound_of_le {c : ℝ} (hc : 138402 / 100000 ≤ c) :
    HasRobinPrimeFactorBound c :=
  (robinPrimeFactorUpperBound_iff_hasRobinPrimeFactorBound.mp robinPrimeFactorUpperBound).mono hc

/-- Unconditional Robin distinct-prime-factor upper bound: for every $n \ge 3$,
$\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$. -/
theorem cardDistinctFactors_le_robin {n : ℕ} (hn : 3 ≤ n) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log n / Real.log (Real.log n) :=
  cardDistinctFactors_le_of_robin robinPrimeFactorUpperBound hn

/-- Unconditional strict logarithmic bound on $\omega(b)$ for $6 \le \omega(b)$:
$\omega(b) < \log b$. -/
theorem cardDistinctFactors_lt_log_of_six_le {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (ArithmeticFunction.cardDistinctFactors b : ℝ) < Real.log b :=
  cardDistinctFactors_lt_log_of_robin robinPrimeFactorUpperBound hb

/-- Unconditional non-strict logarithmic bound on $\omega(b)$ for $6 \le \omega(b)$:
$\omega(b) \le \log b$. -/
theorem cardDistinctFactors_le_log_of_six_le {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (ArithmeticFunction.cardDistinctFactors b : ℝ) ≤ Real.log b :=
  cardDistinctFactors_le_log_of_robin robinPrimeFactorUpperBound hb

/-- Unconditional combined Rosser–Schoenfeld and Robin logarithmic upper bound on
$p_{\omega(b) - 1}$ for every $b \in \mathbb{N}$ with $6 \le \omega(b)$. -/
theorem nth_prime_cardDistinctFactors_sub_one_le {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (Nat.nth Nat.Prime (ArithmeticFunction.cardDistinctFactors b - 1) : ℝ) ≤
      (138402 / 100000 +
        (138402 / 100000) * Real.log (138402 / 100000) / Real.log (Real.log b)) *
        Real.log b :=
  nth_prime_cardDistinctFactors_sub_one_le_of_rosser_robin
    rosserSchoenfeldNthPrimeUpperBound robinPrimeFactorUpperBound hb

/-- Unconditional explicit rational-constant bound on $p_{\omega(b) - 1}$: for every
$b \in \mathbb{N}$ with $6 \le \omega(b)$, $p_{\omega(b) - 1} \le \frac{157681}{100000}\log b$. -/
theorem nth_prime_cardDistinctFactors_sub_one_le_mul_log {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (Nat.nth Nat.Prime (ArithmeticFunction.cardDistinctFactors b - 1) : ℝ) ≤
      (157681 / 100000 : ℝ) * Real.log b :=
  nth_prime_cardDistinctFactors_sub_one_le_mul_log_of_rosser_robin
    rosserSchoenfeldNthPrimeUpperBound robinPrimeFactorUpperBound hb

end Corollaries

end Nat
