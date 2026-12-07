module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeld

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCountingProof
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Nth

/-!
# Rosser–Schoenfeld Prime-Counting and $n$-th Prime Lower Bounds

This module proves the explicit prime-counting lower bound of Rosser and Schoenfeld (1962) and the
explicit $n$-th prime lower bound of Rosser (1939) unconditionally under standard Lean axioms on
top of the predicates `Nat.RosserSchoenfeldPrimeCountingBound` and
`Nat.RosserSchoenfeldNthPrimeBound` from
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeld`, together with:

1. **Base-case witnesses and hypothesis-sharpness counterexamples** (under standard Lean axioms):
   verified prime-counting lower bounds at $x = 59$ and $x = 100$, failure of the threshold
   $x = 59$ at $x = 58$, failure of the secondary constant $c = 2$ for
   `Nat.HasRosserSchoenfeldPrimeLowerBound`, verified $n$-th prime lower bounds at $n = 0, 1, 2$,
   and failure of the leading constant $c = 3 / 2$ for `Nat.HasRosserSchoenfeldNthPrimeLowerBound`
   at $n = 3$.
2. **Main bounds** (under standard Lean axioms): `Nat.rosserSchoenfeldPrimeCountingBound`
   ($\frac{x}{\log x}(1 + \frac{1}{2 \log x}) \le \pi(\lfloor x \rfloor_+)$ for all $x \ge 59$)
   and `Nat.rosserSchoenfeldNthPrimeBound` ($(n + 1)\log(n + 1) \le p_n$ for all
   $n \in \mathbb{N}$).
3. **Unconditional standard corollaries**: pointwise, parameterized, integer, prime-indexed,
   strict-counting, one-indexed, reciprocal, prime-square reciprocal tail, and Euler-product tail
   consequences discharging the conditional theorems of `RosserSchoenfeld.lean`.

## Main declarations

- Witnesses and sharpness counterexamples (under standard Lean axioms):
  `Nat.div_log_mul_le_primeCounting_fifty_nine`, `Nat.div_log_mul_le_primeCounting_hundred`,
  `Nat.primeCounting_fifty_eight_lt_div_log_mul`,
  `Nat.not_forall_fifty_eight_le_div_log_mul_le_primeCounting`,
  `Nat.not_hasRosserSchoenfeldPrimeLowerBound_two`, `Nat.mul_log_le_nth_prime_zero`,
  `Nat.mul_log_le_nth_prime_one`, `Nat.mul_log_le_nth_prime_two`,
  `Nat.not_hasRosserSchoenfeldNthPrimeLowerBound_three_halves`
- Main bounds:
  `Nat.rosserSchoenfeldPrimeCountingBound`, `Nat.rosserSchoenfeldNthPrimeBound`
- Unconditional corollaries:
  `Nat.div_log_mul_le_primeCounting_floor`, `Nat.hasRosserSchoenfeldPrimeLowerBound_of_le_one`,
  `Nat.div_log_mul_le_primeCounting`, `Nat.div_log_add_one_le_primeCounting`,
  `Nat.div_log_le_primeCounting'`, `Nat.mul_log_le_nth_prime`,
  `Nat.hasRosserSchoenfeldNthPrimeLowerBound_of_le_one`, `Nat.mul_log_le_nth_prime_sub_one`,
  `Nat.nth_prime_inv_le`, `Nat.nth_prime_sub_one_inv_le`,
  `Nat.primeSqTailSum_lt_primeSqLogAux`, `Nat.primeSqTailSum_lt`,
  `Nat.log_primeEulerSqTailProd_lt`, `Nat.log_primeEulerSqTailProd_le`,
  `Nat.primeEulerSqTailProd_lt_exp`
-/

@[expose] public section

namespace Nat

/-! ### 1. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

section StandardAxiomsWitnesses

/-- Base-case witness for `Nat.RosserSchoenfeldPrimeCountingBound` at the threshold $x = 59$,
where $\pi(59) = 17$. -/
theorem div_log_mul_le_primeCounting_fifty_nine :
    (59 : ℝ) / Real.log 59 * (1 + 1 / (2 * Real.log 59)) ≤ ((59 : ℕ).primeCounting : ℝ) := by
  rw [show (59 : ℕ).primeCounting = 17 by decide, Nat.cast_ofNat]
  have hlog : (4 : ℝ) < Real.log 59 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp : Real.exp 4 ≤ (68 / 25 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
    linarith [show (68 / 25 : ℝ) ^ 4 < 59 by norm_num]
  have h1 : (59 : ℝ) / Real.log 59 ≤ 59 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog.le
  have h2 : 1 + 1 / (2 * Real.log 59) ≤ 1 + 1 / (2 * 4) := by gcongr
  exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)

/-- Base-case witness for `Nat.RosserSchoenfeldPrimeCountingBound` at $x = 100$, where
$\pi(100) = 25$. -/
theorem div_log_mul_le_primeCounting_hundred :
    (100 : ℝ) / Real.log 100 * (1 + 1 / (2 * Real.log 100)) ≤ ((100 : ℕ).primeCounting : ℝ) := by
  have hpi100 : (100 : ℕ).primeCounting = 25 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      show (100 : ℕ) + 1 = 50 + 51 by norm_num, Nat.count_add]
    have h1 : Nat.count Nat.Prime 50 = 15 := by decide
    have h2 : Nat.count (fun k ↦ Nat.Prime (50 + k)) 51 = 10 := by decide
    omega
  rw [hpi100, Nat.cast_ofNat]
  have hlog : (9 / 2 : ℝ) < Real.log 100 := by
    have hexp : Real.exp 9 < (100 : ℝ) ^ 2 := by
      have hle : Real.exp 9 ≤ (68 / 25 : ℝ) ^ 9 := by
        rw [show (9 : ℝ) = (9 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 9
      linarith [show (68 / 25 : ℝ) ^ 9 < (100 : ℝ) ^ 2 by norm_num]
    have hpow : (100 : ℝ) ^ 2 = Real.exp (2 * Real.log 100) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith [Real.exp_lt_exp.mp (hpow ▸ hexp)]
  have h1 : (100 : ℝ) / Real.log 100 ≤ 100 / (9 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog.le
  have h2 : 1 + 1 / (2 * Real.log 100) ≤ 1 + 1 / (2 * (9 / 2)) := by gcongr
  exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)

/-- Threshold sharpness at $x = 58$: $\pi(58) = 16 < \frac{58}{\log 58}(1 + \frac{1}{2\log 58})$. -/
theorem primeCounting_fifty_eight_lt_div_log_mul :
    ((58 : ℕ).primeCounting : ℝ) < (58 : ℝ) / Real.log 58 * (1 + 1 / (2 * Real.log 58)) := by
  rw [show (58 : ℕ).primeCounting = 16 by decide, Nat.cast_ofNat]
  have hlog_pos : 0 < Real.log (58 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (58 : ℝ) < 4066 / 1000 := by
    have hsplit : Real.log (58 : ℝ) = 6 * Real.log 2 + Real.log (58 / 64) := by
      rw [show (58 : ℝ) = 2 ^ 6 * (58 / 64) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    have hrem : Real.log (58 / 64 : ℝ) ≤ 58 / 64 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith [Real.log_two_lt_d9]
  have h1 : (58 : ℝ) / (4066 / 1000) < 58 / Real.log 58 :=
    div_lt_div_of_pos_left (by norm_num) hlog_pos hlog_lt
  have h2 : 1 + 1 / (2 * (4066 / 1000)) < 1 + 1 / (2 * Real.log 58) := by gcongr
  exact (by norm_num : (16 : ℝ) < 58 / (4066 / 1000) * (1 + 1 / (2 * (4066 / 1000)))).trans
    (_root_.mul_lt_mul'' h1 h2 (by norm_num) (by norm_num))

/-- Threshold sharpness: the Rosser–Schoenfeld prime-counting lower bound does not extend down to
$x \ge 58$. -/
theorem not_forall_fifty_eight_le_div_log_mul_le_primeCounting :
    ¬ ∀ x : ℝ, 58 ≤ x →
      x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := by
  intro h
  have h58 := h 58 le_rfl
  rw [show ⌊(58 : ℝ)⌋₊ = 58 by norm_num] at h58
  linarith [primeCounting_fifty_eight_lt_div_log_mul]

/-- Secondary-constant sharpness: `Nat.HasRosserSchoenfeldPrimeLowerBound 2` fails at $x = 59$. -/
theorem not_hasRosserSchoenfeldPrimeLowerBound_two :
    ¬ HasRosserSchoenfeldPrimeLowerBound 2 := by
  intro h
  have h59 := h 59 le_rfl
  rw [show ⌊(59 : ℝ)⌋₊ = 59 by norm_num, show (59 : ℕ).primeCounting = 17 by decide,
    Nat.cast_ofNat] at h59
  have hlog_pos : 0 < Real.log (59 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (59 : ℝ) < 416 / 100 := by
    have hle : Real.log (59 : ℝ) ≤ 6 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by norm_num) (by norm_num : (59 : ℝ) ≤ 2 ^ 6)
    linarith [Real.log_two_lt_d9]
  have h1 : (59 : ℝ) / (416 / 100) < 59 / Real.log 59 :=
    div_lt_div_of_pos_left (by norm_num) hlog_pos hlog_lt
  have h2 : 1 + (2 : ℝ) / (2 * (416 / 100)) < 1 + 2 / (2 * Real.log 59) := by gcongr
  nlinarith

/-- Base-case witness for `Nat.RosserSchoenfeldNthPrimeBound` at $n = 0$ ($p_0 = 2$). -/
theorem mul_log_le_nth_prime_zero :
    ((0 : ℕ) + 1 : ℝ) * Real.log ((0 : ℕ) + 1 : ℝ) ≤ (Nat.nth Nat.Prime 0 : ℝ) := by
  simp

/-- Base-case witness for `Nat.RosserSchoenfeldNthPrimeBound` at $n = 1$ ($p_1 = 3$). -/
theorem mul_log_le_nth_prime_one :
    ((1 : ℕ) + 1 : ℝ) * Real.log ((1 : ℕ) + 1 : ℝ) ≤ (Nat.nth Nat.Prime 1 : ℝ) := by
  rw [Nat.nth_prime_one_eq_three]
  norm_num
  linarith [Real.log_two_lt_d9]

/-- Base-case witness for `Nat.RosserSchoenfeldNthPrimeBound` at $n = 2$ ($p_2 = 5$). -/
theorem mul_log_le_nth_prime_two :
    ((2 : ℕ) + 1 : ℝ) * Real.log ((2 : ℕ) + 1 : ℝ) ≤ (Nat.nth Nat.Prime 2 : ℝ) := by
  rw [Nat.nth_prime_two_eq_five]
  norm_num
  have hlog3 : Real.log (3 : ℝ) ≤ 2 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
  linarith [Real.log_two_lt_d9]

/-- Leading-constant sharpness: `Nat.HasRosserSchoenfeldNthPrimeLowerBound (3 / 2)` fails at
$n = 3$ ($p_3 = 7$). -/
theorem not_hasRosserSchoenfeldNthPrimeLowerBound_three_halves :
    ¬ HasRosserSchoenfeldNthPrimeLowerBound (3 / 2) := by
  intro h
  have h3 := h 3
  rw [Nat.nth_prime_three_eq_seven] at h3
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  norm_num at h3
  rw [hlog4] at h3
  linarith [Real.log_two_gt_d9]

end StandardAxiomsWitnesses

/-! ### 2. Main bounds (Rosser 1939; Rosser–Schoenfeld 1962) -/

section Pillars

/-- **Rosser–Schoenfeld Explicit Prime-Counting Lower Bound** (Rosser–Schoenfeld 1962,
Theorem 1): for every real number $x \ge 59$,
$\frac{x}{\log x}\bigl(1 + \frac{1}{2 \log x}\bigr) \le \pi(\lfloor x \rfloor_+)$. -/
theorem rosserSchoenfeldPrimeCountingBound : RosserSchoenfeldPrimeCountingBound :=
  ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved

/-- **Rosser Explicit $n$-th Prime Lower Bound** (Rosser 1939, Theorem 1; Rosser–Schoenfeld 1962,
Theorem 3): for every natural number $n \in \mathbb{N}$, $(n + 1)\log(n + 1) \le p_n$. -/
theorem rosserSchoenfeldNthPrimeBound : RosserSchoenfeldNthPrimeBound :=
  rosserSchoenfeldNthPrimeBound_iff.mpr rosser_nth_prime_lower_bound

end Pillars

/-! ### 3. Unconditional standard corollaries -/

section Corollaries

/-- Unconditional Rosser–Schoenfeld prime-counting lower bound: for all $x \ge 59$,
$\frac{x}{\log x}\bigl(1 + \frac{1}{2 \log x}\bigr) \le \pi(\lfloor x \rfloor_+)$. -/
theorem div_log_mul_le_primeCounting_floor {x : ℝ} (hx : 59 ≤ x) :
    x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) :=
  div_log_mul_le_primeCounting_floor_of_rosserSchoenfeld rosserSchoenfeldPrimeCountingBound x hx

/-- Unconditional parameterized Rosser–Schoenfeld prime-counting lower bound for every
$c \le 1$. -/
theorem hasRosserSchoenfeldPrimeLowerBound_of_le_one {c : ℝ} (hc : c ≤ 1) :
    HasRosserSchoenfeldPrimeLowerBound c :=
  hasRosserSchoenfeldPrimeLowerBound_of_rosserSchoenfeld rosserSchoenfeldPrimeCountingBound hc

/-- Unconditional integer Rosser–Schoenfeld prime-counting lower bound for all $m \ge 59$. -/
theorem div_log_mul_le_primeCounting {m : ℕ} (hm : 59 ≤ m) :
    (m : ℝ) / Real.log (m : ℝ) * (1 + 1 / (2 * Real.log (m : ℝ))) ≤ (m.primeCounting : ℝ) :=
  div_log_mul_le_primeCounting_of_rosserSchoenfeld rosserSchoenfeldPrimeCountingBound hm

/-- Unconditional prime-counting lower bound $\frac{p}{\log p} + 1 \le \pi(p)$ for every prime
$p \ge 19$. -/
theorem div_log_add_one_le_primeCounting {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (p : ℝ) / Real.log (p : ℝ) + 1 ≤ (p.primeCounting : ℝ) :=
  div_log_add_one_le_primeCounting_of_rosserSchoenfeld rosserSchoenfeldPrimeCountingBound hp hp19

/-- Unconditional strict prime-counting lower bound $\frac{p}{\log p} \le \pi'(p)$ for every prime
$p \ge 19$. -/
theorem div_log_le_primeCounting' {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (p : ℝ) / Real.log (p : ℝ) ≤ (p.primeCounting' : ℝ) :=
  div_log_le_primeCounting'_of_rosserSchoenfeld rosserSchoenfeldPrimeCountingBound hp hp19

/-- Unconditional zero-indexed $n$-th prime lower bound $(n + 1)\log(n + 1) \le p_n$. -/
theorem mul_log_le_nth_prime (n : ℕ) :
    (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) :=
  mul_log_le_nth_prime_of_rosserSchoenfeld rosserSchoenfeldNthPrimeBound n

/-- Unconditional parameterized Rosser–Schoenfeld $n$-th prime lower bound for every $c \le 1$. -/
theorem hasRosserSchoenfeldNthPrimeLowerBound_of_le_one {c : ℝ} (hc : c ≤ 1) :
    HasRosserSchoenfeldNthPrimeLowerBound c :=
  hasRosserSchoenfeldNthPrimeLowerBound_of_rosserSchoenfeld rosserSchoenfeldNthPrimeBound hc

/-- Unconditional one-indexed prime lower bound $k \log k \le p_{k - 1}$ for all $k \ge 1$. -/
theorem mul_log_le_nth_prime_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) ≤ (Nat.nth Nat.Prime (k - 1) : ℝ) :=
  mul_log_le_nth_prime_sub_one_of_rosserSchoenfeld rosserSchoenfeldNthPrimeBound hk

/-- Unconditional zero-indexed prime reciprocal upper bound for all $n \ge 1$. -/
theorem nth_prime_inv_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ)⁻¹ ≤ ((n + 1 : ℝ) * Real.log (n + 1 : ℝ))⁻¹ :=
  nth_prime_inv_le_of_rosserSchoenfeld rosserSchoenfeldNthPrimeBound hn

/-- Unconditional one-indexed prime reciprocal upper bound for all $k \ge 2$. -/
theorem nth_prime_sub_one_inv_le {k : ℕ} (hk : 2 ≤ k) :
    (Nat.nth Nat.Prime (k - 1) : ℝ)⁻¹ ≤ ((k : ℝ) * Real.log (k : ℝ))⁻¹ :=
  nth_prime_sub_one_inv_le_of_rosserSchoenfeld rosserSchoenfeldNthPrimeBound hk

/-- Unconditional index-form prime-square reciprocal tail bound $M(q) < B(\pi'(q))$ for all
$q \ge 7$. -/
theorem primeSqTailSum_lt_primeSqLogAux {q : ℕ} (hq : 7 ≤ q) :
    primeSqTailSum q < primeSqLogAux (q.primeCounting' : ℝ) :=
  primeSqTailSum_lt_primeSqLogAux_of_rosserSchoenfeld rosserSchoenfeldNthPrimeBound hq

/-- Unconditional explicit prime-square reciprocal tail upper bound for every prime $q \ge 3$:
$M(q) < \frac{1}{q \log q}\bigl(1 + \frac{2 \log\log q}{\log q}\bigr)$. -/
theorem primeSqTailSum_lt {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    primeSqTailSum q < 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) :=
  primeSqTailSum_lt_of_rosserSchoenfeld
    rosserSchoenfeldPrimeCountingBound rosserSchoenfeldNthPrimeBound hq hq3

/-- Unconditional strict upper bound on $\log E(q)$ for every prime $q \ge 3$. -/
theorem log_primeEulerSqTailProd_lt {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Real.log (primeEulerSqTailProd q) < 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) + 4 / (q : ℝ) ^ 3 :=
  log_primeEulerSqTailProd_lt_of_rosserSchoenfeld
    rosserSchoenfeldPrimeCountingBound rosserSchoenfeldNthPrimeBound hq hq3

/-- Unconditional non-strict upper bound on $\log E(q)$ for every prime $q \ge 3$. -/
theorem log_primeEulerSqTailProd_le {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Real.log (primeEulerSqTailProd q) ≤ 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) + 4 / (q : ℝ) ^ 3 :=
  log_primeEulerSqTailProd_le_of_rosserSchoenfeld
    rosserSchoenfeldPrimeCountingBound rosserSchoenfeldNthPrimeBound hq hq3

/-- Unconditional exponential upper bound on the prime-square Euler product tail $E(q)$ for every
prime $q \ge 3$. -/
theorem primeEulerSqTailProd_lt_exp {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    primeEulerSqTailProd q < Real.exp (1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) + 4 / (q : ℝ) ^ 3) :=
  (Real.log_lt_iff_lt_exp (primeEulerSqTailProd_pos q)).mp (log_primeEulerSqTailProd_lt hq hq3)

end Corollaries

end Nat
