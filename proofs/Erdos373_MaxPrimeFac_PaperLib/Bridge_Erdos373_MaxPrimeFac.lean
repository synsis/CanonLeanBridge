import Mathlib
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes

/-!
# Bridge: Erdős Problem 373 (`erdos_373.variants.of_lower_bound` & `erdos_373.variants.of_limit`) via `PaperLib`

Proves two unlinked `research solved` theorems from `FormalConjectures/ErdosProblems/373.lean`:
1. `Erdos373.erdos_373.variants.of_lower_bound`:
   if `4 * log n < (n * (n - 1)).maxPrimeFac` eventually, then `S.Finite`.
2. `Erdos373.erdos_373.variants.of_limit`:
   if `(n * (n + 1)).maxPrimeFac / log n → ∞`, then `S.Finite`.

Proof architecture:
- Uses the clean `PaperLib` theorem `Nat.exists_prime_gt_and_le_add_rpow` (Heath-Brown/Huxley
  short-interval primes for `θ = 2 / 3 > 7 / 12`) to bound the prime-free gap `d = n - a₁ ≤ n^(2/3)`.
- Uses `multiplicity_factorial` (Legendre's formula) for `p = 2` to relate
  `v₂(n!) - v₂(a₁!) ≤ d + log n / log 2` and `log(m!) ≤ (11 / 10) * v₂(m!) * log a₂` for
  all `2 ≤ m ≤ a₂`.
- A two-step bootstrap first bounds `d ≤ 20 * log n`, hence `a₂ ≤ 25 * log n`, and then sharpens
  to `d ≤ (5 / 2) * log (log n)`.
- Meanwhile `p = (n * (n - 1)).maxPrimeFac > 4 * log n` divides `n! / a₁! = a₂! ⋯ aₖ!`, forcing
  `a₂ ≥ p > 4 * log n`, whence `log(a₂!) ≥ a₂ * (log a₂ - 1) > 4 * log n * log (log n)`,
  contradicting `log(a₂!) ≤ d * log n ≤ (5 / 2) * log n * log (log n)`.

Axioms: strictly `[propext, Classical.choice, Quot.sound]`.
-/

open scoped Nat

namespace Erdos373

/-- Verbatim from `FormalConjectures/ErdosProblems/373.lean`. -/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/-! ### Elementary factorial and 2-adic valuation bounds -/

private lemma log_factorial_le (m : ℕ) :
    Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hle : m ! ≤ m ^ m := Nat.factorial_le_pow m
  have hpos : (0 : ℝ) < (m ! : ℝ) := by positivity
  calc
    Real.log (m ! : ℝ) ≤ Real.log ((m : ℝ) ^ m) := by
      apply Real.log_le_log hpos
      exact_mod_cast hle
    _ = (m : ℝ) * Real.log (m : ℝ) := Real.log_pow _ _

private lemma mul_log_sub_one_le_log_factorial {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ Real.log (m ! : ℝ) := by
  have hterm : (m : ℝ) ^ m / (m ! : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle : (m : ℝ) ^ m / (m ! : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (m : ℝ) ^ i / (i ! : ℝ))
        (fun i _ ↦ by positivity) hmem
    exact hle.trans hsum
  have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos_f : (0 : ℝ) < (m ! : ℝ) := by positivity
  have hpow_le : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m ! : ℝ) :=
    (div_le_iff₀ hpos_f).mp hterm
  have hlog : Real.log ((m : ℝ) ^ m) ≤ Real.log (Real.exp (m : ℝ) * (m ! : ℝ)) :=
    Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hpos_f.ne', Real.log_exp] at hlog
  linarith

private lemma geom_half_sum (k : ℕ) :
    ∑ i ∈ Finset.Ico 1 (k + 1), ((1 : ℝ) / 2) ^ i = 1 - ((1 : ℝ) / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
      ring

private lemma v2_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity 2 (a * b) = multiplicity 2 a + multiplicity 2 b := by
  have hf_a : FiniteMultiplicity 2 a :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero ha⟩
  have hf_b : FiniteMultiplicity 2 b :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hb⟩
  have hf_ab : FiniteMultiplicity 2 (a * b) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)⟩
  have h := emultiplicity_mul (p := (2 : ℕ)) (a := a) (b := b) Nat.prime_two.prime
  rw [hf_ab.emultiplicity_eq_multiplicity, hf_a.emultiplicity_eq_multiplicity,
    hf_b.emultiplicity_eq_multiplicity] at h
  exact_mod_cast h

private lemma v2_factorial_sub_le {a d : ℕ} (hn : 1 ≤ a + d) :
    ((multiplicity 2 ((a + d) !) : ℝ) - (multiplicity 2 (a !) : ℝ)) ≤
      (d : ℝ) + Real.log ((a + d : ℕ) : ℝ) / Real.log 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n : ℕ := a + d
  set k : ℕ := Nat.log 2 n
  have hlt_n : Nat.log 2 n < k + 1 := Nat.lt_succ_self k
  have hlt_a : Nat.log 2 a < k + 1 :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right a d)) hlt_n
  rw [multiplicity_factorial hlt_n, multiplicity_factorial hlt_a]
  have hstep : ∀ i ∈ Finset.Ico 1 (k + 1),
      ((n / 2 ^ i : ℕ) : ℝ) - ((a / 2 ^ i : ℕ) : ℝ) ≤ (d : ℝ) * ((1 : ℝ) / 2) ^ i + 1 := by
    intro i _
    have hnat : n / 2 ^ i ≤ a / 2 ^ i + d / 2 ^ i + 1 := by
      have hpos : 0 < 2 ^ i := by positivity
      have h1 := Nat.div_add_mod a (2 ^ i)
      have h2 := Nat.div_add_mod d (2 ^ i)
      have h3 := Nat.mod_lt a hpos
      have h4 := Nat.mod_lt d hpos
      have hsum : a + d < 2 ^ i * (a / 2 ^ i + d / 2 ^ i + 2) := by nlinarith
      have hdiv : n / 2 ^ i < a / 2 ^ i + d / 2 ^ i + 2 :=
        Nat.div_lt_of_lt_mul (show n < _ from hsum)
      omega
    have hreal : ((n / 2 ^ i : ℕ) : ℝ) ≤
        ((a / 2 ^ i : ℕ) : ℝ) + ((d / 2 ^ i : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    have hdiv_le : ((d / 2 ^ i : ℕ) : ℝ) ≤ (d : ℝ) * ((1 : ℝ) / 2) ^ i := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact_mod_cast Nat.cast_div_le (m := d) (n := 2 ^ i) (α := ℝ)
    linarith
  have hdiff :
      ((∑ i ∈ Finset.Ico 1 (k + 1), n / 2 ^ i : ℕ) : ℝ) -
        ((∑ i ∈ Finset.Ico 1 (k + 1), a / 2 ^ i : ℕ) : ℝ) =
      ∑ i ∈ Finset.Ico 1 (k + 1), (((n / 2 ^ i : ℕ) : ℝ) - ((a / 2 ^ i : ℕ) : ℝ)) := by
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [hdiff]
  have hsum_le :
      ∑ i ∈ Finset.Ico 1 (k + 1), (((n / 2 ^ i : ℕ) : ℝ) - ((a / 2 ^ i : ℕ) : ℝ)) ≤
        ∑ i ∈ Finset.Ico 1 (k + 1), ((d : ℝ) * ((1 : ℝ) / 2) ^ i + 1) :=
    Finset.sum_le_sum hstep
  have hrhs :
      ∑ i ∈ Finset.Ico 1 (k + 1), ((d : ℝ) * ((1 : ℝ) / 2) ^ i + 1) =
        (d : ℝ) * (1 - ((1 : ℝ) / 2) ^ k) + (k : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, geom_half_sum, Finset.sum_const,
      Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hk_le : (k : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hpow : (2 : ℕ) ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  have hnonneg : (0 : ℝ) ≤ (d : ℝ) * ((1 : ℝ) / 2) ^ k := by positivity
  linarith

private lemma v2_factorial_ge {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) - 2 - Real.log (m : ℝ) / Real.log 2 ≤ (multiplicity 2 (m !) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k : ℕ := Nat.log 2 m
  have hlt : Nat.log 2 m < k + 1 := Nat.lt_succ_self k
  have hlt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) m
  rw [multiplicity_factorial hlt]
  have hstep : ∀ i ∈ Finset.Ico 1 (k + 1),
      (m : ℝ) * ((1 : ℝ) / 2) ^ i - 1 ≤ ((m / 2 ^ i : ℕ) : ℝ) := by
    intro i _
    have hnat : m < 2 ^ i * (m / 2 ^ i + 1) := by
      have h1 := Nat.div_add_mod m (2 ^ i)
      have h2 := Nat.mod_lt m (show 0 < 2 ^ i by positivity)
      nlinarith
    have hreal : (m : ℝ) ≤ (2 : ℝ) ^ i * (((m / 2 ^ i : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat.le
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hdiv : (m : ℝ) / (2 : ℝ) ^ i ≤ ((m / 2 ^ i : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hpos).mpr (by linarith)
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    linarith
  have hsum :
      ∑ i ∈ Finset.Ico 1 (k + 1), ((m : ℝ) * ((1 : ℝ) / 2) ^ i - 1) ≤
        ((∑ i ∈ Finset.Ico 1 (k + 1), m / 2 ^ i : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum hstep
  have hlhs :
      ∑ i ∈ Finset.Ico 1 (k + 1), ((m : ℝ) * ((1 : ℝ) / 2) ^ i - 1) =
        (m : ℝ) * (1 - ((1 : ℝ) / 2) ^ k) - (k : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, geom_half_sum, Finset.sum_const,
      Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hm_div : (m : ℝ) * ((1 : ℝ) / 2) ^ k ≤ 2 := by
    have hltR : (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt_pow.le
    rw [pow_succ] at hltR
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have hk_le : (k : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    have hpow : (2 : ℕ) ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  linarith

private lemma v2_factorial_ge_half {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) / 2 ≤ (multiplicity 2 (m !) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k : ℕ := Nat.log 2 m
  have hk2 : 2 ≤ k := by
    have : 2 ^ 2 ≤ m := by omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
  have hlt : Nat.log 2 m < k + 1 := Nat.lt_succ_self k
  rw [multiplicity_factorial hlt]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 (k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Ico]
    omega
  have hsum : m / 2 + m / 4 ≤ ∑ i ∈ Finset.Ico 1 (k + 1), m / 2 ^ i := by
    calc
      m / 2 + m / 4 = ∑ i ∈ ({1, 2} : Finset ℕ), m / 2 ^ i := by simp
      _ ≤ ∑ i ∈ Finset.Ico 1 (k + 1), m / 2 ^ i := Finset.sum_le_sum_of_subset hsub
  have hnat : m ≤ 2 * (m / 2 + m / 4) := by omega
  have hnat2 : m ≤ 2 * ∑ i ∈ Finset.Ico 1 (k + 1), m / 2 ^ i := by omega
  have hreal : (m : ℝ) ≤ 2 * ((∑ i ∈ Finset.Ico 1 (k + 1), m / 2 ^ i : ℕ) : ℝ) := by
    exact_mod_cast hnat2
  linarith

private lemma log_le_div_eleven {x : ℝ} (hx : 120 ≤ x) :
    Real.log x / Real.log 2 + 2 ≤ x / 11 := by
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hxpos : (0 : ℝ) < x := by linarith
  have h100 : Real.log 100 ≤ 5 := by
    have h2 : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hl := Real.log_le_log (by norm_num) h2
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [Real.log_two_lt_d9]
  have hstep : Real.log (x / 100) ≤ x / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hxpos.ne' (by norm_num)] at hstep
  have hlogx : Real.log x ≤ x / 100 + 4 := by linarith
  have hdiv : Real.log x / Real.log 2 ≤ (x / 100 + 4) / (69 / 100) := by
    have h1 : Real.log x / Real.log 2 ≤ (x / 100 + 4) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogx (by linarith)
    have h2 : (x / 100 + 4) / Real.log 2 ≤ (x / 100 + 4) / (69 / 100) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2
    exact h1.trans h2
  linarith

private lemma log_factorial_le_mul_v2 {m M : ℕ} (hM : 14400 ≤ M)
    (hm2 : 2 ≤ m) (hmM : m ≤ M) :
    Real.log (m ! : ℝ) ≤ (11 / 10 : ℝ) * (multiplicity 2 (m !) : ℝ) * Real.log (M : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlogM_ge : (9 : ℝ) ≤ Real.log (M : ℝ) := by
    have h2 : (2 : ℝ) ^ (13 : ℕ) ≤ (M : ℝ) := by
      have : 2 ^ 13 ≤ M := by omega
      exact_mod_cast this
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [Real.log_two_gt_d9]
  have hv_pos : (1 : ℝ) ≤ (multiplicity 2 (m !) : ℝ) := by
    have h2 : 2 ^ 1 ∣ m ! := by
      simpa using Nat.dvd_factorial (by decide) hm2
    have hfin : FiniteMultiplicity 2 (m !) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos m⟩
    have h1 : 1 ≤ multiplicity 2 (m !) := hfin.le_multiplicity_of_pow_dvd h2
    exact_mod_cast h1
  by_cases hsmall : (m : ℝ) ≤ Real.sqrt (M : ℝ)
  · by_cases hm4 : 4 ≤ m
    · have hv := v2_factorial_ge_half hm4
      have hlogm : Real.log (m : ℝ) ≤ Real.log (M : ℝ) / 2 := by
        have h1 := Real.log_le_log (by positivity) hsmall
        rwa [Real.log_sqrt (by positivity)] at h1
      calc
        Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := log_factorial_le m
        _ ≤ (m : ℝ) * (Real.log (M : ℝ) / 2) := by gcongr
        _ = ((m : ℝ) / 2) * Real.log (M : ℝ) := by ring
        _ ≤ (multiplicity 2 (m !) : ℝ) * Real.log (M : ℝ) := by gcongr
        _ ≤ (11 / 10 : ℝ) * (multiplicity 2 (m !) : ℝ) * Real.log (M : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (multiplicity 2 (m !) : ℝ) * Real.log (M : ℝ) by positivity]
    · have hm_cases : m = 2 ∨ m = 3 := by omega
      rcases hm_cases with rfl | rfl
      · have hlog2 : Real.log ((2 ! : ℕ) : ℝ) ≤ 1 := by
          norm_num; linarith [Real.log_two_lt_d9]
        have hmul : (9 : ℝ) ≤ (multiplicity 2 (2 !) : ℝ) * Real.log (M : ℝ) := by
          nlinarith
        calc
          Real.log ((2 ! : ℕ) : ℝ) ≤ 1 := hlog2
          _ ≤ (11 / 10 : ℝ) * 9 := by norm_num
          _ ≤ (11 / 10 : ℝ) * ((multiplicity 2 (2 !) : ℝ) * Real.log (M : ℝ)) := by gcongr
          _ = (11 / 10 : ℝ) * (multiplicity 2 (2 !) : ℝ) * Real.log (M : ℝ) := by ring
      · have hlog6 : Real.log ((3 ! : ℕ) : ℝ) ≤ 3 := by
          have h6 : ((3 ! : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
          have hl := Real.log_le_log (by norm_num) h6
          rw [Real.log_pow] at hl
          push_cast at hl
          linarith [Real.log_two_lt_d9]
        have hmul : (9 : ℝ) ≤ (multiplicity 2 (3 !) : ℝ) * Real.log (M : ℝ) := by
          nlinarith
        calc
          Real.log ((3 ! : ℕ) : ℝ) ≤ 3 := hlog6
          _ ≤ (11 / 10 : ℝ) * 9 := by norm_num
          _ ≤ (11 / 10 : ℝ) * ((multiplicity 2 (3 !) : ℝ) * Real.log (M : ℝ)) := by gcongr
          _ = (11 / 10 : ℝ) * (multiplicity 2 (3 !) : ℝ) * Real.log (M : ℝ) := by ring
  · push Not at hsmall
    have hm120 : (120 : ℝ) ≤ (m : ℝ) := by
      have hsq : (120 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (14400 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      linarith
    have hv1 := v2_factorial_ge (by omega : 1 ≤ m)
    have hv2 := log_le_div_eleven hm120
    have hv3 : (10 / 11 : ℝ) * (m : ℝ) ≤ (multiplicity 2 (m !) : ℝ) := by linarith
    have hlogm : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmM)
    calc
      Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := log_factorial_le m
      _ ≤ (m : ℝ) * Real.log (M : ℝ) := by gcongr
      _ ≤ (11 / 10 : ℝ) * (multiplicity 2 (m !) : ℝ) * Real.log (M : ℝ) := by
          have h1 : (m : ℝ) ≤ (11 / 10 : ℝ) * (multiplicity 2 (m !) : ℝ) := by linarith
          nlinarith

/-! ### List product helpers for `S` -/

private lemma list_prod_factorial_pos (l : List ℕ) :
    0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (Nat.factorial_pos a) ih

private lemma v2_prod_map_factorial (l : List ℕ) :
    multiplicity 2 (l.map Nat.factorial).prod = (l.map fun a ↦ multiplicity 2 (a !)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [v2_mul (Nat.factorial_ne_zero a) (list_prod_factorial_pos t).ne', ih]

private lemma log_prod_map_factorial (l : List ℕ) :
    Real.log (((l.map Nat.factorial).prod : ℕ) : ℝ) =
      (l.map fun a ↦ Real.log (a ! : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
      have hne : ((t.map Nat.factorial).prod : ℝ) ≠ 0 := by
        exact_mod_cast (list_prod_factorial_pos t).ne'
      rw [Real.log_mul (by positivity) hne, ih]

private lemma list_sum_log_factorial_le (t : List ℕ) {M : ℕ} (hM : 14400 ≤ M)
    (ht2 : ∀ a ∈ t, 2 ≤ a) (htM : ∀ a ∈ t, a ≤ M) :
    (t.map fun a ↦ Real.log (a ! : ℝ)).sum ≤
      (11 / 10 : ℝ) * ((t.map fun a ↦ multiplicity 2 (a !)).sum : ℝ) * Real.log (M : ℝ) := by
  induction t with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have ha := log_factorial_le_mul_v2 hM (ht2 a List.mem_cons_self)
        (htM a List.mem_cons_self)
      have hrest := ih (fun x hx ↦ ht2 x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ htM x (List.mem_cons_of_mem _ hx))
      linarith

private lemma factorial_eq_mul_prod_Ioc {a n : ℕ} (hle : a ≤ n) :
    n ! = a ! * ∏ i ∈ Finset.Ioc a n, i := by
  induction n, hle using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Nat.factorial_succ, Finset.prod_Ioc_succ_top hm, ih]
      ring

private lemma prime_dvd_prod_map_factorial {p : ℕ} (hp : p.Prime) {t : List ℕ}
    (hdvd : p ∣ (t.map Nat.factorial).prod) : ∃ a ∈ t, p ≤ a := by
  induction t with
  | nil =>
      simp only [List.map_nil, List.prod_nil] at hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hp.dvd_mul.mp hdvd with ha | hrest
      · exact ⟨a, List.mem_cons_self, (hp.dvd_factorial).mp ha⟩
      · obtain ⟨b, hb, hpb⟩ := ih hrest
        exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩

/-! ### Pure real bootstrap contradiction (fast, isolated context) -/

private lemma bootstrap_contradiction
    {d a₂ ln lln l2 la₁ la₂ la₂f : ℝ}
    (hd_nn : 0 ≤ d)
    (hln_ge : 2500 ≤ ln)
    (hlln_gt1 : 1 < lln)
    (hl2_lo : 69 / 100 ≤ l2)
    (hlln_le : lln ≤ (1 / 20) * ln)
    (hla₁_ge : (9 / 10) * ln ≤ la₁)
    (hmaster : d * la₁ ≤ (11 / 10) * (d + ln / l2) * la₂)
    (ha₂_le_d : a₂ ≤ d + 2 + 2 * (ln / l2))
    (hla₂_stepA : la₂ ≤ (7 / 10) * ln)
    (hla₂_of_25 : a₂ ≤ 25 * ln → la₂ ≤ (11 / 10) * lln)
    (hla₂f_ub : la₂f ≤ d * ln)
    (hla₂f_lb : 4 * ln * lln < la₂f) :
    False := by
  have hdiv : ln / l2 ≤ ln / (69 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2_lo
  have hln_pos : 0 < ln := by linarith
  -- Step A: d ≤ 20 * ln
  have hA1 : (9 / 10) * d * ln ≤ (77 / 100) * (d + ln / l2) * ln := by
    have h1 : (9 / 10) * d * ln ≤ d * la₁ := by nlinarith
    have h2 : (11 / 10) * (d + ln / l2) * la₂ ≤ (11 / 10) * (d + ln / l2) * ((7 / 10) * ln) := by
      have hnn : 0 ≤ (11 / 10) * (d + ln / l2) := by positivity
      nlinarith
    linarith
  have hA2 : (9 / 10) * d ≤ (77 / 100) * (d + ln / l2) := by
    nlinarith
  have hd_le_20 : d ≤ 20 * ln := by linarith
  -- Step B: a₂ ≤ 25 * ln ⇒ la₂ ≤ (11/10) * lln ⇒ d ≤ (5/2) * lln
  have ha₂_le_25 : a₂ ≤ 25 * ln := by linarith
  have hla₂_B : la₂ ≤ (11 / 10) * lln := hla₂_of_25 ha₂_le_25
  have hB1 : (9 / 10) * d * ln ≤ (121 / 100) * (d + ln / l2) * lln := by
    have h1 : (9 / 10) * d * ln ≤ d * la₁ := by nlinarith
    have h2 : (11 / 10) * (d + ln / l2) * la₂ ≤
        (11 / 10) * (d + ln / l2) * ((11 / 10) * lln) := by
      have hnn : 0 ≤ (11 / 10) * (d + ln / l2) := by positivity
      nlinarith
    linarith
  have hB2 : (121 / 100) * d * lln ≤ (1 / 10) * d * ln := by nlinarith
  have hB3 : (121 / 100) * (ln / l2) * lln ≤ (121 / 69) * ln * lln := by nlinarith
  have hB4 : (8 / 10) * d * ln ≤ (121 / 69) * ln * lln := by linarith
  have hd_le_lln : d ≤ (5 / 2) * lln := by nlinarith
  -- Step C: Contradiction with 4 * ln * lln < la₂f ≤ d * ln
  have hC : d * ln ≤ (5 / 2) * ln * lln := by nlinarith
  nlinarith

/-! ### Boundedness of `n` under `4 * log n < P(n(n-1))` -/

private lemma exists_bound_fst_of_lower_bound
    (H : ∀ᶠ (n : ℕ) in Filter.atTop, 4 * (n : ℝ).log < (n * (n - 1 : ℕ)).maxPrimeFac) :
    ∃ N₀ : ℕ, ∀ x ∈ S, x.1 ≤ N₀ := by
  obtain ⟨X₀, hX₀, hHB⟩ :=
    Nat.exists_prime_gt_and_le_add_rpow (θ := (2 : ℝ) / 3) (by norm_num) (by norm_num)
  have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)
    exact h.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hrpow_div : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0, ← Real.rpow_neg hn0.le]
      norm_num
    rw [Filter.tendsto_congr' h1]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  have hloglog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have h0 := h.tendsto_div_nhds_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine h0.congr (fun n ↦ ?_)
    simp [Real.rpow_one]
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      4 * Real.log (n : ℝ) < ((n * (n - 1 : ℕ)).maxPrimeFac : ℝ) ∧
      10000 ≤ n ∧
      X₀ ≤ (n : ℝ) - (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / 2 ∧
      Real.log (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 1 / 4 ∧
      (3600 : ℝ) ≤ Real.log (n : ℝ) ∧
      Real.log 2 ≤ (1 / 30 : ℝ) * Real.log (n : ℝ) ∧
      Real.log 25 ≤ (1 / 10 : ℝ) * Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / 20 ∧
      (1 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    refine H.and <| (Filter.eventually_ge_atTop 10000).and ?_
    have hX : ∀ᶠ n : ℕ in Filter.atTop, X₀ ≤ (n : ℝ) - (n : ℝ) ^ ((2 : ℝ) / 3) := by
      filter_upwards [hrpow_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.eventually_ge_atTop (Nat.ceil (2 * X₀) + 1)] with n hn1 hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hr : (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) / 2 := by
        have := (div_lt_iff₀ hn_pos).mp hn1
        linarith
      have h2X : 2 * X₀ ≤ (n : ℝ) := by
        calc 2 * X₀ ≤ (Nat.ceil (2 * X₀) : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * X₀) ≤ n)
      linarith
    have hr2 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / 2 := by
      filter_upwards [hrpow_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.eventually_ge_atTop 1] with n hn1 hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      linarith [(div_lt_iff₀ hn_pos).mp hn1]
    have hld : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 1 / 4 :=
      (hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
    have h4l : ∀ᶠ n : ℕ in Filter.atTop, (3600 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog_atTop.eventually_ge_atTop 3600
    have hl2 : ∀ᶠ n : ℕ in Filter.atTop, Real.log 2 ≤ (1 / 30 : ℝ) * Real.log (n : ℝ) := by
      filter_upwards [hlog_atTop.eventually_ge_atTop (30 * Real.log 2)] with n hn
      linarith
    have hl25 : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log 25 ≤ (1 / 10 : ℝ) * Real.log (Real.log (n : ℝ)) := by
      filter_upwards [hloglog_atTop.eventually_ge_atTop (10 * Real.log 25)] with n hn
      linarith
    have hll : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / 20 :=
      (hloglog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))).mono fun _ h ↦ h.le
    have hll1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) < Real.log (Real.log (n : ℝ)) :=
      hloglog_atTop.eventually_gt_atTop 1
    exact hX.and (hr2.and (hld.and (h4l.and (hl2.and (hl25.and (hll.and hll1))))))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun ⟨n, l⟩ hmem ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨hP_gt, hn_big, hX_le, hrpow_half, hlog_rpow, hln_ge, hlog2_small, hlog25_small,
    hll_small, hll_gt1⟩ := hN₀ n hgt.le
  rcases hmem with ⟨hfact, hpair, hhead, hgt1⟩
  have hlog2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  cases l with
  | nil =>
      simp only [List.map_nil, List.prod_nil] at hfact
      have : 2 ≤ n ! := Nat.factorial_le (by omega : 2 ≤ n)
      omega
  | cons a₁ t =>
      simp only [List.headI_cons] at hhead
      have ha₁_le : a₁ ≤ n - 2 := by omega
      have ha₁_gt1 : 1 < a₁ := hgt1 a₁ List.mem_cons_self
      have hpair_a₁ : ∀ b ∈ t, b ≤ a₁ := (List.pairwise_cons.mp hpair).1
      cases t with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hfact
          have hlt : a₁ ! < n ! := (Nat.factorial_lt (by omega : 0 < a₁)).mpr (by omega)
          omega
      | cons a₂ rest =>
          let tail := a₂ :: rest
          have hpair_t : tail.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
          have hpair_a₂ : ∀ b ∈ tail, b ≤ a₂ := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpair_t).1 b hb'
          have ht_gt1 : ∀ b ∈ tail, 2 ≤ b := fun b hb ↦
            hgt1 b (List.mem_cons_of_mem _ hb)
          -- Step 1: No prime q satisfies a₁ < q ≤ n
          have hno_prime : ∀ q : ℕ, q.Prime → q ≤ n → q ≤ a₁ := by
            intro q hq hqn
            have hdvd : q ∣ n ! := hq.dvd_factorial.mpr hqn
            rw [hfact] at hdvd
            obtain ⟨b, hb, hqb⟩ := prime_dvd_prod_map_factorial hq hdvd
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hqb
            · exact hqb.trans (hpair_a₁ b hb')
          -- Step 2: Heath-Brown short-interval primes at x = n - n^(2/3)
          set x : ℝ := (n : ℝ) - (n : ℝ) ^ ((2 : ℝ) / 3)
          obtain ⟨q, hq_prime, hxq, hq_ub⟩ := hHB x hX_le
          have hx_nn : (0 : ℝ) ≤ x := by linarith
          have hx_le_n : x ≤ (n : ℝ) := by
            have : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
            linarith
          have hq_le_nR : (q : ℝ) ≤ (n : ℝ) := by
            have h1 : x ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow hx_nn hx_le_n (by norm_num)
            linarith
          have hq_le_n : q ≤ n := by exact_mod_cast hq_le_nR
          have hq_le_a₁ : q ≤ a₁ := hno_prime q hq_prime hq_le_n
          set d : ℕ := n - a₁
          have hn_eq : a₁ + d = n := by omega
          have hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
            have h1 : x < (a₁ : ℝ) := lt_of_lt_of_le hxq (by exact_mod_cast hq_le_a₁)
            have h2 : (a₁ : ℝ) + (d : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
            linarith
          have ha₁_ge_half : (n : ℝ) / 2 ≤ (a₁ : ℝ) := by
            have h2 : (a₁ : ℝ) + (d : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
            linarith
          have hloga₁_ge : (9 / 10 : ℝ) * Real.log (n : ℝ) ≤ Real.log (a₁ : ℝ) := by
            have h1 := Real.log_le_log (by positivity) ha₁_ge_half
            rw [Real.log_div (by positivity) (by norm_num)] at h1
            linarith
          -- Step 3: p = maxPrimeFac (n * (n - 1)) divides tail product, so p ≤ a₂
          set p : ℕ := (n * (n - 1)).maxPrimeFac
          have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt (by nlinarith)
          have hp_dvd_prod : p ∣ (tail.map Nat.factorial).prod := by
            have hndvd : n * (n - 1) ∣ (tail.map Nat.factorial).prod := by
              have hsplit : n ! = n * (n - 1) * (n - 2) ! := by
                rcases n with _ | _ | k
                · omega
                · omega
                · have hsub2 : k + 1 + 1 - 2 = k := by omega
                  rw [hsub2, Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
                  ring
              have ha₁_dvd : a₁ ! ∣ (n - 2) ! := Nat.factorial_dvd_factorial ha₁_le
              rcases ha₁_dvd with ⟨c, hc⟩
              have hmul : a₁ ! * (tail.map Nat.factorial).prod = a₁ ! * (n * (n - 1) * c) := by
                have hfact' : n ! = a₁ ! * (tail.map Nat.factorial).prod := by
                  simpa [tail] using hfact
                rw [← hfact', hsplit, hc]; ring
              exact ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a₁) hmul⟩
            exact (Nat.maxPrimeFac_dvd).trans hndvd
          obtain ⟨b, hb_mem, hpb⟩ := prime_dvd_prod_map_factorial hp_prime hp_dvd_prod
          have hp_le_a₂ : p ≤ a₂ := hpb.trans (hpair_a₂ b hb_mem)
          have ha₂_gt_4log : 4 * Real.log (n : ℝ) < (a₂ : ℝ) :=
            lt_of_lt_of_le hP_gt (by exact_mod_cast hp_le_a₂)
          have ha₂_big : 14400 ≤ a₂ := by
            have : (14400 : ℝ) < (a₂ : ℝ) := by linarith
            exact_mod_cast this.le
          -- Step 4: 2-adic valuation and log identities
          have hv_eq : multiplicity 2 (n !) =
              multiplicity 2 (a₁ !) + (tail.map fun a ↦ multiplicity 2 (a !)).sum := by
            have hfact' : n ! = a₁ ! * (tail.map Nat.factorial).prod := by
              simpa [tail] using hfact
            rw [hfact', v2_mul (Nat.factorial_ne_zero a₁) (list_prod_factorial_pos tail).ne',
              v2_prod_map_factorial]
          have hv_sub_ub :
              ((tail.map fun a ↦ multiplicity 2 (a !)).sum : ℝ) ≤
                (d : ℝ) + Real.log (n : ℝ) / Real.log 2 := by
            have h1 := v2_factorial_sub_le (a := a₁) (d := d) (by omega)
            rw [hn_eq] at h1
            have h2 : ((tail.map fun a ↦ multiplicity 2 (a !)).sum : ℝ) =
                (multiplicity 2 (n !) : ℝ) - (multiplicity 2 (a₁ !) : ℝ) := by
              have : (multiplicity 2 (n !) : ℝ) =
                  (multiplicity 2 (a₁ !) : ℝ) +
                    ((tail.map fun a ↦ multiplicity 2 (a !)).sum : ℝ) := by
                exact_mod_cast hv_eq
              linarith
            linarith
          have hlog_eq : Real.log (n ! : ℝ) - Real.log (a₁ ! : ℝ) =
              (tail.map fun a ↦ Real.log (a ! : ℝ)).sum := by
            have hfact' : (n ! : ℝ) = (a₁ ! : ℝ) * ((tail.map Nat.factorial).prod : ℝ) := by
              exact_mod_cast (show n ! = a₁ ! * (tail.map Nat.factorial).prod by
                simpa [tail] using hfact)
            have hne : ((tail.map Nat.factorial).prod : ℝ) ≠ 0 := by
              exact_mod_cast (list_prod_factorial_pos tail).ne'
            rw [hfact', Real.log_mul (by positivity) hne, log_prod_map_factorial]
            ring
          -- Elementary bounds: d * log a₁ ≤ log(n!/a₁!) ≤ d * log n
          have hfact_div_bounds :
              (d : ℝ) * Real.log (a₁ : ℝ) ≤ Real.log (n ! : ℝ) - Real.log (a₁ ! : ℝ) ∧
              Real.log (n ! : ℝ) - Real.log (a₁ ! : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) := by
            have hprod_eq : n ! = a₁ ! * ∏ i ∈ Finset.Ioc a₁ n, i :=
              factorial_eq_mul_prod_Ioc (by omega)
            have hlo_nat : a₁ ^ d ≤ ∏ i ∈ Finset.Ioc a₁ n, i := by
              calc
                a₁ ^ d = ∏ _i ∈ Finset.Ioc a₁ n, a₁ := by
                  rw [Finset.prod_const, Nat.card_Ioc]
                _ ≤ ∏ i ∈ Finset.Ioc a₁ n, i :=
                  Finset.prod_le_prod (fun i hi ↦ (Finset.mem_Ioc.mp hi).1.le)
            have hhi_nat : ∏ i ∈ Finset.Ioc a₁ n, i ≤ n ^ d := by
              calc
                ∏ i ∈ Finset.Ioc a₁ n, i ≤ ∏ _i ∈ Finset.Ioc a₁ n, n :=
                  Finset.prod_le_prod (fun i hi ↦ (Finset.mem_Ioc.mp hi).2)
                _ = n ^ d := by rw [Finset.prod_const, Nat.card_Ioc]
            have hprod_pos : (0 : ℝ) < ((∏ i ∈ Finset.Ioc a₁ n, i : ℕ) : ℝ) := by
              have : 0 < ∏ i ∈ Finset.Ioc a₁ n, i := Finset.prod_pos fun i hi ↦ by
                have := (Finset.mem_Ioc.mp hi).1; omega
              exact_mod_cast this
            have hlog_prod : Real.log (n ! : ℝ) - Real.log (a₁ ! : ℝ) =
                Real.log ((∏ i ∈ Finset.Ioc a₁ n, i : ℕ) : ℝ) := by
              have hR : (n ! : ℝ) = (a₁ ! : ℝ) * ((∏ i ∈ Finset.Ioc a₁ n, i : ℕ) : ℝ) := by
                exact_mod_cast hprod_eq
              rw [hR, Real.log_mul (by positivity) hprod_pos.ne']
              ring
            rw [hlog_prod]
            constructor
            · calc
                (d : ℝ) * Real.log (a₁ : ℝ) = Real.log ((a₁ : ℝ) ^ d) := (Real.log_pow _ _).symm
                _ ≤ Real.log ((∏ i ∈ Finset.Ioc a₁ n, i : ℕ) : ℝ) := by
                  apply Real.log_le_log (by positivity)
                  exact_mod_cast hlo_nat
            · calc
                Real.log ((∏ i ∈ Finset.Ioc a₁ n, i : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ d) := by
                  apply Real.log_le_log hprod_pos
                  exact_mod_cast hhi_nat
                _ = (d : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _
          have hmaster : (d : ℝ) * Real.log (a₁ : ℝ) ≤
              (11 / 10 : ℝ) * ((d : ℝ) + Real.log (n : ℝ) / Real.log 2) * Real.log (a₂ : ℝ) := by
            have hsum := list_sum_log_factorial_le tail ha₂_big ht_gt1 hpair_a₂
            have hloga₂_nn : (0 : ℝ) ≤ Real.log (a₂ : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a₂))
            have hstep :
                (11 / 10 : ℝ) * ((tail.map fun a ↦ multiplicity 2 (a !)).sum : ℝ) *
                    Real.log (a₂ : ℝ) ≤
                  (11 / 10 : ℝ) * ((d : ℝ) + Real.log (n : ℝ) / Real.log 2) *
                    Real.log (a₂ : ℝ) := by
              gcongr
            linarith [hfact_div_bounds.1, hlog_eq, hsum, hstep]
          have ha₂_le_d : (a₂ : ℝ) ≤ (d : ℝ) + 2 + 2 * (Real.log (n : ℝ) / Real.log 2) := by
            have hv_a₂_le : (multiplicity 2 (a₂ !) : ℝ) ≤
                ((tail.map fun a ↦ multiplicity 2 (a !)).sum : ℝ) := by
              have : multiplicity 2 (a₂ !) ≤ (tail.map fun a ↦ multiplicity 2 (a !)).sum := by
                simp only [tail, List.map_cons, List.sum_cons]
                omega
              exact_mod_cast this
            have hv_a₂_ge := v2_factorial_ge (by omega : 1 ≤ a₂)
            have ha₂_le_n : a₂ ≤ n := by
              have := hpair_a₁ a₂ List.mem_cons_self; omega
            have hloga₂_le : Real.log (a₂ : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast ha₂_le_n)
            have hdiv : Real.log (a₂ : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 :=
              div_le_div_of_nonneg_right hloga₂_le (by linarith)
            linarith
          have ha₂_le_2rpow : (a₂ : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            have hlog_le : Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
              (div_le_iff₀ (by positivity)).mp hlog_rpow
            have hdiv_le : Real.log (n : ℝ) / Real.log 2 ≤
                (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / (69 / 100) := by
              have h1 : Real.log (n : ℝ) / Real.log 2 ≤
                  (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / Real.log 2 :=
                div_le_div_of_nonneg_right hlog_le (by linarith)
              have h2 : (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / Real.log 2 ≤
                  (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / (69 / 100) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_lo
              exact h1.trans h2
            have hrpow_ge : (100 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
              have h1 : (100 : ℝ) ≤ (10000 : ℝ) ^ ((2 : ℝ) / 3) := by
                have h10000 : (100 : ℝ) ^ (3 : ℕ) ≤ (10000 : ℝ) ^ (2 : ℕ) := by norm_num
                rw [show (100 : ℝ) = ((100 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
                rw [show (10000 : ℝ) ^ ((2 : ℝ) / 3) = ((10000 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
                exact Real.rpow_le_rpow (by positivity) h10000 (by norm_num)
              have h2 : (10000 : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn_big) (by norm_num)
              linarith
            linarith
          have hloga₂_stepA : Real.log (a₂ : ℝ) ≤ (7 / 10 : ℝ) * Real.log (n : ℝ) := by
            have h1 := Real.log_le_log (by positivity) ha₂_le_2rpow
            rw [Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow (by positivity)] at h1
            linarith
          have hloga₂_of_25 :
              (a₂ : ℝ) ≤ 25 * Real.log (n : ℝ) →
                Real.log (a₂ : ℝ) ≤ (11 / 10 : ℝ) * Real.log (Real.log (n : ℝ)) := fun h25 ↦ by
            have h1 := Real.log_le_log (by positivity) h25
            rw [Real.log_mul (by norm_num) hlogn_pos.ne'] at h1
            linarith
          have hloga₂_fact_ub : Real.log (a₂ ! : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) := by
            have h1 : Real.log (a₂ ! : ℝ) ≤ (tail.map fun a ↦ Real.log (a ! : ℝ)).sum := by
              simp only [tail, List.map_cons, List.sum_cons]
              have hrest_nn : (0 : ℝ) ≤ (rest.map fun a ↦ Real.log (a ! : ℝ)).sum := by
                apply List.sum_nonneg
                intro y hy
                rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
                exact Real.log_nonneg (by exact_mod_cast Nat.factorial_pos z)
              linarith
            linarith [hfact_div_bounds.2, hlog_eq]
          have hloga₂_fact_lb :
              4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) < Real.log (a₂ ! : ℝ) := by
            have hstirl := mul_log_sub_one_le_log_factorial (by omega : 1 ≤ a₂)
            have hlog4 : (1 : ℝ) < Real.log 4 := by
              have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              rw [this, Real.log_pow]
              push_cast
              linarith [Real.log_two_gt_d9]
            have hloga₂_gt : Real.log (Real.log (n : ℝ)) < Real.log (a₂ : ℝ) - 1 := by
              have h1 := Real.log_lt_log (by positivity) ha₂_gt_4log
              rw [Real.log_mul (by norm_num) hlogn_pos.ne'] at h1
              linarith
            have hll_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by linarith
            have hmul : 4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) <
                (a₂ : ℝ) * (Real.log (a₂ : ℝ) - 1) := by
              nlinarith
            exact lt_of_lt_of_le hmul hstirl
          exact bootstrap_contradiction
            (d := (d : ℝ)) (a₂ := (a₂ : ℝ)) (ln := Real.log (n : ℝ))
            (lln := Real.log (Real.log (n : ℝ))) (l2 := Real.log 2)
            (la₁ := Real.log (a₁ : ℝ)) (la₂ := Real.log (a₂ : ℝ))
            (la₂f := Real.log (a₂ ! : ℝ))
            (by positivity) (by linarith) hll_gt1 hlog2_lo
            ((div_le_iff₀ hlogn_pos).mp hll_small)
            hloga₁_ge hmaster ha₂_le_d hloga₂_stepA hloga₂_of_25
            hloga₂_fact_ub hloga₂_fact_lb

/-! ### Main Theorems -/

/--
Show that if `P(n(n−1)) > 4 log n` for large enough `n`, where `P(m)` denotes the
largest prime factor of `m`, then the equation `n!=a_1!a_2!···a_k!`, with
`n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has only finitely many solutions.
-/
theorem erdos_373.variants.of_lower_bound
    (H : ∀ᶠ (n : ℕ) in Filter.atTop, 4 * (n : ℝ).log < (n * (n - 1 : ℕ)).maxPrimeFac) :
    S.Finite := by
  obtain ⟨N₀, hN₀⟩ := exists_bound_fst_of_lower_bound H
  let B : Set (ℕ × List ℕ) :=
    ⋃ n ≤ N₀, ⋃ k ≤ N₀ !,
      (fun f : Fin k → Fin (N₀ + 1) ↦ (n, (List.ofFn fun i ↦ (f i : ℕ)))) '' Set.univ
  have hB_fin : B.Finite := by
    refine (Set.finite_le_nat N₀).biUnion fun n _ ↦ ?_
    refine (Set.finite_le_nat (N₀ !)).biUnion fun k _ ↦ ?_
    exact Set.finite_univ.image _
  refine hB_fin.subset ?_
  rintro ⟨n, l⟩ hmem
  have hn_le : n ≤ N₀ := hN₀ (n, l) hmem
  rcases hmem with ⟨hfact, _, _, hgt1⟩
  have hlen_le : l.length ≤ N₀ ! := by
    have hpow : ∀ m : List ℕ, (∀ a ∈ m, 1 < a) → 2 ^ m.length ≤ (m.map Nat.factorial).prod := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons a t ih =>
          intro hm
          simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
          have ha : 2 ≤ a ! := Nat.factorial_le (hm a List.mem_cons_self)
          have ht := ih (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx))
          calc
            2 ^ t.length * 2 = 2 * 2 ^ t.length := mul_comm _ _
            _ ≤ a ! * (t.map Nat.factorial).prod := Nat.mul_le_mul ha ht
    have h0 : 2 ^ l.length ≤ n ! := by rw [hfact]; exact hpow l hgt1
    have h1 : l.length ≤ 2 ^ l.length := Nat.lt_two_pow_self.le
    have h2 : n ! ≤ N₀ ! := Nat.factorial_le hn_le
    omega
  have hall_le : ∀ a ∈ l, a ≤ N₀ := fun a ha ↦ by
    have hdvd : a ! ∣ (l.map Nat.factorial).prod :=
      List.dvd_prod (List.mem_map_of_mem ha)
    rw [← hfact] at hdvd
    have hle : a ! ≤ n ! := Nat.le_of_dvd (Nat.factorial_pos n) hdvd
    by_contra hgt
    push Not at hgt
    have hn_lt_a : n < a := by omega
    have hlt : n ! < a ! := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have : 2 ≤ a ! := Nat.factorial_le (hgt1 a ha)
        simp at hle; omega
      · exact (Nat.factorial_lt (Nat.pos_of_ne_zero hn0)).mpr hn_lt_a
    omega
  simp only [B, Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨n, hn_le, l.length, hlen_le,
    fun i ↦ ⟨l.get i, Nat.lt_succ_of_le (hall_le (l.get i) (List.get_mem l i))⟩, ?_⟩
  ext1
  · rfl
  · simp

/--
Show that if `P(n(n+1)) / log n → ∞` where `P(m)` denotes the largest prime factor of `m`, then
the equation `n!=a_1!a_2!···a_k!`, with `n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has only
finitely many solutions.
-/
theorem erdos_373.variants.of_limit
    (H : Filter.atTop.Tendsto (fun (n : ℕ) => (n * (n + 1)).maxPrimeFac / (n : ℝ).log) Filter.atTop) :
    S.Finite := by
  apply erdos_373.variants.of_lower_bound
  have hshift :
      Filter.atTop.Tendsto (fun n : ℕ ↦ ((n - 1) * ((n - 1) + 1)).maxPrimeFac / ((n - 1 : ℕ) : ℝ).log)
        Filter.atTop :=
    H.comp (Filter.tendsto_sub_atTop_nat 1)
  have hbig : ∀ᶠ n : ℕ in Filter.atTop,
      8 < (((n - 1) * ((n - 1) + 1)).maxPrimeFac : ℝ) / ((n - 1 : ℕ) : ℝ).log :=
    hshift.eventually_gt_atTop 8
  filter_upwards [hbig, Filter.eventually_ge_atTop 4] with n hn h4
  have heq : (n - 1) * ((n - 1) + 1) = n * (n - 1) := by
    have : (n - 1) + 1 = n := by omega
    rw [this, mul_comm]
  rw [heq] at hn
  have hlog_pos : (0 : ℝ) < Real.log ((n - 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n - 1)
  have hmul : 8 * Real.log ((n - 1 : ℕ) : ℝ) < ((n * (n - 1)).maxPrimeFac : ℝ) :=
    (lt_div_iff₀ hlog_pos).mp hn
  have hlog_cmp : Real.log (n : ℝ) ≤ 2 * Real.log ((n - 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) = Real.log (((n - 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; push_cast; rfl
    rw [h2]
    apply Real.log_le_log (by positivity)
    have hnat : n ≤ (n - 1) ^ 2 := by
      rcases n with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    exact_mod_cast hnat
  linarith

end Erdos373

#print axioms Erdos373.erdos_373.variants.of_lower_bound
#print axioms Erdos373.erdos_373.variants.of_limit
