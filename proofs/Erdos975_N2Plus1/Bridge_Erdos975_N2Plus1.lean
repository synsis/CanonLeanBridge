/-
Verified Lean 4.36.0 proof for FormalConjectures/ErdosProblems/975.lean:
  1. `Erdos975.erdos_975.variants.n2_plus_1_strong`:
     `(fun x ↦ Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x) =O[atTop] id`
  2. `Erdos975.erdos_975.variants.n2_plus_1`:
     `∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum (X ^ 2 + 1) x / (x * log x)) atTop (𝓝 c)`
  (Divisor sum asymptotic `∑_{n ≤ x} τ(n^2 + 1) = (3 / π) x log x + O(x)`.)

Zero conflicting open PRs found via `gh pr list -R google-deepmind/formal-conjectures
--state open --search "Erdos975" / "Erdos975Sum" / "n2_plus_1" / "ErdosProblems/975"` on 2026-12-07.
Self-contained Mathlib v4.36.0 proof (standard Lean axioms only).

Proof architecture:
  1. Exact divisor pairing for `n ≥ 1`: since `n^2 < n^2 + 1 < (n + 1)^2`, every divisor `d ∣ n^2 + 1`
     satisfies `d ≤ n ↔ (n^2 + 1) / d > n`, so `σ 0 (n^2 + 1) = 2 * #{d ∈ Icc 1 n | d ∣ n^2 + 1}`.
  2. Swap summation over `1 ≤ d ≤ N` and count solutions to `d ∣ n^2 + 1` in `Icc d N` via the
     periodic residue count `rho d = #{r ∈ range d | d ∣ r^2 + 1}`, yielding
     `|#{n ∈ Icc d N | d ∣ n^2 + 1} - (N / d) * rho d| ≤ 2 * rho d`.
  3. Prove `rho` is multiplicative (via `ZMod.chineseRemainder`), compute `rho` on prime powers
     (using `ZMod.exists_sq_eq_neg_one_iff` and Hensel lifting for `p ≡ 1 (mod 4)`), and establish
     the exact convolution identity `∑_{k^2 ∣ d} rho (d / k^2) = r4 d := ∑_{m ∣ d} chi4 m`,
     hence by Möbius inversion `rho d = ∑_{k^2 ∣ d} μ(k) * r4 (d / k^2)` and `0 ≤ rho d ≤ r4 d`.
  4. Elementary summation for `r4`:
     - Dirichlet hyperbola gives `∑_{m=1}^M r4 m ≤ 4 * M` (so `∑_{d=1}^N rho d ≤ 4 * N`).
     - Comparing harmonic sums `H_K = log K + e_K` with `0 ≤ e_K - e_M ≤ 1 / K` and the integral
       remainder for `π / 4 = ∫_0^1 (1 / (1 + t^2)) dt` yields
       `|∑_{m=1}^M r4 m / m - (π / 4) * log M| ≤ 12`.
  5. Substituting into Möbius inversion and using `∑_{k=1}^∞ μ(k) / k^2 = 1 / ζ(2) = 6 / π^2`
     (from `LSeries_zeta_mul_Lseries_moebius` and `riemannZeta_two`) gives
     `∑_{d=1}^N rho d / d = (3 / (2 * π)) * log N + O(1)`, hence
     `Erdos975Sum (X^2 + 1) x = (3 / π) * x * log x + O(x)`, from which `n2_plus_1` follows with `c = 3 / π`.
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- Sum of $\tau(f(n))$ from `0` to `⌊x⌋` for a polynomial $f \in \mathbb{Z}[X]$.

Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
Also, for simplicity, we use `Nat.floor` to convert rational values to natural numbers, instead of
dealing with negative values. -/
noncomputable def Erdos975Sum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

section Helpers

/-! ### Part 1: Character `chi4`, alternating bounds, Leibniz `π/4`, and `∑ μ(k)/k² = 6/π²` -/

private def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hmod4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have hmod2 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by
    have h1 : (a * b) % 2 = ((a * b) % 4) % 2 := by omega
    rw [h1, hmod4]
    omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [hmod2, hmod4, ha, hb, (by omega : a % 2 = (a % 4) % 2), (by omega : b % 2 = (b % 4) % 2)]

private lemma sum_chi4_Icc_exact (K : ℕ) :
    ∑ b ∈ Finset.Icc 1 K, chi4 b = if K % 4 = 1 ∨ K % 4 = 2 then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hK, Finset.sum_insert (by simp), ih]
    unfold chi4
    have hmod : K % 4 = 0 ∨ K % 4 = 1 ∨ K % 4 = 2 ∨ K % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;>
      simp [h, (by omega : (K + 1) % 4 = (K % 4 + 1) % 4),
        (by omega : (K + 1) % 2 = (K % 4 + 1) % 2)]

private lemma sum_chi4_Icc_bounds (M : ℕ) :
    0 ≤ ∑ b ∈ Finset.Icc 1 M, chi4 b ∧ ∑ b ∈ Finset.Icc 1 M, chi4 b ≤ 1 := by
  rw [sum_chi4_Icc_exact]
  split_ifs <;> norm_num

private lemma alternating_antitone_sum_bounds {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf_anti : ∀ k, f (k + 1) ≤ f k) (K : ℕ) :
    0 ≤ ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * f k ∧
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * f k ≤ f 0 := by
  let S : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * f k
  have hS_even_inc : ∀ n, S (2 * n) ≤ S (2 * (n + 1)) := by
    intro n
    dsimp only [S]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]
    linarith [hf_anti (2 * n)]
  have hS_odd_dec : ∀ n, S (2 * (n + 1) + 1) ≤ S (2 * n + 1) := by
    intro n
    dsimp only [S]
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]
    linarith [hf_anti (2 * n + 1)]
  have hS_even_nonneg : ∀ n, 0 ≤ S (2 * n) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih => exact le_trans ih (hS_even_inc n)
  have hS_odd_le : ∀ n, S (2 * n + 1) ≤ f 0 := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih => exact le_trans (hS_odd_dec n) ih
  have hS_step : ∀ n, S (2 * n) ≤ S (2 * n + 1) := by
    intro n
    dsimp only [S]
    rw [Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [h1]
    linarith [hf_nonneg (2 * n)]
  rcases Nat.even_or_odd K with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show n + n = 2 * n by omega]
    exact ⟨hS_even_nonneg n, le_trans (hS_step n) (hS_odd_le n)⟩
  · exact ⟨le_trans (hS_even_nonneg n) (hS_step n), hS_odd_le n⟩

private lemma sum_chi4_mul_eq_alt (g : ℕ → ℝ) (M : ℕ) :
    ∑ b ∈ Finset.Icc 1 M, chi4 b * g b =
      ∑ k ∈ Finset.range ((M + 1) / 2), (-1 : ℝ) ^ k * g (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hM, Finset.sum_insert (by simp), ih]
    rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- M = 2k, M + 1 = 2k + 1
      have h1 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (k + k + 1) / 2 = k := by omega
      rw [h1, h2, Finset.sum_range_succ]
      have hchi : chi4 (k + k + 1) = (-1 : ℝ) ^ k := by
        unfold chi4
        have hodd : (k + k + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hm : (m + m + (m + m) + 1) % 4 = 1 := by omega
          simp only [hm, ↓reduceIte]
          rw [show m + m = 2 * m by ring, pow_mul]; norm_num
        · have hm : (2 * m + 1 + (2 * m + 1) + 1) % 4 ≠ 1 := by omega
          simp only [hm, ↓reduceIte]
          rw [pow_succ, pow_mul]; norm_num
      rw [hchi, show k + k + 1 = 2 * k + 1 by omega]
      ring
    · -- M = 2k + 1, M + 1 = 2k + 2 (even)
      have h1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hev : (2 * k + 1 + 1) % 2 = 0 := by omega
      rw [h1, h2]
      simp [chi4, hev]

private lemma sum_chi4_div_bounds (M : ℕ) :
    0 ≤ ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) ∧
      ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) ≤ 1 := by
  have heq : ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) =
      ∑ b ∈ Finset.Icc 1 M, chi4 b * (1 / (b : ℝ)) := by
    congr 1; ext b; ring
  rw [heq, sum_chi4_mul_eq_alt]
  have h := alternating_antitone_sum_bounds (f := fun k => 1 / ((2 * k + 1 : ℕ) : ℝ))
    (fun k => by positivity)
    (fun k => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * (k + 1) + 1)))
    ((M + 1) / 2)
  simpa using h

private lemma abs_sum_alt_odd_inv_sub_pi_div_four (n : ℕ) :
    |∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) - π / 4| ≤
      1 / ((2 * n + 1 : ℕ) : ℝ) := by
  have hint_atan : ∫ t in (0 : ℝ)..1, (1 + t ^ 2)⁻¹ = π / 4 := by
    rw [integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero]
  have hint_pow : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) := by
    intro k
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  have hgeom : ∀ t : ℝ, (1 + t ^ 2)⁻¹ - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
    intro t
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have hsum : (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) * (1 + t ^ 2) =
        1 - (-1 : ℝ) ^ n * t ^ (2 * n) := by
      have h1 : (fun k => (-1 : ℝ) ^ k * t ^ (2 * k)) = fun k => (-(t ^ 2)) ^ k := by
        ext k
        rw [pow_mul, ← mul_pow]
        congr 1; ring
      rw [h1]
      have h2 := geom_sum_mul (-(t ^ 2)) n
      have h3 : -(t ^ 2) - 1 = -(1 + t ^ 2) := by ring
      rw [h3] at h2
      have h4 : (-(t ^ 2)) ^ n = (-1 : ℝ) ^ n * t ^ (2 * n) := by
        rw [pow_mul, ← mul_pow]
        congr 1; ring
      rw [h4] at h2
      linarith
    field_simp [hpos]
    linarith
  have hcont_sum_all : ∀ m : ℕ, Continuous (fun t : ℝ => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k)) := by
    intro m
    induction m with
    | zero => simp [continuous_const]
    | succ j ihj =>
      have : (fun t : ℝ => ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) =
          fun t : ℝ => (∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * t ^ (2 * k)) +
            (-1 : ℝ) ^ j * t ^ (2 * j) := by
        ext t; exact Finset.sum_range_succ _ j
      rw [this]
      exact ihj.add (continuous_const.mul (continuous_pow (2 * j)))
  have hsum_int : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k) := by
    intro m
    induction m with
    | zero => simp
    | succ j ihj =>
      rw [Finset.sum_range_succ, ihj, ← hint_pow j, ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun t _ => (Finset.sum_range_succ _ j).symm
      · exact (hcont_sum_all j).intervalIntegrable 0 1
      · exact (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 1
  have hdiff_eq :
      π / 4 - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) =
        ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
    rw [← hint_atan, hsum_int n, ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun t _ => hgeom t
    · exact ((continuous_const.add (continuous_pow 2)).inv₀
        (fun t => by positivity : ∀ t : ℝ, 1 + t ^ 2 ≠ 0)).intervalIntegrable 0 1
    · exact (hcont_sum_all n).intervalIntegrable 0 1
  have habs_le :
      |∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)| ≤
        ∫ t in (0 : ℝ)..1, t ^ (2 * n) := by
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)) ?_
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · exact (((continuous_const.mul (continuous_pow (2 * n))).div
        (continuous_const.add (continuous_pow 2))
        (fun t => by positivity : ∀ t : ℝ, 1 + t ^ 2 ≠ 0)).norm).intervalIntegrable 0 1
    · exact (continuous_pow (2 * n)).intervalIntegrable 0 1
    · intro t ht
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg ht.1 _), abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
      exact div_le_self (pow_nonneg ht.1 _) (by nlinarith)
  have hint_rhs : ∫ t in (0 : ℝ)..1, t ^ (2 * n) = 1 / ((2 * n + 1 : ℕ) : ℝ) := by
    rw [integral_pow]
    simp [div_eq_mul_inv]
  rw [abs_sub_comm, hdiff_eq]
  linarith

private lemma abs_sum_chi4_div_sub_pi_div_four {M : ℕ} (hM : 1 ≤ M) :
    |∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) - π / 4| ≤ 1 / (M : ℝ) := by
  have heq : ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) =
      ∑ k ∈ Finset.range ((M + 1) / 2), (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) := by
    have h1 : ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) =
        ∑ b ∈ Finset.Icc 1 M, chi4 b * (1 / (b : ℝ)) := by
      congr 1; ext b; ring
    rw [h1, sum_chi4_mul_eq_alt]
    congr 1; ext k; ring
  rw [heq]
  have hle := abs_sum_alt_odd_inv_sub_pi_div_four ((M + 1) / 2)
  have hden : (M : ℝ) ≤ ((2 * ((M + 1) / 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : M ≤ 2 * ((M + 1) / 2) + 1)
  exact le_trans hle (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) hden)

private lemma tsum_moebius_div_sq :
    (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) = 6 / π ^ 2 := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hmul : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) 2 *
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 1 :=
    ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h2
  have hzeta : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) 2 = (π : ℂ) ^ 2 / 6 := by
    rw [ArithmeticFunction.LSeries_zeta_eq, LSeries_one_eq_riemannZeta h2, riemannZeta_two]
  have hmu_C : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 6 / (π : ℂ) ^ 2 := by
    rw [hzeta] at hmul
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi2 : (π : ℂ) ^ 2 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 hpi) (by norm_num)
    apply mul_left_cancel₀ hpi2
    rw [hmul]
    field_simp [hpi]
  have hterm : ∀ k : ℕ,
      LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 k =
        (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro k
    by_cases hk : k = 0
    · simp [hk, LSeries.term]
    · simp [LSeries.term, hk]
  have hL_eq : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 =
      ((∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    unfold LSeries
    rw [show (fun k => LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 k) =
        fun k => (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) from funext hterm]
    exact (Complex.ofReal_tsum _).symm
  have hC : ((∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) =
      ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [← hL_eq, hmu_C]
    push_cast
    rfl
  exact Complex.ofReal_injective hC

private lemma abs_moebius_le_one (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma summable_inv_sq : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

private lemma summable_moebius_div_sq :
    Summable (fun k : ℕ => (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded summable_inv_sq fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
  exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg (k : ℝ))

/-! ### Part 2: Residue root count `rho d`, multiplicativity, prime powers, and `r4` convolution -/

private def rho (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r => d ∣ r * r + 1)).card

private lemma rho_eq_card_zmod (d : ℕ) [NeZero d] :
    rho d = Fintype.card {x : ZMod d // x * x + 1 = 0} := by
  unfold rho
  have hd : 0 < d := NeZero.pos d
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨r, hr⟩ => ⟨(r : ZMod d), by
        have hmem := (Finset.mem_filter.mp hr).2
        have hcast : ((r * r + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr hmem
        simpa using hcast⟩
      invFun := fun ⟨x, hx⟩ => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using hx⟩⟩
      left_inv := fun ⟨r, hr⟩ => by
        ext
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      right_inv := fun ⟨x, _⟩ => by
        ext
        exact ZMod.natCast_zmod_val x }

private lemma rho_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    rho (m * n) = rho m * rho n := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [rho_eq_card_zmod (m * n), rho_eq_card_zmod m, rho_eq_card_zmod n, ← Fintype.card_prod]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ =>
        (⟨(e x).1, by
          have h := congr_arg (fun p => p.1) (congr_arg e hx)
          simpa [map_add, map_mul, map_one, map_zero] using h⟩,
         ⟨(e x).2, by
          have h := congr_arg (fun p => p.2) (congr_arg e hx)
          simpa [map_add, map_mul, map_one, map_zero] using h⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
        ⟨e.symm (a, b), by
          apply e.injective
          simp only [RingEquiv.apply_symm_apply, map_add, map_mul, map_one, map_zero]
          ext
          · simpa using ha
          · simpa using hb⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => by ext <;> simp }

private lemma rho_one : rho 1 = 1 := by decide

private lemma rho_two : rho 2 = 1 := by decide

private lemma rho_two_pow_ge_two {a : ℕ} (ha : 2 ≤ a) : rho (2 ^ a) = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hdvd
  have h4 : 4 ∣ 2 ^ a := by
    have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    simpa using this
  have h4r : 4 ∣ r * r + 1 := dvd_trans h4 hdvd
  have hmod : (r * r + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4r
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have hsq : (r * r + 1) % 4 = ((r % 4) * (r % 4) % 4 + 1 % 4) % 4 := by
    rw [Nat.add_mod, Nat.mul_mod]
  rcases hr with hr | hr | hr | hr <;> (simp [hr] at hsq; omega)

private lemma rho_prime_pow_mod4_eq3 {p a : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (ha : 1 ≤ a) :
    rho (p ^ a) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hdvd
  have hpr : p ∣ r * r + 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
  have hz : ((r : ZMod p)) ^ 2 = -1 := by
    have h0 : ((r * r + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpr
    push_cast at h0
    linear_combination h0
  have hex : IsSquare (-1 : ZMod p) := ⟨(r : ZMod p), by rw [← sq, hz]⟩
  have hne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(r : ZMod p), by rw [← sq, hz]⟩
  exact hne hp3

private lemma rho_prime_mod4_eq1 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    rho p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [rho_eq_card_zmod p]
  have hex : IsSquare (-1 : ZMod p) := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨r, hr⟩ := hex
  have hr_sq : r * r = -1 := hr.symm
  have hr_ne : r ≠ -r := by
    intro heq
    have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hr0 : r = 0 := (mul_eq_zero.mp h2r).resolve_left h2ne
    rw [hr0, mul_zero] at hr_sq
    have : (1 : ZMod p) = 0 := by rw [← neg_neg (1 : ZMod p), ← hr_sq, neg_zero]
    exact one_ne_zero this
  let S : Finset (ZMod p) := {r, -r}
  have hScard : S.card = 2 := Finset.card_pair hr_ne
  have heq_set : (Finset.univ.filter (fun x : ZMod p => x * x + 1 = 0)) = S := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hdiff : (x - r) * (x + r) = 0 := by
        have h1 : x * x = -1 := by linear_combination hx
        linear_combination h1 - hr_sq
      rcases mul_eq_zero.mp hdiff with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl)
      · linear_combination hr_sq
      · linear_combination hr_sq
  rw [Fintype.card_subtype, heq_set, hScard]

private lemma rho_prime_pow_succ_of_odd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    rho (p ^ (a + 1)) = rho (p ^ a) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Every root r ∈ range (p^a) of r^2 + 1 ≡ 0 (mod p^a) lifts uniquely to r + t * p^a ∈ range (p^(a+1)).
  let A : Finset ℕ := (Finset.range (p ^ a)).filter (fun r => p ^ a ∣ r * r + 1)
  let B : Finset ℕ := (Finset.range (p ^ (a + 1))).filter (fun x => p ^ (a + 1) ∣ x * x + 1)
  change B.card = A.card
  -- For each r ∈ A, there is a unique t < p such that p^(a+1) ∣ (r + t * p^a)^2 + 1.
  have hlift : ∀ r ∈ A, ∃! t : ℕ, t < p ∧ p ^ (a + 1) ∣ (r + t * p ^ a) * (r + t * p ^ a) + 1 := by
    intro r hr
    have hr_dvd : p ^ a ∣ r * r + 1 := (Finset.mem_filter.mp hr).2
    obtain ⟨q, hq⟩ := hr_dvd
    have hp_ndvd_r : ¬ p ∣ r := by
      intro hpr
      have hpr2 : p ∣ r * r := dvd_mul_of_dvd_left hpr r
      have hp1 : p ∣ r * r + 1 := dvd_trans (dvd_pow_self p (by omega)) ⟨q, hq⟩
      have : p ∣ 1 := (Nat.dvd_add_right hpr2).mp hp1
      exact hp.not_dvd_one this
    have hp_ndvd_2r : ¬ p ∣ 2 * r := fun h => by
      rcases hp.dvd_mul.mp h with h2 | hr'
      · exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
      · exact hp_ndvd_r hr'
    have h2r_ne : ((2 * r : ℕ) : ZMod p) ≠ 0 :=
      fun h0 => hp_ndvd_2r ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    let t0 : ZMod p := -((q : ZMod p)) * ((2 * r : ℕ) : ZMod p)⁻¹
    have ht_iff : ∀ t : ℕ,
        p ^ (a + 1) ∣ (r + t * p ^ a) * (r + t * p ^ a) + 1 ↔ (t : ZMod p) = t0 := by
      intro t
      have hexp : (r + t * p ^ a) * (r + t * p ^ a) + 1 =
          p ^ a * (q + 2 * r * t + t * t * p ^ a) := by
        have h1 : r * r + 1 = p ^ a * q := hq
        calc
          (r + t * p ^ a) * (r + t * p ^ a) + 1
              = (r * r + 1) + 2 * r * t * p ^ a + t * t * p ^ a * p ^ a := by ring
          _ = p ^ a * q + 2 * r * t * p ^ a + t * t * p ^ a * p ^ a := by rw [h1]
          _ = p ^ a * (q + 2 * r * t + t * t * p ^ a) := by ring
      rw [hexp, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero a hp.ne_zero),
        ← ZMod.natCast_eq_zero_iff]
      have hpaz : ((p : ZMod p) ^ a) = 0 := by
        rw [← Nat.cast_pow]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_pow_self p (by omega))
      push_cast
      rw [hpaz, mul_zero, add_zero]
      constructor
      · intro hz
        dsimp only [t0]
        have hmul : ((2 * r : ℕ) : ZMod p) * (t : ZMod p) = -(q : ZMod p) := by
          push_cast; linear_combination hz
        calc
          (t : ZMod p) = ((2 * r : ℕ) : ZMod p)⁻¹ * (((2 * r : ℕ) : ZMod p) * (t : ZMod p)) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2r_ne, one_mul]
          _ = -((q : ZMod p)) * ((2 * r : ℕ) : ZMod p)⁻¹ := by rw [hmul]; ring
      · intro hteq
        rw [hteq]
        dsimp only [t0]
        have hmul : ((2 * r : ℕ) : ZMod p) * ((2 * r : ℕ) : ZMod p)⁻¹ = 1 :=
          mul_inv_cancel₀ h2r_ne
        have : (2 : ZMod p) * (r : ZMod p) = ((2 * r : ℕ) : ZMod p) := by push_cast; rfl
        rw [this]
        linear_combination -(q : ZMod p) * hmul
    refine ⟨t0.val, ⟨t0.val_lt, (ht_iff t0.val).mpr (ZMod.natCast_zmod_val t0)⟩, ?_⟩
    rintro t ⟨htlt, htdvd⟩
    have h1 : (t : ZMod p) = t0 := (ht_iff t).mp htdvd
    have h2 : ((t : ZMod p)).val = t0.val := congr_arg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt htlt] at h2
  -- Show the projection x ↦ x % p^a is a bijection B → A.
  refine Finset.card_bij (fun x _ => x % p ^ a) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt x (pow_pos hp.pos a)), ?_⟩
    have hdvd_pa : p ^ a ∣ x * x + 1 := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ a)) hx.2
    have hmod_eq : (x % p ^ a) * (x % p ^ a) + 1 ≡ x * x + 1 [MOD p ^ a] := by
      have h1 := Nat.mod_modEq x (p ^ a)
      exact (h1.mul h1).add_right 1
    exact (Nat.ModEq.dvd_iff hmod_eq.symm (dvd_refl _)).mp hdvd_pa
  · intro x1 hx1 x2 hx2 hmod
    have hx1_lt : x1 < p ^ (a + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    have hx2_lt : x2 < p ^ (a + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
    have hx1_dvd : p ^ (a + 1) ∣ x1 * x1 + 1 := (Finset.mem_filter.mp hx1).2
    have hx2_dvd : p ^ (a + 1) ∣ x2 * x2 + 1 := (Finset.mem_filter.mp hx2).2
    set r := x1 % p ^ a
    have hr_mem : r ∈ A := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt x1 (pow_pos hp.pos a)), ?_⟩
      have hdvd_pa : p ^ a ∣ x1 * x1 + 1 := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ a)) hx1_dvd
      have hmod_eq : r * r + 1 ≡ x1 * x1 + 1 [MOD p ^ a] :=
        ((Nat.mod_modEq x1 (p ^ a)).mul (Nat.mod_modEq x1 (p ^ a))).add_right 1
      exact (Nat.ModEq.dvd_iff hmod_eq.symm (dvd_refl _)).mp hdvd_pa
    have hx1_eq : x1 = r + (x1 / p ^ a) * p ^ a := by
      have := Nat.mod_add_div x1 (p ^ a); rw [mul_comm] at this; exact this.symm
    have hx2_eq : x2 = r + (x2 / p ^ a) * p ^ a := by
      have h1 := Nat.mod_add_div x2 (p ^ a)
      have h2 : x2 % p ^ a = r := hmod.symm
      rw [h2, mul_comm] at h1
      exact h1.symm
    have ht1_lt : x1 / p ^ a < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos a)]
      simpa [pow_succ, mul_comm] using hx1_lt
    have ht2_lt : x2 / p ^ a < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos a)]
      simpa [pow_succ, mul_comm] using hx2_lt
    obtain ⟨t, -, huniq⟩ := hlift r hr_mem
    have hq1 : x1 / p ^ a = t := huniq (x1 / p ^ a) ⟨ht1_lt, hx1_eq ▸ hx1_dvd⟩
    have hq2 : x2 / p ^ a = t := huniq (x2 / p ^ a) ⟨ht2_lt, hx2_eq ▸ hx2_dvd⟩
    rw [hx1_eq, hx2_eq, hq1, hq2]
  · intro r hr
    obtain ⟨t, ⟨ht_lt, ht_dvd⟩, -⟩ := hlift r hr
    have hr_lt : r < p ^ a := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    refine ⟨r + t * p ^ a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ht_dvd⟩, ?_⟩
    · have h1 : t + 1 ≤ p := ht_lt
      calc
        r + t * p ^ a < p ^ a + t * p ^ a := by omega
        _ = (t + 1) * p ^ a := by ring
        _ ≤ p * p ^ a := Nat.mul_le_mul_right _ h1
        _ = p ^ (a + 1) := by rw [pow_succ, mul_comm]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]

private lemma rho_prime_pow_mod4_eq1 {p a : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (ha : 1 ≤ a) :
    rho (p ^ a) = 2 := by
  induction a, ha using Nat.le_induction with
  | base => simpa using rho_prime_mod4_eq1 hp hp1
  | succ a ha ih =>
    rw [rho_prime_pow_succ_of_odd hp (by omega) ha, ih]

private def r4 (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, chi4 d

private lemma r4_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    r4 (m * n) = r4 m * r4 n := by
  by_cases hm : m = 0
  · subst hm; simp [r4]
  by_cases hn : n = 0
  · subst hn; simp [r4]
  unfold r4
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1) (Nat.dvd_of_mem_divisors hp.2),
      mul_ne_zero hm hn⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_product] at hp1 hp2
    have h1m : p1.1 ∣ m := Nat.dvd_of_mem_divisors hp1.1
    have h1n : p1.2 ∣ n := Nat.dvd_of_mem_divisors hp1.2
    have h2m : p2.1 ∣ m := Nat.dvd_of_mem_divisors hp2.1
    have h2n : p2.2 ∣ n := Nat.dvd_of_mem_divisors hp2.2
    have hcop12 : Nat.Coprime p1.1 p2.2 := (hcop.coprime_dvd_left h1m).coprime_dvd_right h2n
    have hcop21 : Nat.Coprime p2.1 p1.2 := (hcop.coprime_dvd_left h2m).coprime_dvd_right h1n
    have hd1 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right ⟨p1.2, by linarith⟩
    have hd2 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right ⟨p2.2, by linarith⟩
    have hf : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
    have hp1_pos : 0 < p1.1 := Nat.pos_of_mem_divisors hp1.1
    have hs : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hf ▸ heq)
    exact Prod.ext hf hs
  · intro x hx
    have hx_dvd : x ∣ m * n := Nat.dvd_of_mem_divisors hx
    refine ⟨(Nat.gcd x m, Nat.gcd x n), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x m, hm⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x n, hn⟩⟩, ?_⟩
    have hcop_g : Nat.Coprime (Nat.gcd x m) (Nat.gcd x n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right x m)).coprime_dvd_right (Nat.gcd_dvd_right x n)
    have hd1 : Nat.gcd x m * Nat.gcd x n ∣ x :=
      hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x m) (Nat.gcd_dvd_left x n)
    have hd2 : x ∣ Nat.gcd x m * Nat.gcd x n := by
      have hxm : x ∣ Nat.gcd x m * n := by
        have hd_a : x ∣ x * n := dvd_mul_right x n
        have hd_b : x ∣ m * n := hx_dvd
        have hd_g : x ∣ Nat.gcd (x * n) (m * n) := Nat.dvd_gcd hd_a hd_b
        simpa [Nat.gcd_mul_right] using hd_g
      have hxm_eq : x = Nat.gcd x m * (x / Nat.gcd x m) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left x m)).symm
      have hd_n : x / Nat.gcd x m ∣ n := by
        have hdiv_dvd : Nat.gcd x m * (x / Nat.gcd x m) ∣ Nat.gcd x m * n := hxm_eq ▸ hxm
        exact (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hm)).ne').mp hdiv_dvd
      have hd_x : x / Nat.gcd x m ∣ x := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x m)
      have hd_gn : x / Nat.gcd x m ∣ Nat.gcd x n := Nat.dvd_gcd hd_x hd_n
      calc
        x = Nat.gcd x m * (x / Nat.gcd x m) := hxm_eq
        _ ∣ Nat.gcd x m * Nat.gcd x n := mul_dvd_mul_left _ hd_gn
    exact Nat.dvd_antisymm hd1 hd2
  · intro p _
    exact (chi4_mul p.1 p.2).symm

private def sqConvRho (n : ℕ) : ℝ :=
  ∑ k ∈ n.divisors.filter (fun k => k ^ 2 ∣ n), (rho (n / k ^ 2) : ℝ)

private lemma sqConvRho_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    sqConvRho (m * n) = sqConvRho m * sqConvRho n := by
  unfold sqConvRho
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    have h1 : p.1 ^ 2 ∣ m := hp.1.2
    have h2 : p.2 ^ 2 ∣ n := hp.2.2
    have hsq : (p.1 * p.2) ^ 2 ∣ m * n := by rw [mul_pow]; exact mul_dvd_mul h1 h2
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self _ (by norm_num)) hsq, (Nat.mul_pos hm hn).ne'⟩, hsq⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp1 hp2
    have h1m : p1.1 ∣ m := Nat.dvd_of_mem_divisors hp1.1.1
    have h1n : p1.2 ∣ n := Nat.dvd_of_mem_divisors hp1.2.1
    have h2m : p2.1 ∣ m := Nat.dvd_of_mem_divisors hp2.1.1
    have h2n : p2.2 ∣ n := Nat.dvd_of_mem_divisors hp2.2.1
    have hcop12 : Nat.Coprime p1.1 p2.2 := (hcop.coprime_dvd_left h1m).coprime_dvd_right h2n
    have hcop21 : Nat.Coprime p2.1 p1.2 := (hcop.coprime_dvd_left h2m).coprime_dvd_right h1n
    have hf : p1.1 = p2.1 := Nat.dvd_antisymm
      (hcop12.dvd_of_dvd_mul_right ⟨p1.2, by linarith⟩)
      (hcop21.dvd_of_dvd_mul_right ⟨p2.2, by linarith⟩)
    have hp1_pos : 0 < p1.1 := Nat.pos_of_mem_divisors hp1.1.1
    exact Prod.ext hf (Nat.eq_of_mul_eq_mul_left hp1_pos (hf ▸ heq))
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hk_sq : k ^ 2 ∣ m * n := hk.2
    set a := Nat.gcd k m
    set b := Nat.gcd k n
    have hk_eq : k = a * b := by
      have hk_dvd : k ∣ m * n := Nat.dvd_of_mem_divisors hk.1
      have h1 : k = Nat.gcd k (m * n) := (Nat.gcd_eq_left hk_dvd).symm
      rw [h1, hcop.gcd_mul]
    have ha_sq : a ^ 2 ∣ m := by
      have hcop_bn : Nat.Coprime (b ^ 2) m :=
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right k n)).pow_left 2
      have hmul : a ^ 2 * b ^ 2 ∣ m * n := by rw [← mul_pow, ← hk_eq]; exact hk_sq
      have ha_dvd_mn : a ^ 2 ∣ m * n := dvd_trans (dvd_mul_right _ _) hmul
      have hcop_an : Nat.Coprime (a ^ 2) n :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right k m)).pow_left 2
      exact hcop_an.dvd_of_dvd_mul_right ha_dvd_mn
    have hb_sq : b ^ 2 ∣ n := by
      have hmul : a ^ 2 * b ^ 2 ∣ m * n := by rw [← mul_pow, ← hk_eq]; exact hk_sq
      have hb_dvd_mn : b ^ 2 ∣ m * n := dvd_trans (dvd_mul_left _ _) hmul
      have hcop_bm : Nat.Coprime (b ^ 2) m :=
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right k n)).pow_left 2
      exact hcop_bm.dvd_of_dvd_mul_left hb_dvd_mn
    refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k m, hm.ne'⟩, ha_sq⟩,
      Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn.ne'⟩, hb_sq⟩⟩, hk_eq.symm⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    have h1 : p.1 ^ 2 ∣ m := hp.1.2
    have h2 : p.2 ^ 2 ∣ n := hp.2.2
    obtain ⟨m', hm'⟩ := h1
    obtain ⟨n', hn'⟩ := h2
    have hp1_pos : 0 < p.1 ^ 2 := pow_pos (Nat.pos_of_mem_divisors hp.1.1) 2
    have hp2_pos : 0 < p.2 ^ 2 := pow_pos (Nat.pos_of_mem_divisors hp.2.1) 2
    have hm'_pos : 0 < m' := by
      by_contra h0; have : m' = 0 := by omega
      subst this; simp at hm'; omega
    have hn'_pos : 0 < n' := by
      by_contra h0; have : n' = 0 := by omega
      subst this; simp at hn'; omega
    have hdiv1 : m / p.1 ^ 2 = m' := by rw [hm', Nat.mul_div_cancel_left _ hp1_pos]
    have hdiv2 : n / p.2 ^ 2 = n' := by rw [hn', Nat.mul_div_cancel_left _ hp2_pos]
    have hdiv12 : (m * n) / (p.1 * p.2) ^ 2 = m' * n' := by
      have heq : m * n = (p.1 * p.2) ^ 2 * (m' * n') := by rw [hm', hn']; ring
      have hpos12 : 0 < (p.1 * p.2) ^ 2 := by rw [mul_pow]; exact Nat.mul_pos hp1_pos hp2_pos
      rw [heq, Nat.mul_div_cancel_left _ hpos12]
    have hcop' : Nat.Coprime m' n' :=
      (hcop.coprime_dvd_left ⟨p.1 ^ 2, by rw [hm', mul_comm]⟩).coprime_dvd_right
        ⟨p.2 ^ 2, by rw [hn', mul_comm]⟩
    rw [hdiv1, hdiv2, hdiv12, rho_mul_of_coprime hm'_pos hn'_pos hcop', Nat.cast_mul]

private lemma sqConvRho_prime_pow_eq_r4 {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sqConvRho (p ^ a) = r4 (p ^ a) := by
  have hr4 : r4 (p ^ a) = ∑ j ∈ Finset.range (a + 1), chi4 (p ^ j) := by
    unfold r4
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    rfl
  have hsq : sqConvRho (p ^ a) = ∑ j ∈ Finset.range (a / 2 + 1), (rho (p ^ (a - 2 * j)) : ℝ) := by
    unfold sqConvRho
    refine Finset.sum_bij (fun k _ => Nat.factorization k p) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      have hk_dvd : k ∣ p ^ a := Nat.dvd_of_mem_divisors hk.1
      obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk_dvd
      rw [hp.factorization_pow, Finsupp.single_eq_same, Finset.mem_range]
      have h2j : p ^ (2 * j) ∣ p ^ a := by rw [pow_mul']; exact hk.2
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2j
      omega
    · intro k1 hk1 k2 hk2 heq
      obtain ⟨j1, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk1).1)
      obtain ⟨j2, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk2).1)
      simp [hp.factorization_pow] at heq
      rw [heq]
    · intro j hj
      rw [Finset.mem_range] at hj
      have h2j : 2 * j ≤ a := by omega
      refine ⟨p ^ j, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero a hp.ne_zero⟩, ?_⟩, ?_⟩
      · rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p h2j
      · simp [hp.factorization_pow]
    · intro k hk
      obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)
      have h2j : 2 * j ≤ a := by
        have h := (Finset.mem_filter.mp hk).2
        rw [← pow_mul, mul_comm] at h
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h
      rw [hp.factorization_pow, Finsupp.single_eq_same, ← pow_mul, mul_comm j 2,
        Nat.pow_div h2j hp.pos]
  rw [hr4, hsq]
  by_cases hp2 : p = 2
  · subst hp2
    have hchi2 : ∀ j, chi4 (2 ^ j) = if j = 0 then 1 else 0 := by
      intro j; cases j with
      | zero => simp [chi4]
      | succ j =>
        have : 2 ^ (j + 1) % 2 = 0 := by rw [pow_succ]; omega
        simp [chi4, this]
    have hsum_r4 : ∑ j ∈ Finset.range (a + 1), chi4 (2 ^ j) = 1 := by
      rw [Finset.sum_congr rfl (fun j _ => hchi2 j)]
      simp
    rw [hsum_r4]
    have honly : ∑ j ∈ Finset.range (a / 2 + 1), (rho (2 ^ (a - 2 * j)) : ℝ) =
        (rho (2 ^ (a - 2 * (a / 2))) : ℝ) := by
      rw [Finset.sum_eq_single (a / 2)]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hge2 : 2 ≤ a - 2 * j := by omega
        rw [rho_two_pow_ge_two hge2, Nat.cast_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    rw [honly]
    have hrem : a - 2 * (a / 2) = 0 ∨ a - 2 * (a / 2) = 1 := by omega
    rcases hrem with h | h <;> rw [h]
    · simp [rho_one]
    · simp [rho_two]
  · have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
      have h2 : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact absurd rfl hp2
        · exact h
      omega
    rcases hodd with hp1 | hp3
    · have hchi1 : ∀ j, chi4 (p ^ j) = 1 := by
        intro j
        induction j with
        | zero => simp [chi4]
        | succ j ih =>
          rw [pow_succ, chi4_mul, ih, one_mul]
          unfold chi4
          have h2 : p % 2 ≠ 0 := by omega
          simp [h2, hp1]
      rw [Finset.sum_congr rfl (fun j _ => hchi1 j)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hterm : ∀ j ∈ Finset.range (a / 2 + 1),
          (rho (p ^ (a - 2 * j)) : ℝ) = if 2 * j = a then 1 else 2 := by
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases heq : 2 * j = a
        · rw [show a - 2 * j = 0 by omega, pow_zero, rho_one]; simp [heq]
        · have h1 : 1 ≤ a - 2 * j := by omega
          rw [rho_prime_pow_mod4_eq1 hp hp1 h1]; simp [heq]
      rw [Finset.sum_congr rfl hterm]
      rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hdiv : (m + m) / 2 = m := by omega
        rw [hdiv, Finset.sum_range_succ]
        have hlt : ∀ j ∈ Finset.range m, (if 2 * j = m + m then (1 : ℝ) else 2) = 2 := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hne : 2 * j ≠ m + m := by omega
          simp [hne]
        have hlast : (if 2 * m = m + m then (1 : ℝ) else 2) = 1 := by
          have heq : 2 * m = m + m := by omega
          simp [heq]
        rw [Finset.sum_congr rfl hlt, hlast]
        simp; ring
      · have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv]
        have hlt : ∀ j ∈ Finset.range (m + 1), (if 2 * j = 2 * m + 1 then (1 : ℝ) else 2) = 2 := by
          intro j _
          have hne : 2 * j ≠ 2 * m + 1 := by omega
          simp [hne]
        rw [Finset.sum_congr rfl hlt]
        simp; ring
    · have hchi3 : ∀ j, chi4 (p ^ j) = (-1 : ℝ) ^ j := by
        intro j
        induction j with
        | zero => simp [chi4]
        | succ j ih =>
          rw [pow_succ, chi4_mul, ih]
          have hcp : chi4 p = -1 := by
            unfold chi4
            have h2 : p % 2 ≠ 0 := by omega
            have h1 : p % 4 ≠ 1 := by omega
            simp [h2, h1]
          rw [hcp, pow_succ]
      rw [Finset.sum_congr rfl (fun j _ => hchi3 j)]
      have hterm : ∀ j ∈ Finset.range (a / 2 + 1),
          (rho (p ^ (a - 2 * j)) : ℝ) = if 2 * j = a then 1 else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases heq : 2 * j = a
        · rw [show a - 2 * j = 0 by omega, pow_zero, rho_one]; simp [heq]
        · have h1 : 1 ≤ a - 2 * j := by omega
          rw [rho_prime_pow_mod4_eq3 hp hp3 h1]; simp [heq]
      rw [Finset.sum_congr rfl hterm]
      rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hdiv : (m + m) / 2 = m := by omega
        rw [hdiv, Finset.sum_range_succ]
        have hlt : ∀ j ∈ Finset.range m, (if 2 * j = m + m then (1 : ℝ) else 0) = 0 := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hne : 2 * j ≠ m + m := by omega
          simp [hne]
        have hlast : (if 2 * m = m + m then (1 : ℝ) else 0) = 1 := by
          have heq : 2 * m = m + m := by omega
          simp [heq]
        rw [Finset.sum_congr rfl hlt, hlast, Finset.sum_const_zero, zero_add]
        have halt : ∀ k : ℕ, ∑ j ∈ Finset.range (k + k + 1), (-1 : ℝ) ^ j = 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [show k + 1 + (k + 1) + 1 = (k + k + 1) + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ihk]
            have h1 : (-1 : ℝ) ^ (k + k + 1) = -1 := by
              rw [pow_succ, show k + k = 2 * k by ring, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (k + k + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
            rw [h1, h2]; ring
        exact (halt m).symm
      · have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv]
        have hlt : ∀ j ∈ Finset.range (m + 1), (if 2 * j = 2 * m + 1 then (1 : ℝ) else 0) = 0 := by
          intro j _
          have hne : 2 * j ≠ 2 * m + 1 := by omega
          simp [hne]
        rw [Finset.sum_congr rfl hlt, Finset.sum_const_zero]
        have halt : ∀ k : ℕ, ∑ j ∈ Finset.range (2 * k + 1 + 1), (-1 : ℝ) ^ j = 0 := by
          intro k
          induction k with
          | zero => simp [Finset.sum_range_succ]
          | succ k ihk =>
            rw [show 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ihk]
            have h1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
              rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1 + 1) = -1 := by rw [pow_succ, h1]; norm_num
            rw [h1, h2]; ring
        exact (halt m).symm

private lemma sqConvRho_eq_r4 {n : ℕ} (hn : 1 ≤ n) : sqConvRho n = r4 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      simp only [sqConvRho, r4, Nat.divisors_one, Finset.sum_singleton, chi4]
      rw [Finset.filter_true_of_mem (by simp), Finset.sum_singleton]
      simp [rho_one]
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      set p := n.minFac
      set e := n.factorization p
      set m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have he_pos : 1 ≤ e := by
        have hdvd : p ∣ n := Nat.minFac_dvd n
        exact Nat.pos_of_ne_zero (by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hcop : Nat.Coprime (p ^ e) m := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp (by omega)
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc
          m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt hm_pos
          _ = n := hn_eq.symm
      rw [hn_eq, sqConvRho_mul_of_coprime (pow_pos hp.pos e) hm_pos hcop,
        r4_mul_of_coprime hcop, sqConvRho_prime_pow_eq_r4 hp e, ih m hm_lt hm_pos]

private lemma rho_le_r4 {n : ℕ} (hn : 1 ≤ n) : (rho n : ℝ) ≤ r4 n := by
  rw [← sqConvRho_eq_r4 hn]
  unfold sqConvRho
  have h1mem : 1 ∈ n.divisors.filter (fun k => k ^ 2 ∣ n) := by
    rw [Finset.mem_filter]
    exact ⟨Nat.one_mem_divisors.mpr (by omega), by simp⟩
  have hle := Finset.single_le_sum (f := fun k => (rho (n / k ^ 2) : ℝ))
    (fun k _ => Nat.cast_nonneg _) h1mem
  simpa using hle

private lemma rho_eq_sum_moebius_r4 {d : ℕ} (hd : 1 ≤ d) :
    (rho d : ℝ) =
      ∑ k ∈ d.divisors.filter (fun k => k ^ 2 ∣ d),
        (ArithmeticFunction.moebius k : ℝ) * r4 (d / k ^ 2) := by
  have hrhs :
      ∑ k ∈ d.divisors.filter (fun k => k ^ 2 ∣ d),
        (ArithmeticFunction.moebius k : ℝ) * r4 (d / k ^ 2) =
      ∑ k ∈ d.divisors.filter (fun k => k ^ 2 ∣ d),
        ∑ j ∈ (d / k ^ 2).divisors.filter (fun j => j ^ 2 ∣ d / k ^ 2),
          (ArithmeticFunction.moebius k : ℝ) * (rho ((d / k ^ 2) / j ^ 2) : ℝ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_sq : k ^ 2 ∣ d := (Finset.mem_filter.mp hk).2
    have hdk_pos : 1 ≤ d / k ^ 2 := by
      obtain ⟨q, hq⟩ := hk_sq
      have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; omega
      have hkpos : 0 < k ^ 2 := pow_pos (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1) 2
      rw [hq, Nat.mul_div_cancel_left _ hkpos]; omega
    rw [← sqConvRho_eq_r4 hdk_pos, sqConvRho, Finset.mul_sum]
  rw [hrhs]
  -- Reindex pairs (k, j) by m = k * j with m^2 ∣ d and k ∣ m
  let M : Finset ℕ := d.divisors.filter (fun m => m ^ 2 ∣ d)
  have hswap :
      ∑ k ∈ M, ∑ j ∈ (d / k ^ 2).divisors.filter (fun j => j ^ 2 ∣ d / k ^ 2),
        (ArithmeticFunction.moebius k : ℝ) * (rho ((d / k ^ 2) / j ^ 2) : ℝ) =
      ∑ m ∈ M, (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) * (rho (d / m ^ 2) : ℝ) := by
    rw [Finset.sum_sigma', Finset.sum_congr rfl (fun m _ => Finset.sum_mul _ _ _), Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_sigma, M, Finset.mem_filter] at hp ⊢
      have hk_sq : k ^ 2 ∣ d := hp.1.2
      have hj_sq : j ^ 2 ∣ d / k ^ 2 := hp.2.2
      have hkj_sq : (k * j) ^ 2 ∣ d := by
        obtain ⟨q, hq⟩ := hj_sq
        have h1 : d = k ^ 2 * (d / k ^ 2) := (Nat.mul_div_cancel' hk_sq).symm
        exact ⟨q, by rw [h1, hq]; ring⟩
      have hkj_pos : 0 < k * j :=
        Nat.mul_pos (Nat.pos_of_mem_divisors hp.1.1) (Nat.pos_of_mem_divisors hp.2.1)
      refine ⟨⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self _ (by norm_num)) hkj_sq, by omega⟩,
        hkj_sq⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right k j, hkj_pos.ne'⟩⟩
    · rintro ⟨k1, j1⟩ hp1 ⟨k2, j2⟩ hp2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have hk1 : k1 = k2 := heq.2
      subst hk1
      simp only [Finset.mem_sigma, M, Finset.mem_filter] at hp1
      have hk1_pos : 0 < k1 := Nat.pos_of_mem_divisors hp1.1.1
      have hj : j1 = j2 := Nat.eq_of_mul_eq_mul_left hk1_pos heq.1
      subst hj; rfl
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, M, Finset.mem_filter] at hmk
      have hk_dvd_m : k ∣ m := Nat.dvd_of_mem_divisors hmk.2
      have hm_sq : m ^ 2 ∣ d := hmk.1.2
      obtain ⟨j, hj⟩ := hk_dvd_m
      have hm_pos : 0 < m := Nat.pos_of_mem_divisors hmk.1.1
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hmk.2
      have hj_pos : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        subst this; simp at hj; omega
      have hk_sq : k ^ 2 ∣ d := dvd_trans (pow_dvd_pow_of_dvd ⟨j, hj⟩ 2) hm_sq
      have hj_sq : j ^ 2 ∣ d / k ^ 2 := by
        obtain ⟨q, hq⟩ := hm_sq
        have h1 : d = k ^ 2 * (j ^ 2 * q) := by rw [hq, hj]; ring
        exact ⟨q, by rw [h1, Nat.mul_div_cancel_left _ (pow_pos hk_pos 2)]⟩
      have hdk_ne : d / k ^ 2 ≠ 0 := by
        obtain ⟨q, hq⟩ := hj_sq
        have h1 : d = k ^ 2 * (d / k ^ 2) := (Nat.mul_div_cancel' hk_sq).symm
        intro h0; rw [h0, mul_zero] at h1; omega
      refine ⟨⟨k, j⟩, ?_, by simp [hj]⟩
      simp only [Finset.mem_sigma, M, Finset.mem_filter]
      exact ⟨⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self _ (by norm_num)) hk_sq, by omega⟩, hk_sq⟩,
        ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self _ (by norm_num)) hj_sq, hdk_ne⟩, hj_sq⟩⟩
    · rintro ⟨k, j⟩ _
      dsimp only
      rw [Nat.div_div_eq_div_mul, ← mul_pow]
  rw [hswap]
  have h1mem : 1 ∈ M := by
    have hdne : d ≠ 0 := by omega
    simp [M, Nat.one_mem_divisors.mpr hdne]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro m hm hm1
    have hmu : ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ) = 0 := by
      have h1 : (∑ k ∈ m.divisors, ArithmeticFunction.moebius k : ℤ) = 0 := by
        have hz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
            (1 : ArithmeticFunction ℤ) m := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hz
        simp only [hm1, ↓reduceIte] at hz
        have hsum : ∑ x ∈ m.divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
            ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
          apply Finset.sum_congr rfl
          intro k hk
          have hdiv_ne : m / k ≠ 0 := by
            have hk_dvd := Nat.dvd_of_mem_divisors hk
            have hm_pos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
            exact (Nat.div_pos (Nat.le_of_dvd hm_pos hk_dvd) (Nat.pos_of_mem_divisors hk)).ne'
          simp [ArithmeticFunction.zeta_apply, hdiv_ne]
        rw [hsum] at hz
        exact hz
      exact_mod_cast h1
    rw [hmu, zero_mul]
  · intro hnot; exact absurd h1mem hnot

/-! ### Part 3: Elementary summation bounds on `r4` and `rho` -/

private lemma sum_r4_Icc_le (M : ℕ) :
    0 ≤ ∑ m ∈ Finset.Icc 1 M, r4 m ∧ ∑ m ∈ Finset.Icc 1 M, r4 m ≤ 4 * (M : ℝ) := by
  constructor
  · apply Finset.sum_nonneg
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    exact le_trans (Nat.cast_nonneg _) (rho_le_r4 hm1)
  · by_cases hM0 : M = 0
    · subst hM0; simp
    · set s := Nat.sqrt M
      -- Double sum: ∑_{m=1}^M r4 m = ∑_{a*b ≤ M} chi4 b
      have hdouble :
          ∑ m ∈ Finset.Icc 1 M, r4 m =
            ∑ a ∈ Finset.Icc 1 s, ∑ b ∈ Finset.Icc 1 (M / a), chi4 b +
            ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M / b : ℕ) : ℝ) -
            (s : ℝ) * ∑ b ∈ Finset.Icc 1 s, chi4 b := by
        -- Prove via the hyperbola partition of {(a, b) | 1 ≤ a, 1 ≤ b, a * b ≤ M}
        let P : Finset (ℕ × ℕ) :=
          (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 * p.2 ≤ M)
        let P1 : Finset (ℕ × ℕ) := P.filter (fun p => p.1 ≤ s)
        let P2 : Finset (ℕ × ℕ) := P.filter (fun p => s < p.1)
        have hP_sum : ∑ m ∈ Finset.Icc 1 M, r4 m = ∑ p ∈ P, chi4 p.2 := by
          unfold r4
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => (x.1 / x.2, x.2)) ?_ ?_ ?_ ?_
          · rintro ⟨m, b⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_Icc, P, Finset.mem_filter,
              Finset.mem_product] at hx ⊢
            have hb_dvd : b ∣ m := Nat.dvd_of_mem_divisors hx.2
            have hb_pos : 0 < b := Nat.pos_of_mem_divisors hx.2
            have hb_le : b ≤ m := Nat.le_of_dvd (by omega) hb_dvd
            have hq_pos : 1 ≤ m / b := Nat.div_pos hb_le hb_pos
            have hmul : (m / b) * b = m := Nat.div_mul_cancel hb_dvd
            exact ⟨⟨⟨hq_pos, le_trans (Nat.div_le_self m b) hx.1.2⟩, ⟨hb_pos, le_trans hb_le hx.1.2⟩⟩,
              hmul.symm ▸ hx.1.2⟩
          · rintro ⟨m1, b1⟩ hx1 ⟨m2, b2⟩ hx2 heq
            simp only [Prod.mk.injEq] at heq
            obtain ⟨hq, rfl⟩ := heq
            simp only [Finset.mem_sigma] at hx1 hx2
            have h1 : (m1 / b1) * b1 = m1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx1.2)
            have h2 : (m2 / b1) * b1 = m2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx2.2)
            have hm : m1 = m2 := by rw [← h1, ← h2, hq]
            subst hm; rfl
          · rintro ⟨a, b⟩ hp
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            refine ⟨⟨a * b, b⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_Icc]
              exact ⟨⟨by nlinarith [hp.1.1.1, hp.1.2.1], hp.2⟩,
                Nat.mem_divisors.mpr ⟨dvd_mul_left b a, by nlinarith [hp.1.1.1, hp.1.2.1]⟩⟩
            · simp [Nat.mul_div_cancel a (by omega : 0 < b)]
          · intro _ _; rfl
        have hP_split : ∑ p ∈ P, chi4 p.2 = ∑ p ∈ P1, chi4 p.2 + ∑ p ∈ P2, chi4 p.2 := by
          have hdisj : Disjoint P1 P2 := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          have hunion : P1 ∪ P2 = P := by
            ext p
            simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro h; by_cases hs : p.1 ≤ s; exact Or.inl ⟨h, hs⟩; exact Or.inr ⟨h, by omega⟩
          rw [← Finset.sum_union hdisj, hunion]
        have hP1 : ∑ p ∈ P1, chi4 p.2 =
            ∑ a ∈ Finset.Icc 1 s, ∑ b ∈ Finset.Icc 1 (M / a), chi4 b := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨a, b⟩ hp
            simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_sigma] at hp ⊢
            exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩⟩
          · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simpa using h
          · rintro ⟨a, b⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
            have hab : a * b ≤ M := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hx.2.2; linarith
            have hsM : s ≤ M := Nat.sqrt_le_self M
            refine ⟨(a, b), ?_, rfl⟩
            simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨hx.1.1, le_trans hx.1.2 hsM⟩, ⟨hx.2.1, le_trans (Nat.le_mul_of_pos_left b (by omega)) hab⟩⟩,
              hab⟩, hx.1.2⟩
          · intro _ _; rfl
        have hP2 : ∑ p ∈ P2, chi4 p.2 =
            ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M / b : ℕ) : ℝ) -
              (s : ℝ) * ∑ b ∈ Finset.Icc 1 s, chi4 b := by
          have hP2_eq : ∑ p ∈ P2, chi4 p.2 =
              ∑ b ∈ Finset.Icc 1 s, ∑ _a ∈ Finset.Icc (s + 1) (M / b), chi4 b := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · rintro ⟨a, b⟩ hp
              simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                Finset.mem_sigma] at hp ⊢
              have hbs : b ≤ s := by
                by_contra hgt
                have h1 : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul hp.2 (by omega)
                have h2 : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt M
                omega
              exact ⟨⟨hp.1.1.2.1, hbs⟩, ⟨hp.2, (Nat.le_div_iff_mul_le (by omega)).mpr hp.1.2⟩⟩
            · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              exact Prod.ext h.2 h.1
            · rintro ⟨b, a⟩ hx
              simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
              have hab : a * b ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp hx.2.2
              have hsM : s ≤ M := Nat.sqrt_le_self M
              refine ⟨(a, b), ?_, rfl⟩
              simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨⟨⟨by omega, le_trans (Nat.le_mul_of_pos_right a (by omega)) hab⟩,
                ⟨hx.1.1, le_trans hx.1.2 hsM⟩⟩, hab⟩, by omega⟩
            · intro _ _; rfl
          rw [hP2_eq]
          have hinner : ∀ b ∈ Finset.Icc 1 s,
              ∑ _a ∈ Finset.Icc (s + 1) (M / b), chi4 b =
                chi4 b * ((M / b : ℕ) : ℝ) - (s : ℝ) * chi4 b := by
            intro b hb
            rw [Finset.mem_Icc] at hb
            have hs_le : s ≤ M / b := by
              rw [Nat.le_div_iff_mul_le (by omega)]
              calc
                s * b ≤ s * s := Nat.mul_le_mul_left s hb.2
                _ ≤ M := Nat.sqrt_le M
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hsub : M / b + 1 - (s + 1) = M / b - s := by omega
            rw [hsub, Nat.cast_sub hs_le]
            ring
          rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hP_sum, hP_split, hP1, hP2]
        ring
      rw [hdouble]
      have hterm1 : ∑ a ∈ Finset.Icc 1 s, ∑ b ∈ Finset.Icc 1 (M / a), chi4 b ≤ (s : ℝ) := by
        calc
          ∑ a ∈ Finset.Icc 1 s, ∑ b ∈ Finset.Icc 1 (M / a), chi4 b
              ≤ ∑ _a ∈ Finset.Icc 1 s, (1 : ℝ) := Finset.sum_le_sum fun a _ => (sum_chi4_Icc_bounds _).2
          _ = (s : ℝ) := by simp
      have hterm2 : ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M / b : ℕ) : ℝ) ≤ (M : ℝ) + (s : ℝ) := by
        have hdiff : ∑ b ∈ Finset.Icc 1 s, chi4 b * (((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ)) ≤ (s : ℝ) := by
          calc
            ∑ b ∈ Finset.Icc 1 s, chi4 b * (((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ))
                ≤ ∑ _b ∈ Finset.Icc 1 s, (1 : ℝ) := by
                  apply Finset.sum_le_sum
                  intro b hb
                  have hb1 : 0 < b := by have := (Finset.mem_Icc.mp hb).1; omega
                  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
                  have h1 : (M : ℝ) / (b : ℝ) - 1 ≤ ((M / b : ℕ) : ℝ) := by
                    have hlt : M < (M / b + 1) * b := by
                      have := Nat.lt_div_mul_add (a := M) hb1; linarith
                    have hlt_r : (M : ℝ) < (((M / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
                    rw [sub_le_iff_le_add, div_le_iff₀ hbpos]; linarith
                  have h2 : ((M / b : ℕ) : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
                    have hle : (M / b) * b ≤ M := Nat.div_mul_le_self M b
                    have hle_r : ((M / b : ℕ) : ℝ) * (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
                    exact (le_div_iff₀ hbpos).mpr hle_r
                  have habs : |((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ)| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith
                  calc
                    chi4 b * (((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ))
                        ≤ |chi4 b * (((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ))| := le_abs_self _
                    _ = |chi4 b| * |((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ)| := abs_mul _ _
                    _ ≤ 1 * 1 := mul_le_mul (abs_chi4_le_one b) habs (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
            _ = (s : ℝ) := by simp
        have hmain : ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M : ℝ) / (b : ℝ)) ≤ (M : ℝ) := by
          have h1 : ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M : ℝ) / (b : ℝ)) =
              (M : ℝ) * ∑ b ∈ Finset.Icc 1 s, chi4 b / (b : ℝ) := by
            rw [Finset.mul_sum]; congr 1; ext b; ring
          rw [h1]
          nlinarith [(sum_chi4_div_bounds s).2, Nat.cast_nonneg (α := ℝ) M]
        have hsum_eq : ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M / b : ℕ) : ℝ) =
            ∑ b ∈ Finset.Icc 1 s, chi4 b * ((M : ℝ) / (b : ℝ)) +
            ∑ b ∈ Finset.Icc 1 s, chi4 b * (((M / b : ℕ) : ℝ) - (M : ℝ) / (b : ℝ)) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext b; ring
        linarith
      have hterm3 : 0 ≤ (s : ℝ) * ∑ b ∈ Finset.Icc 1 s, chi4 b :=
        mul_nonneg (Nat.cast_nonneg _) (sum_chi4_Icc_bounds s).1
      have hs_le_M : (s : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sqrt_le_self M)
      linarith

private lemma log_div_antitone_ge_three {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log (b : ℝ) / (b : ℝ) ≤ Real.log (a : ℝ) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hlog_ge_one : 1 ≤ Real.log (a : ℝ) := by
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h1 : Real.exp 1 ≤ (a : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) ha3
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog_diff : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (a : ℝ) := by
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have heq : (b : ℝ) / (a : ℝ) - 1 = ((b : ℝ) - (a : ℝ)) / (a : ℝ) := by field_simp [ha_pos.ne']
    linarith
  rw [div_le_div_iff₀ hb_pos ha_pos]
  have hmul : (a : ℝ) * (Real.log (b : ℝ) - Real.log (a : ℝ)) ≤ (b : ℝ) - (a : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_diff ha_pos.le
    rwa [mul_div_cancel₀ _ ha_pos.ne'] at this
  nlinarith

private lemma abs_sum_chi4_log_div_le (M : ℕ) :
    |∑ b ∈ Finset.Icc 1 M, chi4 b * (Real.log (b : ℝ) / (b : ℝ))| ≤ 1 := by
  rw [sum_chi4_mul_eq_alt]
  set K := (M + 1) / 2
  cases K with
  | zero => simp
  | succ K =>
    rw [Finset.sum_range_succ']
    have h0 : (-1 : ℝ) ^ 0 * (Real.log ((2 * 0 + 1 : ℕ) : ℝ) / ((2 * 0 + 1 : ℕ) : ℝ)) = 0 := by
      norm_num [Real.log_one]
    rw [h0, add_zero]
    have hshift :
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) * (Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ)) =
        -(∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (Real.log ((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 3 : ℕ) : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      ring
    rw [hshift, abs_neg]
    have hbnd := alternating_antitone_sum_bounds
      (f := fun k => Real.log ((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 3 : ℕ) : ℝ))
      (fun k => div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k + 3))) (by positivity))
      (fun k => log_div_antitone_ge_three (by omega) (by omega))
      K
    rw [abs_of_nonneg hbnd.1]
    have hlog3 : Real.log (3 : ℝ) / (3 : ℝ) ≤ 1 := by
      have : Real.log (3 : ℝ) ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    exact le_trans hbnd.2 (by simpa using hlog3)

private noncomputable def harmErr (K : ℕ) : ℝ :=
  (∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ)) - Real.log (K : ℝ)

private lemma harmErr_step {K : ℕ} (hK : 1 ≤ K) :
    0 ≤ harmErr K - harmErr (K + 1) ∧
      harmErr K - harmErr (K + 1) ≤ (1 : ℝ) / (K : ℝ) - (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
  unfold harmErr
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_sub : Real.log ((K + 1 : ℕ) : ℝ) - Real.log (K : ℝ) = Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) :=
    (Real.log_div hK1pos.ne' hKpos.ne').symm
  have hhi : Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ (1 : ℝ) / (K : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hK1pos hKpos)
    have heq : ((K + 1 : ℕ) : ℝ) / (K : ℝ) - 1 = (1 : ℝ) / (K : ℝ) := by
      push_cast; field_simp [hKpos.ne']; ring
    linarith
  have hlo : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hK1pos hKpos)
    have heq : 1 - (((K + 1 : ℕ) : ℝ) / (K : ℝ))⁻¹ = (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hKpos.ne', hK1pos.ne']; ring
    linarith
  constructor <;> linarith

private lemma harmErr_diff_bounds {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    0 ≤ harmErr K - harmErr M ∧ harmErr K - harmErr M ≤ (1 : ℝ) / (K : ℝ) := by
  induction M, hKM using Nat.le_induction with
  | base => simp
  | succ M hKM ih =>
    have hst := harmErr_step (le_trans hK hKM)
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Better: track telescoping bound harmErr K - harmErr M ≤ 1/K - 1/M directly!
    suffices htel : ∀ N, K ≤ N → 0 ≤ harmErr K - harmErr N ∧
        harmErr K - harmErr N ≤ (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (N : ℝ) by
      have h := htel (M + 1) (Nat.le_succ_of_le hKM)
      exact ⟨h.1, le_trans h.2 (by linarith [show (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) by positivity])⟩
    intro N hKN
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ihN =>
      have hs := harmErr_step (le_trans hK hKN)
      exact ⟨by linarith [ihN.1, hs.1], by linarith [ihN.2, hs.2]⟩

private lemma harmErr_bounds {M : ℕ} (hM : 1 ≤ M) : 0 ≤ harmErr M ∧ harmErr M ≤ 1 := by
  have h1 : harmErr 1 = 1 := by simp [harmErr]
  have hd := harmErr_diff_bounds (K := 1) (M := M) le_rfl hM
  rw [h1] at hd
  have hnonneg : 0 ≤ harmErr M := by
    -- By induction on M, harmErr M ≥ 0 since harmErr 1 = 1 and each step drops by ≤ 1/K - 1/(K+1),
    -- so harmErr M ≥ 1 - (1 - 1/M) = 1/M ≥ 0!
    linarith [hd.2]
  exact ⟨hnonneg, by linarith [hd.1]⟩

private lemma abs_sum_r4_div_sub {M : ℕ} (hM : 1 ≤ M) :
    |∑ m ∈ Finset.Icc 1 M, r4 m / (m : ℝ) - (π / 4) * Real.log (M : ℝ)| ≤ 12 := by
  -- Swap sums: ∑_{m=1}^M r4 m / m = ∑_{b=1}^M (chi4 b / b) * H_{M / b}
  have hswap :
      ∑ m ∈ Finset.Icc 1 M, r4 m / (m : ℝ) =
        ∑ b ∈ Finset.Icc 1 M, (chi4 b / (b : ℝ)) * (∑ a ∈ Finset.Icc 1 (M / b), (1 : ℝ) / (a : ℝ)) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, r4 m / (m : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, ∑ b ∈ m.divisors, chi4 b / (m : ℝ) := by
      apply Finset.sum_congr rfl; intro m _; unfold r4; rw [Finset.sum_div]
    have h2 : ∑ b ∈ Finset.Icc 1 M, (chi4 b / (b : ℝ)) * (∑ a ∈ Finset.Icc 1 (M / b), (1 : ℝ) / (a : ℝ)) =
        ∑ b ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 (M / b), chi4 b / ((a * b : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      push_cast; ring
    rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
      have hb_dvd := Nat.dvd_of_mem_divisors hx.2
      have hb_pos := Nat.pos_of_mem_divisors hx.2
      have hb_le := Nat.le_of_dvd (by omega) hb_dvd
      refine ⟨⟨hb_pos, le_trans hb_le hx.1.2⟩, ⟨Nat.div_pos hb_le hb_pos, ?_⟩⟩
      exact Nat.div_le_div_right hx.1.2
    · rintro ⟨m1, b1⟩ hx1 ⟨m2, b2⟩ hx2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, hq⟩ := heq
      simp only [Finset.mem_sigma] at hx1 hx2
      have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx1.2)
      have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx2.2)
      have hm : m1 = m2 := by rw [← h1, ← h2, hq]
      subst hm; rfl
    · rintro ⟨b, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
      have hab : a * b ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp hx.2.2
      refine ⟨⟨a * b, b⟩, ?_, by simp [Nat.mul_div_cancel a (by omega : 0 < b)]⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨by nlinarith [hx.1.1, hx.2.1], hab⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left b a, by nlinarith [hx.1.1, hx.2.1]⟩⟩
    · rintro ⟨m, b⟩ hx
      simp only [Finset.mem_sigma] at hx
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx.2)]
  rw [hswap]
  -- Decompose H_{M/b} = log M - log b + log((M/b) / (M/b_real)) + harmErr M + (harmErr (M/b) - harmErr M)
  have hdecomp : ∀ b ∈ Finset.Icc 1 M,
      (chi4 b / (b : ℝ)) * (∑ a ∈ Finset.Icc 1 (M / b), (1 : ℝ) / (a : ℝ)) =
        (chi4 b / (b : ℝ)) * Real.log (M : ℝ)
        - chi4 b * (Real.log (b : ℝ) / (b : ℝ))
        + (chi4 b / (b : ℝ)) * (Real.log ((M / b : ℕ) : ℝ) - Real.log ((M : ℝ) / (b : ℝ)))
        + harmErr M * (chi4 b / (b : ℝ))
        + (chi4 b / (b : ℝ)) * (harmErr (M / b) - harmErr M) := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hH : ∑ a ∈ Finset.Icc 1 (M / b), (1 : ℝ) / (a : ℝ) =
        Real.log ((M / b : ℕ) : ℝ) + harmErr (M / b) := by
      unfold harmErr; ring
    rw [hH, Real.log_div hMpos.ne' hbpos.ne']
    ring
  rw [Finset.sum_congr rfl hdecomp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  -- Bound each of the 5 terms!
  -- Term 1: |(∑ chi4 b / b) * log M - (π/4) * log M| ≤ (1/M) * log M ≤ 1
  have ht1 : |(∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ)) * Real.log (M : ℝ) - (π / 4) * Real.log (M : ℝ)| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hM))]
    have h1 := abs_sum_chi4_div_sub_pi_div_four hM
    have h2 : Real.log (M : ℝ) ≤ (M : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))) (by linarith)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      |∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ) - π / 4| * Real.log (M : ℝ)
          ≤ (1 / (M : ℝ)) * (M : ℝ) :=
            mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hM)) (by positivity)
      _ = 1 := by field_simp [hMpos.ne']
  -- Term 2: |∑ chi4 b * (log b / b)| ≤ 1
  have ht2 : |∑ b ∈ Finset.Icc 1 M, chi4 b * (Real.log (b : ℝ) / (b : ℝ))| ≤ 1 :=
    abs_sum_chi4_log_div_le M
  -- Helper: for 1 ≤ b ≤ M, M / b ≥ (M : ℝ) / (2 * b)
  have hdiv_ge : ∀ b ∈ Finset.Icc 1 M, (M : ℝ) / (2 * (b : ℝ)) ≤ ((M / b : ℕ) : ℝ) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hq1 : 1 ≤ M / b := Nat.div_pos hb.2 (by omega)
    have hlt : M < (M / b + 1) * b := by
      have := Nat.lt_div_mul_add (a := M) (by omega : 0 < b)
      linarith
    have hle : M ≤ 2 * (M / b) * b := by nlinarith
    have hle_r : (M : ℝ) ≤ 2 * ((M / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hle
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ (by positivity : 0 < 2 * (b : ℝ))]
    linarith
  -- Term 3: |∑ (chi4 b / b) * (log (M/b) - log (M/b_real))| ≤ 2
  have ht3 : |∑ b ∈ Finset.Icc 1 M, (chi4 b / (b : ℝ)) *
      (Real.log ((M / b : ℕ) : ℝ) - Real.log ((M : ℝ) / (b : ℝ)))| ≤ 2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ b ∈ Finset.Icc 1 M, |(chi4 b / (b : ℝ)) * (Real.log ((M / b : ℕ) : ℝ) - Real.log ((M : ℝ) / (b : ℝ)))|
          ≤ ∑ _b ∈ Finset.Icc 1 M, (2 / (M : ℝ)) := by
            apply Finset.sum_le_sum
            intro b hb
            have hb_mem := Finset.mem_Icc.mp hb
            have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
            have hq_pos : (0 : ℝ) < ((M / b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hb_mem.2 (by omega))
            have hfl_le : ((M / b : ℕ) : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
              have hle : (M / b) * b ≤ M := Nat.div_mul_le_self M b
              have hle_r : ((M / b : ℕ) : ℝ) * (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
              exact (le_div_iff₀ hbpos).mpr hle_r
            have hfl_gt : (M : ℝ) / (b : ℝ) - 1 < ((M / b : ℕ) : ℝ) := by
              have hlt : M < (M / b + 1) * b := by
                have := Nat.lt_div_mul_add (a := M) (by omega : 0 < b); linarith
              have hlt_r : (M : ℝ) < (((M / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
              rw [sub_lt_iff_lt_add, div_lt_iff₀ hbpos]; linarith
            have hlog_err : |Real.log ((M / b : ℕ) : ℝ) - Real.log ((M : ℝ) / (b : ℝ))| ≤
                2 * (b : ℝ) / (M : ℝ) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hq_pos hfl_le)),
                ← Real.log_div (by positivity : (M : ℝ) / (b : ℝ) ≠ 0) hq_pos.ne']
              have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (M : ℝ) / (b : ℝ)) hq_pos)
              have h2 : (M : ℝ) / (b : ℝ) / ((M / b : ℕ) : ℝ) - 1 ≤ 1 / ((M / b : ℕ) : ℝ) := by
                rw [div_sub_one hq_pos.ne']
                exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
              have h3 : 1 / ((M / b : ℕ) : ℝ) ≤ 2 * (b : ℝ) / (M : ℝ) := by
                have hd := hdiv_ge b hb
                have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
                rw [div_le_div_iff₀ hq_pos hMpos]
                have := (div_le_iff₀ (by positivity : 0 < 2 * (b : ℝ))).mp hd
                linarith
              linarith
            rw [abs_mul, abs_div, abs_of_pos hbpos]
            calc
              |chi4 b| / (b : ℝ) * |Real.log ((M / b : ℕ) : ℝ) - Real.log ((M : ℝ) / (b : ℝ))|
                  ≤ (1 / (b : ℝ)) * (2 * (b : ℝ) / (M : ℝ)) :=
                    mul_le_mul (div_le_div_of_nonneg_right (abs_chi4_le_one b) hbpos.le) hlog_err
                      (abs_nonneg _) (by positivity)
              _ = 2 / (M : ℝ) := by field_simp [hbpos.ne']
      _ = 2 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMpos]
  -- Term 4: |harmErr M * ∑ chi4 b / b| ≤ 1
  have ht4 : |harmErr M * ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (harmErr_bounds hM).1, abs_of_nonneg (sum_chi4_div_bounds M).1]
    nlinarith [(harmErr_bounds hM).2, (sum_chi4_div_bounds M).2,
      (harmErr_bounds hM).1, (sum_chi4_div_bounds M).1]
  -- Term 5: |∑ (chi4 b / b) * (harmErr (M/b) - harmErr M)| ≤ 2
  have ht5 : |∑ b ∈ Finset.Icc 1 M, (chi4 b / (b : ℝ)) * (harmErr (M / b) - harmErr M)| ≤ 2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ b ∈ Finset.Icc 1 M, |(chi4 b / (b : ℝ)) * (harmErr (M / b) - harmErr M)|
          ≤ ∑ _b ∈ Finset.Icc 1 M, (2 / (M : ℝ)) := by
            apply Finset.sum_le_sum
            intro b hb
            have hb_mem := Finset.mem_Icc.mp hb
            have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
            have hq1 : 1 ≤ M / b := Nat.div_pos hb_mem.2 (by omega)
            have hqle : M / b ≤ M := Nat.div_le_self M b
            have herr := harmErr_diff_bounds hq1 hqle
            have hq_pos : (0 : ℝ) < ((M / b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have h3 : 1 / ((M / b : ℕ) : ℝ) ≤ 2 * (b : ℝ) / (M : ℝ) := by
              have hd := hdiv_ge b hb
              have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [div_le_div_iff₀ hq_pos hMpos]
              have := (div_le_iff₀ (by positivity : 0 < 2 * (b : ℝ))).mp hd
              linarith
            rw [abs_mul, abs_div, abs_of_pos hbpos, abs_of_nonneg herr.1]
            calc
              |chi4 b| / (b : ℝ) * (harmErr (M / b) - harmErr M)
                  ≤ (1 / (b : ℝ)) * (2 * (b : ℝ) / (M : ℝ)) :=
                    mul_le_mul (div_le_div_of_nonneg_right (abs_chi4_le_one b) hbpos.le)
                      (le_trans herr.2 h3) herr.1 (by positivity)
              _ = 2 / (M : ℝ) := by field_simp [hbpos.ne']
      _ = 2 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMpos]
  -- Combine all 5 bounds via triangle inequality
  set A1 := (∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ)) * Real.log (M : ℝ)
  set A2 := ∑ b ∈ Finset.Icc 1 M, chi4 b * (Real.log (b : ℝ) / (b : ℝ))
  set A3 := ∑ b ∈ Finset.Icc 1 M, (chi4 b / (b : ℝ)) * (Real.log ((M / b : ℕ) : ℝ) - Real.log ((M : ℝ) / (b : ℝ)))
  set A4 := harmErr M * ∑ b ∈ Finset.Icc 1 M, chi4 b / (b : ℝ)
  set A5 := ∑ b ∈ Finset.Icc 1 M, (chi4 b / (b : ℝ)) * (harmErr (M / b) - harmErr M)
  have htri : |A1 - A2 + A3 + A4 + A5 - (π / 4) * Real.log (M : ℝ)| ≤
      |A1 - (π / 4) * Real.log (M : ℝ)| + |A2| + |A3| + |A4| + |A5| := by
    have heq : A1 - A2 + A3 + A4 + A5 - (π / 4) * Real.log (M : ℝ) =
        (A1 - (π / 4) * Real.log (M : ℝ)) + (-A2) + A3 + A4 + A5 := by ring
    rw [heq]
    calc
      |(A1 - (π / 4) * Real.log (M : ℝ)) + (-A2) + A3 + A4 + A5|
          ≤ |(A1 - (π / 4) * Real.log (M : ℝ)) + (-A2) + A3 + A4| + |A5| := abs_add_le _ _
      _ ≤ |(A1 - (π / 4) * Real.log (M : ℝ)) + (-A2) + A3| + |A4| + |A5| := by linarith [abs_add_le ((A1 - (π / 4) * Real.log (M : ℝ)) + (-A2) + A3) A4]
      _ ≤ |(A1 - (π / 4) * Real.log (M : ℝ)) + (-A2)| + |A3| + |A4| + |A5| := by linarith [abs_add_le ((A1 - (π / 4) * Real.log (M : ℝ)) + (-A2)) A3]
      _ ≤ |A1 - (π / 4) * Real.log (M : ℝ)| + |-A2| + |A3| + |A4| + |A5| := by linarith [abs_add_le (A1 - (π / 4) * Real.log (M : ℝ)) (-A2)]
      _ = |A1 - (π / 4) * Real.log (M : ℝ)| + |A2| + |A3| + |A4| + |A5| := by rw [abs_neg]
  linarith

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    cases K with
    | zero => simp
    | succ K =>
      have htel : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤
          2 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        intro n
        induction n with
        | zero => simp; norm_num
        | succ n ihn =>
          have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
              (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
            have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
            have h12 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
            have hrhs : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 : ℝ) / ((n + 2 : ℕ) : ℝ) =
                1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
              push_cast; field_simp [h1.ne', h2.ne']; ring
            rw [hrhs, sq]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
      have h := htel (K + 1)
      have hpos : (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_log_div_sq_le_six (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 6 := by
  -- Use log k ≤ 2 * √k (so log k / k^2 ≤ 2 / (k √k)) and telescoping 1/(k √k) ≤ 2/√(k-1) - 2/√k for k ≥ 2.
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1), Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤
      4 - 4 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hsa : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ha
      have hsb : 0 < Real.sqrt ((n + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hb
      have hlog_le : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n + 2 : ℕ) : ℝ) := by
        have h1 : Real.log (Real.sqrt ((n + 2 : ℕ) : ℝ)) ≤ Real.sqrt ((n + 2 : ℕ) : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos hsb) (by linarith)
        rw [Real.log_sqrt hb.le] at h1
        linarith
      have hstep : Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
          4 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 4 / Real.sqrt ((n + 2 : ℕ) : ℝ) := by
        have hdiff : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((n + 2 : ℕ) : ℝ) =
            1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) *
              (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 2 : ℕ) : ℝ))) := by
          have hsqa : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt ha.le
          have hsqb : Real.sqrt ((n + 2 : ℕ) : ℝ) ^ 2 = ((n + 2 : ℕ) : ℝ) := Real.sq_sqrt hb.le
          have hsub : Real.sqrt ((n + 2 : ℕ) : ℝ) ^ 2 - Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = 1 := by
            rw [hsqa, hsqb]; push_cast; ring
          field_simp [hsa.ne', hsb.ne', (add_pos hsa hsb).ne']
          linear_combination hsub
        have hden : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 2 : ℕ) : ℝ)) ≤
            2 * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) := by
          have hle_s : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt ((n + 2 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n + 1 ≤ n + 2))
          have hsqb : Real.sqrt ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hb.le
          have hprod : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
            nlinarith [hsa, hsb, hle_s, hsqb]
          have hsum_le : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 2 : ℕ) : ℝ) ≤
              2 * Real.sqrt ((n + 2 : ℕ) : ℝ) := by linarith
          nlinarith [hprod, hsum_le, hsa, hsb]
        have h1 : 2 / (((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) ≤
            4 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 4 / Real.sqrt ((n + 2 : ℕ) : ℝ) := by
          have hmul4 : 4 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 4 / Real.sqrt ((n + 2 : ℕ) : ℝ) =
              4 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((n + 2 : ℕ) : ℝ)) := by ring
          rw [hmul4, hdiff]
          have hpos_l : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) *
              (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 2 : ℕ) : ℝ)) := by positivity
          have hinv := one_div_le_one_div_of_le hpos_l hden
          have h2 : 4 * (1 / (2 * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ))) =
              2 / (((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) := by ring
          linarith
        have h0 : Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
            2 / (((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) := by
          have hsqb : Real.sqrt ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hb.le
          calc
            Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2
                ≤ (2 * Real.sqrt ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right hlog_le (sq_nonneg _)
            _ = 2 / (((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) := by
              rw [sq]
              field_simp [hb.ne', hsb.ne']
              nlinarith [hsqb]
        linarith
      linarith
  cases K with
  | zero => simp
  | succ K =>
    have h := htel K
    have : 0 ≤ 4 / Real.sqrt ((K + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma abs_tsum_moebius_tail_le {K : ℕ} (hK : 1 ≤ K) :
    |∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - 6 / π ^ 2| ≤
      2 / (K : ℝ) := by
  have hrange : ∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 =
      ∑ k ∈ Finset.range (K + 1), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 := by
    have h1 : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp
  rw [hrange, ← tsum_moebius_div_sq]
  have hsplit := summable_moebius_div_sq.sum_add_tsum_nat_add (K + 1)
  have hdiff : ∑ k ∈ Finset.range (K + 1), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 -
      ∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 =
      -(∑' k : ℕ, (ArithmeticFunction.moebius (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2) := by
    linarith
  rw [hdiff, abs_neg]
  have hsum_tail_inv : Summable (fun k : ℕ => (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2) :=
    summable_inv_sq.comp_injective (add_left_injective (K + 1))
  have hsum_tail_mu : Summable (fun k : ℕ => (ArithmeticFunction.moebius (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2) :=
    summable_moebius_div_sq.comp_injective (add_left_injective (K + 1))
  have hnorm_le :
      |∑' k : ℕ, (ArithmeticFunction.moebius (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2| ≤
        ∑' k : ℕ, (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_tsum_le_tsum_norm hsum_tail_mu.norm) ?_
    refine hsum_tail_mu.norm.tsum_le_tsum (fun k => ?_) hsum_tail_inv
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((k + (K + 1) : ℕ) : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one _) (sq_nonneg _)
  -- Telescoping bound: ∑_{k=0}^∞ 1 / (k + K + 1)^2 ≤ 1 / K ≤ 2 / K
  have htel_le : ∑' k : ℕ, (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
    apply hsum_tail_inv.tsum_le_of_sum_range_le
    intro n
    have hstep : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 ≤
        1 / (K : ℝ) - 1 / ((m + K : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have h1 : (0 : ℝ) < ((m + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : (0 : ℝ) < ((m + K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h12 : ((m + K : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + K ≤ m + K + 1)
        have hrhs : 1 / ((m + K : ℕ) : ℝ) - 1 / ((m + 1 + K : ℕ) : ℝ) =
            1 / (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
          have heq : m + 1 + K = m + K + 1 := by omega
          rw [heq]; push_cast; field_simp [h1.ne', h2.ne']; ring
        have hle : (1 : ℝ) / ((m + (K + 1) : ℕ) : ℝ) ^ 2 ≤
            1 / (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
          have heq : m + (K + 1) = m + K + 1 := by omega
          rw [heq, sq]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have := hstep n
    have : 0 ≤ 1 / ((n + K : ℕ) : ℝ) := by positivity
    linarith
  have hKpos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  have h2K : (2 : ℝ) / (K : ℝ) = 2 * (1 / (K : ℝ)) := by ring
  linarith [hnorm_le, htel_le, hKpos, h2K]

private lemma abs_sum_rho_div_sub {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * Real.log (N : ℝ)| ≤ 45 := by
  set S := Nat.sqrt N
  have hS1 : 1 ≤ S := Nat.sqrt_pos.mpr (by omega)
  -- Swap sums via rho_eq_sum_moebius_r4
  have hswap :
      ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) =
        ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ)) := by
    have h1 : ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ d.divisors.filter (fun k => k ^ 2 ∣ d),
          ((ArithmeticFunction.moebius k : ℝ) * r4 (d / k ^ 2)) / (d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [rho_eq_sum_moebius_r4 (Finset.mem_Icc.mp hd).1, Finset.sum_div]
    have h2 : ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ)) =
        ∑ k ∈ Finset.Icc 1 S, ∑ m ∈ Finset.Icc 1 (N / k ^ 2),
          ((ArithmeticFunction.moebius k : ℝ) * r4 m) / ((k ^ 2 * m : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      push_cast; ring
    rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2 ^ 2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hx ⊢
      have hk_sq : k ^ 2 ∣ d := hx.2.2
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hx.2.1
      have hk_le_S : k ≤ S := Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans (Nat.le_of_dvd (by omega) hk_sq) hx.1.2)
      have hm_pos : 1 ≤ d / k ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hk_sq) (pow_pos hk_pos 2)
      exact ⟨⟨hk_pos, hk_le_S⟩, ⟨hm_pos, Nat.div_le_div_right hx.1.2⟩⟩
    · rintro ⟨d1, k1⟩ hx1 ⟨d2, k2⟩ hx2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, hq⟩ := heq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx1 hx2
      have h1 := Nat.mul_div_cancel' hx1.2.2
      have h2 := Nat.mul_div_cancel' hx2.2.2
      have hd : d1 = d2 := by rw [← h1, ← h2, hq]
      subst hd; rfl
    · rintro ⟨k, m⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
      have hkm : k ^ 2 * m ≤ N := by
        have := (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < k) 2)).mp hx.2.2
        linarith
      refine ⟨⟨k ^ 2 * m, k⟩, ?_, by simp [Nat.mul_div_cancel_left m (pow_pos (by omega : 0 < k) 2)]⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
      have hdpos : 0 < k ^ 2 * m := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      exact ⟨⟨hdpos, hkm⟩,
        ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self k (by norm_num)) (dvd_mul_right _ _), hdpos.ne'⟩,
          dvd_mul_right _ _⟩⟩
    · rintro ⟨d, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx
      rw [Nat.mul_div_cancel' hx.2.2]
  rw [hswap]
  -- Compare each inner sum to (π/4) * log N - (π/2) * log k, error ≤ 13
  have hinner_err : ∀ k ∈ Finset.Icc 1 S,
      |∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ) -
        ((π / 4) * Real.log (N : ℝ) - (π / 2) * Real.log (k : ℝ))| ≤ 13 := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk2_le : k ^ 2 ≤ N := by
      have := Nat.le_sqrt.mp hk_mem.2; nlinarith
    have hq1 : 1 ≤ N / k ^ 2 := Nat.div_pos hk2_le (pow_pos (by omega) 2)
    have hmain := abs_sum_r4_div_sub hq1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqpos : (0 : ℝ) < ((N / k ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_eq : (π / 4) * Real.log ((N : ℝ) / (k : ℝ) ^ 2) =
        (π / 4) * Real.log (N : ℝ) - (π / 2) * Real.log (k : ℝ) := by
      rw [Real.log_div hNpos.ne' (pow_ne_zero 2 hkpos.ne'), Real.log_pow]
      ring
    have hq_le : ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 2 := by
      have h1 : (N / k ^ 2) * k ^ 2 ≤ N := Nat.div_mul_le_self N (k ^ 2)
      have h2 : ((N / k ^ 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h1
      exact (le_div_iff₀ (pow_pos hkpos 2)).mpr h2
    have hq_ge : (N : ℝ) / (k : ℝ) ^ 2 ≤ 2 * ((N / k ^ 2 : ℕ) : ℝ) := by
      have hlt : N < (N / k ^ 2 + 1) * k ^ 2 := by
        have := Nat.lt_div_mul_add (a := N) (pow_pos (by omega : 0 < k) 2); linarith
      have hle : N ≤ 2 * (N / k ^ 2) * k ^ 2 := by nlinarith
      have hle_r : (N : ℝ) ≤ 2 * ((N / k ^ 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by exact_mod_cast hle
      exact (div_le_iff₀ (pow_pos hkpos 2)).mpr (by linarith)
    have hlog_gap : |Real.log ((N / k ^ 2 : ℕ) : ℝ) - Real.log ((N : ℝ) / (k : ℝ) ^ 2)| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hqpos hq_le)),
        ← Real.log_div (by positivity) hqpos.ne']
      have hratio : ((N : ℝ) / (k : ℝ) ^ 2) / ((N / k ^ 2 : ℕ) : ℝ) ≤ 2 :=
        (div_le_iff₀ hqpos).mpr (by linarith)
      have h1 := Real.log_le_log (by positivity) hratio
      have h2 : Real.log 2 ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      linarith
    have hpi_le : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hpi_pos : 0 < π / 4 := by positivity
    rw [← hlog_eq]
    calc
      |∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ) - (π / 4) * Real.log ((N : ℝ) / (k : ℝ) ^ 2)|
          ≤ |∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ) - (π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ)| +
            |(π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ) - (π / 4) * Real.log ((N : ℝ) / (k : ℝ) ^ 2)| :=
              abs_sub_le _ _ _
      _ ≤ 12 + (π / 4) * |Real.log ((N / k ^ 2 : ℕ) : ℝ) - Real.log ((N : ℝ) / (k : ℝ) ^ 2)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hpi_pos]; linarith
      _ ≤ 12 + 1 * 1 := by
            have := mul_le_mul hpi_le hlog_gap (abs_nonneg _) zero_le_one; linarith
      _ = 13 := by norm_num
  -- Split total sum into: main term + log-k term + error term
  have hpart1 :
      |∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ)) -
       ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 4) * Real.log (N : ℝ) - (π / 2) * Real.log (k : ℝ))| ≤ 26 := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ k ∈ Finset.Icc 1 S, |((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ)) -
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
            ((π / 4) * Real.log (N : ℝ) - (π / 2) * Real.log (k : ℝ))|
          ≤ ∑ k ∈ Finset.Icc 1 S, 13 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
            have h1 := div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg (k : ℝ))
            have h2 := hinner_err k hk
            calc
              |(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ) ^ 2 * _
                  ≤ (1 / (k : ℝ) ^ 2) * 13 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 13 * (1 / (k : ℝ) ^ 2) := by ring
      _ = 13 * ∑ k ∈ Finset.Icc 1 S, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 13 * 2 := by linarith [sum_inv_sq_le_two S]
      _ = 26 := by norm_num
  have hpart2 :
      |∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 2) * Real.log (k : ℝ))| ≤ 12 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpi2 : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    calc
      ∑ k ∈ Finset.Icc 1 S, |((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
            ((π / 2) * Real.log (k : ℝ))|
          ≤ ∑ k ∈ Finset.Icc 1 S, 2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ)), abs_mul,
              abs_of_pos (by positivity : 0 < π / 2),
              abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hk1))]
            have h1 := div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg (k : ℝ))
            have h2 : π / 2 * Real.log (k : ℝ) ≤ 2 * Real.log (k : ℝ) :=
              mul_le_mul_of_nonneg_right hpi2 (Real.log_nonneg (by exact_mod_cast hk1))
            calc
              |(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ) ^ 2 * (π / 2 * Real.log (k : ℝ))
                  ≤ (1 / (k : ℝ) ^ 2) * (2 * Real.log (k : ℝ)) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = 2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) := by ring
      _ = 2 * ∑ k ∈ Finset.Icc 1 S, Real.log (k : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * 6 := by linarith [sum_log_div_sq_le_six S]
      _ = 12 := by norm_num
  have hpart3 :
      |(∑ k ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 4) * Real.log (N : ℝ)) - (3 / (2 * π)) * Real.log (N : ℝ)| ≤ 7 := by
    have hcoeff : (6 / π ^ 2) * (π / 4) = 3 / (2 * π) := by
      field_simp [Real.pi_ne_zero]; ring
    have heq : (∑ k ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 4) * Real.log (N : ℝ)) - (3 / (2 * π)) * Real.log (N : ℝ) =
        (∑ k ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - 6 / π ^ 2) *
          ((π / 4) * Real.log (N : ℝ)) := by
      rw [← hcoeff]; ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN)))]
    have htail := abs_tsum_moebius_tail_le hS1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hNpos)) (by linarith)
      rw [Real.log_sqrt hNpos.le] at h1
      linarith
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ 2 * (S : ℝ) := by
      have h1 : N < (S + 1) * (S + 1) := Nat.lt_succ_sqrt N
      have h2 : (N : ℝ) ≤ ((2 * S : ℕ) : ℝ) ^ 2 := by
        have : N ≤ (2 * S) ^ 2 := by nlinarith
        exact_mod_cast this
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity)] at h3
      push_cast at h3
      exact h3
    have hpi_le : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hmul : (π / 4) * Real.log (N : ℝ) ≤ 4 * (S : ℝ) := by
      have : Real.log (N : ℝ) ≤ 4 * (S : ℝ) := by linarith
      nlinarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))]
    -- Actually 2/S * 4*S = 8; use π/4 < 0.8 -> ≤ 7 via π < 3.5!
    have hpi_lt : π / 4 ≤ 7 / 8 := by linarith [Real.pi_lt_d2]
    have hmul7 : (π / 4) * Real.log (N : ℝ) ≤ (7 / 2) * (S : ℝ) := by
      have : Real.log (N : ℝ) ≤ 4 * (S : ℝ) := by linarith
      nlinarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))]
    calc
      |∑ k ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - 6 / π ^ 2| *
          ((π / 4) * Real.log (N : ℝ))
          ≤ (2 / (S : ℝ)) * ((7 / 2) * (S : ℝ)) :=
            mul_le_mul htail hmul7 (by positivity) (by positivity)
      _ = 7 := by field_simp [hSpos.ne']
  have hsplit_mid :
      ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 4) * Real.log (N : ℝ) - (π / 2) * Real.log (k : ℝ)) =
      (∑ k ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 4) * Real.log (N : ℝ)) -
      ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          ((π / 2) * Real.log (k : ℝ)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hsplit_mid] at hpart1
  set X1 := ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
    (∑ m ∈ Finset.Icc 1 (N / k ^ 2), r4 m / (m : ℝ))
  set X2 := (∑ k ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
    ((π / 4) * Real.log (N : ℝ))
  set X3 := ∑ k ∈ Finset.Icc 1 S, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
    ((π / 2) * Real.log (k : ℝ))
  have htri : |X1 - (3 / (2 * π)) * Real.log (N : ℝ)| ≤
      |X1 - (X2 - X3)| + |X3| + |X2 - (3 / (2 * π)) * Real.log (N : ℝ)| := by
    have heq : X1 - (3 / (2 * π)) * Real.log (N : ℝ) =
        (X1 - (X2 - X3)) + (-X3) + (X2 - (3 / (2 * π)) * Real.log (N : ℝ)) := by ring
    rw [heq]
    calc
      |(X1 - (X2 - X3)) + (-X3) + (X2 - (3 / (2 * π)) * Real.log (N : ℝ))|
          ≤ |(X1 - (X2 - X3)) + (-X3)| + |X2 - (3 / (2 * π)) * Real.log (N : ℝ)| := abs_add_le _ _
      _ ≤ |X1 - (X2 - X3)| + |-X3| + |X2 - (3 / (2 * π)) * Real.log (N : ℝ)| := by
            linarith [abs_add_le (X1 - (X2 - X3)) (-X3)]
      _ = |X1 - (X2 - X3)| + |X3| + |X2 - (3 / (2 * π)) * Real.log (N : ℝ)| := by rw [abs_neg]
  linarith

/-! ### Part 4: Divisor pairing and periodic residue counting for `n^2 + 1` -/

private lemma sigma_zero_sq_add_one {n : ℕ} (hn : 1 ≤ n) :
    σ 0 (n ^ 2 + 1) = 2 * ((Finset.Icc 1 n).filter (fun d => d ∣ n ^ 2 + 1)).card := by
  rw [ArithmeticFunction.sigma_zero_apply]
  let S_lo : Finset ℕ := (n ^ 2 + 1).divisors.filter (fun d => d ≤ n)
  let S_hi : Finset ℕ := (n ^ 2 + 1).divisors.filter (fun d => n < d)
  have hsplit : (n ^ 2 + 1).divisors.card = S_lo.card + S_hi.card := by
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2; omega
    have hunion : S_lo ∪ S_hi = (n ^ 2 + 1).divisors := by
      ext d; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; by_cases hle : d ≤ n; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : S_lo.card = S_hi.card := by
    refine Finset.card_bij (fun d _ => (n ^ 2 + 1) / d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      have hd_dvd := Nat.dvd_of_mem_divisors hd.1
      have hd_pos := Nat.pos_of_mem_divisors hd.1
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by positivity⟩, ?_⟩
      by_contra hle
      push Not at hle
      have hmul : d * ((n ^ 2 + 1) / d) = n ^ 2 + 1 := Nat.mul_div_cancel' hd_dvd
      have : d * ((n ^ 2 + 1) / d) ≤ n * n := Nat.mul_le_mul hd.2 hle
      nlinarith
    · intro d1 hd1 d2 hd2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1)
      have hq_pos : 0 < (n ^ 2 + 1) / d1 :=
        Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1))
          (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd1).1)
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hd_dvd := Nat.dvd_of_mem_divisors hd.1
      have hd_pos := Nat.pos_of_mem_divisors hd.1
      refine ⟨(n ^ 2 + 1) / d, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by positivity⟩, ?_⟩, ?_⟩
      · by_contra hgt
        push Not at hgt
        have hmul : d * ((n ^ 2 + 1) / d) = n ^ 2 + 1 := Nat.mul_div_cancel' hd_dvd
        have hge : (n + 1) * (n + 1) ≤ d * ((n ^ 2 + 1) / d) := Nat.mul_le_mul hd.2 hgt
        nlinarith
      · exact Nat.div_div_self hd_dvd (by positivity)
  have hlo_eq : S_lo = (Finset.Icc 1 n).filter (fun d => d ∣ n ^ 2 + 1) := by
    ext d
    simp only [S_lo, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hle⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by positivity)
      exact ⟨⟨hdpos, hle⟩, hdvd⟩
    · rintro ⟨⟨_, hle⟩, hdvd⟩
      exact ⟨⟨hdvd, by positivity⟩, hle⟩
  rw [hsplit, ← hbij, hlo_eq]
  omega

private lemma card_sol_block {d a : ℕ} (hd : 1 ≤ d) :
    ((Finset.Ico a (a + d)).filter (fun n => d ∣ n ^ 2 + 1)).card = rho d := by
  unfold rho
  refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt n (by omega)), ?_⟩
    have hmod : (n % d) * (n % d) + 1 ≡ n ^ 2 + 1 [MOD d] := by
      have h1 := Nat.mod_modEq n d
      simpa [sq] using (h1.mul h1).add_right 1
    exact (Nat.ModEq.dvd_iff hmod.symm (dvd_refl _)).mp hn.2
  · intro n1 hn1 n2 hn2 hmod
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn2).1
    have hd1 : n1 = d * (n1 / d) + n1 % d := (Nat.div_add_mod n1 d).symm
    have hd2 : n2 = d * (n2 / d) + n2 % d := (Nat.div_add_mod n2 d).symm
    have hq_eq : n1 / d = n2 / d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hq1 : n1 / d + 1 ≤ n2 / d := hlt
        have hm1 : d * (n1 / d) + d ≤ d * (n2 / d) := by nlinarith
        omega
      · have hq2 : n2 / d + 1 ≤ n1 / d := hlt
        have hm2 : d * (n2 / d) + d ≤ d * (n1 / d) := by nlinarith
        omega
    rw [hq_eq, hmod] at hd1
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    -- Unique representative in [a, a + d) congruent to r mod d
    let n := a + (r + d - a % d) % d
    have hn_Ico : n ∈ Finset.Ico a (a + d) := by
      rw [Finset.mem_Ico]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) a⟩
    have hn_mod : n % d = r := by
      dsimp only [n]
      have h2 : a % d < d := Nat.mod_lt a (by omega)
      have h3 : a % d + (r + d - a % d) = r + d := by omega
      have h1 : (a + (r + d - a % d) % d) % d = (a % d + (r + d - a % d)) % d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
    have hn_dvd : d ∣ n ^ 2 + 1 := by
      have hmod : n ^ 2 + 1 ≡ r * r + 1 [MOD d] := by
        have h1 : n ≡ r [MOD d] := by rw [Nat.ModEq, hn_mod, Nat.mod_eq_of_lt hr.1]
        simpa [sq] using (h1.mul h1).add_right 1
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl _)).mpr hr.2
    exact ⟨n, Finset.mem_filter.mpr ⟨hn_Ico, hn_dvd⟩, hn_mod⟩

private lemma card_sol_Icc_bounds {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    |(((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
      ((N : ℝ) / (d : ℝ)) * (rho d : ℝ)| ≤ 2 * (rho d : ℝ) := by
  let q := (N + 1 - d) / d
  -- First q full blocks [d + j*d, d + (j+1)*d) for j < q
  have hblocks :
      ((Finset.Ico d (d + q * d)).filter (fun n => d ∣ n ^ 2 + 1)).card = q * rho d := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Ico d (d + (q + 1) * d) =
          Finset.Ico d (d + q * d) ∪ Finset.Ico (d + q * d) (d + q * d + d) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]
        have : d + (q + 1) * d = d + q * d + d := by ring
        omega
      have hdisj : Disjoint (Finset.Ico d (d + q * d)) (Finset.Ico (d + q * d) (d + q * d + d)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, card_sol_block hd]
      ring
  have hle_end : d + q * d ≤ N + 1 := by
    have : q * d ≤ N + 1 - d := Nat.div_mul_le_self (N + 1 - d) d
    omega
  have hlt_next : N + 1 < d + (q + 1) * d := by
    have : N + 1 - d < (q + 1) * d := by
      have := Nat.lt_div_mul_add (a := N + 1 - d) (by omega : 0 < d)
      dsimp only [q]
      linarith
    omega
  have hIcc_eq : Finset.Icc d N = Finset.Ico d (N + 1) := rfl
  have hlo : q * rho d ≤ ((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card := by
    rw [hIcc_eq, ← hblocks]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hle_end))
  have hhi : ((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card ≤ (q + 1) * rho d := by
    have hsplit : Finset.Ico d (d + (q + 1) * d) =
        Finset.Ico d (d + q * d) ∪ Finset.Ico (d + q * d) (d + q * d + d) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]
      have : d + (q + 1) * d = d + q * d + d := by ring
      omega
    have hdisj : Disjoint (Finset.Ico d (d + q * d)) (Finset.Ico (d + q * d) (d + q * d + d)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_Ico] at h1 h2; omega
    have hnext : ((Finset.Ico d (d + (q + 1) * d)).filter (fun n => d ∣ n ^ 2 + 1)).card =
        (q + 1) * rho d := by
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        hblocks, card_sol_block hd]
      ring
    rw [hIcc_eq, ← hnext]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hlt_next.le))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_hi : (q : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have : q * d ≤ N := by
      have h1 : q * d ≤ N + 1 - d := Nat.div_mul_le_self _ _
      omega
    exact_mod_cast this
  have hq_lo : (N : ℝ) / (d : ℝ) - 2 ≤ (q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have : N ≤ (q + 2) * d := by nlinarith
    have : (N : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hlo_r : (q : ℝ) * (rho d : ℝ) ≤ (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) ≤ ((q : ℝ) + 1) * (rho d : ℝ) := by
    exact_mod_cast hhi
  have hrho_nn : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

private lemma erdos975Sum_n2_plus_1_eq_nat (x : ℝ) (_hx : 0 ≤ x) :
    Erdos975Sum (X ^ 2 + 1) x = 1 + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (σ 0 (n ^ 2 + 1) : ℝ) := by
  unfold Erdos975Sum
  have hIic : Finset.Iic ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_eval : ⌊((X ^ 2 + 1 : ℤ[X]).eval (0 : ℤ))⌋₊ = 1 := by simp
  have hn_eval : ∀ n : ℕ, ⌊((X ^ 2 + 1 : ℤ[X]).eval (n : ℤ))⌋₊ = n ^ 2 + 1 := by
    intro n
    have hev : (X ^ 2 + 1 : ℤ[X]).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
      simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [hev, Nat.floor_natCast]
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, h0_eval, ArithmeticFunction.sigma_zero_apply, Nat.divisors_one,
    Finset.card_singleton, Nat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [hn_eval n]

end Helpers

/--
More concrete example for $f(n) = n^2 + 1$, where the asymptote is
$\sum_{n \le x} \tau(n^2 + 1) \sim \frac{3}{\pi} x \log x + O(x)$. See Tao's blog [T].
-/
theorem erdos_975.variants.n2_plus_1_strong :
    (fun x ↦ Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x) =O[atTop] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨130, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with x hx
  set N := ⌊x⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : 0 < x := by linarith
  have hNx_le : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hNx_gt : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
  rw [erdos975Sum_n2_plus_1_eq_nat x hxpos.le]
  -- Swap sum over n ∈ Icc 1 N and d ∈ Icc 1 n
  have hsum_swap :
      ∑ n ∈ Finset.Icc 1 N, (σ 0 (n ^ 2 + 1) : ℝ) =
        2 * ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (σ 0 (n ^ 2 + 1) : ℝ) =
        2 * ∑ n ∈ Finset.Icc 1 N, (((Finset.Icc 1 n).filter (fun d => d ∣ n ^ 2 + 1)).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [sigma_zero_sq_add_one (Finset.mem_Icc.mp hn).1, Nat.cast_mul, Nat.cast_two]
    rw [h1]
    congr 1
    have hnat : ∑ n ∈ Finset.Icc 1 N, ((Finset.Icc 1 n).filter (fun d => d ∣ n ^ 2 + 1)).card =
        ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
        exact ⟨⟨hp.2.1.1, le_trans hp.2.1.2 hp.1.2⟩, ⟨⟨hp.2.1.2, hp.1.2⟩, hp.2.2⟩⟩
      · rintro ⟨n1, d1⟩ _ ⟨n2, d2⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨d, n⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
        refine ⟨⟨n, d⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨le_trans hp.1.1 hp.2.1.1, hp.2.1.2⟩, ⟨⟨hp.1.1, hp.2.1.1⟩, hp.2.2⟩⟩
      · intro _ _; rfl
    exact_mod_cast hnat
  rw [hsum_swap]
  -- Compare 2 * ∑_{d=1}^N sol(d) with 2 * N * ∑_{d=1}^N rho(d)/d
  have herr_sol :
      |2 * ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
        2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)| ≤ 16 * (N : ℝ) := by
    have hmul : 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) =
        2 * ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) * (rho d : ℝ) := by
      rw [mul_assoc, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro d _; ring
    rw [hmul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_sub_distrib]
    have hsum_abs :
        |∑ d ∈ Finset.Icc 1 N, ((((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
            ((N : ℝ) / (d : ℝ)) * (rho d : ℝ))| ≤ 8 * (N : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ d ∈ Finset.Icc 1 N, |(((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
            ((N : ℝ) / (d : ℝ)) * (rho d : ℝ)|
            ≤ ∑ d ∈ Finset.Icc 1 N, 2 * (rho d : ℝ) := by
              apply Finset.sum_le_sum
              intro d hd
              exact card_sol_Icc_bounds (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
        _ = 2 * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ d ∈ Finset.Icc 1 N, r4 d := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact Finset.sum_le_sum fun d hd => rho_le_r4 (Finset.mem_Icc.mp hd).1
        _ ≤ 2 * (4 * (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_r4_Icc_le N).2 (by norm_num)
        _ = 8 * (N : ℝ) := by ring
    linarith
  -- Compare 2 * N * ∑_{d=1}^N rho(d)/d with (3 / π) * N * log N
  have herr_rho :
      |2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) -
        (3 / π) * (N : ℝ) * Real.log (N : ℝ)| ≤ 90 * (N : ℝ) := by
    have heq : 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) -
        (3 / π) * (N : ℝ) * Real.log (N : ℝ) =
        2 * (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * Real.log (N : ℝ)) := by
      ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
    nlinarith [abs_sum_rho_div_sub hN1]
  -- Compare (3 / π) * N * log N with (3 / π) * x * log x
  have herr_floor :
      |(3 / π) * (N : ℝ) * Real.log (N : ℝ) - (3 / π) * x * Real.log x| ≤ 4 * x := by
    have h3pi : 0 < 3 / π := by positivity
    have h3pi_le : 3 / π ≤ 1 := by
      rw [div_le_one Real.pi_pos]; exact Real.pi_gt_three.le
    have hlog_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNx_le
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hlogx_le : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos hxpos) (by linarith)
    have hlog_diff : Real.log x - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← Real.log_div hxpos.ne' hNpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hxpos hNpos)
      have h2 : x / (N : ℝ) - 1 = (x - (N : ℝ)) / (N : ℝ) := by field_simp [hNpos.ne']
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) hNpos.le)
    have hle_prod : (N : ℝ) * Real.log (N : ℝ) ≤ x * Real.log x :=
      mul_le_mul hNx_le hlog_le hlog_nonneg hxpos.le
    have hdiff_prod : x * Real.log x - (N : ℝ) * Real.log (N : ℝ) ≤ 4 * x := by
      have h1 : x * Real.log x - (N : ℝ) * Real.log (N : ℝ) =
          (x - (N : ℝ)) * Real.log x + (N : ℝ) * (Real.log x - Real.log (N : ℝ)) := by ring
      rw [h1]
      have h2 : (x - (N : ℝ)) * Real.log x ≤ 1 * x :=
        mul_le_mul (by linarith) hlogx_le (by linarith) zero_le_one
      have h3 : (N : ℝ) * (Real.log x - Real.log (N : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_diff hNpos.le
        rwa [mul_one_div_cancel hNpos.ne'] at this
      linarith
    rw [abs_sub_comm]
    have hpos_diff : 0 ≤ (3 / π) * x * Real.log x - (3 / π) * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith
    rw [abs_of_nonneg hpos_diff]
    have : (3 / π) * x * Real.log x - (3 / π) * (N : ℝ) * Real.log (N : ℝ) =
        (3 / π) * (x * Real.log x - (N : ℝ) * Real.log (N : ℝ)) := by ring
    rw [this]
    nlinarith
  -- Combine all bounds
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hxpos]
  set S_sol := 2 * ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ)
  set S_rho := 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)
  set M_N := (3 / π) * (N : ℝ) * Real.log (N : ℝ)
  set M_x := (3 / π) * x * Real.log x
  have htri : |1 + S_sol - M_x| ≤ 1 + |S_sol - S_rho| + |S_rho - M_N| + |M_N - M_x| := by
    have heq : 1 + S_sol - M_x = 1 + (S_sol - S_rho) + (S_rho - M_N) + (M_N - M_x) := by ring
    rw [heq]
    calc
      |1 + (S_sol - S_rho) + (S_rho - M_N) + (M_N - M_x)|
          ≤ |1 + (S_sol - S_rho) + (S_rho - M_N)| + |M_N - M_x| := abs_add_le _ _
      _ ≤ |1 + (S_sol - S_rho)| + |S_rho - M_N| + |M_N - M_x| := by
            linarith [abs_add_le (1 + (S_sol - S_rho)) (S_rho - M_N)]
      _ ≤ |(1 : ℝ)| + |S_sol - S_rho| + |S_rho - M_N| + |M_N - M_x| := by
            linarith [abs_add_le (1 : ℝ) (S_sol - S_rho)]
      _ = 1 + |S_sol - S_rho| + |S_rho - M_N| + |M_N - M_x| := by norm_num
  linarith

/-- Asymptotics for `Erdos975Sum` with $f(X) = X^2 + 1$. -/
theorem erdos_975.variants.n2_plus_1 :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum (X ^ 2 + 1) x / (x * log x)) atTop (𝓝 c) := by
  refine ⟨3 / π, by positivity, ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp erdos_975.variants.n2_plus_1_strong
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_inv_log : Tendsto (fun x : ℝ => (max C 0) / Real.log x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    simpa [div_eq_mul_inv] using h1.const_mul (max C 0)
  have hev_err : ∀ᶠ x : ℝ in atTop, (max C 0) / Real.log x < ε :=
    htend_inv_log.eventually (Iio_mem_nhds hε)
  have hev_all : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ ‖Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * Real.log x‖ ≤ C * ‖x‖ ∧
        (max C 0) / Real.log x < ε :=
    (Filter.eventually_ge_atTop (2 : ℝ)).and (hC.and hev_err)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨X0, fun x hx => ?_⟩
  obtain ⟨hx2, hbound, hlt⟩ := hX0 x hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.dist_eq]
  have hrewrite : Erdos975Sum (X ^ 2 + 1) x / (x * Real.log x) - 3 / π =
      (Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * Real.log x) / (x * Real.log x) := by
    field_simp [hxpos.ne', hlogpos.ne']
  rw [hrewrite, abs_div, abs_of_pos (mul_pos hxpos hlogpos)]
  simp only [Real.norm_eq_abs, abs_of_pos hxpos] at hbound
  have h1 : |Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * Real.log x| / (x * Real.log x) ≤
      (max C 0) / Real.log x := by
    calc
      |Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * Real.log x| / (x * Real.log x)
          ≤ (C * x) / (x * Real.log x) :=
            div_le_div_of_nonneg_right hbound (mul_pos hxpos hlogpos).le
      _ ≤ (max C 0 * x) / (x * Real.log x) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hxpos.le)
              (mul_pos hxpos hlogpos).le
      _ = (max C 0) / Real.log x := by field_simp [hxpos.ne', hlogpos.ne']
  exact lt_of_le_of_lt h1 hlt

end Erdos975

#print axioms Erdos975.erdos_975.variants.n2_plus_1_strong
#print axioms Erdos975.erdos_975.variants.n2_plus_1
