/-
Bridge for `FormalConjectures/OEIS/206911.lean`:
  - `OeisA206911.conjecture_1` (`research solved`, unlinked `sorry`, 0 open PRs)
  - `OeisA206911.conjecture_2` (`research solved`, unlinked `sorry`, 0 open PRs)

Proof architecture (100% pure Mathlib, zero `sorry`):
- Using two 3-line derivative inequalities for `t ∈ (0, 1)`:
  (1) `(1 - t) * exp (2 * t) < 1 + t`, giving `1 / (n + 1) < log ((n + 3/2) / (n + 1/2))` and
      `exp (1 / (n + 1)) - 1 < 1 / (n + 1/2)`.
  (2) `log ((1 + t) / (1 - t)) < 2 * t / (1 - t^2)`, giving
      `log ((n + 1) / n) < 1 / (2 * n) + 1 / (2 * (n + 1))`.
- Hence for `n ≥ 1`:
  - `H_n - log (n + 1)` is increasing (`≥ 1 - log 2`), so `exp (H_n) ≥ (e / 2) * (n + 1)`,
    giving `exp (H_{n+1}) - exp (H_n) > e / 2 > 1`.
  - `g n := H_n - log (n + 1/2)` is decreasing (`≤ 1 - log (3/2)`), so `exp (H_n) ≤ (2e / 3) * (n + 1/2)`,
    giving `exp (H_{n+1}) - exp (H_n) < 2e / 3 < 2`.
  - Therefore `1 < exp (H_{n+1}) - exp (H_n) < 2`, hence `diff n ∈ {2, 3}` (`conjecture_1`).
- Moreover `f n := H_n - log n - 1 / (2 * n)` is increasing and `f n ≤ g n` with `g n - f n → 0`,
  so both converge to a common limit `γ` with `f 8 ≤ γ ≤ g 8`.
- Evaluating at `n = 8` via `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.sum_le_exp_of_nonneg`,
  and `Real.exp_bound` certifies `16 / 9 < exp γ < 41 / 23`, whence `3.5 < (exp γ - 1) / (2 - exp γ) < 3.6`.
- From `count2 N + count3 N = N` and `2 * count2 N + 3 * count3 N = a (N + 1) - 2` together with
  `a (N + 1) / N → 1 + exp γ`, we obtain `count3 N / count2 N → (exp γ - 1) / (2 - exp γ)` (`conjecture_2`).
-/

import Mathlib

namespace OeisA206911

/-- Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly
ranked with the set $\{\log(k+1)\}$. -/
noncomputable def a (n : ℕ) : ℕ :=
  n + (Int.floor (Real.exp (harmonic n : ℝ) - 1)).toNat

/-- The difference sequence $d(n) = a(n+1) - a(n)$. -/
noncomputable def diff (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - (a n : ℤ)

/-- The number of $3$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count3 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 3 then 1 else 0

/-- The number of $2$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 2 then 1 else 0

section Helpers

/-- Elementary derivative bound: for `0 < t`, `(1 - t) * exp (2 * t) < 1 + t`. -/
private lemma one_sub_mul_exp_two_mul_lt {t : ℝ} (ht : 0 < t) :
    (1 - t) * Real.exp (2 * t) < 1 + t := by
  let φ : ℝ → ℝ := fun u => (1 + u) * Real.exp (-u) - (1 - u) * Real.exp u
  have hderiv : ∀ u : ℝ, HasDerivAt φ (u * (Real.exp u - Real.exp (-u))) u := by
    intro u
    have h1 : HasDerivAt (fun x => (1 + x) * Real.exp (-x))
        (1 * Real.exp (-u) + (1 + u) * (Real.exp (-u) * (-1))) u :=
      ((hasDerivAt_id u).const_add 1).mul ((hasDerivAt_neg u).exp)
    have h2 : HasDerivAt (fun x => (1 - x) * Real.exp x)
        ((-1) * Real.exp u + (1 - u) * Real.exp u) u :=
      ((hasDerivAt_id u).const_sub 1).mul (Real.hasDerivAt_exp u)
    convert h1.sub h2 using 1
    ring
  have hmono : StrictMonoOn φ (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      rw [(hderiv u).deriv]
      have hexp : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
      exact mul_pos hu (sub_pos.mpr hexp)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφt : 0 < φ t := by
    rw [← hφ0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  have hmul := mul_lt_mul_of_pos_right hφt (Real.exp_pos t)
  dsimp only [φ] at hmul
  rw [zero_mul, sub_mul] at hmul
  have he1 : (1 + t) * Real.exp (-t) * Real.exp t = 1 + t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have he2 : (1 - t) * Real.exp t * Real.exp t = (1 - t) * Real.exp (2 * t) := by
    rw [mul_assoc, ← Real.exp_add, ← two_mul]
  rw [he1, he2] at hmul
  linarith

/-- For `0 < t < 1`, `log ((1 + t) / (1 - t)) < 2 * t / (1 - t ^ 2)`. -/
private lemma log_one_add_div_one_sub_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) < 2 * t / (1 - t ^ 2) := by
  let ψ : ℝ → ℝ := fun u => 2 * u / (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u))
  have hderiv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt ψ (4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := hu.2
    have h1mu : 1 - u ≠ 0 := by linarith
    have h1pu : 1 + u ≠ 0 := by linarith
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      simpa using hsq.const_sub 1
    have hq := hnum.div hden h1mu2
    have hl1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1pu
    have hl2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - u)) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).log h1mu
    convert hq.sub (hl1.sub hl2) using 1
    field_simp [h1mu, h1pu, h1mu2]
    ring
  have hmono : StrictMonoOn ψ (Set.Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ico, Set.mem_Ioo] at hu
      have hu0 : 0 < u := hu.1
      rw [(hderiv u ⟨hu0.le, hu.2⟩).deriv]
      have hpos : 0 < (1 - u ^ 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith [hu0, hu.2])
      exact div_pos (by positivity) hpos
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψt : 0 < ψ t := by
    rw [← hψ0]
    exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
  dsimp only [ψ] at hψt
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

private lemma harmonic_succ_real (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℝ))⁻¹ := by
  rw [harmonic_succ]
  push_cast
  rfl

/-- Lower bound: for `n ≥ 1`, `harmonic n ≥ log (n + 1) + (1 - log 2)`. -/
private lemma harmonic_ge_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n + 1 : ℝ) + (1 - Real.log 2) ≤ (harmonic n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [harmonic]
  | succ k hk ih =>
    rw [harmonic_succ_real]
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hlog_step : Real.log ((k + 2 : ℝ)) - Real.log ((k + 1 : ℝ)) ≤ ((k + 1 : ℝ))⁻¹ := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hdiv : (k + 2 : ℝ) / (k + 1 : ℝ) = 1 + ((k + 1 : ℝ))⁻¹ := by field_simp; ring
      rw [hdiv]
      exact Real.log_le_sub_one_of_pos (by positivity) |>.trans (by ring_nf; rfl)
    push_cast
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    linarith

/-- Upper sequence `g n := harmonic n - log (n + 1/2)` is strictly decreasing for `n ≥ 1`. -/
private noncomputable def upperSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private lemma upperSeq_step {n : ℕ} (hn : 1 ≤ n) :
    upperSeq (n + 1) < upperSeq n := by
  dsimp only [upperSeq]
  rw [harmonic_succ_real]
  push_cast
  have ht0 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 2) := by positivity
  have hlt := one_sub_mul_exp_two_mul_lt ht0
  have h1mt : (0 : ℝ) < 1 - 1 / (2 * (n : ℝ) + 2) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 2 * (n : ℝ) + 2 > 1 := by linarith
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hexp_lt : Real.exp (1 / ((n : ℝ) + 1)) < ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) := by
    have h1 : 2 * (1 / (2 * (n : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by field_simp
    have h2 : (1 + 1 / (2 * (n : ℝ) + 2)) / (1 - 1 / (2 * (n : ℝ) + 2)) =
        ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) := by
      have hne1 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      have hne2 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
      rw [div_eq_div_iff h1mt.ne' hne2]
      field_simp [hne1]
      ring
    rw [← h2, lt_div_iff₀ h1mt, mul_comm, ← h1]
    exact hlt
  have hlog : 1 / ((n : ℝ) + 1) < Real.log (((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2)) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    exact hexp_lt
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have hinv : ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) + 1) := by ring
  have h32 : (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 := by ring
  rw [hinv, h32]
  linarith

private lemma upperSeq_antitone : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → upperSeq n ≤ upperSeq m := by
  intro m n hm hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (upperSeq_step (by omega)).le.trans ih

/-- Lower sequence `f n := harmonic n - log n - 1 / (2 * n)` is strictly increasing for `n ≥ 1`. -/
private noncomputable def lowerSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n : ℝ) - 1 / (2 * (n : ℝ))

private lemma lowerSeq_step {n : ℕ} (hn : 1 ≤ n) :
    lowerSeq n < lowerSeq (n + 1) := by
  dsimp only [lowerSeq]
  rw [harmonic_succ_real]
  push_cast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht0 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
  have ht1 : 1 / (2 * (n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlog := log_one_add_div_one_sub_lt ht0 ht1
  have harg : (1 + 1 / (2 * (n : ℝ) + 1)) / (1 - 1 / (2 * (n : ℝ) + 1)) =
      ((n : ℝ) + 1) / (n : ℝ) := by
    have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne, hn_pos.ne']
    ring
  have hrhs : 2 * (1 / (2 * (n : ℝ) + 1)) / (1 - (1 / (2 * (n : ℝ) + 1)) ^ 2) =
      1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
    have hne1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hden : 1 - (1 / (2 * (n : ℝ) + 1)) ^ 2 ≠ 0 := by nlinarith [ht0, ht1]
    rw [div_eq_iff hden]
    field_simp [hne1, hn_pos.ne', hne2]
    ring
  rw [harg, hrhs, Real.log_div (by positivity) hn_pos.ne'] at hlog
  have hinv : ((n : ℝ) + 1)⁻¹ = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
  linarith

private lemma lowerSeq_mono : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → lowerSeq m ≤ lowerSeq n := by
  intro m n hm hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact ih.trans (lowerSeq_step (by omega)).le

/-- `lowerSeq n ≤ upperSeq n` for all `n ≥ 1`. -/
private lemma lowerSeq_le_upperSeq {n : ℕ} (hn : 1 ≤ n) :
    lowerSeq n ≤ upperSeq n := by
  dsimp only [lowerSeq, upperSeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ) ≤ 1 / (2 * (n : ℝ)) := by
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have hdiv : ((n : ℝ) + 1 / 2) / (n : ℝ) = 1 + 1 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hdiv]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; rfl)
  linarith

/-- Key step bound for `conjecture_1`: for all `n ≥ 1`, `1 < exp (H_{n+1}) - exp (H_n) < 2`. -/
private lemma exp_harmonic_diff_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 < Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) ∧
    Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) < 2 := by
  have hfac : Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) =
      Real.exp (harmonic n : ℝ) * (Real.exp (((n + 1 : ℝ))⁻¹) - 1) := by
    rw [harmonic_succ_real, Real.exp_add]
    ring
  rw [hfac]
  have he_gt := Real.exp_one_gt_d9
  have he_lt := Real.exp_one_lt_d9
  constructor
  · -- Lower bound: `exp (H_n) ≥ (e / 2) * (n + 1)` and `exp (1 / (n + 1)) - 1 > 1 / (n + 1)`.
    have hH : (Real.exp 1 / 2) * ((n : ℝ) + 1) ≤ Real.exp (harmonic n : ℝ) := by
      have h1 := harmonic_ge_log_add_one hn
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)] at h2
      linarith
    have hstep : ((n : ℝ) + 1)⁻¹ < Real.exp (((n + 1 : ℝ))⁻¹) - 1 := by
      have h := Real.add_one_lt_exp (by positivity : ((n + 1 : ℝ))⁻¹ ≠ 0)
      linarith
    have hprod : (Real.exp 1 / 2) * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ <
        Real.exp (harmonic n : ℝ) * (Real.exp (((n + 1 : ℝ))⁻¹) - 1) := by
      calc (Real.exp 1 / 2) * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹
          ≤ Real.exp (harmonic n : ℝ) * ((n : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right hH (by positivity)
        _ < Real.exp (harmonic n : ℝ) * (Real.exp (((n + 1 : ℝ))⁻¹) - 1) :=
            mul_lt_mul_of_pos_left hstep (Real.exp_pos _)
    have hsimp : (Real.exp 1 / 2) * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = Real.exp 1 / 2 := by
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    rw [hsimp] at hprod
    linarith
  · -- Upper bound: `exp (H_n) ≤ (2e / 3) * (n + 1/2)` and `exp (1 / (n + 1)) - 1 < 1 / (n + 1/2)`.
    have hH : Real.exp (harmonic n : ℝ) ≤ (2 * Real.exp 1 / 3) * ((n : ℝ) + 1 / 2) := by
      have h1 : upperSeq n ≤ upperSeq 1 := upperSeq_antitone le_rfl hn
      dsimp only [upperSeq] at h1
      have hH1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
      rw [hH1] at h1
      have hle : (harmonic n : ℝ) ≤ Real.log ((n : ℝ) + 1 / 2) + (1 - Real.log (3 / 2)) := by
        have : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
        rw [Nat.cast_one, this] at h1
        linarith
      have h2 := Real.exp_le_exp.mpr hle
      rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)] at h2
      have hsimp : ((n : ℝ) + 1 / 2) * (Real.exp 1 / (3 / 2)) = (2 * Real.exp 1 / 3) * ((n : ℝ) + 1 / 2) := by
        ring
      linarith
    have hstep : Real.exp (((n + 1 : ℝ))⁻¹) - 1 < 1 / ((n : ℝ) + 1 / 2) := by
      have ht0 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 2) := by positivity
      have hlt := one_sub_mul_exp_two_mul_lt ht0
      have h1mt : (0 : ℝ) < 1 - 1 / (2 * (n : ℝ) + 2) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hexp_lt : Real.exp (((n + 1 : ℝ))⁻¹) <
          (1 + 1 / (2 * (n : ℝ) + 2)) / (1 - 1 / (2 * (n : ℝ) + 2)) := by
        rw [lt_div_iff₀ h1mt, mul_comm]
        have h1 : 2 * (1 / (2 * (n : ℝ) + 2)) = ((n + 1 : ℝ))⁻¹ := by
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]
        rw [← h1]; exact hlt
      have hsub : (1 + 1 / (2 * (n : ℝ) + 2)) / (1 - 1 / (2 * (n : ℝ) + 2)) - 1 =
          1 / ((n : ℝ) + 1 / 2) := by
        have hne1 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
        have hne2 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
        rw [sub_eq_iff_eq_add, div_eq_iff h1mt.ne']
        field_simp [hne1, hne2]; ring
      linarith
    have hstep_pos : 0 < Real.exp (((n + 1 : ℝ))⁻¹) - 1 := by
      have := Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < ((n + 1 : ℝ))⁻¹)
      linarith
    have hprod : Real.exp (harmonic n : ℝ) * (Real.exp (((n + 1 : ℝ))⁻¹) - 1) <
        (2 * Real.exp 1 / 3) * ((n : ℝ) + 1 / 2) * (1 / ((n : ℝ) + 1 / 2)) := by
      calc Real.exp (harmonic n : ℝ) * (Real.exp (((n + 1 : ℝ))⁻¹) - 1)
          ≤ (2 * Real.exp 1 / 3) * ((n : ℝ) + 1 / 2) * (Real.exp (((n + 1 : ℝ))⁻¹) - 1) :=
            mul_le_mul_of_nonneg_right hH hstep_pos.le
        _ < (2 * Real.exp 1 / 3) * ((n : ℝ) + 1 / 2) * (1 / ((n : ℝ) + 1 / 2)) :=
            mul_lt_mul_of_pos_left hstep (by positivity)
    have hsimp : (2 * Real.exp 1 / 3) * ((n : ℝ) + 1 / 2) * (1 / ((n : ℝ) + 1 / 2)) =
        2 * Real.exp 1 / 3 := by
      field_simp [show (n : ℝ) + 1 / 2 ≠ 0 by positivity]
    rw [hsimp] at hprod
    linarith

/-- For `n ≥ 1`, `exp (harmonic n) ≥ 2`, so `⌊exp (harmonic n) - 1⌋ ≥ 1`. -/
private lemma exp_harmonic_ge_two {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ Real.exp (harmonic n : ℝ) := by
  have h1 := harmonic_ge_log_add_one hn
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)] at h2
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have he := Real.exp_one_gt_d9
  nlinarith

/-- Cast of `a n` to `ℤ` for `n ≥ 1`. -/
private lemma a_cast_int {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℤ) = (n : ℤ) + ⌊Real.exp (harmonic n : ℝ) - 1⌋ := by
  dsimp only [a]
  have hnn : 0 ≤ ⌊Real.exp (harmonic n : ℝ) - 1⌋ := by
    rw [Int.floor_nonneg]
    linarith [exp_harmonic_ge_two hn]
  push_cast
  rw [Int.toNat_of_nonneg hnn]

/-- Exact rational value of `harmonic 8 = 761 / 280`. -/
private lemma harmonic_eight : (harmonic 8 : ℝ) = 761 / 280 := by
  norm_num [harmonic, Finset.sum_range_succ]

/-- Numerical certification: `16 / 9 < exp (lowerSeq 8)` and `exp (upperSeq 8) < 41 / 23`. -/
private lemma exp_bounds_at_eight :
    (16 : ℝ) / 9 < Real.exp (lowerSeq 8) ∧ Real.exp (upperSeq 8) < 41 / 23 := by
  have he_gt := Real.exp_one_gt_d9
  have he_lt := Real.exp_one_lt_d9
  constructor
  · -- `lowerSeq 8 = 761/280 - log 8 - 1/16 = 2 + 367/560 - log 8`.
    have hl8 : lowerSeq 8 = 2 + (367 : ℝ) / 560 - Real.log 8 := by
      dsimp only [lowerSeq]
      rw [harmonic_eight]
      norm_num
      ring
    rw [hl8, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    have hexp2 : (2.7182818283 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith
    have hexp_r : (1.925 : ℝ) < Real.exp ((367 : ℝ) / 560) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (367 : ℝ) / 560 by norm_num) 6
      have hsum : (1.925 : ℝ) < ∑ i ∈ Finset.range 6, ((367 : ℝ) / 560) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  · -- `upperSeq 8 = 761/280 - log (17/2) = 2 + 201/280 - log (17/2)`.
    have hu8 : upperSeq 8 = 2 + (201 : ℝ) / 280 - Real.log (17 / 2) := by
      dsimp only [upperSeq]
      rw [harmonic_eight]
      norm_num
    rw [hu8, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 17 / 2)]
    have hexp2 : Real.exp 2 < (2.7182818286 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith
    have hexp_r : Real.exp ((201 : ℝ) / 280) < 2.0501 := by
      have h := Real.exp_bound (x := (201 : ℝ) / 280) (n := 7)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      have hle : Real.exp ((201 : ℝ) / 280) ≤
          (∑ m ∈ Finset.range 7, ((201 : ℝ) / 280) ^ m / m.factorial) +
          |((201 : ℝ) / 280)| ^ 7 * (((7 : ℕ) + 1 : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) := by
        linarith [(abs_le.mp h).2]
      have hnum : (∑ m ∈ Finset.range 7, ((201 : ℝ) / 280) ^ m / m.factorial) +
          |((201 : ℝ) / 280)| ^ 7 * (((7 : ℕ) + 1 : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) < 2.0501 := by
        rw [abs_of_nonneg (by norm_num)]
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 17 / 2)]
    have hpos1 : 0 < Real.exp 2 := Real.exp_pos 2
    have hpos2 : 0 < Real.exp ((201 : ℝ) / 280) := Real.exp_pos _
    nlinarith

end Helpers

/-- Verbatim statement of `OeisA206911.conjecture_1` from `FormalConjectures/OEIS/206911.lean`. -/
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  dsimp only [diff]
  rw [a_cast_int (by omega : 1 ≤ n + 1), a_cast_int hn]
  obtain ⟨hgt, hlt⟩ := exp_harmonic_diff_bounds hn
  set x := Real.exp (harmonic n : ℝ) - 1
  set y := Real.exp (harmonic (n + 1) : ℝ) - 1
  have h1 : 1 < y - x := by dsimp only [x, y]; linarith
  have h2 : y - x < 2 := by dsimp only [x, y]; linarith
  have hfl_ge : ⌊x⌋ + 1 ≤ ⌊y⌋ := by
    have : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ y := by
      push_cast
      linarith [Int.floor_le x]
    exact Int.le_floor.mpr this
  have hfl_le : ⌊y⌋ ≤ ⌊x⌋ + 2 := by
    have : y < ((⌊x⌋ + 3 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one x]
    have hlt3 : ⌊y⌋ < ⌊x⌋ + 3 := Int.floor_lt.mpr this
    omega
  have hgoal : (n + 1 : ℕ) + ⌊y⌋ - ((n : ℤ) + ⌊x⌋) = 1 + (⌊y⌋ - ⌊x⌋) := by push_cast; ring
  rw [hgoal]
  omega

/-- Verbatim statement of `OeisA206911.conjecture_2` from `FormalConjectures/OEIS/206911.lean`. -/
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  -- Show `lowerSeq (n + 1)` is monotone and bounded above, hence converges to some `γ`.
  have hf_mono : Monotone (fun k : ℕ => lowerSeq (k + 1)) :=
    fun i j hij => lowerSeq_mono (by omega) (by omega)
  have hf_bdd : BddAbove (Set.range fun k : ℕ => lowerSeq (k + 1)) := by
    refine ⟨upperSeq 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (lowerSeq_le_upperSeq (by omega)).trans (upperSeq_antitone le_rfl (by omega))
  set γ : ℝ := ⨆ k : ℕ, lowerSeq (k + 1)
  have hlim_f : Filter.Tendsto (fun k : ℕ => lowerSeq (k + 1)) Filter.atTop (nhds γ) :=
    tendsto_atTop_ciSup hf_mono hf_bdd
  -- `lowerSeq 8 ≤ γ ≤ upperSeq 8`.
  have hγ_lo : lowerSeq 8 ≤ γ := le_ciSup hf_bdd 7
  have hγ_hi : γ ≤ upperSeq 8 := by
    apply ciSup_le
    intro k
    by_cases hk : k + 1 ≤ 8
    · exact (lowerSeq_mono (by omega) hk).trans (lowerSeq_le_upperSeq (by omega))
    · exact (lowerSeq_le_upperSeq (by omega)).trans (upperSeq_antitone (by omega) (by omega))
  -- Bounds on `exp γ`: `16 / 9 < exp γ < 41 / 23`.
  have hexp_lo : (16 : ℝ) / 9 < Real.exp γ :=
    exp_bounds_at_eight.1.trans_le (Real.exp_le_exp.mpr hγ_lo)
  have hexp_hi : Real.exp γ < 41 / 23 :=
    (Real.exp_le_exp.mpr hγ_hi).trans_lt exp_bounds_at_eight.2
  -- Show `(harmonic (N + 1) : ℝ) - log (N + 1) → γ`.
  have hlim_Hlog : Filter.Tendsto (fun N : ℕ => (harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds γ) := by
    have hinv0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
      have h2 : Filter.Tendsto (fun N : ℕ => 2 * ((N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) h1
      exact tendsto_const_nhds.div_atTop h2
    have hsum := hlim_f.add hinv0
    rw [add_zero] at hsum
    refine hsum.congr fun N => ?_
    dsimp only [lowerSeq]
    ring
  -- Show `exp (harmonic (N + 1)) / (N + 1) → exp γ`, hence `a (N + 1) / N → 1 + exp γ`.
  have hlim_exp_div : Filter.Tendsto
      (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (Real.exp γ)) := by
    have h1 := (Real.continuous_exp.tendsto γ).comp hlim_Hlog
    refine h1.congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log (by positivity)]
  have hlim_a_div : Filter.Tendsto (fun N : ℕ => ((a (N + 1) : ℝ) - 2) / (N : ℝ))
      Filter.atTop (nhds (1 + Real.exp γ)) := by
    -- Squeeze `((a (N + 1) : ℝ) - 2) / N` between `((N + 1) + exp H_{N+1} - 4) / N` and `((N + 1) + exp H_{N+1} - 3) / N`.
    have hratio : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hN0]
    have hmain : Filter.Tendsto (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.exp γ)) := by
      have h1 := hlim_exp_div.mul hratio
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN1]
    have hlow : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) + Real.exp (harmonic (N + 1) : ℝ) - 4) / (N : ℝ))
        Filter.atTop (nhds (1 + Real.exp γ)) := by
      have h4 : Filter.Tendsto (fun N : ℕ => (4 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 := (hratio.add hmain).sub h4
      rw [sub_zero] at h1
      refine h1.congr fun N => by ring
    have hhigh : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) + Real.exp (harmonic (N + 1) : ℝ) - 3) / (N : ℝ))
        Filter.atTop (nhds (1 + Real.exp γ)) := by
      have h3 : Filter.Tendsto (fun N : ℕ => (3 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 := (hratio.add hmain).sub h3
      rw [sub_zero] at h1
      refine h1.congr fun N => by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have ha : (a (N + 1) : ℝ) = ((N + 1 : ℕ) : ℝ) + (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) := by
        exact_mod_cast a_cast_int (by omega : 1 ≤ N + 1)
      rw [ha]
      have hfl := Int.lt_floor_add_one (Real.exp (harmonic (N + 1) : ℝ) - 1)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have ha : (a (N + 1) : ℝ) = ((N + 1 : ℕ) : ℝ) + (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) := by
        exact_mod_cast a_cast_int (by omega : 1 ≤ N + 1)
      rw [ha]
      have hfl := Int.floor_le (Real.exp (harmonic (N + 1) : ℝ) - 1)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  -- Linear relations between `count2 N`, `count3 N`, `N`, and `a (N + 1) - 2`.
  have ha1 : a 1 = 2 := by
    have hfl : ⌊Real.exp 1 - 1⌋ = 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> { norm_num; linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9] }
    have hH1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
    unfold a
    rw [hH1, hfl]
    rfl
  have hsum_counts : ∀ N : ℕ, count2 N + count3 N = N := by
    intro N
    dsimp only [count2, count3]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ n ∈ Finset.range N,
        (if diff (n + 1) = 2 then 1 else 0) + (if diff (n + 1) = 3 then 1 else 0) = 1 := by
      intro n _
      rcases conjecture_1 (n + 1) (by omega) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl h1]
    simp
  have hweighted : ∀ N : ℕ, 2 * (count2 N : ℤ) + 3 * (count3 N : ℤ) = (a (N + 1) : ℤ) - 2 := by
    intro N
    have htel : ∑ n ∈ Finset.range N, diff (n + 1) = (a (N + 1) : ℤ) - (a 1 : ℤ) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [diff]
        ring
    have hstep : ∀ n ∈ Finset.range N,
        2 * (if diff (n + 1) = 2 then (1 : ℤ) else 0) +
        3 * (if diff (n + 1) = 3 then (1 : ℤ) else 0) = diff (n + 1) := by
      intro n _
      rcases conjecture_1 (n + 1) (by omega) with h | h <;> simp [h]
    calc 2 * (count2 N : ℤ) + 3 * (count3 N : ℤ)
        = ∑ n ∈ Finset.range N,
            (2 * (if diff (n + 1) = 2 then (1 : ℤ) else 0) +
             3 * (if diff (n + 1) = 3 then (1 : ℤ) else 0)) := by
          dsimp only [count2, count3]
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ n ∈ Finset.range N, diff (n + 1) := Finset.sum_congr rfl hstep
      _ = (a (N + 1) : ℤ) - 2 := by rw [htel, ha1]; rfl
  -- Express `(count3 N : ℝ) / N` and `(count2 N : ℝ) / N` in terms of `((a (N + 1) : ℝ) - 2) / N`.
  have hlim3 : Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (Real.exp γ - 1)) := by
    have h1 := hlim_a_div.sub (tendsto_const_nhds (x := (2 : ℝ)))
    rw [show 1 + Real.exp γ - 2 = Real.exp γ - 1 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsc : (count2 N : ℝ) + (count3 N : ℝ) = (N : ℝ) := by exact_mod_cast hsum_counts N
    have hw : 2 * (count2 N : ℝ) + 3 * (count3 N : ℝ) = (a (N + 1) : ℝ) - 2 := by
      exact_mod_cast hweighted N
    have hc3 : (count3 N : ℝ) = ((a (N + 1) : ℝ) - 2) - 2 * (N : ℝ) := by linarith
    rw [hc3]; field_simp [hN0]
  have hlim2 : Filter.Tendsto (fun N : ℕ => (count2 N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (2 - Real.exp γ)) := by
    have h1 := (tendsto_const_nhds (x := (3 : ℝ))).sub hlim_a_div
    rw [show 3 - (1 + Real.exp γ) = 2 - Real.exp γ by ring] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsc : (count2 N : ℝ) + (count3 N : ℝ) = (N : ℝ) := by exact_mod_cast hsum_counts N
    have hw : 2 * (count2 N : ℝ) + 3 * (count3 N : ℝ) = (a (N + 1) : ℝ) - 2 := by
      exact_mod_cast hweighted N
    have hc2 : (count2 N : ℝ) = 3 * (N : ℝ) - ((a (N + 1) : ℝ) - 2) := by linarith
    rw [hc2]; field_simp [hN0]
  -- Conclude with `l = (exp γ - 1) / (2 - exp γ) ∈ (3.5, 3.6)`.
  refine ⟨(Real.exp γ - 1) / (2 - Real.exp γ), ?_, ?_, ?_⟩
  · have hden : 0 < 2 - Real.exp γ := by linarith
    rw [lt_div_iff₀ hden]
    linarith
  · have hden : 0 < 2 - Real.exp γ := by linarith
    rw [div_lt_iff₀ hden]
    linarith
  · have hden_ne : 2 - Real.exp γ ≠ 0 := by linarith
    have hdiv := hlim3.div hlim2 hden_ne
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_div_div_cancel_right₀ hN0 _ _

end OeisA206911

#print axioms OeisA206911.conjecture_1
#print axioms OeisA206911.conjecture_2
