/-
Verified Lean 4.36.0 bridge for FormalConjectures/ErdosProblems/771.lean:
  - `Erdos771.erdos_771.variants.erdos_graham_lower`:
    `∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 / 2 - ε) * ((n : ℝ) / Real.log n) ≤ f n`
    (Erdős–Graham lower bound `f(n) ≥ (1/2 - o(1)) n / log n`.)

Discovered blindly by CanonEngine (`zero_pr_blind_results.json` #48, text-derived query features
against 41,205 strict-clean kernel-extracted theorems):
  - Retrieved lead: `Nat.rosser_nth_prime_lower_bound` (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof`,
    `hybrid_rank = 1`, `rrf = 0.02455`, `io_rank = 20`, `io_bm25 = 22.46`, `lex_rank = 23`, `proof_deps = 458`).

Proof dependency actually invoked (clean `PaperLib`, standard Lean axioms only):
  - `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld`
    (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound`, index `proof_deps = 436`).

Zero conflicting open PRs found via `gh pr list -R google-deepmind/formal-conjectures
--state open --search "771" / "IsAdmissible" / "erdos_graham_lower" / "Erdos771"` on 2026-12-07.

Proof architecture:
  1. Fix `ε > 0` (the case `1/2 ≤ ε` is immediate); for `ε < 1/2`, set `δ = ε / 2`, so
     `1 / (2 + δ) > 1/2 - ε / 2`.
  2. For sufficiently large `n` and `x = (2 + δ) * Real.log n`, `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld`
     gives `Chebyshev.theta x ≥ x * (1 - 1 / (2 * Real.log x)) > 2 * Real.log n = Real.log (n^2)`.
  3. Given any `m ≥ 1`:
     - If `n^2 < m`, any `k`-element subset of `Icc 1 n` (with `k ≤ n`) has subset sums
       at most `∑_{a ∈ Icc 1 n} a ≤ n^2 < m`.
     - If `m ≤ n^2`, then `∏_{p ≤ x} p = exp(Chebyshev.theta x) > n^2 ≥ m`,
       so some prime `p ≤ x` does not divide `m`. The `⌊n / p⌋` positive multiples
       `{j * p | 1 ≤ j ≤ n / p} ⊆ Icc 1 n` have all subset sums divisible by `p`, hence never
       equal to `m`, and `n / p ≥ ⌊n / x⌋₊ ≥ ⌈(1/2 - ε) * (n / Real.log n)⌉₊`.
  4. Taking a `k`-element subset yields `IsAdmissible n k`, whence `(1/2 - ε) * (n / Real.log n) ≤ k ≤ f n`.
-/

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound

open Filter Asymptotics

namespace Erdos771

/-- `IsAdmissible n k` says that for every $m \geq 1$ there is a $k$-element
$S \subseteq \{1,\ldots,n\}$ such that no subset of $S$ sums to $m$. -/
def IsAdmissible (n k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ S ⊆ Finset.Icc 1 n, S.card = k ∧ ∀ A ⊆ S, (∑ a ∈ A, a) ≠ m

/-- $f(n)$: the largest $k$ such that for every $m \geq 1$ there is a $k$-element
$S \subseteq \{1,\ldots,n\}$ with $m \neq \sum_{a \in A} a$ for all $A \subseteq S$. The set of
such $k$ contains $0$ and is bounded by $n$, so `sSup` is its maximum. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | IsAdmissible n k}

private lemma isAdmissible_le {n k : ℕ} (h : IsAdmissible n k) : k ≤ n := by
  obtain ⟨S, hS, rfl, -⟩ := h 1 le_rfl
  simpa using Finset.card_le_card hS

private lemma le_f {n k : ℕ} (h : IsAdmissible n k) : k ≤ f n :=
  le_csSup ⟨n, fun _ hk => isAdmissible_le hk⟩ h

private lemma sum_Icc_one_le_sq (n : ℕ) (hn : 1 ≤ n) :
    ∑ a ∈ Finset.Icc 1 n, a ≤ n ^ 2 := by
  have h2 : 2 * ∑ a ∈ Finset.Icc 1 n, a = n * (n + 1) := by
    have hrange : ∑ a ∈ Finset.Icc 1 n, a = ∑ a ∈ Finset.range (n + 1), a := by
      have h1 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h1, Finset.sum_insert (by simp)]
      simp
    rw [hrange]
    simpa [mul_comm] using Finset.sum_range_id_mul_two (n + 1)
  nlinarith

private lemma exists_prime_le_not_dvd_of_theta_gt {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (htheta : Real.log (m : ℝ) < Chebyshev.theta x) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ x ∧ ¬ p ∣ m := by
  let P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  have hlog_prod : Real.log ((P.prod id : ℕ) : ℝ) = Chebyshev.theta x := by
    rw [Chebyshev.theta]
    have hcast : ((P.prod id : ℕ) : ℝ) = P.prod (fun p => (p : ℝ)) := by
      simp
    rw [hcast, Real.log_prod]
    · simp only [P]
      rfl
    · intro p hp
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      exact Nat.cast_ne_zero.mpr hp'.ne_zero
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : (0 : ℝ) < ((P.prod id : ℕ) : ℝ) := by
    have : 0 < P.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact Nat.cast_pos.mpr this
  have hprod_gt : m < P.prod id := by
    have h1 : Real.log (m : ℝ) < Real.log ((P.prod id : ℕ) : ℝ) := hlog_prod.symm ▸ htheta
    have h2 : (m : ℝ) < ((P.prod id : ℕ) : ℝ) := by
      have := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log hm_pos, Real.exp_log hprod_pos] at this
    exact_mod_cast h2
  have hndvd : ¬ P.prod id ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hprod_gt
  by_contra hall
  push Not at hall
  have hdvd_all : ∀ p ∈ P, p ∣ m := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le : (p : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Iic.mp hp_mem.1)) (Nat.floor_le hx)
    exact hall p hp_mem.2 hp_le
  have hdvd_prod : P.prod id ∣ m :=
    Finset.prod_primes_dvd m (fun p hp => (Finset.mem_filter.mp hp).2.prime) hdvd_all
  exact hndvd hdvd_prod

/--
Erdős and Graham proved the lower bound
$$f(n)\geq \left(\frac{1}{2}+o(1)\right)\frac{n}{\log n}.$$
Their proof is to note that we can assume that $m< \binom{n+1}{2}$ and then, for any $m$, take
$S=\{ kp : 1\leq k<\frac{n}{p}\}$ where $p$ is the least prime that does not divide $m$
(so $p<(2+o(1))\log n$).
-/
theorem erdos_771.variants.erdos_graham_lower :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 / 2 - ε) * ((n : ℝ) / Real.log n) ≤ f n := by
  intro ε hε
  by_cases hbig : 1 / 2 ≤ ε
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hle : (1 / 2 - ε) * ((n : ℝ) / Real.log n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) hlog)
    exact le_trans hle (Nat.cast_nonneg _)
  · push Not at hbig
    -- Choose δ > 0 with 1 / (2 + δ) > 1/2 - ε/2
    set δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    have hfrac_gap : 1 / 2 - ε / 2 < 1 / (2 + δ) := by
      rw [lt_div_iff₀ (by linarith : 0 < 2 + δ)]
      dsimp only [δ]
      nlinarith
    -- Pick x_0 ≥ 750000 large enough that 1 / (2 * log x) < δ / (4 + 2 * δ)
    set c_err : ℝ := δ / (4 + 2 * δ)
    have hc_err : 0 < c_err := by positivity
    set X0 : ℝ := max 750000 (Real.exp (1 / c_err))
    have hX0_pos : 0 < X0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 750000) (le_max_left _ _)
    -- Also need n / log n ≥ 2 / ε so subtracting 1 still beats (1/2 - ε) * (n / log n)
    have htend_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have htend_div : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
      -- log n ≤ 2 √n gives n / log n ≥ √n / 2 → ∞
      refine Filter.tendsto_atTop_mono' atTop (f₁ := fun n : ℕ => Real.sqrt (n : ℝ) / 2) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have hsq : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
            le_trans (Real.log_le_sub_one_of_pos hsqrt_pos) (by linarith)
          rw [Real.log_sqrt hn_pos.le] at hsq
          linarith
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog_pos]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith
      · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num : (0 : ℝ) < 2)
    have hev_x : ∀ᶠ n : ℕ in atTop, X0 ≤ (2 + δ) * Real.log (n : ℝ) := by
      filter_upwards [htend_log.eventually_ge_atTop (X0 / (2 + δ))] with n hn
      have h2δ : 0 < 2 + δ := by linarith
      exact (div_le_iff₀' h2δ).mp hn
    have hev_div : ∀ᶠ n : ℕ in atTop, 4 / ε ≤ (n : ℝ) / Real.log (n : ℝ) :=
      htend_div.eventually_ge_atTop (4 / ε)
    filter_upwards [Filter.eventually_ge_atTop 4, hev_x, hev_div] with n hn hnx hndiv
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set x : ℝ := (2 + δ) * Real.log (n : ℝ)
    have hx_ge : 750000 ≤ x := le_trans (le_max_left _ _) hnx
    have hx_pos : 0 < x := by linarith
    have hx_exp : Real.exp (1 / c_err) ≤ x := le_trans (le_max_right _ _) hnx
    have hlogx_ge : 1 / c_err ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_exp
      rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx_ge
    have herr_le : 1 / (2 * Real.log x) ≤ c_err / 2 := by
      have h1 : 1 / Real.log x ≤ c_err := by
        rw [div_le_iff₀ hlogx_pos]
        have := (div_le_iff₀ hc_err).mp hlogx_ge
        linarith
      linarith [show 1 / (2 * Real.log x) = (1 / Real.log x) / 2 by ring]
    have htheta_rs : x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x :=
      ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld hx_ge
    have htheta_gt : Real.log ((n ^ 2 : ℕ) : ℝ) < Chebyshev.theta x := by
      have hlog_sq : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
        push_cast
        rw [Real.log_pow]
        ring
      rw [hlog_sq]
      have h1 : (2 + δ) * (1 - c_err / 2) = 2 + 3 * δ / 4 := by
        dsimp only [c_err]
        field_simp [show (4 : ℝ) + 2 * δ ≠ 0 by linarith]
        ring
      have h2 : (2 + δ) * (1 - c_err / 2) * Real.log (n : ℝ) ≤ x * (1 - 1 / (2 * Real.log x)) := by
        dsimp only [x]
        have hsub : 1 - c_err / 2 ≤ 1 - 1 / (2 * Real.log x) := by linarith
        nlinarith
      nlinarith
    set k : ℕ := ⌈(1 / 2 - ε) * ((n : ℝ) / Real.log (n : ℝ))⌉₊
    have hk_le_floor : k ≤ ⌊(n : ℝ) / x⌋₊ := by
      have hgap_mul : (1 / 2 - ε) * ((n : ℝ) / Real.log (n : ℝ)) + 2 ≤ (n : ℝ) / x := by
        have hnx_eq : (n : ℝ) / x = (1 / (2 + δ)) * ((n : ℝ) / Real.log (n : ℝ)) := by
          dsimp only [x]
          field_simp [hlog_pos.ne', show (2 : ℝ) + δ ≠ 0 by linarith]
        rw [hnx_eq]
        have hdiff : (ε / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≥ 2 := by
          have := (div_le_iff₀ hε).mp hndiv
          linarith
        have hdiff2 : (1 / (2 + δ) - (1 / 2 - ε)) * ((n : ℝ) / Real.log (n : ℝ)) ≥ 2 := by
          have : ε / 2 ≤ 1 / (2 + δ) - (1 / 2 - ε) := by linarith
          have hpos_d : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
          nlinarith
        linarith
      have hceil_lt : (k : ℝ) < (1 / 2 - ε) * ((n : ℝ) / Real.log (n : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith) (div_nonneg hn_pos.le hlog_pos.le))
      have hfloor_gt : (n : ℝ) / x - 1 < (⌊(n : ℝ) / x⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hle_real : (k : ℝ) ≤ (⌊(n : ℝ) / x⌋₊ : ℝ) := by linarith
      exact_mod_cast hle_real
    have hk_le_n : k ≤ n := by
      have hx1 : 1 ≤ x := by linarith
      have hdiv_le : (n : ℝ) / x ≤ (n : ℝ) := div_le_self hn_pos.le hx1
      have hfl_le : ⌊(n : ℝ) / x⌋₊ ≤ n := Nat.floor_le_of_le hdiv_le
      exact le_trans hk_le_floor hfl_le
    have hadm : IsAdmissible n k := by
      intro m hm
      by_cases hmlarge : n ^ 2 < m
      · obtain ⟨S, hS_sub, hS_card⟩ :=
          Finset.exists_subset_card_eq (s := Finset.Icc 1 n) (by simpa using hk_le_n)
        refine ⟨S, hS_sub, hS_card, fun A hA heq => ?_⟩
        have hsum_le : ∑ a ∈ A, a ≤ n ^ 2 :=
          le_trans (Finset.sum_le_sum_of_subset (Finset.Subset.trans hA hS_sub))
            (sum_Icc_one_le_sq n (by omega))
        omega
      · push Not at hmlarge
        have htheta_m : Real.log (m : ℝ) < Chebyshev.theta x := by
          have hm_le : Real.log (m : ℝ) ≤ Real.log ((n ^ 2 : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmlarge)
          linarith
        obtain ⟨p, hp_prime, hp_le, hp_ndvd⟩ :=
          exists_prime_le_not_dvd_of_theta_gt hx_pos.le hm htheta_m
        have hp_pos : 0 < p := hp_prime.pos
        let M : Finset ℕ := (Finset.Icc 1 (n / p)).image (fun j => j * p)
        have hM_sub : M ⊆ Finset.Icc 1 n := by
          intro a ha
          rw [Finset.mem_image] at ha
          obtain ⟨j, hj, rfl⟩ := ha
          rw [Finset.mem_Icc] at hj ⊢
          refine ⟨by nlinarith [hp_pos], ?_⟩
          exact le_trans (Nat.mul_le_mul_right p hj.2) (Nat.div_mul_le_self n p)
        have hM_card : M.card = n / p := by
          rw [Finset.card_image_of_injective _ (fun j1 j2 h => Nat.eq_of_mul_eq_mul_right hp_pos h)]
          simp
        have hk_le_M : k ≤ M.card := by
          rw [hM_card]
          have hdiv_ge : (n : ℝ) / x ≤ (n : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hp_pos) hp_le
          have hfl_ge : ⌊(n : ℝ) / x⌋₊ ≤ ⌊(n : ℝ) / (p : ℝ)⌋₊ := Nat.floor_mono hdiv_ge
          have hnat_div : ⌊(n : ℝ) / (p : ℝ)⌋₊ = n / p := Nat.floor_div_eq_div n p
          omega
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_le_M
        refine ⟨S, Finset.Subset.trans hS_sub hM_sub, hS_card, fun A hA heq => ?_⟩
        have hdvd_sum : p ∣ ∑ a ∈ A, a := by
          apply Finset.dvd_sum
          intro a ha
          have haM : a ∈ M := hS_sub (hA ha)
          rw [Finset.mem_image] at haM
          obtain ⟨j, _, rfl⟩ := haM
          exact dvd_mul_left p j
        rw [heq] at hdvd_sum
        exact hp_ndvd hdvd_sum
    have hkf : k ≤ f n := le_f hadm
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hkf)

end Erdos771

#print axioms Erdos771.erdos_771.variants.erdos_graham_lower
