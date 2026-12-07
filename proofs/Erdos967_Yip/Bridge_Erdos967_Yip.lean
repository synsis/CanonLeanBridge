/-
Verified Lean 4.36.0 proof for FormalConjectures/ErdosProblems/967.lean:
  - `Erdos967.erdos_967.variants.yip`:
    `(t : ℝ) (ht : t ≠ 0) :
      ∃ a : ℕ → ℕ, StrictMono a ∧ 1 < a 0 ∧ Summable (fun k : ℕ => 1 / (a k : ℝ)) ∧
        (1 + (∑' k, summand t (a k)) = 0)`
    (F. Yip, arXiv:2512.16528 (2025): for every real `t ≠ 0`, there is a strictly increasing
    sequence `1 < a 0 < a 1 < ...` with `∑ 1/a_k < ∞` and `1 + ∑ 1/a_k^(1 + it) = 0`.)

Zero conflicting open PRs found via `gh pr list -R google-deepmind/formal-conjectures
--state open --search "967" / "yip" / "Ingham" / "Erdos967"` on 2026-12-07.
Self-contained Mathlib v4.36.0 proof (standard Lean axioms only).

Proof architecture:
  1. By complex conjugation (`summand (-t) n = starRingEnd ℂ (summand t n)`), reduce to `t > 0`.
  2. For `n ≥ 1`, `summand t n = (1/n) * exp(-i * t * log n)`, so
     `Re(summand t n) = cos(t log n)/n`, `Im(summand t n) = -sin(t log n)/n`, and `‖summand t n‖ = 1/n`.
  3. Define two disjoint subsets `S_pos, S_neg ⊆ {n ≥ 2}` where `Re(summand t n) ≤ -1/(2n)` and
     `Im(summand t n) ≥ 1/(2n)` (resp. `≤ -1/(2n)`), populated by the logarithmic angle windows
     `t log n ∈ 2πm + [7π/6, 4π/3]` and `t log n ∈ 2πm + [2π/3, 5π/6]`. Each sufficiently large
     block (`m ≥ m₀`) contributes reciprocal sum bounded below by `(1 - exp(-π/(6t))) / 2`, so both
     `S_pos` and `S_neg` are infinite with divergent reciprocal sums.
  4. A two-pointer greedy recursion over the increasing enumerations `p` of `S_pos` and `q` of
     `S_neg` keeps the remainder `r_k = -1 - ∑_{j < k} summand t (b_j)` inside the cone
     `r_k.re < 0`, `|r_k.im| ≤ -r_k.re / 2`. Since every step satisfies `1/b_k ≤ -2 Re(summand t b_k)`,
     we have `∑ 1/b_k ≤ 2 < ∞`. If `r_k.re` remained bounded away from `0`, at least one pointer
     would eventually stop skipping indices and exhaust a tail of `p` or `q`, contradicting
     divergence of its reciprocal sum. Thus `r_k → 0`, i.e., `∑' k, summand t (b k) = -1`.
  5. Re-index the injective sequence `b` in strictly increasing order via `Nat.nth (· ∈ Set.range b)`;
     absolute summability preserves both `Summable (1 / a k)` and `1 + ∑' k, summand t (a k) = 0`.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open Filter Finset
open scoped Topology

namespace Erdos967

/-- The summand $\frac{1}{n^{1+it}}$, for a natural number $n$ and $t\in\mathbb{R}$. -/
noncomputable def summand (t : ℝ) (n : ℕ) : ℂ := 1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)

section Helpers

private lemma summand_eq_mul_exp (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    summand t n = ((1 / (n : ℝ) : ℝ) : ℂ) * Complex.exp (-(t * Real.log n : ℝ) * Complex.I) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold summand
  rw [Complex.cpow_def_of_ne_zero hnC]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hnR.le]
  rw [hlog]
  have hexp :
      (Real.log (n : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I) =
        (Real.log (n : ℝ) : ℂ) + (t * Real.log (n : ℝ) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnR]
  rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
  push_cast
  ring_nf

private lemma summand_re (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (summand t n).re = Real.cos (t * Real.log n) / (n : ℝ) := by
  rw [summand_eq_mul_exp t hn]
  have h1 : (-(t * Real.log n : ℝ) * Complex.I) = (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  simp [Real.cos_neg, div_eq_mul_inv, mul_comm]

private lemma summand_im (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (summand t n).im = -Real.sin (t * Real.log n) / (n : ℝ) := by
  rw [summand_eq_mul_exp t hn]
  have h1 : (-(t * Real.log n : ℝ) * Complex.I) = (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
  simp [Real.sin_neg, div_eq_mul_inv, mul_comm]

private lemma summand_norm (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖summand t n‖ = 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [summand_eq_mul_exp t hn, norm_mul, Complex.norm_real]
  have h1 : (-(t * Real.log n : ℝ) * Complex.I) = (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by positivity)]

private lemma summand_neg_eq_conj (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    summand (-t) n = starRingEnd ℂ (summand t n) := by
  apply Complex.ext
  · simp [summand_re (-t) hn, summand_re t hn, Real.cos_neg]
  · simp [summand_im (-t) hn, summand_im t hn, Real.sin_neg]
    ring

private def SPos (t : ℝ) : Set ℕ :=
  {n | 2 ≤ n ∧ (summand t n).re ≤ -(1 / (2 * (n : ℝ))) ∧ 1 / (2 * (n : ℝ)) ≤ (summand t n).im}

private def SNeg (t : ℝ) : Set ℕ :=
  {n | 2 ≤ n ∧ (summand t n).re ≤ -(1 / (2 * (n : ℝ))) ∧ (summand t n).im ≤ -(1 / (2 * (n : ℝ)))}

private lemma disjoint_SPos_SNeg (t : ℝ) : Disjoint (SPos t) (SNeg t) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  have hn2 : 2 ≤ n := h1.1
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  linarith [h1.2.2, h2.2.2]

private lemma cos_le_neg_half_of_mem_Icc_two_pi_div_three {x : ℝ}
    (hx1 : 2 * Real.pi / 3 ≤ x) (hx2 : x ≤ 5 * Real.pi / 6) :
    Real.cos x ≤ -(1 / 2) := by
  have h1 : Real.cos x ≤ Real.cos (2 * Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hx1
  have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

private lemma sin_ge_half_of_mem_Icc_two_pi_div_three {x : ℝ}
    (hx1 : 2 * Real.pi / 3 ≤ x) (hx2 : x ≤ 5 * Real.pi / 6) :
    (1 / 2 : ℝ) ≤ Real.sin x := by
  have h1 : Real.sin (5 * Real.pi / 6) ≤ Real.sin x := by
    have hsub1 : Real.pi - x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsub2 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmono := Real.strictMonoOn_sin.monotoneOn hsub2 hsub1 (by linarith)
    rw [Real.sin_pi_sub] at hmono
    have h56 : Real.sin (5 * Real.pi / 6) = Real.sin (Real.pi / 6) := by
      have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [this, Real.sin_pi_sub]
    linarith
  have hval : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_six]
  linarith

private lemma cos_le_neg_half_of_mem_Icc_seven_pi_div_six {x : ℝ}
    (hx1 : 7 * Real.pi / 6 ≤ x) (hx2 : x ≤ 4 * Real.pi / 3) :
    Real.cos x ≤ -(1 / 2) := by
  have hshift : x = (x - Real.pi) + Real.pi := by ring
  rw [hshift, Real.cos_add_pi]
  have hsub1 : x - Real.pi ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsub2 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmono := Real.strictAntiOn_cos.antitoneOn hsub1 hsub2 (by linarith)
  rw [Real.cos_pi_div_three] at hmono
  linarith

private lemma sin_le_neg_half_of_mem_Icc_seven_pi_div_six {x : ℝ}
    (hx1 : 7 * Real.pi / 6 ≤ x) (hx2 : x ≤ 4 * Real.pi / 3) :
    Real.sin x ≤ -(1 / 2) := by
  have hshift : x = (x - Real.pi) + Real.pi := by ring
  rw [hshift, Real.sin_add_pi]
  have hsub1 : x - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsub2 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmono := Real.strictMonoOn_sin.monotoneOn hsub2 hsub1 (by linarith)
  rw [Real.sin_pi_div_six] at hmono
  linarith

/-- For any positive `t` and angle window `[α, β]` of width `0 < β - α < 2π`, the integers `n ≥ 2`
with `t * log n ∈ 2πm + [α, β]` (for some `m : ℕ`) form a set whose tail above any `N` has
unbounded finite reciprocal sums. -/
private lemma exists_finset_window_sum_gt {t α β : ℝ} (ht : 0 < t) (hαβ : α < β)
    (hgap : β - α < 2 * Real.pi) (S : Set ℕ)
    (hS : ∀ (m n : ℕ), 2 ≤ n →
      2 * Real.pi * (m : ℝ) + α ≤ t * Real.log (n : ℝ) →
      t * Real.log (n : ℝ) ≤ 2 * Real.pi * (m : ℝ) + β → n ∈ S)
    (N : ℕ) (B : ℝ) :
    ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ S ∧ N ≤ n) ∧ B < ∑ n ∈ F, (1 / (n : ℝ)) := by
  set γ : ℝ := (β - α) / t
  have hγ : 0 < γ := by positivity
  have hexpγ : 1 < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  set c : ℝ := (1 - Real.exp (-γ)) / 2
  have hc : 0 < c := by
    have : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [c]
    linarith
  set M_real : ℝ := max (max 2 (N : ℝ)) (2 / (Real.exp γ - 1))
  have hM_pos : 0 < M_real := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Pick m0 large enough that L_m ≥ M_real for all m ≥ m0.
  obtain ⟨m0, hm0⟩ := exists_nat_gt ((t * Real.log M_real - α) / (2 * Real.pi))
  -- Pick K blocks so K * c > B.
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 B / c)
  have hKc : B < (K : ℝ) * c := by
    have h1 : max 0 B < (K : ℝ) * c := (div_lt_iff₀ hc).mp hK
    exact lt_of_le_of_lt (le_max_right 0 B) h1
  let L : ℕ → ℝ := fun m => Real.exp ((2 * Real.pi * (m : ℝ) + α) / t)
  let R : ℕ → ℝ := fun m => Real.exp ((2 * Real.pi * (m : ℝ) + β) / t)
  let blk : ℕ → Finset ℕ := fun m => Finset.Icc ⌈L m⌉₊ ⌊R m⌋₊
  have hL_ge : ∀ m, m0 ≤ m → M_real ≤ L m := by
    intro m hm
    have h1 : (t * Real.log M_real - α) / (2 * Real.pi) < (m : ℝ) :=
      lt_of_lt_of_le hm0 (Nat.cast_le.mpr hm)
    have h2 : t * Real.log M_real < 2 * Real.pi * (m : ℝ) + α := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have := (div_lt_iff₀ h2pi).mp h1
      linarith
    have h3 : Real.log M_real < (2 * Real.pi * (m : ℝ) + α) / t := (lt_div_iff₀ ht).mpr (by linarith)
    have := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log hM_pos] at this
    exact this.le
  have hR_eq : ∀ m, R m = L m * Real.exp γ := by
    intro m
    dsimp only [R, L, γ]
    rw [← Real.exp_add]
    congr 1
    ring
  have hblk_mem : ∀ m, m0 ≤ m → ∀ n ∈ blk m, n ∈ S ∧ N ≤ n := by
    intro m hm n hn
    rw [Finset.mem_Icc] at hn
    have hLn : L m ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn.1)
    have hnR : (n : ℝ) ≤ R m := le_trans (Nat.cast_le.mpr hn.2) (Nat.floor_le (Real.exp_pos _).le)
    have hLM : M_real ≤ L m := hL_ge m hm
    have h2n : (2 : ℝ) ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hLM hLn)
    have hNn : (N : ℝ) ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hLM hLn)
    have hn_ge2 : 2 ≤ n := by exact_mod_cast h2n
    have hn_geN : N ≤ n := by exact_mod_cast hNn
    have hlog_lo : (2 * Real.pi * (m : ℝ) + α) / t ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hLn
      rwa [Real.log_exp] at h
    have hlog_hi : Real.log (n : ℝ) ≤ (2 * Real.pi * (m : ℝ) + β) / t := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ)) hnR
      rwa [Real.log_exp] at h
    refine ⟨hS m n hn_ge2 ?_ ?_, hn_geN⟩
    · have := (div_le_iff₀ ht).mp hlog_lo; linarith
    · have := (le_div_iff₀ ht).mp hlog_hi; linarith
  have hblk_sum : ∀ m, m0 ≤ m → c ≤ ∑ n ∈ blk m, (1 / (n : ℝ)) := by
    intro m hm
    have hLM : M_real ≤ L m := hL_ge m hm
    have hL_gap : 2 / (Real.exp γ - 1) ≤ L m := le_trans (le_max_right _ _) hLM
    have hdiff : 2 ≤ R m - L m := by
      rw [hR_eq m]
      have hpos : 0 < Real.exp γ - 1 := by linarith
      have := (div_le_iff₀ hpos).mp hL_gap
      linarith
    have hceil_lt : (⌈L m⌉₊ : ℝ) < L m + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hfloor_gt : R m - 1 < (⌊R m⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hle_cf : ⌈L m⌉₊ ≤ ⌊R m⌋₊ := by
      have : (⌈L m⌉₊ : ℝ) ≤ (⌊R m⌋₊ : ℝ) := by linarith
      exact_mod_cast this
    have hcard_ge : (R m - L m) / 2 ≤ ((blk m).card : ℝ) := by
      have hcard : (blk m).card = ⌊R m⌋₊ + 1 - ⌈L m⌉₊ := Nat.card_Icc _ _
      rw [hcard, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    have hterm : ∀ n ∈ blk m, 1 / R m ≤ 1 / (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        have hLn : L m ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn.1)
        exact lt_of_lt_of_le (Real.exp_pos _) hLn
      have hnR : (n : ℝ) ≤ R m := le_trans (Nat.cast_le.mpr hn.2) (Nat.floor_le (Real.exp_pos _).le)
      exact one_div_le_one_div_of_le hnpos hnR
    have hsum_ge : ((blk m).card : ℝ) * (1 / R m) ≤ ∑ n ∈ blk m, (1 / (n : ℝ)) := by
      calc
        ((blk m).card : ℝ) * (1 / R m) = ∑ _n ∈ blk m, (1 / R m) := by simp
        _ ≤ ∑ n ∈ blk m, (1 / (n : ℝ)) := Finset.sum_le_sum hterm
    have hRpos : 0 < R m := Real.exp_pos _
    have hfrac : (R m - L m) / 2 * (1 / R m) = c := by
      rw [hR_eq m]
      have hLpos : L m ≠ 0 := (Real.exp_pos _).ne'
      have hEpos : Real.exp γ ≠ 0 := (Real.exp_pos _).ne'
      dsimp only [c]
      rw [Real.exp_neg]
      field_simp [hLpos, hEpos]
    calc
      c = (R m - L m) / 2 * (1 / R m) := hfrac.symm
      _ ≤ ((blk m).card : ℝ) * (1 / R m) := by
        apply mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ ≤ ∑ n ∈ blk m, (1 / (n : ℝ)) := hsum_ge
  have hdisj_lt : ∀ {m1 m2 : ℕ}, m1 < m2 → Disjoint (blk m1) (blk m2) := by
    intro m1 m2 hlt
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1 hn2
    have hnR1 : (n : ℝ) ≤ R m1 := le_trans (Nat.cast_le.mpr hn1.2) (Nat.floor_le (Real.exp_pos _).le)
    have hL2n : L m2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn2.1)
    have hRL : R m1 < L m2 := by
      dsimp only [R, L]
      apply Real.exp_lt_exp.mpr
      apply div_lt_div_of_pos_right _ ht
      have hm12 : (m1 : ℝ) + 1 ≤ (m2 : ℝ) := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico m0 (m0 + K)) : Set ℕ) blk := by
    intro m1 _ m2 _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hlt).symm
  refine ⟨(Finset.Ico m0 (m0 + K)).biUnion blk, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_biUnion] at hn
    obtain ⟨m, hm, hnm⟩ := hn
    rw [Finset.mem_Ico] at hm
    exact hblk_mem m hm.1 n hnm
  · rw [Finset.sum_biUnion hdisj]
    have hge : (K : ℝ) * c ≤ ∑ m ∈ Finset.Ico m0 (m0 + K), ∑ n ∈ blk m, (1 / (n : ℝ)) := by
      calc
        (K : ℝ) * c = ∑ _m ∈ Finset.Ico m0 (m0 + K), c := by simp [Nat.card_Ico]
        _ ≤ ∑ m ∈ Finset.Ico m0 (m0 + K), ∑ n ∈ blk m, (1 / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_Ico] at hm
          exact hblk_sum m hm.1
    linarith

private lemma SPos_unbounded_sum {t : ℝ} (ht : 0 < t) (N : ℕ) (B : ℝ) :
    ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ SPos t ∧ N ≤ n) ∧ B < ∑ n ∈ F, (1 / (n : ℝ)) := by
  refine exists_finset_window_sum_gt ht
    (α := 7 * Real.pi / 6) (β := 4 * Real.pi / 3)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (SPos t) ?_ N B
  intro m n hn2 hlo hhi
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := t * Real.log (n : ℝ) - 2 * Real.pi * (m : ℝ)
  have hx1 : 7 * Real.pi / 6 ≤ x := by linarith
  have hx2 : x ≤ 4 * Real.pi / 3 := by linarith
  have htx : t * Real.log (n : ℝ) = x + (m : ℝ) * (2 * Real.pi) := by ring
  have hcos : Real.cos (t * Real.log (n : ℝ)) ≤ -(1 / 2) := by
    rw [htx, Real.cos_add_nat_mul_two_pi]
    exact cos_le_neg_half_of_mem_Icc_seven_pi_div_six hx1 hx2
  have hsin : Real.sin (t * Real.log (n : ℝ)) ≤ -(1 / 2) := by
    rw [htx, Real.sin_add_nat_mul_two_pi]
    exact sin_le_neg_half_of_mem_Icc_seven_pi_div_six hx1 hx2
  refine ⟨hn2, ?_, ?_⟩
  · rw [summand_re t hn1]
    have : Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) ≤ (-(1 / 2)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hcos hnpos.le
    calc
      Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) ≤ (-(1 / 2)) / (n : ℝ) := this
      _ = -(1 / (2 * (n : ℝ))) := by ring
  · rw [summand_im t hn1]
    have : (1 / 2 : ℝ) / (n : ℝ) ≤ (-Real.sin (t * Real.log (n : ℝ))) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hnpos.le
    calc
      1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) / (n : ℝ) := by ring
      _ ≤ (-Real.sin (t * Real.log (n : ℝ))) / (n : ℝ) := this

private lemma SNeg_unbounded_sum {t : ℝ} (ht : 0 < t) (N : ℕ) (B : ℝ) :
    ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ SNeg t ∧ N ≤ n) ∧ B < ∑ n ∈ F, (1 / (n : ℝ)) := by
  refine exists_finset_window_sum_gt ht
    (α := 2 * Real.pi / 3) (β := 5 * Real.pi / 6)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (SNeg t) ?_ N B
  intro m n hn2 hlo hhi
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := t * Real.log (n : ℝ) - 2 * Real.pi * (m : ℝ)
  have hx1 : 2 * Real.pi / 3 ≤ x := by linarith
  have hx2 : x ≤ 5 * Real.pi / 6 := by linarith
  have htx : t * Real.log (n : ℝ) = x + (m : ℝ) * (2 * Real.pi) := by ring
  have hcos : Real.cos (t * Real.log (n : ℝ)) ≤ -(1 / 2) := by
    rw [htx, Real.cos_add_nat_mul_two_pi]
    exact cos_le_neg_half_of_mem_Icc_two_pi_div_three hx1 hx2
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (t * Real.log (n : ℝ)) := by
    rw [htx, Real.sin_add_nat_mul_two_pi]
    exact sin_ge_half_of_mem_Icc_two_pi_div_three hx1 hx2
  refine ⟨hn2, ?_, ?_⟩
  · rw [summand_re t hn1]
    have : Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) ≤ (-(1 / 2)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hcos hnpos.le
    calc
      Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) ≤ (-(1 / 2)) / (n : ℝ) := this
      _ = -(1 / (2 * (n : ℝ))) := by ring
  · rw [summand_im t hn1]
    have : (-Real.sin (t * Real.log (n : ℝ))) / (n : ℝ) ≤ (-(1 / 2)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hnpos.le
    calc
      (-Real.sin (t * Real.log (n : ℝ))) / (n : ℝ) ≤ (-(1 / 2)) / (n : ℝ) := this
      _ = -(1 / (2 * (n : ℝ))) := by ring

private lemma infinite_of_unbounded_sum {S : Set ℕ}
    (h : ∀ N B : ℕ, ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ S ∧ N ≤ n) ∧ (B : ℝ) < ∑ n ∈ F, (1 / (n : ℝ))) :
    S.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨F, hF, hsum⟩ := h (N + 1) 1
  have hne : F.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    simp at hsum
    linarith
  obtain ⟨n, hn⟩ := hne
  have hge : N + 1 ≤ n := (hF n hn).2
  exact ⟨n, (hF n hn).1, by omega⟩

private lemma cone_step_pos {r w : ℂ} {n : ℕ}
    (hr_re : r.re < 0) (hr_im : |r.im| ≤ -r.re / 2) (hr_im_nonneg : 0 ≤ r.im)
    (_hn : 2 ≤ n) (_hw_re : w.re ≤ -(1 / (2 * (n : ℝ))))
    (hw_im : 1 / (2 * (n : ℝ)) ≤ w.im) (hw_norm : ‖w‖ = 1 / (n : ℝ))
    (hstep : 1 / (n : ℝ) ≤ -r.re / 4) :
    (r - w).re < 0 ∧ |(r - w).im| ≤ -(r - w).re / 2 := by
  have hw_re_lo : -(1 / (n : ℝ)) ≤ w.re := by
    have := Complex.abs_re_le_norm w
    rw [hw_norm, abs_le] at this
    exact this.1
  have hw_im_hi : w.im ≤ 1 / (n : ℝ) := by
    have := Complex.abs_im_le_norm w
    rw [hw_norm, abs_le] at this
    exact this.2
  have hre' : (r - w).re < 0 := by
    simp only [Complex.sub_re]
    linarith
  have hhalf : 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 := by ring
  refine ⟨hre', ?_⟩
  rw [abs_le]
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · linarith
  · have hr_im_hi : r.im ≤ -r.re / 2 := (abs_le.mp hr_im).2
    linarith

private lemma cone_step_neg {r w : ℂ} {n : ℕ}
    (hr_re : r.re < 0) (hr_im : |r.im| ≤ -r.re / 2) (hr_im_neg : r.im < 0)
    (_hn : 2 ≤ n) (_hw_re : w.re ≤ -(1 / (2 * (n : ℝ))))
    (hw_im : w.im ≤ -(1 / (2 * (n : ℝ)))) (hw_norm : ‖w‖ = 1 / (n : ℝ))
    (hstep : 1 / (n : ℝ) ≤ -r.re / 4) :
    (r - w).re < 0 ∧ |(r - w).im| ≤ -(r - w).re / 2 := by
  have hw_re_lo : -(1 / (n : ℝ)) ≤ w.re := by
    have := Complex.abs_re_le_norm w
    rw [hw_norm, abs_le] at this
    exact this.1
  have hw_im_lo : -(1 / (n : ℝ)) ≤ w.im := by
    have := Complex.abs_im_le_norm w
    rw [hw_norm, abs_le] at this
    exact this.1
  have hre' : (r - w).re < 0 := by
    simp only [Complex.sub_re]
    linarith
  have hhalf : 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 := by ring
  refine ⟨hre', ?_⟩
  rw [abs_le]
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · have hr_im_lo : -(-r.re / 2) ≤ r.im := (abs_le.mp hr_im).1
    linarith
  · linarith

private lemma exists_yip_of_pos {t : ℝ} (ht : 0 < t) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 1 < a 0 ∧ Summable (fun k : ℕ => 1 / (a k : ℝ)) ∧
      (1 + (∑' k, summand t (a k)) = 0) := by
  classical
  have hSPos_inf : (SPos t).Infinite :=
    infinite_of_unbounded_sum (fun N B => SPos_unbounded_sum ht N B)
  have hSNeg_inf : (SNeg t).Infinite :=
    infinite_of_unbounded_sum (fun N B => SNeg_unbounded_sum ht N B)
  let p : ℕ → ℕ := Nat.nth (· ∈ SPos t)
  let q : ℕ → ℕ := Nat.nth (· ∈ SNeg t)
  have hp_mono : StrictMono p := Nat.nth_strictMono hSPos_inf
  have hq_mono : StrictMono q := Nat.nth_strictMono hSNeg_inf
  have hp_mem : ∀ m, p m ∈ SPos t := fun m => Nat.nth_mem_of_infinite hSPos_inf m
  have hq_mem : ∀ m, q m ∈ SNeg t := fun m => Nat.nth_mem_of_infinite hSNeg_inf m
  have hp_ge : ∀ m, m ≤ p m := hp_mono.id_le
  have hq_ge : ∀ m, m ≤ q m := hq_mono.id_le
  -- Existence of next index m ≥ i with 1 / p m ≤ -r.re / 4 (whenever r.re < 0)
  have hex_p : ∀ (i : ℕ) (r : ℂ), r.re < 0 → ∃ m, i ≤ m ∧ 1 / (p m : ℝ) ≤ -r.re / 4 := by
    intro i r hr
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / (-r.re))
    refine ⟨max i M, le_max_left _ _, ?_⟩
    have hpm : (M : ℝ) ≤ (p (max i M) : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right i M) (hp_ge _))
    have hpos : 0 < -r.re := by linarith
    have h4 : 4 / (-r.re) < (p (max i M) : ℝ) := lt_of_lt_of_le hM hpm
    have hpm_pos : (0 : ℝ) < (p (max i M) : ℝ) := lt_trans (by positivity) h4
    rw [div_le_div_iff₀ hpm_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul := (div_lt_iff₀ hpos).mp h4
    linarith
  have hex_q : ∀ (j : ℕ) (r : ℂ), r.re < 0 → ∃ m, j ≤ m ∧ 1 / (q m : ℝ) ≤ -r.re / 4 := by
    intro j r hr
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / (-r.re))
    refine ⟨max j M, le_max_left _ _, ?_⟩
    have hqm : (M : ℝ) ≤ (q (max j M) : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right j M) (hq_ge _))
    have hpos : 0 < -r.re := by linarith
    have h4 : 4 / (-r.re) < (q (max j M) : ℝ) := lt_of_lt_of_le hM hqm
    have hqm_pos : (0 : ℝ) < (q (max j M) : ℝ) := lt_trans (by positivity) h4
    rw [div_le_div_iff₀ hqm_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul := (div_lt_iff₀ hpos).mp h4
    linarith
  -- State: (i, j, r, proof that r.re < 0 ∧ |r.im| ≤ -r.re / 2)
  let Inv (r : ℂ) : Prop := r.re < 0 ∧ |r.im| ≤ -r.re / 2
  let State := { s : ℕ × ℕ × ℂ // Inv s.2.2 }
  let step : State → State := fun ⟨⟨i, j, r⟩, hinv⟩ =>
    if him : 0 ≤ r.im then
      let m := Nat.find (hex_p i r hinv.1)
      let hm := Nat.find_spec (hex_p i r hinv.1)
      let hpm := hp_mem m
      ⟨(m + 1, j, r - summand t (p m)),
        cone_step_pos hinv.1 hinv.2 him hpm.1 hpm.2.1 hpm.2.2
          (summand_norm t (by have := hpm.1; omega)) hm.2⟩
    else
      let m := Nat.find (hex_q j r hinv.1)
      let hm := Nat.find_spec (hex_q j r hinv.1)
      let hqm := hq_mem m
      ⟨(i, m + 1, r - summand t (q m)),
        cone_step_neg hinv.1 hinv.2 (not_le.mp him) hqm.1 hqm.2.1 hqm.2.2
          (summand_norm t (by have := hqm.1; omega)) hm.2⟩
  let stepElem : State → ℕ := fun ⟨⟨i, j, r⟩, hinv⟩ =>
    if 0 ≤ r.im then
      p (Nat.find (hex_p i r hinv.1))
    else
      q (Nat.find (hex_q j r hinv.1))
  have hstep_r : ∀ s : State, (step s).1.2.2 = s.1.2.2 - summand t (stepElem s) := by
    rintro ⟨⟨i, j, r⟩, hinv⟩
    dsimp only [step, stepElem]
    split_ifs <;> rfl
  have hstep_pos : ∀ (s : State), 0 ≤ s.1.2.2.im →
      let m := Nat.find (hex_p s.1.1 s.1.2.2 s.2.1)
      s.1.1 ≤ m ∧ (step s).1.1 = m + 1 ∧ (step s).1.2.1 = s.1.2.1 ∧ stepElem s = p m := by
    rintro ⟨⟨i, j, r⟩, hinv⟩ him
    dsimp only [step, stepElem]
    simp only [him, ↓reduceDIte, ↓reduceIte, and_true]
    exact (Nat.find_spec (hex_p i r hinv.1)).1
  have hstep_neg : ∀ (s : State), ¬ 0 ≤ s.1.2.2.im →
      let m := Nat.find (hex_q s.1.2.1 s.1.2.2 s.2.1)
      s.1.2.1 ≤ m ∧ (step s).1.2.1 = m + 1 ∧ (step s).1.1 = s.1.1 ∧ stepElem s = q m := by
    rintro ⟨⟨i, j, r⟩, hinv⟩ him
    dsimp only [step, stepElem]
    simp only [him, ↓reduceDIte, ↓reduceIte, and_true]
    exact (Nat.find_spec (hex_q j r hinv.1)).1
  let s0 : State := ⟨(0, 0, -1), by simp [Inv]⟩
  let st : ℕ → State := fun k => step^[k] s0
  let iOf (k : ℕ) : ℕ := (st k).1.1
  let jOf (k : ℕ) : ℕ := (st k).1.2.1
  let rOf (k : ℕ) : ℂ := (st k).1.2.2
  let b : ℕ → ℕ := fun k => stepElem (st k)
  have hst_succ : ∀ k, st (k + 1) = step (st k) := fun k => Function.iterate_succ_apply' step k s0
  have hinv_k : ∀ k, (rOf k).re < 0 ∧ |(rOf k).im| ≤ -(rOf k).re / 2 := fun k => (st k).2
  have hr_succ : ∀ k, rOf (k + 1) = rOf k - summand t (b k) := fun k => by
    dsimp only [rOf, b]
    rw [hst_succ k]
    exact hstep_r (st k)
  have hr_eq : ∀ k, rOf k = -1 - ∑ l ∈ Finset.range k, summand t (b l) := by
    intro k
    induction k with
    | zero =>
      simp [rOf, st, s0]
    | succ k ih =>
      rw [hr_succ k, ih, Finset.sum_range_succ]
      ring
  have hb_mem : ∀ k, b k ∈ SPos t ∪ SNeg t := by
    intro k
    by_cases him : 0 ≤ (rOf k).im
    · obtain ⟨_, _, _, hbk⟩ := hstep_pos (st k) him
      exact Or.inl (by dsimp only [b]; rw [hbk]; exact hp_mem _)
    · obtain ⟨_, _, _, hbk⟩ := hstep_neg (st k) him
      exact Or.inr (by dsimp only [b]; rw [hbk]; exact hq_mem _)
  have hb_ge2 : ∀ k, 2 ≤ b k := by
    intro k
    rcases hb_mem k with h | h
    · exact h.1
    · exact h.1
  have hb_re : ∀ k, (summand t (b k)).re ≤ -(1 / (2 * (b k : ℝ))) := by
    intro k
    rcases hb_mem k with h | h
    · exact h.2.1
    · exact h.2.1
  -- Monotonicity of pointers iOf and jOf
  have hij_step : ∀ k,
      (0 ≤ (rOf k).im →
        let m := Nat.find (hex_p (iOf k) (rOf k) (st k).2.1)
        iOf k ≤ m ∧ iOf (k + 1) = m + 1 ∧ jOf (k + 1) = jOf k ∧ b k = p m) ∧
      (¬ 0 ≤ (rOf k).im →
        let m := Nat.find (hex_q (jOf k) (rOf k) (st k).2.1)
        jOf k ≤ m ∧ jOf (k + 1) = m + 1 ∧ iOf (k + 1) = iOf k ∧ b k = q m) := by
    intro k
    constructor
    · intro him
      have h := hstep_pos (st k) him
      dsimp only [iOf, jOf, rOf, b] at h ⊢
      rw [hst_succ k]
      exact h
    · intro him
      have h := hstep_neg (st k) him
      dsimp only [iOf, jOf, rOf, b] at h ⊢
      rw [hst_succ k]
      exact h
  have hi_mono : Monotone iOf := monotone_nat_of_le_succ fun k => by
    by_cases him : 0 ≤ (rOf k).im
    · obtain ⟨h1, h2, _, _⟩ := (hij_step k).1 him; omega
    · obtain ⟨_, _, h3, _⟩ := (hij_step k).2 him; omega
  have hj_mono : Monotone jOf := monotone_nat_of_le_succ fun k => by
    by_cases him : 0 ≤ (rOf k).im
    · obtain ⟨_, _, h3, _⟩ := (hij_step k).1 him; omega
    · obtain ⟨h1, h2, _, _⟩ := (hij_step k).2 him; omega
  have hij_sum : ∀ k, k ≤ iOf k + jOf k := by
    intro k
    induction k with
    | zero => simp [iOf, jOf, st, s0]
    | succ k ih =>
      by_cases him : 0 ≤ (rOf k).im
      · obtain ⟨h1, h2, h3, _⟩ := (hij_step k).1 him; omega
      · obtain ⟨h1, h2, h3, _⟩ := (hij_step k).2 him; omega
  -- Injectivity of b
  have hb_ne_of_lt : ∀ {k1 k2 : ℕ}, k1 < k2 → b k1 ≠ b k2 := by
    intro k1 k2 hlt heq
    by_cases h1 : 0 ≤ (rOf k1).im <;> by_cases h2 : 0 ≤ (rOf k2).im
    · obtain ⟨_, hi1, _, hb1⟩ := (hij_step k1).1 h1
      obtain ⟨hm2, _, _, hb2⟩ := (hij_step k2).1 h2
      have hle : iOf (k1 + 1) ≤ iOf k2 := hi_mono hlt
      have hm12 : Nat.find (hex_p (iOf k1) (rOf k1) (st k1).2.1) <
          Nat.find (hex_p (iOf k2) (rOf k2) (st k2).2.1) := by omega
      have := hp_mono hm12
      rw [hb1, hb2] at heq
      omega
    · obtain ⟨_, _, _, hb1⟩ := (hij_step k1).1 h1
      obtain ⟨_, _, _, hb2⟩ := (hij_step k2).2 h2
      have hmem1 : b k1 ∈ SPos t := hb1 ▸ hp_mem _
      have hmem2 : b k2 ∈ SNeg t := hb2 ▸ hq_mem _
      exact Set.disjoint_left.mp (disjoint_SPos_SNeg t) hmem1 (heq ▸ hmem2)
    · obtain ⟨_, _, _, hb1⟩ := (hij_step k1).2 h1
      obtain ⟨_, _, _, hb2⟩ := (hij_step k2).1 h2
      have hmem1 : b k1 ∈ SNeg t := hb1 ▸ hq_mem _
      have hmem2 : b k2 ∈ SPos t := hb2 ▸ hp_mem _
      exact Set.disjoint_left.mp (disjoint_SPos_SNeg t) (heq ▸ hmem2) hmem1
    · obtain ⟨_, hj1, _, hb1⟩ := (hij_step k1).2 h1
      obtain ⟨hm2, _, _, hb2⟩ := (hij_step k2).2 h2
      have hle : jOf (k1 + 1) ≤ jOf k2 := hj_mono hlt
      have hm12 : Nat.find (hex_q (jOf k1) (rOf k1) (st k1).2.1) <
          Nat.find (hex_q (jOf k2) (rOf k2) (st k2).2.1) := by omega
      have := hq_mono hm12
      rw [hb1, hb2] at heq
      omega
  have hb_inj : Function.Injective b := by
    intro k1 k2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hb_ne_of_lt hlt heq
    · exact hb_ne_of_lt hlt heq.symm
  -- Bounded partial sums of 1 / b k ≤ 2
  have hsum_le_two : ∀ k, ∑ l ∈ Finset.range k, (1 / (b l : ℝ)) ≤ 2 := by
    intro k
    have hstep_le : ∀ l, 1 / (b l : ℝ) ≤ -2 * (summand t (b l)).re := by
      intro l
      have hre := hb_re l
      have hpos : (0 : ℝ) < (b l : ℝ) := Nat.cast_pos.mpr (by have := hb_ge2 l; omega)
      have : 1 / (b l : ℝ) = 2 * (1 / (2 * (b l : ℝ))) := by field_simp
      linarith
    have h1 : ∑ l ∈ Finset.range k, (1 / (b l : ℝ)) ≤
        ∑ l ∈ Finset.range k, (-2 * (summand t (b l)).re) :=
      Finset.sum_le_sum fun l _ => hstep_le l
    have h2 : ∑ l ∈ Finset.range k, (-2 * (summand t (b l)).re) =
        -2 * (∑ l ∈ Finset.range k, summand t (b l)).re := by
      rw [← Finset.mul_sum, Complex.re_sum]
    have h3 : (rOf k).re = -1 - (∑ l ∈ Finset.range k, summand t (b l)).re := by
      have := congr_arg Complex.re (hr_eq k)
      simpa using this
    have h4 : (rOf k).re < 0 := (hinv_k k).1
    linarith
  have hsummable_inv_b : Summable (fun k => 1 / (b k : ℝ)) :=
    summable_of_sum_range_le (fun k => by positivity) hsum_le_two
  have hsummable_b : Summable (fun k => summand t (b k)) := by
    apply Summable.of_norm
    convert hsummable_inv_b using 1
    ext k
    exact summand_norm t (by have := hb_ge2 k; omega)
  -- Show rOf k → 0 by proving (rOf k).re → 0
  have hre_mono : Monotone (fun k => (rOf k).re) := monotone_nat_of_le_succ fun k => by
    have h1 := congr_arg Complex.re (hr_succ k)
    simp only [Complex.sub_re] at h1
    have h2 := hb_re k
    have hpos : (0 : ℝ) < 1 / (2 * (b k : ℝ)) := by
      have := hb_ge2 k; positivity
    linarith
  have hre_bdd : BddAbove (Set.range (fun k => (rOf k).re)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hinv_k k).1.le⟩
  have hre_tendsto : Tendsto (fun k => (rOf k).re) atTop (𝓝 (⨆ k, (rOf k).re)) :=
    tendsto_atTop_ciSup hre_mono hre_bdd
  have hsup_eq_zero : (⨆ k, (rOf k).re) = 0 := by
    have hsup_le : (⨆ k, (rOf k).re) ≤ 0 := ciSup_le fun k => (hinv_k k).1.le
    by_contra hne
    have hsup_lt : (⨆ k, (rOf k).re) < 0 := lt_of_le_of_ne hsup_le hne
    set δ : ℝ := -(⨆ k, (rOf k).re)
    have hδ : 0 < δ := by linarith
    have hre_le_negδ : ∀ k, (rOf k).re ≤ -δ := fun k => by
      have : (rOf k).re ≤ ⨆ l, (rOf l).re := le_ciSup hre_bdd k
      linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / δ)
    -- Either iOf is unbounded or jOf is unbounded
    have hunb : (∀ N, ∃ k, N ≤ iOf k) ∨ (∀ N, ∃ k, N ≤ jOf k) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩ := hboth
      have := hij_sum (N1 + N2)
      have := hN1 (N1 + N2)
      have := hN2 (N1 + N2)
      omega
    rcases hunb with hi_unb | hj_unb
    · obtain ⟨k0, hk0⟩ := hi_unb M
      -- For every k ≥ k0, every m ∈ [iOf k0, iOf k) has p m ∈ image b (range k)
      have hcov : ∀ k, k0 ≤ k → ∀ m, iOf k0 ≤ m → m < iOf k →
          p m ∈ (Finset.range k).image b := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro m h1 h2; omega
        | succ k hk ih =>
          intro m hm1 hm2
          by_cases him : 0 ≤ (rOf k).im
          · -- At step k, iOf k ≥ M so 1 / p (iOf k) ≤ δ/4 ≤ -(rOf k).re / 4
            have hik_ge : M ≤ iOf k := le_trans hk0 (hi_mono hk)
            have hp_ok : 1 / (p (iOf k) : ℝ) ≤ -(rOf k).re / 4 := by
              have h1 : (M : ℝ) ≤ (p (iOf k) : ℝ) :=
                Nat.cast_le.mpr (le_trans hik_ge (hp_ge _))
              have h2 : 4 / δ < (p (iOf k) : ℝ) := lt_of_lt_of_le hM h1
              have hpos : (0 : ℝ) < (p (iOf k) : ℝ) := lt_trans (by positivity) h2
              have h3 : 4 / (p (iOf k) : ℝ) < δ := (div_lt_iff₀ hpos).mpr
                (by have := (div_lt_iff₀ hδ).mp h2; linarith)
              have h4 : δ ≤ -(rOf k).re := by linarith [hre_le_negδ k]
              linarith [show 1 / (p (iOf k) : ℝ) = (4 / (p (iOf k) : ℝ)) / 4 by ring]
            have hfind_eq : Nat.find (hex_p (iOf k) (rOf k) (st k).2.1) = iOf k := by
              apply le_antisymm
              · exact Nat.find_min' (hex_p (iOf k) (rOf k) (st k).2.1) ⟨le_rfl, hp_ok⟩
              · exact (Nat.find_spec (hex_p (iOf k) (rOf k) (st k).2.1)).1
            obtain ⟨_, hi_next, _, hbk⟩ := (hij_step k).1 him
            rw [hfind_eq] at hi_next hbk
            by_cases hlt : m < iOf k
            · have := ih m hm1 hlt
              rw [Finset.mem_image] at this ⊢
              obtain ⟨l, hl, hbl⟩ := this
              exact ⟨l, Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega), hbl⟩
            · have hmeq : m = iOf k := by omega
              rw [Finset.mem_image]
              exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hmeq ▸ hbk⟩
          · obtain ⟨_, _, hi_next, _⟩ := (hij_step k).2 him
            rw [hi_next] at hm2
            have := ih m hm1 hm2
            rw [Finset.mem_image] at this ⊢
            obtain ⟨l, hl, hbl⟩ := this
            exact ⟨l, Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega), hbl⟩
      -- Contradict SPos_unbounded_sum with N = p (iOf k0), B = 2
      obtain ⟨F, hF, hFsum⟩ := SPos_unbounded_sum ht (p (iOf k0)) 2
      -- Find K_hi such that all n ∈ F are < p K_hi
      let Nmax := F.sup id + 1
      obtain ⟨k1, hk1⟩ := hi_unb (max (iOf k0) Nmax)
      have hk_ge : k0 ≤ max k0 k1 := le_max_left _ _
      have hi_ge : Nmax ≤ iOf (max k0 k1) :=
        le_trans (le_trans (le_max_right _ _) hk1) (hi_mono (le_max_right _ _))
      have hF_sub : F ⊆ (Finset.range (max k0 k1)).image b := by
        intro n hn
        obtain ⟨hnS, hn_ge⟩ := hF n hn
        have hn_range : n ∈ Set.range p := by
          have hp_range : Set.range p = SPos t := Nat.range_nth_of_infinite hSPos_inf
          rw [hp_range]; exact hnS
        obtain ⟨m, rfl⟩ := hn_range
        have hm_lo : iOf k0 ≤ m := hp_mono.le_iff_le.mp hn_ge
        have hm_lt : m < iOf (max k0 k1) := by
          have hle1 : m ≤ p m := hp_ge m
          have hle2 : p m ≤ F.sup id := Finset.le_sup (f := id) hn
          omega
        exact hcov (max k0 k1) hk_ge m hm_lo hm_lt
      have hsum_F_le : ∑ n ∈ F, (1 / (n : ℝ)) ≤ 2 := by
        calc
          ∑ n ∈ F, (1 / (n : ℝ)) ≤ ∑ n ∈ (Finset.range (max k0 k1)).image b, (1 / (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => by positivity)
          _ = ∑ l ∈ Finset.range (max k0 k1), (1 / (b l : ℝ)) :=
            Finset.sum_image (fun x _ y _ hxy => hb_inj hxy)
          _ ≤ 2 := hsum_le_two (max k0 k1)
      linarith
    · obtain ⟨k0, hk0⟩ := hj_unb M
      have hcov : ∀ k, k0 ≤ k → ∀ m, jOf k0 ≤ m → m < jOf k →
          q m ∈ (Finset.range k).image b := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro m h1 h2; omega
        | succ k hk ih =>
          intro m hm1 hm2
          by_cases him : 0 ≤ (rOf k).im
          · obtain ⟨_, _, hj_next, _⟩ := (hij_step k).1 him
            rw [hj_next] at hm2
            have := ih m hm1 hm2
            rw [Finset.mem_image] at this ⊢
            obtain ⟨l, hl, hbl⟩ := this
            exact ⟨l, Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega), hbl⟩
          · have hjk_ge : M ≤ jOf k := le_trans hk0 (hj_mono hk)
            have hq_ok : 1 / (q (jOf k) : ℝ) ≤ -(rOf k).re / 4 := by
              have h1 : (M : ℝ) ≤ (q (jOf k) : ℝ) :=
                Nat.cast_le.mpr (le_trans hjk_ge (hq_ge _))
              have h2 : 4 / δ < (q (jOf k) : ℝ) := lt_of_lt_of_le hM h1
              have hpos : (0 : ℝ) < (q (jOf k) : ℝ) := lt_trans (by positivity) h2
              have h3 : 4 / (q (jOf k) : ℝ) < δ := (div_lt_iff₀ hpos).mpr
                (by have := (div_lt_iff₀ hδ).mp h2; linarith)
              have h4 : δ ≤ -(rOf k).re := by linarith [hre_le_negδ k]
              linarith [show 1 / (q (jOf k) : ℝ) = (4 / (q (jOf k) : ℝ)) / 4 by ring]
            have hfind_eq : Nat.find (hex_q (jOf k) (rOf k) (st k).2.1) = jOf k := by
              apply le_antisymm
              · exact Nat.find_min' (hex_q (jOf k) (rOf k) (st k).2.1) ⟨le_rfl, hq_ok⟩
              · exact (Nat.find_spec (hex_q (jOf k) (rOf k) (st k).2.1)).1
            obtain ⟨_, hj_next, _, hbk⟩ := (hij_step k).2 him
            rw [hfind_eq] at hj_next hbk
            by_cases hlt : m < jOf k
            · have := ih m hm1 hlt
              rw [Finset.mem_image] at this ⊢
              obtain ⟨l, hl, hbl⟩ := this
              exact ⟨l, Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega), hbl⟩
            · have hmeq : m = jOf k := by omega
              rw [Finset.mem_image]
              exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hmeq ▸ hbk⟩
      obtain ⟨F, hF, hFsum⟩ := SNeg_unbounded_sum ht (q (jOf k0)) 2
      let Nmax := F.sup id + 1
      obtain ⟨k1, hk1⟩ := hj_unb (max (jOf k0) Nmax)
      have hk_ge : k0 ≤ max k0 k1 := le_max_left _ _
      have hj_ge : Nmax ≤ jOf (max k0 k1) :=
        le_trans (le_trans (le_max_right _ _) hk1) (hj_mono (le_max_right _ _))
      have hF_sub : F ⊆ (Finset.range (max k0 k1)).image b := by
        intro n hn
        obtain ⟨hnS, hn_ge⟩ := hF n hn
        have hn_range : n ∈ Set.range q := by
          have hq_range : Set.range q = SNeg t := Nat.range_nth_of_infinite hSNeg_inf
          rw [hq_range]; exact hnS
        obtain ⟨m, rfl⟩ := hn_range
        have hm_lo : jOf k0 ≤ m := hq_mono.le_iff_le.mp hn_ge
        have hm_lt : m < jOf (max k0 k1) := by
          have hle1 : m ≤ q m := hq_ge m
          have hle2 : q m ≤ F.sup id := Finset.le_sup (f := id) hn
          omega
        exact hcov (max k0 k1) hk_ge m hm_lo hm_lt
      have hsum_F_le : ∑ n ∈ F, (1 / (n : ℝ)) ≤ 2 := by
        calc
          ∑ n ∈ F, (1 / (n : ℝ)) ≤ ∑ n ∈ (Finset.range (max k0 k1)).image b, (1 / (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => by positivity)
          _ = ∑ l ∈ Finset.range (max k0 k1), (1 / (b l : ℝ)) :=
            Finset.sum_image (fun x _ y _ hxy => hb_inj hxy)
          _ ≤ 2 := hsum_le_two (max k0 k1)
      linarith
  -- Deduce rOf k → 0, hence ∑' k, summand t (b k) = -1
  rw [hsup_eq_zero] at hre_tendsto
  have hr_tendsto : Tendsto rOf atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => -(3 / 2 : ℝ) * (rOf k).re) (fun k => ?_) ?_
    · have h1 : ‖rOf k‖ ≤ |(rOf k).re| + |(rOf k).im| := Complex.norm_le_abs_re_add_abs_im (rOf k)
      have hre_neg : (rOf k).re < 0 := (hinv_k k).1
      have habs_re : |(rOf k).re| = -(rOf k).re := abs_of_neg hre_neg
      have him_le : |(rOf k).im| ≤ -(rOf k).re / 2 := (hinv_k k).2
      linarith
    · simpa using (hre_tendsto.const_mul (-(3 / 2 : ℝ)))
  have hsum_tendsto : Tendsto (fun k => ∑ l ∈ Finset.range k, summand t (b l)) atTop (𝓝 (-1)) := by
    have h1 : (fun k => ∑ l ∈ Finset.range k, summand t (b l)) = fun k => -1 - rOf k := by
      ext k; rw [hr_eq k]; ring
    rw [h1]
    simpa using tendsto_const_nhds.sub hr_tendsto
  have htsum_b : (∑' k, summand t (b k)) = -1 := by
    have h2 : Tendsto (fun k => ∑ l ∈ Finset.range k, summand t (b l)) atTop
        (𝓝 (∑' k, summand t (b k))) :=
      hsummable_b.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique h2 hsum_tendsto
  -- Re-index Set.range b strictly increasingly via Nat.nth
  have hrange_inf : (Set.range b).Infinite := Set.infinite_range_of_injective hb_inj
  let a : ℕ → ℕ := Nat.nth (· ∈ Set.range b)
  have ha_mono : StrictMono a := Nat.nth_strictMono hrange_inf
  have ha_range : Set.range a = Set.range b := Nat.range_nth_of_infinite hrange_inf
  have ha0 : 1 < a 0 := by
    have hmem : a 0 ∈ Set.range b := Nat.nth_mem_of_infinite hrange_inf 0
    obtain ⟨k, hk⟩ := hmem
    have := hb_ge2 k
    omega
  -- Equivalence e : ℕ ≃ ℕ with b (e k) = a k
  have hex_e : ∀ k, ∃ m, b m = a k := fun k => by
    have : a k ∈ Set.range b := Nat.nth_mem_of_infinite hrange_inf k
    exact this
  let ef : ℕ → ℕ := fun k => Classical.choose (hex_e k)
  have hef_spec : ∀ k, b (ef k) = a k := fun k => Classical.choose_spec (hex_e k)
  have hef_bij : Function.Bijective ef := by
    constructor
    · intro k1 k2 h
      apply ha_mono.injective
      rw [← hef_spec k1, ← hef_spec k2, h]
    · intro m
      have hm : b m ∈ Set.range a := ha_range ▸ ⟨m, rfl⟩
      obtain ⟨k, hk⟩ := hm
      refine ⟨k, hb_inj ?_⟩
      rw [hef_spec k, hk]
  let e : ℕ ≃ ℕ := Equiv.ofBijective ef hef_bij
  have he_eq : ∀ k, b (e k) = a k := hef_spec
  refine ⟨a, ha_mono, ha0, ?_, ?_⟩
  · have : (fun k : ℕ => 1 / (a k : ℝ)) = (fun m : ℕ => 1 / (b m : ℝ)) ∘ e := by
      ext k; simp [he_eq k]
    rw [this]
    exact e.summable_iff.mpr hsummable_inv_b
  · have : (fun k : ℕ => summand t (a k)) = fun k : ℕ => summand t (b (e k)) := by
      ext k; simp [he_eq k]
    rw [this, Equiv.tsum_eq e (fun m => summand t (b m)), htsum_b]
    ring

end Helpers

/--
Yip [Yi25] has proved that this is not always true - in fact, for any real $t\neq 0$, there
exists a sequence of integers $1<a_1<\cdots$ such that $\sum \frac{1}{a_i}<\infty$ and
$1+\sum_{k}\frac{1}{a_k^{1+it}}=0$.
-/
theorem erdos_967.variants.yip (t : ℝ) (ht : t ≠ 0) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 1 < a 0 ∧ Summable (fun k : ℕ => 1 / (a k : ℝ)) ∧
      (1 + (∑' k, summand t (a k)) = 0) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · obtain ⟨a, ha_mono, ha0, hsum, hzero⟩ := exists_yip_of_pos (neg_pos.mpr hneg)
    refine ⟨a, ha_mono, ha0, hsum, ?_⟩
    have ha_ge1 : ∀ k, 1 ≤ a k := fun k => by
      have : a 0 ≤ a k := ha_mono.monotone (Nat.zero_le k)
      omega
    have hconj_fn : (fun k => summand t (a k)) = fun k => starRingEnd ℂ (summand (-t) (a k)) := by
      ext k
      have := summand_neg_eq_conj (-t) (ha_ge1 k)
      simpa using this
    have hsummable_neg : Summable (fun k => summand (-t) (a k)) := by
      apply Summable.of_norm
      convert hsum using 1
      ext k
      exact summand_norm (-t) (ha_ge1 k)
    have htsum_conj : (∑' k, summand t (a k)) = starRingEnd ℂ (∑' k, summand (-t) (a k)) := by
      rw [hconj_fn]
      exact (hsummable_neg.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq
    rw [htsum_conj]
    have h1 : (1 : ℂ) + starRingEnd ℂ (∑' k, summand (-t) (a k)) =
        starRingEnd ℂ (1 + ∑' k, summand (-t) (a k)) := by simp
    rw [h1, hzero, map_zero]
  · exact exists_yip_of_pos hpos

end Erdos967

#print axioms Erdos967.erdos_967.variants.yip
