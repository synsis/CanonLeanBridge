import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Verified Pure-Mathlib Proof for `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean` (`problem_10_61.variants.almost_every`)

Proves the verbatim `FormalConjectures` theorem
`Bugeaud61.problem_10_61.variants.almost_every` (`@[category research solved, AMS 11 37]`,
unlinked `sorry`, 0 open PRs — Koksma's 1935 metric equidistribution theorem):

> For every real `α > 1`, for Lebesgue-almost every `ξ : ℝ`, the sequence
> `fun n : ℕ => ξ * α ^ (n + 1)` is equidistributed modulo 1.

Proof architecture (100% pure Mathlib, zero `sorry`):
1. **Weyl's Criterion (`isEquidistributedModuloOne_of_weyl`):**
   - From `span_fourier_closure_eq_top` on `C(AddCircle (1 : ℝ), ℂ)`, convergence of Cesàro means
     of all nontrivial characters `fourier h` (`h ≠ 0`) to `0` implies convergence of Cesàro means
     of every continuous `1`-periodic function `f : C(AddCircle (1 : ℝ), ℝ)` to `∫ x in 0..1, f x`.
   - Sandwiching the indicator `1_{[c, d]}` between continuous `AddCircle 1` tent functions built
     from `Metric.infDist` gives `IsEquidistributedModuloOne`.
2. **Koksma's $L^2$ Exponential Sum Bound (`koksma_L2_bound`):**
   - Expanding `‖∑_{n < N} e(h ξ α^{n+1})‖²` on `[k, k+1]` (`k : ℤ`) and integrating each
     off-diagonal term `e(h ξ (α^{m+1} - α^{n+1}))` via `integral_exp_mul_complex` yields
     `∫ ξ in k..(k+1), ‖(1/N) ∑_{n < N} e(h ξ α^{n+1})‖² ≤ C / N`, where
     `C = 1 + (2 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * α⁻¹ ^ m < ∞`.
3. **Subsequence `j²`, Borel–Cantelli, and Gap Filling:**
   - Summing over `N_j = (j + 1)²` via `lintegral_tsum` and `ae_lt_top` yields
     `S_{(j+1)²}(ξ) → 0` for a.e. `ξ ∈ [k, k+1]`.
   - Since `N - j² ≤ 2 j` for `j = Nat.sqrt N`, the full Cesàro sequence `S_N(ξ) → 0`.
   - Intersecting over countable `h ∈ ℤ \ {0}` (`ae_all_iff`) and taking the countable union over
     `k : ℤ` (`ℝ = ⋃ k : ℤ, Icc k (k + 1)`) yields the almost-everywhere conclusion on `ℝ`.
-/

open MeasureTheory Filter Real Set
open scoped Topology ENNReal

/-- Verbatim from `FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`. -/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/-- Verbatim from `FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`. -/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

namespace Bugeaud61

section Helpers

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Helper: `((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))`. -/
private lemma coe_fract_eq_coe (x : ℝ) :
    ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  refine ⟨⌊x⌋, ?_⟩
  simp [← Int.self_sub_floor]

/-- Integral of `fourier h` on `AddCircle (1 : ℝ)` is `1` if `h = 0` and `0` if `h ≠ 0`. -/
private lemma integral_fourier_unit (h : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h t ∂AddCircle.haarAddCircle =
      if h = 0 then 1 else 0 := by
  have hfc := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (f := fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) (-h) 0
  simp only [fourierCoeff, neg_neg, smul_eq_mul, mul_one, zero_add, div_one, one_smul] at hfc
  rw [hfc]
  split_ifs with hh
  · subst hh
    simp
  · have hc : (2 * ↑π * Complex.I * (h : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hh]
    have hfun : (fun x : ℝ => fourier (T := (1 : ℝ)) h (x : AddCircle (1 : ℝ))) =
        fun x : ℝ => Complex.exp ((2 * ↑π * Complex.I * (h : ℂ)) * (x : ℂ)) := by
      ext x
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (2 * ↑π * Complex.I * (h : ℂ)) = 1 := by
      rw [show (2 * ↑π * Complex.I * (h : ℂ)) = (h : ℂ) * (2 * ↑π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I h
    simp [hexp1]

/-- For a continuous function `f : C(AddCircle (1 : ℝ), ℝ)`, the Haar integral equals
`∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))`. -/
private lemma integral_haarAddCircle_eq_intervalIntegral (f : C(AddCircle (1 : ℝ), ℝ)) :
    (∫ t : AddCircle (1 : ℝ), (f t : ℂ) ∂AddCircle.haarAddCircle).re =
      ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)) := by
  have h := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (f := fun t => (f t : ℂ)) 0 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, zero_add, div_one] at h
  have hre := congrArg Complex.re h
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre
  exact hre

/-- Weyl's criterion step 1: convergence of Cesàro means on `C(AddCircle (1 : ℝ), ℂ)`. -/
private lemma cesaro_tendsto_of_weyl_complex (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, fourier (T := (1 : ℝ)) h (s n : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (𝓝 0))
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ))
      atTop (𝓝 (∫ t : AddCircle (1 : ℝ), f t ∂AddCircle.haarAddCircle)) := by
  -- First prove it on `span ℂ (range fourier)`.
  have hspan : ∀ g ∈ Submodule.span ℂ (range (@fourier (1 : ℝ))),
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (𝓝 (∫ t : AddCircle (1 : ℝ), g t ∂AddCircle.haarAddCircle)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      rw [integral_fourier_unit h]
      split_ifs with hh
      · subst hh
        have hev : (fun N : ℕ => (∑ n ∈ Finset.range N,
            fourier (T := (1 : ℝ)) 0 (s n : AddCircle (1 : ℝ))) / (N : ℂ)) =ᶠ[atTop]
            fun _ => (1 : ℂ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [div_self hN0]
        exact tendsto_const_nhds.congr' hev.symm
      · exact hweyl h hh
    | zero =>
      simp
    | add x y _ _ ihx ihy =>
      have hix : Integrable (fun t => x t) AddCircle.haarAddCircle :=
        x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiy : Integrable (fun t => y t) AddCircle.haarAddCircle :=
        y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsum : (fun N : ℕ => (∑ n ∈ Finset.range N, (x + y) (s n : AddCircle (1 : ℝ))) / (N : ℂ)) =
          fun N : ℕ => (∑ n ∈ Finset.range N, x (s n : AddCircle (1 : ℝ))) / (N : ℂ) +
            (∑ n ∈ Finset.range N, y (s n : AddCircle (1 : ℝ))) / (N : ℂ) := by
        ext N
        simp [Finset.sum_add_distrib, add_div]
      rw [hsum, show (∫ t, (x + y) t ∂AddCircle.haarAddCircle) =
          (∫ t, x t ∂AddCircle.haarAddCircle) + (∫ t, y t ∂AddCircle.haarAddCircle) from
          integral_add hix hiy]
      exact ihx.add ihy
    | smul c x _ ihx =>
      have hsmul : (fun N : ℕ => (∑ n ∈ Finset.range N, (c • x) (s n : AddCircle (1 : ℝ))) / (N : ℂ)) =
          fun N : ℕ => c * ((∑ n ∈ Finset.range N, x (s n : AddCircle (1 : ℝ))) / (N : ℂ)) := by
        ext N
        simp [← Finset.mul_sum, mul_div_assoc]
      rw [hsmul, show (∫ t, (c • x) t ∂AddCircle.haarAddCircle) =
          c * (∫ t, x t ∂AddCircle.haarAddCircle) from by
            simpa [smul_eq_mul] using integral_const_mul c (fun t => x t)]
      exact ihx.const_mul c
  -- Now extend from the dense span to all `f : C(AddCircle (1 : ℝ), ℂ)` by ε/3.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (range (@fourier (1 : ℝ))) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    change f ∈ (Submodule.span ℂ (range (@fourier (1 : ℝ)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by linarith)
  have hdist_fg : ‖f - g‖ < ε / 3 := by
    simpa [dist_eq_norm] using hfg
  have hg_lim := Metric.tendsto_atTop.mp (hspan g hg_mem) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hg_lim
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpt : ∀ t : AddCircle (1 : ℝ), ‖f t - g t‖ ≤ ‖f - g‖ := fun t =>
    ContinuousMap.norm_coe_le_norm (f - g) t
  have hces_diff : ‖(∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
      (∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ)‖ ≤ ‖f - g‖ := by
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hNpos]
    calc ‖∑ n ∈ Finset.range N, (f (s n : AddCircle (1 : ℝ)) - g (s n : AddCircle (1 : ℝ)))‖
        ≤ ∑ n ∈ Finset.range N, ‖f (s n : AddCircle (1 : ℝ)) - g (s n : AddCircle (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range N, ‖f - g‖ := Finset.sum_le_sum fun n _ => hpt _
      _ = ‖f - g‖ * (N : ℝ) := by simp [mul_comm]
  have hint_diff : ‖(∫ t, f t ∂AddCircle.haarAddCircle) - (∫ t, g t ∂AddCircle.haarAddCircle)‖ ≤
      ‖f - g‖ := by
    have hif : Integrable (fun t => f t) AddCircle.haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hig : Integrable (fun t => g t) AddCircle.haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hif hig]
    calc ‖∫ t, (f t - g t) ∂AddCircle.haarAddCircle‖
        ≤ ∫ t, ‖f t - g t‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
      _ ≤ ∫ _t, ‖f - g‖ ∂AddCircle.haarAddCircle :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ hpt)
      _ = ‖f - g‖ := by simp [integral_const]
  have hg_close : ‖(∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
      ∫ t, g t ∂AddCircle.haarAddCircle‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN0
  rw [dist_eq_norm]
  calc ‖(∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          ∫ t, f t ∂AddCircle.haarAddCircle‖
      = ‖((∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          (∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ)) +
         ((∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          ∫ t, g t ∂AddCircle.haarAddCircle) -
         ((∫ t, f t ∂AddCircle.haarAddCircle) - ∫ t, g t ∂AddCircle.haarAddCircle)‖ := by
        congr 1; ring
    _ ≤ ‖((∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          (∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ)) +
         ((∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          ∫ t, g t ∂AddCircle.haarAddCircle)‖ +
        ‖(∫ t, f t ∂AddCircle.haarAddCircle) - ∫ t, g t ∂AddCircle.haarAddCircle‖ := norm_sub_le _ _
    _ ≤ ‖(∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          (∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ)‖ +
        ‖(∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          ∫ t, g t ∂AddCircle.haarAddCircle‖ +
        ‖(∫ t, f t ∂AddCircle.haarAddCircle) - ∫ t, g t ∂AddCircle.haarAddCircle‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Weyl's criterion step 2: real-valued continuous functions on `AddCircle (1 : ℝ)`. -/
private lemma cesaro_tendsto_of_weyl_real (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, fourier (T := (1 : ℝ)) h (s n : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (𝓝 0))
    (f : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℝ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  let fC : C(AddCircle (1 : ℝ), ℂ) := ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hC := (Complex.continuous_re.continuousAt.tendsto).comp (cesaro_tendsto_of_weyl_complex s hweyl fC)
  have hlhs : (fun N : ℕ => ((∑ n ∈ Finset.range N, fC (s n : AddCircle (1 : ℝ))) / (N : ℂ)).re) =
      fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℝ) := by
    ext N
    have h1 : (∑ n ∈ Finset.range N, (f (s n : AddCircle (1 : ℝ)) : ℂ)) / (N : ℂ) =
        (((∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    dsimp only [fC, ContinuousMap.coe_mk]
    rw [h1, Complex.ofReal_re]
  have hrhs : (∫ t : AddCircle (1 : ℝ), fC t ∂AddCircle.haarAddCircle).re =
      ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)) :=
    integral_haarAddCircle_eq_intervalIntegral f
  simpa only [Function.comp_def, hlhs, hrhs] using hC

/-- Lower bound on `dist (x : AddCircle 1) (y : AddCircle 1)` for `x, y ∈ [0, 1]`. -/
private lemma addCircle_dist_ge {x y δ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : δ ≤ |x - y|) (h2 : δ ≤ 1 - x + y) (h3 : δ ≤ x + (1 - y)) :
    δ ≤ dist (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  have hnorm : ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ = |(x - y) - (round (x - y) : ℝ)| :=
    UnitAddCircle.norm_eq
  rw [hnorm]
  set m : ℤ := round (x - y)
  rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
  · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hpos : 0 ≤ (x - y) - (m : ℝ) := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  · rw [hm_zero, Int.cast_zero, sub_zero]
    exact h1
  · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hnonpos : (x - y) - (m : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith

/-- Weyl's criterion: if all nontrivial Fourier Cesàro means vanish, then `s` is equidistributed
modulo 1. -/
private lemma isEquidistributedModuloOne_of_weyl (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, fourier (T := (1 : ℝ)) h (s n : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (𝓝 0)) :
    IsEquidistributedModuloOne s := by
  intro c d hcd hsub
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hd1 : d ≤ 1 := (hsub ⟨hcd, le_rfl⟩).2
  rw [sub_zero, div_one]
  set count : ℕ → ℝ := fun N =>
    (((Finset.range N).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (N : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound: eventually `count N < d - c + ε`.
  have hup : ∀ᶠ N in atTop, count N < (d - c) + ε := by
    by_cases hbig : 1 < (d - c) + ε
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hle1 : count N ≤ 1 := by
        dsimp only [count]
        rw [div_le_one hNpos]
        exact_mod_cast (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)
      linarith
    · set δ : ℝ := ε / 8
      have hδ : 0 < δ := by positivity
      let Scd : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc c d
      have hScd_ne : Scd.Nonempty := ⟨(c : AddCircle (1 : ℝ)), c, ⟨le_rfl, hcd⟩, rfl⟩
      let fup : C(AddCircle (1 : ℝ), ℝ) :=
        ⟨fun t => max 0 (1 - Metric.infDist t Scd / δ), by fun_prop⟩
      have hfup_nn : ∀ t, 0 ≤ fup t := fun t => le_max_left _ _
      have hfup_le1 : ∀ t, fup t ≤ 1 := fun t => by
        dsimp only [fup, ContinuousMap.coe_mk]
        refine max_le zero_le_one ?_
        have : 0 ≤ Metric.infDist t Scd / δ := div_nonneg Metric.infDist_nonneg hδ.le
        linarith
      have hfup_on : ∀ x : ℝ, Int.fract x ∈ Set.Icc c d → fup (x : AddCircle (1 : ℝ)) = 1 := by
        intro x hx
        have hmem : (x : AddCircle (1 : ℝ)) ∈ Scd := by
          rw [← coe_fract_eq_coe]
          exact ⟨Int.fract x, hx, rfl⟩
        dsimp only [fup, ContinuousMap.coe_mk]
        rw [Metric.infDist_zero_of_mem hmem, zero_div, sub_zero, max_eq_right zero_le_one]
      have hcount_le : ∀ N : ℕ, 1 ≤ N →
          count N ≤ (∑ n ∈ Finset.range N, fup (s n : AddCircle (1 : ℝ))) / (N : ℝ) := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        dsimp only [count]
        rw [div_le_div_iff_of_pos_right hNpos]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        calc ∑ n ∈ (Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc c d), (1 : ℝ)
            = ∑ n ∈ (Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc c d),
                fup (s n : AddCircle (1 : ℝ)) := by
              refine Finset.sum_congr rfl fun n hn => ?_
              exact (hfup_on (s n) (Finset.mem_filter.mp hn).2).symm
          _ ≤ ∑ n ∈ Finset.range N, fup (s n : AddCircle (1 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hfup_nn _
      -- Bound `∫ x in 0..1, fup x ≤ (d - c) + 4 * δ`.
      have hint_up : ∫ x in (0 : ℝ)..1, fup (x : AddCircle (1 : ℝ)) ≤ (d - c) + 4 * δ := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        let A : Set ℝ := Set.Icc (c - δ) (d + δ) ∪ Set.Icc 0 δ ∪ Set.Icc (1 - δ) 1
        have hA_meas : MeasurableSet A :=
          (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
        have hle_ind : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
            fup (x : AddCircle (1 : ℝ)) ≤ A.indicator (fun _ => (1 : ℝ)) x := by
          intro x hx
          by_cases hxA : x ∈ A
          · rw [Set.indicator_of_mem hxA]; exact hfup_le1 _
          · rw [Set.indicator_of_notMem hxA]
            have hnot1 : x ∉ Set.Icc (c - δ) (d + δ) := fun h => hxA (Or.inl (Or.inl h))
            have hnot2 : x ∉ Set.Icc 0 δ := fun h => hxA (Or.inl (Or.inr h))
            have hnot3 : x ∉ Set.Icc (1 - δ) 1 := fun h => hxA (Or.inr h)
            have hinf : δ ≤ Metric.infDist (x : AddCircle (1 : ℝ)) Scd := by
              rw [Metric.le_infDist hScd_ne]
              rintro _ ⟨y, hy, rfl⟩
              have hxy : δ ≤ |x - y| := by
                simp only [Set.mem_Icc, not_and_or, not_le] at hnot1
                rcases hnot1 with hlt | hgt
                · rw [abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]
                · rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2]
              have hx_gt : δ < x := by
                simp only [Set.mem_Icc, not_and_or, not_le] at hnot2
                rcases hnot2 with hlt | hgt
                · linarith [hx.1]
                · exact hgt
              have hx_lt : x < 1 - δ := by
                simp only [Set.mem_Icc, not_and_or, not_le] at hnot3
                rcases hnot3 with hlt | hgt
                · exact hlt
                · linarith [hx.2]
              exact addCircle_dist_ge hx.1.le hx.2 (by linarith [hy.1]) (by linarith [hy.2])
                hxy (by linarith [hy.1]) (by linarith [hy.2])
            dsimp only [fup, ContinuousMap.coe_mk]
            have hdiv : 1 ≤ Metric.infDist (x : AddCircle (1 : ℝ)) Scd / δ :=
              (one_le_div hδ).mpr hinf
            rw [max_eq_left (by linarith)]
        have hint_fup : IntegrableOn (fun x : ℝ => fup (x : AddCircle (1 : ℝ))) (Set.Ioc 0 1) volume :=
          (fup.continuous.comp (AddCircle.continuous_mk' 1)).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hint_ind : IntegrableOn (A.indicator fun _ => (1 : ℝ)) (Set.Ioc 0 1) volume :=
          (integrableOn_const (by simp)).indicator hA_meas
        calc ∫ x in Set.Ioc (0 : ℝ) 1, fup (x : AddCircle (1 : ℝ))
            ≤ ∫ x in Set.Ioc (0 : ℝ) 1, A.indicator (fun _ => (1 : ℝ)) x :=
              setIntegral_mono_on hint_fup hint_ind measurableSet_Ioc hle_ind
          _ = (volume (A ∩ Set.Ioc 0 1)).toReal := by
              rw [setIntegral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real, Set.inter_comm]
          _ ≤ (volume A).toReal := by
              have hfin : volume A ≠ ⊤ := by
                dsimp only [A]
                have h1 : volume (Set.Icc (c - δ) (d + δ)) ≠ ⊤ := by rw [Real.volume_Icc]; simp
                have h2 : volume (Set.Icc (0 : ℝ) δ) ≠ ⊤ := by rw [Real.volume_Icc]; simp
                have h3 : volume (Set.Icc (1 - δ) 1) ≠ ⊤ := by rw [Real.volume_Icc]; simp
                exact (lt_of_le_of_lt (measure_union_le _ _)
                  (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (measure_union_le _ _)
                    (ENNReal.add_lt_top.mpr ⟨h1.lt_top, h2.lt_top⟩), h3.lt_top⟩)).ne
              exact ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_left)
          _ ≤ (d - c) + 4 * δ := by
              have hvol_le : volume A ≤ ENNReal.ofReal ((d + δ) - (c - δ)) +
                  ENNReal.ofReal (δ - 0) + ENNReal.ofReal (1 - (1 - δ)) := by
                dsimp only [A]
                calc volume (Set.Icc (c - δ) (d + δ) ∪ Set.Icc 0 δ ∪ Set.Icc (1 - δ) 1)
                    ≤ volume (Set.Icc (c - δ) (d + δ) ∪ Set.Icc 0 δ) + volume (Set.Icc (1 - δ) 1) :=
                      measure_union_le _ _
                  _ ≤ volume (Set.Icc (c - δ) (d + δ)) + volume (Set.Icc 0 δ) +
                        volume (Set.Icc (1 - δ) 1) := by
                      gcongr; exact measure_union_le _ _
                  _ = ENNReal.ofReal ((d + δ) - (c - δ)) + ENNReal.ofReal (δ - 0) +
                        ENNReal.ofReal (1 - (1 - δ)) := by
                      rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
              have hle_toReal := ENNReal.toReal_mono (by finiteness) hvol_le
              rw [ENNReal.toReal_add (by finiteness) (by finiteness),
                ENNReal.toReal_add (by finiteness) (by finiteness),
                ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
                ENNReal.toReal_ofReal (by linarith)] at hle_toReal
              linarith
      have hlim := (tendsto_order.mp (cesaro_tendsto_of_weyl_real s hweyl fup)).2
        ((∫ x in (0 : ℝ)..1, fup (x : AddCircle (1 : ℝ))) + ε / 2) (by linarith)
      filter_upwards [hlim, eventually_ge_atTop 1] with N hN_lim hN1
      have h1 := hcount_le N hN1
      have : 4 * δ = ε / 2 := by dsimp only [δ]; ring
      linarith
  -- Lower bound: eventually `(d - c) - ε < count N`.
  have hlo : ∀ᶠ N in atTop, (d - c) - ε < count N := by
    by_cases hsmall : d - c < ε
    · filter_upwards with N
      have hnn : 0 ≤ count N := by dsimp only [count]; positivity
      linarith
    · set δ : ℝ := ε / 4
      have hδ : 0 < δ := by positivity
      have hcd_in : c + δ ≤ d - δ := by dsimp only [δ]; linarith [not_lt.mp hsmall]
      let Sin : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (c + δ) (d - δ)
      have hSin_ne : Sin.Nonempty := ⟨((c + δ : ℝ) : AddCircle (1 : ℝ)), c + δ, ⟨le_rfl, hcd_in⟩, rfl⟩
      let flo : C(AddCircle (1 : ℝ), ℝ) :=
        ⟨fun t => max 0 (1 - Metric.infDist t Sin / δ), by fun_prop⟩
      have hflo_nn : ∀ t, 0 ≤ flo t := fun t => le_max_left _ _
      have hflo_le1 : ∀ t, flo t ≤ 1 := fun t => by
        dsimp only [flo, ContinuousMap.coe_mk]
        refine max_le zero_le_one ?_
        have : 0 ≤ Metric.infDist t Sin / δ := div_nonneg Metric.infDist_nonneg hδ.le
        linarith
      have hflo_off : ∀ x : ℝ, Int.fract x ∉ Set.Icc c d → flo (x : AddCircle (1 : ℝ)) = 0 := by
        intro x hx
        rw [← coe_fract_eq_coe]
        have hinf : δ ≤ Metric.infDist ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) Sin := by
          rw [Metric.le_infDist hSin_ne]
          rintro _ ⟨y, hy, rfl⟩
          have hxy : δ ≤ |Int.fract x - y| := by
            simp only [Set.mem_Icc, not_and_or, not_le] at hx
            rcases hx with hlt | hgt
            · rw [abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]
            · rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2]
          exact addCircle_dist_ge (Int.fract_nonneg x) (Int.fract_lt_one x).le
            (by linarith [hy.1]) (by linarith [hy.2])
            hxy (by linarith [Int.fract_lt_one x, hy.1]) (by linarith [Int.fract_nonneg x, hy.2])
        dsimp only [flo, ContinuousMap.coe_mk]
        have hdiv : 1 ≤ Metric.infDist ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) Sin / δ :=
          (one_le_div hδ).mpr hinf
        rw [max_eq_left (by linarith)]
      have hcount_ge : ∀ N : ℕ, 1 ≤ N →
          (∑ n ∈ Finset.range N, flo (s n : AddCircle (1 : ℝ))) / (N : ℝ) ≤ count N := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        dsimp only [count]
        rw [div_le_div_iff_of_pos_right hNpos]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        calc ∑ n ∈ Finset.range N, flo (s n : AddCircle (1 : ℝ))
            = ∑ n ∈ (Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc c d),
                flo (s n : AddCircle (1 : ℝ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => ?_
              split_ifs with h
              · rfl
              · exact hflo_off (s n) h
          _ ≤ ∑ _n ∈ (Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc c d), (1 : ℝ) :=
              Finset.sum_le_sum fun n _ => hflo_le1 _
      -- Bound `∫ x in 0..1, flo x ≥ (d - c) - 2 * δ`.
      have hint_lo : (d - c) - 2 * δ ≤ ∫ x in (0 : ℝ)..1, flo (x : AddCircle (1 : ℝ)) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        have hsub_in : Set.Icc (c + δ) (d - δ) ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx =>
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hint_flo : IntegrableOn (fun x : ℝ => flo (x : AddCircle (1 : ℝ))) (Set.Ioc 0 1) volume :=
          (flo.continuous.comp (AddCircle.continuous_mk' 1)).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hon : ∀ x ∈ Set.Icc (c + δ) (d - δ), flo (x : AddCircle (1 : ℝ)) = 1 := by
          intro x hx
          dsimp only [flo, ContinuousMap.coe_mk]
          have hmem : (x : AddCircle (1 : ℝ)) ∈ Sin := ⟨x, hx, rfl⟩
          rw [Metric.infDist_zero_of_mem hmem, zero_div, sub_zero, max_eq_right zero_le_one]
        calc (d - c) - 2 * δ
            = (d - δ) - (c + δ) := by ring
          _ = (volume (Set.Icc (c + δ) (d - δ))).toReal := by
              rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          _ = ∫ _x in Set.Icc (c + δ) (d - δ), (1 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
          _ = ∫ x in Set.Icc (c + δ) (d - δ), flo (x : AddCircle (1 : ℝ)) :=
              setIntegral_congr_fun measurableSet_Icc fun x hx => (hon x hx).symm
          _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, flo (x : AddCircle (1 : ℝ)) :=
              setIntegral_mono_set hint_flo (ae_of_all _ fun _ => hflo_nn _)
                (Eventually.of_forall hsub_in)
      have hlim := (tendsto_order.mp (cesaro_tendsto_of_weyl_real s hweyl flo)).1
        ((∫ x in (0 : ℝ)..1, flo (x : AddCircle (1 : ℝ))) - ε / 2) (by linarith)
      filter_upwards [hlim, eventually_ge_atTop 1] with N hN_lim hN1
      have h1 := hcount_ge N hN1
      have : 2 * δ = ε / 2 := by dsimp only [δ]; ring
      linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hup
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hlo
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hu := hN₁ N (le_trans (le_max_left _ _) hN)
  have hl := hN₂ N (le_trans (le_max_right _ _) hN)
  constructor <;> linarith

private lemma integral_finset_sum_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Icc a b) volume) :
    ∫ ξ in Set.Icc a b, ∑ i ∈ s, f i ξ = ∑ i ∈ s, ∫ ξ in Set.Icc a b, f i ξ := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, IntegrableOn (f i) (Set.Icc a b) volume) →
      IntegrableOn (fun ξ => ∑ i ∈ t, f i ξ) (Set.Icc a b) volume := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert i t hi ih =>
      intro ht
      convert (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj => ht j (Finset.mem_insert_of_mem hj)) using 1
      ext ξ
      exact Finset.sum_insert hi
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (hint_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Koksma's `L²` bound on `[k, k + 1]` for the exponential sum of `ξ * α ^ (n + 1)`. -/
private lemma koksma_L2_bound {α : ℝ} (hα : 1 < α) (k h : ℤ) (hh : h ≠ 0) (N : ℕ) :
    ∫ ξ in Set.Icc (k : ℝ) (k + 1),
      ‖∑ n ∈ Finset.range N,
        fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      (N : ℝ) + (2 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := by
  have hα_pos : 0 < α := by linarith
  have hα_sub : 0 < α - 1 := by linarith
  have hα_inv_lt1 : ‖α⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hα
  have hsumm : Summable (fun m : ℕ => (m : ℝ) * (α⁻¹) ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hα_inv_lt1
  let φ : ℕ → ℝ → ℂ := fun n ξ =>
    Complex.exp (2 * ↑π * Complex.I * (h : ℂ) * (α : ℂ) ^ (n + 1) * (ξ : ℂ))
  have hφ_eq : ∀ n ξ, fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) =
      φ n ξ := by
    intro n ξ
    rw [fourier_coe_apply]
    dsimp only [φ]
    congr 1
    push_cast
    ring
  have hexpand : ∀ ξ : ℝ, ‖∑ n ∈ Finset.range N, φ n ξ‖ ^ 2 =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
          (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re := by
    intro ξ
    have hnormSq : ‖∑ n ∈ Finset.range N, φ n ξ‖ ^ 2 =
        ((∑ m ∈ Finset.range N, φ m ξ) * starRingEnd ℂ (∑ n ∈ Finset.range N, φ n ξ)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnormSq, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    dsimp only [φ]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    push_cast
    ring
  simp_rw [hφ_eq, hexpand]
  have hcont_term : ∀ m n : ℕ, Continuous (fun ξ : ℝ =>
      (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
        (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re) := fun _ _ => by fun_prop
  rw [integral_finset_sum_Icc _ _ fun m _ =>
      (by fun_prop : Continuous fun ξ : ℝ => ∑ n ∈ Finset.range N,
        (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
          (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re).continuousOn.integrableOn_Icc]
  have hswap : ∀ m ∈ Finset.range N,
      ∫ ξ in Set.Icc (k : ℝ) (k + 1), ∑ n ∈ Finset.range N,
        (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
          (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re =
      ∑ n ∈ Finset.range N, ∫ ξ in (k : ℝ)..(k + 1),
        (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
          (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re := by
    intro m _
    rw [integral_finset_sum_Icc _ _ fun n _ => (hcont_term m n).continuousOn.integrableOn_Icc]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
  rw [Finset.sum_congr rfl hswap]
  -- Bound each individual `(m, n)` term.
  have hterm : ∀ m n : ℕ,
      ∫ ξ in (k : ℝ)..(k + 1),
        (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
          (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re ≤
      if m = n then (1 : ℝ) else 1 / |α ^ (m + 1) - α ^ (n + 1)| := by
    intro m n
    split_ifs with hmn
    · subst hmn
      simp
    · set Δ : ℝ := α ^ (m + 1) - α ^ (n + 1)
      have hΔ_ne : Δ ≠ 0 := by
        intro h0
        have heq : α ^ (m + 1) = α ^ (n + 1) := sub_eq_zero.mp h0
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · exact absurd heq (pow_lt_pow_right₀ hα (by omega : m + 1 < n + 1)).ne
        · exact absurd heq.symm (pow_lt_pow_right₀ hα (by omega : n + 1 < m + 1)).ne
      set c : ℂ := 2 * ↑π * Complex.I * (h : ℂ) * (Δ : ℂ)
      have hc_ne : c ≠ 0 := by
        dsimp only [c]
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hh, hΔ_ne]
      have hint_re : ∫ ξ in (k : ℝ)..(k + 1), (Complex.exp (c * (ξ : ℂ))).re =
          (∫ ξ in (k : ℝ)..(k + 1), Complex.exp (c * (ξ : ℂ))).re := by
        have hint : IntervalIntegrable (fun ξ : ℝ => Complex.exp (c * (ξ : ℂ))) volume (k : ℝ) (k + 1) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
        exact Complex.reCLM.intervalIntegral_comp_comm hint
      rw [hint_re, integral_exp_mul_complex hc_ne]
      have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (c * (t : ℂ))‖ = 1 := fun t => by
        have heq : c * (t : ℂ) = ((2 * π * (h : ℝ) * Δ * t : ℝ) : ℂ) * Complex.I := by
          dsimp only [c]; push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      have hnorm_c : ‖c‖ = 2 * π * |(h : ℝ)| * |Δ| := by
        dsimp only [c]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hh_ge1 : (1 : ℝ) ≤ |(h : ℝ)| := by
        have : (1 : ℤ) ≤ |h| := Int.one_le_abs hh
        exact_mod_cast this
      have hpi_ge1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      calc ((Complex.exp (c * ((k + 1 : ℝ) : ℂ)) - Complex.exp (c * ((k : ℝ) : ℂ))) / c).re
          ≤ ‖(Complex.exp (c * ((k + 1 : ℝ) : ℂ)) - Complex.exp (c * ((k : ℝ) : ℂ))) / c‖ :=
            Complex.re_le_norm _
        _ = ‖Complex.exp (c * ((k + 1 : ℝ) : ℂ)) - Complex.exp (c * ((k : ℝ) : ℂ))‖ / ‖c‖ := norm_div _ _
        _ ≤ (‖Complex.exp (c * ((k + 1 : ℝ) : ℂ))‖ + ‖Complex.exp (c * ((k : ℝ) : ℂ))‖) / ‖c‖ := by
            gcongr; exact norm_sub_le _ _
        _ = 2 / (2 * π * |(h : ℝ)| * |Δ|) := by
            rw [hnorm_exp (k + 1), hnorm_exp (k : ℝ), hnorm_c]; norm_num
        _ ≤ 1 / |Δ| := by
            have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
            have hden_pos : 0 < 2 * π * |(h : ℝ)| * |Δ| := by positivity
            rw [div_le_div_iff₀ hden_pos hΔ_pos]
            have hprod : 1 ≤ π * |(h : ℝ)| := by nlinarith
            nlinarith
  -- Sum the termwise upper bounds.
  have hsum_le : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ∫ ξ in (k : ℝ)..(k + 1),
          (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
            (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if m = n then (1 : ℝ) else 1 / |α ^ (m + 1) - α ^ (n + 1)|) :=
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hterm m n
  -- Split diagonal (`m = n`), lower triangle (`n < m`), upper triangle (`m < n`).
  have hsplit : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if m = n then (1 : ℝ) else 1 / |α ^ (m + 1) - α ^ (n + 1)|) =
      (N : ℝ) + 2 * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m,
        1 / (α ^ (m + 1) - α ^ (n + 1)) := by
    have hdiag : ∀ m ∈ Finset.range N,
        ∑ n ∈ Finset.range N, (if m = n then (1 : ℝ) else 1 / |α ^ (m + 1) - α ^ (n + 1)|) =
        1 + ∑ n ∈ Finset.range N, (if n < m then 1 / (α ^ (m + 1) - α ^ (n + 1)) else 0) +
          ∑ n ∈ Finset.range N, (if m < n then 1 / (α ^ (n + 1) - α ^ (m + 1)) else 0) := by
      intro m hm
      have hmN : m ∈ Finset.range N := hm
      have h1 : (1 : ℝ) = ∑ n ∈ Finset.range N, (if m = n then (1 : ℝ) else 0) := by
        simp [hmN]
      rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hne : m ≠ n := hlt.ne
        have hnotgt : ¬ n < m := not_lt.mpr hlt.le
        have hpos : 0 < α ^ (n + 1) - α ^ (m + 1) := by
          have := pow_lt_pow_right₀ hα (by omega : m + 1 < n + 1)
          linarith
        simp only [hne, hlt, hnotgt, ↓reduceIte, zero_add]
        rw [abs_of_neg (by linarith : α ^ (m + 1) - α ^ (n + 1) < 0), neg_sub]
      · simp only [lt_irrefl, ↓reduceIte, add_zero]
        exact h1.symm
      · have hne : m ≠ n := hgt.ne'
        have hnotlt : ¬ m < n := not_lt.mpr hgt.le
        have hpos : 0 < α ^ (m + 1) - α ^ (n + 1) := by
          have := pow_lt_pow_right₀ hα (by omega : n + 1 < m + 1)
          linarith
        simp only [hne, hgt, hnotlt, ↓reduceIte, zero_add, add_zero]
        rw [abs_of_pos hpos]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hN1 : ∑ _m ∈ Finset.range N, (1 : ℝ) = (N : ℝ) := by simp
    have hlow : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if n < m then 1 / (α ^ (m + 1) - α ^ (n + 1)) else 0) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, 1 / (α ^ (m + 1) - α ^ (n + 1)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      have hm' : m < N := Finset.mem_range.mp hm
      omega
    have hhigh : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if m < n then 1 / (α ^ (n + 1) - α ^ (m + 1)) else 0) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, 1 / (α ^ (m + 1) - α ^ (n + 1)) := by
      rw [Finset.sum_comm]
      exact hlow
    rw [hN1, hlow, hhigh]
    ring
  -- Bound the lower triangle sum by `(1 / (α - 1)) * ∑' m, m * α⁻¹ ^ m`.
  have htri : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, 1 / (α ^ (m + 1) - α ^ (n + 1)) ≤
      (1 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := by
    have hrow : ∀ m : ℕ,
        ∑ n ∈ Finset.range m, 1 / (α ^ (m + 1) - α ^ (n + 1)) ≤
          (1 / (α - 1)) * ((m : ℝ) * (α⁻¹) ^ m) := by
      intro m
      calc ∑ n ∈ Finset.range m, 1 / (α ^ (m + 1) - α ^ (n + 1))
          ≤ ∑ _n ∈ Finset.range m, 1 / (α ^ m * (α - 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnm : n + 1 ≤ m := Finset.mem_range.mp hn
            have hle : α ^ (n + 1) ≤ α ^ m := pow_le_pow_right₀ hα.le hnm
            have hdiff : α ^ m * (α - 1) ≤ α ^ (m + 1) - α ^ (n + 1) := by
              rw [pow_succ]
              linarith
            exact one_div_le_one_div_of_le (by positivity) hdiff
        _ = (m : ℝ) * (1 / (α ^ m * (α - 1))) := by simp
        _ = (1 / (α - 1)) * ((m : ℝ) * (α⁻¹) ^ m) := by
            rw [inv_pow]
            field_simp [hα_pos.ne', hα_sub.ne']
    calc ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, 1 / (α ^ (m + 1) - α ^ (n + 1))
        ≤ ∑ m ∈ Finset.range N, (1 / (α - 1)) * ((m : ℝ) * (α⁻¹) ^ m) :=
          Finset.sum_le_sum fun m _ => hrow m
      _ = (1 / (α - 1)) * ∑ m ∈ Finset.range N, (m : ℝ) * (α⁻¹) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := by
          gcongr
          exact hsumm.sum_le_tsum (Finset.range N) fun _ _ => by positivity
  calc ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ∫ ξ in (k : ℝ)..(k + 1),
            (Complex.exp (2 * ↑π * Complex.I * (h : ℂ) *
              (((α ^ (m + 1) - α ^ (n + 1) : ℝ) : ℂ)) * (ξ : ℂ))).re
      ≤ (N : ℝ) + 2 * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m,
          1 / (α ^ (m + 1) - α ^ (n + 1)) := by linarith [hsum_le, hsplit]
    _ ≤ (N : ℝ) + 2 * ((1 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m) := by gcongr
    _ = (N : ℝ) + (2 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := by ring

/-- For fixed `α > 1`, `k : ℤ`, and `h ≠ 0`, for a.e. `ξ ∈ [k, k + 1]`, the Cesàro mean of
`fourier h (ξ * α ^ (n + 1))` tends to `0`. -/
private lemma ae_weyl_on_Icc {α : ℝ} (hα : 1 < α) (k h : ℤ) (hh : h ≠ 0) :
    ∀ᵐ ξ ∂(volume.restrict (Set.Icc (k : ℝ) (k + 1))),
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (𝓝 0) := by
  let S : ℕ → ℝ → ℂ := fun N ξ =>
    (∑ n ∈ Finset.range N,
      fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)
  let μ : Measure ℝ := volume.restrict (Set.Icc (k : ℝ) (k + 1))
  let C : ℝ := 1 + (2 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m
  have hC_nn : 0 ≤ C := by
    have hα_sub : 0 < α - 1 := by linarith
    have hts : 0 ≤ ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := tsum_nonneg fun _ => by positivity
    positivity
  -- Bound the lintegral of `∑' j, ‖S ((j+1)^2) ξ‖^2` on `[k, k+1]`.
  have hlint_le : ∀ j : ℕ,
      ∫⁻ ξ, ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (C / ((j + 1 : ℝ) ^ 2)) := by
    intro j
    set M : ℕ := (j + 1) ^ 2
    have hM_pos : 0 < M := by positivity
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hcont : Continuous (fun ξ : ℝ => ‖S M ξ‖ ^ 2) := by
      dsimp only [S]
      fun_prop
    have hint : Integrable (fun ξ : ℝ => ‖S M ξ‖ ^ 2) μ :=
      hcont.continuousOn.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hpull : (fun ξ : ℝ => ‖S M ξ‖ ^ 2) = fun ξ : ℝ =>
        (1 / ((M : ℝ) ^ 2)) * ‖∑ n ∈ Finset.range M,
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
      ext ξ
      dsimp only [S]
      rw [norm_div, Complex.norm_natCast, div_pow, one_div, inv_mul_eq_div]
    rw [hpull, integral_const_mul]
    have hL2 := koksma_L2_bound hα k h hh M
    have hM_eq : (M : ℝ) = (j + 1 : ℝ) ^ 2 := by dsimp only [M]; push_cast; ring
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
    calc (1 / (M : ℝ) ^ 2) * ∫ ξ in Set.Icc (k : ℝ) (k + 1),
            ‖∑ n ∈ Finset.range M,
              fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
        ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) + (2 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m) := by
          gcongr
      _ ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * C) := by
          gcongr
          have hts : 0 ≤ (2 / (α - 1)) * ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := by
            have : 0 < α - 1 := by linarith
            have : 0 ≤ ∑' m : ℕ, (m : ℝ) * (α⁻¹) ^ m := tsum_nonneg fun _ => by positivity
            positivity
          dsimp only [C]
          nlinarith
      _ = C / ((j + 1 : ℝ) ^ 2) := by
          rw [hM_eq]
          have hj : (j + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hj]
  have hmeas_term : ∀ j : ℕ, Measurable (fun ξ : ℝ => ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2)) := by
    intro j
    have hcont : Continuous (fun ξ : ℝ => ‖S ((j + 1) ^ 2) ξ‖ ^ 2) := by
      dsimp only [S]
      fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have htsum_lt_top : ∫⁻ ξ, (∑' j : ℕ, ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun j => (hmeas_term j).aemeasurable]
    have hle : ∑' j : ℕ, ∫⁻ ξ, ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2) ∂μ ≤
        ∑' j : ℕ, ENNReal.ofReal (C / ((j + 1 : ℝ) ^ 2)) :=
      tsum_le_tsum hlint_le
    refine lt_of_le_of_lt hle ?_
    have hsumm2 : Summable (fun j : ℕ => C / ((j + 1 : ℝ) ^ 2)) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by simp
      have h2 := (summable_nat_add_iff 1).mpr h1
      simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using h2.mul_left C
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm2]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ξ ∂μ, (∑' j : ℕ, ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2)) < ⊤ :=
    ae_lt_top (Measurable.tsum hmeas_term) htsum_lt_top.ne
  -- Deduce full sequence convergence from subsequence `(j+1)^2` convergence via gap filling.
  filter_upwards [hae_fin] with ξ hξ_fin
  have hsumm_sq : Summable (fun j : ℕ => ‖S ((j + 1) ^ 2) ξ‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _)
      (c := (∑' j : ℕ, ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2)).toReal) fun s => ?_
    have h1 : ENNReal.ofReal (∑ j ∈ s, ‖S ((j + 1) ^ 2) ξ‖ ^ 2) ≤
        ∑' j : ℕ, ENNReal.ofReal (‖S ((j + 1) ^ 2) ξ‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact sum_le_tsum s
    have h2 := ENNReal.toReal_mono hξ_fin.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  have hsub_tendsto : Tendsto (fun j : ℕ => ‖S ((j + 1) ^ 2) ξ‖) atTop (𝓝 0) := by
    have hsq := hsumm_sq.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hsub_tendsto (ε / 2) (by linarith)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (4 / ε)
  let N₀ : ℕ := (max J₀ (max J₁ 1) + 1) ^ 2
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_zero_right]
  set m : ℕ := Nat.sqrt N
  have hm_ge : max J₀ (max J₁ 1) + 1 ≤ m := by
    rw [Nat.le_sqrt, ← sq]
    exact hN
  have hm_pos : 1 ≤ m := by omega
  set j : ℕ := m - 1
  have hm_eq : m = j + 1 := by omega
  have hM_le : (j + 1) ^ 2 ≤ N := by
    rw [← hm_eq, sq]
    exact Nat.sqrt_le N
  have hN_lt : N < (j + 2) ^ 2 := by
    have h1 : m + 1 = j + 2 := by omega
    rw [← h1]
    have := Nat.lt_succ_sqrt N
    nlinarith
  have hgap : N - (j + 1) ^ 2 ≤ 2 * (j + 1) := by
    have : (j + 2) ^ 2 = (j + 1) ^ 2 + 2 * (j + 1) + 1 := by ring
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by nlinarith
    exact_mod_cast this
  have hdiff_sum : ‖∑ n ∈ Finset.range N,
        fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) -
      ∑ n ∈ Finset.range ((j + 1) ^ 2),
        fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ((N - (j + 1) ^ 2 : ℕ) : ℝ) := by
    have hsub_eq : ∑ n ∈ Finset.range N,
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) -
        ∑ n ∈ Finset.range ((j + 1) ^ 2),
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) =
        ∑ n ∈ Finset.Ico ((j + 1) ^ 2) N,
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 := Finset.sum_range_add_sum_Ico
        (fun n => fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))) hM_le
      linear_combination -h1
    rw [hsub_eq]
    calc ‖∑ n ∈ Finset.Ico ((j + 1) ^ 2) N,
            fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖
        ≤ ∑ n ∈ Finset.Ico ((j + 1) ^ 2) N,
            ‖fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ = ((N - (j + 1) ^ 2 : ℕ) : ℝ) := by
          have hfn : ∀ n : ℕ, ‖fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ = 1 :=
            fun _ => by rw [fourier_apply]; exact Circle.norm_coe _
          simp only [hfn, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hSN_le : ‖S N ξ‖ ≤ ‖S ((j + 1) ^ 2) ξ‖ + 2 / ((j + 1 : ℝ)) := by
    have hdecomp : S N ξ = (((j + 1) ^ 2 : ℕ) : ℂ) / (N : ℂ) * S ((j + 1) ^ 2) ξ +
        (∑ n ∈ Finset.range N,
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) -
         ∑ n ∈ Finset.range ((j + 1) ^ 2),
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ) := by
      dsimp only [S]
      have hM0 : (((j + 1) ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
      field_simp [hM0, hN0]
      ring
    rw [hdecomp]
    have hratio : ‖(((j + 1) ^ 2 : ℕ) : ℂ) / (N : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hN_pos]
      exact_mod_cast hM_le
    have hterm1 : ‖(((j + 1) ^ 2 : ℕ) : ℂ) / (N : ℂ) * S ((j + 1) ^ 2) ξ‖ ≤ ‖S ((j + 1) ^ 2) ξ‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg (S ((j + 1) ^ 2) ξ)]
    have hterm2 : ‖(∑ n ∈ Finset.range N,
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) -
         ∑ n ∈ Finset.range ((j + 1) ^ 2),
          fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ)‖ ≤
        2 / ((j + 1 : ℝ)) := by
      rw [norm_div, Complex.norm_natCast]
      have hgap_r : ((N - (j + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * (j + 1 : ℝ) := by exact_mod_cast hgap
      have hM_le_r : ((j + 1 : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hM_le
      have hj_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
      calc ‖∑ n ∈ Finset.range N,
              fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) -
             ∑ n ∈ Finset.range ((j + 1) ^ 2),
              fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))‖ / (N : ℝ)
          ≤ ((N - (j + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) := by gcongr
        _ ≤ (2 * (j + 1 : ℝ)) / ((j + 1 : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ hN_pos (by positivity)]
            nlinarith
        _ = 2 / ((j + 1 : ℝ)) := by field_simp [hj_pos.ne']
    exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)
  have hj_ge0 : J₀ ≤ j := by omega
  have hj_ge1 : J₁ ≤ j + 1 := by omega
  have h1 : ‖S ((j + 1) ^ 2) ξ‖ < ε / 2 := by
    have := hJ₀ j hj_ge0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have h2 : 2 / ((j + 1 : ℝ)) < ε / 2 := by
    have hj_gt : 4 / ε < (j + 1 : ℝ) := lt_of_lt_of_le hJ₁ (by exact_mod_cast hj_ge1)
    have hj_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    rw [div_lt_div_iff₀ hj_pos two_pos]
    rw [div_lt_iff₀ hε] at hj_gt
    linarith
  linarith

end Helpers

/-- Verbatim statement of `Bugeaud61.problem_10_61.variants.almost_every` from
`FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean`. -/
theorem problem_10_61.variants.almost_every (α : ℝ) (hα : 1 < α) :
    ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
  let Bad : Set ℝ := {ξ : ℝ | ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1)}
  change volume Bad = 0
  have hBad_cover : Bad ⊆ ⋃ k : ℤ, Bad ∩ Set.Icc (k : ℝ) (k + 1) := by
    intro ξ hξ
    refine Set.mem_iUnion.mpr ⟨⌊ξ⌋, hξ, Int.floor_le ξ, (Int.lt_floor_add_one ξ).le⟩
  refine measure_mono_null hBad_cover (measure_iUnion_null fun k => ?_)
  have hrestr : ∀ᵐ ξ ∂(volume.restrict (Set.Icc (k : ℝ) (k + 1))),
      IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
    have hall : ∀ᵐ ξ ∂(volume.restrict (Set.Icc (k : ℝ) (k + 1))),
        ∀ h : ℤ, h ≠ 0 →
          Tendsto (fun N : ℕ =>
            (∑ n ∈ Finset.range N,
              fourier (T := (1 : ℝ)) h ((ξ * α ^ (n + 1) : ℝ) : AddCircle (1 : ℝ))) / (N : ℂ))
            atTop (𝓝 0) := by
      rw [ae_all_iff]
      intro h
      by_cases hh : h = 0
      · exact ae_of_all _ fun _ hne => absurd hh hne
      · filter_upwards [ae_weyl_on_Icc hα k h hh] with ξ hξ _
        exact hξ
    filter_upwards [hall] with ξ hξ
    exact isEquidistributedModuloOne_of_weyl (fun n => ξ * α ^ (n + 1)) hξ
  rw [ae_iff] at hrestr
  have heq : {a | ¬ IsEquidistributedModuloOne fun n => a * α ^ (n + 1)} = Bad := rfl
  rw [heq, Measure.restrict_apply' measurableSet_Icc] at hrestr
  exact hrestr

end Bugeaud61

#print axioms Bugeaud61.problem_10_61.variants.almost_every
