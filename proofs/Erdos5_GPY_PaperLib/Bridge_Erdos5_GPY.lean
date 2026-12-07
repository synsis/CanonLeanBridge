import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth

/-!
# Bridge: PaperLib (`BoundedPrimeGaps.MaynardTao`) -> FormalConjectures/ErdosProblems/5

This file reproduces verbatim the definitions `primeGap` (from
`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`), `normalizedGap`, `limitPointSet`, and
the unlinked `research solved` theorem statement `Erdos5.erdos_5.variants.goldston_pintz_yildirim`
from `FormalConjectures/ErdosProblems/5.lean` (zero open PRs touching `goldston_pintz_yildirim`!).

We deduce `0 ∈ limitPointSet` unconditionally from PaperLib's Maynard–Tao bounded prime gaps theorem
`Nat.exists_bounded_prime_gap`: infinitely many consecutive prime gaps satisfy
`primeGap n ≤ B`, hence `0 ≤ primeGap n / log n ≤ B / log n → 0`.

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean
-- ============================================================================

noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

-- ============================================================================
-- Verbatim definitions & theorem from FormalConjectures/ErdosProblems/5.lean
-- ============================================================================

open Filter Real Set
open scoped Topology

namespace Erdos5

noncomputable def normalizedGap (n : ℕ) : ℝ := primeGap n / log n

def limitPointSet : Set ℝ := {x : ℝ | MapClusterPt x atTop normalizedGap}

/--
$0\in S$ by the work of Goldston, Pintz, and Yildirim [GPY09] on small prime gaps.
-/
theorem erdos_5.variants.goldston_pintz_yildirim : (0 : ℝ) ∈ limitPointSet := by
  obtain ⟨B, -, hB⟩ := Nat.exists_bounded_prime_gap
  have hfreq_gap : ∃ᶠ n : ℕ in atTop, primeGap n ≤ B := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨p, q, hp_ge, hpq, hq_le, hp, hq⟩ := hB (Nat.nth Nat.Prime N)
    let n := Nat.count Nat.Prime p
    have hnth_n : Nat.nth Nat.Prime n = p := Nat.nth_count hp
    have hN_le : N ≤ n := by
      have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      by_contra! hlt
      have hltp : Nat.nth Nat.Prime n < Nat.nth Nat.Prime N := hmono hlt
      omega
    have hnext_le : Nat.nth Nat.Prime (n + 1) ≤ q := by
      have hcnt_lt : n < Nat.count Nat.Prime q := by
        dsimp only [n]
        exact Nat.count_strict_mono hp hpq
      have hle : n + 1 ≤ Nat.count Nat.Prime q := hcnt_lt
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
      rwa [Nat.nth_count hq] at hmono
    refine ⟨n, hN_le, ?_⟩
    dsimp only [primeGap]
    omega
  change MapClusterPt (0 : ℝ) atTop normalizedGap
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hlog : Tendsto (fun n : ℕ => (B : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, (B : ℝ) / Real.log (n : ℝ) < ε ∧ 2 ≤ n :=
    (hlog.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop 2)
  refine (hfreq_gap.and_eventually hev).mono fun n ⟨hgap, hlt, hn2⟩ => ?_
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnn : 0 ≤ normalizedGap n :=
    div_nonneg (Nat.cast_nonneg _) hlog_pos.le
  rw [abs_of_nonneg hnn]
  have hle : normalizedGap n ≤ (B : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hgap) hlog_pos.le
  exact lt_of_le_of_lt hle hlt

#print axioms erdos_5.variants.goldston_pintz_yildirim

end Erdos5
