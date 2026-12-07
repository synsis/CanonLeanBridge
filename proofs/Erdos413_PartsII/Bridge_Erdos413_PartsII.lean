import Papers.arxiv_2604_15042.MainTheorem

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos413.erdos_413.parts.ii`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/413.lean`, lines 44–90,
tagged `@[category research solved, question, AMS 11]`, **unlinked `sorry`**):

  def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
    ∀ m < n, (m : ℝ) + f m ≤ n

  theorem erdos_413.parts.ii :
      (∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite)

Source certified proof (`google-deepmind/formal-papers-2026`,
SHA `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`,
`arxiv/2604.15042/Papers/arxiv_2604_15042/MainTheorem.lean`, line 865,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  `Papers.arxiv_2604_15042.main_theorem_minus_zero`
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).

## Mathematical Bridge Provided Here

`main_theorem_minus_zero` gives `C > 0` and infinitely many `n : ℕ` such that for all `0 ≤ k < n`,
`ω(n - k) ≤ Ω(n - k) ≤ C * Real.log (k + 2)`.
Taking `ε := 1 / (2 * C) > 0`, for any `m < n`, let `k := n - m ≥ 1`:
- `Real.log (k + 2) ≤ (k + 2) - 1 = k + 1 ≤ 2 * k`,
- hence `ε * ω m ≤ ε * Ω m ≤ (1 / (2 * C)) * (C * (2 * k)) = k = n - m`,
- hence `(m : ℝ) + ε * ω m ≤ n` for all `m < n` (and similarly for `Ω`).
-/

namespace LeanHarvest.Erdos413Bridge

open ArithmeticFunction
open scoped omega Omega

/-- Verbatim from `FormalConjectures/ErdosProblems/413.lean`. -/
def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, (m : ℝ) + f m ≤ n

/-- Stronger `Ω`-barrier corollary: there exists `ε > 0` with infinitely many `ε`-barriers for `Ω`. -/
theorem erdos_413_parts_ii_bigOmega :
    ∃ ε > (0 : ℝ), { n | IsBarrier (fun m => ε * Ω m) n }.Infinite := by
  obtain ⟨C, hC, hinf⟩ := Papers.arxiv_2604_15042.main_theorem_minus_zero
  refine ⟨1 / (2 * C), by positivity, hinf.mono fun n hn m hmn => ?_⟩
  let k : ℕ := n - m
  have hk_pos : 1 ≤ k := by omega
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, ArithmeticFunction.map_zero, mul_zero, add_zero, Nat.cast_nonneg]
  · have hkn : k < n := by omega
    have hnk : n - k = m := by omega
    have hOm : (Ω m : ℝ) ≤ C * Real.log ((k : ℝ) + 2) := by
      have h := (hn k hkn).2
      rw [hnk] at h
      exact h
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ 2 * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
    have hprod : (1 / (2 * C)) * (Ω m : ℝ) ≤ (k : ℝ) := by
      have h1 : (Ω m : ℝ) ≤ C * (2 * (k : ℝ)) :=
        hOm.trans (mul_le_mul_of_nonneg_left hlog_le hC.le)
      have h2 : (1 / (2 * C)) * (Ω m : ℝ) ≤ (1 / (2 * C)) * (C * (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (1 / (2 * C)) * (C * (2 * (k : ℝ))) = (k : ℝ) := by
        field_simp [hC.ne']
      linarith
    have hmk : (m : ℝ) + (k : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hmn.le
    linarith

/-- Verbatim statement of `Erdos413.erdos_413.parts.ii` from
`FormalConjectures/ErdosProblems/413.lean` (unlinked `sorry`). -/
theorem erdos_413_parts_ii :
    (∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite) := by
  obtain ⟨ε, hε, hinf⟩ := erdos_413_parts_ii_bigOmega
  refine ⟨ε, hε, hinf.mono fun n hn m hmn => ?_⟩
  have hωΩ : (ω m : ℝ) ≤ (Ω m : ℝ) := by
    exact_mod_cast (show ω m ≤ Ω m from by
      rw [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
        ArithmeticFunction.cardFactors_apply]
      exact (List.dedup_sublist m.primeFactorsList).length_le)
  have hmul : ε * (ω m : ℝ) ≤ ε * (Ω m : ℝ) := mul_le_mul_of_nonneg_left hωΩ hε.le
  linarith [hn m hmn]

#print axioms erdos_413_parts_ii
#print axioms erdos_413_parts_ii_bigOmega

end LeanHarvest.Erdos413Bridge
