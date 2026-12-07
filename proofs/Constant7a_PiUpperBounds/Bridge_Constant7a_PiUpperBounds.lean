import OAI.NumberTheory.PiExponent.Main
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# Certified Cross-Repo Bridge: Closure of `Constant7a.{c7a_le_42, c7a_lt_14_797075, c7a_upper_bound}`

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/OptimizationConstants/7a.lean`):
  - `Constant7a.irrationalityExponent`
  - `Constant7a.C7a`
  - `Constant7a.c7a_le_42` (`@[category research solved, AMS 11]`, unlinked `sorry`, 0 open PRs)
  - `Constant7a.c7a_lt_14_797075` (`@[category research solved, AMS 11]`, unlinked `sorry`, 0 open PRs)
  - `Constant7a.c7a_upper_bound` (`@[category research solved, AMS 11]`, unlinked `sorry`, 0 open PRs)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/NumberTheory/PiExponent/Main.lean`):
  - `OAI.PiExponent.pi_integer_eventual_lower_bound`:
    `∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|`

Proof architecture:
1. Show `C7a ≤ 2` (`c7a_le_two`): for any `r : ℝ≥0` with `LiouvilleWith (r : ℝ) Real.pi`,
   assuming `2 < (r : ℝ)` and setting `ν := (2 + r) / 2 ∈ (2, r)` yields a contradiction between
   `OAI.PiExponent.pi_integer_eventual_lower_bound ν` and the infinitely many approximations
   `|π - m / n| < C / n ^ r` once `n ^ (r - ν) ≥ C` and `n ≥ Q`.
2. Deduce all three unlinked upper-bound theorems `c7a_le_42`, `c7a_lt_14_797075`, and
   `c7a_upper_bound` immediately from `C7a ≤ 2`.
-/

namespace LeanHarvest.Constant7aPiUpperBoundsBridge

open Real ENNReal Set NNReal Filter

/-- Verbatim definition from `FormalConjectures/OptimizationConstants/7a.lean`. -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup ((↑) '' {p : ℝ≥0 | LiouvilleWith p x})

/-- Verbatim definition from `FormalConjectures/OptimizationConstants/7a.lean`. -/
noncomputable def C7a : ℝ≥0∞ := irrationalityExponent π

private lemma c7a_le_two : C7a ≤ 2 := by
  unfold C7a irrationalityExponent
  apply sSup_le
  rintro _ ⟨r, hr, rfl⟩
  have hr_le : (r : ℝ) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    let ν : ℝ := (2 + (r : ℝ)) / 2
    have hν2 : 2 < ν := by dsimp only [ν]; linarith
    have hδ : 0 < (r : ℝ) - ν := by dsimp only [ν]; linarith
    obtain ⟨Q, hQ2, hlow⟩ := OAI.PiExponent.pi_integer_eventual_lower_bound ν hν2
    obtain ⟨C, hfreq⟩ := hr
    have hpow_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) - ν)) atTop atTop :=
      (_root_.tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    have hev_big : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ ((r : ℝ) - ν) :=
      hpow_top.eventually (eventually_ge_atTop C)
    have hev_Q : ∀ᶠ n : ℕ in atTop, Q ≤ (n : ℤ) := by
      refine eventually_atTop.mpr ⟨max 1 Q.toNat, fun n hn => ?_⟩
      have hQ_nonneg : 0 ≤ Q := by linarith
      have h1 : Q.toNat ≤ n := (le_max_right _ _).trans hn
      have h2 : (Q.toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
      rwa [Int.toNat_of_nonneg hQ_nonneg] at h2
    have hev_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    obtain ⟨n, ⟨m, _hne, hlt⟩, hC_le, hQn, hn1⟩ :=
      (hfreq.and_eventually (hev_big.and (hev_Q.and hev_pos))).exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlb := hlow m (n : ℤ) hQn
    simp only [Int.cast_natCast] at hlb
    have hub : C / (n : ℝ) ^ (r : ℝ) ≤ (n : ℝ) ^ (-ν) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      calc C ≤ (n : ℝ) ^ ((r : ℝ) - ν) := hC_le
        _ = (n : ℝ) ^ (-ν + (r : ℝ)) := by congr 1; ring
        _ = (n : ℝ) ^ (-ν) * (n : ℝ) ^ (r : ℝ) := Real.rpow_add hn_pos _ _
    linarith
  have hr_nn : r ≤ (2 : ℝ≥0) := by exact_mod_cast hr_le
  exact_mod_cast hr_nn

/-- Certified closure of `Constant7a.c7a_le_42` (Mahler 1953). -/
theorem c7a_le_42 : C7a ≤ 42 :=
  c7a_le_two.trans (by norm_num)

/-- Certified closure of `Constant7a.c7a_lt_14_797075` (Rhin–Viola 1993). -/
theorem c7a_lt_14_797075 : C7a < 14.797075 := by
  refine lt_of_le_of_lt c7a_le_two ?_
  change ((2 : ℝ≥0) : ℝ≥0∞) < ((14.797075 : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  norm_num

/-- Certified closure of `Constant7a.c7a_upper_bound` (Zeilberger–Zudilin 2020). -/
theorem c7a_upper_bound : C7a < 7.103205334138 := by
  refine lt_of_le_of_lt c7a_le_two ?_
  change ((2 : ℝ≥0) : ℝ≥0∞) < ((7.103205334138 : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  norm_num

#print axioms c7a_le_42
#print axioms c7a_lt_14_797075
#print axioms c7a_upper_bound

end LeanHarvest.Constant7aPiUpperBoundsBridge
