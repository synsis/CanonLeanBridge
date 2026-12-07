import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OAI.Analysis.Littlewood.Main

/-!
# Certified Cross-Repo Bridge: Refutation of Golay's Merit Factor Conjecture (`Green84.green_84.variants.golay`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/GreensOpenProblems/84.lean`):
  - `Green84.green_84.variants.golay` (`@[category research solved, AMS 5 42]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Analysis/Littlewood/Main.lean`):
  - `OAI.AsymptoticallyMinimalLittlewood.main : OAI.AsymptoticallyMinimalLittlewood.MainStatement`
-/

namespace LeanHarvest.Green84GolayBridge

open scoped Finset BigOperators

/-- Verbatim from `FormalConjecturesForMathlib/Analysis/SpecialFunctions/AdditiveCharacter.lean`. -/
noncomputable def additiveChar (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

local notation "e" => additiveChar

/-- Verbatim from `FormalConjectures/GreensOpenProblems/84.lean`. -/
def IsSignOn (N : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ n ∈ Finset.Icc 1 N, f n = 1 ∨ f n = -1

/-- Verbatim from `FormalConjectures/GreensOpenProblems/84.lean`. -/
noncomputable def fourierSum (N : ℕ) (f : ℕ → ℤ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * e (n * θ)

lemma norm_additiveChar (x : ℝ) : ‖e x‖ = 1 := by
  unfold additiveChar
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma additiveChar_nat_mul (n : ℕ) (θ : ℝ) : e ((n : ℝ) * θ) = (e θ) ^ n := by
  unfold additiveChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma continuous_additiveChar : Continuous additiveChar := by
  unfold additiveChar
  fun_prop

lemma continuous_fourierSum (N : ℕ) (f : ℕ → ℤ) : Continuous (fourierSum N f) := by
  unfold fourierSum
  refine continuous_finsetSum _ fun n _ => ?_
  exact continuous_const.mul (continuous_additiveChar.comp (continuous_const.mul continuous_id))

lemma fourierSum_eq_mul_littlewood {N : ℕ} (ε : Fin N → ℝ)
    (f : ℕ → ℤ)
    (hf : ∀ k : Fin N, (f (k.1 + 1) : ℝ) = ε k)
    (θ : ℝ) :
    fourierSum N f θ =
      e θ * OAI.AsymptoticallyMinimalLittlewood.littlewoodValue ε (e θ) := by
  unfold fourierSum OAI.AsymptoticallyMinimalLittlewood.littlewoodValue
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (k : Fin N) _ => k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab
    exact Fin.ext (by omega)
  · intro n hn
    obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hn
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro k _
    have hfk : (f (k.1 + 1) : ℂ) = (ε k : ℂ) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (hf k)
      simpa using this
    rw [hfk, additiveChar_nat_mul, pow_succ']
    ring

/-- Certified proof of `Green84.green_84.variants.golay` (disproof of Golay's merit factor
conjecture). -/
theorem green_84_variants_golay :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ f : ℕ → ℤ, IsSignOn N f →
      (1 + c) * (N : ℝ) ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖fourierSum N f θ‖ ^ 4 := by
  rintro ⟨c, hc, hGolay⟩
  let η : ℝ := min 1 (c / 16)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_lec : η ≤ c / 16 := min_le_right _ _
  have hpow4 : (1 + η) ^ 4 < 1 + c := by
    have hη0 : 0 ≤ η := hη_pos.le
    have h2 : η ^ 2 ≤ η := by nlinarith
    have h3 : η ^ 3 ≤ η := by nlinarith
    have h4 : η ^ 4 ≤ η := by nlinarith
    nlinarith
  obtain ⟨N₀, _, hmain⟩ := OAI.AsymptoticallyMinimalLittlewood.main η hη_pos
  let N : ℕ := max N₀ 2
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := le_max_right _ _
  obtain ⟨ε, hε, hbound⟩ := hmain N hN₀
  classical
  let f : ℕ → ℤ := fun n =>
    if h : 1 ≤ n ∧ n ≤ N then
      if ε ⟨n - 1, by omega⟩ = 1 then 1 else -1
    else 1
  have hf_sign : IsSignOn N f := by
    intro n hn
    obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hn
    dsimp [f]
    rw [dite_eq_left ⟨h1, hN⟩]
    split_ifs <;> simp
  have hf_eq : ∀ k : Fin N, (f (k.1 + 1) : ℝ) = ε k := by
    intro k
    dsimp [f]
    have hk : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ N := ⟨by omega, by omega⟩
    rw [dite_eq_left hk]
    rcases hε k with hneg | hpos
    · rw [ite_eq_right (by linarith), hneg]
      norm_num
    · rw [ite_eq_left hpos, hpos]
      norm_num
  have hpt : ∀ θ : ℝ, ‖fourierSum N f θ‖ ^ 4 ≤ (1 + η) ^ 4 * (N : ℝ) ^ 2 := by
    intro θ
    have hnorm : ‖fourierSum N f θ‖ ≤ (1 + η) * Real.sqrt N := by
      rw [fourierSum_eq_mul_littlewood ε f hf_eq θ, norm_mul, norm_additiveChar, one_mul]
      exact hbound (e θ) (norm_additiveChar θ)
    have h1 : ‖fourierSum N f θ‖ ^ 4 ≤ ((1 + η) * Real.sqrt N) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 4
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : ((1 + η) * Real.sqrt N) ^ 4 = (1 + η) ^ 4 * (N : ℝ) ^ 2 := by
      have hsq : (Real.sqrt N) ^ 4 = (N : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hN0]
      rw [mul_pow, hsq]
    linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ => ‖fourierSum N f θ‖ ^ 4)
      MeasureTheory.volume 0 1 :=
    ((continuous_fourierSum N f).norm.pow 4).intervalIntegrable 0 1
  have hint_c : IntervalIntegrable (fun _ : ℝ => (1 + η) ^ 4 * (N : ℝ) ^ 2)
      MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint_le : ∫ θ in (0 : ℝ)..1, ‖fourierSum N f θ‖ ^ 4 ≤
      (1 + η) ^ 4 * (N : ℝ) ^ 2 := by
    calc
      ∫ θ in (0 : ℝ)..1, ‖fourierSum N f θ‖ ^ 4
          ≤ ∫ _θ in (0 : ℝ)..1, (1 + η) ^ 4 * (N : ℝ) ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num) hint_f hint_c (fun θ _ => hpt θ)
      _ = (1 + η) ^ 4 * (N : ℝ) ^ 2 := by simp
  have hlower := hGolay N hN2 f hf_sign
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hstrict : (1 + η) ^ 4 * (N : ℝ) ^ 2 < (1 + c) * (N : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hpow4 hNpos
  linarith

end LeanHarvest.Green84GolayBridge

#print axioms LeanHarvest.Green84GolayBridge.green_84_variants_golay
