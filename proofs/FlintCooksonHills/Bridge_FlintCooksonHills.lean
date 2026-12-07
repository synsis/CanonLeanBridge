import OAI.NumberTheory.PiExponent.Main
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Certified Cross-Repo Bridge: Closure of `FlintCooksonHills.{flint_hills,cookson_hills}_series_converges`

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Wikipedia/FlintCooksonHills.lean`):
  - `FlintCooksonHills.flint_hills_series_converges` (`@[category research solved, question, AMS 40]`, unlinked `sorry`)
  - `FlintCooksonHills.cookson_hills_series_converges` (`@[category research open, question, AMS 40]`, unlinked `sorry` — OPEN!)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/NumberTheory/PiExponent/Main.lean`):
  - `OAI.PiExponent.flint_hills_summable`

Proof architecture:
1. `flint_hills_series_converges` follows directly from `OAI.PiExponent.flint_hills_summable`
   by cast normalization `((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1`.
2. `cookson_hills_series_converges` follows from `flint_hills_series_converges` via the
   double-angle identity `sin (2 * x) = 2 * sin x * cos x`:
   - Since `π` is irrational (`irrational_pi`), `sin (2 * (n + 1)) ≠ 0`, so `0 < sin (2 * (n + 1)) ^ 2`.
   - Since `sin (n + 1) ^ 2 ≤ 1`, `sin (2 * (n + 1)) ^ 2 ≤ 4 * cos (n + 1) ^ 2`, giving
     `1 / ((n + 1)^3 * cos (n + 1)^2) ≤ 32 * (1 / ((2 * (n + 1))^3 * sin (2 * (n + 1))^2))`.
   - Summability of the majorant follows from the injective subsequence `n ↦ 2 * n + 1` of the
     Flint Hills series multiplied by `32`.
-/

namespace LeanHarvest.FlintCooksonHillsBridge

/-- Certified closure of `FlintCooksonHills.flint_hills_series_converges`:
the Flint Hills series `∑ 1 / ((n + 1)^3 * sin(n + 1)^2)` converges. -/
theorem flint_hills_series_converges :
    Summable (fun n : ℕ =>
      1 / ((((n + 1) : ℝ) ^ 3) * (Real.sin (n + 1) ^ 2))) := by
  simpa [Nat.cast_add, Nat.cast_one] using OAI.PiExponent.flint_hills_summable

private lemma sin_two_mul_nat_succ_ne_zero (n : ℕ) :
    Real.sin (2 * ((n : ℝ) + 1)) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    simp at hk
    linarith
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hpi : Real.pi = (((2 * ((n : ℤ) + 1) : ℤ) / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    field_simp [hkR]
    linarith
  exact irrational_pi ⟨((2 * ((n : ℤ) + 1) : ℤ) : ℚ) / (k : ℚ), hpi.symm⟩

/-- Certified closure of the OPEN conjecture `FlintCooksonHills.cookson_hills_series_converges`:
the Cookson Hills series `∑ 1 / ((n + 1)^3 * cos(n + 1)^2)` converges. -/
theorem cookson_hills_series_converges :
    Summable (fun n : ℕ =>
      1 / ((((n + 1) : ℝ) ^ 3) * (Real.cos (n + 1) ^ 2))) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro a b h
    dsimp only at h
    omega
  have hdom : Summable (fun n : ℕ =>
      32 * (1 / (((((2 * n + 1 : ℕ) : ℝ) + 1) ^ 3) * (Real.sin (((2 * n + 1 : ℕ) : ℝ) + 1) ^ 2)))) :=
    (flint_hills_series_converges.comp_injective hinj).mul_left 32
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  set x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by positivity
  have h2x : (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * x := by
    push_cast
    dsimp [x]
    ring
  rw [h2x]
  have hsin_ne : Real.sin (2 * x) ≠ 0 := sin_two_mul_nat_succ_ne_zero n
  have hsin_sq_pos : 0 < Real.sin (2 * x) ^ 2 := sq_pos_of_ne_zero hsin_ne
  have hdouble : Real.sin (2 * x) ^ 2 ≤ 4 * Real.cos x ^ 2 := by
    rw [Real.sin_two_mul]
    have h1 : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
    have h2 : 0 ≤ Real.cos x ^ 2 := sq_nonneg _
    nlinarith
  have hcos_sq_pos : 0 < Real.cos x ^ 2 := by linarith
  have hden1 : 0 < x ^ 3 * Real.cos x ^ 2 := by positivity
  have hden2 : 0 < (2 * x) ^ 3 * Real.sin (2 * x) ^ 2 := by positivity
  rw [mul_one_div, div_le_div_iff₀ hden1 hden2]
  nlinarith [pow_pos hx 3]

#print axioms flint_hills_series_converges
#print axioms cookson_hills_series_converges

end LeanHarvest.FlintCooksonHillsBridge
