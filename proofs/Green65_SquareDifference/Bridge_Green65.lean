import OAI.Combinatorics.SquareDifference.Main

/-!
# Certified Cross-Repo Bridge: Closure of Ben Green's Open Problem 65 (`Green65`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/GreensOpenProblems/65.lean`):
  - `Green65.green_65` (`@[category research open, question, AMS 5 11]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/SquareDifference/Main.lean`):
  - `OAI.SquareDifference.power_saving`

Note on environment: checked in Lean `v4.34.1` (Mathlib `d13f23b7...`, OpenAI's pinned environment;
target definitions and theorem statement ported verbatim from `formal-conjectures`).
-/

namespace LeanHarvest.Green65Bridge

open Filter
open scoped Pointwise

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/65.lean`. -/
def IsNonzeroSquare (d : ℤ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ d = (n : ℤ) ^ 2

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/65.lean`. -/
def LargeDifferencePattern (P : ℤ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℤ,
    A ⊆ Finset.Icc 1 (N : ℤ) →
      (N : ℝ) ^ (1 - c) ≤ (A.card : ℝ) →
        ∃ d ∈ A - A, P d

/-- Interface transport: having no nonzero square in the pointwise difference set `A - A`
implies `OAI.SquareDifference.IsSquareDifferenceFree A`. -/
lemma isSquareDifferenceFree_of_no_nonzero_square_diff {A : Finset ℤ}
    (h : ¬ ∃ d ∈ A - A, IsNonzeroSquare d) :
    OAI.SquareDifference.IsSquareDifferenceFree A := by
  intro a ha b hb m hm heq
  apply h
  refine ⟨a - b, Finset.sub_mem_sub ha hb, m, by omega, heq⟩

/-- Certified closure of `Green65.green_65`:
there exists `c ∈ (0, 1)` such that for all sufficiently large `N`, every subset
`A ⊆ {1, ..., N}` of size at least `N ^ (1 - c)` has a difference equal to a nonzero square. -/
theorem green_65 : LargeDifferencePattern IsNonzeroSquare := by
  obtain ⟨c₀, C, hc₀, hbound⟩ := OAI.SquareDifference.power_saving
  let c : ℝ := min (c₀ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hc₀) (by norm_num)
  have hc_lt_one : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hc_lt_c₀ : c < c₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc₀)
  have hdiff_pos : 0 < c₀ - c := sub_pos.mpr hc_lt_c₀
  refine ⟨c, hc_pos, hc_lt_one, ?_⟩
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (c₀ - c)) atTop atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  have hev_gt : ∀ᶠ N : ℕ in atTop, C < (N : ℝ) ^ (c₀ - c) :=
    htend.eventually_gt_atTop C
  filter_upwards [eventually_ge_atTop 1, hev_gt] with N hN1 hC_lt A hA hcard
  by_contra hno
  have hfree : OAI.SquareDifference.IsSquareDifferenceFree A :=
    isSquareDifferenceFree_of_no_nonzero_square_diff hno
  have hupper : (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - c₀) := hbound N hN1 A hA hfree
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrpow_pos : 0 < (N : ℝ) ^ (1 - c₀) := Real.rpow_pos_of_pos hN_pos (1 - c₀)
  have hmul_lt : C * (N : ℝ) ^ (1 - c₀) < (N : ℝ) ^ (c₀ - c) * (N : ℝ) ^ (1 - c₀) :=
    mul_lt_mul_of_pos_right hC_lt hrpow_pos
  have hrpow_eq : (N : ℝ) ^ (c₀ - c) * (N : ℝ) ^ (1 - c₀) = (N : ℝ) ^ (1 - c) := by
    rw [← Real.rpow_add hN_pos]
    congr 1
    ring
  rw [hrpow_eq] at hmul_lt
  linarith

end LeanHarvest.Green65Bridge

#print axioms LeanHarvest.Green65Bridge.green_65
