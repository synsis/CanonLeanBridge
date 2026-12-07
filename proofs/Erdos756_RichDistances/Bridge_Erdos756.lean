import Papers.arxiv_2407_01174.TheoremTwo
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos756` (2 Unlinked Theorems)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/756.lean`, lines 43–83, and
`FormalConjecturesForMathlib/Geometry/Metric.lean`, lines 38–56;
both targets are **100% UNLINKED `sorry`**, zero `formal_proof` links, zero open PRs):

1. `Erdos756.erdos_756` (`@[category research solved, question, AMS 52]`):
   `(fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (maxRichDistances n : ℝ))`

2. `Erdos756.erdos_756.variants.bhowmick_general` (`@[category research solved, AMS 52]`):
   `(m : ℕ) (hm : 1 ≤ m) : ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ², A.card = n ∧ n / (2 * (m + 1)) ≤ (richDistances A (n + m)).card`

Source certified proof (`google-deepmind/formal-papers-2024`,
`arxiv/2407.01174/Papers/arxiv_2407_01174/TheoremTwo.lean`, lines 318 & 382,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  - `Papers.arxiv_2407_01174.theorem_rich_distance_generalized`
  - `Papers.arxiv_2407_01174.theorem_rich_distance_of_generalized`
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).

## Mathematical Bridge Provided Here

1. Using `Papers.arxiv_2407_01174.two_mul_distMultiplicity_eq_card_offDiag_filter`, we prove
   `distanceMultiplicity S d = Papers.arxiv_2407_01174.distMultiplicity S d` and show that any
   distance `d` with positive multiplicity belongs to `distanceSet S`.
2. Hence `HasRichDistances S k t` with `1 ≤ t` implies `k ≤ (richDistances S t).card`.
3. Applying `theorem_rich_distance_generalized hm n` closes `erdos_756.variants.bhowmick_general`
   (in fact for all `n : ℕ`).
4. Specializing to `m = 1` (`theorem_rich_distance_of_generalized n`) and proving `BddAbove` for
   the defining set of `maxRichDistances n` yields `n / 4 ≤ maxRichDistances n`, hence
   `(n : ℝ) ≤ 8 * (maxRichDistances n : ℝ)` for all `n ≥ 4`, closing `erdos_756`.
-/

namespace LeanHarvest.Erdos756Bridge

open Filter
open scoped Finset Asymptotics

/-- Verbatim abbreviation for `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  letI := Classical.decEq X
  letI := Classical.decEq ℝ
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def distanceMultiplicity {X : Type*} [MetricSpace X] (points : Finset X) (d : ℝ) :
    ℕ :=
  letI := Classical.decEq X
  letI := Classical.decEq ℝ
  #(points.offDiag.filter fun (pair : X × X) => dist pair.1 pair.2 = d) / 2

/-- Verbatim from `FormalConjectures/ErdosProblems/756.lean`. -/
noncomputable def richDistances (A : Finset R2) (k : ℕ) : Finset ℝ :=
  (distanceSet A).filter fun d => k ≤ distanceMultiplicity A d

/-- Verbatim from `FormalConjectures/ErdosProblems/756.lean`. -/
noncomputable def maxRichDistances (n : ℕ) : ℕ :=
  sSup {(richDistances A (n + 1)).card | (A : Finset R2) (_ : A.card = n)}

private lemma distanceMultiplicity_eq_distMultiplicity (A : Finset R2) (d : ℝ) :
    distanceMultiplicity A d = Papers.arxiv_2407_01174.distMultiplicity A d := by
  classical
  unfold distanceMultiplicity
  have h2 := Papers.arxiv_2407_01174.two_mul_distMultiplicity_eq_card_offDiag_filter A d
  have hcard :
      (#(A.offDiag.filter fun pair : R2 × R2 => dist pair.1 pair.2 = d)) =
        2 * Papers.arxiv_2407_01174.distMultiplicity A d := by
    convert h2.symm
  rw [hcard, Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma mem_distanceSet_of_distMultiplicity_pos {A : Finset R2} {d : ℝ}
    (hd : 0 < Papers.arxiv_2407_01174.distMultiplicity A d) :
    d ∈ distanceSet A := by
  classical
  rw [Papers.arxiv_2407_01174.distMultiplicity_def, Finset.card_pos] at hd
  obtain ⟨p, hp⟩ := hd
  rcases Papers.arxiv_2407_01174.mem_distPairs_iff.mp hp with ⟨hsub, _, x, hx, y, hy, hxy, hdist⟩
  unfold distanceSet
  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hsub hx, hsub hy, hxy⟩, hdist⟩

private lemma card_richDistances_ge_of_hasRichDistances {A : Finset R2} {k t : ℕ}
    (ht : 1 ≤ t) (h : Papers.arxiv_2407_01174.HasRichDistances A k t) :
    k ≤ (richDistances A t).card := by
  obtain ⟨D, hkD, hD⟩ := h
  refine hkD.trans (Finset.card_le_card fun d hd => ?_)
  have hmult : t ≤ Papers.arxiv_2407_01174.distMultiplicity A d := hD d hd
  rw [richDistances, Finset.mem_filter]
  refine ⟨mem_distanceSet_of_distMultiplicity_pos (lt_of_lt_of_le ht hmult), ?_⟩
  rwa [distanceMultiplicity_eq_distMultiplicity]

/-- Verbatim statement of `Erdos756.erdos_756.variants.bhowmick_general` from
`FormalConjectures/ErdosProblems/756.lean` (unlinked `sorry`). -/
theorem erdos_756_variants_bhowmick_general (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset R2, A.card = n ∧
      n / (2 * (m + 1)) ≤ (richDistances A (n + m)).card := by
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨A, hAcard, hrich⟩ := Papers.arxiv_2407_01174.theorem_rich_distance_generalized hm n
  exact ⟨A, hAcard, card_richDistances_ge_of_hasRichDistances (by omega) hrich⟩

/-- Verbatim statement of `Erdos756.erdos_756` from
`FormalConjectures/ErdosProblems/756.lean` (unlinked `sorry`). -/
theorem erdos_756 :
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (maxRichDistances n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  obtain ⟨A, hAcard, hrich⟩ := Papers.arxiv_2407_01174.theorem_rich_distance_of_generalized n
  have hcard_ge : n / 4 ≤ (richDistances A (n + 1)).card :=
    card_richDistances_ge_of_hasRichDistances (by omega) hrich
  have hbdd : BddAbove {(richDistances B (n + 1)).card | (B : Finset R2) (_ : B.card = n)} := by
    refine ⟨n * n, ?_⟩
    rintro _ ⟨B, hBcard, rfl⟩
    have h1 : (richDistances B (n + 1)).card ≤ (distanceSet B).card :=
      Finset.card_filter_le _ _
    have h2 : (distanceSet B).card ≤ B.offDiag.card := by
      unfold distanceSet
      exact Finset.card_image_le
    have h3 : B.offDiag.card ≤ n * n := by
      rw [Finset.offDiag_card, hBcard]
      exact Nat.sub_le _ _
    exact h1.trans (h2.trans h3)
  have hmem :
      (richDistances A (n + 1)).card ∈
        {(richDistances B (n + 1)).card | (B : Finset R2) (_ : B.card = n)} :=
    ⟨A, hAcard, rfl⟩
  have hle_max : n / 4 ≤ maxRichDistances n :=
    hcard_ge.trans (le_csSup hbdd hmem)
  have hnat : n ≤ 8 * maxRichDistances n := by omega
  have hreal : (n : ℝ) ≤ 8 * (maxRichDistances n : ℝ) := by exact_mod_cast hnat
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact hreal

#print axioms erdos_756
#print axioms erdos_756_variants_bhowmick_general

end LeanHarvest.Erdos756Bridge
