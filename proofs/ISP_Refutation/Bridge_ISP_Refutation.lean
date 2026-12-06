import Statement
import Solution

/-!
# Certified Cross-Repo Bridge: Refutation of FormalConjectures `Invariant_subspace_problem` (Universe 0)

Target statement source (verbatim definitions from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean`, lines 35-50, tagged `@[category research open, AMS 47]`):

  structure ClosedInvariantSubspace [Module ℂ H] (T : H →L[ℂ] H) where
    toSubspace : Submodule ℂ H
    ne_bot : toSubspace ≠ ⊥
    ne_top : toSubspace ≠ ⊤
    is_closed : IsClosed (toSubspace : Set H)
    is_fixed : toSubspace.map T.toLinearMap ≤ toSubspace

  theorem Invariant_subspace_problem [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
      [CompleteSpace H] (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) :
      Nonempty (ClosedInvariantSubspace T)

Source certified proof (`anthropics/formal-math`, SHA `6bb031d7ecd6f25331359cd20e5d4333f389da9b`,
`isp-hilbert-spaces/Solution.lean`):
  `Solution.not_ISP : ¬ Statement.ISP`

Note on environment: checked in Lean `v4.34.1` (Mathlib `d13f23b7...`, Anthropic's pinned environment;
target statement ported verbatim from `v4.33.1`). Recorded strictly as a **certified refutation**
at universe 0 (refuting the universe-polymorphic universal claim by specialization).
-/

namespace LeanHarvest.ISPBridge

/-- Verbatim structure from `FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean`. -/
structure ClosedInvariantSubspace {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (T : H →L[ℂ] H) where
  toSubspace : Submodule ℂ H
  ne_bot : toSubspace ≠ ⊥
  ne_top : toSubspace ≠ ⊤
  is_closed : IsClosed (toSubspace : Set H)
  is_fixed : toSubspace.map T.toLinearMap ≤ toSubspace

/-- Universe-0 specialization of `FormalConjectures.InvariantSubspaceProblem.Invariant_subspace_problem`. -/
def FCISP0 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
    (2 ≤ Module.rank ℂ H) → ∀ (T : H →L[ℂ] H),
    Nonempty (ClosedInvariantSubspace T)

/-- An infinite-dimensional complex vector space has cardinal rank at least 2. -/
lemma two_le_rank_of_not_finiteDimensional (H : Type) [AddCommGroup H] [Module ℂ H]
    (hinf : ¬ FiniteDimensional ℂ H) : (2 : Cardinal) ≤ Module.rank ℂ H := by
  by_contra hlt
  push Not at hlt
  have hfin : Module.rank ℂ H < Cardinal.aleph0 :=
    lt_trans hlt Cardinal.ofNat_lt_aleph0
  exact hinf (Module.rank_lt_aleph0_iff.mp hfin)

/-- Interface transport bridge from FormalConjectures' `FCISP0` to Anthropic's `Statement.ISP`. -/
theorem bridge_FCISP0_to_ISP (hFC : FCISP0) : Statement.ISP := by
  intro H _ _ _ _ hinf T
  have hdim : (2 : Cardinal) ≤ Module.rank ℂ H :=
    two_le_rank_of_not_finiteDimensional H hinf
  obtain ⟨W⟩ := hFC H hdim T
  refine ⟨W.toSubspace, W.is_closed, W.ne_bot, W.ne_top, ?_⟩
  intro x hx
  exact W.is_fixed ⟨x, hx, rfl⟩

/-- Certified refutation of `FCISP0` via `Solution.not_ISP`. -/
theorem refutation_FCISP0 : ¬ FCISP0 :=
  fun hFC => Solution.not_ISP (bridge_FCISP0_to_ISP hFC)

#print axioms refutation_FCISP0

end LeanHarvest.ISPBridge
