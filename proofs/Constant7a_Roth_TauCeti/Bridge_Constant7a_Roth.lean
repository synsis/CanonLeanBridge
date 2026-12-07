import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Bridge: TauCeti (`Roth.Theorem`) -> FormalConjectures/OptimizationConstants/7a

This file reproduces verbatim the definition `Constant7a.irrationalityExponent` and the
unlinked theorem statements from `FormalConjectures/OptimizationConstants/7a.lean` (zero overlap
with open PRs `#9442` and `#7758`, which only touch `c7a_le_42`..`c7a_eq_two` below line 118):
1. `Constant7a.irrationalityExponent_of_algebraic` (`@[category research solved, AMS 11]`,
   UNLINKED!) — **Roth's Theorem (1955 Fields Medal)**: every algebraic real number has
   irrationality exponent at most `2`.
2. `Constant7a.two_le_irrationalityExponent` (`@[category textbook, AMS 11]`, UNLINKED!) —
   **Dirichlet's Approximation Theorem (1842)**: every irrational real number has irrationality
   exponent at least `2`.

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Constant7a

open Real ENNReal Set NNReal

-- ============================================================================
-- Verbatim definition from FormalConjectures/OptimizationConstants/7a.lean
-- ============================================================================

/-- The irrationality exponent of a real number. -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup ((↑) '' {p : ℝ≥0 | LiouvilleWith p x})

-- ============================================================================
-- Bridge lemma: FormalConjectures `irrationalityExponent` = `TauCeti.irrationalityExponent`
-- ============================================================================

private lemma irrationalityExponent_eq_tauCeti (x : ℝ) :
    irrationalityExponent x = TauCeti.irrationalityExponent x := by
  apply le_antisymm
  · rw [irrationalityExponent, sSup_le_iff]
    rintro _ ⟨p, hp, rfl⟩
    simpa [ENNReal.ofReal_coe_nnreal] using
      TauCeti.le_irrationalityExponent_of_liouvilleWith (p := (p : ℝ)) hp
  · rw [TauCeti.irrationalityExponent_le_iff]
    intro p hp
    by_cases hp0 : 0 ≤ p
    · lift p to ℝ≥0 using hp0
      rw [ENNReal.ofReal_coe_nnreal]
      exact le_sSup ⟨p, hp, rfl⟩
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hp0)]
      exact zero_le

-- ============================================================================
-- Target theorems (verbatim signatures from FormalConjectures/OptimizationConstants/7a.lean)
-- ============================================================================

/-- Every irrational real number has irrationality exponent at least two by Dirichlet's
approximation theorem [D1842]. -/
theorem two_le_irrationalityExponent {x : ℝ} (hx : Irrational x) :
    2 ≤ irrationalityExponent x := by
  rw [irrationalityExponent_eq_tauCeti]
  exact (TauCeti.two_le_irrationalityExponent_iff x).2 hx

/-- Every algebraic real number has irrationality exponent at most two. For irrational algebraic
numbers, this is Roth's theorem [R1955]. -/
theorem irrationalityExponent_of_algebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    irrationalityExponent x ≤ 2 := by
  rw [irrationalityExponent_eq_tauCeti]
  exact hx.irrationalityExponent_le_two

#print axioms two_le_irrationalityExponent
#print axioms irrationalityExponent_of_algebraic

end Constant7a
