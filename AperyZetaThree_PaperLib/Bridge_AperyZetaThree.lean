import PaperLib.NumberTheory.ZetaValue.AperyBeukersIrrationality.AperyZetaThree

/-!
# Bridge: PaperLib (`AperyZetaThree`) -> FormalConjectures/Wikipedia/RiemannZetaValues

This file reproduces verbatim the unlinked `research solved` theorem statement from
`FormalConjectures/Wikipedia/RiemannZetaValues.lean` (zero overlap with open PR `#8397`, which
only touches `infinite_irrational_at_odd`):
- `RiemannZetaValues.irrational_three` (`@[category research solved, AMS 11 33]`, UNLINKED!) —
  **Apéry's Theorem (1979)**: $\zeta(3)$ is irrational.

Depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace RiemannZetaValues

/--
$\zeta(3)$ is irrational.

[Ap79] Apéry, R. (1979). _Irrationalité de ζ(2) et ζ(3)_. Astérisque. 61: 11–13.
-/
theorem irrational_three : ∃ x, Irrational x ∧ riemannZeta 3 = x := by
  refine ⟨∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3,
    PaperLib.NumberTheory.SelbergStieltjesApery.apery_zetaThree_tsum_irrational, ?_⟩
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re), Complex.ofReal_tsum]
  congr 1
  ext n
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  push_cast
  rfl

#print axioms irrational_three

end RiemannZetaValues
