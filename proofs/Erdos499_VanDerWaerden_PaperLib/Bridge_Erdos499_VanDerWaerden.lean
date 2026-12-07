import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity

/-!
# Bridge for `FormalConjectures/ErdosProblems/499.lean` (`vanDerWaerden`)

Closes `Erdos499.vanDerWaerden` (**Van der Waerden Permanent Conjecture — Egorychev 1981 /
Falikman 1981**, proved via Gurvits's real-stable polynomial capacity method following
Laurent–Schrijver):
$$\forall n \in \mathbb{N},\; \forall M \in \mathrm{doublyStochastic}(\mathbb{R}, \mathrm{Fin}\ n),\quad
  n^{-n} \cdot n! \le \operatorname{perm}(M)$$
via `Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic` from
`PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity`.
-/

open Nat

namespace BridgeErdos499

namespace Erdos499

/-- The conjecture of van der Waerden (proved by Gyires 1980, Egorychev 1981, Falikman 1981):
the permanent of an $n \times n$ doubly stochastic matrix is at least $n^{-n} n!$. -/
lemma vanDerWaerden (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    n ^ (- n : ℤ) * n ! ≤ M.permanent := by
  have h := Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic hM
  simp only [Fintype.card_fin] at h
  have heq : ((n : ℝ) ^ (- n : ℤ) * (n ! : ℝ)) = (n ! : ℝ) / (n : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
  rwa [heq]

end Erdos499

end BridgeErdos499

#print axioms BridgeErdos499.Erdos499.vanDerWaerden
