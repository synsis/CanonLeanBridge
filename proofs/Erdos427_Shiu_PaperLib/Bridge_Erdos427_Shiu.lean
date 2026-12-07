import PaperLib.NumberTheory.CongruentPrimes.Shiu

/-!
# Bridge: PaperLib (`CongruentPrimes.Shiu`) -> FormalConjectures/ErdosProblems/427

This file reproduces verbatim the definition `ShiuTheorem` and the unlinked `research solved`
theorem statement `Erdos427.erdos_427.variants.shiu` (**Shiu's Theorem, 2000**) from
`FormalConjectures/ErdosProblems/427.lean` (zero open PRs!).

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Erdos427

-- ============================================================================
-- Verbatim definition & theorem from FormalConjectures/ErdosProblems/427.lean
-- ============================================================================

def ShiuTheorem : Prop := ∀ (k a q : ℕ), 1 ≤ k → 1 ≤ q → a.gcd q = 1 →
    { m : ℕ | ∀ p ∈ (Finset.Ico m (m + k)).image (Nat.nth Nat.Prime), p ≡ a [MOD q]}.Infinite

/--
**Shiu's theorem**: for any $k \geq 1$ and $(a, q) = 1$ there exist infinitely many $k$-tuples of consecutive primes
$p_m, \dots, p_{m + k - 1}$ all of which are congruent to $a$ modulo $q$.

[Sh00] Shiu, D. K. L., _Strings of congruent primes_. J. London Math. Soc. (2) (2000), 359-373.
-/
theorem erdos_427.variants.shiu : ShiuTheorem := by
  intro k a q _ hq hcop
  have hfreq := Nat.frequently_nth_prime_add_modEq hq hcop k
  rw [Set.infinite_iff_exists_gt]
  intro N
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨m, hm, hmod⟩ := hfreq (N + 1)
  refine ⟨m, ?_, by omega⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hmi, himk⟩ := Finset.mem_Ico.mp hi
  have hj : i - m < k := by omega
  have heq : m + (i - m) = i := by omega
  rw [← heq]
  exact hmod (i - m) hj

#print axioms erdos_427.variants.shiu

end Erdos427
