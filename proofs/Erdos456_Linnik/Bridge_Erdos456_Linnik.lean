import PaperLib.NumberTheory.ClassFieldHecke.Linnik.Theorem
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Bridge: Linnik's Theorem Bound on the Least Prime `≡ 1 (mod n)` (`Erdos456.erdos_456.variants.linniks_theorem`)

Proves `Erdos456.erdos_456.variants.linniks_theorem` from `FormalConjectures/ErdosProblems/456.lean`:
there exists `L : ℝ` such that `(fun n ↦ (p n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ L)`, where
`p n = sInf { k | k.Prime ∧ k ≡ 1 [MOD n] }`.

Uses the unconditional proof of Linnik's theorem (`Nat.exists_prime_modEq_le_rpow_of_two_le`)
from `PaperLib.NumberTheory.ClassFieldHecke.Linnik.Theorem` (`google-deepmind/formal-papers`
rev `v4.36.0`).
-/

open Nat Filter
open scoped Asymptotics

namespace Erdos456

/--
Let $p_n$ be the smallest prime $\equiv 1\pmod{n}$.
-/
noncomputable def p (n : ℕ) : ℕ :=
  sInf { k | k.Prime ∧ k ≡ 1 [MOD n] }

/--
Linnik's theorem implies that $p_n\leq n^{O(1)}$.
-/
theorem erdos_456.variants.linniks_theorem :
    ∃ L : ℝ, (fun n ↦ (p n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ L) := by
  obtain ⟨L, _, hL⟩ := Nat.exists_prime_modEq_le_rpow_of_two_le
  refine ⟨L, Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  obtain ⟨q, hq, hmod, hle⟩ := hL hn (Nat.coprime_one_left n)
  have hp_le : p n ≤ q := Nat.sInf_le ⟨hq, hmod⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
  exact le_trans (by exact_mod_cast hp_le) hle

end Erdos456

#print axioms Erdos456.erdos_456.variants.linniks_theorem
