import Mathlib
import OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound

/-!
# Bridge Proof: `OAI.Erdos970.Erdos970Final.erdos_970_quadratic` →
  `Erdos687.erdos_687.variants.iwaniec` AND `Green46.green_46.variants.upper`

Targets (both 100% unlinked `research solved` `sorry`, zero conflicting open PRs):
1. `FormalConjectures/ErdosProblems/687.lean#L198-L200` (`Erdos687.erdos_687.variants.iwaniec`)
2. `FormalConjectures/GreensOpenProblems/46.lean#L97-L99` (`Green46.green_46.variants.upper`)

Upstream: `OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound::OAI.Erdos970.Erdos970Final.erdos_970_quadratic`
(`∃ C > 0, ∀ k > 0, ∃ m, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * k^2`).

Bridge proof:
For any `x ≥ 2`, let `P = (Finset.range (x + 1)).filter Nat.Prime` and `n = ∏ p ∈ P, p`.
Then `0 < n` and `n.primeFactors.card = P.card ≤ x` (since `0, 1 ∉ P`).
From `erdos_970_quadratic` at `k = x`, obtain `m` with `IsJacobsthalBound x m` and
`(m : ℝ) ≤ C * x^2`. For any `y` satisfying `Green46.IsCoveredByResidues x y` (with residues `a`),
the Chinese remainder theorem (`Nat.chineseRemainderOfFinset`) yields `z : ℕ` with
`z ≡ a p [MOD p]` for all `p ∈ P`. Applying `IsJacobsthalBound x m` to `n` and `(1 : ℤ) - z`
produces `i < m` such that `(1 - z + i).natAbs.Coprime n`, so `1 + i` lies in no residue class
`a p (mod p)` for `p ∈ P`, forcing `y < m`. Hence `Y x ≤ m` and `(Y x : ℝ) ≤ C * x^2`.
-/

open Filter
open scoped Asymptotics

/-- Verbatim notation from `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`. -/
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

namespace Green46

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/46.lean`. -/
def IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/46.lean`. -/
noncomputable def maxY (x : ℕ) : ℝ :=
  ((sSup { y | IsCoveredByResidues x y } : ℕ) : ℝ)

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/46.lean`. -/
noncomputable def bestUpper (x : ℕ) : ℝ := (x : ℝ) ^ 2

end Green46

namespace Erdos687

/-- Verbatim definition from `FormalConjectures/ErdosProblems/687.lean`. -/
noncomputable def Y (x : ℕ) : ℕ :=
  sSup {y : ℕ | Green46.IsCoveredByResidues x y}

private lemma Y_le_of_isJacobsthalBound {x m : ℕ} (hx : 2 ≤ x)
    (hm : OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound x m) :
    Y x ≤ m := by
  refine csSup_le ⟨0, ⟨fun _ => 0, by simp⟩⟩ ?_
  rintro y ⟨a, ha⟩
  let P : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime
  let n : ℕ := ∏ p ∈ P, p
  have hn_pos : 0 < n := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP_sub : P ⊆ Finset.Icc 2 x := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hlt : p < x + 1 := Finset.mem_range.mp hp'.1
    have h2 : 2 ≤ p := hp'.2.two_le
    exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
  have hP_card : P.card ≤ x := by
    have h1 := Finset.card_le_card hP_sub
    rw [Nat.card_Icc] at h1
    omega
  have hpf_sub : n.primeFactors ⊆ P := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ ∏ p ∈ P, p := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hpP, hqp⟩ := hq_prime.prime.exists_mem_finset_dvd hq_dvd
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
    rwa [hqeq]
  have hpf_card : n.primeFactors.card ≤ x := le_trans (Finset.card_le_card hpf_sub) hP_card
  -- Apply Chinese remainder theorem on P to find z ≡ a p [MOD p] for all p ∈ P.
  have hne0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  let z : ℕ := (Nat.chineseRemainderOfFinset a id P hne0 hcop).1
  have hz : ∀ p ∈ P, z ≡ a p [MOD p] := (Nat.chineseRemainderOfFinset a id P hne0 hcop).2
  -- Apply `IsJacobsthalBound` to `n` and `1 - z`.
  obtain ⟨i, hi_lt, hicop⟩ := hm n hn_pos hpf_card ((1 : ℤ) - (z : ℤ))
  by_contra hy_gt
  push Not at hy_gt
  have hmem : 1 + i ∈ Finset.Icc 1 y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨p, hpx, hp_prime, hmod⟩ := ha (1 + i) hmem
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
  have hp_dvd_n : p ∣ n := Finset.dvd_prod_of_mem id hpP
  have hcongr_nat : 1 + i ≡ z [MOD p] := hmod.trans (hz p hpP).symm
  have hcongr_int : ((1 + i : ℕ) : ℤ) ≡ (z : ℤ) [ZMOD (p : ℤ)] :=
    Int.natCast_modEq_iff.mpr hcongr_nat
  have hp_dvd_sub : (p : ℤ) ∣ ((1 : ℤ) - (z : ℤ) + (i : ℤ)) := by
    have hsub : (p : ℤ) ∣ ((1 + i : ℕ) : ℤ) - (z : ℤ) :=
      (Int.modEq_iff_dvd.mp hcongr_int.symm)
    have heq : ((1 + i : ℕ) : ℤ) - (z : ℤ) = (1 : ℤ) - (z : ℤ) + (i : ℤ) := by
      push_cast; ring
    rwa [heq] at hsub
  have hp_dvd_abs : p ∣ ((1 : ℤ) - (z : ℤ) + (i : ℤ)).natAbs :=
    Int.natCast_dvd.mp hp_dvd_sub
  have hp_dvd_one : p ∣ 1 := Nat.dvd_gcd hp_dvd_abs hp_dvd_n |>.trans (by rw [hicop.gcd_eq_one])
  exact hp_prime.not_dvd_one hp_dvd_one

/--
Iwaniec's upper bound for Jacobsthal's function [Iw78] gives $Y(x) \ll x^2$.
Target: `FormalConjectures/ErdosProblems/687.lean#L198-L200`.
-/
theorem erdos_687.variants.iwaniec :
    (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ) ^ 2) := by
  obtain ⟨C, hCpos, hquad⟩ := OAI.Erdos970.Erdos970Final.erdos_970_quadratic
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with x hx
  obtain ⟨m, hm_bound, hm_le⟩ := hquad x (by omega)
  have hYle : Y x ≤ m := Y_le_of_isJacobsthalBound hx hm_bound
  have hYreal : (Y x : ℝ) ≤ C * (x : ℝ) ^ 2 := le_trans (Nat.cast_le.mpr hYle) hm_le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hYreal

end Erdos687

namespace Green46

/--
Best known upper bound: $y \ll x^2$ [Iw78].
Target: `FormalConjectures/GreensOpenProblems/46.lean#L97-L99`.
-/
theorem green_46.variants.upper :
    maxY ≪ bestUpper :=
  Erdos687.erdos_687.variants.iwaniec

end Green46

#print axioms Erdos687.erdos_687.variants.iwaniec
#print axioms Green46.green_46.variants.upper
