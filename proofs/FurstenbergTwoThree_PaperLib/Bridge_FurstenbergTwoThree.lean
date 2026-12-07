import PaperLib.Dynamics.Torus.Furstenberg

/-!
# Bridge: PaperLib (`Dynamics.Torus.Furstenberg`) -> FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6

This file reproduces verbatim the unlinked `research solved` theorem statement from
`FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean` (0 open PRs on GitHub!):
- `Bugeaud06.furstenberg_two_three` (`@[category research solved, AMS 11]`, UNLINKED!) —
  **Furstenberg's $\times 2, \times 3$ Theorem (1967)**: for every irrational $\xi \in \mathbb{R}$,
  the set $\{ \xi \cdot 2^m 3^n \bmod 1 : m, n \ge 1 \}$ is dense in $\mathbb{R}/\mathbb{Z}$.

Depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Bugeaud06

private def twoThreePosSemigroup : Subsemigroup ℕ+ where
  carrier := {s : ℕ+ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (s : ℕ) = 2 ^ m * 3 ^ n}
  mul_mem' := by
    rintro a b ⟨m₁, n₁, hm₁, hn₁, ha⟩ ⟨m₂, n₂, hm₂, hn₂, hb⟩
    refine ⟨m₁ + m₂, n₁ + n₂, by omega, by omega, ?_⟩
    rw [PNat.mul_coe, ha, hb, pow_add, pow_add]
    ring

private lemma isNonLacunary_twoThreePosSemigroup : twoThreePosSemigroup.IsNonLacunary := by
  refine ⟨⟨12, by decide⟩, ⟨2, 1, by decide, by decide, by norm_num⟩,
    ⟨18, by decide⟩, ⟨1, 2, by decide, by decide, by norm_num⟩, ?_⟩
  refine ⟨by decide, by decide, fun a b hab => ?_⟩
  have h12 : (12 : ℕ) ^ a = 2 ^ (2 * a) * 3 ^ a := by
    calc (12 : ℕ) ^ a = (2 ^ 2 * 3) ^ a := by norm_num
      _ = (2 ^ 2) ^ a * 3 ^ a := mul_pow _ _ _
      _ = 2 ^ (2 * a) * 3 ^ a := by rw [← pow_mul]
  have h18 : (18 : ℕ) ^ b = 2 ^ b * 3 ^ (2 * b) := by
    calc (18 : ℕ) ^ b = (2 * 3 ^ 2) ^ b := by norm_num
      _ = 2 ^ b * (3 ^ 2) ^ b := mul_pow _ _ _
      _ = 2 ^ b * 3 ^ (2 * b) := by rw [← pow_mul]
  have hfac : 2 ^ (2 * a) * 3 ^ a = 2 ^ b * 3 ^ (2 * b) := by
    simpa [h12, h18] using hab
  have hpow2 : ∀ k : ℕ, 2 ^ k ≠ 0 := fun k => pow_ne_zero k (by decide)
  have hpow3 : ∀ k : ℕ, 3 ^ k ≠ 0 := fun k => pow_ne_zero k (by decide)
  have hv2 := congrArg (fun k : ℕ => k.factorization 2) hfac
  have hv3 := congrArg (fun k : ℕ => k.factorization 3) hfac
  rw [Nat.factorization_mul (hpow2 _) (hpow3 _), Nat.factorization_mul (hpow2 _) (hpow3 _),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three] at hv2 hv3
  simp at hv2 hv3
  omega

/-- **Furstenberg's theorem** [Fur67] (the $\times 2, \times 3$ case). For every irrational
number $\xi$, the two-parameter family $(\{\xi \, 2^m 3^n\})_{m, n \ge 1}$ is dense modulo
one. -/
theorem furstenberg_two_three (ξ : ℝ) (hξ : Irrational ξ) :
    Dense {x : AddCircle (1 : ℝ) |
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = ↑(ξ * (2 ^ m * 3 ^ n : ℕ))} := by
  have hd := UnitAddCircle.dense_mul_of_isNonLacunary_of_irrational
    isNonLacunary_twoThreePosSemigroup hξ
  convert hd using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    refine ⟨⟨2 ^ m * 3 ^ n, by positivity⟩, ⟨m, n, hm, hn, rfl⟩, ?_⟩
    congr 1
    simp [mul_comm]
  · rintro ⟨s, ⟨m, n, hm, hn, hs⟩, rfl⟩
    refine ⟨m, n, hm, hn, ?_⟩
    rw [hs]
    congr 1
    simp [mul_comm]

#print axioms furstenberg_two_three

end Bugeaud06
