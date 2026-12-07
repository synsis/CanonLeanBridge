import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LucasLehmer

/-!
# Verified Proof for `FormalConjectures/Wikipedia/Mersenne.lean` (`rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`)

Proves the verbatim `FormalConjectures` theorem
`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`
(`@[category research solved, AMS 11]`, unlinked `sorry`, 0 conflicting open PRs):

If infinitely many Mersenne numbers $M_n = 2^n - 1$ are squarefree, then infinitely many primes
are non-Wieferich ($p^2 \nmid 2^{p-1} - 1$).

Proof (100% pure Mathlib, zero external dependencies):
1. Every prime divisor $p$ of $M_n = 2^n - 1$ that is a Wieferich prime satisfies $p^2 \mid M_n$:
   let $d = \operatorname{ord}_p(2)$, so $d \mid n$ and $p - 1 = d k$ with $p \nmid k$. Writing
   $2^d = 1 + p m$, binomial lifting modulo $p^2$ gives $(1 + p m)^k \equiv 1 + k p m \pmod{p^2}$;
   since $p^2 \mid 2^{p-1} - 1$ and $p \nmid k$, we get $p \mid m$, hence $p^2 \mid 2^d - 1 \mid 2^n - 1$.
2. Hence every prime factor of any squarefree $M_n$ is non-Wieferich.
3. If the set $S$ of non-Wieferich primes were finite, every squarefree $M_n$ would divide
   $\prod_{p \in S} p$, bounding $n \le M_n \le \prod_{p \in S} p$ and contradicting infinitude.
-/

/-- Verbatim from `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Verbatim from `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Mersenne

private lemma one_add_mul_pow_modEq {p m : ℕ} :
    ∀ k : ℕ, (1 + p * m) ^ k ≡ 1 + k * p * m [MOD p ^ 2]
  | 0 => by simp [Nat.ModEq]
  | k + 1 => by
    have ih := one_add_mul_pow_modEq (p := p) (m := m) k
    have hmul : (1 + p * m) ^ (k + 1) ≡ (1 + k * p * m) * (1 + p * m) [MOD p ^ 2] := by
      rw [pow_succ]
      exact ih.mul_right (1 + p * m)
    refine hmul.trans ?_
    have hexpand : (1 + k * p * m) * (1 + p * m) = (1 + (k + 1) * p * m) + k * m ^ 2 * p ^ 2 := by
      ring
    rw [hexpand]
    exact Nat.modEq_iff_dvd.mpr ⟨-(k * m ^ 2 : ℤ), by push_cast; ring⟩

private lemma pow_sub_one_dvd_pow_sub_one {a d n : ℕ} (hd : d ∣ n) :
    a ^ d - 1 ∣ a ^ n - 1 := by
  obtain ⟨r, rfl⟩ := hd
  rw [pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one (a ^ d) r

private lemma sq_dvd_mersenne_of_isWieferichPrime {n p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ mersenne n) (hw : IsWieferichPrime p) : p ^ 2 ∣ mersenne n := by
  have : Fact p.Prime := ⟨hp⟩
  cases n with
  | zero => simp [mersenne]
  | succ m =>
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have heven : Even (2 ^ (m + 1)) := by
        rw [pow_succ']
        exact even_two_mul _
      obtain ⟨t, ht⟩ := heven
      have hodd : ¬ 2 ∣ mersenne (m + 1) := by
        unfold mersenne
        omega
      exact hodd hdvd
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) h2dvd
      have := hp.two_le
      omega
    have hpow_n : (2 : ZMod p) ^ (m + 1) = 1 := by
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hmod : 2 ^ (m + 1) ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' h1).mpr hdvd |>.symm
      have hz := (ZMod.natCast_eq_natCast_iff (2 ^ (m + 1)) 1 p).mpr hmod
      simpa using hz
    let d : ℕ := orderOf (2 : ZMod p)
    have hd_dvd_n : d ∣ m + 1 := orderOf_dvd_of_pow_eq_one hpow_n
    have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
    have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
    have hd_pos : 0 < d := by
      have hfin : IsOfFinOrder (2 : ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m + 1, by omega, hpow_n⟩
      exact hfin.orderOf_pos
    obtain ⟨k, hk⟩ := hd_dvd_p1
    have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt_p : k < p := by
      have : k ≤ p - 1 := by
        calc k = 1 * k := (one_mul k).symm
          _ ≤ d * k := Nat.mul_le_mul_right k hd_pos
          _ = p - 1 := hk.symm
      omega
    have hp_ndvd_k : ¬ p ∣ k := fun hdk ↦ by
      have := Nat.le_of_dvd hk_pos hdk
      omega
    -- p ∣ 2 ^ d - 1
    have hpow_d : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
    have hmod_d : 2 ^ d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 p).mp (by simpa using hpow_d)
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hp_dvd_d : p ∣ 2 ^ d - 1 := (Nat.modEq_iff_dvd' h1d).mp hmod_d.symm
    obtain ⟨q, hq⟩ := hp_dvd_d
    have h2d_eq : 2 ^ d = 1 + p * q := by omega
    -- Lift to mod p^2
    have hlift : (2 ^ d) ^ k ≡ 1 + k * p * q [MOD p ^ 2] := by
      rw [h2d_eq]
      exact one_add_mul_pow_modEq k
    have h2p1_eq : (2 ^ d) ^ k = 2 ^ (p - 1) := by rw [← pow_mul, ← hk]
    rw [h2p1_eq] at hlift
    have hw_mod : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
      have h1p : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
      exact ((Nat.modEq_iff_dvd' h1p).mpr hw.sq_dvd_pow_sub_one).symm
    have hcongr : 1 + k * p * q ≡ 1 [MOD p ^ 2] := hlift.symm.trans hw_mod
    have hp2_dvd : p ^ 2 ∣ k * p * q := by
      have hsub := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + k * p * q)).mp hcongr.symm
      simpa using hsub
    have hp_dvd_kq : p ∣ k * q := by
      obtain ⟨t, ht⟩ := hp2_dvd
      refine ⟨t, ?_⟩
      have hp_pos : 0 < p := hp.pos
      have hmul : p * (k * q) = p * (p * t) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
    have hp_dvd_q : p ∣ q := (hp.dvd_mul.mp hp_dvd_kq).resolve_left hp_ndvd_k
    have hp2_dvd_d : p ^ 2 ∣ 2 ^ d - 1 := by
      obtain ⟨r, rfl⟩ := hp_dvd_q
      refine ⟨r, ?_⟩
      rw [hq]; ring
    exact dvd_trans hp2_dvd_d (pow_sub_one_dvd_pow_sub_one hd_dvd_n)

/-- Verbatim statement of `Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`
from `FormalConjectures/Wikipedia/Mersenne.lean` (unlinked `sorry`). -/
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  intro hinf
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S : Finset ℕ := hfin.toFinset
  let M : ℕ := ∏ p ∈ S, p
  have hsub : {n : ℕ | Squarefree (mersenne n)} ⊆ {n : ℕ | n ≤ M} := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    have hne0 : mersenne n ≠ 0 := hn.ne_zero
    have hpf_sub : (mersenne n).primeFactors ⊆ S := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Set.Finite.mem_toFinset]
      refine ⟨hp.1, fun hw ↦ ?_⟩
      have hsq : p ^ 2 ∣ mersenne n := sq_dvd_mersenne_of_isWieferichPrime hp.1 hp.2.1 hw
      have hunit : IsUnit p := hn p (by simpa [sq] using hsq)
      exact hp.1.ne_one (Nat.isUnit_iff.mp hunit)
    have hprod_eq : ∏ p ∈ (mersenne n).primeFactors, p = mersenne n :=
      Nat.prod_primeFactors_of_squarefree hn
    have hM_pos : 0 < M := by
      refine Finset.prod_pos fun p hp ↦ ?_
      rw [Set.Finite.mem_toFinset] at hp
      exact hp.1.pos
    have hdvd_M : mersenne n ∣ M := by
      rw [← hprod_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
    have hle_M : mersenne n ≤ M := Nat.le_of_dvd hM_pos hdvd_M
    have hn_le : n ≤ mersenne n := by
      cases n with
      | zero => omega
      | succ k =>
        unfold mersenne
        have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
        omega
    exact hn_le.trans hle_M
  exact hinf ((Set.finite_le_nat M).subset hsub)

end Mersenne

#print axioms Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne
