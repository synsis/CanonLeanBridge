import Mathlib

open Finset Nat Filter Topology

namespace Erdos889

/--
$v(n,k)$ counts the prime factors of $n+k$ which do not divide $n+i$
for all $0 \le i < k$.
-/
def v (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ∣ n + i)).card

/--
$v_0(n)$ is the supremum of $v(n,k)$ for all $k \ge 0$.
-/
noncomputable def v₀ (n : ℕ) : ℕ∞ :=
  ⨆ k, (v n k : ℕ∞)

/--
$v_l(n)$ is the supremum of $v(n,k)$ for all $k \ge l$
-/
noncomputable def v_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (v n k : ℕ∞)

/--
$V(n,k)$ is the number of primes $p$ such that
$p^\alpha$ exactly divides $n+k$ and
for all $0 \le i < k$, $p^\alpha$ does not divide $n+i$,
where $\alpha$ is the multiplicity of $p$ in the factorization of $n+k$.
-/
def V (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ^ ((n + k).factorization p) ∣ n + i)).card

/--
$V_l(n)$ is the supremum of $V(n,k)$ for all $k \ge l$
-/
noncomputable def V_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (V n k : ℕ∞)

section Erdos889V0Gt1Proof

private lemma one_lt_v0_of_two_le {n k : ℕ} (h : 2 ≤ v n k) : 1 < v₀ n := by
  have h1 : (2 : ℕ∞) ≤ (v n k : ℕ∞) := by exact_mod_cast h
  have h2 : (v n k : ℕ∞) ≤ v₀ n := le_iSup (fun k => (v n k : ℕ∞)) k
  exact lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) (h1.trans h2)

private lemma prime_pow_of_primeFactors_card_le_one {n : ℕ} (hn : 2 ≤ n)
    (hcard : n.primeFactors.card ≤ 1) : ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ n = p ^ a := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp_mem⟩ := hne
  have hcard1 : n.primeFactors.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨p, hp_mem⟩)
  have hpf_eq : n.primeFactors = {p} := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
    have hpq : p = q := by simpa [hq] using hp_mem
    rwa [hpq]
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hprod : n.factorization.prod (· ^ ·) = n := Nat.prod_factorization_pow_eq_self (by omega)
  rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
  have ha : 1 ≤ n.factorization p := by
    have : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
  exact ⟨p, n.factorization p, hp, ha, hprod.symm⟩

private lemma three_pow_mod_16_eq_one_iff (c : ℕ) : 3 ^ c % 16 = 1 ↔ 4 ∣ c := by
  have hmod : ∀ r : ℕ, 3 ^ (4 * r) % 16 = 1 := by
    intro r
    rw [pow_mul]
    have : (3 ^ 4 : ℕ) % 16 = 1 := by decide
    rw [Nat.pow_mod, this, one_pow]
    norm_num
  constructor
  · intro h
    have hrem : c % 4 < 4 := Nat.mod_lt c (by norm_num)
    have hpow : 3 ^ c % 16 = 3 ^ (c % 4) % 16 := by
      have hc : c = 4 * (c / 4) + c % 4 := (Nat.div_add_mod c 4).symm
      conv_lhs => rw [hc, pow_add, Nat.mul_mod, hmod, one_mul, Nat.mod_mod]
    rw [hpow] at h
    interval_cases hrem' : c % 4
    · exact Nat.dvd_of_mod_eq_zero hrem'
    · exfalso; norm_num at h
    · exfalso; norm_num at h
    · exfalso; norm_num at h
  · rintro ⟨r, rfl⟩
    exact hmod r

private lemma two_le_primeFactors_two_pow_add_one {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m) :
    2 ≤ (2 ^ m + 1).primeFactors.card := by
  by_contra hlt
  push Not at hlt
  have hcard : (2 ^ m + 1).primeFactors.card ≤ 1 := by omega
  have hge2 : 2 ≤ 2 ^ m + 1 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    omega
  obtain ⟨p, c, hp, hc, heq⟩ := prime_pow_of_primeFactors_card_le_one hge2 hcard
  -- 3 divides 2^m + 1 because m is odd
  have h3dvd : 3 ∣ 2 ^ m + 1 := by
    rcases hodd with ⟨r, rfl⟩
    have hmod : (2 ^ (2 * r + 1) + 1) % 3 = 0 := by
      rw [pow_succ, pow_mul]
      have h4 : (2 ^ 2 : ℕ) % 3 = 1 := by decide
      rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
      norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  rw [heq] at h3dvd
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3dvd)).symm
  subst hp3
  -- 16 divides 2^m = 3^c - 1, so 3^c % 16 = 1, hence 4 ∣ c
  have h16dvd : 16 ∣ 2 ^ m := by
    have : 2 ^ 4 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hmod16 : 3 ^ c % 16 = 1 := by
    have h1 : 3 ^ c = 2 ^ m + 1 := heq.symm
    rw [h1, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h16dvd]
  have h4c : 4 ∣ c := (three_pow_mod_16_eq_one_iff c).mp hmod16
  -- Therefore 5 ∣ 3^4 - 1 ∣ 3^c - 1 = 2^m, impossible!
  rcases h4c with ⟨r, rfl⟩
  have hmod5 : 3 ^ (4 * r) % 5 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    have : (3 ^ 4 : ℕ) % 5 = 1 := by decide
    rw [this, one_pow]
    norm_num
  have h5dvd : 5 ∣ 2 ^ m := by
    have h1 : 2 ^ m + 1 = 3 ^ (4 * r) := heq
    have h2 : (2 ^ m + 1) % 5 = 1 := by rw [h1]; exact hmod5
    have h3 : (2 ^ m) % 5 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h3
  have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5dvd
  omega

private lemma prime_dvd_two_pow_eq_two {p m : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 ^ m) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)

end Erdos889V0Gt1Proof

/--
$v_0(n) > 1$ for all $n$ except $n$ = 0, 1, 2, 3, 4, 7, 8, 16

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
theorem erdos_889.variants.v0_gt_1 :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases hn with ⟨hn0, hn1, hn2, hn3, hn4, hn7, hn8, hn16⟩
  -- Case 1: ω(n) ≥ 2 -> k = 0 works
  by_cases hωn : 2 ≤ n.primeFactors.card
  · apply one_lt_v0_of_two_le (k := 0)
    simpa [v] using hωn
  -- Case 2: ω(n + 1) ≥ 2 -> k = 1 works (since gcd(n, n + 1) = 1)
  by_cases hωn1 : 2 ≤ (n + 1).primeFactors.card
  · apply one_lt_v0_of_two_le (k := 1)
    unfold v
    have hfilt : (n + 1).primeFactors.filter (fun p => ∀ i ∈ range 1, ¬ p ∣ n + i) =
        (n + 1).primeFactors := by
      rw [Finset.filter_eq_self]
      intro p hp i hi
      simp only [Finset.mem_range] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      intro hdvd
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_n1 : p ∣ n + 1 := Nat.dvd_of_mem_primeFactors hp
      have hp_1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hp_n1
      exact hp_prime.not_dvd_one hp_1
    rw [hfilt]
    exact hωn1
  -- Otherwise both n and n + 1 are prime powers
  obtain ⟨p, a, hp, ha, hpa⟩ := prime_pow_of_primeFactors_card_le_one (n := n) (by omega) (by omega)
  obtain ⟨q, b, hq, hb, hqb⟩ := prime_pow_of_primeFactors_card_le_one (n := n + 1) (by omega) (by omega)
  -- One of n, n + 1 is even, so p = 2 or q = 2
  have h2pq : p = 2 ∨ q = 2 := by
    by_cases hev : 2 ∣ n
    · left
      rw [hpa] at hev
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hev)).symm
    · right
      have hev1 : 2 ∣ n + 1 := by omega
      rw [hqb] at hev1
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow hev1)).symm
  rcases h2pq with rfl | rfl
  · -- Subcase n = 2 ^ a, with a ≥ 5 since n ∉ {1, 2, 4, 8, 16}
    have ha5 : 5 ≤ a := by
      by_contra hlt
      push Not at hlt
      interval_cases a <;> norm_num at hpa <;> omega
    by_cases ha_odd : Odd a
    · -- Then ω(n + 1) = ω(2^a + 1) ≥ 2, contradicting hωn1
      exfalso
      apply hωn1
      rw [hpa]
      exact two_le_primeFactors_two_pow_add_one ha_odd ha5
    · -- a is even and ≥ 6, so a - 1 is odd and ≥ 5; take k = 2!
      have ha1_odd : Odd (a - 1) := by
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ha_odd
        exact ⟨r - 1, by omega⟩
      have ha1_ge5 : 5 ≤ a - 1 := by
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ha_odd
        omega
      have hpf_ge2 := two_le_primeFactors_two_pow_add_one ha1_odd ha1_ge5
      apply one_lt_v0_of_two_le (k := 2)
      unfold v
      have hsub : (2 ^ (a - 1) + 1).primeFactors ⊆
          (n + 2).primeFactors.filter (fun r => ∀ i ∈ range 2, ¬ r ∣ n + i) := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ 2 ^ (a - 1) + 1 := Nat.dvd_of_mem_primeFactors hr
        have hr_ne2 : r ≠ 2 := by
          intro h2
          subst h2
          have h2pow : 2 ∣ 2 ^ (a - 1) := dvd_pow_self 2 (by omega)
          have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hr_dvd
          omega
        have hn2_eq : n + 2 = 2 * (2 ^ (a - 1) + 1) := by
          have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          omega
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_prime, ?_, by omega⟩, ?_⟩
        · rw [hn2_eq]
          exact dvd_mul_of_dvd_right hr_dvd 2
        · intro i hi hdvd
          simp only [Finset.mem_range] at hi
          interval_cases i
          · rw [add_zero, hpa] at hdvd
            exact hr_ne2 (prime_dvd_two_pow_eq_two hr_prime hdvd)
          · have h2dvd : r ∣ n + 2 := by rw [hn2_eq]; exact dvd_mul_of_dvd_right hr_dvd 2
            have h1dvd : r ∣ 1 := by
              have : n + 2 = (n + 1) + 1 := by omega
              rw [this] at h2dvd
              exact (Nat.dvd_add_right hdvd).mp h2dvd
            exact hr_prime.not_dvd_one h1dvd
      exact hpf_ge2.trans (Finset.card_le_card hsub)
  · -- Subcase n + 1 = 2 ^ b, with b ≥ 4 since n ∉ {0, 1, 3, 7}
    have hb4 : 4 ≤ b := by
      by_contra hlt
      push Not at hlt
      interval_cases b <;> norm_num at hqb <;> omega
    by_cases hb_odd : Odd b
    · -- b is odd and ≥ 5; take k = 2 (n + 2 = 2 ^ b + 1)!
      have hb5 : 5 ≤ b := by rcases hb_odd with ⟨r, hr⟩; omega
      have hpf_ge2 := two_le_primeFactors_two_pow_add_one hb_odd hb5
      apply one_lt_v0_of_two_le (k := 2)
      unfold v
      have hn2_eq : n + 2 = 2 ^ b + 1 := by omega
      have hsub : (2 ^ b + 1).primeFactors ⊆
          (n + 2).primeFactors.filter (fun r => ∀ i ∈ range 2, ¬ r ∣ n + i) := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ 2 ^ b + 1 := Nat.dvd_of_mem_primeFactors hr
        have hr_ne2 : r ≠ 2 := by
          intro h2
          subst h2
          have h2pow : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
          have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hr_dvd
          omega
        refine Finset.mem_filter.mpr ⟨by rwa [hn2_eq], ?_⟩
        intro i hi hdvd
        simp only [Finset.mem_range] at hi
        interval_cases i
        · rw [add_zero] at hdvd
          have h2dvd : r ∣ 2 := by
            have : 2 ^ b + 1 = n + 2 := hn2_eq.symm
            rw [this] at hr_dvd
            exact (Nat.dvd_add_right hdvd).mp hr_dvd
          have := (Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp h2dvd
          exact hr_ne2 this
        · rw [hqb] at hdvd
          exact hr_ne2 (prime_dvd_two_pow_eq_two hr_prime hdvd)
      exact hpf_ge2.trans (Finset.card_le_card hsub)
    · -- b is even and ≥ 4: n = 2^b - 1 = (2^(b/2) - 1) * (2^(b/2) + 1) has ≥ 2 prime factors!
      exfalso
      apply hωn
      obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hb_odd
      have hr2 : 2 ≤ r := by omega
      have hpow_ge4 : 4 ≤ 2 ^ r := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
      have hfac_n : n = (2 ^ r - 1) * (2 ^ r + 1) := by
        have h2b : 2 ^ b = 2 ^ r * 2 ^ r := by rw [hr, ← pow_add]
        zify [show 1 ≤ 2 ^ r by omega]
        have hqbZ : (n : ℤ) + 1 = (2 ^ r : ℤ) * (2 ^ r : ℤ) := by exact_mod_cast (hqb.trans h2b)
        linarith
      have hne1 : 2 ^ r - 1 ≠ 1 := by omega
      have hne2 : 2 ^ r + 1 ≠ 1 := by omega
      obtain ⟨p1, hp1_prime, hp1_dvd⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨p2, hp2_prime, hp2_dvd⟩ := Nat.exists_prime_and_dvd hne2
      have hp1_ne_p2 : p1 ≠ p2 := by
        intro heq
        subst heq
        have hdvd2 : p1 ∣ 2 := by
          have : 2 ^ r + 1 = (2 ^ r - 1) + 2 := by omega
          rw [this] at hp2_dvd
          exact (Nat.dvd_add_right hp1_dvd).mp hp2_dvd
        have hp1_2 : p1 = 2 := (Nat.prime_dvd_prime_iff_eq hp1_prime Nat.prime_two).mp hdvd2
        subst hp1_2
        have h2pow : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
        have h21 : 2 ∣ 1 := by
          have : 2 ^ r = (2 ^ r - 1) + 1 := by omega
          rw [this] at h2pow
          exact (Nat.dvd_add_right hp1_dvd).mp h2pow
        omega
      have hsub : ({p1, p2} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_primeFactors.mpr ⟨hp1_prime, hfac_n ▸ dvd_mul_of_dvd_left hp1_dvd _, hn0⟩
        · exact Nat.mem_primeFactors.mpr ⟨hp2_prime, hfac_n ▸ dvd_mul_of_dvd_right hp2_dvd _, hn0⟩
      have hcard2 : ({p1, p2} : Finset ℕ).card = 2 := Finset.card_pair hp1_ne_p2
      exact hcard2 ▸ Finset.card_le_card hsub

end Erdos889

#print axioms Erdos889.erdos_889.variants.v0_gt_1
