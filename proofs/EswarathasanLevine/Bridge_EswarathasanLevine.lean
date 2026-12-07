import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Verified Proof for `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`

Proves the verbatim `FormalConjectures` theorem
`EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`
(`@[category research solved, AMS 11]`, unlinked `sorry`):

For every prime $p \ge 5$, $\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$, where $J_p$ is the set of
indices $n \ge 1$ such that $p \mid (H_n).\text{num}$.

Proof (pure Mathlib, zero external dependencies):
1. Pair $k$ and $p - k$ in $2 H_{p - 1} = p \sum_{k=1}^{p-1} \frac{1}{k(p - k)}$. Over `ZMod p`
   ($p \ge 5$, so $2^2 - 1 = 3 \ne 0$ in `ZMod p`), $\sum_{x \ne 0} x^2 = 0$, hence
   $\sum_{k=1}^{p-1} \frac{1}{k(p - k)}$ lies in $p \mathbb{Z}_{(p)}$, giving
   $H_{p-1} \in p^2 \mathbb{Z}_{(p)}$ (Wolstenholme's theorem).
2. For each $m \in \{0, \dots, p - 1\}$, the block $B_m = \sum_{r=1}^{p-1} \frac{1}{mp + r}$ has
   denominators coprime to $p$ and reduces modulo $p$ to $\sum_{x \in (\mathbb{Z}/p\mathbb{Z})^\times} x = 0$,
   so $B_m \in p \mathbb{Z}_{(p)}$.
3. Decompose $H_{p^2 - 1} = \frac{1}{p} H_{p - 1} + \sum_{m=0}^{p-1} B_m$ and
   $H_{p^2 - p} = H_{p^2 - 1} - B_{p - 1}$; each term lies in $p \mathbb{Z}_{(p)}$, hence $p$
   divides the reduced numerators of $H_{p - 1}$, $H_{p^2 - p}$, and $H_{p^2 - 1}$.
-/

namespace EswarathasanLevineConjecture

/-- Verbatim from `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

private lemma zmod_natCast_ne_zero_of_lt {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    ((k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma zmod_sum_units_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ x ∈ (Finset.Icc 1 (p - 1)), ((x : ZMod p)⁻¹) = 0 := by
  have hcast : ∀ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ≠ 0 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
  have hsum_eq :
      ∑ x ∈ Finset.Icc 1 (p - 1), ((x : ZMod p)⁻¹) =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y := by
    refine Finset.sum_nbij (fun x ↦ (x : ZMod p)⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact inv_ne_zero (hcast x hx)
    · intro x hx y hy hxy
      have hxy' : (x : ZMod p) = (y : ZMod p) := inv_injective hxy
      simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
      have h1 : x % p = x := Nat.mod_eq_of_lt (by omega)
      have h2 : y % p = y := Nat.mod_eq_of_lt (by omega)
      have := congrArg ZMod.val hxy'
      simp only [ZMod.val_natCast, h1, h2] at this
      exact this
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      have hy0 : y⁻¹ ≠ 0 := inv_ne_zero hy
      refine ⟨y⁻¹.val, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        have hlt : y⁻¹.val < p := ZMod.val_lt y⁻¹
        have hpos : 0 < y⁻¹.val := by
          by_contra h0
          have hv0 : y⁻¹.val = 0 := by omega
          exact hy0 ((ZMod.val_eq_zero y⁻¹).mp hv0)
        omega
      · dsimp only
        rw [ZMod.natCast_zmod_val, inv_inv]
  rw [hsum_eq]
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)
  have h2_sub_ne0 : (2 : ZMod p) - 1 ≠ 0 := by
    have h1 : (2 : ZMod p) - 1 = 1 := by ring
    rw [h1]
    exact one_ne_zero
  have hmul : (2 : ZMod p) * ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun y ↦ (2 : ZMod p) * y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
      exact mul_ne_zero h2_ne0 hy
    · intro x _ y _ hxy
      exact mul_left_cancel₀ h2_ne0 hxy
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      refine ⟨(2 : ZMod p)⁻¹ * y, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact mul_ne_zero (inv_ne_zero h2_ne0) hy
      · dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul]
  have hdiff : ((2 : ZMod p) - 1) * ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hdiff).resolve_left h2_sub_ne0

private lemma zmod_sum_sq_units_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x ∈ (Finset.Icc 1 (p - 1)), ((x : ZMod p)⁻¹ ^ 2) = 0 := by
  have hcast : ∀ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ≠ 0 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
  have hsum_eq :
      ∑ x ∈ Finset.Icc 1 (p - 1), ((x : ZMod p)⁻¹ ^ 2) =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y ^ 2 := by
    refine Finset.sum_nbij (fun x ↦ (x : ZMod p)⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact inv_ne_zero (hcast x hx)
    · intro x hx y hy hxy
      have hxy' : (x : ZMod p) = (y : ZMod p) := inv_injective hxy
      simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
      have h1 : x % p = x := Nat.mod_eq_of_lt (by omega)
      have h2 : y % p = y := Nat.mod_eq_of_lt (by omega)
      have := congrArg ZMod.val hxy'
      simp only [ZMod.val_natCast, h1, h2] at this
      exact this
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      have hy0 : y⁻¹ ≠ 0 := inv_ne_zero hy
      refine ⟨y⁻¹.val, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        have hlt : y⁻¹.val < p := ZMod.val_lt y⁻¹
        have hpos : 0 < y⁻¹.val := by
          by_contra h0
          have hv0 : y⁻¹.val = 0 := by omega
          exact hy0 ((ZMod.val_eq_zero y⁻¹).mp hv0)
        omega
      · dsimp only
        rw [ZMod.natCast_zmod_val, inv_inv]
  rw [hsum_eq]
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)
  have h3_ne0 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (p := p) (k := 3) (by omega) (by omega)
  have h4_sub_ne0 : (2 : ZMod p) ^ 2 - 1 ≠ 0 := by
    have h : (2 : ZMod p) ^ 2 - 1 = (3 : ZMod p) := by norm_num
    rw [h]
    exact h3_ne0
  have hmul : (2 : ZMod p) ^ 2 * ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y ^ 2 =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun y ↦ (2 : ZMod p) * y) ?_ ?_ ?_ (fun y _ ↦ by ring)
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
      exact mul_ne_zero h2_ne0 hy
    · intro x _ y _ hxy
      exact mul_left_cancel₀ h2_ne0 hxy
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      refine ⟨(2 : ZMod p)⁻¹ * y, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact mul_ne_zero (inv_ne_zero h2_ne0) hy
      · dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul]
  have hdiff : ((2 : ZMod p) ^ 2 - 1) * ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, y ^ 2 = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hdiff).resolve_left h4_sub_ne0

private lemma rat_dvd_num_of_mul_eq {p : ℕ} (hp : p.Prime) {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) (hpa : (p : ℤ) ∣ a) (hq : q * (b : ℚ) = (a : ℚ)) :
    (p : ℤ) ∣ q.num := by
  have hmul_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    calc (q.num : ℚ) * (b : ℚ) = q * (q.den : ℚ) * (b : ℚ) := by rw [hnum]
      _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [hq]
  have hmul_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hdvd_prod : (p : ℤ) ∣ q.num * (b : ℤ) := by
    rw [hmul_z]
    exact dvd_mul_of_dvd_left hpa _
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_prime_int.dvd_or_dvd hdvd_prod with h1 | h2
  · exact h1
  · exfalso
    exact hb (Int.natCast_dvd_natCast.mp h2)

private lemma rat_sum_inv_dvd_num {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, ¬ p ∣ f i) (hzero : ∑ i ∈ s, ((f i : ZMod p)⁻¹) = 0) :
    ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧
      (∑ i ∈ s, ((f i : ℚ)⁻¹)) * (b : ℚ) = (a : ℚ) := by
  have hp : p.Prime := Fact.out
  let B : ℕ := ∏ i ∈ s, f i
  have hB : ¬ p ∣ B := by
    intro hdvd
    obtain ⟨i, hi, hidvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
    exact hf i hi hidvd
  let A : ℕ := ∑ i ∈ s, ∏ j ∈ s.erase i, f j
  have hmul_eq : (∑ i ∈ s, ((f i : ℚ)⁻¹)) * (B : ℚ) = (A : ℚ) := by
    rw [Finset.sum_mul]
    simp only [A, Nat.cast_sum, Nat.cast_prod]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfi_ne : (f i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ hf i hi (h ▸ dvd_zero p))
    have hB_split : (B : ℚ) = (f i : ℚ) * ∏ j ∈ s.erase i, (f j : ℚ) := by
      dsimp only [B]
      rw [Nat.cast_prod, ← Finset.mul_prod_erase s (fun j ↦ (f j : ℚ)) hi]
    rw [hB_split, ← mul_assoc, inv_mul_cancel₀ hfi_ne, one_mul]
  have hA_zmod : (A : ZMod p) = 0 := by
    have hAZ : (A : ZMod p) = (B : ZMod p) * ∑ i ∈ s, ((f i : ZMod p)⁻¹) := by
      rw [Finset.mul_sum]
      simp only [A, Nat.cast_sum, Nat.cast_prod]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfi_ne : (f i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact hf i hi
      have hB_split : (B : ZMod p) = (f i : ZMod p) * ∏ j ∈ s.erase i, (f j : ZMod p) := by
        dsimp only [B]
        rw [Nat.cast_prod, ← Finset.mul_prod_erase s (fun j ↦ (f j : ZMod p)) hi]
      rw [hB_split, mul_comm (f i : ZMod p), mul_assoc, mul_inv_cancel₀ hfi_ne, mul_one]
    rw [hAZ, hzero, mul_zero]
  have hpA : p ∣ A := (ZMod.natCast_eq_zero_iff A p).mp hA_zmod
  exact ⟨(A : ℤ), B, hB, Int.natCast_dvd_natCast.mpr hpA, hmul_eq⟩

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ)⁻¹) := by
  unfold harmonic
  refine Finset.sum_nbij (fun i ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
    omega
  · intro x _ y _ hxy
    dsimp only at hxy
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩

private lemma wolstenholme_harmonic_rep {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ ((p : ℤ) ^ 2) ∣ a ∧
      harmonic (p - 1) * (b : ℚ) = (a : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpair :
      (2 : ℚ) * harmonic (p - 1) =
        (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (((k * (p - k) : ℕ) : ℚ)⁻¹) := by
    have hrev :
        ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ)⁻¹) =
          ∑ k ∈ Finset.Icc 1 (p - 1), (((p - k : ℕ) : ℚ)⁻¹) := by
      refine Finset.sum_nbij (fun k ↦ p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hy
        exact ⟨p - y, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [Nat.sub_sub_self (by omega)]
    have hH : harmonic (p - 1) = ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ)⁻¹) :=
      harmonic_eq_sum_Icc (p - 1)
    have h2 : (2 : ℚ) * harmonic (p - 1) =
        ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ)⁻¹ + ((p - k : ℕ) : ℚ)⁻¹) := by
      rw [Finset.sum_add_distrib, ← hrev, ← hH]
      ring
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpk_ne : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
    rw [Nat.cast_mul]
    rw [hcast] at hpk_ne ⊢
    field_simp [hk_ne, hpk_ne]
    ring
  have hf : ∀ k ∈ Finset.Icc 1 (p - 1), ¬ p ∣ k * (p - k) := by
    intro k hk hdvd
    simp only [Finset.mem_Icc] at hk
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  have hzero : ∑ k ∈ Finset.Icc 1 (p - 1), (((k * (p - k) : ℕ) : ZMod p)⁻¹) = 0 := by
    have hcongr :
        ∑ k ∈ Finset.Icc 1 (p - 1), (((k * (p - k) : ℕ) : ZMod p)⁻¹) =
          -(∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹ ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [Nat.cast_mul, hsub, mul_neg, inv_neg, mul_inv, pow_two]
    rw [hcongr, zmod_sum_sq_units_eq_zero hp5, neg_zero]
  obtain ⟨a₀, b₀, hb₀, hpa₀, hmul₀⟩ := rat_sum_inv_dvd_num (Finset.Icc 1 (p - 1))
    (fun k ↦ k * (p - k)) hf hzero
  have hb : ¬ p ∣ 2 * b₀ := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | hb'
    · have := Nat.le_of_dvd (by omega) h2; omega
    · exact hb₀ hb'
  refine ⟨(p : ℤ) * a₀, 2 * b₀, hb, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hpa₀
    refine ⟨c, ?_⟩
    rw [hc]; ring
  · calc harmonic (p - 1) * ((2 * b₀ : ℕ) : ℚ)
        = ((2 : ℚ) * harmonic (p - 1)) * (b₀ : ℚ) := by push_cast; ring
      _ = (p : ℚ) * ((∑ k ∈ Finset.Icc 1 (p - 1), (((k * (p - k) : ℕ) : ℚ)⁻¹)) * (b₀ : ℚ)) := by
          rw [hpair]; ring
      _ = (p : ℚ) * (a₀ : ℚ) := by rw [hmul₀]
      _ = (((p : ℤ) * a₀ : ℤ) : ℚ) := by push_cast; ring

private lemma block_harmonic_rep {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m : ℕ) :
    ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧
      (∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹)) * (b : ℚ) = (a : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : ∀ r ∈ Finset.Icc 1 (p - 1), ¬ p ∣ m * p + r := by
    intro r hr hdvd
    simp only [Finset.mem_Icc] at hr
    have hr_dvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p m)).mp hdvd
    have := Nat.le_of_dvd (by omega) hr_dvd
    omega
  have hzero : ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ZMod p)⁻¹) = 0 := by
    have hcongr :
        ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ZMod p)⁻¹) =
          ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p)⁻¹) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rw [hcongr]
    exact zmod_sum_units_eq_zero hp3
  exact rat_sum_inv_dvd_num (Finset.Icc 1 (p - 1)) (fun r ↦ m * p + r) hf hzero

private lemma rep_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧ x * (b : ℚ) = (a : ℚ))
    (hy : ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧ y * (b : ℚ) = (a : ℚ)) :
    ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧ (x + y) * (b : ℚ) = (a : ℚ) := by
  obtain ⟨ax, bx, hbx, hpax, hxm⟩ := hx
  obtain ⟨ay, by_, hby, hpay, hym⟩ := hy
  refine ⟨ax * (by_ : ℤ) + ay * (bx : ℤ), bx * by_, ?_, ?_, ?_⟩
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hbx h1
    · exact hby h2
  · exact dvd_add (dvd_mul_of_dvd_left hpax _) (dvd_mul_of_dvd_left hpay _)
  · calc (x + y) * ((bx * by_ : ℕ) : ℚ)
        = (x * (bx : ℚ)) * (by_ : ℚ) + (y * (by_ : ℚ)) * (bx : ℚ) := by push_cast; ring
      _ = (ax : ℚ) * (by_ : ℚ) + (ay : ℚ) * (bx : ℚ) := by rw [hxm, hym]
      _ = ((ax * (by_ : ℤ) + ay * (bx : ℤ) : ℤ) : ℚ) := by push_cast; ring

private lemma rep_finset_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧ g i * (b : ℚ) = (a : ℚ)) :
    ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧ (∑ i ∈ s, g i) * (b : ℚ) = (a : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, ?_, dvd_zero _, by simp⟩
    intro hdvd
    exact hp.not_dvd_one hdvd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact rep_add hp (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma harmonic_mul_sub_one_split {p : ℕ} (hp : 2 ≤ p) (M : ℕ) (hM : 1 ≤ M) :
    harmonic (M * p - 1) =
      (p : ℚ)⁻¹ * harmonic (M - 1) +
        ∑ m ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹) := by
  rw [harmonic_eq_sum_Icc (M * p - 1), harmonic_eq_sum_Icc (M - 1)]
  have hpart :
      ∑ k ∈ Finset.Icc 1 (M * p - 1), ((k : ℚ)⁻¹) =
        (∑ k ∈ (Finset.Icc 1 (M * p - 1)).filter (fun k ↦ p ∣ k), ((k : ℚ)⁻¹)) +
          ∑ k ∈ (Finset.Icc 1 (M * p - 1)).filter (fun k ↦ ¬ p ∣ k), ((k : ℚ)⁻¹) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  congr 1
  · rw [Finset.mul_sum]
    refine (Finset.sum_nbij (fun j ↦ j * p) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      have hle1 : j + 1 ≤ M := by omega
      have hle2 : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hle1
      have hmul : j * p + p = (j + 1) * p := by ring
      refine ⟨⟨by nlinarith, by omega⟩, dvd_mul_left p j⟩
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right (by omega) hxy
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkle⟩, ⟨j, rfl⟩⟩ := hk
      refine ⟨j, ?_, by ring⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hj1 : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        subst this
        omega
      have hjM : j ≤ M - 1 := by
        by_contra hbig
        have hMj : M ≤ j := by omega
        have : M * p ≤ j * p := Nat.mul_le_mul_right p hMj
        have : M * p ≤ p * j := by linarith
        have : 1 ≤ M * p := by nlinarith
        omega
      exact ⟨hj1, hjM⟩
    · intro j _
      rw [Nat.cast_mul, mul_inv, mul_comm]
  · rw [← Finset.sum_product']
    refine (Finset.sum_nbij (fun x : ℕ × ℕ ↦ x.1 * p + x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · rintro ⟨m, r⟩ hmr
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmr
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle1 : m + 1 ≤ M := hmr.1
      have hle2 : (m + 1) * p ≤ M * p := Nat.mul_le_mul_right p hle1
      have hmul : m * p + p = (m + 1) * p := by ring
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hdvd
      have hr_dvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p m)).mp hdvd
      have := Nat.le_of_dvd (by omega) hr_dvd
      omega
    · rintro ⟨m₁, r₁⟩ h₁ ⟨m₂, r₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
      dsimp only at heq
      have hm : m₁ = m₂ := by
        have h1 : (m₁ * p + r₁) / p = m₁ := by
          rw [mul_comm m₁ p, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have h2 : (m₂ * p + r₂) / p = m₂ := by
          rw [mul_comm m₂ p, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [← h1, ← h2, heq]
      subst hm
      have hr : r₁ = r₂ := by omega
      subst hr
      rfl
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨(k / p, k % p), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        have hrem_pos : 1 ≤ k % p := by
          by_contra h0
          have : k % p = 0 := by omega
          exact hk.2 (Nat.dvd_of_mod_eq_zero this)
        have hrem_lt : k % p < p := Nat.mod_lt k (by omega)
        have hquot_lt : k / p < M := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have : 1 ≤ M * p := by nlinarith
          omega
        exact ⟨hquot_lt, hrem_pos, by omega⟩
      · dsimp only
        rw [mul_comm, Nat.div_add_mod]

/-- Verbatim statement of `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`
from `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean` (unlinked `sorry`). -/
theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  have hp3 : 3 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
  have hpp : (p - 1) * p = p ^ 2 - p := by
    zify [show 1 ≤ p by omega, show p ≤ p ^ 2 by nlinarith]
    ring
  obtain ⟨aW, bW, hbW, hp2aW, hW⟩ := wolstenholme_harmonic_rep hp hp5
  have hinvW : ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ (p : ℤ) ∣ a ∧
      ((p : ℚ)⁻¹ * harmonic (p - 1)) * (b : ℚ) = (a : ℚ) := by
    obtain ⟨c, hc⟩ := hp2aW
    refine ⟨(p : ℤ) * c, bW, hbW, dvd_mul_right _ _, ?_⟩
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    calc ((p : ℚ)⁻¹ * harmonic (p - 1)) * (bW : ℚ)
        = (p : ℚ)⁻¹ * (harmonic (p - 1) * (bW : ℚ)) := by ring
      _ = (p : ℚ)⁻¹ * (aW : ℚ) := by rw [hW]
      _ = (p : ℚ)⁻¹ * (((p : ℤ) ^ 2 * c : ℤ) : ℚ) := by rw [hc]
      _ = (((p : ℤ) * c : ℤ) : ℚ) := by push_cast; field_simp [hp_ne]
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  simp only [harmonicNumDivisibleSet, Set.mem_ofPred_eq]
  rcases hn with rfl | rfl | rfl
  · refine ⟨by omega, ?_⟩
    have hpaW : (p : ℤ) ∣ aW := dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hp2aW
    exact rat_dvd_num_of_mul_eq hp hbW hpaW hW
  · have h5p : 5 * p ≤ p ^ 2 := by nlinarith
    refine ⟨by omega, ?_⟩
    have hsplit_full :
        harmonic (p ^ 2 - 1) =
          (p : ℚ)⁻¹ * harmonic (p - 1) +
            ∑ m ∈ Finset.range p,
              ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹) := by
      have hsq : p * p = p ^ 2 := (sq p).symm
      rw [← hsq]
      exact harmonic_mul_sub_one_split hp2 p (by omega)
    have hdiff :
        harmonic (p ^ 2 - p) =
          (p : ℚ)⁻¹ * harmonic (p - 1) +
            ∑ m ∈ Finset.range (p - 1),
              ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹) := by
      let f : ℕ → ℚ := fun m ↦ ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹)
      have hrange : ∑ m ∈ Finset.range p, f m =
          (∑ m ∈ Finset.range (p - 1), f m) + f (p - 1) := by
        have hp_eq : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hp_eq]
        exact Finset.sum_range_succ f (p - 1)
      have hstep :
          harmonic (p ^ 2 - 1) = harmonic (p ^ 2 - p) + f (p - 1) := by
        dsimp only [f]
        rw [harmonic_eq_sum_Icc (p ^ 2 - 1), harmonic_eq_sum_Icc (p ^ 2 - p)]
        have hIcc : Finset.Icc 1 (p ^ 2 - 1) =
            Finset.Icc 1 (p ^ 2 - p) ∪ Finset.Icc (p ^ 2 - p + 1) (p ^ 2 - 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Icc 1 (p ^ 2 - p))
            (Finset.Icc (p ^ 2 - p + 1) (p ^ 2 - 1)) := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          simp only [Finset.mem_Icc] at h1 h2
          omega
        rw [hIcc, Finset.sum_union hdisj]
        congr 1
        refine (Finset.sum_nbij (fun r ↦ (p - 1) * p + r) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro r hr
          simp only [Finset.mem_Icc] at hr ⊢
          rw [hpp]
          omega
        · intro x _ y _ hxy
          dsimp only at hxy
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨k - (p ^ 2 - p), ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_Icc]
            omega
          · dsimp only
            rw [hpp]
            omega
      dsimp only [f] at hrange hstep
      linarith
    rw [hdiff]
    have hblocks := rep_finset_sum hp (Finset.range (p - 1))
      (fun m ↦ ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹))
      (fun m _ ↦ block_harmonic_rep hp hp3 m)
    obtain ⟨a, b, hb, hpa, hmul⟩ := rep_add hp hinvW hblocks
    exact rat_dvd_num_of_mul_eq hp hb hpa hmul
  · refine ⟨by omega, ?_⟩
    have hsplit_full :
        harmonic (p ^ 2 - 1) =
          (p : ℚ)⁻¹ * harmonic (p - 1) +
            ∑ m ∈ Finset.range p,
              ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹) := by
      have hsq : p * p = p ^ 2 := (sq p).symm
      rw [← hsq]
      exact harmonic_mul_sub_one_split hp2 p (by omega)
    rw [hsplit_full]
    have hblocks := rep_finset_sum hp (Finset.range p)
      (fun m ↦ ∑ r ∈ Finset.Icc 1 (p - 1), (((m * p + r : ℕ) : ℚ)⁻¹))
      (fun m _ ↦ block_harmonic_rep hp hp3 m)
    obtain ⟨a, b, hb, hpa, hmul⟩ := rep_add hp hinvW hblocks
    exact rat_dvd_num_of_mul_eq hp hb hpa hmul

end EswarathasanLevineConjecture

#print axioms EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset
