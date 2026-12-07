import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# Pure-Mathlib Disproof of `Erdos488.erdos_488` (`FormalConjectures/ErdosProblems/488.lean`)

Disproves `Erdos488.erdos_488` (Erdős Problem #488, originally disproved via smooth numbers by
Declan Gessel; still tagged `@[category research open]` in `formal-conjectures` with 0 open PRs).

## Proof Architecture (Purely Analytical, Zero `native_decide`)
Fix `M = 9`, `y = 16 ^ M`, `P = ∏_{p ≤ y, p prime} p`, and `S_y = {s ≥ 1 : ∀ p prime, p ∣ s → p ≤ y}`.
1. **Elementary Euler-product lower bound**:
   `φ(P) / P = ∏_{p ≤ y} (1 - 1/p) > 1 / (4 * 4^M)` via the telescoping square bound
   `∏_{k=1}^{y/2} ((2k+1)/(2k))^2 ≤ ∏_{k=1}^{y/2} (2k+1)/(2k-1) = y + 1`.
2. **Smooth bands**: for each `j ≥ 1`, let `A_j = S_y ∩ [16^j, y * 16^j]` and `n_j = y * 16^j`.
   Every multiple of `A_j` in `[1, n_j]` is `y`-smooth, so `B_j ∩ [1, n_j] = A_j`.
3. **Density lower bound**: every `s ∈ S_y` with `s ≥ 16^j` has a divisor in `A_j`. Multiplying
   by `r` coprime to `P` and letting `m → ∞` under `h : erdos_488` yields
   `(φ(P)/P) * ∑'_{s ∈ S_y, s ≥ 16^j} (1/s) ≤ 2 * |A_j| / (y * 16^j)`.
4. **Weighted Tonelli comparison in `ℝ≥0∞`**: multiplying by `8^j` and summing over `j ≥ 1`
   gives `(φ(P)/P) / 16 * Sval ≤ 4 * 8^{-M} * Sval` where
   `Sval = ∑'_{s ∈ S_y, s ≥ 16} 2^{-⌊log_16 s⌋}` satisfies `0 < Sval < ⊤`
   (compared against `∑_{s ∈ S_y} s^{-1/4} < ∞`).
5. **Contradiction**: canceling `Sval` gives `1 / (4 * 4^M) < φ(P)/P ≤ 64 * 8^{-M}`, i.e.
   `2^M < 256`, contradicting `M = 9` (`2^9 = 512`).
-/

namespace Erdos488

open scoped BigOperators ENNReal Classical

/-- `s` is a positive `y`-smooth integer (all prime factors `≤ y`). -/
private def IsSmooth (y s : ℕ) : Prop :=
  0 < s ∧ ∀ p : ℕ, p.Prime → p ∣ s → p ≤ y

private lemma isSmooth_mul {y a b : ℕ} (ha : IsSmooth y a) (hb : IsSmooth y b) :
    IsSmooth y (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.1 hd with h | h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

private lemma isSmooth_of_dvd {y a b : ℕ} (hb : IsSmooth y b) (hd : a ∣ b) :
    IsSmooth y a :=
  ⟨Nat.pos_of_dvd_of_pos hd hb.1, fun p hp hpa => hb.2 p hp (dvd_trans hpa hd)⟩

private lemma isSmooth_of_le {y a : ℕ} (ha : 0 < a) (hay : a ≤ y) :
    IsSmooth y a :=
  ⟨ha, fun _ _ hd => le_trans (Nat.le_of_dvd ha hd) hay⟩

private lemma isSmooth_pow {y a k : ℕ} (ha : IsSmooth y a) :
    IsSmooth y (a ^ k) := by
  induction k with
  | zero => exact ⟨Nat.one_pos, fun _ hp hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (not_le_of_gt hp.one_lt)⟩
  | succ k ih => rw [pow_succ]; exact isSmooth_mul ih ha

/-- The finite set of primes `≤ y`. -/
private def primesUpTo (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter Nat.Prime

/-- The primorial `∏_{p ≤ y} p`. -/
private def primorial (y : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo y, p

private lemma mem_primesUpTo {y p : ℕ} : p ∈ primesUpTo y ↔ p.Prime ∧ p ≤ y := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨hp, h2⟩, fun ⟨hp, h2⟩ => ⟨⟨hp.one_lt.le, h2⟩, hp⟩⟩

private lemma primorial_pos (y : ℕ) : 0 < primorial y := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_primesUpTo.1 hp).1.pos

private lemma prime_dvd_finset_prod_iff {S : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ S, q ↔ ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

private lemma prime_dvd_primorial_iff {y p : ℕ} (hp : p.Prime) :
    p ∣ primorial y ↔ p ≤ y := by
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (prime_dvd_finset_prod_iff hp).1 hd
    have hq' := mem_primesUpTo.1 hq
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.1).1 hpq
    exact hEq ▸ hq'.2
  · intro hle
    exact Finset.dvd_prod_of_mem _ (mem_primesUpTo.2 ⟨hp, hle⟩)

private lemma coprime_smooth_of_coprime_primorial {y s r : ℕ}
    (hs : IsSmooth y s) (hr : Nat.Coprime r (primorial y)) :
    Nat.Coprime s r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := dvd_trans hpd (Nat.gcd_dvd_left s r)
  have hpr : p ∣ r := dvd_trans hpd (Nat.gcd_dvd_right s r)
  have hpy : p ≤ y := hs.2 p hp hps
  have hpP : p ∣ primorial y := (prime_dvd_primorial_iff hp).2 hpy
  exact hp.not_dvd_one (hr.symm ▸ Nat.dvd_gcd hpP hpr)

/-- `totient (∏_{p ∈ S} p) = ∏_{p ∈ S} (p - 1)` for any finite set `S` of primes. -/
private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hqp).2 hne
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_prime, ih hs_prime]

/-- Telescoping product `∏_{k=1}^h ((2k+1)/(2k-1)) = 2h + 1`. -/
private lemma prod_odd_telescope (h : ℕ) :
    ∏ k ∈ Finset.Icc 1 h, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) = 2 * (h : ℝ) + 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih]
    have hsub : 2 * ((h + 1 : ℕ) : ℝ) - 1 = 2 * (h : ℝ) + 1 := by push_cast; ring
    have hpos : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
    rw [hsub, div_mul_cancel₀ _ hpos]

private lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ x ∈ t, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_real {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hgt : ∏ x ∈ t, f x ≤ ∏ x ∈ t, g x :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
         (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hgt hft (le_trans hfa hfga)

private lemma prod_le_prod_of_subset_ge_one {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_real fun x hx => hf x (Finset.mem_sdiff.1 hx).1
  have h2 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans (by norm_num) (hf x (hst hx))
  exact le_mul_of_one_le_left h2 h1

/-- Elementary Euler-product bound: for `y = 2 * h` (`h ≥ 1`),
`(∏_{p ≤ y} p / (p - 1))^2 ≤ 4 * (y + 1)`. -/
private lemma prod_prime_ratio_sq_le (h : ℕ) (hh : 1 ≤ h) :
    (∏ p ∈ primesUpTo (2 * h), ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 ≤ 4 * (2 * (h : ℝ) + 1) := by
  have h2mem : (2 : ℕ) ∈ primesUpTo (2 * h) := mem_primesUpTo.2 ⟨Nat.prime_two, by omega⟩
  set oddP := (primesUpTo (2 * h)).erase 2
  have hsplit : ∏ p ∈ primesUpTo (2 * h), ((p : ℝ) / ((p : ℝ) - 1)) =
      2 * ∏ p ∈ oddP, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have h1 := Finset.mul_prod_erase (primesUpTo (2 * h)) (fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1))) h2mem
    rw [← h1]
    have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [h2val]
  rw [hsplit, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hprod_le : ∏ p ∈ oddP, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ k ∈ Finset.Icc 1 h, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) := by
    have hinj : Set.InjOn (fun p : ℕ => p / 2) (oddP : Set ℕ) := by
      intro p hp q hq heq
      dsimp only at heq
      have hp' := mem_primesUpTo.1 (Finset.mem_of_mem_erase hp)
      have hq' := mem_primesUpTo.1 (Finset.mem_of_mem_erase hq)
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq
      have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp'.1 |>.resolve_left hp2
      have hq_odd : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq'.1 |>.resolve_left hq2
      omega
    have hmaps : Finset.image (fun p : ℕ => p / 2) oddP ⊆ Finset.Icc 1 h := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      have hp' := mem_primesUpTo.1 (Finset.mem_of_mem_erase hp)
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hp3 : 3 ≤ p := by have := hp'.1.two_le; omega
      simp only [Finset.mem_Icc]
      omega
    have heq_img : ∏ p ∈ oddP, ((p : ℝ) / ((p : ℝ) - 1)) =
        ∏ k ∈ Finset.image (fun p : ℕ => p / 2) oddP, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) := by
      rw [Finset.prod_image hinj]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := mem_primesUpTo.1 (Finset.mem_of_mem_erase hp)
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp'.1 |>.resolve_left hp2
      have hp_eq : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : p = 2 * (p / 2) + 1)
      rw [hp_eq]
      ring
    rw [heq_img]
    apply prod_le_prod_of_subset_ge_one hmaps
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hnonneg : 0 ≤ ∏ p ∈ oddP, ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (mem_primesUpTo.1 (Finset.mem_of_mem_erase hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  calc (∏ p ∈ oddP, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2
      ≤ (∏ k ∈ Finset.Icc 1 h, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ hnonneg hprod_le 2
    _ = ∏ k ∈ Finset.Icc 1 h, (((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) ^ 2) := by
        rw [Finset.prod_pow]
    _ ≤ ∏ k ∈ Finset.Icc 1 h, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) := by
        apply prod_le_prod_real
        · intro k hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
          positivity
        · intro k hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
          rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
    _ = 2 * (h : ℝ) + 1 := prod_odd_telescope h

/-- For `y = 16 ^ 9`, `1 / (4 * 4 ^ 9) < φ(primorial y) / primorial y`. -/
private lemma totient_primorial_gt :
    (1 : ℝ) / (4 * 4 ^ 9 : ℝ) <
      (Nat.totient (primorial (16 ^ 9)) : ℝ) / (primorial (16 ^ 9) : ℝ) := by
  have hy_eq : (16 ^ 9 : ℕ) = 2 * (8 * 16 ^ 8) := by ring
  have hh1 : 1 ≤ 8 * 16 ^ 8 := by norm_num
  have hP_pos : (0 : ℝ) < (primorial (16 ^ 9) : ℝ) := by exact_mod_cast primorial_pos (16 ^ 9)
  have hphi_eq : (Nat.totient (primorial (16 ^ 9)) : ℝ) =
      ∏ p ∈ primesUpTo (16 ^ 9), ((p : ℝ) - 1) := by
    rw [primorial, totient_prod_primes _ (fun p hp => (mem_primesUpTo.1 hp).1)]
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    exact Nat.cast_sub (mem_primesUpTo.1 hp).1.one_lt.le
  have hratio : (primorial (16 ^ 9) : ℝ) / (Nat.totient (primorial (16 ^ 9)) : ℝ) =
      ∏ p ∈ primesUpTo (16 ^ 9), ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hphi_eq, primorial, Nat.cast_prod, Finset.prod_div_distrib]
  have hphi_pos : (0 : ℝ) < (Nat.totient (primorial (16 ^ 9)) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos (16 ^ 9))
  have hsq : ((primorial (16 ^ 9) : ℝ) / (Nat.totient (primorial (16 ^ 9)) : ℝ)) ^ 2 ≤
      4 * (((16 ^ 9 : ℕ) : ℝ) + 1) := by
    rw [hratio, hy_eq]
    have h := prod_prime_ratio_sq_le (8 * 16 ^ 8) hh1
    have hcast : ((2 * (8 * 16 ^ 8) : ℕ) : ℝ) = 2 * ((8 * 16 ^ 8 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; norm_num
    rw [hcast]
    exact h
  have hsq_lt : ((primorial (16 ^ 9) : ℝ) / (Nat.totient (primorial (16 ^ 9)) : ℝ)) ^ 2 <
      (4 * 4 ^ 9 : ℝ) ^ 2 := by
    have hnum : 4 * (((16 ^ 9 : ℕ) : ℝ) + 1) < (4 * 4 ^ 9 : ℝ) ^ 2 := by norm_num
    exact lt_of_le_of_lt hsq hnum
  have hlt : (primorial (16 ^ 9) : ℝ) / (Nat.totient (primorial (16 ^ 9)) : ℝ) < 4 * 4 ^ 9 := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * 4 ^ 9) hge 2
    exact not_lt_of_ge hpow hsq_lt
  rw [div_lt_div_iff₀ (by positivity) hP_pos]
  rw [div_lt_iff₀ hphi_pos] at hlt
  linarith

/-- Every `y`-smooth `s ≥ x` has a `y`-smooth divisor in `[x, y * x]`. -/
private lemma exists_smooth_dvd_in_band {y x s : ℕ} (hy : 2 ≤ y) (hx : 1 ≤ x)
    (hs : IsSmooth y s) (hxs : x ≤ s) :
    ∃ a, IsSmooth y a ∧ x ≤ a ∧ a ≤ y * x ∧ a ∣ s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hle : s ≤ y * x
    · exact ⟨s, hs, hxs, hle, dvd_rfl⟩
    · push Not at hle
      have hs1 : s ≠ 1 := by
        have : 2 ≤ y * x := by nlinarith
        omega
      obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1
      have hpy : p ≤ y := hs.2 p hp hps
      have hsp_lt : s / p < s := Nat.div_lt_self hs.1 hp.one_lt
      have hsp_dvd : s / p ∣ s := Nat.div_dvd_of_dvd hps
      have hsp_sm : IsSmooth y (s / p) := isSmooth_of_dvd hs hsp_dvd
      have hpx_lt : p * x < s := lt_of_le_of_lt (Nat.mul_le_mul_right x hpy) hle
      have hx_le_sp : x ≤ s / p := (Nat.le_div_iff_mul_le hp.pos).2 (by nlinarith)
      obtain ⟨a, ha_sm, hxa, hay, ha_dvd⟩ := ih (s / p) hsp_lt hsp_sm hx_le_sp
      exact ⟨a, ha_sm, hxa, hay, dvd_trans ha_dvd hsp_dvd⟩

/-- The smooth band `A(y, x) = {a ∈ [x, y * x] : IsSmooth y a}`. -/
private noncomputable def smoothBand (y x : ℕ) : Finset ℕ :=
  (Finset.Icc x (y * x)).filter (IsSmooth y)

/-- Multiples of `smoothBand y x` in `[1, y * x]` are precisely `smoothBand y x`. -/
private lemma multiples_in_band_eq {y x : ℕ} (hx : 1 ≤ x) :
    (Finset.Icc 1 (y * x)).filter (· ∈ {k : ℕ | 1 ≤ k ∧ ∃ a ∈ smoothBand y x, a ∣ k}) =
      smoothBand y x := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, smoothBand, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hk1, hkyx⟩, ⟨_, a, ⟨⟨hxa, _⟩, ha_sm⟩, ⟨t, rfl⟩⟩⟩
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at hk1
      · exact htpos
    have hty : t ≤ y := by
      have : x * t ≤ y * x := by nlinarith
      nlinarith
    have ht_sm : IsSmooth y t := isSmooth_of_le ht1 hty
    refine ⟨⟨?_, hkyx⟩, isSmooth_mul ha_sm ht_sm⟩
    nlinarith
  · rintro ⟨⟨hxk, hkyx⟩, hk_sm⟩
    have hk1 : 1 ≤ k := le_trans hx hxk
    exact ⟨⟨hk1, hkyx⟩, ⟨hk1, k, ⟨⟨hxk, hkyx⟩, hk_sm⟩, dvd_rfl⟩⟩

/-- Counting integers in `[1, N]` coprime to `P`: at least `(N / P) * φ(P)`. -/
private lemma card_coprime_Icc_ge (N P : ℕ) (hP : 0 < P) :
    (N / P) * Nat.totient P ≤ ((Finset.Icc 1 N).filter (fun r => Nat.Coprime r P)).card := by
  let q := N / P
  let R := (Finset.Icc 1 P).filter (fun r => Nat.Coprime r P)
  have hR_card : R.card = Nat.totient P := by
    rw [Nat.totient]
    refine Finset.card_bij (fun r _ => r % P) ?_ ?_ ?_
    · intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt r hP, ?_⟩
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hr.2.symm
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      rcases eq_or_lt_of_le hr₁.1.2 with rfl | h1
      · rcases eq_or_lt_of_le hr₂.1.2 with rfl | h2
        · rfl
        · rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
      · rcases eq_or_lt_of_le hr₂.1.2 with rfl | h2
        · rw [Nat.mod_self, Nat.mod_eq_of_lt h1] at heq; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; exact heq
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · have hP1 : P = 1 := (Nat.coprime_zero_right P).1 ha.2
        refine ⟨P, ?_, Nat.mod_self P⟩
        simp only [R, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hP, le_rfl⟩, by simp [hP1]⟩
      · refine ⟨a, ?_, Nat.mod_eq_of_lt ha.1⟩
        simp only [R, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨ha_pos, ha.1.le⟩, ha.2.symm⟩
  let T := (Finset.range q) ×ˢ R
  have hT_card : T.card = q * Nat.totient P := by
    rw [Finset.card_product, Finset.card_range, hR_card]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun x => x.1 * P + x.2) ?_ ?_
  · rintro ⟨b, r⟩ hx
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_range, R,
      Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (b + 1) * P ≤ q * P := Nat.mul_le_mul_right P hx.1
      have h2 : q * P ≤ N := Nat.div_mul_le_self N P
      nlinarith
    · rw [add_comm, Nat.coprime_add_mul_right_left]
      exact hx.2.2
  · rintro ⟨b₁, r₁⟩ hx₁ ⟨b₂, r₂⟩ hx₂ heq
    dsimp only at heq
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_range, R,
      Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
    have hb : b₁ = b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (b₁ + 1) * P ≤ b₂ * P := Nat.mul_le_mul_right P hlt
        nlinarith
      · have : (b₂ + 1) * P ≤ b₁ * P := Nat.mul_le_mul_right P hgt
        nlinarith
    subst hb
    exact Prod.ext rfl (by omega)

/-- The exact statement of `Erdos488.erdos_488` from `FormalConjectures/ErdosProblems/488.lean`. -/
def erdos_488_stmt : Prop :=
  ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ (n : ℕ), ∀ m > n, A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

/-- Under `erdos_488_stmt`, any finite `F ⊆ S_y ∩ [16^j, ∞)` obeys the density upper bound. -/
private lemma smooth_finset_sum_le (h488 : erdos_488_stmt) {y j : ℕ} (hy : 2 ≤ y) (hj : 1 ≤ j)
    (F : Finset ℕ) (hF : ∀ s ∈ F, IsSmooth y s ∧ 16 ^ j ≤ s) :
    ((Nat.totient (primorial y) : ℝ) / (primorial y : ℝ)) * (∑ s ∈ F, (1 / (s : ℝ))) ≤
      2 * ((smoothBand y (16 ^ j)).card : ℝ) / ((y * 16 ^ j : ℕ) : ℝ) := by
  set x := 16 ^ j
  set A := smoothBand y x
  set P := primorial y
  have hx2 : 2 ≤ x := by
    calc 2 ≤ 16 ^ 1 := by norm_num
      _ ≤ 16 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hx1 : 1 ≤ x := by omega
  have hP_pos : 0 < P := primorial_pos y
  have hA_ne : A.Nonempty := by
    refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ?_⟩, ?_⟩⟩
    · nlinarith
    · have h16 : IsSmooth y 16 := by
        refine ⟨by norm_num, fun p hp hd => ?_⟩
        have h16eq : (16 : ℕ) = 2 ^ 4 := by norm_num
        rw [h16eq] at hd
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd)
        omega
      exact isSmooth_pow h16
  have h0A : 0 ∉ A := by
    intro h0; have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h0).1).1; omega
  have h1A : 1 ∉ A := by
    intro h1; have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h1).1).1; omega
  have hmax : A.max ≤ (y * x : ℕ) := by
    rw [Finset.max_le_iff]
    intro a ha
    exact WithBot.coe_le_coe.2 (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm_gt, hm_eps⟩ : ∃ m : ℕ, y * x < m ∧
      ((F.card * Nat.totient P : ℕ) : ℝ) / (m : ℝ) ≤ ε := by
    obtain ⟨m0, hm0⟩ := exists_nat_gt (((F.card * Nat.totient P : ℕ) : ℝ) / ε)
    refine ⟨max (y * x + 1) (m0 + 1), by omega, ?_⟩
    have hm_pos : (0 : ℝ) < (max (y * x + 1) (m0 + 1) : ℕ) := by positivity
    rw [div_le_iff₀ hm_pos, mul_comm ε]
    have h1 : ((F.card * Nat.totient P : ℕ) : ℝ) / ε < (max (y * x + 1) (m0 + 1) : ℕ) := by
      calc ((F.card * Nat.totient P : ℕ) : ℝ) / ε < m0 := hm0
        _ ≤ (max (y * x + 1) (m0 + 1) : ℕ) := by
            exact_mod_cast le_trans (Nat.le_succ m0) (le_max_right _ _)
    exact le_of_lt ((div_lt_iff₀ hε).1 h1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_trans (Nat.mul_pos (by omega) hx1) hm_gt
  have h488_q := h488 A hA_ne h0A h1A (y * x) m hm_gt hmax
  have h488_r : (((Finset.Icc 1 m).filter (· ∈ {k : ℕ | 1 ≤ k ∧ ∃ a ∈ A, a ∣ k})).card : ℝ) / (m : ℝ) <
      2 * (((Finset.Icc 1 (y * x)).filter (· ∈ {k : ℕ | 1 ≤ k ∧ ∃ a ∈ A, a ∣ k})).card : ℝ) / ((y * x : ℕ) : ℝ) := by
    have hcast : ((((Finset.Icc 1 m).filter (· ∈ {n ≥ 1 | ∃ a ∈ A, a ∣ n})).card / (m : ℚ) : ℚ) : ℝ) <
        ((2 * ((Finset.Icc 1 (y * x)).filter (· ∈ {n ≥ 1 | ∃ a ∈ A, a ∣ n})).card / ((y * x : ℕ) : ℚ) : ℚ) : ℝ) :=
      Rat.cast_lt.2 h488_q
    simpa [ge_iff_le] using hcast
  rw [multiples_in_band_eq hx1] at h488_r
  let B := {k : ℕ | 1 ≤ k ∧ ∃ a ∈ A, a ∣ k}
  let dom := F.sigma (fun s => (Finset.Icc 1 (m / s)).filter (fun r => Nat.Coprime r P))
  have hcard_le : dom.card ≤ ((Finset.Icc 1 m).filter (· ∈ B)).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1 * p.2) ?_ ?_
    · rintro ⟨s, r⟩ hsr
      simp only [dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hsr
      obtain ⟨hsF, ⟨hr1, hrms⟩, _⟩ := hsr
      obtain ⟨hs_sm, hxs⟩ := hF s hsF
      obtain ⟨a, ha_sm, hxa, hay, has⟩ := exists_smooth_dvd_in_band hy hx1 hs_sm hxs
      have haA : a ∈ A := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hxa, hay⟩, ha_sm⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, B, Set.mem_ofPred_eq]
      have hsr1 : 1 ≤ s * r := Nat.mul_pos hs_sm.1 hr1
      have hsr_le : s * r ≤ m := le_trans (Nat.mul_le_mul_left s hrms) (Nat.mul_div_le m s)
      exact ⟨⟨hsr1, hsr_le⟩, ⟨hsr1, a, haA, dvd_mul_of_dvd_left has r⟩⟩
    · rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
      dsimp only at heq
      simp only [dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
      have hs₁ := (hF s₁ h₁.1).1
      have hs₂ := (hF s₂ h₂.1).1
      have hcop12 : Nat.Coprime s₁ r₂ := coprime_smooth_of_coprime_primorial hs₁ h₂.2.2
      have hcop21 : Nat.Coprime s₂ r₁ := coprime_smooth_of_coprime_primorial hs₂ h₁.2.2
      have hd12 : s₁ ∣ s₂ := hcop12.dvd_of_dvd_mul_right ⟨r₁, heq.symm⟩
      have hd21 : s₂ ∣ s₁ := hcop21.dvd_of_dvd_mul_right ⟨r₂, heq⟩
      have hs_eq : s₁ = s₂ := Nat.dvd_antisymm hd12 hd21
      subst hs_eq
      have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left hs₁.1 heq
      exact Sigma.ext rfl (heq_of_eq hr_eq)
  have hdom_ge : ∑ s ∈ F, ((m / (s * P)) * Nat.totient P) ≤ dom.card := by
    rw [Finset.card_sigma]
    apply Finset.sum_le_sum
    intro s _
    rw [← Nat.div_div_eq_div_mul]
    exact card_coprime_Icc_ge (m / s) P hP_pos
  have hreal_lb : ((Nat.totient P : ℝ) / (P : ℝ)) * (∑ s ∈ F, (1 / (s : ℝ))) -
      ((F.card * Nat.totient P : ℕ) : ℝ) / (m : ℝ) ≤
      (((Finset.Icc 1 m).filter (· ∈ B)).card : ℝ) / (m : ℝ) := by
    have hsum_ge : ∑ s ∈ F, (((m : ℝ) / ((s : ℝ) * (P : ℝ)) - 1) * (Nat.totient P : ℝ)) ≤
        (((Finset.Icc 1 m).filter (· ∈ B)).card : ℝ) := by
      calc ∑ s ∈ F, (((m : ℝ) / ((s : ℝ) * (P : ℝ)) - 1) * (Nat.totient P : ℝ))
          ≤ ∑ s ∈ F, (((m / (s * P) : ℕ) : ℝ) * (Nat.totient P : ℝ)) := by
            apply Finset.sum_le_sum
            intro s hs
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (hF s hs).1.1
            have hP_pos' : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
            have hmod : (m : ℝ) = ((m / (s * P) : ℕ) : ℝ) * ((s * P : ℕ) : ℝ) + ((m % (s * P) : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod' m (s * P)).symm
            have hrem_lt : ((m % (s * P) : ℕ) : ℝ) < ((s * P : ℕ) : ℝ) := by
              exact_mod_cast Nat.mod_lt m (Nat.mul_pos (hF s hs).1.1 hP_pos)
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
            push_cast at hmod hrem_lt ⊢
            nlinarith
        _ = ((∑ s ∈ F, (m / (s * P)) * Nat.totient P : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (((Finset.Icc 1 m).filter (· ∈ B)).card : ℝ) := by
            exact_mod_cast le_trans hdom_ge hcard_le
    rw [le_div_iff₀ hm_pos, sub_mul, div_mul_cancel₀ _ hm_pos.ne']
    have hrew : ((Nat.totient P : ℝ) / (P : ℝ)) * (∑ s ∈ F, (1 / (s : ℝ))) * (m : ℝ) -
        ((F.card * Nat.totient P : ℕ) : ℝ) =
        ∑ s ∈ F, (((m : ℝ) / ((s : ℝ) * (P : ℝ)) - 1) * (Nat.totient P : ℝ)) := by
      have hcard_eq : ((F.card * Nat.totient P : ℕ) : ℝ) = ∑ _s ∈ F, (Nat.totient P : ℝ) := by
        simp
      rw [Finset.mul_sum, Finset.sum_mul, hcard_eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    linarith
  linarith

/-- Indicator for `s^{-1/4}` on integers whose prime factors lie in `S`. -/
private noncomputable def rpowMask (S : Finset ℕ) (s : ℕ) : ℝ :=
  if 0 < s ∧ ∀ p, p.Prime → p ∣ s → p ∈ S then (s : ℝ) ^ (-(1 / 4 : ℝ)) else 0

private lemma rpowMask_nonneg (S : Finset ℕ) (s : ℕ) : 0 ≤ rpowMask S s := by
  unfold rpowMask
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg s) _
  · exact le_rfl

/-- Summability of `s^{-1/4}` over integers whose prime factors lie in a finite set `S` of primes. -/
private lemma summable_rpowMask (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Summable (rpowMask S) := by
  induction S using Finset.induction_on with
  | empty =>
    refine summable_of_ne_finset_zero (s := {1}) ?_
    intro s hs
    simp only [Finset.mem_singleton] at hs
    unfold rpowMask
    split_ifs with h
    · obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs
      exact absurd (h.2 p hp hps) (Finset.notMem_empty p)
    · rfl
  | insert p T hpT ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ihT : Summable (rpowMask T) := ih hT_prime
    have hp_rpow_lt : ((p : ℝ) ^ (-(1 / 4 : ℝ))) < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    have hp_rpow_nonneg : 0 ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hgeom : Summable (fun e : ℕ => ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ e) :=
      summable_geometric_of_lt_one hp_rpow_nonneg hp_rpow_lt
    have hprod : Summable (fun x : ℕ × ℕ => (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ x.1) * rpowMask T x.2) :=
      hgeom.mul_of_nonneg ihT (fun _ => pow_nonneg hp_rpow_nonneg _) (rpowMask_nonneg T)
    let f : ℕ → ℕ × ℕ := fun s => (s.factorization p, s / p ^ (s.factorization p))
    have hinj : Function.Injective (fun s : {s : ℕ // 0 < s} => f s.1) := by
      rintro ⟨s₁, _⟩ ⟨s₂, _⟩ heq
      simp only [f, Prod.mk.injEq] at heq
      have h1 : p ^ s₁.factorization p ∣ s₁ := Nat.ordProj_dvd s₁ p
      have h2 : p ^ s₂.factorization p ∣ s₂ := Nat.ordProj_dvd s₂ p
      ext
      calc s₁ = p ^ s₁.factorization p * (s₁ / p ^ s₁.factorization p) := (Nat.mul_div_cancel' h1).symm
        _ = p ^ s₂.factorization p * (s₂ / p ^ s₂.factorization p) :=
            congrArg₂ (· * ·) (congrArg (p ^ ·) heq.1) heq.2
        _ = s₂ := Nat.mul_div_cancel' h2
    have hsub : Summable (fun s : {s : ℕ // 0 < s} =>
        (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ (f s.1).1) * rpowMask T (f s.1).2) :=
      hprod.comp_injective hinj
    have hsub_nat : Summable (fun s : ℕ =>
        if 0 < s then (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ (f s).1) * rpowMask T (f s).2 else 0) := by
      have hind : (fun s : ℕ => if 0 < s then (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ (f s).1) * rpowMask T (f s).2 else 0) =
          Set.indicator {s : ℕ | 0 < s} (fun s => (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ (f s).1) * rpowMask T (f s).2) := by
        ext s; simp [Set.indicator]
      rw [hind, ← summable_subtype_iff_indicator]
      exact hsub
    refine Summable.of_nonneg_of_le (rpowMask_nonneg _) (fun s => ?_) hsub_nat
    change (if 0 < s ∧ ∀ q, q.Prime → q ∣ s → q ∈ insert p T then (s : ℝ) ^ (-(1 / 4 : ℝ)) else 0) ≤
      if 0 < s then (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ (f s).1) * rpowMask T (f s).2 else 0
    split_ifs with hcond hs0
    · set e := s.factorization p
      set t := s / p ^ e
      have hpe_dvd : p ^ e ∣ s := Nat.ordProj_dvd s p
      have hs_eq : s = p ^ e * t := (Nat.mul_div_cancel' hpe_dvd).symm
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun ht0 => by rw [ht0, mul_zero] at hs_eq; omega)
      have hp_ndvd_t : ¬ p ∣ t := by
        intro hpt
        have hpe1 : p ^ (e + 1) ∣ s := by
          rw [hs_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ e) hpt
        have hle := (hp_prime.pow_dvd_iff_le_factorization hcond.1.ne').1 hpe1
        omega
      have ht_cond : 0 < t ∧ ∀ q, q.Prime → q ∣ t → q ∈ T := by
        refine ⟨ht_pos, fun q hq hqt => ?_⟩
        have hqs : q ∣ s := dvd_trans hqt (Nat.div_dvd_of_dvd hpe_dvd)
        rcases Finset.mem_insert.1 (hcond.2 q hq hqs) with rfl | hqT
        · exact absurd hqt hp_ndvd_t
        · exact hqT
      have ht_val : rpowMask T t = (t : ℝ) ^ (-(1 / 4 : ℝ)) := by
        unfold rpowMask; split_ifs; rfl
      change (s : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ e) * rpowMask T t
      rw [ht_val]
      have hmul : (s : ℝ) ^ (-(1 / 4 : ℝ)) =
          (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ e) * ((t : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [hs_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
          Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg p),
          ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 4 : ℝ))) e, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm (e : ℝ)]
      exact hmul.le
    · exact absurd hcond.1 hs0
    · exact mul_nonneg (pow_nonneg hp_rpow_nonneg _) (rpowMask_nonneg T _)
    · exact le_rfl

/-- `Sval = ∑'_{s ∈ S_y, s ≥ 16} 2^{-Nat.log 16 s}` is strictly positive and finite in `ℝ≥0∞`. -/
private lemma sigma_pos_and_ne_top (y : ℕ) (hy : 2 ≤ y) :
    let Sval : ℝ≥0∞ := ∑' s : ℕ, if IsSmooth y s ∧ 16 ≤ s then ((2 : ℝ≥0∞) ^ (Nat.log 16 s))⁻¹ else 0
    0 < Sval ∧ Sval ≠ ⊤ := by
  intro Sval
  constructor
  · have h16_sm : IsSmooth y 16 := by
      refine ⟨by norm_num, fun p hp hd => ?_⟩
      have h16eq : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16eq] at hd
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd)
      omega
    have hterm : (0 : ℝ≥0∞) < (if IsSmooth y 16 ∧ 16 ≤ 16 then ((2 : ℝ≥0∞) ^ (Nat.log 16 16))⁻¹ else 0) := by
      split_ifs with h
      · exact ENNReal.inv_pos.2 (ENNReal.pow_ne_top (by norm_num))
      · exact absurd ⟨h16_sm, le_rfl⟩ h
    exact lt_of_lt_of_le hterm (le_tsum (f := fun s : ℕ => if IsSmooth y s ∧ 16 ≤ s then ((2 : ℝ≥0∞) ^ (Nat.log 16 s))⁻¹ else 0) 16)
  · have hsum_r : Summable (rpowMask (primesUpTo y)) :=
      summable_rpowMask (primesUpTo y) (fun p hp => (mem_primesUpTo.1 hp).1)
    have hsum_2 : Summable (fun s : ℕ => 2 * rpowMask (primesUpTo y) s) :=
      hsum_r.mul_left 2
    have hfin : (∑' s : ℕ, ENNReal.ofReal (2 * rpowMask (primesUpTo y) s)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => mul_nonneg (by norm_num) (rpowMask_nonneg _ s)) hsum_2]
      exact ENNReal.ofReal_ne_top
    have hle : Sval ≤ ∑' s : ℕ, ENNReal.ofReal (2 * rpowMask (primesUpTo y) s) := by
      apply tsum_le_tsum
      intro s
      dsimp only
      split_ifs with hs
      · have hcond : 0 < s ∧ ∀ p, p.Prime → p ∣ s → p ∈ primesUpTo y :=
          ⟨hs.1.1, fun p hp hd => mem_primesUpTo.2 ⟨hp, hs.1.2 p hp hd⟩⟩
        have hmask : rpowMask (primesUpTo y) s = (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
          unfold rpowMask; split_ifs; rfl
        rw [hmask]
        set k := Nat.log 16 s
        have hs_lt : s < 16 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
        have hs_lt_r : (s : ℝ) < (16 : ℝ) ^ (k + 1) := by exact_mod_cast hs_lt
        have hpow4 : ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (s : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s)]
          norm_num
        have h2k_eq : ((2 : ℝ) ^ (k + 1)) ^ 4 = (16 : ℝ) ^ (k + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hs_rpow_lt : (s : ℝ) ^ (1 / 4 : ℝ) < (2 : ℝ) ^ (k + 1) := by
          by_contra hge
          push Not at hge
          have : ((2 : ℝ) ^ (k + 1)) ^ 4 ≤ ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hge 4
          rw [hpow4, h2k_eq] at this
          linarith
        have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs.1.1
        have hinv_le : ((2 : ℝ) ^ k)⁻¹ ≤ 2 * (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hs_pos_r.le, inv_le_iff_one_le_mul₀ (by positivity)]
          have h1 : (s : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
            rw [pow_succ'] at hs_rpow_lt; exact hs_rpow_lt.le
          have hs_pos : (0 : ℝ) < (s : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hs_pos_r _
          calc (1 : ℝ) = ((s : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (s : ℝ) ^ (1 / 4 : ℝ) := (inv_mul_cancel₀ hs_pos.ne').symm
            _ ≤ ((s : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (2 * (2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs_pos.le)
            _ = 2 * ((s : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (2 : ℝ) ^ k := by ring
        calc ((2 : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) := by
              rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
              norm_num
          _ ≤ ENNReal.ofReal (2 * (s : ℝ) ^ (-(1 / 4 : ℝ))) := ENNReal.ofReal_le_ofReal hinv_le
      · exact zero_le
    exact ne_top_of_le_ne_top hfin hle

/-- Geometric tail bound in `ℝ≥0∞`:
for `k, M : ℕ`, `∑'_{j : ℕ, 1 ≤ j ∧ k ≤ M + j} (2^j)⁻¹ ≤ 2^(M+1) * (2^k)⁻¹`. -/
private lemma geom_tail_bound (k M : ℕ) :
    (∑' j : ℕ, if 1 ≤ j ∧ k ≤ M + j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0) ≤
      (2 : ℝ≥0∞) ^ (M + 1) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  let j0 := max 1 (k - M)
  have hsub : (∑' j : ℕ, if 1 ≤ j ∧ k ≤ M + j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0) ≤
      ∑' j : ℕ, if j0 ≤ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
    apply tsum_le_tsum
    intro j
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  have hshift : (∑' j : ℕ, if j0 ≤ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0) =
      ∑' t : ℕ, ((2 : ℝ≥0∞) ^ (j0 + t))⁻¹ := by
    let e : ℕ ≃ ↥({j : ℕ | j0 ≤ j}) :=
      { toFun := fun t => ⟨j0 + t, Nat.le_add_right j0 t⟩
        invFun := fun j => j.1 - j0
        left_inv := fun t => by simp
        right_inv := fun j => Subtype.ext (Nat.add_sub_of_le j.2) }
    rw [← tsum_subtype_eq_of_support_subset (s := {j : ℕ | j0 ≤ j})]
    · have h1 := (e.tsum_eq (fun x : ↥({j : ℕ | j0 ≤ j}) => if j0 ≤ x.1 then ((2 : ℝ≥0∞) ^ x.1)⁻¹ else 0)).symm
      rw [h1]
      congr 1; ext t; simp [e]
    · intro j hj
      simp only [Function.mem_support, ne_eq] at hj
      by_contra hnot
      exact hj (by split_ifs; exact absurd ‹j0 ≤ j› hnot; rfl)
  have hgeom_val : (∑' t : ℕ, ((2 : ℝ≥0∞) ^ (j0 + t))⁻¹) =
      2 * ((2 : ℝ≥0∞) ^ j0)⁻¹ := by
    have hfact : ∀ t : ℕ, ((2 : ℝ≥0∞) ^ (j0 + t))⁻¹ = ((2 : ℝ≥0∞) ^ j0)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ t) := by
      intro t
      rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
        ← ENNReal.inv_pow]
    simp_rw [hfact]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h12 : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
      have hsub2 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        have h2eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
        rw [h2eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      rw [hsub2, inv_inv]
    rw [h12, mul_comm]
  calc (∑' j : ℕ, if 1 ≤ j ∧ k ≤ M + j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0)
      ≤ 2 * ((2 : ℝ≥0∞) ^ j0)⁻¹ := by rw [← hgeom_val, ← hshift]; exact hsub
    _ ≤ (2 : ℝ≥0∞) ^ (M + 1) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
        have hkm : k ≤ M + j0 := by omega
        have hpow_le : (2 : ℝ≥0∞) ^ k ≤ (2 : ℝ≥0∞) ^ (M + j0) :=
          pow_le_pow_right₀ (by norm_num) hkm
        have hinv_le : ((2 : ℝ≥0∞) ^ (M + j0))⁻¹ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ :=
          ENNReal.inv_le_inv.2 hpow_le
        have hrew : (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j0)⁻¹ =
            (2 : ℝ≥0∞) ^ (M + 1) * ((2 : ℝ≥0∞) ^ (M + j0))⁻¹ := by
          rw [pow_add, pow_add, pow_one,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
          have hcancel : (2 : ℝ≥0∞) ^ M * ((2 : ℝ≥0∞) ^ M)⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))
          calc (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j0)⁻¹
              = (2 : ℝ≥0∞) * (1 * ((2 : ℝ≥0∞) ^ j0)⁻¹) := by simp
            _ = (2 : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ M * ((2 : ℝ≥0∞) ^ M)⁻¹) * ((2 : ℝ≥0∞) ^ j0)⁻¹) := by
                rw [hcancel]
            _ = (2 : ℝ≥0∞) ^ M * 2 * (((2 : ℝ≥0∞) ^ M)⁻¹ * ((2 : ℝ≥0∞) ^ j0)⁻¹) := by ring
        rw [hrew]
        exact mul_le_mul_right hinv_le _

/-- Certified refutation of `Erdos488.erdos_488`. -/
theorem not_erdos_488 :
    ¬ (∀ (A : Finset ℕ), A.Nonempty →
      0 ∉ A → 1 ∉ A →
      letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
      ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
        ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
          2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n) := by
  intro h488_raw
  have h488 : erdos_488_stmt := h488_raw
  let M : ℕ := 9
  let y : ℕ := 16 ^ M
  have hy : 2 ≤ y := by norm_num [y, M]
  let P : ℕ := primorial y
  let c : ℝ≥0∞ := ENNReal.ofReal ((Nat.totient P : ℝ) / (P : ℝ))
  let Sval : ℝ≥0∞ := ∑' s : ℕ, if IsSmooth y s ∧ 16 ≤ s then ((2 : ℝ≥0∞) ^ (Nat.log 16 s))⁻¹ else 0

  -- Step 1: For each j ≥ 1, c * ∑'_{s ∈ S_y, s ≥ 16^j} (1/s) ≤ 2 * |A_j| / (y * 16^j) in ℝ≥0∞
  have hstep1 : ∀ j : ℕ, 1 ≤ j →
      c * (∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s then ((s : ℝ≥0∞))⁻¹ else 0) ≤
        2 * ((smoothBand y (16 ^ j)).card : ℝ≥0∞) / ((y * 16 ^ j : ℕ) : ℝ≥0∞) := by
    intro j hj
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    apply iSup_le
    intro F
    let F' := F.filter (fun s => IsSmooth y s ∧ 16 ^ j ≤ s)
    have hF'_sum : ∑ s ∈ F, (if IsSmooth y s ∧ 16 ^ j ≤ s then ((s : ℝ≥0∞))⁻¹ else 0) =
        ∑ s ∈ F', ((s : ℝ≥0∞))⁻¹ := by
      rw [Finset.sum_filter]
    rw [hF'_sum]
    have hreal := smooth_finset_sum_le h488 hy hj F' (fun s hs => (Finset.mem_filter.1 hs).2)
    have hF'_pos : ∀ s ∈ F', (0 : ℝ) < (s : ℝ) := fun s hs =>
      by exact_mod_cast (Finset.mem_filter.1 hs).2.1.1
    have hlhs_eq : c * (∑ s ∈ F', ((s : ℝ≥0∞))⁻¹) =
        ENNReal.ofReal (((Nat.totient P : ℝ) / (P : ℝ)) * (∑ s ∈ F', (1 / (s : ℝ)))) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by positivity)]
      apply Finset.sum_congr rfl
      intro s hs
      rw [one_div, ENNReal.ofReal_inv_of_pos (hF'_pos s hs), ENNReal.ofReal_natCast]
    have hrhs_eq : 2 * ((smoothBand y (16 ^ j)).card : ℝ≥0∞) / ((y * 16 ^ j : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (2 * ((smoothBand y (16 ^ j)).card : ℝ) / ((y * 16 ^ j : ℕ) : ℝ)) := by
      have hyx_pos : (0 : ℝ) < ((y * 16 ^ j : ℕ) : ℝ) := by positivity
      rw [ENNReal.ofReal_div_of_pos hyx_pos, ENNReal.ofReal_mul (by norm_num)]
      simp
    rw [hlhs_eq, hrhs_eq]
    exact ENNReal.ofReal_le_ofReal hreal

  -- Step 2: Multiply by 8^j and sum over j ≥ 1
  have hweighted :
      (∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
        (c * (∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s then ((s : ℝ≥0∞))⁻¹ else 0)) else 0) ≤
      (∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
        (2 * ((smoothBand y (16 ^ j)).card : ℝ≥0∞) / ((y * 16 ^ j : ℕ) : ℝ≥0∞)) else 0) := by
    apply tsum_le_tsum
    intro j
    dsimp only
    split_ifs with hj
    · exact mul_le_mul_right (hstep1 j hj) _
    · exact le_rfl

  -- Step 3: Lower bound LHS ≥ c / 16 * Sval
  have hLHS : c * (16 : ℝ≥0∞)⁻¹ * Sval ≤
      ∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
        (c * (∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s then ((s : ℝ≥0∞))⁻¹ else 0)) else 0 := by
    have hrew : (∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
        (c * (∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s then ((s : ℝ≥0∞))⁻¹ else 0)) else 0) =
        c * ∑' s : ℕ, ∑' j : ℕ, if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s then
          (8 : ℝ≥0∞) ^ j * ((s : ℝ≥0∞))⁻¹ else 0 := by
      calc (∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
              (c * (∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s then ((s : ℝ≥0∞))⁻¹ else 0)) else 0)
          = ∑' j : ℕ, c * ∑' s : ℕ, if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s then
              (8 : ℝ≥0∞) ^ j * ((s : ℝ≥0∞))⁻¹ else 0 := by
            congr 1; ext j
            split_ifs with hj
            · rw [← mul_assoc, mul_comm ((8 : ℝ≥0∞) ^ j) c, mul_assoc, ← ENNReal.tsum_mul_left]
              congr 1; congr 1; ext s
              by_cases hs : IsSmooth y s ∧ 16 ^ j ≤ s <;> simp [hj, hs]
            · symm; rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro s
              split_ifs <;> first | rfl | exact absurd ‹1 ≤ j ∧ _›.1 hj
        _ = c * ∑' j : ℕ, ∑' s : ℕ, if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s then
              (8 : ℝ≥0∞) ^ j * ((s : ℝ≥0∞))⁻¹ else 0 := by rw [ENNReal.tsum_mul_left]
        _ = c * ∑' s : ℕ, ∑' j : ℕ, if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s then
              (8 : ℝ≥0∞) ^ j * ((s : ℝ≥0∞))⁻¹ else 0 := by rw [tsum_comm]
    rw [hrew, mul_assoc]
    apply mul_le_mul_right
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro s
    dsimp only
    split_ifs with hs
    · set k := Nat.log 16 s
      have hk1 : 1 ≤ k := by
        have hmono := Nat.log_mono_right (b := 16) hs.2
        have h16 : Nat.log 16 16 = 1 := by
          simpa using Nat.log_pow (by norm_num : 1 < 16) 1
        omega
      have h16k_le : 16 ^ k ≤ s := Nat.pow_log_le_self 16 hs.1.1.ne'
      have hs_lt : s < 16 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
      have hterm : (8 : ℝ≥0∞) ^ k * ((s : ℝ≥0∞))⁻¹ ≤
          ∑' j : ℕ, if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s then (8 : ℝ≥0∞) ^ j * ((s : ℝ≥0∞))⁻¹ else 0 := by
        have hcond : 1 ≤ k ∧ IsSmooth y s ∧ 16 ^ k ≤ s := ⟨hk1, hs.1, h16k_le⟩
        have hle := le_tsum (f := fun j : ℕ => if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s then (8 : ℝ≥0∞) ^ j * ((s : ℝ≥0∞))⁻¹ else 0) k
        have heqk : (if 1 ≤ k ∧ IsSmooth y s ∧ 16 ^ k ≤ s then (8 : ℝ≥0∞) ^ k * ((s : ℝ≥0∞))⁻¹ else 0) =
            (8 : ℝ≥0∞) ^ k * ((s : ℝ≥0∞))⁻¹ := by
          split_ifs; rfl
        rw [heqk] at hle
        exact hle
      refine le_trans ?_ hterm
      have hs_le_enn : (s : ℝ≥0∞) ≤ (16 : ℝ≥0∞) ^ (k + 1) := by exact_mod_cast hs_lt.le
      have hinv_le : ((16 : ℝ≥0∞) ^ (k + 1))⁻¹ ≤ ((s : ℝ≥0∞))⁻¹ := ENNReal.inv_le_inv.2 hs_le_enn
      have heq : (16 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹ = (8 : ℝ≥0∞) ^ k * ((16 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
        rw [pow_succ', show (16 : ℝ≥0∞) ^ k = (8 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k by
          rw [← mul_pow]; norm_num]
        rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
        have h8c : (8 : ℝ≥0∞) ^ k * ((8 : ℝ≥0∞) ^ k)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))
        calc (16 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹
            = 1 * ((16 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹) := by simp
          _ = ((8 : ℝ≥0∞) ^ k * ((8 : ℝ≥0∞) ^ k)⁻¹) * ((16 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹) := by
              rw [h8c]
          _ = (8 : ℝ≥0∞) ^ k * ((16 : ℝ≥0∞)⁻¹ * (((8 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹)) := by ring
      rw [heq]
      exact mul_le_mul_right hinv_le _
    · rw [mul_zero]; exact zero_le

  -- Step 4: Upper bound RHS ≤ 4 * (8^M)⁻¹ * Sval
  have hRHS : (∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
        (2 * ((smoothBand y (16 ^ j)).card : ℝ≥0∞) / ((y * 16 ^ j : ℕ) : ℝ≥0∞)) else 0) ≤
      4 * ((8 : ℝ≥0∞) ^ M)⁻¹ * Sval := by
    have hcard_tsum : ∀ j : ℕ, ((smoothBand y (16 ^ j)).card : ℝ≥0∞) =
        ∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then (1 : ℝ≥0∞) else 0 := by
      intro j
      rw [tsum_eq_sum (s := smoothBand y (16 ^ j))]
      · rw [Finset.sum_congr rfl (fun s hs => by
          have hs' := Finset.mem_filter.1 hs
          have hI := Finset.mem_Icc.1 hs'.1
          split_ifs with h; rfl; exact absurd ⟨hs'.2, hI.1, hI.2⟩ h)]
        simp
      · intro s hs
        split_ifs with h
        · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h.2.1, h.2.2⟩, h.1⟩) hs
        · rfl
    have hterm_eq : ∀ j : ℕ, (8 : ℝ≥0∞) ^ j *
        (2 * ((smoothBand y (16 ^ j)).card : ℝ≥0∞) / ((y * 16 ^ j : ℕ) : ℝ≥0∞)) =
        (2 : ℝ≥0∞) * ((y : ℝ≥0∞))⁻¹ * ∑' s : ℕ,
          if IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
      intro j
      have hy_ne0 : (y : ℝ≥0∞) ≠ 0 := by positivity
      have hy_netop : (y : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top y
      have h16j : ((16 ^ j : ℕ) : ℝ≥0∞) = (8 : ℝ≥0∞) ^ j * (2 : ℝ≥0∞) ^ j := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      rw [hcard_tsum j, div_eq_mul_inv, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl hy_ne0) (Or.inl hy_netop), h16j,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
      have h8c : (8 : ℝ≥0∞) ^ j * ((8 : ℝ≥0∞) ^ j)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))
      have hmul_out : (8 : ℝ≥0∞) ^ j * (2 * (∑' s : ℕ,
            if IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then (1 : ℝ≥0∞) else 0) *
            ((y : ℝ≥0∞)⁻¹ * (((8 : ℝ≥0∞) ^ j)⁻¹ * ((2 : ℝ≥0∞) ^ j)⁻¹))) =
          (2 * (y : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ j)⁻¹) *
            ∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then (1 : ℝ≥0∞) else 0 := by
        calc _ = ((8 : ℝ≥0∞) ^ j * ((8 : ℝ≥0∞) ^ j)⁻¹) *
              (2 * (y : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ j)⁻¹) *
              ∑' s : ℕ, if IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then (1 : ℝ≥0∞) else 0 := by ring
          _ = _ := by rw [h8c, one_mul]
      rw [hmul_out, mul_assoc, ← ENNReal.tsum_mul_left]
      congr 1; congr 1; ext s
      split_ifs <;> simp
    have hrew : (∑' j : ℕ, if 1 ≤ j then (8 : ℝ≥0∞) ^ j *
          (2 * ((smoothBand y (16 ^ j)).card : ℝ≥0∞) / ((y * 16 ^ j : ℕ) : ℝ≥0∞)) else 0) =
        (2 * (y : ℝ≥0∞)⁻¹) * ∑' s : ℕ, ∑' j : ℕ,
          if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
      simp_rw [hterm_eq]
      calc (∑' j : ℕ, if 1 ≤ j then (2 * (y : ℝ≥0∞)⁻¹) * ∑' s : ℕ,
              if IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 else 0)
          = ∑' j : ℕ, (2 * (y : ℝ≥0∞)⁻¹) * ∑' s : ℕ,
              if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
            congr 1; ext j
            split_ifs with hj
            · congr 1; congr 1; ext s
              by_cases hs : IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j <;> simp [hj, hs]
            · symm; rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro s
              split_ifs <;> first | rfl | exact absurd ‹1 ≤ j ∧ _›.1 hj
        _ = (2 * (y : ℝ≥0∞)⁻¹) * ∑' j : ℕ, ∑' s : ℕ,
              if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
            rw [ENNReal.tsum_mul_left]
        _ = (2 * (y : ℝ≥0∞)⁻¹) * ∑' s : ℕ, ∑' j : ℕ,
              if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
            rw [tsum_comm]
    rw [hrew]
    have hinner : ∀ s : ℕ,
        (∑' j : ℕ, if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0) ≤
        (2 : ℝ≥0∞) ^ (M + 1) * (if IsSmooth y s ∧ 16 ≤ s then ((2 : ℝ≥0∞) ^ (Nat.log 16 s))⁻¹ else 0) := by
      intro s
      split_ifs with hs
      · refine le_trans ?_ (geom_tail_bound (Nat.log 16 s) M)
        apply tsum_le_tsum
        intro j
        dsimp only
        split_ifs with hcond h2
        · exact le_rfl
        · have hk_le : Nat.log 16 s ≤ M + j := by
            have h16k : 16 ^ Nat.log 16 s ≤ 16 ^ (M + j) := by
              calc 16 ^ Nat.log 16 s ≤ s := Nat.pow_log_le_self 16 hs.1.1.ne'
                _ ≤ y * 16 ^ j := hcond.2.2.2
                _ = 16 ^ (M + j) := by simp [y, pow_add]
            exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 16)).1 h16k
          exact absurd ⟨hcond.1, hk_le⟩ h2
        · exact zero_le
        · exact le_rfl
      · rw [mul_zero, nonpos_iff_eq_zero, tsum_eq_zero_iff]
        intro j
        split_ifs with h
        · have h16s : 16 ≤ s :=
            le_trans (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 16) h.1) h.2.2.1
          exact absurd ⟨h.2.1, h16s⟩ hs
        · rfl
    have hstep_sum :
        ((2 * (y : ℝ≥0∞)⁻¹) * (∑' s : ℕ, ∑' j : ℕ,
            if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0)) ≤
        ((2 * (y : ℝ≥0∞)⁻¹) * (∑' s : ℕ,
            (2 : ℝ≥0∞) ^ (M + 1) * (if IsSmooth y s ∧ 16 ≤ s then ((2 : ℝ≥0∞) ^ (Nat.log 16 s))⁻¹ else 0))) :=
      mul_le_mul_right (tsum_le_tsum hinner) _
    have hconst_eq : (2 * (y : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (M + 1)) = 4 * ((8 : ℝ≥0∞) ^ M)⁻¹ := by
      have hy_eq : (y : ℝ≥0∞) = (8 : ℝ≥0∞) ^ M * (2 : ℝ≥0∞) ^ M := by
        have h1 : y = 8 ^ M * 2 ^ M := by rw [← mul_pow]; rfl
        rw [h1, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; norm_num
      have h2c : (2 : ℝ≥0∞) ^ M * ((2 : ℝ≥0∞) ^ M)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))
      have h2m1 : (2 : ℝ≥0∞) ^ (M + 1) = 2 * (2 : ℝ≥0∞) ^ M := by rw [pow_succ']
      rw [hy_eq, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))), h2m1]
      calc 2 * (((8 : ℝ≥0∞) ^ M)⁻¹ * ((2 : ℝ≥0∞) ^ M)⁻¹) * (2 * (2 : ℝ≥0∞) ^ M)
          = (2 * 2) * ((8 : ℝ≥0∞) ^ M)⁻¹ * ((2 : ℝ≥0∞) ^ M * ((2 : ℝ≥0∞) ^ M)⁻¹) := by ring
        _ = 4 * ((8 : ℝ≥0∞) ^ M)⁻¹ := by rw [h2c, mul_one]; norm_num
    calc ((2 * (y : ℝ≥0∞)⁻¹) * (∑' s : ℕ, ∑' j : ℕ,
            if 1 ≤ j ∧ IsSmooth y s ∧ 16 ^ j ≤ s ∧ s ≤ y * 16 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0))
        ≤ ((2 * (y : ℝ≥0∞)⁻¹) * (∑' s : ℕ,
            (2 : ℝ≥0∞) ^ (M + 1) * (if IsSmooth y s ∧ 16 ≤ s then ((2 : ℝ≥0∞) ^ (Nat.log 16 s))⁻¹ else 0))) :=
          hstep_sum
      _ = (2 * (y : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (M + 1)) * Sval := by
          rw [ENNReal.tsum_mul_left]; ring
      _ = 4 * ((8 : ℝ≥0∞) ^ M)⁻¹ * Sval := by rw [hconst_eq]

  -- Step 5: Cancel 0 < Sval < ⊤ and derive contradiction at M = 9
  have hchain : c * (16 : ℝ≥0∞)⁻¹ * Sval ≤ 4 * ((8 : ℝ≥0∞) ^ M)⁻¹ * Sval :=
    le_trans hLHS (le_trans hweighted hRHS)
  obtain ⟨hS_pos, hS_top⟩ := sigma_pos_and_ne_top y hy
  have hc_le : c * (16 : ℝ≥0∞)⁻¹ ≤ 4 * ((8 : ℝ≥0∞) ^ M)⁻¹ := by
    rw [mul_comm (c * (16 : ℝ≥0∞)⁻¹) Sval, mul_comm (4 * ((8 : ℝ≥0∞) ^ M)⁻¹) Sval] at hchain
    exact (ENNReal.mul_le_mul_iff_right hS_pos.ne' hS_top).1 hchain
  have hc_le' : c ≤ 64 * ((8 : ℝ≥0∞) ^ M)⁻¹ := by
    calc c = c * (16 : ℝ≥0∞)⁻¹ * 16 := by
            rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 4 * ((8 : ℝ≥0∞) ^ M)⁻¹ * 16 := mul_le_mul_left hc_le 16
      _ = 64 * ((8 : ℝ≥0∞) ^ M)⁻¹ := by ring
  have hc_pos_r : (0 : ℝ) < (Nat.totient P : ℝ) / (P : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.2 (primorial_pos y)) (by exact_mod_cast primorial_pos y)
  have hc_gt : ENNReal.ofReal ((1 : ℝ) / (4 * 4 ^ 9 : ℝ)) < c :=
    (ENNReal.ofReal_lt_ofReal_iff hc_pos_r).2 totient_primorial_gt
  have hbad : ENNReal.ofReal ((1 : ℝ) / (4 * 4 ^ 9 : ℝ)) < 64 * ((8 : ℝ≥0∞) ^ M)⁻¹ :=
    lt_of_lt_of_le hc_gt hc_le'
  have hrhs_ofReal : 64 * ((8 : ℝ≥0∞) ^ M)⁻¹ = ENNReal.ofReal ((64 : ℝ) / (8 ^ 9 : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), div_eq_mul_inv]
    norm_num [M]
  rw [hrhs_ofReal] at hbad
  have hbad_r : (1 : ℝ) / (4 * 4 ^ 9 : ℝ) < (64 : ℝ) / (8 ^ 9 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hbad
  norm_num at hbad_r

end Erdos488

#print axioms Erdos488.not_erdos_488
