import Mathlib.Algebra.Group.Indicator
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

/-!
# Bridge: Mordell's Theorem on Sums of Two Cubes (`ErdosProblems/829.lean`)

Proves `Erdos829.variants.mordell` using 100% pure Mathlib:
`limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop = (⊤ : ℕ∞)`.

## Proof Overview
We iterate the tangent map on the cubic curve `a^3 + b^3 = 9 c^3` in primitive integer
coordinates `(a_n, b_n, c_n)` starting from `(2, 1, 1)`:
- `a' = ± a (a^3 + 2 b^3)`, `b' = ∓ b (2 a^3 + b^3)`, `c' = c |a^3 - b^3|`.
- We preserve `a^3 + b^3 = 9 c^3`, `0 < c`, and `Int.gcd a b = 1` at every step (no prime,
  not even `3`, can divide both `a'` and `b'`).
- Consequently `a_n ≠ 0`, `b_n ≠ 0`, `a_n ≠ b_n`, and `2 * c_n ≤ c_{n+1}`, so the reduced
  denominators `c_n` of `a_n / c_n` are strictly increasing.
- Whenever `(a_n, b_n)` has mixed signs with ratio `s = min(|a_n/b_n|, |b_n/a_n|) ∈ (0, 1)`,
  either `2 s^3 < 1` (so the next step has `a_{n+1} > 0` and `b_{n+1} > 0`) or `2 s^3 > 1`
  (so `1 - s_{n+1} > 2 (1 - s_n)`). Hence infinitely many steps have `a_n > 0` and `b_n > 0`.
- Clearing denominators across `K` distinct positive solutions yields `M = 9 L^3 ≥ N₀`
  with at least `K` distinct ordered representations as a sum of two cubes.
-/

namespace BridgeErdos829Mordell

open Finset Set Filter

section LocalDefs

noncomputable def indicatorOne {α R : Type*} [One R] [Zero R] (A : Set α) : α → R :=
  Set.indicator A (fun _ ↦ 1)

def sumConv {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2

noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ :=
  sumConv (indicatorOne A) (indicatorOne A)

open Classical in
private lemma sumRep_def' (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((Finset.antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
  simp only [sumRep, sumConv, indicatorOne, Set.indicator, mul_ite, mul_one, mul_zero]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2]

end LocalDefs

namespace Erdos829

def cubes : Set ℕ := {n | ∃ k, k ^ 3 = n}

/-! ### 1. Primitive tangent iteration on `a^3 + b^3 = 9 c^3` -/

private structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

private def stepTriple (t : Triple) : Triple :=
  if t.b < t.a then
    ⟨t.a * (t.a ^ 3 + 2 * t.b ^ 3), -t.b * (2 * t.a ^ 3 + t.b ^ 3), t.c * (t.a ^ 3 - t.b ^ 3)⟩
  else
    ⟨-t.a * (t.a ^ 3 + 2 * t.b ^ 3), t.b * (2 * t.a ^ 3 + t.b ^ 3), t.c * (t.b ^ 3 - t.a ^ 3)⟩

private def seq : ℕ → Triple
  | 0 => ⟨2, 1, 1⟩
  | n + 1 => stepTriple (seq n)

private lemma cube_ne_zero_and_ne {a b c : ℤ} (heq : a ^ 3 + b ^ 3 = 9 * c ^ 3)
    (_hc : 0 < c) (hcop : Int.gcd a b = 1) :
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ 2 ≤ |a ^ 3 - b ^ 3| := by
  have ha0 : a ≠ 0 := by
    intro h0
    subst h0
    have hgb : b.natAbs = 1 := by simpa using hcop
    have hb1 : b = 1 ∨ b = -1 := Int.natAbs_eq_iff.mp hgb
    rcases hb1 with rfl | rfl <;> omega
  have hb0 : b ≠ 0 := by
    intro h0
    subst h0
    have hga : a.natAbs = 1 := by simpa using hcop
    have ha1 : a = 1 ∨ a = -1 := Int.natAbs_eq_iff.mp hga
    rcases ha1 with rfl | rfl <;> omega
  have hab : a ≠ b := by
    intro h0
    subst h0
    have hga : a.natAbs = 1 := by simpa using hcop
    have ha1 : a = 1 ∨ a = -1 := Int.natAbs_eq_iff.mp hga
    rcases ha1 with rfl | rfl <;> omega
  have hdiff2 : 2 ≤ |a ^ 3 - b ^ 3| := by
    by_contra hlt
    push Not at hlt
    have hcube_ne : a ^ 3 ≠ b ^ 3 := by
      intro h3
      have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hab (sub_eq_zero.mp h1)
      · have hpos : 0 < 4 * (a ^ 2 + a * b + b ^ 2) := by
          have : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
          rw [this]
          have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
          nlinarith [sq_nonneg (2 * a + b)]
        linarith
    have h1 : a ^ 3 - b ^ 3 = 1 ∨ a ^ 3 - b ^ 3 = -1 := by
      have hne0 : a ^ 3 - b ^ 3 ≠ 0 := sub_ne_zero.mpr hcube_ne
      have habs : -(1 : ℤ) ≤ a ^ 3 - b ^ 3 ∧ a ^ 3 - b ^ 3 ≤ 1 := abs_le.mp (by omega)
      omega
    -- If |a^3 - b^3| = 1 with a, b ≠ 0, then |a - b| ∣ 1 and |a^2 + a b + b^2| = 1, impossible
    have hfac1 : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
    have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by
      have : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
      nlinarith [sq_nonneg (2 * a + b)]
    have hge2 : 2 ≤ a ^ 2 + a * b + b ^ 2 := by
      by_contra hlt2
      have hq1 : a ^ 2 + a * b + b ^ 2 = 1 := by omega
      have h3b : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by nlinarith
      have hb2 : 1 ≤ b ^ 2 := by
        have := sq_pos_of_ne_zero hb0; omega
      have hb2_eq : b ^ 2 = 1 := by nlinarith [sq_nonneg (2 * a + b)]
      have h2ab : (2 * a + b) ^ 2 = 1 := by linarith
      have hb_cases : b = 1 ∨ b = -1 := by
        rcases eq_or_eq_neg_of_sq_eq_sq b 1 (by simpa using hb2_eq) with h | h <;> simp [h]
      rcases hb_cases with rfl | rfl
      · have : 2 * a + 1 = 1 ∨ 2 * a + 1 = -1 := by
          rcases eq_or_eq_neg_of_sq_eq_sq (2 * a + 1) 1 (by simpa using h2ab) with h | h <;> simp [h]
        rcases this with h | h
        · exact ha0 (by omega)
        · have ha_neg : a = -1 := by omega
          subst ha_neg
          omega
      · have : 2 * a + -1 = 1 ∨ 2 * a + -1 = -1 := by
          rcases eq_or_eq_neg_of_sq_eq_sq (2 * a + -1) 1 (by simpa using h2ab) with h | h <;> simp [h]
        rcases this with h | h
        · have ha_pos : a = 1 := by omega
          subst ha_pos
          omega
        · exact ha0 (by omega)
    rcases h1 with h1 | h1
    · have hab_pos : 0 < a - b := by nlinarith
      nlinarith
    · have hab_neg : a - b < 0 := by nlinarith
      nlinarith
  exact ⟨ha0, hb0, hab, hdiff2⟩

private lemma gcd_step {a b c : ℤ} (heq : a ^ 3 + b ^ 3 = 9 * c ^ 3) (hcop : Int.gcd a b = 1) :
    Int.gcd (a * (a ^ 3 + 2 * b ^ 3)) (b * (2 * a ^ 3 + b ^ 3)) = 1 := by
  by_contra hne
  have hg_pos : 0 < Int.gcd (a * (a ^ 3 + 2 * b ^ 3)) (b * (2 * a ^ 3 + b ^ 3)) := by
    by_contra h0
    have h0' : Int.gcd (a * (a ^ 3 + 2 * b ^ 3)) (b * (2 * a ^ 3 + b ^ 3)) = 0 := by omega
    rw [Int.gcd_eq_zero_iff] at h0'
    obtain ⟨h1, h2⟩ := h0'
    -- If both are 0, then a = 0 or a^3 + 2b^3 = 0, and b = 0 or 2a^3 + b^3 = 0
    have h3 : (a * (a ^ 3 + 2 * b ^ 3)) = 0 := h1
    have h4 : (b * (2 * a ^ 3 + b ^ 3)) = 0 := h2
    rcases mul_eq_zero.mp h3 with rfl | ha3 <;> rcases mul_eq_zero.mp h4 with rfl | hb3
    · simp at hcop
    · simp at hcop
      have hb1 : b = 1 ∨ b = -1 := Int.natAbs_eq_iff.mp hcop
      rcases hb1 with rfl | rfl <;> omega
    · simp at hcop
      have ha1 : a = 1 ∨ a = -1 := Int.natAbs_eq_iff.mp hcop
      rcases ha1 with rfl | rfl <;> omega
    · have : 3 * a ^ 3 = 0 := by linarith
      have : a = 0 := by
        have h' : a ^ 3 = 0 := by omega
        exact eq_zero_of_pow_eq_zero h'
      subst this
      have : b ^ 3 = 0 := by omega
      have : b = 0 := eq_zero_of_pow_eq_zero this
      subst this
      simp at hcop
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : (p : ℤ) ∣ a * (a ^ 3 + 2 * b ^ 3) :=
    dvd_trans (Int.ofNat_dvd.mpr hpdvd) (Int.gcd_dvd_left _ _)
  have hpb : (p : ℤ) ∣ b * (2 * a ^ 3 + b ^ 3) :=
    dvd_trans (Int.ofNat_dvd.mpr hpdvd) (Int.gcd_dvd_right _ _)
  have hnot_both : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
    rintro ⟨ha, hb⟩
    have hdiv1 : p ∣ Int.gcd a b := Int.dvd_gcd ha hb
    rw [hcop] at hdiv1
    exact hp.not_dvd_one hdiv1
  have hpa1 : (p : ℤ) ∣ a ^ 3 + 2 * b ^ 3 := by
    rcases hpZ.dvd_or_dvd hpa with ha | ha'
    · exfalso
      rcases hpZ.dvd_or_dvd hpb with hb | hb'
      · exact hnot_both ⟨ha, hb⟩
      · have hpb3 : (p : ℤ) ∣ b ^ 3 := by
          have : b ^ 3 = (2 * a ^ 3 + b ^ 3) - 2 * a * a ^ 2 := by ring
          rw [this]
          exact dvd_sub hb' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) _)
        exact hnot_both ⟨ha, hpZ.dvd_of_dvd_pow hpb3⟩
    · exact ha'
  have hpb1 : (p : ℤ) ∣ 2 * a ^ 3 + b ^ 3 := by
    rcases hpZ.dvd_or_dvd hpb with hb | hb'
    · exfalso
      have hpa3 : (p : ℤ) ∣ a ^ 3 := by
        have : a ^ 3 = (a ^ 3 + 2 * b ^ 3) - 2 * b * b ^ 2 := by ring
        rw [this]
        exact dvd_sub hpa1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb 2) _)
      exact hnot_both ⟨hpZ.dvd_of_dvd_pow hpa3, hb⟩
    · exact hb'
  have hp3a : (p : ℤ) ∣ 3 * a ^ 3 := by
    have : 3 * a ^ 3 = 2 * (2 * a ^ 3 + b ^ 3) - (a ^ 3 + 2 * b ^ 3) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hpb1 2) hpa1
  have hp3b : (p : ℤ) ∣ 3 * b ^ 3 := by
    have : 3 * b ^ 3 = 2 * (a ^ 3 + 2 * b ^ 3) - (2 * a ^ 3 + b ^ 3) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hpa1 2) hpb1
  have hp3 : (p : ℤ) ∣ 3 := by
    rcases hpZ.dvd_or_dvd hp3a with h3 | ha3
    · exact h3
    · rcases hpZ.dvd_or_dvd hp3b with h3 | hb3
      · exact h3
      · exact absurd ⟨hpZ.dvd_of_dvd_pow ha3, hpZ.dvd_of_dvd_pow hb3⟩ hnot_both
  have hp_eq3 : p = 3 := by
    have hnat : p ∣ 3 := Int.ofNat_dvd.mp hp3
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hnat
  subst hp_eq3
  have h3_b3 : (3 : ℤ) ∣ b ^ 3 := by
    have : b ^ 3 = (a ^ 3 + 2 * b ^ 3) - 9 * c ^ 3 := by linarith
    rw [this]
    exact dvd_sub hpa1 ⟨3 * c ^ 3, by ring⟩
  have h3_b : (3 : ℤ) ∣ b := hpZ.dvd_of_dvd_pow h3_b3
  have h3_a3 : (3 : ℤ) ∣ a ^ 3 := by
    have : a ^ 3 = 9 * c ^ 3 - b ^ 3 := by linarith
    rw [this]
    exact dvd_sub ⟨3 * c ^ 3, by ring⟩ h3_b3
  have h3_a : (3 : ℤ) ∣ a := hpZ.dvd_of_dvd_pow h3_a3
  exact hnot_both ⟨h3_a, h3_b⟩

private lemma seq_inv (n : ℕ) :
    (seq n).a ^ 3 + (seq n).b ^ 3 = 9 * (seq n).c ^ 3 ∧
    0 < (seq n).c ∧
    Int.gcd (seq n).a (seq n).b = 1 := by
  induction n with
  | zero =>
    refine ⟨by norm_num [seq], by norm_num [seq], by decide⟩
  | succ n ih =>
    obtain ⟨heq, hc, hcop⟩ := ih
    obtain ⟨ha0, hb0, hab, hdiff2⟩ := cube_ne_zero_and_ne heq hc hcop
    dsimp only [seq, stepTriple]
    split_ifs with hba
    · refine ⟨?_, ?_, ?_⟩
      · linear_combination ((seq n).a ^ 3 - (seq n).b ^ 3) ^ 3 * heq
      · have hcube_lt : (seq n).b ^ 3 < (seq n).a ^ 3 := by
          have hsub : 0 < (seq n).a - (seq n).b := by omega
          have hpos : 0 < (seq n).a ^ 2 + (seq n).a * (seq n).b + (seq n).b ^ 2 := by
            have : 4 * ((seq n).a ^ 2 + (seq n).a * (seq n).b + (seq n).b ^ 2) =
                (2 * (seq n).a + (seq n).b) ^ 2 + 3 * (seq n).b ^ 2 := by ring
            nlinarith [sq_nonneg (2 * (seq n).a + (seq n).b), sq_pos_of_ne_zero hb0]
          have : (seq n).a ^ 3 - (seq n).b ^ 3 =
              ((seq n).a - (seq n).b) * ((seq n).a ^ 2 + (seq n).a * (seq n).b + (seq n).b ^ 2) := by
            ring
          nlinarith
        nlinarith
      · rw [neg_mul, Int.gcd_neg]
        exact gcd_step heq hcop
    · refine ⟨?_, ?_, ?_⟩
      · linear_combination ((seq n).b ^ 3 - (seq n).a ^ 3) ^ 3 * heq
      · have hcube_lt : (seq n).a ^ 3 < (seq n).b ^ 3 := by
          have hsub : 0 < (seq n).b - (seq n).a := by omega
          have hpos : 0 < (seq n).b ^ 2 + (seq n).b * (seq n).a + (seq n).a ^ 2 := by
            have : 4 * ((seq n).b ^ 2 + (seq n).b * (seq n).a + (seq n).a ^ 2) =
                (2 * (seq n).b + (seq n).a) ^ 2 + 3 * (seq n).a ^ 2 := by ring
            nlinarith [sq_nonneg (2 * (seq n).b + (seq n).a), sq_pos_of_ne_zero ha0]
          have : (seq n).b ^ 3 - (seq n).a ^ 3 =
              ((seq n).b - (seq n).a) * ((seq n).b ^ 2 + (seq n).b * (seq n).a + (seq n).a ^ 2) := by
            ring
          nlinarith
        nlinarith
      · rw [neg_mul, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]
        exact gcd_step heq hcop

private lemma seq_c_grow (n : ℕ) : 2 * (seq n).c ≤ (seq (n + 1)).c := by
  obtain ⟨heq, hc, hcop⟩ := seq_inv n
  obtain ⟨ha0, hb0, hab, hdiff2⟩ := cube_ne_zero_and_ne heq hc hcop
  dsimp only [seq, stepTriple]
  split_ifs with hba
  · have hpos : 0 ≤ (seq n).a ^ 3 - (seq n).b ^ 3 := by
      have hsub : 0 < (seq n).a - (seq n).b := by omega
      have hq : 0 < (seq n).a ^ 2 + (seq n).a * (seq n).b + (seq n).b ^ 2 := by
        have : 4 * ((seq n).a ^ 2 + (seq n).a * (seq n).b + (seq n).b ^ 2) =
            (2 * (seq n).a + (seq n).b) ^ 2 + 3 * (seq n).b ^ 2 := by ring
        nlinarith [sq_nonneg (2 * (seq n).a + (seq n).b), sq_pos_of_ne_zero hb0]
      nlinarith
    rw [abs_of_nonneg hpos] at hdiff2
    nlinarith
  · have hneg : (seq n).a ^ 3 - (seq n).b ^ 3 ≤ 0 := by
      have hsub : 0 < (seq n).b - (seq n).a := by omega
      have hq : 0 < (seq n).b ^ 2 + (seq n).b * (seq n).a + (seq n).a ^ 2 := by
        have : 4 * ((seq n).b ^ 2 + (seq n).b * (seq n).a + (seq n).a ^ 2) =
            (2 * (seq n).b + (seq n).a) ^ 2 + 3 * (seq n).a ^ 2 := by ring
        nlinarith [sq_nonneg (2 * (seq n).b + (seq n).a), sq_pos_of_ne_zero ha0]
      nlinarith
    rw [abs_of_nonpos hneg] at hdiff2
    nlinarith

private lemma seq_c_strictMono : StrictMono (fun n => (seq n).c) :=
  strictMono_nat_of_lt_succ fun n => by
    have h1 := seq_c_grow n
    have h2 := (seq_inv n).2.1
    omega

private lemma seq_c_ge_pow (n : ℕ) : (2 : ℤ) ^ n ≤ (seq n).c := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    have h := seq_c_grow n
    rw [pow_succ']
    linarith

private lemma seq_gcd_ac (n : ℕ) : Int.gcd (seq n).a (seq n).c = 1 := by
  obtain ⟨heq, hc, hcop⟩ := seq_inv n
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : (p : ℤ) ∣ (seq n).a :=
    dvd_trans (Int.ofNat_dvd.mpr hpdvd) (Int.gcd_dvd_left _ _)
  have hpc : (p : ℤ) ∣ (seq n).c :=
    dvd_trans (Int.ofNat_dvd.mpr hpdvd) (Int.gcd_dvd_right _ _)
  have hpb3 : (p : ℤ) ∣ (seq n).b ^ 3 := by
    have : (seq n).b ^ 3 = 9 * (seq n).c ^ 3 - (seq n).a ^ 3 := by linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpc (by norm_num)) 9) (dvd_pow hpa (by norm_num))
  have hpb : (p : ℤ) ∣ (seq n).b := hpZ.dvd_of_dvd_pow hpb3
  have hdiv1 : p ∣ Int.gcd (seq n).a (seq n).b := Int.dvd_gcd hpa hpb
  rw [hcop] at hdiv1
  exact hp.not_dvd_one hdiv1

private lemma seq_rat_inj : Function.Injective (fun n => ((seq n).a : ℚ) / ((seq n).c : ℚ)) := by
  intro m n hEq
  have hcm : 0 < (seq m).c := (seq_inv m).2.1
  have hcn : 0 < (seq n).c := (seq_inv n).2.1
  have hcm_ne : ((seq m).c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hcn_ne : ((seq n).c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hcross_q : ((seq m).a : ℚ) * ((seq n).c : ℚ) = ((seq n).a : ℚ) * ((seq m).c : ℚ) := by
    field_simp [hcm_ne, hcn_ne] at hEq
    linarith
  have hcross : (seq m).a * (seq n).c = (seq n).a * (seq m).c := by exact_mod_cast hcross_q
  have hcop_m : IsCoprime (seq m).a (seq m).c := Int.isCoprime_iff_gcd_eq_one.mpr (seq_gcd_ac m)
  have hcop_n : IsCoprime (seq n).a (seq n).c := Int.isCoprime_iff_gcd_eq_one.mpr (seq_gcd_ac n)
  have hdvd1 : (seq m).c ∣ (seq n).c :=
    hcop_m.symm.dvd_of_dvd_mul_left ⟨(seq n).a, by linarith⟩
  have hdvd2 : (seq n).c ∣ (seq m).c :=
    hcop_n.symm.dvd_of_dvd_mul_left ⟨(seq m).a, by linarith⟩
  have hceq : (seq m).c = (seq n).c :=
    Int.eq_of_associated_of_nonneg (associated_of_dvd_dvd hdvd1 hdvd2) (by omega) (by omega)
  exact seq_c_strictMono.injective hceq

/-! ### 2. Infinitely many indices have `0 < (seq n).a ∧ 0 < (seq n).b` -/

private noncomputable def ratio (n : ℕ) : ℝ :=
  if 0 < (seq n).a then -((seq n).b : ℝ) / ((seq n).a : ℝ)
  else -((seq n).a : ℝ) / ((seq n).b : ℝ)

private lemma seq_pos_or_mixed (n : ℕ) :
    (0 < (seq n).a ∧ 0 < (seq n).b) ∨
    (0 < (seq n).a ∧ (seq n).b < 0) ∨
    ((seq n).a < 0 ∧ 0 < (seq n).b) := by
  obtain ⟨heq, hc, hcop⟩ := seq_inv n
  obtain ⟨ha0, hb0, _, _⟩ := cube_ne_zero_and_ne heq hc hcop
  by_cases ha : 0 < (seq n).a <;> by_cases hb : 0 < (seq n).b
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr (Or.inl ⟨ha, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, hb⟩)
  · exfalso
    have ha_neg : (seq n).a < 0 := by omega
    have hb_neg : (seq n).b < 0 := by omega
    have ha3 : (seq n).a ^ 3 < 0 := by nlinarith [sq_pos_of_ne_zero ha0]
    have hb3 : (seq n).b ^ 3 < 0 := by nlinarith [sq_pos_of_ne_zero hb0]
    have hc3 : 0 < (seq n).c ^ 3 := by nlinarith [sq_pos_of_ne_zero (by omega : (seq n).c ≠ 0)]
    linarith

private lemma mixed_step (n : ℕ)
    (hmix : ¬ (0 < (seq n).a ∧ 0 < (seq n).b)) :
    0 < ratio n ∧ ratio n < 1 ∧
      ((0 < (seq (n + 1)).a ∧ 0 < (seq (n + 1)).b) ∨
        2 * (1 - ratio n) < 1 - ratio (n + 1)) := by
  obtain ⟨heq, hc, hcop⟩ := seq_inv n
  obtain ⟨ha0, hb0, hab, _⟩ := cube_ne_zero_and_ne heq hc hcop
  obtain ⟨heq1, hc1, hcop1⟩ := seq_inv (n + 1)
  obtain ⟨ha1_0, hb1_0, _, _⟩ := cube_ne_zero_and_ne heq1 hc1 hcop1
  have hc3_pos : 0 < (seq n).c ^ 3 := by nlinarith [sq_pos_of_ne_zero (by omega : (seq n).c ≠ 0)]
  have hsum_pos : 0 < (seq n).a ^ 3 + (seq n).b ^ 3 := by linarith
  rcases seq_pos_or_mixed n with hpos | ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · exact absurd hpos hmix
  · -- Case 1: a > 0, b < 0, so b < a and ratio n = -b / a ∈ (0, 1)
    have hba : (seq n).b < (seq n).a := by omega
    have haR : (0 : ℝ) < (seq n).a := by exact_mod_cast ha_pos
    have hbR : ((seq n).b : ℝ) < 0 := by exact_mod_cast hb_neg
    have hsumR : (0 : ℝ) < ((seq n).a : ℝ) ^ 3 + ((seq n).b : ℝ) ^ 3 := by exact_mod_cast hsum_pos
    have hs_eq : ratio n = -((seq n).b : ℝ) / ((seq n).a : ℝ) := by
      simp [ratio, ha_pos]
    have hs_pos : 0 < ratio n := by
      rw [hs_eq]; exact div_pos (by linarith) haR
    have hs3_lt1 : (ratio n) ^ 3 < 1 := by
      rw [hs_eq, div_pow]
      rw [div_lt_one (pow_pos haR 3)]
      have : (-((seq n).b : ℝ)) ^ 3 = -(((seq n).b : ℝ) ^ 3) := by ring
      linarith
    have hs_lt1 : ratio n < 1 := by
      by_contra hge
      push Not at hge
      have : 1 ≤ (ratio n) ^ 3 := one_le_pow₀ hge
      linarith
    have ha1_eq : (seq (n + 1)).a = (seq n).a * ((seq n).a ^ 3 + 2 * (seq n).b ^ 3) := by
      simp [seq, stepTriple, hba]
    have hb1_eq : (seq (n + 1)).b = -(seq n).b * (2 * (seq n).a ^ 3 + (seq n).b ^ 3) := by
      simp [seq, stepTriple, hba]
    have hb1_pos : 0 < (seq (n + 1)).b := by
      rw [hb1_eq]
      have h2ab : 0 < 2 * (seq n).a ^ 3 + (seq n).b ^ 3 := by
        have ha3 : 0 < (seq n).a ^ 3 := by nlinarith [sq_pos_of_ne_zero ha0]
        linarith
      nlinarith
    refine ⟨hs_pos, hs_lt1, ?_⟩
    by_cases ha1_pos : 0 < (seq (n + 1)).a
    · exact Or.inl ⟨ha1_pos, hb1_pos⟩
    · right
      have ha1_neg : (seq (n + 1)).a < 0 := by omega
      have hs1_eq : ratio (n + 1) = -((seq (n + 1)).a : ℝ) / ((seq (n + 1)).b : ℝ) := by
        simp [ratio, ha1_pos]
      have hs1_formula : ratio (n + 1) =
          (2 * (ratio n) ^ 3 - 1) / (ratio n * (2 - (ratio n) ^ 3)) := by
        rw [hs1_eq, hs_eq]
        have ha1R : ((seq (n + 1)).a : ℝ) =
            ((seq n).a : ℝ) * (((seq n).a : ℝ) ^ 3 + 2 * ((seq n).b : ℝ) ^ 3) := by
          exact_mod_cast ha1_eq
        have hb1R : ((seq (n + 1)).b : ℝ) =
            -((seq n).b : ℝ) * (2 * ((seq n).a : ℝ) ^ 3 + ((seq n).b : ℝ) ^ 3) := by
          exact_mod_cast hb1_eq
        rw [ha1R, hb1R]
        have hb1_ne : -((seq n).b : ℝ) * (2 * ((seq n).a : ℝ) ^ 3 + ((seq n).b : ℝ) ^ 3) ≠ 0 := by
          have : (0 : ℝ) < ((seq (n + 1)).b : ℝ) := by exact_mod_cast hb1_pos
          linarith
        have hden_ne : (-((seq n).b : ℝ) / ((seq n).a : ℝ)) *
            (2 - (-((seq n).b : ℝ) / ((seq n).a : ℝ)) ^ 3) ≠ 0 := by
          have h1 : 0 < -((seq n).b : ℝ) / ((seq n).a : ℝ) := by rw [← hs_eq]; exact hs_pos
          have h2 : 0 < 2 - (-((seq n).b : ℝ) / ((seq n).a : ℝ)) ^ 3 := by
            rw [← hs_eq]; linarith
          exact mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
        field_simp [ne_of_gt haR, hb1_ne, hden_ne]
        ring
      rw [hs1_formula]
      set s := ratio n
      have hden_pos : 0 < s * (2 - s ^ 3) := mul_pos hs_pos (by linarith)
      have hrew : 1 - (2 * s ^ 3 - 1) / (s * (2 - s ^ 3)) =
          (1 - s) * (1 + s) ^ 3 / (s * (2 - s ^ 3)) := by
        have h2s : (2 : ℝ) - s ^ 3 ≠ 0 := by linarith
        field_simp [ne_of_gt hs_pos, h2s]
        ring
      have hdiff_gt : 2 * (1 - s) < (1 - s) * (1 + s) ^ 3 / (s * (2 - s ^ 3)) := by
        rw [lt_div_iff₀ hden_pos]
        have h1s : 0 < 1 - s := by linarith
        have hpoly : 2 * (s * (2 - s ^ 3)) < (1 + s) ^ 3 := by
          have : (1 + s) ^ 3 - 2 * (s * (2 - s ^ 3)) =
              (1 - s) + 3 * s ^ 2 + s ^ 3 + 2 * s ^ 4 := by ring
          nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
        nlinarith
      linarith
  · -- Case 2: a < 0, b > 0, so ¬ (b < a) and ratio n = -a / b ∈ (0, 1)
    have hnba : ¬ (seq n).b < (seq n).a := by omega
    have haR : ((seq n).a : ℝ) < 0 := by exact_mod_cast ha_neg
    have hbR : (0 : ℝ) < (seq n).b := by exact_mod_cast hb_pos
    have hsumR : (0 : ℝ) < ((seq n).a : ℝ) ^ 3 + ((seq n).b : ℝ) ^ 3 := by exact_mod_cast hsum_pos
    have ha_not_pos : ¬ 0 < (seq n).a := by omega
    have hs_eq : ratio n = -((seq n).a : ℝ) / ((seq n).b : ℝ) := by
      simp [ratio, ha_not_pos]
    have hs_pos : 0 < ratio n := by
      rw [hs_eq]; exact div_pos (by linarith) hbR
    have hs3_lt1 : (ratio n) ^ 3 < 1 := by
      rw [hs_eq, div_pow, div_lt_one (pow_pos hbR 3)]
      have : (-((seq n).a : ℝ)) ^ 3 = -(((seq n).a : ℝ) ^ 3) := by ring
      linarith
    have hs_lt1 : ratio n < 1 := by
      by_contra hge
      push Not at hge
      have : 1 ≤ (ratio n) ^ 3 := one_le_pow₀ hge
      linarith
    have ha1_eq : (seq (n + 1)).a = -(seq n).a * ((seq n).a ^ 3 + 2 * (seq n).b ^ 3) := by
      simp [seq, stepTriple, hnba]
    have hb1_eq : (seq (n + 1)).b = (seq n).b * (2 * (seq n).a ^ 3 + (seq n).b ^ 3) := by
      simp [seq, stepTriple, hnba]
    have ha1_pos : 0 < (seq (n + 1)).a := by
      rw [ha1_eq]
      have ha2b : 0 < (seq n).a ^ 3 + 2 * (seq n).b ^ 3 := by
        have hb3 : 0 < (seq n).b ^ 3 := by nlinarith [sq_pos_of_ne_zero hb0]
        linarith
      nlinarith
    refine ⟨hs_pos, hs_lt1, ?_⟩
    by_cases hb1_pos : 0 < (seq (n + 1)).b
    · exact Or.inl ⟨ha1_pos, hb1_pos⟩
    · right
      have hs1_eq : ratio (n + 1) = -((seq (n + 1)).b : ℝ) / ((seq (n + 1)).a : ℝ) := by
        simp [ratio, ha1_pos]
      have hs1_formula : ratio (n + 1) =
          (2 * (ratio n) ^ 3 - 1) / (ratio n * (2 - (ratio n) ^ 3)) := by
        rw [hs1_eq, hs_eq]
        have ha1R : ((seq (n + 1)).a : ℝ) =
            -((seq n).a : ℝ) * (((seq n).a : ℝ) ^ 3 + 2 * ((seq n).b : ℝ) ^ 3) := by
          exact_mod_cast ha1_eq
        have hb1R : ((seq (n + 1)).b : ℝ) =
            ((seq n).b : ℝ) * (2 * ((seq n).a : ℝ) ^ 3 + ((seq n).b : ℝ) ^ 3) := by
          exact_mod_cast hb1_eq
        rw [ha1R, hb1R]
        have ha1_ne : -((seq n).a : ℝ) * (((seq n).a : ℝ) ^ 3 + 2 * ((seq n).b : ℝ) ^ 3) ≠ 0 := by
          have : (0 : ℝ) < ((seq (n + 1)).a : ℝ) := by exact_mod_cast ha1_pos
          linarith
        have hden_ne : (-((seq n).a : ℝ) / ((seq n).b : ℝ)) *
            (2 - (-((seq n).a : ℝ) / ((seq n).b : ℝ)) ^ 3) ≠ 0 := by
          have h1 : 0 < -((seq n).a : ℝ) / ((seq n).b : ℝ) := by rw [← hs_eq]; exact hs_pos
          have h2 : 0 < 2 - (-((seq n).a : ℝ) / ((seq n).b : ℝ)) ^ 3 := by
            rw [← hs_eq]; linarith
          exact mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
        field_simp [ne_of_gt hbR, ha1_ne, hden_ne]
        ring
      rw [hs1_formula]
      set s := ratio n
      have hden_pos : 0 < s * (2 - s ^ 3) := mul_pos hs_pos (by linarith)
      have hrew : 1 - (2 * s ^ 3 - 1) / (s * (2 - s ^ 3)) =
          (1 - s) * (1 + s) ^ 3 / (s * (2 - s ^ 3)) := by
        have h2s : (2 : ℝ) - s ^ 3 ≠ 0 := by linarith
        field_simp [ne_of_gt hs_pos, h2s]
        ring
      have hdiff_gt : 2 * (1 - s) < (1 - s) * (1 + s) ^ 3 / (s * (2 - s ^ 3)) := by
        rw [lt_div_iff₀ hden_pos]
        have h1s : 0 < 1 - s := by linarith
        have hpoly : 2 * (s * (2 - s ^ 3)) < (1 + s) ^ 3 := by
          have : (1 + s) ^ 3 - 2 * (s * (2 - s ^ 3)) =
              (1 - s) + 3 * s ^ 2 + s ^ 3 + 2 * s ^ 4 := by ring
          nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
        nlinarith
      linarith

private lemma exists_pos_ge (N : ℕ) : ∃ m ≥ N, 0 < (seq m).a ∧ 0 < (seq m).b := by
  by_contra hnone
  push Not at hnone
  have hnot_pos : ∀ m ≥ N, ¬ (0 < (seq m).a ∧ 0 < (seq m).b) := fun m hm ⟨ha, hb⟩ =>
    by linarith [hnone m hm ha]
  have hgrow : ∀ k : ℕ, (2 : ℝ) ^ k * (1 - ratio N) ≤ 1 - ratio (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := mixed_step (N + k) (hnot_pos (N + k) (by omega))
      rcases hstep.2.2 with hpos1 | hdbl
      · exact absurd hpos1 (hnot_pos (N + k + 1) (by omega))
      · rw [pow_succ', ← Nat.add_assoc]
        linarith
  have hN := mixed_step N (hnot_pos N le_rfl)
  have h1sN : 0 < 1 - ratio N := by linarith [hN.2.1]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ratio N))
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hmul : 1 < (2 : ℝ) ^ k * (1 - ratio N) := by
    have h1 : 1 / (1 - ratio N) < (2 : ℝ) ^ k := lt_trans hk h2k
    rwa [div_lt_iff₀ h1sN] at h1
  have hle := hgrow k
  have hNk := mixed_step (N + k) (hnot_pos (N + k) (by omega))
  linarith [hNk.1]

private lemma exists_many_pos (K N₀ : ℕ) :
    ∃ S : Finset ℕ, S.card = K ∧ ∀ n ∈ S, N₀ ≤ n ∧ 0 < (seq n).a ∧ 0 < (seq n).b := by
  induction K with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ K ih =>
    obtain ⟨S, hScard, hSprop⟩ := ih
    let B := max N₀ (if hne : S.Nonempty then S.max' hne + 1 else 0)
    obtain ⟨m, hmB, hma, hmb⟩ := exists_pos_ge B
    have hm_not : m ∉ S := by
      intro hmem
      have hne : S.Nonempty := ⟨m, hmem⟩
      have hle : m ≤ S.max' hne := Finset.le_max' S m hmem
      have hBge : S.max' hne + 1 ≤ B := by
        simp [B, hne]
      omega
    refine ⟨insert m S, by rw [Finset.card_insert_of_notMem hm_not, hScard], ?_⟩
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hnS
    · exact ⟨le_trans (le_max_left _ _) hmB, hma, hmb⟩
    · exact hSprop n hnS

/-! ### 3. Main Theorem: Mordell's Theorem -/

namespace variants

theorem mordell : limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop = (⊤ : ℕ∞) := by
  classical
  have hle : ∀ K : ℕ, (K : ℕ∞) ≤ limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop := by
    intro K
    -- Show ∀ N₀, ∃ M ≥ N₀, K ≤ sumRep cubes M
    have hfreq : ∃ᶠ M in atTop, (K : ℕ∞) ≤ (sumRep cubes M : ℕ∞) := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨S, hScard, hSprop⟩ := exists_many_pos (K + 1) N₀
      let L : ℕ := ∏ n ∈ S, (seq n).c.toNat
      have hL_pos : 0 < L := by
        apply Finset.prod_pos
        intro n _
        have hc := (seq_inv n).2.1
        omega
      let M : ℕ := 9 * L ^ 3
      have hM_ge : N₀ ≤ M := by
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨n₀, hn₀⟩ := hS_ne
        have hn₀_ge : N₀ ≤ n₀ := (hSprop n₀ hn₀).1
        have hc_ge : (2 : ℤ) ^ n₀ ≤ (seq n₀).c := seq_c_ge_pow n₀
        have hc_toNat_ge : N₀ ≤ (seq n₀).c.toNat := by
          have h1 : n₀ < 2 ^ n₀ := Nat.lt_two_pow_self
          have h2 : ((2 ^ n₀ : ℕ) : ℤ) ≤ (seq n₀).c := by simpa using hc_ge
          omega
        have hdvd_L : (seq n₀).c.toNat ∣ L := Finset.dvd_prod_of_mem _ hn₀
        have hL_ge : (seq n₀).c.toNat ≤ L := Nat.le_of_dvd hL_pos hdvd_L
        have hL3 : L ≤ L ^ 3 := Nat.le_self_pow (by norm_num) L
        omega
      refine ⟨M, hM_ge, ?_⟩
      -- Build an injection S ↪ antidiagonal M filtered by cubes
      let pairOf : ℕ → ℕ × ℕ := fun n =>
        let q := L / (seq n).c.toNat
        (((seq n).a.toNat * q) ^ 3, ((seq n).b.toNat * q) ^ 3)
      have hmem_filt : ∀ n ∈ S,
          pairOf n ∈ (Finset.antidiagonal M).filter (fun p : ℕ × ℕ => p.1 ∈ cubes ∧ p.2 ∈ cubes) := by
        intro n hn
        obtain ⟨_, hma, hmb⟩ := hSprop n hn
        obtain ⟨heq, hc, _⟩ := seq_inv n
        have hdvd : (seq n).c.toNat ∣ L := Finset.dvd_prod_of_mem _ hn
        have hmul_L : (seq n).c.toNat * (L / (seq n).c.toNat) = L := Nat.mul_div_cancel' hdvd
        have ha_eq : ((seq n).a.toNat : ℤ) = (seq n).a := Int.toNat_of_nonneg (by omega)
        have hb_eq : ((seq n).b.toNat : ℤ) = (seq n).b := Int.toNat_of_nonneg (by omega)
        have hc_eq : ((seq n).c.toNat : ℤ) = (seq n).c := Int.toNat_of_nonneg (by omega)
        have hsum_int :
            ((((seq n).a.toNat * (L / (seq n).c.toNat)) ^ 3 +
              ((seq n).b.toNat * (L / (seq n).c.toNat)) ^ 3 : ℕ) : ℤ) = (M : ℤ) := by
          push_cast [M]
          rw [ha_eq, hb_eq]
          have hL_int : ((seq n).c : ℤ) * ((L / (seq n).c.toNat : ℕ) : ℤ) = (L : ℤ) := by
            rw [← hc_eq]
            exact_mod_cast hmul_L
          calc ((seq n).a * ↑(L / (seq n).c.toNat)) ^ 3 +
                ((seq n).b * ↑(L / (seq n).c.toNat)) ^ 3
              = ((seq n).a ^ 3 + (seq n).b ^ 3) * (↑(L / (seq n).c.toNat)) ^ 3 := by ring
            _ = (9 * (seq n).c ^ 3) * (↑(L / (seq n).c.toNat)) ^ 3 := by rw [heq]
            _ = 9 * ((seq n).c * ↑(L / (seq n).c.toNat)) ^ 3 := by ring
            _ = 9 * (L : ℤ) ^ 3 := by rw [hL_int]
        have hsum_nat :
            ((seq n).a.toNat * (L / (seq n).c.toNat)) ^ 3 +
            ((seq n).b.toNat * (L / (seq n).c.toNat)) ^ 3 = M := by
          exact_mod_cast hsum_int
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨hsum_nat, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      have hinj : Set.InjOn pairOf (S : Set ℕ) := by
        intro m hm n hn hEq
        have hfst : ((seq m).a.toNat * (L / (seq m).c.toNat)) ^ 3 =
            ((seq n).a.toNat * (L / (seq n).c.toNat)) ^ 3 := congrArg Prod.fst hEq
        have hbase : (seq m).a.toNat * (L / (seq m).c.toNat) =
            (seq n).a.toNat * (L / (seq n).c.toNat) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (Nat.pow_lt_pow_left hlt (by norm_num)) hfst
          · exact ne_of_gt (Nat.pow_lt_pow_left hgt (by norm_num)) hfst
        have hma := (hSprop m hm).2.1
        have hna := (hSprop n hn).2.1
        have hcm := (seq_inv m).2.1
        have hcn := (seq_inv n).2.1
        have hL_m : ((seq m).c : ℚ) * ((L / (seq m).c.toNat : ℕ) : ℚ) = (L : ℚ) := by
          have hdvd : (seq m).c.toNat ∣ L := Finset.dvd_prod_of_mem _ hm
          have h1 : (seq m).c.toNat * (L / (seq m).c.toNat) = L := Nat.mul_div_cancel' hdvd
          have h1q : ((seq m).c.toNat : ℚ) * ((L / (seq m).c.toNat : ℕ) : ℚ) = (L : ℚ) := by
            exact_mod_cast h1
          have hc_eq : ((seq m).c : ℚ) = ((seq m).c.toNat : ℚ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ (seq m).c)
            exact_mod_cast this.symm
          rw [hc_eq]; exact h1q
        have hL_n : ((seq n).c : ℚ) * ((L / (seq n).c.toNat : ℕ) : ℚ) = (L : ℚ) := by
          have hdvd : (seq n).c.toNat ∣ L := Finset.dvd_prod_of_mem _ hn
          have h1 : (seq n).c.toNat * (L / (seq n).c.toNat) = L := Nat.mul_div_cancel' hdvd
          have h1q : ((seq n).c.toNat : ℚ) * ((L / (seq n).c.toNat : ℕ) : ℚ) = (L : ℚ) := by
            exact_mod_cast h1
          have hc_eq : ((seq n).c : ℚ) = ((seq n).c.toNat : ℚ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ (seq n).c)
            exact_mod_cast this.symm
          rw [hc_eq]; exact h1q
        have hrat_eq : ((seq m).a : ℚ) / ((seq m).c : ℚ) = ((seq n).a : ℚ) / ((seq n).c : ℚ) := by
          have hcm_ne : ((seq m).c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          have hcn_ne : ((seq n).c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hbase_q : ((seq m).a : ℚ) * ((L / (seq m).c.toNat : ℕ) : ℚ) =
              ((seq n).a : ℚ) * ((L / (seq n).c.toNat : ℕ) : ℚ) := by
            have hbq : ((seq m).a.toNat : ℚ) * ((L / (seq m).c.toNat : ℕ) : ℚ) =
                ((seq n).a.toNat : ℚ) * ((L / (seq n).c.toNat : ℕ) : ℚ) := by
              exact_mod_cast hbase
            have ham_eq : ((seq m).a : ℚ) = ((seq m).a.toNat : ℚ) := by
              have := Int.toNat_of_nonneg (by omega : 0 ≤ (seq m).a)
              exact_mod_cast this.symm
            have han_eq : ((seq n).a : ℚ) = ((seq n).a.toNat : ℚ) := by
              have := Int.toNat_of_nonneg (by omega : 0 ≤ (seq n).a)
              exact_mod_cast this.symm
            rw [ham_eq, han_eq]; exact hbq
          have hqm : ((L / (seq m).c.toNat : ℕ) : ℚ) = (L : ℚ) / ((seq m).c : ℚ) := by
            field_simp [hcm_ne]; linarith
          have hqn : ((L / (seq n).c.toNat : ℕ) : ℚ) = (L : ℚ) / ((seq n).c : ℚ) := by
            field_simp [hcn_ne]; linarith
          rw [hqm, hqn] at hbase_q
          have : (((seq m).a : ℚ) / ((seq m).c : ℚ)) * (L : ℚ) =
              (((seq n).a : ℚ) / ((seq n).c : ℚ)) * (L : ℚ) := by
            linarith [mul_div_assoc ((seq m).a : ℚ) (L : ℚ) ((seq m).c : ℚ),
              mul_div_assoc ((seq n).a : ℚ) (L : ℚ) ((seq n).c : ℚ),
              div_mul_eq_mul_div ((seq m).a : ℚ) ((seq m).c : ℚ) (L : ℚ),
              div_mul_eq_mul_div ((seq n).a : ℚ) ((seq n).c : ℚ) (L : ℚ)]
          exact mul_right_cancel₀ hL_ne this
        exact seq_rat_inj hrat_eq
      have hcard_le : K + 1 ≤ sumRep cubes M := by
        rw [sumRep_def', ← hScard]
        calc S.card = (S.image pairOf).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.antidiagonal M).filter (fun p : ℕ × ℕ => p.1 ∈ cubes ∧ p.2 ∈ cubes)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmem_filt)
      exact_mod_cast (by omega : K ≤ sumRep cubes M)
    exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
  cases h : limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop with
  | top => rfl
  | coe N =>
    have hN1 := hle (N + 1)
    rw [h] at hN1
    have : N + 1 ≤ N := by exact_mod_cast hN1
    omega

end variants

end Erdos829

#print axioms Erdos829.variants.mordell

end BridgeErdos829Mordell
