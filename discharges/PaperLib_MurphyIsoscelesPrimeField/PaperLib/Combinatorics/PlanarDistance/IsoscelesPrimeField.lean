module

public import PaperLib.Combinatorics.PlanarDistance.GoodBisectorQuads

import Mathlib.Tactic

/-!
# Prime-Field Isosceles Triple Bound (`exists_isoscelesTriples_prime_le`)

This module combines `PlanarDistance.sum_goodBisectorQuads_L2_le`,
`PlanarDistance.sum_bisector_richBisectorLines_le`, and the `p ≡ 1 (mod 4)` isotropic-balance
machinery (`PlanarDistance.prune_heavy_isotropic_lines`,
`PlanarDistance.sq_bisectorMult_sub_two_bAvg_le`, `PlanarDistance.sum_mIso_sub_muIso_sq_le`)
to prove Theorem 4 of Murphy–Petridis–Pham–Rudnev–Stevens (*J. Lond. Math. Soc.* **105** (2022),
469–499) for ALL prime fields `F` and ALL point sets `Z : Finset (F × F)`.

## Main declarations

- `PlanarDistance.exists_isoscelesTriples_prime_window_le`
- `PlanarDistance.exists_isoscelesTriples_prime_le`
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence

universe u

section PrimeWindow

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  exact Real.sqrt_le_sqrt hsq

private lemma sqrt_add4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  have h1 := sqrt_add_le_sqrt_add_sqrt ha hb
  have h2 := sqrt_add_le_sqrt_add_sqrt (add_nonneg ha hb) hc
  have h3 := sqrt_add_le_sqrt_add_sqrt (add_nonneg (add_nonneg ha hb) hc) hd
  linarith

private lemma solve_window_energy_ineq {Cg q n n' K k T' E : ℝ}
    (hCg1 : 1 ≤ Cg) (hq3 : 3 ≤ q) (hn'q : q < n') (hn'n : n' ≤ n)
    (hK0 : 0 < K) (hT'0 : 0 ≤ T')
    (hk_le : k ≤ 4 * Real.sqrt n')
    (h_n3_K : n ^ 3 / K ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ))
    (h_q_sqrtK_n : q * Real.sqrt K * n ≤ Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)))
    (h_n74 : q ^ (1 / 2 : ℝ) * n ^ (7 / 4 : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ))
    (h_n2 : n ^ 2 ≤ q ^ (1 / 4 : ℝ) * n ^ 2)
    (hT_le : T' ≤ n' ^ 3 / q + 2 * n' ^ 3 / q + 16 * n' ^ 3 / K + 4 * n' ^ 2 +
      Real.sqrt (q * n' * E))
    (hE_le : E ≤ (Cg + 64) * (n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2) +
      k * n' ^ 2 + (q + 1) * K * n' + n' ^ 4 / q ^ 2)) :
    let C_rad := Real.sqrt (Cg + 64)
    T' ≤ (2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
        1 + 4 * (C_rad ^ (4 / 3 : ℝ))) *
      (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2) := by
  intro C_rad
  have hq0 : 0 < q := by linarith
  have hn'0 : 0 < n' := by linarith
  have hn0 : 0 < n := by linarith
  have hrad : Real.sqrt (q * n' * E) ≤
      C_rad * (q ^ (1 / 2 : ℝ) * n' ^ (5 / 4 : ℝ) * (T' + n' ^ 2) ^ (1 / 4 : ℝ) +
        Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)) +
        2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) +
        n' ^ 3 / q) := by
    have hmul : q * n' * E ≤ (Cg + 64) * (
        q * n' * (n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2)) +
        q * n' * (k * n' ^ 2) +
        q * n' * ((q + 1) * K * n') +
        q * n' * (n' ^ 4 / q ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ q * n')
      linarith
    have hkn2_nn : 0 ≤ q * n' * (max k 0 * n' ^ 2) := by positivity
    have hmul' : q * n' * E ≤ (Cg + 64) * (
        q * n' * (n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2)) +
        q * n' * (max k 0 * n' ^ 2) +
        q * n' * ((q + 1) * K * n') +
        q * n' * (n' ^ 4 / q ^ 2)) := by
      have hkm : k ≤ max k 0 := le_max_left k 0
      have h1 : q * n' * (k * n' ^ 2) ≤ q * n' * (max k 0 * n' ^ 2) := by gcongr
      have hC0 : 0 ≤ Cg + 64 := by linarith
      nlinarith
    calc Real.sqrt (q * n' * E)
        ≤ Real.sqrt ((Cg + 64) * _) := Real.sqrt_le_sqrt hmul'
      _ = C_rad * Real.sqrt (_ + _ + _ + _) := Real.sqrt_mul (by positivity) _
      _ ≤ C_rad * (Real.sqrt (q * n' * (n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2))) +
            Real.sqrt (q * n' * (max k 0 * n' ^ 2)) +
            Real.sqrt (q * n' * ((q + 1) * K * n')) +
            Real.sqrt (q * n' * (n' ^ 4 / q ^ 2))) :=
          mul_le_mul_of_nonneg_left (sqrt_add4_le (by positivity) hkn2_nn
            (by positivity) (by positivity)) (by positivity)
      _ ≤ C_rad * _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
            (by positivity)
          · have heq : q * n' * (n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2)) =
                (q ^ (1 / 2 : ℝ) * n' ^ (5 / 4 : ℝ) * (T' + n' ^ 2) ^ (1 / 4 : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, ← Real.rpow_natCast (q ^ _) 2,
                ← Real.rpow_natCast (n' ^ _) 2, ← Real.rpow_natCast ((T' + n' ^ 2) ^ _) 2,
                ← Real.rpow_mul hq0.le, ← Real.rpow_mul hn'0.le,
                ← Real.rpow_mul (by positivity : 0 ≤ T' + n' ^ 2)]
              norm_num
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
              have hn52 : n' * (n' * n' ^ (1 / 2 : ℝ)) = n' ^ (5 / 2 : ℝ) := by
                nth_rw 1 [← Real.rpow_one n']
                nth_rw 2 [← Real.rpow_one n']
                rw [← Real.rpow_add hn'0, ← Real.rpow_add hn'0]; norm_num
              calc q * n' * (n' * n' ^ (1 / 2 : ℝ) * (T' + n' ^ 2) ^ (1 / 2 : ℝ))
                  = q * (n' * (n' * n' ^ (1 / 2 : ℝ))) * (T' + n' ^ 2) ^ (1 / 2 : ℝ) := by ring
                _ = q * n' ^ (5 / 2 : ℝ) * (T' + n' ^ 2) ^ (1 / 2 : ℝ) := by rw [hn52]
            rw [heq, Real.sqrt_sq (by positivity)]
          · have hmax : max k 0 ≤ 4 * Real.sqrt n' := max_le hk_le (by positivity)
            have hle : q * n' * (max k 0 * n' ^ 2) ≤
                (Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
                ← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_natCast (n' ^ _) 2,
                ← Real.rpow_mul hq0.le, ← Real.rpow_mul hn'0.le]
              norm_num
              have hn72 : n' ^ (7 / 2 : ℝ) = n' * (Real.sqrt n' * n' ^ 2) := by
                rw [Real.sqrt_eq_rpow]
                have : n' * (n' ^ (1 / 2 : ℝ) * n' ^ (2 : ℝ)) = n' ^ (7 / 2 : ℝ) := by
                  nth_rw 1 [← Real.rpow_one n']
                  rw [← Real.rpow_add hn'0, ← Real.rpow_add hn'0]; norm_num
                rw [Real.rpow_two] at this; exact this.symm
              rw [hn72]
              calc q * n' * (max k 0 * n' ^ 2)
                  ≤ q * n' * ((4 * Real.sqrt n') * n' ^ 2) := by gcongr
                _ = 4 * (q * (n' * (Real.sqrt n' * n' ^ 2))) := by ring
            rw [← Real.sqrt_sq
              (by positivity : 0 ≤ Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)))]
            exact Real.sqrt_le_sqrt hle
          · have hle : q * n' * ((q + 1) * K * n') ≤ (2 * (q * Real.sqrt K * n)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK0.le]
              have hq1 : q + 1 ≤ 2 * q := by linarith
              have hn2 : n' ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hn'0.le hn'n 2
              calc q * n' * ((q + 1) * K * n')
                  = q * (q + 1) * K * n' ^ 2 := by ring
                _ ≤ q * (2 * q) * K * n ^ 2 := by gcongr
                _ ≤ 4 * (q ^ 2 * K * n ^ 2) := by
                    have : 0 ≤ q ^ 2 * K * n ^ 2 := by positivity
                    linarith
                _ = 2 ^ 2 * (q ^ 2 * K * n ^ 2) := by ring
            calc Real.sqrt (q * n' * ((q + 1) * K * n'))
                ≤ Real.sqrt ((2 * (q * Real.sqrt K * n)) ^ 2) := Real.sqrt_le_sqrt hle
              _ = 2 * (q * Real.sqrt K * n) := Real.sqrt_sq (by positivity)
              _ ≤ 2 * (Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ))) := by gcongr
              _ = 2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by ring
          · have hle : q * n' * (n' ^ 4 / q ^ 2) ≤ (n' ^ 3 / q) ^ 2 := by
              have h1 : q * n' * (n' ^ 4 / q ^ 2) = n' ^ 5 / q := by field_simp [hq0.ne']
              rw [h1, div_pow, div_le_div_iff₀ hq0 (by positivity)]
              have hnq : q ≤ n' := hn'q.le
              calc n' ^ 5 * q ^ 2 = (n' ^ 5 * q) * q := by ring
                _ ≤ (n' ^ 5 * q) * n' := by gcongr
                _ = (n' ^ 3) ^ 2 * q := by ring
            rw [← Real.sqrt_sq (by positivity : 0 ≤ n' ^ 3 / q)]
            exact Real.sqrt_le_sqrt hle
  let S := n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2
  have hD_pow : (C_rad * (q ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ))) ^ (4 / 3 : ℝ) =
      C_rad ^ (4 / 3 : ℝ) * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hq0.le, ← Real.rpow_mul hn0.le]
    norm_num
  have hS1 : n ^ 3 / q ≤ S := by
    dsimp only [S]; linarith [show 0 ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) by positivity,
      show 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 by positivity]
  have hS2 : q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ≤ S := by
    dsimp only [S]; linarith [show 0 ≤ n ^ 3 / q by positivity,
      show 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 by positivity]
  have hS3 : q ^ (1 / 4 : ℝ) * n ^ 2 ≤ S := by
    dsimp only [S]; linarith [show 0 ≤ n ^ 3 / q by positivity,
      show 0 ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) by positivity]
  have hS_terms :
      n' ^ 3 / q + 2 * n' ^ 3 / q + 16 * n' ^ 3 / K + 4 * n' ^ 2 +
        C_rad * (Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)) +
          2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) + n' ^ 3 / q) ≤
      (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) * S := by
    have hn'3 : n' ^ 3 / q ≤ S := (by gcongr : n' ^ 3 / q ≤ n ^ 3 / q).trans hS1
    have hn'3K : n' ^ 3 / K ≤ S := ((by gcongr : n' ^ 3 / K ≤ n ^ 3 / K).trans h_n3_K).trans hS2
    have hn'2 : n' ^ 2 ≤ S :=
      ((pow_le_pow_left₀ hn'0.le hn'n 2).trans h_n2).trans hS3
    have hn'74 : q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ) ≤ S :=
      ((by gcongr : q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ) ≤
        q ^ (1 / 2 : ℝ) * n ^ (7 / 4 : ℝ)).trans h_n74).trans hS2
    have hC_nn : 0 ≤ C_rad := by positivity
    have hS_nn : 0 ≤ S := by positivity
    have hinside : Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)) +
        2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) + n' ^ 3 / q ≤
        (Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S := by
      have h1 : Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)) ≤ Real.sqrt 4 * S :=
        mul_le_mul_of_nonneg_left hn'74 (Real.sqrt_nonneg 4)
      have h2 : 2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) ≤ 2 * Real.sqrt 2 * S :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
      linarith
    have hCmul : C_rad * (Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)) +
        2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) + n' ^ 3 / q) ≤
        2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S := by
      have h1 := mul_le_mul_of_nonneg_left hinside hC_nn
      have h2 : 0 ≤ C_rad * ((Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S) := by positivity
      calc C_rad * (Real.sqrt 4 * (q ^ (1 / 2 : ℝ) * n' ^ (7 / 4 : ℝ)) +
              2 * Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) + n' ^ 3 / q)
          ≤ C_rad * ((Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S) := h1
        _ ≤ 2 * (C_rad * ((Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S)) := by linarith
        _ = 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S := by ring
    have hrhs_eq : (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) * S =
        27 * S + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4) * S := by ring
    rw [hrhs_eq, mul_div_assoc 2, mul_div_assoc 16]
    linarith
  have hT_ineq : T' ≤
      (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) * S +
      (C_rad * (q ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ))) * (T' + n' ^ 2) ^ (1 / 4 : ℝ) := by
    have hn'54 : n' ^ (5 / 4 : ℝ) ≤ n ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow hn'0.le hn'n (by norm_num)
    have h1 : C_rad * (q ^ (1 / 2 : ℝ) * n' ^ (5 / 4 : ℝ) * (T' + n' ^ 2) ^ (1 / 4 : ℝ)) ≤
        (C_rad * (q ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ))) * (T' + n' ^ 2) ^ (1 / 4 : ℝ) := by
      have : C_rad * (q ^ (1 / 2 : ℝ) * n' ^ (5 / 4 : ℝ) * (T' + n' ^ 2) ^ (1 / 4 : ℝ)) =
          (C_rad * (q ^ (1 / 2 : ℝ) * n' ^ (5 / 4 : ℝ))) * (T' + n' ^ 2) ^ (1 / 4 : ℝ) := by ring
      rw [this]; gcongr
    linarith [hT_le, hrad, hS_terms, h1]
  have hsol := le_of_le_add_mul_rpow_quarter hT'0 (by positivity) (by positivity)
    (by positivity) hT_ineq
  rw [hD_pow] at hsol
  have hM_le : n' ^ 2 ≤ S := ((pow_le_pow_left₀ hn'0.le hn'n 2).trans h_n2).trans hS3
  have h4C : 4 * (C_rad ^ (4 / 3 : ℝ) * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ))) ≤
      4 * C_rad ^ (4 / 3 : ℝ) * S := by
    have : 4 * (C_rad ^ (4 / 3 : ℝ) * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ))) =
        (4 * C_rad ^ (4 / 3 : ℝ)) * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hS2 (by positivity)
  linarith

private lemma prime_window_no_iso_branch {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hF2 : ringChar F ≠ 2) (hsq : ¬ ∃ ι : F, ι ^ 2 = -1)
    (A : Finset (F × F)) (K : ℕ) (hKpos : 1 ≤ K) (hlt_A : Fintype.card F < A.card)
    {Cg : ℝ} (hCg1 : 1 ≤ Cg)
    (hgood : ((∑ ℓ ∈ Finset.univ \ richBisectorLines A (Nat.sqrt (8 * A.card) + 1) K,
        goodBisectorQuads A ℓ : ℕ) : ℝ) ≤
      Cg * ((A.card : ℝ) * Real.sqrt A.card *
          Real.sqrt (isoscelesTriples A A + (A.card : ℝ) ^ 2) +
        ((Nat.sqrt (8 * A.card) + 1 : ℕ) : ℝ) * (A.card : ℝ) ^ 2 +
        ((Fintype.card F : ℝ) + 1) * (K : ℝ) * (A.card : ℝ))) :
    let k := Nat.sqrt (8 * A.card) + 1
    let ℒ₂ := Finset.univ \ richBisectorLines A k K
    let E : ℝ := ∑ ℓ ∈ ℒ₂, (bisectorMult A ℓ : ℝ) ^ 2
    let q : ℝ := (Fintype.card F : ℝ)
    let n : ℝ := (A.card : ℝ)
    (isoscelesTriples A A : ℝ) ≤
      n ^ 3 / q + 2 * n ^ 3 / q + 16 * n ^ 3 / (K : ℝ) + 4 * n ^ 2 + Real.sqrt (q * n * E) ∧
    E ≤ (Cg + 64) * (n * Real.sqrt n * Real.sqrt ((isoscelesTriples A A : ℝ) + n ^ 2) +
      (k : ℝ) * n ^ 2 + (q + 1) * (K : ℝ) * n + n ^ 4 / q ^ 2) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  let p := Fintype.card F
  let q : ℝ := (p : ℝ)
  let n : ℝ := (A.card : ℝ)
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqn : q < n := by dsimp only [q, n, p]; exact_mod_cast hlt_A
  have hn0 : 0 < n := by linarith
  let k := Nat.sqrt (8 * A.card) + 1
  have hk1 : 1 ≤ k := by omega
  have hk8 : 8 * A.card ≤ k ^ 2 := by
    dsimp only [k]; rw [sq]; exact (Nat.lt_succ_sqrt (8 * A.card)).le
  let ℒ₁ := richBisectorLines A k K
  let ℒ₂ := Finset.univ \ ℒ₁
  let E : ℝ := ∑ ℓ ∈ ℒ₂, (bisectorMult A ℓ : ℝ) ^ 2
  have hT_le : (isoscelesTriples A A : ℝ) ≤
      n ^ 3 / q + 2 * n ^ 3 / q + 16 * n ^ 3 / (K : ℝ) + 4 * n ^ 2 +
        Real.sqrt (q * n * E) := by
    have heq : (isoscelesTriples A A : ℝ) =
        ∑ ℓ : AffineLine F, (bisectorMult A ℓ : ℝ) * ((A ∩ lineFinset ℓ).card : ℝ) := by
      rw [isoscelesTriples_eq_weighted_bisector_incidences hF2 A A]; push_cast; rfl
    have hsum_b : ∑ ℓ : AffineLine F, (bisectorMult A ℓ : ℝ) ≤ n ^ 2 := by
      dsimp only [n]; exact_mod_cast sum_bisectorMult_le_sq A
    have halg : (isoscelesTriples A A : ℝ) =
        (n / q) * (∑ ℓ : AffineLine F, (bisectorMult A ℓ : ℝ)) +
        (∑ ℓ ∈ ℒ₁, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) * (bisectorMult A ℓ : ℝ)) +
        (∑ ℓ ∈ ℒ₂, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) * (bisectorMult A ℓ : ℝ)) := by
      rw [heq, add_assoc]
      have hunion : ℒ₁ ∪ ℒ₂ = Finset.univ := by ext ℓ; simp [ℒ₂]
      have hdisj : Disjoint ℒ₁ ℒ₂ := disjoint_sdiff
      rw [← sum_union hdisj, hunion, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ℓ _ ↦ by ring
    have hmain : (n / q) * (∑ ℓ : AffineLine F, (bisectorMult A ℓ : ℝ)) ≤ n ^ 3 / q := by
      calc (n / q) * ∑ ℓ : AffineLine F, (bisectorMult A ℓ : ℝ)
          ≤ (n / q) * n ^ 2 := mul_le_mul_of_nonneg_left hsum_b (by positivity)
        _ = n ^ 3 / q := by ring
    have hL1 : ∑ ℓ ∈ ℒ₁, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) * (bisectorMult A ℓ : ℝ) ≤
        16 * n ^ 3 / (K : ℝ) := by
      have h1 : ∑ ℓ ∈ ℒ₁, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) * (bisectorMult A ℓ : ℝ) ≤
          ∑ ℓ ∈ ℒ₁, (bisectorMult A ℓ : ℝ) * ((A ∩ lineFinset ℓ).card : ℝ) :=
        sum_le_sum fun ℓ _ ↦ by
          nlinarith [Nat.cast_nonneg (α := ℝ) (bisectorMult A ℓ), (show 0 ≤ n / q by positivity)]
      have hT1 := sum_bisector_richBisectorLines_le h2 A k K
      have hC1 := card_heavyCenters_mul_le h2 A hk1 hk8 K
      have hV1 := card_heavyDirs_mul_le h2 A hk1 hk8 K
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      have hcast : (∑ ℓ ∈ ℒ₁, (bisectorMult A ℓ : ℝ) * ((A ∩ lineFinset ℓ).card : ℝ)) ≤
          (((heavyCenters A k K).card + (heavyDirs A k K).card : ℕ) : ℝ) * (n + q) * n := by
        dsimp only [n, q, p]; exact_mod_cast hT1
      have hCV : (((heavyCenters A k K).card * K + (heavyDirs A k K).card * K : ℕ) : ℝ) ≤
          4 * n := by dsimp only [n]; exact_mod_cast (show _ ≤ 4 * A.card by omega)
      have hmul : (∑ ℓ ∈ ℒ₁, (bisectorMult A ℓ : ℝ) * ((A ∩ lineFinset ℓ).card : ℝ)) * (K : ℝ) ≤
          (((heavyCenters A k K).card * K + (heavyDirs A k K).card * K : ℕ) : ℝ) *
            (n + q) * n := by
        calc _ ≤ (((heavyCenters A k K).card + (heavyDirs A k K).card : ℕ) : ℝ) *
              (n + q) * n * (K : ℝ) := mul_le_mul_of_nonneg_right hcast hKposR.le
          _ = _ := by push_cast; ring
      refine h1.trans ?_
      rw [le_div_iff₀ hKposR]
      have hnq2 : n + q ≤ 2 * n := by linarith
      have hprod1 :
          (((heavyCenters A k K).card * K + (heavyDirs A k K).card * K : ℕ) : ℝ) * (n + q) ≤
            (4 * n) * (2 * n) :=
        mul_le_mul hCV hnq2 (by positivity) (by positivity)
      have hprod2 :
          (((heavyCenters A k K).card * K + (heavyDirs A k K).card * K : ℕ) : ℝ) * (n + q) * n ≤
            (4 * n) * (2 * n) * n :=
        mul_le_mul_of_nonneg_right hprod1 hn0.le
      calc (∑ ℓ ∈ ℒ₁, (bisectorMult A ℓ : ℝ) * ((A ∩ lineFinset ℓ).card : ℝ)) * (K : ℝ)
          ≤ (((heavyCenters A k K).card * K + (heavyDirs A k K).card * K : ℕ) : ℝ) *
              (n + q) * n := hmul
        _ ≤ (4 * n) * (2 * n) * n := hprod2
        _ = 8 * n ^ 3 := by ring
        _ ≤ 16 * n ^ 3 := by
            have : 0 ≤ n ^ 3 := by positivity
            linarith
    have hL2 : ∑ ℓ ∈ ℒ₂, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) * (bisectorMult A ℓ : ℝ) ≤
        Real.sqrt (q * n * E) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt ℒ₂
        (fun ℓ ↦ ((A ∩ lineFinset ℓ).card : ℝ) - n / q) (fun ℓ ↦ (bisectorMult A ℓ : ℝ))
      have hdisc : ∑ ℓ ∈ ℒ₂, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) ^ 2 ≤ q * n :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _).trans
          (sum_lineDiscrepancy_sq_le A)
      calc ∑ ℓ ∈ ℒ₂, _
          ≤ Real.sqrt (∑ ℓ ∈ ℒ₂, (((A ∩ lineFinset ℓ).card : ℝ) - n / q) ^ 2) *
              Real.sqrt E := hcs
        _ ≤ Real.sqrt (q * n) * Real.sqrt E :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdisc) (Real.sqrt_nonneg E)
        _ = Real.sqrt (q * n * E) := (Real.sqrt_mul (by positivity) E).symm
    linarith [halg, hmain, hL1, hL2, show 0 ≤ 2 * n ^ 3 / q by positivity,
      show 0 ≤ 4 * n ^ 2 by positivity]
  have hnorm0 : ∀ x : F × F, planarNormSq x = 0 → x = 0 := fun x hx ↦ by
    rw [planarNormSq_def] at hx
    by_contra hne
    by_cases h1 : x.1 = 0
    · exact hne (Prod.ext h1 (sq_eq_zero_iff.mp (by simpa [h1] using hx)))
    · apply hsq; refine ⟨x.2 / x.1, ?_⟩; field_simp [h1]; linear_combination hx
  have hper_ℓ : ∀ ℓ : AffineLine F,
      bisectorMult A ℓ ^ 2 ≤ goodBisectorQuads A ℓ + 2 * bisectorMult A ℓ := by
    intro ℓ
    let P := (A ×ˢ A).filter fun p ↦
      planarNormSq (p.1 - p.2) ≠ 0 ∧ perpendicularBisector p.1 p.2 = ℓ
    let Qg := (P ×ˢ P).filter fun q ↦
      planarNormSq (q.1.1 - q.2.1) ≠ 0 ∧ planarNormSq (q.1.1 - q.2.2) ≠ 0
    let Q1 := (P ×ˢ P).filter fun q ↦ q.1.1 = q.2.1
    let Q2 := (P ×ˢ P).filter fun q ↦ q.1.1 = q.2.2
    have hcov : P ×ˢ P ⊆ Qg ∪ Q1 ∪ Q2 := by
      intro q hq
      by_cases h1 : planarNormSq (q.1.1 - q.2.1) = 0
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hq, sub_eq_zero.mp (hnorm0 _ h1)⟩))
      · by_cases h2' : planarNormSq (q.1.1 - q.2.2) = 0
        · exact mem_union_right _ (mem_filter.mpr ⟨hq, sub_eq_zero.mp (hnorm0 _ h2')⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, h1, h2'⟩))
    have hQ1 : Q1.card ≤ P.card := by
      refine card_le_card_of_injOn Prod.fst (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).1)
        fun q₁ h1 q₂ h2' heq ↦ ?_
      have h1' := mem_filter.mp h1; have h2'' := mem_filter.mp h2'
      have hp1 := mem_filter.mp (mem_product.mp h1'.1).2
      have hp2 := mem_filter.mp (mem_product.mp h2''.1).2
      have ha : q₁.2.1 = q₂.2.1 := h1'.2.symm.trans ((congrArg Prod.fst heq).trans h2''.2)
      have hb : q₁.2.2 = q₂.2.2 :=
        eq_of_perpendicularBisector_eq_of_fst_eq h2 hp1.2.1
          (by rw [hp1.2.2, ← hp2.2.2, ha])
      exact Prod.ext heq (Prod.ext ha hb)
    have hQ2 : Q2.card ≤ P.card := by
      refine card_le_card_of_injOn Prod.fst (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).1)
        fun q₁ h1 q₂ h2' heq ↦ ?_
      have h1' := mem_filter.mp h1; have h2'' := mem_filter.mp h2'
      have hp1 := mem_filter.mp (mem_product.mp h1'.1).2
      have hp2 := mem_filter.mp (mem_product.mp h2''.1).2
      have hb : q₁.2.2 = q₂.2.2 := h1'.2.symm.trans ((congrArg Prod.fst heq).trans h2''.2)
      have ha : q₁.2.1 = q₂.2.1 :=
        eq_of_perpendicularBisector_eq_of_fst_eq h2
          (by rw [planarNormSq_sub_comm]; exact hp1.2.1)
          (by rw [perpendicularBisector_comm, hp1.2.2, ← hp2.2.2,
            perpendicularBisector_comm, hb])
      exact Prod.ext heq (Prod.ext ha hb)
    have hQg : Qg.card = goodBisectorQuads A ℓ := by
      unfold goodBisectorQuads Qg P; congr 1; ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [mem_filter, mem_product]; tauto
    have hP : P.card = bisectorMult A ℓ := (bisectorMult_def A ℓ).symm
    have hsqP : bisectorMult A ℓ ^ 2 = (P ×ˢ P).card := by rw [card_product, sq, hP]
    rw [hsqP, ← hQg]
    have u1 := card_le_card hcov
    have u2 := card_union_le (Qg ∪ Q1) Q2
    have u3 := card_union_le Qg Q1
    omega
  have hE_le : E ≤ (Cg + 64) * (n * Real.sqrt n *
        Real.sqrt ((isoscelesTriples A A : ℝ) + n ^ 2) +
      (k : ℝ) * n ^ 2 + (q + 1) * (K : ℝ) * n + n ^ 4 / q ^ 2) := by
    have h1 : E ≤ ((∑ ℓ ∈ ℒ₂, goodBisectorQuads A ℓ : ℕ) : ℝ) + 2 * n ^ 2 := by
      have hnat : ∑ ℓ ∈ ℒ₂, bisectorMult A ℓ ^ 2 ≤
          (∑ ℓ ∈ ℒ₂, goodBisectorQuads A ℓ) + 2 * A.card ^ 2 := by
        calc ∑ ℓ ∈ ℒ₂, bisectorMult A ℓ ^ 2
            ≤ ∑ ℓ ∈ ℒ₂, (goodBisectorQuads A ℓ + 2 * bisectorMult A ℓ) :=
              sum_le_sum fun ℓ _ ↦ hper_ℓ ℓ
          _ = (∑ ℓ ∈ ℒ₂, goodBisectorQuads A ℓ) + 2 * ∑ ℓ ∈ ℒ₂, bisectorMult A ℓ := by
              rw [sum_add_distrib, ← mul_sum]
          _ ≤ (∑ ℓ ∈ ℒ₂, goodBisectorQuads A ℓ) + 2 * ∑ ℓ : AffineLine F, bisectorMult A ℓ :=
              Nat.add_le_add_left
                (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (subset_univ _))) _
          _ ≤ (∑ ℓ ∈ ℒ₂, goodBisectorQuads A ℓ) + 2 * A.card ^ 2 :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 (sum_bisectorMult_le_sq A)) _
      dsimp only [E, n]; exact_mod_cast hnat
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h2n2 : 2 * n ^ 2 ≤ 64 * ((k : ℝ) * n ^ 2) := by
      have : n ^ 2 ≤ (k : ℝ) * n ^ 2 := by
        calc n ^ 2 = 1 * n ^ 2 := (one_mul _).symm
          _ ≤ (k : ℝ) * n ^ 2 := mul_le_mul_of_nonneg_right hk1R (sq_nonneg n)
      linarith [sq_nonneg n]
    have hX0 : 0 ≤ n * Real.sqrt n * Real.sqrt ((isoscelesTriples A A : ℝ) + n ^ 2) := by
      positivity
    have hZ0 : 0 ≤ (q + 1) * (K : ℝ) * n := by positivity
    have hW0 : 0 ≤ n ^ 4 / q ^ 2 := by positivity
    have hCW : 0 ≤ (Cg + 64) * (n ^ 4 / q ^ 2) := mul_nonneg (by linarith) hW0
    linarith [h1, hgood, h2n2, hX0, hZ0, hCW]
  exact ⟨hT_le, hE_le⟩

private lemma prime_window_iso_T_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hF2 : ringChar F ≠ 2) (hp3 : 3 ≤ Fintype.card F) {ι : F} (hι : ι ^ 2 = -1)
    (A' : Finset (F × F)) (K : ℕ) (hKpos : 1 ≤ K) (hlt_A' : Fintype.card F < A'.card)
    (hle_A' : (A'.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (4 / 3 : ℝ)) :
    let k := Nat.sqrt (8 * A'.card) + 1
    let ℒ₂ := Finset.univ \ richBisectorLines A' k K
    let E : ℝ := ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2
    let q : ℝ := (Fintype.card F : ℝ)
    let n' : ℝ := (A'.card : ℝ)
    (isoscelesTriples A' A' : ℝ) ≤
      n' ^ 3 / q + 2 * n' ^ 3 / q + 16 * n' ^ 3 / (K : ℝ) + 4 * n' ^ 2 +
        Real.sqrt (q * n' * E) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  let p := Fintype.card F
  let q : ℝ := (p : ℝ)
  let n' : ℝ := (A'.card : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q, p]; exact_mod_cast hp3
  have hq0 : 0 < q := by linarith
  have hn'q : q < n' := by dsimp only [q, n', p]; exact_mod_cast hlt_A'
  have hn'0 : 0 < n' := by linarith
  let k := Nat.sqrt (8 * A'.card) + 1
  have hk1 : 1 ≤ k := by omega
  have hk8 : 8 * A'.card ≤ k ^ 2 := by
    dsimp only [k]; rw [sq]; exact (Nat.lt_succ_sqrt (8 * A'.card)).le
  let ℒ₁ := richBisectorLines A' k K
  let ℒ₂ := Finset.univ \ ℒ₁
  let E : ℝ := ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2
  have hμ_nn : ∀ x : F × F, 0 ≤ μIso ι A' x := fun x ↦ by
    dsimp only [μIso]
    exact div_nonneg (by positivity) (by linarith [hq3])
  have hT_decomp : (isoscelesTriples A' A' : ℝ) ≤
      n' ^ 3 / q +
      ∑ ℓ ∈ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) * (bisectorMult A' ℓ : ℝ) := by
    have heq : (isoscelesTriples A' A' : ℝ) =
        ∑ ℓ ∈ nonIsoLines ι, (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ) := by
      rw [isoscelesTriples_eq_weighted_bisector_incidences hF2 A' A']
      push_cast
      refine (sum_subset (subset_univ (nonIsoLines ι)) fun ℓ _ hnot ↦ ?_).symm
      have h0 : bisectorMult A' ℓ = 0 := by
        by_contra hne
        rw [bisectorMult_def] at hne
        obtain ⟨p0, hp0⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        have hp0' := (mem_filter.mp hp0).2
        exact hnot (mem_filter.mpr ⟨mem_univ _,
          hp0'.2 ▸ isNonIsoLine_perpendicularBisector hι hp0'.1⟩)
      simp [h0]
    rw [heq]
    have hsum_b : ∑ ℓ ∈ nonIsoLines ι, (bisectorMult A' ℓ : ℝ) ≤ n' ^ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
        Nat.cast_nonneg _).trans ?_
      dsimp only [n']; exact_mod_cast sum_bisectorMult_le_sq A'
    have halg : ∑ ℓ ∈ nonIsoLines ι,
          (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ) =
        (n' / q) * (∑ ℓ ∈ nonIsoLines ι, (bisectorMult A' ℓ : ℝ)) +
        ∑ ℓ ∈ nonIsoLines ι,
          (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) * (bisectorMult A' ℓ : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ℓ _ ↦ by ring
    rw [halg]
    have hmain : (n' / q) * ∑ ℓ ∈ nonIsoLines ι, (bisectorMult A' ℓ : ℝ) ≤ n' ^ 3 / q := by
      calc (n' / q) * ∑ ℓ ∈ nonIsoLines ι, (bisectorMult A' ℓ : ℝ)
          ≤ (n' / q) * n' ^ 2 := mul_le_mul_of_nonneg_left hsum_b (by positivity)
        _ = n' ^ 3 / q := by ring
    linarith
  have hpart :
      ∑ ℓ ∈ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) * (bisectorMult A' ℓ : ℝ) =
      (∑ ℓ ∈ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) * (2 * bAvg ι A' ℓ)) +
      (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) *
          ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ)) +
      (∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) *
          ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ)) := by
    have hunion : (ℒ₁ ∩ nonIsoLines ι) ∪ (ℒ₂ ∩ nonIsoLines ι) = nonIsoLines ι := by
      ext ℓ; simp only [mem_union, mem_inter, ℒ₂, mem_sdiff, mem_univ, true_and]; tauto
    have hdisj : Disjoint (ℒ₁ ∩ nonIsoLines ι) (ℒ₂ ∩ nonIsoLines ι) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2'
      exact (mem_sdiff.mp (mem_inter.mp h2').1).2 (mem_inter.mp h1).1
    rw [add_assoc, ← sum_union hdisj, hunion, ← sum_add_distrib]
    refine sum_congr rfl fun ℓ _ ↦ by ring
  have h1_le : ∑ ℓ ∈ nonIsoLines ι,
      (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) * (2 * bAvg ι A' ℓ) ≤ 4 * n' ^ 2 := by
    have h := sum_discrepancy_mul_two_bAvg_le h2 hι A'
    have hn'le : n' ≤ q * (q - 1) := by
      have hq2 : q ^ (4 / 3 : ℝ) ≤ q * (q - 1) := by
        have hq13 : q ^ (1 / 3 : ℝ) ≤ q - 1 := by
          have h3 : (q ^ (1 / 3 : ℝ)) ^ 3 ≤ (q - 1) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
            norm_num
            have hq1 : (2 : ℝ) ≤ q - 1 := by linarith
            calc q ≤ 2 * (q - 1) := by linarith
              _ ≤ (q - 1) * (q - 1) := mul_le_mul_of_nonneg_right hq1 (by linarith)
              _ ≤ (q - 1) * (q - 1) * (q - 1) := by
                  have hsq1 : (1 : ℝ) ≤ q - 1 := by linarith
                  calc (q - 1) * (q - 1) = (q - 1) * (q - 1) * 1 := (mul_one _).symm
                    _ ≤ (q - 1) * (q - 1) * (q - 1) :=
                        mul_le_mul_of_nonneg_left hsq1 (by positivity)
              _ = (q - 1) ^ 3 := by ring
          exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by linarith) h3
        calc q ^ (4 / 3 : ℝ) = q * q ^ (1 / 3 : ℝ) := by
              conv_lhs => rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
                Real.rpow_add hq0, Real.rpow_one]
          _ ≤ q * (q - 1) := mul_le_mul_of_nonneg_left hq13 hq0.le
      exact hle_A'.trans hq2
    have hdiv : 2 * n' ^ 3 / (q * (q - 1)) ≤ 2 * n' ^ 2 := by
      rw [div_le_iff₀ (mul_pos hq0 (by linarith : 0 < q - 1))]
      calc 2 * n' ^ 3 = 2 * n' ^ 2 * n' := by ring
        _ ≤ 2 * n' ^ 2 * (q * (q - 1)) := mul_le_mul_of_nonneg_left hn'le (by positivity)
    linarith
  have h2_le : ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
      (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) *
        ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ≤
      16 * n' ^ 3 / (K : ℝ) + 2 * n' ^ 3 / q := by
    have hterm : ∀ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) *
          ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ≤
        (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ) +
          (n' / q) * (2 * bAvg ι A' ℓ) := fun ℓ _ ↦ by
      have hb_nn : 0 ≤ bAvg ι A' ℓ := sum_nonneg fun x _ ↦ hμ_nn x
      nlinarith [Nat.cast_nonneg (α := ℝ) (bisectorMult A' ℓ),
        Nat.cast_nonneg (α := ℝ) (A' ∩ lineFinset ℓ).card,
        (show 0 ≤ n' / q by positivity)]
    have hL1_b : ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
        (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ) ≤
          16 * n' ^ 3 / (K : ℝ) := by
      have hsub : ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
          bisectorMult A' ℓ * (A' ∩ lineFinset ℓ).card ≤
          ∑ ℓ ∈ ℒ₁, bisectorMult A' ℓ * (A' ∩ lineFinset ℓ).card :=
        sum_le_sum_of_subset inter_subset_left
      have hT1 := hsub.trans (sum_bisector_richBisectorLines_le h2 A' k K)
      have hC1 := card_heavyCenters_mul_le h2 A' hk1 hk8 K
      have hV1 := card_heavyDirs_mul_le h2 A' hk1 hk8 K
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      have h1 : (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
          (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ)) * (K : ℝ) ≤
          ((heavyCenters A' k K).card * K + (heavyDirs A' k K).card * K : ℕ) *
            (n' + q) * n' := by
        have hcast : (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
            (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ)) ≤
            (((heavyCenters A' k K).card + (heavyDirs A' k K).card : ℕ) : ℝ) *
              (n' + q) * n' := by dsimp only [n', q, p]; exact_mod_cast hT1
        calc (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
              (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ)) * (K : ℝ)
            ≤ (((heavyCenters A' k K).card + (heavyDirs A' k K).card : ℕ) : ℝ) *
                (n' + q) * n' * (K : ℝ) := mul_le_mul_of_nonneg_right hcast hKposR.le
          _ = (((heavyCenters A' k K).card * K + (heavyDirs A' k K).card * K : ℕ) : ℝ) *
                (n' + q) * n' := by push_cast; ring
      have hCV : (((heavyCenters A' k K).card * K + (heavyDirs A' k K).card * K : ℕ) : ℝ) ≤
          4 * n' := by dsimp only [n']; exact_mod_cast (show _ ≤ 4 * A'.card by omega)
      rw [le_div_iff₀ hKposR]
      have hnq2 : n' + q ≤ 2 * n' := by linarith
      have hprod1 :
          (((heavyCenters A' k K).card * K + (heavyDirs A' k K).card * K : ℕ) : ℝ) * (n' + q) ≤
            (4 * n') * (2 * n') :=
        mul_le_mul hCV hnq2 (by positivity) (by positivity)
      have hprod2 :
          (((heavyCenters A' k K).card * K + (heavyDirs A' k K).card * K : ℕ) : ℝ) *
            (n' + q) * n' ≤ (4 * n') * (2 * n') * n' :=
        mul_le_mul_of_nonneg_right hprod1 hn'0.le
      calc (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
            (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ)) * (K : ℝ)
          ≤ (((heavyCenters A' k K).card * K + (heavyDirs A' k K).card * K : ℕ) : ℝ) *
              (n' + q) * n' := h1
        _ ≤ (4 * n') * (2 * n') * n' := hprod2
        _ = 8 * n' ^ 3 := by ring
        _ ≤ 16 * n' ^ 3 := by
            have : 0 ≤ n' ^ 3 := by positivity
            linarith
    have hL1_avg : ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι, (n' / q) * (2 * bAvg ι A' ℓ) ≤
        2 * n' ^ 3 / q := by
      have hsub : ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι, bAvg ι A' ℓ ≤
          ∑ ℓ ∈ nonIsoLines ι, bAvg ι A' ℓ :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun ℓ _ _ ↦
          sum_nonneg fun x _ ↦ hμ_nn x
      calc ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι, (n' / q) * (2 * bAvg ι A' ℓ)
          = (2 * n' / q) * ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι, bAvg ι A' ℓ := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 * n' / q) * n' ^ 2 :=
            mul_le_mul_of_nonneg_left (hsub.trans (sum_nonIso_bAvg_le h2 hι A')) (by positivity)
        _ = 2 * n' ^ 3 / q := by ring
    calc ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι, _
        ≤ ∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
            ((bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ) +
              (n' / q) * (2 * bAvg ι A' ℓ)) := sum_le_sum hterm
      _ = (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι,
            (bisectorMult A' ℓ : ℝ) * ((A' ∩ lineFinset ℓ).card : ℝ)) +
          (∑ ℓ ∈ ℒ₁ ∩ nonIsoLines ι, (n' / q) * (2 * bAvg ι A' ℓ)) := sum_add_distrib
      _ ≤ 16 * n' ^ 3 / (K : ℝ) + 2 * n' ^ 3 / q := add_le_add hL1_b hL1_avg
  have h3_le : ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι,
      (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) *
        ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ≤ Real.sqrt (q * n' * E) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (ℒ₂ ∩ nonIsoLines ι)
      (fun ℓ ↦ ((A' ∩ lineFinset ℓ).card : ℝ) - n' / q)
      (fun ℓ ↦ (bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ)
    have hdisc : ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι,
        (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) ^ 2 ≤ q * n' :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _).trans
        (sum_lineDiscrepancy_sq_le A')
    calc ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, _
        ≤ Real.sqrt (∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι,
            (((A' ∩ lineFinset ℓ).card : ℝ) - n' / q) ^ 2) * Real.sqrt E := hcs
      _ ≤ Real.sqrt (q * n') * Real.sqrt E :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdisc) (Real.sqrt_nonneg E)
      _ = Real.sqrt (q * n' * E) := (Real.sqrt_mul (by positivity) E).symm
  linarith [hT_decomp, hpart, h1_le, h2_le, h3_le]

private lemma prime_window_iso_E_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hp3 : 3 ≤ Fintype.card F) {ι : F} (hι : ι ^ 2 = -1)
    (A' : Finset (F × F)) (K : ℕ)
    (hU : ∀ u : F, (A'.filter fun p ↦ p.1 + ι * p.2 = u).card ≤ K)
    (hV : ∀ v : F, (A'.filter fun p ↦ p.1 - ι * p.2 = v).card ≤ K)
    {Cg : ℝ} (hCg1 : 1 ≤ Cg)
    (hgood : ((∑ ℓ ∈ Finset.univ \ richBisectorLines A' (Nat.sqrt (8 * A'.card) + 1) K,
        goodBisectorQuads A' ℓ : ℕ) : ℝ) ≤
      Cg * ((A'.card : ℝ) * Real.sqrt A'.card *
          Real.sqrt (isoscelesTriples A' A' + (A'.card : ℝ) ^ 2) +
        ((Nat.sqrt (8 * A'.card) + 1 : ℕ) : ℝ) * (A'.card : ℝ) ^ 2 +
        ((Fintype.card F : ℝ) + 1) * (K : ℝ) * (A'.card : ℝ))) :
    let k := Nat.sqrt (8 * A'.card) + 1
    let ℒ₂ := Finset.univ \ richBisectorLines A' k K
    let E : ℝ := ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2
    let q : ℝ := (Fintype.card F : ℝ)
    let n' : ℝ := (A'.card : ℝ)
    E ≤ (Cg + 64) * (n' * Real.sqrt n' *
          Real.sqrt ((isoscelesTriples A' A' : ℝ) + n' ^ 2) +
        (k : ℝ) * n' ^ 2 + (q + 1) * (K : ℝ) * n' + n' ^ 4 / q ^ 2) := by
  classical
  let p := Fintype.card F
  let q : ℝ := (p : ℝ)
  let n' : ℝ := (A'.card : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q, p]; exact_mod_cast hp3
  have hq0 : 0 < q := by linarith
  let k := Nat.sqrt (8 * A'.card) + 1
  let ℒ₂ := Finset.univ \ richBisectorLines A' k K
  let E : ℝ := ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2
  have hμ_nn : ∀ x : F × F, 0 ≤ μIso ι A' x := fun x ↦ by
    dsimp only [μIso]
    exact div_nonneg (by positivity) (by linarith [hq3])
  have hpt : E ≤ (∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, (goodBisectorQuads A' ℓ : ℝ)) +
      4 * (∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ lineFinset ℓ,
        ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2) +
      4 * (∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ (lineFinset ℓ).offDiag,
        μIso ι A' x.1 * μIso ι A' x.2) := by
    calc E ≤ ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι,
          ((goodBisectorQuads A' ℓ : ℝ) +
            4 * ∑ x ∈ lineFinset ℓ, ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 +
            4 * ∑ x ∈ (lineFinset ℓ).offDiag, μIso ι A' x.1 * μIso ι A' x.2) :=
          sum_le_sum fun ℓ hℓ ↦
            sq_bisectorMult_sub_two_bAvg_le h2 hι A' (mem_filter.mp (mem_inter.mp hℓ).2).2
      _ = (∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, (goodBisectorQuads A' ℓ : ℝ)) +
          4 * (∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ∑ x ∈ lineFinset ℓ,
            ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2) +
          4 * (∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ∑ x ∈ (lineFinset ℓ).offDiag,
            μIso ι A' x.1 * μIso ι A' x.2) := by
          simp_rw [sum_add_distrib, ← mul_sum]
      _ ≤ _ := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦
              sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)))
          (mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦
              sum_nonneg fun x _ ↦ mul_nonneg (hμ_nn x.1) (hμ_nn x.2)) (by norm_num))
  have hgood_le : ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, (goodBisectorQuads A' ℓ : ℝ) ≤
      Cg * (n' * Real.sqrt n' * Real.sqrt ((isoscelesTriples A' A' : ℝ) + n' ^ 2) +
        (k : ℝ) * n' ^ 2 + (q + 1) * (K : ℝ) * n') := by
    have hsub : ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, (goodBisectorQuads A' ℓ : ℝ) ≤
        ((∑ ℓ ∈ ℒ₂, goodBisectorQuads A' ℓ : ℕ) : ℝ) := by
      push_cast
      exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ ↦ Nat.cast_nonneg _
    exact hsub.trans hgood
  have hD_le := sum_mIso_sub_muIso_sq_le h2 hι A' K hU hV
  have hoff_le := sum_offDiag_μIso_le h2 hι A'
  have h4off : 4 * (n' ^ 4 / (q - 1) ^ 2) ≤ 16 * (n' ^ 4 / q ^ 2) := by
    have hq2 : q ≤ 2 * (q - 1) := by linarith
    have hsq : q ^ 2 ≤ 4 * (q - 1) ^ 2 := by
      calc q ^ 2 ≤ (2 * (q - 1)) ^ 2 := pow_le_pow_left₀ hq0.le hq2 2
        _ = 4 * (q - 1) ^ 2 := by ring
    rw [show 4 * (n' ^ 4 / (q - 1) ^ 2) = (4 * n' ^ 4) / (q - 1) ^ 2 by ring,
      show 16 * (n' ^ 4 / q ^ 2) = (16 * n' ^ 4) / q ^ 2 by ring,
      div_le_div_iff₀ (pow_pos (by linarith : 0 < q - 1) 2) (pow_pos hq0 2)]
    calc 4 * n' ^ 4 * q ^ 2
        ≤ 4 * n' ^ 4 * (4 * (q - 1) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 16 * n' ^ 4 * (q - 1) ^ 2 := by ring
  have hX0 : 0 ≤ n' * Real.sqrt n' * Real.sqrt ((isoscelesTriples A' A' : ℝ) + n' ^ 2) := by
    positivity
  have hY0 : 0 ≤ (k : ℝ) * n' ^ 2 := by positivity
  have hZ0 : 0 ≤ (K : ℝ) * n' := by positivity
  have hW0 : 0 ≤ n' ^ 4 / q ^ 2 := by positivity
  have hD4 : 4 * (8 * q * (K : ℝ) * n') ≤ 64 * ((q + 1) * (K : ℝ) * n') := by
    have : 0 ≤ q * ((K : ℝ) * n') := mul_nonneg hq0.le hZ0
    linarith
  have hsum_comb :
      Cg * (n' * Real.sqrt n' * Real.sqrt ((isoscelesTriples A' A' : ℝ) + n' ^ 2) +
        (k : ℝ) * n' ^ 2 + (q + 1) * (K : ℝ) * n') +
      64 * ((q + 1) * (K : ℝ) * n') + 16 * (n' ^ 4 / q ^ 2) ≤
      (Cg + 64) * (n' * Real.sqrt n' * Real.sqrt ((isoscelesTriples A' A' : ℝ) + n' ^ 2) +
        (k : ℝ) * n' ^ 2 + (q + 1) * (K : ℝ) * n' + n' ^ 4 / q ^ 2) := by
    have hCg0 : 0 ≤ Cg := by linarith
    have h1 : 0 ≤ 64 * (n' * Real.sqrt n' *
        Real.sqrt ((isoscelesTriples A' A' : ℝ) + n' ^ 2)) := by linarith
    have h2 : 0 ≤ 64 * ((k : ℝ) * n' ^ 2) := by linarith
    have h3 : 0 ≤ Cg * (n' ^ 4 / q ^ 2) := mul_nonneg hCg0 hW0
    linarith
  linarith [hpt, hgood_le, hD_le, hoff_le, h4off, hD4, hsum_comb]

private lemma window_exponent_bounds {q n : ℝ} (hq3 : (3 : ℝ) ≤ q) (hqn : q < n)
    (hle : n ≤ q ^ (4 / 3 : ℝ)) :
    let K : ℕ := ⌊n ^ (4 / 3 : ℝ) / q ^ (2 / 3 : ℝ)⌋₊ + 1
    1 ≤ K ∧
    n ^ 3 / (K : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ∧
    q * Real.sqrt (K : ℝ) * n ≤ Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) ∧
    q ^ (1 / 2 : ℝ) * n ^ (7 / 4 : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ∧
    n ^ 2 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < n := by linarith
  let Kreal : ℝ := n ^ (4 / 3 : ℝ) / q ^ (2 / 3 : ℝ)
  have hKreal_gt1 : 1 < Kreal := by
    have h1 : q ^ (2 / 3 : ℝ) < n ^ (2 / 3 : ℝ) := Real.rpow_lt_rpow hq0.le hqn (by norm_num)
    have h2' : n ^ (2 / 3 : ℝ) ≤ n ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    dsimp only [Kreal]
    rw [one_lt_div (by positivity)]
    linarith
  let K : ℕ := ⌊Kreal⌋₊ + 1
  have hKpos : 1 ≤ K := by omega
  have hK_ge : Kreal ≤ (K : ℝ) := by
    dsimp only [K]; push_cast; exact (Nat.lt_floor_add_one Kreal).le
  have hK_le : (K : ℝ) ≤ 2 * Kreal := by
    have hfl : (⌊Kreal⌋₊ : ℝ) ≤ Kreal := Nat.floor_le (by linarith)
    dsimp only [K]; push_cast; linarith
  have h_n3_K : n ^ 3 / (K : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by
    have h1 : n ^ 3 / (K : ℝ) ≤ n ^ 3 / Kreal :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hK_ge
    refine h1.trans_eq ?_
    dsimp only [Kreal]
    rw [div_div_eq_mul_div, mul_comm (n ^ 3), mul_div_assoc]
    congr 1
    rw [← Real.rpow_natCast n 3, ← Real.rpow_sub hn0]
    norm_num
  have h_q_sqrtK_n :
      q * Real.sqrt (K : ℝ) * n ≤ Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by
    have hsq : Real.sqrt (K : ℝ) ≤ Real.sqrt 2 * (n ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ)) := by
      calc Real.sqrt (K : ℝ) ≤ Real.sqrt (2 * Kreal) := Real.sqrt_le_sqrt hK_le
        _ = Real.sqrt 2 * Real.sqrt Kreal := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (n ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ)) := by
            congr 1
            dsimp only [Kreal]
            rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hn0.le, ← Real.rpow_mul hq0.le]
            norm_num
    calc q * Real.sqrt (K : ℝ) * n
        ≤ q * (Real.sqrt 2 * (n ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ))) * n := by gcongr
      _ = Real.sqrt 2 * ((q / q ^ (1 / 3 : ℝ)) * (n ^ (2 / 3 : ℝ) * n)) := by ring
      _ = Real.sqrt 2 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by
          congr 2
          · nth_rw 1 [← Real.rpow_one q]
            rw [← Real.rpow_sub hq0]; norm_num
          · nth_rw 2 [← Real.rpow_one n]
            rw [← Real.rpow_add hn0]; norm_num
  have h_n74 : q ^ (1 / 2 : ℝ) * n ^ (7 / 4 : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by
    have hnq2 : n ≤ q ^ 2 := by
      calc n ≤ q ^ (4 / 3 : ℝ) := hle
        _ ≤ q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = q ^ 2 := Real.rpow_two q
    have hpow : n ^ (1 / 12 : ℝ) ≤ q ^ (1 / 6 : ℝ) := by
      calc n ^ (1 / 12 : ℝ) ≤ (q ^ 2) ^ (1 / 12 : ℝ) :=
            Real.rpow_le_rpow hn0.le hnq2 (by norm_num)
        _ = q ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le]; norm_num
    calc q ^ (1 / 2 : ℝ) * n ^ (7 / 4 : ℝ)
        = q ^ (1 / 2 : ℝ) * (n ^ (5 / 3 : ℝ) * n ^ (1 / 12 : ℝ)) := by
          rw [← Real.rpow_add hn0]; norm_num
      _ ≤ q ^ (1 / 2 : ℝ) * (n ^ (5 / 3 : ℝ) * q ^ (1 / 6 : ℝ)) := by gcongr
      _ = (q ^ (1 / 2 : ℝ) * q ^ (1 / 6 : ℝ)) * n ^ (5 / 3 : ℝ) := by ring
      _ = q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by rw [← Real.rpow_add hq0]; norm_num
  have h_n2 : n ^ 2 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 := by
    have h1 : (1 : ℝ) ≤ q ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith [sq_nonneg n]
  exact ⟨hKpos, h_n3_K, h_q_sqrtK_n, h_n74, h_n2⟩

/-- Core window bound: for any prime field `F` with `3 ≤ |F|` and any `A : Finset (F × F)` with
`|F| < |A| ≤ |F| ^ (4 / 3)`,
`isoscelesTriples A A ≤`
`C * (|A| ^ 3 / |F| + |F| ^ (2 / 3) * |A| ^ (5 / 3) + |F| ^ (1 / 4) * |A| ^ 2)`. -/
theorem exists_isoscelesTriples_prime_window_le : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      Nat.Prime (Fintype.card F) → 3 ≤ Fintype.card F →
      ∀ (A : Finset (F × F)),
        Fintype.card F < A.card →
        (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (4 / 3 : ℝ) →
        (isoscelesTriples A A : ℝ) ≤
          C * ((A.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
               (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) * (A.card : ℝ) ^ (5 / 3 : ℝ) +
               (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ 2) := by
  obtain ⟨Cg, hCg1, hGood⟩ := sum_goodBisectorQuads_L2_le.{u}
  obtain ⟨K73, hK73, h73⟩ := exists_isoscelesTriples_le_rpow_seven_thirds.{u}
  let C_rad : ℝ := Real.sqrt (Cg + 64)
  let C_main : ℝ := 2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
    1 + 4 * (C_rad ^ (4 / 3 : ℝ)) + 6 + K73
  refine ⟨C_main, by positivity, ?_⟩
  intro F _ _ _ hp_prime hp3 A hlt_A hle_A
  classical
  let p := Fintype.card F
  let q : ℝ := (p : ℝ)
  let n : ℝ := (A.card : ℝ)
  have hringChar : ringChar F = p := ringChar_eq_card_of_prime hp_prime
  have hF2 : ringChar F ≠ 2 := by rw [hringChar]; omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q, p]; exact_mod_cast hp3
  have hq0 : 0 < q := by linarith
  have hqn : q < n := by dsimp only [q, n, p]; exact_mod_cast hlt_A
  have hn0 : 0 < n := by linarith
  have hTarget_nn :
      0 ≤ n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 := by
    positivity
  -- Parameter `K = ⌊n ^ (4 / 3) / q ^ (2 / 3)⌋₊ + 1` and key window exponent bounds.
  let K : ℕ := ⌊n ^ (4 / 3 : ℝ) / q ^ (2 / 3 : ℝ)⌋₊ + 1
  obtain ⟨hKpos, h_n3_K, h_q_sqrtK_n, h_n74, h_n2⟩ := window_exponent_bounds hq3 hqn hle_A
  -- Shared closure step for both `p ≡ 1 (mod 4)` and `p ≡ 3 (mod 4)`.
  have hsolve : ∀ (A' : Finset (F × F)), A' ⊆ A → p < A'.card →
      let k := Nat.sqrt (8 * A'.card) + 1
      ∀ (E : ℝ), 0 ≤ E →
        (isoscelesTriples A' A' : ℝ) ≤
          (A'.card : ℝ) ^ 3 / q + 2 * (A'.card : ℝ) ^ 3 / q + 16 * (A'.card : ℝ) ^ 3 / (K : ℝ) +
            4 * (A'.card : ℝ) ^ 2 + Real.sqrt (q * (A'.card : ℝ) * E) →
        E ≤ (Cg + 64) * ((A'.card : ℝ) * Real.sqrt A'.card *
              Real.sqrt ((isoscelesTriples A' A' : ℝ) + (A'.card : ℝ) ^ 2) +
            (k : ℝ) * (A'.card : ℝ) ^ 2 +
            (q + 1) * (K : ℝ) * (A'.card : ℝ) +
            (A'.card : ℝ) ^ 4 / q ^ 2) →
        (isoscelesTriples A' A' : ℝ) ≤
          (2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
            1 + 4 * (C_rad ^ (4 / 3 : ℝ))) *
          (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2) := by
    intro A' hA' hA'p k E hE0 hT_le hE_le
    let n' : ℝ := (A'.card : ℝ)
    have hn'q : q < n' := by dsimp only [q, n']; exact_mod_cast hA'p
    have hn'n : n' ≤ n := by dsimp only [n', n]; exact_mod_cast card_le_card hA'
    have hn'0 : 0 < n' := by linarith
    have hk_le : (k : ℝ) ≤ 4 * Real.sqrt n' := by
      have hs : (Nat.sqrt (8 * A'.card) : ℝ) ≤ Real.sqrt (8 * n') := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        have := Nat.sqrt_le (8 * A'.card)
        have h1 : ((Nat.sqrt (8 * A'.card) : ℕ) : ℝ) ^ 2 ≤ (8 * A'.card : ℕ) := by
          exact_mod_cast (by simpa [sq] using this)
        push_cast at h1; linarith
      have h8 : Real.sqrt (8 * n') ≤ 3 * Real.sqrt n' := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 8 ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg n']
      have h1_le : (1 : ℝ) ≤ Real.sqrt n' := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [k]; push_cast; linarith
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    exact solve_window_energy_ineq hCg1 hq3 hn'q hn'n hKposR (Nat.cast_nonneg _) hk_le
      h_n3_K h_q_sqrtK_n h_n74 h_n2 hT_le hE_le
  -- Split on whether `-1` is a square in `F`.
  by_cases hsq : ∃ ι : F, ι ^ 2 = -1
  · -- BRANCH 2 (`p ≡ 1 (mod 4)`): prune heavy isotropic lines + 5-line pointwise balance.
    obtain ⟨ι, hι⟩ := hsq
    obtain ⟨A', hA'_sub, hU, hV, hprune⟩ := prune_heavy_isotropic_lines hF2 hι A K
    have hpruneR : (isoscelesTriples A A : ℝ) ≤
        (isoscelesTriples A' A' : ℝ) + 6 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by
      have h1 : (isoscelesTriples A A : ℝ) * (K : ℝ) ≤
          (isoscelesTriples A' A' : ℝ) * (K : ℝ) + 6 * n ^ 3 := by
        dsimp only [n]; exact_mod_cast hprune
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      have h2' :
          (isoscelesTriples A A : ℝ) ≤ (isoscelesTriples A' A' : ℝ) + 6 * (n ^ 3 / (K : ℝ)) := by
        rw [← mul_le_mul_iff_left₀ hKposR]
        calc (isoscelesTriples A A : ℝ) * (K : ℝ)
            ≤ (isoscelesTriples A' A' : ℝ) * (K : ℝ) + 6 * n ^ 3 := h1
          _ = ((isoscelesTriples A' A' : ℝ) + 6 * (n ^ 3 / (K : ℝ))) * (K : ℝ) := by
              field_simp [hKposR.ne']
      linarith [h2', h_n3_K]
    by_cases hA'small : A'.card ≤ p
    · -- `|A'| ≤ p`: apply `7 / 3` bound directly.
      have hchar' : ringChar F ≠ 0 → (A'.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ) := fun _ ↦ by
        rw [hringChar]
        calc (A'.card : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hA'small
          _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
          _ ≤ q ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h73A' := h73 F h2 A' hchar'
      have hA'73 : (A'.card : ℝ) ^ (7 / 3 : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by
        have hn'q : (A'.card : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hA'small
        have hn'n : (A'.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast card_le_card hA'_sub
        calc (A'.card : ℝ) ^ (7 / 3 : ℝ)
            = (A'.card : ℝ) ^ (2 / 3 : ℝ) * (A'.card : ℝ) ^ (5 / 3 : ℝ) := by
              rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
          _ ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by gcongr
      have hS2 : q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ≤
          n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 := by
        linarith [show 0 ≤ n ^ 3 / q by positivity, show 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 by positivity]
      have hC_ge : K73 + 6 ≤ C_main := by
        dsimp only [C_main]
        linarith [show 0 ≤ 2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad *
          (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) + 1 + 4 * (C_rad ^ (4 / 3 : ℝ)) by positivity]
      calc (isoscelesTriples A A : ℝ)
          ≤ (isoscelesTriples A' A' : ℝ) + 6 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := hpruneR
        _ ≤ K73 * (A'.card : ℝ) ^ (7 / 3 : ℝ) + 6 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by
            linarith [h73A']
        _ ≤ K73 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) +
              6 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by
            have hK0 : 0 ≤ K73 := by linarith
            linarith [mul_le_mul_of_nonneg_left hA'73 hK0]
        _ = (K73 + 6) * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by ring
        _ ≤ (K73 + 6) * (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) +
              q ^ (1 / 4 : ℝ) * n ^ 2) := mul_le_mul_of_nonneg_left hS2 (by linarith)
        _ ≤ C_main * (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) +
              q ^ (1 / 4 : ℝ) * n ^ 2) := mul_le_mul_of_nonneg_right hC_ge hTarget_nn
    · push Not at hA'small
      let k := Nat.sqrt (8 * A'.card) + 1
      have hk1 : 1 ≤ k := by omega
      have hk8 : 8 * A'.card ≤ k ^ 2 := by
        dsimp only [k]; rw [sq]; exact (Nat.lt_succ_sqrt (8 * A'.card)).le
      let ℒ₁ := richBisectorLines A' k K
      let ℒ₂ := Finset.univ \ ℒ₁
      let n' : ℝ := (A'.card : ℝ)
      have hn'n : n' ≤ n := by dsimp only [n', n]; exact_mod_cast card_le_card hA'_sub
      have hchar' : ringChar F ≠ 0 → n' * Real.sqrt n' ≤ (ringChar F : ℝ) ^ 2 := fun _ ↦ by
        rw [hringChar]
        have hn'sq : n' * Real.sqrt n' ≤ n * Real.sqrt n :=
          mul_le_mul hn'n (Real.sqrt_le_sqrt hn'n) (Real.sqrt_nonneg _) hn0.le
        calc n' * Real.sqrt n' ≤ n * Real.sqrt n := hn'sq
          _ = n ^ (3 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hn0.le (by norm_num),
                Real.rpow_one, Real.sqrt_eq_rpow]
          _ ≤ (q ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hn0.le hle_A (by norm_num)
          _ = q ^ 2 := by rw [← Real.rpow_mul hq0.le]; norm_num
      have hle_A' : (A'.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (4 / 3 : ℝ) := hn'n.trans hle_A
      let E : ℝ := ∑ ℓ ∈ ℒ₂ ∩ nonIsoLines ι, ((bisectorMult A' ℓ : ℝ) - 2 * bAvg ι A' ℓ) ^ 2
      have hE0 : 0 ≤ E := sum_nonneg fun _ _ ↦ sq_nonneg _
      have hT_le := prime_window_iso_T_le hF2 hp3 hι A' K hKpos hA'small hle_A'
      have hgood := hGood F h2 A' k K hk1 hk8 hchar'
      have hE_le := prime_window_iso_E_le h2 hp3 hι A' K hU hV hCg1 hgood
      have hT' := hsolve A' hA'_sub hA'small E hE0 hT_le hE_le
      have hS2 : q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ≤
          n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 := by
        linarith [show 0 ≤ n ^ 3 / q by positivity, show 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 by positivity]
      have hC_ge : (2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
          1 + 4 * (C_rad ^ (4 / 3 : ℝ))) + 6 ≤ C_main := by
        dsimp only [C_main]; linarith [hK73]
      calc (isoscelesTriples A A : ℝ)
          ≤ (isoscelesTriples A' A' : ℝ) + 6 * (q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := hpruneR
        _ ≤ (2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
              1 + 4 * (C_rad ^ (4 / 3 : ℝ))) *
              (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2) +
            6 * (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2) :=
            add_le_add hT' (mul_le_mul_of_nonneg_left hS2 (by norm_num))
        _ = ((2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
              1 + 4 * (C_rad ^ (4 / 3 : ℝ))) + 6) *
            (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2) := by ring
        _ ≤ C_main * (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) +
              q ^ (1 / 4 : ℝ) * n ^ 2) := mul_le_mul_of_nonneg_right hC_ge hTarget_nn
  · -- BRANCH 1 (`p ≡ 3 (mod 4)`): no isotropic vectors exist.
    let k := Nat.sqrt (8 * A.card) + 1
    have hk1 : 1 ≤ k := by omega
    have hk8 : 8 * A.card ≤ k ^ 2 := by
      dsimp only [k]; rw [sq]; exact (Nat.lt_succ_sqrt (8 * A.card)).le
    have hchar' : ringChar F ≠ 0 → n * Real.sqrt n ≤ (ringChar F : ℝ) ^ 2 := fun _ ↦ by
      rw [hringChar]
      calc n * Real.sqrt n = n ^ (3 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hn0.le (by norm_num),
              Real.rpow_one, Real.sqrt_eq_rpow]
        _ ≤ (q ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hn0.le hle_A (by norm_num)
        _ = q ^ 2 := by rw [← Real.rpow_mul hq0.le]; norm_num
    have hgood := hGood F h2 A k K hk1 hk8 hchar'
    obtain ⟨hT_le, hE_le⟩ := prime_window_no_iso_branch hF2 hsq A K hKpos hlt_A hCg1 hgood
    let E : ℝ := ∑ ℓ ∈ Finset.univ \ richBisectorLines A k K, (bisectorMult A ℓ : ℝ) ^ 2
    have hE0 : 0 ≤ E := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hT := hsolve A Subset.rfl hlt_A E hE0 hT_le hE_le
    have hC_ge : 2 * (1 + 2 + 16 + 4 + 4 + 2 * C_rad * (Real.sqrt 4 + 2 * Real.sqrt 2 + 4)) +
        1 + 4 * (C_rad ^ (4 / 3 : ℝ)) ≤ C_main := by dsimp only [C_main]; linarith [hK73]
    exact hT.trans (mul_le_mul_of_nonneg_right hC_ge hTarget_nn)

/-- **Full prime-field non-isotropic isosceles triple bound** for ALL `Z : Finset (F × F)` and ALL
prime fields `F` (covering `p = 2`, `|Z| ≤ p`, `p < |Z| ≤ p ^ (4 / 3)`, and `|Z| > p ^ (4 / 3)`). -/
theorem exists_isoscelesTriples_prime_le : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      Nat.Prime (Fintype.card F) →
      ∀ (Z : Finset (F × F)),
        (isoscelesTriples Z Z : ℝ) ≤
          C * ((Z.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
               (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
               (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  obtain ⟨Cw, hCw, hwin⟩ := exists_isoscelesTriples_prime_window_le.{u}
  obtain ⟨K73, hK73, h73⟩ := exists_isoscelesTriples_le_rpow_seven_thirds.{u}
  refine ⟨max (max Cw K73) 6, by positivity, ?_⟩
  intro F _ _ _ hp Z
  let p := Fintype.card F
  let q : ℝ := (p : ℝ)
  let n : ℝ := (Z.card : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr hp.pos
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hTarget_nn :
      0 ≤ n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 := by
    positivity
  have hS1 :
      n ^ 3 / q ≤ n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 := by
    linarith [show 0 ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) by positivity,
      show 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 by positivity]
  have hS2 : q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ≤
      n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 := by
    linarith [show 0 ≤ n ^ 3 / q by positivity, show 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 by positivity]
  by_cases hp2 : p = 2
  · have htriv : isoscelesTriples Z Z ≤ Z.card ^ 3 := by
      rw [isoscelesTriples_def]
      exact (card_filter_le _ _).trans_eq (by rw [card_product, card_product]; ring)
    have hR : (isoscelesTriples Z Z : ℝ) ≤ 2 * (n ^ 3 / q) := by
      have h1 : (isoscelesTriples Z Z : ℝ) ≤ n ^ 3 := by dsimp only [n]; exact_mod_cast htriv
      have hq2 : q = 2 := by dsimp only [q]; exact_mod_cast hp2
      rw [hq2]; linarith
    have hC6 : (6 : ℝ) ≤ max (max Cw K73) 6 := le_max_right _ _
    nlinarith [hR, hS1, hC6, hTarget_nn]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hringChar : ringChar F = p := ringChar_eq_card_of_prime hp
    have hF2 : ringChar F ≠ 2 := by rw [hringChar]; omega
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
    by_cases hle_p : Z.card ≤ p
    · -- Regime `|Z| ≤ p`: `7 / 3` bound.
      have hchar : ringChar F ≠ 0 → n ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ) := fun _ ↦ by
        rw [hringChar]
        have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hp.one_le
        calc n ≤ q := by dsimp only [n, q]; exact_mod_cast hle_p
          _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
          _ ≤ q ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      have hbound := h73 F h2 Z hchar
      have h73_le : n ^ (7 / 3 : ℝ) ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by
        have hnq : n ≤ q := by dsimp only [n, q]; exact_mod_cast hle_p
        calc n ^ (7 / 3 : ℝ) = n ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by
              rw [← Real.rpow_add' hn_nn (by norm_num)]; norm_num
          _ ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by gcongr
      have hCK : K73 ≤ max (max Cw K73) 6 := (le_max_right Cw K73).trans (le_max_left _ _)
      nlinarith [hbound, h73_le, hS2, hCK, hTarget_nn]
    · push Not at hle_p
      by_cases hle_43 : n ≤ q ^ (4 / 3 : ℝ)
      · -- Core window `p < |Z| ≤ p ^ (4 / 3)`.
        have hbound := hwin F hp hp3 Z hle_p hle_43
        have hCW : Cw ≤ max (max Cw K73) 6 := (le_max_left Cw K73).trans (le_max_left _ _)
        nlinarith [hbound, hCW, hTarget_nn]
      · -- Large-set regime `|Z| > p ^ (4 / 3)`: Vinh + HLRN gives `≤ 6 n^3 / p`.
        push Not at hle_43
        have hvinh := isoscelesTriples_le_of_bisectorEnergy hF2 Z Z
        have hqn : q < n := by dsimp only [q, n]; exact_mod_cast hle_p
        have hq2_le : q ^ 2 ≤ n ^ (3 / 2 : ℝ) := by
          calc q ^ 2 = (q ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
                rw [← Real.rpow_mul hq_pos.le]; norm_num
            _ ≤ n ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle_43.le (by norm_num)
        have hrad_le : Real.sqrt q * Real.sqrt n * Real.sqrt (n ^ 4 / q ^ 2 + 5 * q * n ^ 2) ≤
            5 * (n ^ 3 / q) := by
          have hsq : q * n * (n ^ 4 / q ^ 2 + 5 * q * n ^ 2) ≤ (5 * (n ^ 3 / q)) ^ 2 := by
            have h1 : q * n * (n ^ 4 / q ^ 2 + 5 * q * n ^ 2) = n ^ 5 / q + 5 * q ^ 2 * n ^ 3 := by
              field_simp [hq_pos.ne']
            have h2' : (5 * (n ^ 3 / q)) ^ 2 = 25 * (n ^ 6 / q ^ 2) := by ring
            rw [h1, h2']
            have ht1 : n ^ 5 / q ≤ n ^ 6 / q ^ 2 := by
              rw [div_le_div_iff₀ hq_pos (by positivity)]
              nlinarith [mul_nonneg (pow_nonneg hn_nn 5) hq_pos.le, hqn]
            have ht2 : q ^ 2 * n ^ 3 ≤ n ^ 6 / q ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              have hq4 : q ^ 4 ≤ n ^ 3 := by
                have := pow_le_pow_left₀ (by positivity) hq2_le 2
                rw [← Real.rpow_natCast (n ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hn_nn] at this
                norm_num at this
                linarith
              nlinarith [pow_nonneg hn_nn 3]
            have hpos : 0 ≤ n ^ 6 / q ^ 2 := by positivity
            linarith
          calc Real.sqrt q * Real.sqrt n * Real.sqrt (n ^ 4 / q ^ 2 + 5 * q * n ^ 2)
              = Real.sqrt (q * n * (n ^ 4 / q ^ 2 + 5 * q * n ^ 2)) := by
                rw [← Real.sqrt_mul hq_pos.le, ← Real.sqrt_mul (by positivity)]
            _ ≤ Real.sqrt ((5 * (n ^ 3 / q)) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 5 * (n ^ 3 / q) := Real.sqrt_sq (by positivity)
        have htot : (isoscelesTriples Z Z : ℝ) ≤ 6 * (n ^ 3 / q) := by
          have hmain : n * n ^ 2 / q = n ^ 3 / q := by ring
          linarith [hvinh, hrad_le, hmain]
        have hC6 : (6 : ℝ) ≤ max (max Cw K73) 6 := le_max_right _ _
        nlinarith [htot, hS1, hC6, hTarget_nn]

end PrimeWindow

end PlanarDistance
