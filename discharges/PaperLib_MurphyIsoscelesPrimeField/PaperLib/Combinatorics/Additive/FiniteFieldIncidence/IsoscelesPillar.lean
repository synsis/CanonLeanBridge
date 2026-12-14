module

public import PaperLib.Combinatorics.FiniteFieldIncidence.IsoscelesTriples

import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.PlanarDistance.IsoscelesPrimeField

/-!
# Murphy–Petridis–Pham–Rudnev–Stevens Nonzero-Distance Isosceles Triple Bound

This module proves the prime-field bound of Murphy, Petridis, Pham, Rudnev, and Stevens
(*J. London Math. Soc.* (2) 105 (2022), no. 1, 469–499, Theorem 4) on planar nonzero-distance
isosceles triples (`FiniteFieldIncidence.nonzeroIsoscelesTriples`) under standard Lean axioms,
derives its `ZMod p` and super-critical `|Z| ≳ p ^ (5 / 4)` corollaries, and proves three
companion results under standard Lean axioms:

1. **Prime-field pillar (`murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`)**:
   there exists an absolute constant `C > 0` such that for every finite field `F` of prime
   cardinality and every `Z ⊆ F × F`,
   `((nonzeroIsoscelesTriples Z).card : ℝ) ≤ C * (|Z| ^ 3 / |F| + |F| ^ (2 / 3) * |Z| ^ (5 / 3)
   + |F| ^ (1 / 4) * |Z| ^ 2)`, together with specializations to
   `ZMod p` (`exists_const_card_nonzeroIsoscelesTriples_zmod_le`) and the cubic regime
   `C₀ * p ^ (5 / 4) ≤ |Z|` (`exists_const_card_nonzeroIsoscelesTriples_le_cubic_div_prime`).
2. **Unconditional small-set and large-set base regimes under standard Lean axioms**:
   - when `|Z| ≤ |F| ^ (1 / 2)` over any finite ring `F`,
     `((nonzeroIsoscelesTriples Z).card : ℝ) ≤ |F| ^ (2 / 3) * |Z| ^ (5 / 3)`
     (`card_nonzeroIsoscelesTriples_le_of_le_sqrt`);
   - when `|F| ^ (3 / 2) ≤ |Z|` over any finite field `F` with `ringChar F ≠ 2`, Vinh's
     perpendicular-bisector bound yields
     `((nonzeroIsoscelesTriples Z).card : ℝ) ≤ 3 * (|Z| ^ 3 / |F| + |F| ^ (1 / 4) * |Z| ^ 2)`
     (`card_nonzeroIsoscelesTriples_le_of_rpow_three_halves_le`).
3. **Unconditional non-prime finite-field sharpness counterexample under standard Lean axioms**:
   infinitely many primes `p` satisfy `¬ IsSquare (-1 : ZMod p)`
   (`exists_prime_gt_and_not_isSquare_neg_one`), every finite ring plane `F × F` determines at
   least `|F| ^ 5` ordered isosceles triples (`card_isoscelesTriples_univ_ge`), and embedding the
   subplane `ZMod p × ZMod p` into `GaloisField p 2 × GaloisField p 2` refutes any uniform bound
   of the prime-field shape over general finite fields when `Nat.Prime (Fintype.card F)` is
   omitted (`not_exists_const_nonzeroIsoscelesTriples_general_finiteField`).

## Main declarations

- `PaperLib.FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`
- `PaperLib.FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_zmod_le`
- `PaperLib.FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_le_cubic_div_prime`
- `PaperLib.FiniteFieldIncidence.card_nonzeroIsoscelesTriples_le_of_le_sqrt`
- `PaperLib.FiniteFieldIncidence.card_nonzeroIsoscelesTriples_le_of_rpow_three_halves_le`
- `PaperLib.FiniteFieldIncidence.exists_prime_gt_and_not_isSquare_neg_one`
- `PaperLib.FiniteFieldIncidence.card_isoscelesTriples_univ_ge`
- `PaperLib.FiniteFieldIncidence.not_exists_const_nonzeroIsoscelesTriples_general_finiteField`
-/

public section

open FiniteFieldIncidence

namespace PaperLib.FiniteFieldIncidence

universe u

/-! ### 1. Prime-field isosceles triple bound and `ZMod p` corollaries -/

private lemma card_nonzeroIsoscelesTriples_le_cube {F : Type*} [Ring F] (Z : Finset (F × F)) :
    (nonzeroIsoscelesTriples Z).card ≤ Z.card ^ 3 := by
  rw [nonzeroIsoscelesTriples_def]
  let _ := Classical.decEq F
  calc ((Z ×ˢ Z ×ˢ Z).filter _).card
      ≤ (Z ×ˢ Z ×ˢ Z).card := Finset.card_filter_le _ _
    _ = Z.card ^ 3 := by
        simp only [Finset.card_product]
        ring

/-- Over any field with `(2 : F) ≠ 0`, an isosceles triple `(a, b, c)` with nonzero legs and
isotropic base `planarNormSq (b - c) = 0` must be degenerate (`b = c`). -/
private lemma eq_of_planarNormSq_sub_eq_of_ne_zero_of_sub_eq_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b c : F × F}
    (heq : PlanarDistance.planarNormSq (a - b) = PlanarDistance.planarNormSq (a - c))
    (hnz : PlanarDistance.planarNormSq (a - b) ≠ 0)
    (hbc : PlanarDistance.planarNormSq (b - c) = 0) : b = c := by
  let u : F × F := a - b
  let v : F × F := a - c
  have hu : u.1 ^ 2 + u.2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
    simpa only [u, v, PlanarDistance.planarNormSq_def] using heq
  have hu_nz : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    simpa only [u, PlanarDistance.planarNormSq_def] using hnz
  have huv : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = 0 := by
    have hsub : b - c = v - u := by simp [u, v]
    rw [hsub, PlanarDistance.planarNormSq_def] at hbc
    simpa only [Prod.fst_sub, Prod.snd_sub] using hbc
  have hdot : u.1 * v.1 + u.2 * v.2 - (u.1 ^ 2 + u.2 ^ 2) = 0 := by
    have h2dot : 2 * (u.1 * v.1 + u.2 * v.2 - (u.1 ^ 2 + u.2 ^ 2)) = 0 := by
      linear_combination -(huv + hu)
    exact (mul_eq_zero.mp h2dot).resolve_left h2
  have hcross : u.1 * v.2 - u.2 * v.1 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination
      -(u.1 ^ 2 + u.2 ^ 2) * hu - (u.1 * v.1 + u.2 * v.2 + (u.1 ^ 2 + u.2 ^ 2)) * hdot
  have hv1 : (u.1 ^ 2 + u.2 ^ 2) * (v.1 - u.1) = 0 := by
    linear_combination u.1 * hdot - u.2 * hcross
  have hv2 : (u.1 ^ 2 + u.2 ^ 2) * (v.2 - u.2) = 0 := by
    linear_combination u.2 * hdot + u.1 * hcross
  have h1 : v.1 = u.1 := sub_eq_zero.mp ((mul_eq_zero.mp hv1).resolve_left hu_nz)
  have h2' : v.2 = u.2 := sub_eq_zero.mp ((mul_eq_zero.mp hv2).resolve_left hu_nz)
  have hvu : a - c = a - b := Prod.ext h1 h2'
  exact (sub_right_inj.mp hvu).symm

/-- Bridge from `FiniteFieldIncidence.nonzeroIsoscelesTriples` to
`PlanarDistance.isoscelesTriples`: in characteristic `≠ 2`, nonzero-leg triples with isotropic base
are diagonal (`b = c`), contributing at most `|Z| ^ 2`. -/
private lemma card_nonzeroIsoscelesTriples_le_planarDistance_add_sq {F : Type*} [Field F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) (Z : Finset (F × F)) :
    (nonzeroIsoscelesTriples Z).card ≤ PlanarDistance.isoscelesTriples Z Z + Z.card ^ 2 := by
  let T := nonzeroIsoscelesTriples Z
  let Tnoniso := T.filter fun t ↦ PlanarDistance.planarNormSq (t.2.1 - t.2.2) ≠ 0
  let Tiso := T.filter fun t ↦ PlanarDistance.planarNormSq (t.2.1 - t.2.2) = 0
  have hsplit : T.card = Tnoniso.card + Tiso.card := by
    simpa only [Tnoniso, Tiso, Classical.not_not] using
      (Finset.card_filter_add_card_filter_not (s := T)
        (p := fun t ↦ PlanarDistance.planarNormSq (t.2.1 - t.2.2) ≠ 0)).symm
  have h1 : Tnoniso.card ≤ PlanarDistance.isoscelesTriples Z Z := by
    rw [PlanarDistance.isoscelesTriples_def]
    refine Finset.card_le_card fun t ht ↦ ?_
    rcases Finset.mem_filter.mp ht with ⟨htT, hbc⟩
    rcases mem_nonzeroIsoscelesTriples_iff.mp htT with ⟨ha, hb, hc, heq, _⟩
    rw [planarDistSq_eq_planarNormSq_sub, planarDistSq_eq_planarNormSq_sub] at heq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, heq, hbc⟩
  have h2' : Tiso.card ≤ Z.card ^ 2 := by
    calc Tiso.card ≤ (Z ×ˢ Z).card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.1)) ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htT, _⟩
            rcases mem_nonzeroIsoscelesTriples_iff.mp htT with ⟨ha, hb, _, _, _⟩
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩)
          · intro t₁ ht₁ t₂ ht₂ hfst
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht₁) with ⟨ht₁T, hbc₁⟩
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht₂) with ⟨ht₂T, hbc₂⟩
            rcases mem_nonzeroIsoscelesTriples_iff.mp ht₁T with ⟨_, _, _, heq₁, hnz₁⟩
            rcases mem_nonzeroIsoscelesTriples_iff.mp ht₂T with ⟨_, _, _, heq₂, hnz₂⟩
            rw [planarDistSq_eq_planarNormSq_sub, planarDistSq_eq_planarNormSq_sub] at heq₁ heq₂
            rw [planarDistSq_eq_planarNormSq_sub] at hnz₁ hnz₂
            have h1eq : t₁.2.1 = t₁.2.2 :=
              eq_of_planarNormSq_sub_eq_of_ne_zero_of_sub_eq_zero h2 heq₁ hnz₁ hbc₁
            have h2eq : t₂.2.1 = t₂.2.2 :=
              eq_of_planarNormSq_sub_eq_of_ne_zero_of_sub_eq_zero h2 heq₂ hnz₂ hbc₂
            rcases Prod.mk.inj hfst with ⟨ha, hb⟩
            exact Prod.ext ha (Prod.ext hb (h1eq.symm.trans (hb.trans h2eq)))
      _ = Z.card ^ 2 := by rw [Finset.card_product, sq]
  exact hsplit.le.trans (Nat.add_le_add h1 h2')

/-- Prime-field planar nonzero-distance isosceles triple bound of Murphy, Petridis, Pham, Rudnev,
and Stevens (*J. London Math. Soc.* (2) 105 (2022), 469–499): there exists an absolute constant
`C > 0` such that for every finite field `F` of prime cardinality and every finite point set
`Z ⊆ F × F`, the cardinality of `nonzeroIsoscelesTriples Z` is at most
`C * (|Z| ^ 3 / |F| + |F| ^ (2 / 3) * |Z| ^ (5 / 3) + |F| ^ (1 / 4) * |Z| ^ 2)`. -/
theorem murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F],
        Nat.Prime (Fintype.card F) →
          ∀ (Z : Finset (F × F)),
            ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
              C * ((Z.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
                (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
                (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := PlanarDistance.exists_isoscelesTriples_prime_le.{u}
  refine ⟨C₀ + 2, by positivity, fun F _ _ hp Z ↦ ?_⟩
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  let n : ℝ := (Z.card : ℝ)
  have hS1 : 0 ≤ n ^ 3 / q := by positivity
  have hS2 : 0 ≤ q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by positivity
  have hS3 : 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 := by positivity
  by_cases hp2 : Fintype.card F = 2
  · have hcube : ((nonzeroIsoscelesTriples Z).card : ℝ) ≤ n ^ 3 := by
      dsimp only [n]; exact_mod_cast card_nonzeroIsoscelesTriples_le_cube Z
    have hq2 : q = 2 := by dsimp only [q]; exact_mod_cast hp2
    have h2eq : n ^ 3 = 2 * (n ^ 3 / q) := by rw [hq2]; ring
    have hle : 2 * (n ^ 3 / q) ≤
        (C₀ + 2) * (n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2) := by
      nlinarith
    linarith
  · have hrc : ringChar F ≠ 2 := by
      rw [PlanarDistance.ringChar_eq_card_of_prime hp]; exact hp2
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hrc
    have hbridge : ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
        (PlanarDistance.isoscelesTriples Z Z : ℝ) + n ^ 2 := by
      dsimp only [n]
      exact_mod_cast card_nonzeroIsoscelesTriples_le_planarDistance_add_sq h2 Z
    have hmain := hbound F hp Z
    have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hp.one_lt.le
    have hq14 : (1 : ℝ) ≤ q ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    have hn2 : n ^ 2 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 := le_mul_of_one_le_left (sq_nonneg n) hq14
    nlinarith

/-- Specialization of `murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples` to prime
fields `ZMod p`. -/
theorem exists_const_card_nonzeroIsoscelesTriples_zmod_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (Z : Finset (ZMod p × ZMod p)),
        ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
          C * ((Z.card : ℝ) ^ 3 / (p : ℝ) +
            (p : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
            (p : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples
  refine ⟨C, hC, fun p _ Z ↦ ?_⟩
  have hp : Nat.Prime (Fintype.card (ZMod p)) := by rw [ZMod.card p]; exact Fact.out
  simpa only [ZMod.card p] using hbound (ZMod p) hp Z

/-- Above the threshold `C₀ * p ^ (5 / 4) ≤ |Z|` (`C₀ > 0`), both lower-order terms in the
prime-field nonzero-distance isosceles bound are absorbed into `K * (|Z| ^ 3 / p)`. -/
theorem exists_const_card_nonzeroIsoscelesTriples_le_cubic_div_prime
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (Z : Finset (ZMod p × ZMod p)),
        C₀ * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (Z.card : ℝ) →
          ((nonzeroIsoscelesTriples Z).card : ℝ) ≤ K * ((Z.card : ℝ) ^ 3 / (p : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_nonzeroIsoscelesTriples_zmod_le
  refine ⟨C * (1 + (C₀ ^ (4 / 3 : ℝ))⁻¹ + C₀⁻¹), by positivity, fun p _ Z hZ ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  set q : ℝ := (p : ℝ)
  set n : ℝ := (Z.card : ℝ)
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hZ
  have hterm2 : q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * (n ^ 3 / q) := by
    have hrpow : C₀ ^ (4 / 3 : ℝ) * q ^ (5 / 3 : ℝ) ≤ n ^ (4 / 3 : ℝ) := by
      calc C₀ ^ (4 / 3 : ℝ) * q ^ (5 / 3 : ℝ)
          = (C₀ * q ^ (5 / 4 : ℝ)) ^ (4 / 3 : ℝ) := by
            rw [Real.mul_rpow (le_of_lt hC₀) (by positivity), ← Real.rpow_mul (le_of_lt hp_pos)]
            norm_num
        _ ≤ n ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hZ (by norm_num)
    have hq53 : q ^ (5 / 3 : ℝ) ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) := by
      have hc_pos : 0 < C₀ ^ (4 / 3 : ℝ) := by positivity
      calc q ^ (5 / 3 : ℝ) = (C₀ ^ (4 / 3 : ℝ))⁻¹ * (C₀ ^ (4 / 3 : ℝ) * q ^ (5 / 3 : ℝ)) := by
            field_simp [hc_pos.ne']
        _ ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
    have hq_split : q * q ^ (2 / 3 : ℝ) = q ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' (le_of_lt hp_pos) (by norm_num)]; norm_num
    have hn_split : n ^ (4 / 3 : ℝ) * n ^ (5 / 3 : ℝ) = n ^ 3 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [← mul_div_assoc, le_div_iff₀ hp_pos]
    calc q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) * q
        = (q * q ^ (2 / 3 : ℝ)) * n ^ (5 / 3 : ℝ) := by ring
      _ = q ^ (5 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by rw [hq_split]
      _ ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) * n ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hq53 (by positivity)
      _ = (C₀ ^ (4 / 3 : ℝ))⁻¹ * n ^ 3 := by rw [mul_assoc, hn_split]
  have hterm3 : q ^ (1 / 4 : ℝ) * n ^ 2 ≤ C₀⁻¹ * (n ^ 3 / q) := by
    have hq_split : q * q ^ (1 / 4 : ℝ) = q ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_one_add' (le_of_lt hp_pos) (by norm_num)]; norm_num
    have hq54 : q ^ (5 / 4 : ℝ) ≤ C₀⁻¹ * n := by
      calc q ^ (5 / 4 : ℝ) = C₀⁻¹ * (C₀ * q ^ (5 / 4 : ℝ)) := by field_simp [hC₀.ne']
        _ ≤ C₀⁻¹ * n := mul_le_mul_of_nonneg_left hZ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hp_pos]
    calc q ^ (1 / 4 : ℝ) * n ^ 2 * q = (q * q ^ (1 / 4 : ℝ)) * n ^ 2 := by ring
      _ = q ^ (5 / 4 : ℝ) * n ^ 2 := by rw [hq_split]
      _ ≤ (C₀⁻¹ * n) * n ^ 2 := mul_le_mul_of_nonneg_right hq54 (by positivity)
      _ = C₀⁻¹ * n ^ 3 := by ring
  have hsum : n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 ≤
      (1 + (C₀ ^ (4 / 3 : ℝ))⁻¹ + C₀⁻¹) * (n ^ 3 / q) := by linarith
  exact (hbound p Z).trans ((mul_le_mul_of_nonneg_left hsum (le_of_lt hC)).trans_eq (by ring))

/-! ### 2. Unconditional small-set and large-set base cases -/

section BaseCases

/-- Small-set base regime under standard Lean axioms: over any finite ring `F`, if
`|Z| ≤ |F| ^ (1 / 2)`, then
`((nonzeroIsoscelesTriples Z).card : ℝ) ≤ |F| ^ (2 / 3) * |Z| ^ (5 / 3)` with constant `1`. -/
theorem card_nonzeroIsoscelesTriples_le_of_le_sqrt {F : Type*} [Ring F] [Fintype F]
    {Z : Finset (F × F)} (hZ : (Z.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ)) :
    ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) := by
  by_cases h0 : Z.card = 0
  · rw [Finset.card_eq_zero.mp h0, nonzeroIsoscelesTriples_empty, Finset.card_empty]
    norm_num
  · have hn_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hq_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    have hcube : ((nonzeroIsoscelesTriples Z).card : ℝ) ≤ (Z.card : ℝ) ^ 3 := by
      exact_mod_cast card_nonzeroIsoscelesTriples_le_cube Z
    have hrpow : (Z.card : ℝ) ^ (4 / 3 : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) := by
      calc (Z.card : ℝ) ^ (4 / 3 : ℝ)
          ≤ ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow (le_of_lt hn_pos) hZ (by norm_num)
        _ = (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_mul hq_nonneg]
            norm_num
    have hsplit : (Z.card : ℝ) ^ 3 = (Z.card : ℝ) ^ (4 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    exact hcube.trans (hsplit ▸ mul_le_mul_of_nonneg_right hrpow (by positivity))

/-- Large-set base regime under standard Lean axioms: over any finite field `F` with
`ringChar F ≠ 2` (prime or composite order), if `|F| ^ (3 / 2) ≤ |Z|`, then
`((nonzeroIsoscelesTriples Z).card : ℝ) ≤ 3 * (|Z| ^ 3 / |F| + |F| ^ (1 / 4) * |Z| ^ 2)`. -/
theorem card_nonzeroIsoscelesTriples_le_of_rpow_three_halves_le {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {Z : Finset (F × F)}
    (hZ : (Fintype.card F : ℝ) ^ (3 / 2 : ℝ) ≤ (Z.card : ℝ)) :
    ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
      3 * ((Z.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set n : ℝ := (Z.card : ℝ)
  have hq1 : (1 : ℝ) ≤ q :=
    Nat.one_le_cast.mpr (Nat.one_le_of_lt (Fintype.one_lt_card (α := F)))
  have hq_pos : 0 < q := by positivity
  have hq_le_n : q ≤ n := by
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ ≤ n := hZ
  have hterm1 : n ^ 2 ≤ n ^ 3 / q := by
    rw [le_div_iff₀ hq_pos]
    calc n ^ 2 * q ≤ n ^ 2 * n := mul_le_mul_of_nonneg_left hq_le_n (by positivity)
      _ = n ^ 3 := by ring
  have hterm3 : q ^ (1 / 2 : ℝ) * n ^ 2 ≤ n ^ 3 / q := by
    have hq32 : q * q ^ (1 / 2 : ℝ) = q ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' (le_of_lt hq_pos) (by norm_num)]
      norm_num
    rw [le_div_iff₀ hq_pos]
    calc q ^ (1 / 2 : ℝ) * n ^ 2 * q
        = (q * q ^ (1 / 2 : ℝ)) * n ^ 2 := by ring
      _ = q ^ (3 / 2 : ℝ) * n ^ 2 := by rw [hq32]
      _ ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right hZ (by positivity)
      _ = n ^ 3 := by ring
  have hvinh := card_nonzeroIsoscelesTriples_le_vinh hchar Z
  have hnonneg : 0 ≤ q ^ (1 / 4 : ℝ) * n ^ 2 := by positivity
  linarith

end BaseCases

/-! ### 3. Subfield counterexample over composite-order finite fields -/

section SubfieldSharpness

private lemma prod_mod_four_eq_one :
    ∀ L : List ℕ, (∀ q ∈ L, q % 4 = 1) → L.prod % 4 = 1
  | [], _ => rfl
  | q :: qs, h => by
    have hq : q % 4 = 1 := h q List.mem_cons_self
    have hqs : qs.prod % 4 = 1 :=
      prod_mod_four_eq_one qs (fun x hx ↦ h x (List.mem_cons_of_mem q hx))
    rw [List.prod_cons, Nat.mul_mod, hq, hqs]

/-- Euclid-style proof that for every `N : ℕ`, there exists a prime `p > N` such that `-1` is not
a square in `ZMod p`. -/
theorem exists_prime_gt_and_not_isSquare_neg_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ ¬ IsSquare (-1 : ZMod p) := by
  let K : ℕ := max N 2
  have hfac_pos : 0 < Nat.factorial K := Nat.factorial_pos K
  let M : ℕ := 4 * Nat.factorial K - 1
  have hM_ne_zero : M ≠ 0 := by omega
  have hM_mod : M % 4 = 3 := by omega
  have hex : ∃ p ∈ M.primeFactorsList, p % 4 = 3 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ q ∈ M.primeFactorsList, q % 4 = 1 := by
      intro q hq
      have hq_mem := (Nat.mem_primeFactorsList hM_ne_zero).mp hq
      have hq_dvd : q ∣ M := hq_mem.2
      have hq_ne3 : q % 4 ≠ 3 := hall q hq
      have hq_odd : q % 2 = 1 := by
        by_contra hq_even
        have h2q : 2 ∣ q := by omega
        have h2M : 2 ∣ M := dvd_trans h2q hq_dvd
        omega
      omega
    have hprod_mod : M.primeFactorsList.prod % 4 = 1 := prod_mod_four_eq_one _ hall1
    rw [Nat.prod_primeFactorsList hM_ne_zero] at hprod_mod
    omega
  rcases hex with ⟨p, hp_mem, hp_mod⟩
  rcases (Nat.mem_primeFactorsList hM_ne_zero).mp hp_mem with ⟨hp_prime, hp_dvd⟩
  have hgt : N < p := by
    by_contra hle
    push Not at hle
    have hpK : p ≤ K := le_trans hle (le_max_left N 2)
    have hdvd_fac : p ∣ Nat.factorial K := Nat.dvd_factorial hp_prime.pos hpK
    have hdvd_4fac : p ∣ 4 * Nat.factorial K := dvd_mul_of_dvd_right hdvd_fac 4
    have hM1 : M + 1 = 4 * Nat.factorial K := by omega
    rw [← hM1] at hdvd_4fac
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd).mp hdvd_4fac
    exact hp_prime.not_dvd_one hdvd_one
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact fun hne ↦ hne hp_mod
  exact ⟨p, hgt, hp_prime, hns⟩

/-- Over any finite ring `F`, the full plane `Finset.univ : Finset (F × F)` determines at least
`|F| ^ 5` ordered isosceles triples. -/
theorem card_isoscelesTriples_univ_ge (F : Type*) [Ring F] [Fintype F] :
    Fintype.card F ^ 5 ≤ (isoscelesTriples (Finset.univ : Finset (F × F))).card := by
  classical
  let c : (F × F) × F → ℕ := fun ar ↦
    ((Finset.univ : Finset (F × F)).filter fun b ↦ planarDistSq ar.1 b = ar.2).card
  have hsum_c : ∑ ar : (F × F) × F, c ar = Fintype.card F ^ 4 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : F × F, ∑ r : F, c (a, r) = Fintype.card F ^ 2 := fun a ↦ by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun b ↦ planarDistSq a b)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, sq]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]; ring
  have hsum_sq :
      ∑ ar : (F × F) × F, c ar ^ 2 =
        (isoscelesTriples (Finset.univ : Finset (F × F))).card := by
    rw [Fintype.sum_prod_type]
    let T := isoscelesTriples (Finset.univ : Finset (F × F))
    rw [Finset.card_eq_sum_card_fiberwise (s := T) (f := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    let Pa := (Finset.univ : Finset ((F × F) × (F × F))).filter fun bc ↦
      planarDistSq a bc.1 = planarDistSq a bc.2
    have hTa_eq : (T.filter fun t ↦ t.1 = a) = Pa.image (fun bc ↦ (a, bc.1, bc.2)) := by
      ext ⟨x, b, d⟩
      simp only [T, Pa, Finset.mem_filter, mem_isoscelesTriples_iff, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hiso, hx⟩ ↦ ⟨(b, d), hx ▸ hiso, hx.symm, rfl, rfl⟩,
        fun ⟨⟨_, _⟩, hiso, hx, rfl, rfl⟩ ↦ ⟨hx ▸ hiso, hx.symm⟩⟩
    rw [hTa_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_eq_sum_card_fiberwise (s := Pa) (f := fun bc ↦ planarDistSq a bc.1)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    let S := (Finset.univ : Finset (F × F)).filter fun b ↦ planarDistSq a b = r
    have hfib_eq : (Pa.filter fun bc ↦ planarDistSq a bc.1 = r) = S ×ˢ S := by
      ext ⟨b, d⟩
      simp only [Pa, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      exact ⟨fun ⟨heq, hb⟩ ↦ ⟨hb, heq.symm.trans hb⟩, fun ⟨hb, hd⟩ ↦ ⟨hb.trans hd.symm, hb⟩⟩
    rw [hfib_eq, Finset.card_product, sq]
  have hcs_real := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : (F × F) × F ↦ (1 : ℝ)) (fun ar ↦ (c ar : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    nsmul_eq_mul, mul_one] at hcs_real
  have hsum_c_real : ∑ ar : (F × F) × F, (c ar : ℝ) = (Fintype.card F : ℝ) ^ 4 := by
    exact_mod_cast hsum_c
  have hsum_sq_real : ∑ ar : (F × F) × F, (c ar : ℝ) ^ 2 =
      ((isoscelesTriples (Finset.univ : Finset (F × F))).card : ℝ) := by
    exact_mod_cast hsum_sq
  rw [hsum_c_real, hsum_sq_real] at hcs_real
  have hnat_ineq :
      Fintype.card F ^ 8 ≤
        Fintype.card F ^ 3 * (isoscelesTriples (Finset.univ : Finset (F × F))).card := by
    have hreal : ((Fintype.card F : ℝ) ^ 8) ≤ (Fintype.card F : ℝ) ^ 3 *
        ((isoscelesTriples (Finset.univ : Finset (F × F))).card : ℝ) := by
      calc (Fintype.card F : ℝ) ^ 8 = ((Fintype.card F : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ (((Fintype.card F * Fintype.card F) * Fintype.card F : ℕ) : ℝ) *
              ((isoscelesTriples (Finset.univ : Finset (F × F))).card : ℝ) := hcs_real
        _ = (Fintype.card F : ℝ) ^ 3 *
              ((isoscelesTriples (Finset.univ : Finset (F × F))).card : ℝ) := by push_cast; ring
    exact_mod_cast hreal
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Fintype.card_pos (α := F)) 3)
  calc Fintype.card F ^ 3 * Fintype.card F ^ 5 = Fintype.card F ^ 8 := by ring
    _ ≤ Fintype.card F ^ 3 * (isoscelesTriples (Finset.univ : Finset (F × F))).card := hnat_ineq

private lemma card_nonzeroIsoscelesTriples_map_ringHom_ge {K F : Type*} [Ring K] [Ring F]
    [DecidableEq F] (φ : K →+* F) (hφ : Function.Injective φ) (S : Finset (K × K)) :
    (nonzeroIsoscelesTriples S).card ≤
      (nonzeroIsoscelesTriples (S.image (Prod.map φ φ))).card := by
  classical
  set ι : K × K → F × F := Prod.map φ φ
  have hι : Function.Injective ι := Prod.map_injective.mpr ⟨hφ, hφ⟩
  have hdist : ∀ x y : K × K, planarDistSq (ι x) (ι y) = φ (planarDistSq x y) := fun x y ↦ by
    simp [ι, planarDistSq_def]
  let τ : (K × K) × (K × K) × (K × K) → (F × F) × (F × F) × (F × F) :=
    fun t ↦ (ι t.1, ι t.2.1, ι t.2.2)
  have hτ_inj : Function.Injective τ := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨ha, hbc⟩; rcases Prod.mk.inj hbc with ⟨hb, hc⟩
    exact Prod.ext (hι ha) (Prod.ext (hι hb) (hι hc))
  have hsub : (nonzeroIsoscelesTriples S).image τ ⊆ nonzeroIsoscelesTriples (S.image ι) := by
    intro t' ht'
    rcases Finset.mem_image.mp ht' with ⟨⟨a, b, c⟩, ht, rfl⟩
    rcases mem_nonzeroIsoscelesTriples_iff.mp ht with ⟨ha, hb, hc, hiso, hnz⟩
    refine mem_nonzeroIsoscelesTriples_iff.mpr ⟨Finset.mem_image_of_mem ι ha,
      Finset.mem_image_of_mem ι hb, Finset.mem_image_of_mem ι hc, ?_, ?_⟩
    · rw [hdist, hdist, hiso]
    · rw [hdist]; exact fun h0 ↦ hnz (hφ (h0.trans (map_zero φ).symm))
  exact (Finset.card_image_of_injective _ hτ_inj).symm.trans_le (Finset.card_le_card hsub)

/-- Hypothesis-sharpness counterexample under standard Lean axioms: the prime-field condition
`Nat.Prime (Fintype.card F)` in `murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`
cannot be dropped over general finite fields `F : Type u`. -/
theorem not_exists_const_nonzeroIsoscelesTriples_general_finiteField :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (Z : Finset (F × F)),
        ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
          C * ((Z.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
            (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
            (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  classical
  let N : ℕ := max 3 ⌈(6 * C) ^ 3⌉₊
  rcases exists_prime_gt_and_not_isSquare_neg_one N with ⟨p, hpN, hp, hns⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_left 3 _) hpN
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let F : Type u := ULift.{u} (GaloisField p 2)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_ulift, GaloisField.card p 2 (by norm_num)]
  let φ : ZMod p →+* F :=
    (ULift.ringEquiv : ULift.{u} (GaloisField p 2) ≃+* GaloisField p 2).symm.toRingHom.comp
      (algebraMap (ZMod p) (GaloisField p 2))
  have hφ_inj : Function.Injective φ :=
    (ULift.ringEquiv.symm.injective).comp (RingHom.injective _)
  let U : Finset (ZMod p × ZMod p) := Finset.univ
  let Z : Finset (F × F) := U.image (Prod.map φ φ)
  have hcardZ : Z.card = p ^ 2 := by
    rw [Finset.card_image_of_injective U (Prod.map_injective.mpr ⟨hφ_inj, hφ_inj⟩),
      Finset.card_univ, Fintype.card_prod, ZMod.card p, sq]
  have huniv_iso : p ^ 5 ≤ (nonzeroIsoscelesTriples U).card + p ^ 2 := by
    have h5 := card_isoscelesTriples_univ_ge (ZMod p)
    rw [ZMod.card p, card_isoscelesTriples_of_not_isSquare_neg_one hns U, Finset.card_univ,
      Fintype.card_prod, ZMod.card p, ← sq] at h5
    exact h5
  have hZ_lo_nat : p ^ 5 ≤ (nonzeroIsoscelesTriples Z).card + p ^ 2 :=
    huniv_iso.trans (Nat.add_le_add_right
      (card_nonzeroIsoscelesTriples_map_ringHom_ge φ hφ_inj U) _)
  let v : ℝ := (p : ℝ) ^ (1 / 6 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hp_pos _
  have hv1 : 1 ≤ v := Real.one_le_rpow hp1 (by norm_num)
  have hv6 : v ^ 6 = (p : ℝ) := by
    rw [← Real.rpow_natCast v 6, ← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
  have hp2_eq : ((p ^ 2 : ℕ) : ℝ) = v ^ 12 := by push_cast; rw [← hv6]; ring
  have hv12 : v ^ 12 = (p : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hv6]; ring
  have hv_rpow : ∀ (a : ℝ) (k : ℕ), 2 * a = (k : ℝ) / 6 → (v ^ 12) ^ a = v ^ k := by
    intro a k hak
    rw [hv12, ← Real.rpow_mul (le_of_lt hp_pos), ← Real.rpow_natCast v k,
      ← Real.rpow_mul (le_of_lt hp_pos), hak]; ring_nf
  have hmain := hbound F Z
  rw [hcardF, hcardZ, hp2_eq, hv_rpow (2 / 3) 8 (by norm_num), hv_rpow (5 / 3) 20 (by norm_num),
    hv_rpow (1 / 4) 3 (by norm_num),
    show (v ^ 12) ^ 3 / v ^ 12 = v ^ 24 by field_simp [pow_ne_zero 12 hv_pos.ne']] at hmain
  have hv24_le : v ^ 24 ≤ v ^ 28 := pow_le_pow_right₀ hv1 (by omega)
  have hv27_le : v ^ 3 * (v ^ 12) ^ 2 ≤ v ^ 28 :=
    (show v ^ 3 * (v ^ 12) ^ 2 = v ^ 27 by ring).trans_le (pow_le_pow_right₀ hv1 (by omega))
  have hv20_eq : v ^ 8 * v ^ 20 = v ^ 28 := by ring
  have hrhs_le : ((nonzeroIsoscelesTriples Z).card : ℝ) ≤ 3 * C * v ^ 28 := by
    have hsum : v ^ 24 + v ^ 8 * v ^ 20 + v ^ 3 * (v ^ 12) ^ 2 ≤ 3 * v ^ 28 := by linarith
    exact hmain.trans ((mul_le_mul_of_nonneg_left hsum (le_of_lt hC)).trans_eq (by ring))
  have hlhs_ge : (1 / 2 : ℝ) * v ^ 30 ≤ ((nonzeroIsoscelesTriples Z).card : ℝ) := by
    have hcast : (p : ℝ) ^ 5 ≤ ((nonzeroIsoscelesTriples Z).card : ℝ) + (p : ℝ) ^ 2 := by
      exact_mod_cast hZ_lo_nat
    rw [show (p : ℝ) ^ 5 = v ^ 30 by rw [← hv6]; ring,
      show (p : ℝ) ^ 2 = v ^ 12 by rw [← hv6]; ring] at hcast
    have hv18 : 2 ≤ v ^ 18 := by
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      exact (show (2 : ℝ) ≤ v ^ 6 by linarith).trans (pow_le_pow_right₀ hv1 (by omega))
    have hv12_nonneg : 0 ≤ v ^ 12 := by positivity
    have hv12_half : v ^ 12 ≤ (1 / 2 : ℝ) * v ^ 30 := by
      calc v ^ 12 = (1 / 2 : ℝ) * (2 * v ^ 12) := by ring
        _ ≤ (1 / 2 : ℝ) * (v ^ 18 * v ^ 12) := by nlinarith
        _ = (1 / 2 : ℝ) * v ^ 30 := by ring
    linarith
  have hv28_pos : 0 < v ^ 28 := by positivity
  have hv2_le : v ^ 2 ≤ 6 * C := by
    have hmul : v ^ 28 * (v ^ 2 - 6 * C) ≤ 0 := by
      calc v ^ 28 * (v ^ 2 - 6 * C) = 2 * ((1 / 2 : ℝ) * v ^ 30 - 3 * C * v ^ 28) := by ring
        _ ≤ 0 := by linarith
    nlinarith
  have hp_le : (p : ℝ) ≤ (6 * C) ^ 3 := by
    calc (p : ℝ) = (v ^ 2) ^ 3 := by rw [← hv6]; ring
      _ ≤ (6 * C) ^ 3 := pow_le_pow_left₀ (by positivity) hv2_le 3
  have hceil : (6 * C) ^ 3 ≤ (⌈(6 * C) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have hmax : (⌈(6 * C) ^ 3⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 3 _
  have hpN_real : (N : ℝ) < (p : ℝ) := by exact_mod_cast hpN
  linarith

end SubfieldSharpness

end PaperLib.FiniteFieldIncidence
