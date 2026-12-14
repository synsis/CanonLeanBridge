module

public import PaperLib.Combinatorics.FiniteFieldIncidence.IsoscelesTriples
public import PaperLib.Combinatorics.PlanarDistance.BisectorEnergy
public import PaperLib.Combinatorics.PlanarDistance.IsoscelesIncidence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.FiniteFieldIncidence.IsoscelesPillar
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity

/-!
# Planar Non-Isotropic Isosceles Triple Bounds over Prime and Arbitrary Fields

This module records unconditional combinatorial base cases, a bridge from planar non-isotropic
isosceles triples (`PlanarDistance.isoscelesTriples`) to nonzero-distance isosceles triples
(`FiniteFieldIncidence.nonzeroIsoscelesTriples`), the canonical Murphy–Petridis–Pham–Rudnev–Stevens
asymptotic prime-field bound derived from
`FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_zmod_le`, the arbitrary-field
`K * |E| ^ (7 / 3)` bound subject to the positive-characteristic cutoff
`|E| ≤ (ringChar F) ^ (4 / 3)` (proved in `IsoscelesIncidence`), and medium-regime inhabitation
and sharpness counterexamples.

## Main declarations

- **Unconditional combinatorial bounds, characteristic-`2` vanishing, and small-set base cases**:
  - `PlanarDistance.isoscelesTriples_le_union`: monotonicity reduction
    `isoscelesTriples A B ≤ isoscelesTriples (A ∪ B) (A ∪ B)`.
  - `PlanarDistance.isoscelesTriples_eq_zero_of_two_eq_zero`,
    `PlanarDistance.isoscelesTriples_eq_zero_of_char_two`: complete vanishing of
    `isoscelesTriples A B` over every commutative ring `F` with `(2 : F) = 0` or `ringChar F = 2`.
  - `PlanarDistance.isoscelesTriples_le_card_mul_pred_mul_sub_two`,
    `PlanarDistance.isoscelesTriples_eq_zero_of_card_le_two`,
    `PlanarDistance.isoscelesTriples_le_six_of_card_eq_three`,
    `PlanarDistance.isoscelesTriples_equilateral_zmod_thirteen`,
    `PlanarDistance.isoscelesTriples_le_four_mul_rpow_of_card_le_three`: pairwise-distinct triple
    bound `|E| * (|E| - 1) * (|E| - 2)`, vanishing for `|E| ≤ 2`, sharp upper bound `6` at
    `|E| = 3`, and unconditional proof of `isoscelesTriples E E ≤ 4 * |E| ^ (7 / 3)` for `|E| ≤ 3`.
- **Zero-leg isotropic bridge under standard Lean axioms**:
  - `PlanarDistance.card_filter_planarNormSq_eq_zero_and_eq_zero_le_two`: over any field `F` with
    `(2 : F) ≠ 0`, each pair `(b, c)` with `planarNormSq (b - c) ≠ 0` admits at most two points
    `a ∈ E` satisfying `planarNormSq (a - b) = 0 ∧ planarNormSq (a - c) = 0`.
  - `PlanarDistance.isoscelesTriples_le_card_nonzeroIsoscelesTriples_add_two_mul_sq`:
    `isoscelesTriples E E ≤ (FiniteFieldIncidence.nonzeroIsoscelesTriples E).card + 2 * E.card ^ 2`
    over every field `F`.
- **Murphy–Petridis–Pham–Rudnev–Stevens prime-field corollaries and arbitrary-field bound**:
  - `PlanarDistance.murphy_isoscelesTriples_prime_le`:
    asymptotic prime-field bound
    `∃ C > 0, isoscelesTriples E E ≤ C * (|E|^3 / p + p^(2/3) * |E|^(5/3) + p^(1/4) * |E|^2)`
    derived directly from `FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_zmod_le`.
  - `PlanarDistance.murphy_isoscelesTriples_prime_le_cube_div`:
    cubic main-term bound `isoscelesTriples E E ≤ K * (|E| ^ 3 / p)` above `C₀ * p ^ (5 / 4) ≤ |E|`
    for every `C₀ > 0`.
  - `PlanarDistance.murphy_isoscelesTriples_arbitrary_field`,
    `PlanarDistance.murphy_isoscelesTriples_charZero`:
    universe-polymorphic `K * |E| ^ (7 / 3)` bound (`4 ≤ K`) over arbitrary fields with
    `ringChar F ≠ 0 → |E| ≤ (ringChar F) ^ (4 / 3)`, and its unrestricted characteristic-zero
    specialization.
- **Intended-domain inhabitation and positive-characteristic hypothesis sharpness**:
  - `PlanarDistance.exists_prime_finset_mem_murphy_regime`: for every `C₀ > 0`, existence of a
    prime `p` and `E : Finset (ZMod p × ZMod p)` jointly satisfying `E.Nonempty`,
    `C₀ * p ^ (5 / 4) ≤ |E|`, and `|E| ≤ p ^ (4 / 3)`.
  - `PlanarDistance.card_pow_three_mul_sub_one_sq_le_isoscelesTriples_univ`,
    `PlanarDistance.exists_prime_univ_isoscelesTriples_gt`,
    `PlanarDistance.not_exists_isoscelesTriples_le_rpow_without_char_bound`: full-plane lower bound
    `|F| ^ 3 * (|F| - 1) ^ 2 ≤ isoscelesTriples Finset.univ Finset.univ` for odd-characteristic
    finite fields and sharpness counterexamples refuting any uniform `K * |E| ^ (7 / 3)` bound
    when the positive-characteristic cutoff `|E| ≤ (ringChar F) ^ (4 / 3)` is omitted.
-/

public section

universe u

namespace PlanarDistance

/-! ### 1. Combinatorial Bounds, Characteristic-`2` Vanishing, and Small-Set Base Cases -/

section BaseCases

private lemma pairwise_ne_of_isosceles {F : Type*} [CommRing F] {a b c : F × F}
    (heq : planarNormSq (a - b) = planarNormSq (a - c))
    (hne : planarNormSq (b - c) ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab
    subst hab
    rw [sub_self, planarNormSq_zero] at heq
    exact hne heq.symm
  · intro hac
    subst hac
    rw [sub_self, planarNormSq_zero] at heq
    rw [planarNormSq_sub_comm] at hne
    exact hne heq
  · intro hbc
    subst hbc
    rw [sub_self, planarNormSq_zero] at hne
    exact hne rfl

variable {F : Type*} [CommRing F] [DecidableEq F]

/-- Asymmetric non-isotropic isosceles triples between `A` and `B` are bounded by symmetric
non-isotropic isosceles triples on `A ∪ B`. -/
theorem isoscelesTriples_le_union (A B : Finset (F × F)) :
    isoscelesTriples A B ≤ isoscelesTriples (A ∪ B) (A ∪ B) :=
  isoscelesTriples_mono Finset.subset_union_left Finset.subset_union_right

/-- Over any commutative ring `F` in which `(2 : F) = 0`, every ordered non-isotropic isosceles
triple count `isoscelesTriples A B` vanishes identically. -/
theorem isoscelesTriples_eq_zero_of_two_eq_zero (h2 : (2 : F) = 0) (A B : Finset (F × F)) :
    isoscelesTriples A B = 0 := by
  rw [isoscelesTriples_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨a, b, c⟩ _ ⟨heq, hne⟩
  apply hne
  have hsub : b - c = (a - c) - (a - b) := by abel
  rw [hsub, planarNormSq_sub, heq, h2, zero_mul, sub_zero, ← two_mul, h2, zero_mul]

/-- Over any commutative ring `F` of characteristic `2` (`ringChar F = 2`), every ordered
non-isotropic isosceles triple count `isoscelesTriples A B` is `0`. -/
theorem isoscelesTriples_eq_zero_of_char_two (hF : ringChar F = 2) (A B : Finset (F × F)) :
    isoscelesTriples A B = 0 := by
  have h2nat : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (by rw [hF])
  have h2 : (2 : F) = 0 := by simpa using h2nat
  exact isoscelesTriples_eq_zero_of_two_eq_zero h2 A B

private lemma card_ordered_distinct_triples {α : Type*} [DecidableEq α] (E : Finset α) :
    ((E ×ˢ (E ×ˢ E)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).card =
      E.card * (E.card - 1) * (E.card - 2) := by
  let S := E.sigma fun a ↦ (E.erase a).sigma fun b ↦ (E.erase a).erase b
  have hbij :
      ((E ×ˢ (E ×ˢ E)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).card =
        S.card := by
    refine Finset.card_bij (fun t _ ↦ ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht
      rcases ht with ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
      exact Finset.mem_sigma.mpr ⟨ha, Finset.mem_sigma.mpr
        ⟨Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
          Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩⟩⟩
    · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
      injection h with ha hbc
      injection hbc with hb hc
      exact Prod.ext ha (Prod.ext hb hc)
    · intro ⟨a, ⟨b, c⟩⟩ hs
      rcases Finset.mem_sigma.mp hs with ⟨ha, hs'⟩
      rcases Finset.mem_sigma.mp hs' with ⟨hb, hc⟩
      rcases Finset.mem_erase.mp hb with ⟨hba, hbE⟩
      rcases Finset.mem_erase.mp hc with ⟨hcb, hc'⟩
      rcases Finset.mem_erase.mp hc' with ⟨hca, hcE⟩
      refine ⟨(a, (b, c)), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hbE, hcE⟩⟩,
          hba.symm, hca.symm, hcb.symm⟩
  rw [hbij]
  simp only [S, Finset.card_sigma]
  have hinner : ∀ a ∈ E,
      (∑ b ∈ E.erase a, ((E.erase a).erase b).card) = (E.card - 1) * (E.card - 2) := by
    intro a ha
    have hconst : ∀ b ∈ E.erase a, ((E.erase a).erase b).card = E.card - 2 := by
      intro b hb
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Every non-isotropic isosceles triple in `E` has three pairwise distinct vertices, so
`isoscelesTriples E E ≤ |E| * (|E| - 1) * (|E| - 2)`. -/
theorem isoscelesTriples_le_card_mul_pred_mul_sub_two (E : Finset (F × F)) :
    isoscelesTriples E E ≤ E.card * (E.card - 1) * (E.card - 2) := by
  rw [isoscelesTriples_def, ← card_ordered_distinct_triples E]
  refine Finset.card_le_card fun t ht ↦ ?_
  rcases Finset.mem_filter.mp ht with ⟨hmem, heq, hne⟩
  exact Finset.mem_filter.mpr ⟨hmem, pairwise_ne_of_isosceles heq hne⟩

/-- Any planar point set `E` of cardinality at most `2` spans zero non-isotropic isosceles
triples. -/
theorem isoscelesTriples_eq_zero_of_card_le_two {E : Finset (F × F)} (hE : E.card ≤ 2) :
    isoscelesTriples E E = 0 := by
  have hle := isoscelesTriples_le_card_mul_pred_mul_sub_two E
  have hsub : E.card - 2 = 0 := by omega
  rw [hsub, mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Any planar point set `E` of cardinality `3` spans at most `6` ordered non-isotropic isosceles
triples. -/
theorem isoscelesTriples_le_six_of_card_eq_three {E : Finset (F × F)} (hE : E.card = 3) :
    isoscelesTriples E E ≤ 6 := by
  have hle := isoscelesTriples_le_card_mul_pred_mul_sub_two E
  rw [hE] at hle
  omega

/-- Over `ZMod 13`, the equilateral configuration `{(0, 0), (2, 0), (1, 4)}` has `3` vertices at
pairwise quadratic distance `4 ≠ 0` and attains `isoscelesTriples E E = 6`. -/
theorem isoscelesTriples_equilateral_zmod_thirteen :
    ({(0, 0), (2, 0), (1, 4)} : Finset (ZMod 13 × ZMod 13)).card = 3 ∧
      isoscelesTriples ({(0, 0), (2, 0), (1, 4)} : Finset (ZMod 13 × ZMod 13))
        {(0, 0), (2, 0), (1, 4)} = 6 := by
  rw [isoscelesTriples_def]
  decide

/-- Unconditional small-set verification of the `4 * |E| ^ (7 / 3)` upper bound: for every
commutative ring `F` and every `E : Finset (F × F)` with `|E| ≤ 3`,
`(isoscelesTriples E E : ℝ) ≤ 4 * |E| ^ (7 / 3)`. -/
theorem isoscelesTriples_le_four_mul_rpow_of_card_le_three {E : Finset (F × F)}
    (hE : E.card ≤ 3) :
    (isoscelesTriples E E : ℝ) ≤ 4 * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  rcases (show E.card = 0 ∨ E.card ≤ 2 ∨ E.card = 3 by omega) with h0 | hle2 | h3
  · have hzero : isoscelesTriples E E = 0 :=
      isoscelesTriples_eq_zero_of_card_le_two (by omega)
    rw [hzero, h0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
  · rw [isoscelesTriples_eq_zero_of_card_le_two hle2, Nat.cast_zero]
    positivity
  · have hle6 : (isoscelesTriples E E : ℝ) ≤ 6 := by
      exact_mod_cast isoscelesTriples_le_six_of_card_eq_three h3
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (7 / 3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by norm_num : (1 : ℝ) ≤ 7 / 3)
    rw [h3, Nat.cast_ofNat]
    linarith

end BaseCases

/-! ### 2. Zero-Leg Bridge to Nonzero-Distance Isosceles Triples -/

section ZeroLegBridge

private lemma planarNormSq_eq_mul_of_sq_eq_neg_one {F : Type*} [CommRing F] {i : F}
    (hi : i * i = -1) (x : F × F) :
    planarNormSq x = (x.2 - i * x.1) * (x.2 + i * x.1) := by
  rw [planarNormSq_def]
  linear_combination x.1 ^ 2 * hi

private lemma eq_of_isotropicCoords_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {i : F}
    (hi : i * i = -1) {a b : F × F}
    (h1 : a.2 - i * a.1 = b.2 - i * b.1) (h2eq : a.2 + i * a.1 = b.2 + i * b.1) :
    a = b := by
  have ha2 : 2 * a.2 = 2 * b.2 := by linear_combination h1 + h2eq
  have ha1 : 2 * i * a.1 = 2 * i * b.1 := by linear_combination h2eq - h1
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hi
    exact one_ne_zero (by linear_combination hi : (1 : F) = 0)
  exact Prod.ext (mul_left_cancel₀ (mul_ne_zero h2 hi0) ha1) (mul_left_cancel₀ h2 ha2)

/-- Over any field `F` with `(2 : F) ≠ 0`, any pair `(b, c) : F × F` with
`planarNormSq (b - c) ≠ 0` admits at most two points `a ∈ E` satisfying
`planarNormSq (a - b) = 0 ∧ planarNormSq (a - c) = 0`. -/
theorem card_filter_planarNormSq_eq_zero_and_eq_zero_le_two
    {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (E : Finset (F × F)) {b c : F × F} (hbc : planarNormSq (b - c) ≠ 0) :
    (E.filter fun a ↦ planarNormSq (a - b) = 0 ∧ planarNormSq (a - c) = 0).card ≤ 2 := by
  by_cases hsq : IsSquare (-1 : F)
  · obtain ⟨i, hi⟩ := hsq
    have hi' : i * i = -1 := hi.symm
    let Φ : F × F → F × F := fun p ↦ (p.2 - i * p.1, p.2 + i * p.1)
    have hΦ_inj : Function.Injective Φ := fun p q hpq ↦
      eq_of_isotropicCoords_eq h2 hi' (Prod.mk.inj hpq).1 (Prod.mk.inj hpq).2
    let T : Finset (F × F) := {((Φ b).1, (Φ c).2), ((Φ c).1, (Φ b).2)}
    have hT_card : T.card ≤ 2 := Finset.card_le_two
    have hsub :
        (E.filter fun a ↦ planarNormSq (a - b) = 0 ∧ planarNormSq (a - c) = 0).image Φ ⊆ T := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      rcases (Finset.mem_filter.mp ha).2 with ⟨hab0, hac0⟩
      have hfac_b : (Φ a).1 - (Φ b).1 = 0 ∨ (Φ a).2 - (Φ b).2 = 0 := by
        apply mul_eq_zero.mp
        have heq := planarNormSq_eq_mul_of_sq_eq_neg_one hi' (a - b)
        rw [hab0] at heq
        have h1 : (a - b).2 - i * (a - b).1 = (Φ a).1 - (Φ b).1 := by
          simp only [Φ, Prod.fst_sub, Prod.snd_sub]; ring
        have h2' : (a - b).2 + i * (a - b).1 = (Φ a).2 - (Φ b).2 := by
          simp only [Φ, Prod.fst_sub, Prod.snd_sub]; ring
        rw [h1, h2'] at heq
        exact heq.symm
      have hfac_c : (Φ a).1 - (Φ c).1 = 0 ∨ (Φ a).2 - (Φ c).2 = 0 := by
        apply mul_eq_zero.mp
        have heq := planarNormSq_eq_mul_of_sq_eq_neg_one hi' (a - c)
        rw [hac0] at heq
        have h1 : (a - c).2 - i * (a - c).1 = (Φ a).1 - (Φ c).1 := by
          simp only [Φ, Prod.fst_sub, Prod.snd_sub]; ring
        have h2' : (a - c).2 + i * (a - c).1 = (Φ a).2 - (Φ c).2 := by
          simp only [Φ, Prod.fst_sub, Prod.snd_sub]; ring
        rw [h1, h2'] at heq
        exact heq.symm
      rcases hfac_b with hb1 | hb2 <;> rcases hfac_c with hc1 | hc2
      · exfalso; apply hbc
        rw [planarNormSq_eq_mul_of_sq_eq_neg_one hi' (b - c)]
        have hbc1 : (b - c).2 - i * (b - c).1 = ((Φ b).1 - (Φ a).1) + ((Φ a).1 - (Φ c).1) := by
          simp only [Φ, Prod.fst_sub, Prod.snd_sub]; ring
        have hzero : (b - c).2 - i * (b - c).1 = 0 := by linear_combination hbc1 - hb1 + hc1
        rw [hzero, zero_mul]
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (sub_eq_zero.mp hb1) (sub_eq_zero.mp hc2)))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (Prod.ext (sub_eq_zero.mp hc1) (sub_eq_zero.mp hb2))))
      · exfalso; apply hbc
        rw [planarNormSq_eq_mul_of_sq_eq_neg_one hi' (b - c)]
        have hbc2 : (b - c).2 + i * (b - c).1 = ((Φ b).2 - (Φ a).2) + ((Φ a).2 - (Φ c).2) := by
          simp only [Φ, Prod.fst_sub, Prod.snd_sub]; ring
        have hzero : (b - c).2 + i * (b - c).1 = 0 := by linear_combination hbc2 - hb2 + hc2
        rw [hzero, mul_zero]
    rw [← Finset.card_image_of_injective _ hΦ_inj]
    exact (Finset.card_le_card hsub).trans hT_card
  · have hempty :
        E.filter (fun a ↦ planarNormSq (a - b) = 0 ∧ planarNormSq (a - c) = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨hab0, hac0⟩
      rw [← FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub,
        FiniteFieldIncidence.planarDistSq_eq_zero_iff_of_not_isSquare_neg_one hsq] at hab0 hac0
      exact hbc (by rw [← hab0, hac0, sub_self, planarNormSq_zero])
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le 2

/-- Over any field `F`, non-isotropic isosceles triples `PlanarDistance.isoscelesTriples E E`
are bounded by `FiniteFieldIncidence.nonzeroIsoscelesTriples E` plus at most `2 * E.card ^ 2`
zero-leg triples. -/
theorem isoscelesTriples_le_card_nonzeroIsoscelesTriples_add_two_mul_sq
    {F : Type*} [Field F] [DecidableEq F] (E : Finset (F × F)) :
    isoscelesTriples E E ≤
      (FiniteFieldIncidence.nonzeroIsoscelesTriples E).card + 2 * E.card ^ 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [isoscelesTriples_eq_zero_of_two_eq_zero h2]
    exact Nat.zero_le _
  · let S := (E ×ˢ (E ×ˢ E)).filter fun t ↦
      planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
        planarNormSq (t.2.1 - t.2.2) ≠ 0
    let Snz := S.filter fun t ↦ planarNormSq (t.1 - t.2.1) ≠ 0
    let Sz := S.filter fun t ↦ planarNormSq (t.1 - t.2.1) = 0
    have hsplit : isoscelesTriples E E = Snz.card + Sz.card := by
      rw [isoscelesTriples_def]
      simpa only [S, Snz, Sz, Classical.not_not] using
        (Finset.card_filter_add_card_filter_not (s := S)
          (p := fun t ↦ planarNormSq (t.1 - t.2.1) ≠ 0)).symm
    have hnz_le : Snz.card ≤ (FiniteFieldIncidence.nonzeroIsoscelesTriples E).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.1, t.2.2)) ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htS, hnz⟩
        rcases Finset.mem_filter.mp htS with ⟨htmem, heq, _⟩
        rcases Finset.mem_product.mp htmem with ⟨ha, hbc⟩
        rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
        refine Finset.mem_coe.mpr (FiniteFieldIncidence.mem_nonzeroIsoscelesTriples_iff.mpr
          ⟨ha, hb, hc, ?_, ?_⟩)
        · simpa [FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub] using heq
        · simpa [FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub] using hnz
      · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
        injection h with ha hbc
        injection hbc with hb hc
        exact Prod.ext ha (Prod.ext hb hc)
    have hz_le : Sz.card ≤ 2 * E.card ^ 2 := by
      have hfib : Sz.card = ∑ bc ∈ E ×ˢ E, (Sz.filter fun t ↦ t.2 = bc).card := by
        refine Finset.card_eq_sum_card_fiberwise (f := Prod.snd) fun t ht ↦ ?_
        exact (Finset.mem_product.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1).1).2
      rw [hfib]
      calc ∑ bc ∈ E ×ˢ E, (Sz.filter fun t ↦ t.2 = bc).card
          ≤ ∑ _bc ∈ E ×ˢ E, 2 := by
            refine Finset.sum_le_sum fun bc _ ↦ ?_
            by_cases hbc : planarNormSq (bc.1 - bc.2) = 0
            · have hempty : Sz.filter (fun t ↦ t.2 = bc) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro t ht
                rcases Finset.mem_filter.mp ht with ⟨htSz, rfl⟩
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp htSz).1).2.2 hbc
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le 2
            · refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans
                (card_filter_planarNormSq_eq_zero_and_eq_zero_le_two h2 E hbc)
              · intro t ht
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htSz, ht2⟩
                rcases Finset.mem_filter.mp htSz with ⟨htS, hleg1⟩
                rcases Finset.mem_filter.mp htS with ⟨htmem, heq, _⟩
                have haE : t.1 ∈ E := (Finset.mem_product.mp htmem).1
                rw [ht2] at hleg1 heq
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨haE, hleg1, heq.symm.trans hleg1⟩)
              · intro t₁ ht₁ t₂ ht₂ hfst
                exact Prod.ext hfst
                  ((Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2.trans
                    (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2.symm)
        _ = 2 * E.card ^ 2 := by
            rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_comm, sq]
    omega

end ZeroLegBridge

/-! ### 3. Murphy–Petridis–Pham–Rudnev–Stevens Corollaries and the Arbitrary-Field Bound -/

section Megatheorems

/-- **Murphy–Petridis–Pham–Rudnev–Stevens prime-field isosceles triple bound**
(Murphy–Petridis–Pham–Rudnev–Stevens, *J. Lond. Math. Soc.* **105** (2022), no. 1, 469–499,
Theorem 4): there exists an absolute constant `C > 0` such that for every prime `p` and every
subset `E ⊆ (ZMod p) × (ZMod p)`,
`isoscelesTriples E E ≤ C * (|E| ^ 3 / p + p ^ (2 / 3) * |E| ^ (5 / 3) + p ^ (1 / 4) * |E| ^ 2)`.
Derived from `FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_zmod_le` by bounding
zero-leg non-isotropic triples by `2 * |E| ^ 2`. -/
theorem murphy_isoscelesTriples_prime_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p × ZMod p)),
        (isoscelesTriples E E : ℝ) ≤
          C * ((E.card : ℝ) ^ 3 / (p : ℝ) +
            (p : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (5 / 3 : ℝ) +
            (p : ℝ) ^ (1 / 4 : ℝ) * (E.card : ℝ) ^ 2) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    PaperLib.FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_zmod_le
  refine ⟨C + 2, by positivity, fun p _ E ↦ ?_⟩
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp14 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hp_one (by norm_num)
  have hbridge : (isoscelesTriples E E : ℝ) ≤
      ((FiniteFieldIncidence.nonzeroIsoscelesTriples E).card : ℝ) + 2 * (E.card : ℝ) ^ 2 := by
    exact_mod_cast isoscelesTriples_le_card_nonzeroIsoscelesTriples_add_two_mul_sq E
  have hnz := hbound p E
  have h2le : 2 * (E.card : ℝ) ^ 2 ≤
      2 * ((E.card : ℝ) ^ 3 / (p : ℝ) +
        (p : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (5 / 3 : ℝ) +
        (p : ℝ) ^ (1 / 4 : ℝ) * (E.card : ℝ) ^ 2) := by
    have h1 : 0 ≤ (E.card : ℝ) ^ 3 / (p : ℝ) := by positivity
    have h2 : 0 ≤ (p : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (5 / 3 : ℝ) := by positivity
    have h3 : (E.card : ℝ) ^ 2 ≤ (p : ℝ) ^ (1 / 4 : ℝ) * (E.card : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hp14
    linarith
  linarith

/-- Absorbed cubic main-term consequence of `murphy_isoscelesTriples_prime_le`: for any `C₀ > 0`,
above the threshold `C₀ * p ^ (5 / 4) ≤ |E|`, both remainder terms are absorbed into
`K * |E| ^ 3 / p`. -/
theorem murphy_isoscelesTriples_prime_le_cube_div {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p × ZMod p)),
        C₀ * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          (isoscelesTriples E E : ℝ) ≤ K * ((E.card : ℝ) ^ 3 / (p : ℝ)) := by
  obtain ⟨C, hC_pos, hbound⟩ := murphy_isoscelesTriples_prime_le
  refine ⟨C * (1 + (C₀ ^ (4 / 3 : ℝ))⁻¹ + C₀⁻¹), by positivity, fun p _ E hE ↦ ?_⟩
  set q : ℝ := (p : ℝ)
  set n : ℝ := (E.card : ℝ)
  have hp_pos : 0 < q := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hE
  have hterm2 : q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * (n ^ 3 / q) := by
    have hrpow : C₀ ^ (4 / 3 : ℝ) * q ^ (5 / 3 : ℝ) ≤ n ^ (4 / 3 : ℝ) := by
      calc C₀ ^ (4 / 3 : ℝ) * q ^ (5 / 3 : ℝ)
          = (C₀ * q ^ (5 / 4 : ℝ)) ^ (4 / 3 : ℝ) := by
            rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul hp_pos.le]
            norm_num
        _ ≤ n ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hE (by norm_num)
    have hq53 : q ^ (5 / 3 : ℝ) ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) := by
      have hc_pos : 0 < C₀ ^ (4 / 3 : ℝ) := by positivity
      calc q ^ (5 / 3 : ℝ) = (C₀ ^ (4 / 3 : ℝ))⁻¹ * (C₀ ^ (4 / 3 : ℝ) * q ^ (5 / 3 : ℝ)) := by
            field_simp [hc_pos.ne']
        _ ≤ (C₀ ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
    have hq_split : q * q ^ (2 / 3 : ℝ) = q ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hp_pos.le (by norm_num)]; norm_num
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
      rw [← Real.rpow_one_add' hp_pos.le (by norm_num)]; norm_num
    have hq54 : q ^ (5 / 4 : ℝ) ≤ C₀⁻¹ * n := by
      calc q ^ (5 / 4 : ℝ) = C₀⁻¹ * (C₀ * q ^ (5 / 4 : ℝ)) := by field_simp [hC₀.ne']
        _ ≤ C₀⁻¹ * n := mul_le_mul_of_nonneg_left hE (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hp_pos]
    calc q ^ (1 / 4 : ℝ) * n ^ 2 * q = (q * q ^ (1 / 4 : ℝ)) * n ^ 2 := by ring
      _ = q ^ (5 / 4 : ℝ) * n ^ 2 := by rw [hq_split]
      _ ≤ (C₀⁻¹ * n) * n ^ 2 := mul_le_mul_of_nonneg_right hq54 (by positivity)
      _ = C₀⁻¹ * n ^ 3 := by ring
  have hsum : n ^ 3 / q + q ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) + q ^ (1 / 4 : ℝ) * n ^ 2 ≤
      (1 + (C₀ ^ (4 / 3 : ℝ))⁻¹ + C₀⁻¹) * (n ^ 3 / q) := by linarith
  exact (hbound p E).trans ((mul_le_mul_of_nonneg_left hsum hC_pos.le).trans_eq (by ring))

/-- **Murphy–Petridis–Pham–Rudnev–Stevens arbitrary-field isosceles triple bound**
(Murphy–Petridis–Pham–Rudnev–Stevens, *J. Lond. Math. Soc.* **105** (2022), 469–499): there exists
an absolute real constant `K ≥ 4` such that for every field `F` and every finite planar point set
`E ⊆ F × F` satisfying `|E| ≤ (ringChar F) ^ (4 / 3)` whenever `ringChar F ≠ 0`, the number of
ordered non-isotropic isosceles triples in `E` satisfies
`isoscelesTriples E E ≤ K * |E| ^ (7 / 3)`. In characteristic `2` the count is `0`; otherwise
this is `exists_isoscelesTriples_le_rpow_seven_thirds`. -/
theorem murphy_isoscelesTriples_arbitrary_field :
    ∃ K : ℝ, 4 ≤ K ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (E : Finset (F × F)),
        (ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) →
          (isoscelesTriples E E : ℝ) ≤ K * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  obtain ⟨K, hK4, hbound⟩ := exists_isoscelesTriples_le_rpow_seven_thirds.{u}
  refine ⟨K, hK4, fun F _ _ E hE ↦ ?_⟩
  by_cases h2 : (2 : F) = 0
  · rw [isoscelesTriples_eq_zero_of_two_eq_zero h2, Nat.cast_zero]
    have : (0 : ℝ) ≤ K := by linarith
    positivity
  · exact hbound F h2 E hE

/-- Over any field `F` of characteristic zero, the `K * |E| ^ (7 / 3)` bound on
`isoscelesTriples E E` holds uniformly for all finite subsets `E ⊆ F × F` with no cardinality
restriction. -/
theorem murphy_isoscelesTriples_charZero :
    ∃ K : ℝ, 4 ≤ K ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (E : Finset (F × F)),
        (isoscelesTriples E E : ℝ) ≤ K * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  obtain ⟨K, hK4, hbound⟩ := murphy_isoscelesTriples_arbitrary_field.{u}
  exact ⟨K, hK4, fun F _ _ _ E ↦ hbound F E fun hchar ↦ absurd (ringChar.eq_zero (R := F)) hchar⟩

end Megatheorems

/-! ### 4. Medium-Regime Inhabitation and Positive-Characteristic Sharpness -/

section Sharpness

/-- Intended-domain joint satisfiability witness for `murphy_isoscelesTriples_prime_le_cube_div`:
for every `C₀ > 0`, there exist a prime `p` and a nonempty finite subset
`E : Finset (ZMod p × ZMod p)` simultaneously satisfying `C₀ * p ^ (5 / 4) ≤ |E|` and
`|E| ≤ p ^ (4 / 3)`. -/
theorem exists_prime_finset_mem_murphy_regime {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (ZMod p × ZMod p)),
      E.Nonempty ∧
        C₀ * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) ∧ (E.card : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := by
  let M : ℕ := ⌈C₀⌉₊ + 1
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes (M ^ 12)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
  have hpM_real : (M : ℝ) ^ 12 ≤ (p : ℝ) := by exact_mod_cast hpM
  have hMle : (M : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) ?_
    have hlhs : ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 12 = (p : ℝ) ^ 15 := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (5 / 4 : ℝ)) 12, ← Real.rpow_mul hp_pos.le]
      norm_num
    have hrhs : ((p : ℝ) ^ (4 / 3 : ℝ)) ^ 12 = (p : ℝ) ^ 16 := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (4 / 3 : ℝ)) 12, ← Real.rpow_mul hp_pos.le]
      norm_num
    calc
      ((M : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ)) ^ 12
          = (M : ℝ) ^ 12 * ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 12 := mul_pow _ _ _
      _ = (M : ℝ) ^ 12 * (p : ℝ) ^ 15 := by rw [hlhs]
      _ ≤ (p : ℝ) * (p : ℝ) ^ 15 := mul_le_mul_of_nonneg_right hpM_real (by positivity)
      _ = (p : ℝ) ^ 16 := by ring
      _ = ((p : ℝ) ^ (4 / 3 : ℝ)) ^ 12 := hrhs.symm
  have h1le_rpow : (1 : ℝ) ≤ (p : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow hp_ge_one (by norm_num)
  have hC₀_M : C₀ + 1 ≤ (M : ℝ) := by
    dsimp only [M]
    push_cast
    linarith [Nat.le_ceil C₀]
  let n : ℕ := ⌊(p : ℝ) ^ (4 / 3 : ℝ)⌋₊
  have hn_hi : (n : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hn_lo_lt : (p : ℝ) ^ (4 / 3 : ℝ) - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
  have hC₀_mul : (C₀ + 1) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (M : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right hC₀_M (by positivity)
  have hn_lo : C₀ * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hp43_le_sq : (p : ℝ) ^ (4 / 3 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    have hlhs : ((p : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (p : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hlhs, Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ hp_ge_one (by norm_num)
  have hn_le_univ : n ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := by
    have hcard : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
      simp [ZMod.card, sq]
    rw [hcard]
    exact Nat.floor_le_of_le hp43_le_sq
  obtain ⟨E, _, hEcard⟩ := Finset.exists_subset_card_eq hn_le_univ
  have hE_ne : E.Nonempty := Finset.card_pos.mp <| by
    have hpos : (0 : ℝ) < (E.card : ℝ) :=
      lt_of_lt_of_le (mul_pos hC₀ (by positivity)) (hEcard ▸ hn_lo)
    exact_mod_cast hpos
  exact ⟨p, ⟨hp_prime⟩, E, hE_ne, hEcard ▸ hn_lo, hEcard ▸ hn_hi⟩

/-- Over any finite field `F` of odd characteristic (`ringChar F ≠ 2`), the full affine plane
`Finset.univ : Finset (F × F)` spans at least `|F| ^ 3 * (|F| - 1) ^ 2` ordered non-isotropic
isosceles triples. -/
theorem card_pow_three_mul_sub_one_sq_le_isoscelesTriples_univ {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) :
    Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 2 ≤
      isoscelesTriples (Finset.univ : Finset (F × F)) Finset.univ := by
  set q : ℕ := Fintype.card F
  have hq_pos : 1 ≤ q := Fintype.card_pos
  rw [isoscelesTriples_eq_weighted_bisector_incidences hF]
  have hline : ∀ ℓ : FiniteFieldIncidence.AffineLine F,
      ((Finset.univ : Finset (F × F)) ∩ FiniteFieldIncidence.lineFinset ℓ).card = q := by
    intro ℓ
    rw [Finset.univ_inter, FiniteFieldIncidence.card_lineFinset]
  simp_rw [hline, ← Finset.sum_mul, sum_bisectorMult_eq]
  let U : Finset (F × F) := Finset.univ
  have hpart :
      ((U ×ˢ U).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0).card +
        ((U ×ˢ U).filter fun p ↦ planarNormSq (p.1 - p.2) = 0).card = (U ×ˢ U).card := by
    simpa [Classical.not_not] using
      (Finset.card_filter_add_card_filter_not (s := U ×ˢ U)
        (p := fun p ↦ planarNormSq (p.1 - p.2) ≠ 0))
  have hU_card : (U ×ˢ U).card = q ^ 4 := by
    have hU : U.card = q ^ 2 := by simp [U, q, sq]
    rw [Finset.card_product, hU]
    ring
  have hzero_eq :
      ((U ×ˢ U).filter fun p ↦ planarNormSq (p.1 - p.2) = 0).card =
        q ^ 2 * (planarCircle (0 : F)).card := by
    rw [← planarDistPairs_def, ← planarDistCount_def,
      planarDistCount_eq_sum_card_inter_planarCircleAt]
    have hterm : ∀ x ∈ U, (U ∩ planarCircleAt x 0).card = (planarCircle (0 : F)).card := by
      intro x _
      rw [Finset.univ_inter, card_planarCircleAt_eq_card_planarCircle]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hU : U.card = q ^ 2 := by simp [U, q, sq]
    rw [hU, smul_eq_mul]
  have hcircle_le : (planarCircle (0 : F)).card ≤ 2 * q - 1 := by
    by_cases hsq : IsSquare (-1 : F)
    · exact (card_planarCircle_zero_of_isSquare_neg_one hF hsq).le
    · rw [card_planarCircle_zero_of_not_isSquare_neg_one hsq]
      omega
  have hnz_ge :
      q ^ 2 * (q - 1) ^ 2 ≤ ((U ×ˢ U).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0).card := by
    have hzero_le :
        ((U ×ˢ U).filter fun p ↦ planarNormSq (p.1 - p.2) = 0).card ≤ q ^ 2 * (2 * q - 1) := by
      rw [hzero_eq]
      exact Nat.mul_le_mul_left (q ^ 2) hcircle_le
    have hident : q ^ 2 * (q - 1) ^ 2 + q ^ 2 * (2 * q - 1) = q ^ 4 := by
      obtain ⟨k, hq⟩ := Nat.exists_eq_add_of_le hq_pos
      have h1 : 1 + k - 1 = k := by omega
      have h2 : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
      rw [hq, h1, h2]
      ring
    omega
  calc
    q ^ 3 * (q - 1) ^ 2 = (q ^ 2 * (q - 1) ^ 2) * q := by ring
    _ ≤ ((U ×ˢ U).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0).card * q :=
        Nat.mul_le_mul_right q hnz_ge

private lemma exists_large_prime_rpow_lt (K : ℝ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      K * (((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ)) < ((p ^ 3 * (p - 1) ^ 2 : ℕ) : ℝ) := by
  let M : ℝ := max K 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let B : ℕ := max 3 (⌈64 * M ^ 3⌉₊ + 1)
  obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes B
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hpB
  have hp_gt : 64 * M ^ 3 < (p : ℝ) := by
    have hceil : ⌈64 * M ^ 3⌉₊ + 1 ≤ p := (le_max_right _ _).trans hpB
    have hle : 64 * M ^ 3 ≤ (⌈64 * M ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈64 * M ^ 3⌉₊ : ℝ) < (p : ℝ) := by exact_mod_cast (show ⌈64 * M ^ 3⌉₊ < p by omega)
    linarith
  have hp_sub_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hrpow_lt : M * (((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ)) < (p : ℝ) ^ 3 * ((p : ℝ) - 1) ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    have hlhs : (M * (((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ))) ^ 3 = M ^ 3 * (p : ℝ) ^ 14 := by
      have hp14 : ((((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ))) ^ 3 = (p : ℝ) ^ 14 := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (((p : ℝ) ^ 2) ^ (7 / 3 : ℝ)) 3,
          ← Real.rpow_mul (by positivity),
          show (7 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [mul_pow, hp14]
    have hpow6 : ((p : ℝ) / 2) ^ 6 ≤ ((p : ℝ) - 1) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hp_sub_ge 6
    calc
      (M * (((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ))) ^ 3 = M ^ 3 * (p : ℝ) ^ 14 := hlhs
      _ < ((p : ℝ) / 64) * (p : ℝ) ^ 14 := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          linarith
      _ = (p : ℝ) ^ 9 * ((p : ℝ) / 2) ^ 6 := by ring
      _ ≤ (p : ℝ) ^ 9 * ((p : ℝ) - 1) ^ 6 := mul_le_mul_of_nonneg_left hpow6 (by positivity)
      _ = ((p : ℝ) ^ 3 * ((p : ℝ) - 1) ^ 2) ^ 3 := by ring
  have hK_le :
      K * (((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ)) ≤ M * (((p ^ 2 : ℕ) : ℝ) ^ (7 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)
  have hrhs_cast : ((p ^ 3 * (p - 1) ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 3 * ((p : ℝ) - 1) ^ 2 := by
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
    simp [Nat.cast_mul, Nat.cast_pow, hsub]
  refine ⟨p, hp_prime, hp3, ?_⟩
  rw [hrhs_cast]
  exact hK_le.trans_lt hrpow_lt

/-- Hypothesis-sharpness counterexample for the positive-characteristic cutoff in
`murphy_isoscelesTriples_arbitrary_field`: for every real constant `K`, there exists an odd prime
`p` such that `E = Finset.univ : Finset (ZMod p × ZMod p)` satisfies
`(ringChar (ZMod p)) ^ (4 / 3) < |E|` and `K * |E| ^ (7 / 3) < isoscelesTriples E E`. -/
theorem exists_prime_univ_isoscelesTriples_gt (K : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ≠ 2 ∧
        (ringChar (ZMod p) : ℝ) ^ (4 / 3 : ℝ) <
          ((Finset.univ : Finset (ZMod p × ZMod p)).card : ℝ) ∧
        K * ((Finset.univ : Finset (ZMod p × ZMod p)).card : ℝ) ^ (7 / 3 : ℝ) <
          (isoscelesTriples (Finset.univ : Finset (ZMod p × ZMod p)) Finset.univ : ℝ) := by
  obtain ⟨p, hp_prime, hp3, hlt⟩ := exists_large_prime_rpow_lt K
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_ne_two : p ≠ 2 := by omega
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hcard_univ : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
    simp [ZMod.card, sq]
  have hchar_zmod : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hcutoff :
      (ringChar (ZMod p) : ℝ) ^ (4 / 3 : ℝ) <
        ((Finset.univ : Finset (ZMod p × ZMod p)).card : ℝ) := by
    rw [hchar_zmod, hcard_univ, Nat.cast_pow]
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    have hlhs : ((p : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (p : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hlhs, ← pow_mul]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    exact pow_lt_pow_right₀ hp1 (by norm_num)
  have hchar_ne_two : ringChar (ZMod p) ≠ 2 := by
    rw [hchar_zmod]
    exact hp_ne_two
  have hiso_ge_nat := card_pow_three_mul_sub_one_sq_le_isoscelesTriples_univ
    (F := ZMod p) hchar_ne_two
  rw [ZMod.card] at hiso_ge_nat
  have hiso_ge :
      ((p ^ 3 * (p - 1) ^ 2 : ℕ) : ℝ) ≤
        (isoscelesTriples (Finset.univ : Finset (ZMod p × ZMod p)) Finset.univ : ℝ) := by
    exact_mod_cast hiso_ge_nat
  refine ⟨p, ⟨hp_prime⟩, hp_ne_two, hcutoff, ?_⟩
  rw [hcard_univ]
  exact hlt.trans_le hiso_ge

/-- Dropping the positive-characteristic cutoff `ringChar F ≠ 0 → |E| ≤ (ringChar F) ^ (4 / 3)`
makes `murphy_isoscelesTriples_arbitrary_field` false in every universe `u`. -/
theorem not_exists_isoscelesTriples_le_rpow_without_char_bound :
    ¬ ∃ K : ℝ, ∀ (F : Type u) [Field F] [DecidableEq F] (E : Finset (F × F)),
      (isoscelesTriples E E : ℝ) ≤ K * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  rintro ⟨K, hK⟩
  obtain ⟨p, hp_prime, hp3, hlt⟩ := exists_large_prime_rpow_lt K
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hchar_ne_two : ringChar (ULift.{u} (ZMod p)) ≠ 2 := by
    intro hc
    have h2u : ((2 : ℕ) : ULift.{u} (ZMod p)) = 0 :=
      (ringChar.spec (ULift.{u} (ZMod p)) 2).mpr (by rw [hc])
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      simpa using congrArg ULift.down h2u
    have hdvd : ringChar (ZMod p) ∣ 2 := (ringChar.spec (ZMod p) 2).mp h2z
    rw [ZMod.ringChar_zmod_n] at hdvd
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hiso_ge_nat := card_pow_three_mul_sub_one_sq_le_isoscelesTriples_univ
    (F := ULift.{u} (ZMod p)) hchar_ne_two
  rw [Fintype.card_ulift, ZMod.card] at hiso_ge_nat
  have hiso_ge :
      ((p ^ 3 * (p - 1) ^ 2 : ℕ) : ℝ) ≤
        (isoscelesTriples (Finset.univ : Finset (ULift.{u} (ZMod p) × ULift.{u} (ZMod p)))
          Finset.univ : ℝ) := by
    exact_mod_cast hiso_ge_nat
  have hcard_univ :
      (Finset.univ : Finset (ULift.{u} (ZMod p) × ULift.{u} (ZMod p))).card = p ^ 2 := by
    simp [ZMod.card, sq]
  have hub := hK (ULift.{u} (ZMod p)) Finset.univ
  rw [hcard_univ] at hub
  linarith

end Sharpness

end PlanarDistance
