import PaperLib.Dynamics.NilfactorGowers.Szemeredi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Bridge: PaperLib (`Dynamics.szemeredi_finitary`) -> FormalConjectures/GreensOpenProblems/32

This file reproduces verbatim the definitions `HasGap`, `HasLargeGapDilate`, and the unlinked
`research solved` theorem statement `Green32.green_32.variants.szemeredi_regime` from
`FormalConjectures/GreensOpenProblems/32.lean` (zero open PRs!).

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter
open scoped Pointwise

namespace Green32

-- ============================================================================
-- Verbatim definitions from FormalConjectures/GreensOpenProblems/32.lean
-- ============================================================================

def HasGap {p : ℕ} (A : Finset (ZMod p)) (L : ℕ) : Prop :=
  ∃ x : ZMod p, ∀ (i : ℕ), i < L → x + (i : ZMod p) ∉ A

def HasLargeGapDilate (ω : ℕ → ℝ) : Prop :=
  ∀ᶠ p in atTop, p.Prime →
    100 < ω p ∧ ω p < p ∧
    ∀ A : Finset (ZMod p), A.card = ⌊ω p⌋₊ →
    ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊100 * (p : ℝ) / ω p⌋₊

-- ============================================================================
-- Target theorem (verbatim from FormalConjectures/GreensOpenProblems/32.lean)
-- ============================================================================

/-- In the regime $\omega(p) \sim c p$, this is Szemerédi's theorem [Gr24]. -/
theorem green_32.variants.szemeredi_regime :
    ∀ c, 0 < c ∧ c < 1 → ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p ↦ c * p) →
      HasLargeGapDilate ω := by
  rintro c ⟨hc0, hc1⟩ ω hω
  let L : ℕ := ⌊200 / c⌋₊ + 1
  have hδ : 0 < (1 - c) / 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := Dynamics.szemeredi_finitary L hδ
  have hratio : Tendsto (fun p : ℕ => ω p / (c * (p : ℝ))) atTop (nhds 1) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hω
    · exact h1
    · filter_upwards [eventually_ge_atTop 1] with p hp
      exact mul_ne_zero hc0.ne' (Nat.cast_ne_zero.mpr (by omega))
  have hlower : ∀ᶠ p : ℕ in atTop, (c / 2) * (p : ℝ) < ω p := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 1] with p hp hp1
    have hcp : 0 < c * (p : ℝ) := mul_pos hc0 (Nat.cast_pos.mpr (by omega))
    have hlt := (lt_div_iff₀ hcp).mp hp
    linarith
  have hupper : ∀ᶠ p : ℕ in atTop, ω p < ((1 + c) / 2) * (p : ℝ) := by
    have hbound : 1 < (1 + c) / (2 * c) := by
      rw [one_lt_div (by linarith)]
      linarith
    filter_upwards [hratio.eventually (Iio_mem_nhds hbound),
      eventually_ge_atTop 1] with p hp hp1
    have hcp : 0 < c * (p : ℝ) := mul_pos hc0 (Nat.cast_pos.mpr (by omega))
    have hlt := (div_lt_iff₀ hcp).mp hp
    have heq : (1 + c) / (2 * c) * (c * (p : ℝ)) = ((1 + c) / 2) * (p : ℝ) := by
      field_simp [hc0.ne']
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (200 / c)
  filter_upwards [hlower, hupper, eventually_ge_atTop (max N₀ (max N₁ 2))] with p hlow hupp hp_ge hp_prime
  have hp_N0 : N₀ ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_N1 : N₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
  have hp_pos : 0 < p := hp_prime.pos
  have : Fact p.Prime := ⟨hp_prime⟩
  have h100_lt : 100 < ω p := by
    have h1 : (200 / c) < (p : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hp_N1)
    have h2 : 100 < (c / 2) * (p : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h1 hc0
      have heq : c * (200 / c) = 200 := mul_div_cancel₀ 200 hc0.ne'
      linarith
    linarith
  have hω_lt_p : ω p < (p : ℝ) := by
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    have hle : ((1 + c) / 2) * (p : ℝ) < (p : ℝ) := by nlinarith
    linarith
  refine ⟨h100_lt, hω_lt_p, fun A hA_card => ?_⟩
  let B : Finset ℕ := (Finset.range p).filter fun n => (n : ZMod p) ∉ A
  have hB_card : B.card + A.card = p := by
    let e : Finset ℕ := (Finset.range p).filter fun n => (n : ZMod p) ∈ A
    have hsplit : B.card + e.card = p := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range p)
        (p := fun n : ℕ => (n : ZMod p) ∈ A)
      rw [Finset.card_range] at this
      linarith
    have he_card : e.card = A.card := by
      refine Finset.card_bij (fun n _ => (n : ZMod p)) ?_ ?_ ?_
      · intro n hn
        exact (Finset.mem_filter.mp hn).2
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 : n₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1
        have h2 : n₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hn₂).1
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
      · intro y hy
        refine ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.val_lt, ?_⟩, ZMod.natCast_zmod_val y⟩
        rwa [ZMod.natCast_zmod_val]
    omega
  have hB_dens : (1 - c) / 2 * (p : ℝ) ≤ (B.card : ℝ) := by
    have hA_le : (A.card : ℝ) ≤ ω p := by
      rw [hA_card]
      exact Nat.floor_le (by linarith)
    have hsum : (B.card : ℝ) + (A.card : ℝ) = (p : ℝ) := by exact_mod_cast hB_card
    linarith
  obtain ⟨a, d, hd_pos, hAP⟩ := hN₀ p hp_N0 B (Finset.filter_subset _ _) hB_dens
  have hL_ge2 : 2 ≤ L := by
    have h200 : 1 ≤ ⌊200 / c⌋₊ := Nat.le_floor (show (1 : ℝ) ≤ 200 / c by rw [le_div_iff₀ hc0]; linarith)
    omega
  have hd_lt_p : d < p := by
    have h1 := hAP 1 (by omega)
    have h1_lt : a + 1 * d < p := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    omega
  have hd_ne_zero : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
    have hle : p ≤ d := Nat.le_of_dvd hd_pos hdvd
    omega
  let du : (ZMod p)ˣ := Units.mk0 (d : ZMod p) hd_ne_zero
  refine ⟨du⁻¹, (du⁻¹ : ZMod p) * (a : ZMod p), fun i hi => ?_⟩
  have hfloor_le : ⌊100 * (p : ℝ) / ω p⌋₊ ≤ L := by
    have hle : 100 * (p : ℝ) / ω p ≤ 200 / c := by
      rw [div_le_div_iff₀ (by linarith) hc0]
      nlinarith
    have hfl := Nat.floor_mono hle
    omega
  have hiL : i < L := lt_of_lt_of_le hi hfloor_le
  have hmemB := hAP i hiL
  have hnotA : ((a + i * d : ℕ) : ZMod p) ∉ A := (Finset.mem_filter.mp hmemB).2
  intro hmem_smul
  rw [Finset.mem_smul_finset] at hmem_smul
  obtain ⟨y, hyA, hy_eq⟩ := hmem_smul
  have heq : y = ((a + i * d : ℕ) : ZMod p) := by
    have hmul := congrArg (fun z : ZMod p => (du : ZMod p) * z) hy_eq
    simp only [Units.smul_def, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul, mul_add] at hmul
    rw [hmul, Nat.cast_add, Nat.cast_mul]
    have hdu : (du : ZMod p) = (d : ZMod p) := rfl
    rw [hdu, mul_inv_cancel₀ hd_ne_zero, one_mul, mul_comm (d : ZMod p) (i : ZMod p)]
  rw [heq] at hyA
  exact hnotA hyA

#print axioms green_32.variants.szemeredi_regime

end Green32
