import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Verified Pure-Mathlib Proofs for `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean` (`four_2`, `four_3`)

Proves BOTH unlinked `research solved` theorems from
`FormalConjectures/Arxiv/2602.05192/FirstProof4.lean` (0 conflicting open PRs):
1. `Arxiv.«2602.05192».four_2`: Stam's inequality for finite free additive convolution `⊞_2`
   (exact equality: `1 / Φ₂(p ⊞₂ q) = 1 / Φ₂(p) + 1 / Φ₂(q) = (Δ(p) + Δ(q)) / 2`).
2. `Arxiv.«2602.05192».four_3`: Stam's inequality for finite free additive convolution `⊞_3`
   via translation invariance of `Φ` and `⊞_3`, the exact centered cubic formula
   `1 / Φ₃(X³ - uX + b) = (4u³ - 27b²) / (18u²)`, intermediate value theorem for real-rootedness
   when `4u³ - 27b² > 0`, and the explicit sum-of-squares identity
   `(4(u₁+u₂)³ - 27(b₁+b₂)²) / (18(u₁+u₂)²) - (4u₁³ - 27b₁²) / (18u₁²) - (4u₂³ - 27b₂²) / (18u₂²)
     = 3 ((b₁ u₂² - b₂ u₁²)² + 2 u₁ u₂ (b₁² u₂² + b₂² u₁²)) / (2 u₁² u₂² (u₁ + u₂)²) ≥ 0`.
-/

open Polynomial Finset ENNReal
open scoped Nat

namespace Arxiv.«2602.05192»

variable {F : Type} [Field F]

/-- Verbatim from `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`. -/
noncomputable def finiteAdditiveConvolution (n : ℕ) (p q : F[X]) : F[X] :=
  let c := fun k => ∑ ij ∈ antidiagonal (k : ℕ),
      ((n - ij.1)! * (n - ij.2)! : F) / (n ! * (n - k)! : F) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2)
  ∑ k ∈ range (n + 1), c k • X^(n - k)

local notation p " (⊞_"n ")" q:65  => finiteAdditiveConvolution n p q

/-- Verbatim from `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`. -/
noncomputable def Φ (p : ℝ[X]) : ℝ≥0∞ :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

/-- Verbatim from `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`. -/
def FourProp (p q : ℝ[X]) (n : ℕ) : Prop :=
    p.degree = n → p.roots.card = n → q.degree = n  → q.roots.card = n → p.Monic → q.Monic →
    1 / Φ p + 1 / Φ q ≤ 1 / Φ (p (⊞_n) q)

section Helpers

/-- Explicit expansion of `p (⊞_2) q`. -/
private lemma boxplus2_eq (p q : ℝ[X]) :
    p (⊞_2) q =
      C (p.coeff 2 * q.coeff 2) * X ^ 2 +
      C (p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2) * X +
      C (p.coeff 2 * q.coeff 0 + (1 / 2 : ℝ) * p.coeff 1 * q.coeff 1 + p.coeff 0 * q.coeff 2) := by
  unfold finiteAdditiveConvolution
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  dsimp only
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, pow_zero, pow_one,
    Polynomial.smul_eq_C_mul, mul_one]
  have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hc0 : ∑ ij ∈ antidiagonal 0,
      (((2 - ij.1)! * (2 - ij.2)! : ℝ) / ((2 : ℕ)! * (2 - 0)! : ℝ)) *
        p.coeff (2 - ij.1) * q.coeff (2 - ij.2) = p.coeff 2 * q.coeff 2 := by
    rw [h0]; simp [Nat.factorial]
  have hc1 : ∑ ij ∈ antidiagonal 1,
      (((2 - ij.1)! * (2 - ij.2)! : ℝ) / ((2 : ℕ)! * (2 - 1)! : ℝ)) *
        p.coeff (2 - ij.1) * q.coeff (2 - ij.2) =
      p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2 := by
    rw [h1]; simp [Nat.factorial]
  have hc2 : ∑ ij ∈ antidiagonal 2,
      (((2 - ij.1)! * (2 - ij.2)! : ℝ) / ((2 : ℕ)! * (2 - 2)! : ℝ)) *
        p.coeff (2 - ij.1) * q.coeff (2 - ij.2) =
      p.coeff 2 * q.coeff 0 + (1 / 2 : ℝ) * p.coeff 1 * q.coeff 1 + p.coeff 0 * q.coeff 2 := by
    rw [h2]; simp [Nat.factorial]; ring
  rw [hc0, hc1, hc2]

/-- Explicit expansion of `p (⊞_3) q`. -/
private lemma boxplus3_eq (p q : ℝ[X]) :
    p (⊞_3) q =
      C (p.coeff 3 * q.coeff 3) * X ^ 3 +
      C (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * X ^ 2 +
      C (p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 + p.coeff 1 * q.coeff 3) * X +
      C (p.coeff 3 * q.coeff 0 + (1 / 3 : ℝ) * p.coeff 2 * q.coeff 1 +
          (1 / 3 : ℝ) * p.coeff 1 * q.coeff 2 + p.coeff 0 * q.coeff 3) := by
  unfold finiteAdditiveConvolution
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  dsimp only
  simp only [Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
    pow_zero, pow_one, Polynomial.smul_eq_C_mul, mul_one]
  have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hc0 : ∑ ij ∈ antidiagonal 0,
      (((3 - ij.1)! * (3 - ij.2)! : ℝ) / ((3 : ℕ)! * (3 - 0)! : ℝ)) *
        p.coeff (3 - ij.1) * q.coeff (3 - ij.2) = p.coeff 3 * q.coeff 3 := by
    rw [h0]; simp [Nat.factorial]
  have hc1 : ∑ ij ∈ antidiagonal 1,
      (((3 - ij.1)! * (3 - ij.2)! : ℝ) / ((3 : ℕ)! * (3 - 1)! : ℝ)) *
        p.coeff (3 - ij.1) * q.coeff (3 - ij.2) =
      p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3 := by
    rw [h1]; simp [Nat.factorial]; left; ring
  have hc2 : ∑ ij ∈ antidiagonal 2,
      (((3 - ij.1)! * (3 - ij.2)! : ℝ) / ((3 : ℕ)! * (3 - 2)! : ℝ)) *
        p.coeff (3 - ij.1) * q.coeff (3 - ij.2) =
      p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 + p.coeff 1 * q.coeff 3 := by
    rw [h2]; simp [Nat.factorial]; ring
  have hc3 : ∑ ij ∈ antidiagonal 3,
      (((3 - ij.1)! * (3 - ij.2)! : ℝ) / ((3 : ℕ)! * (3 - 3)! : ℝ)) *
        p.coeff (3 - ij.1) * q.coeff (3 - ij.2) =
      p.coeff 3 * q.coeff 0 + (1 / 3 : ℝ) * p.coeff 2 * q.coeff 1 +
        (1 / 3 : ℝ) * p.coeff 1 * q.coeff 2 + p.coeff 0 * q.coeff 3 := by
    rw [h3]; simp [Nat.factorial]; ring
  rw [hc0, hc1, hc2, hc3]

/-- `1 / Φ ((X - C a) * (X - C b))` equals `ENNReal.ofReal ((a - b) ^ 2 / 2)`. -/
private lemma inv_Phi_quad (a b : ℝ) :
    1 / Φ ((X - C a) * (X - C b)) = ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  have hne : (X - C a) * (X - C b) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
  have hroots : ((X - C a) * (X - C b)).roots = {a, b} := by
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  by_cases hab : a = b
  · subst hab
    have hnot : ¬ ((X - C a) * (X - C a)).roots.Nodup := by
      rw [hroots]
      simp
    simp [Φ, hnot]
  · have hnodup : ((X - C a) * (X - C b)).roots.Nodup := by
      rw [hroots]
      simp [hab]
    have hfinset : ((X - C a) * (X - C b)).roots.toFinset = {a, b} := by
      rw [hroots]
      ext x
      simp
    have hsum : ∑ i ∈ ({a, b} : Finset ℝ),
        (∑ j ∈ ({a, b} : Finset ℝ).erase i, 1 / (i - j)) ^ 2 = 2 / (a - b) ^ 2 := by
      rw [Finset.sum_pair hab]
      have ha_er : ({a, b} : Finset ℝ).erase a = {b} := by
        ext x; simp [hab]
      have hb_er : ({a, b} : Finset ℝ).erase b = {a} := by
        ext x; simp; aesop
      rw [ha_er, hb_er, Finset.sum_singleton, Finset.sum_singleton]
      have hne' : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hne'' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      field_simp [hne', hne'']
      ring
    have hΦ : Φ ((X - C a) * (X - C b)) = ENNReal.ofReal (2 / (a - b) ^ 2) := by
      unfold Φ
      simp only [hnodup, ↓reduceIte]
      rw [hfinset, hsum]
      rfl
    rw [hΦ, one_div]
    have hpos : 0 < 2 / (a - b) ^ 2 := by
      have : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
      positivity
    rw [← ENNReal.ofReal_inv_of_pos hpos, inv_div]

/-- Translation of roots: `(p.comp (X + C s)).roots = p.roots.map (· - s)` for `p ≠ 0`. -/
private lemma roots_comp_X_add_C {p : ℝ[X]} (hp : p ≠ 0) (s : ℝ) :
    (p.comp (X + C s)).roots = p.roots.map (fun r => r - s) := by
  have hcomp_ne : p.comp (X + C s) ≠ 0 := by
    intro h0
    apply hp
    have h1 := congrArg (fun q : ℝ[X] => q.comp (X - C s)) h0
    rw [Polynomial.zero_comp, Polynomial.comp_assoc] at h1
    have hid : (X + C s).comp (X - C s) = X := by
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rwa [hid, Polynomial.comp_X] at h1
  rw [Multiset.ext]
  intro r
  rw [Polynomial.count_roots, Polynomial.rootMultiplicity_eq_multiplicity,
    ite_eq_right (fun h => absurd h hcomp_ne)]
  have hcount : Multiset.count r (p.roots.map (fun x => x - s)) = Multiset.count (r + s) p.roots := by
    rw [Multiset.count_map]
    have hfilt : Multiset.filter (fun x : ℝ => r = x - s) p.roots =
        Multiset.filter (fun x : ℝ => r + s = x) p.roots := by
      refine Multiset.filter_congr fun x _ => ?_
      constructor <;> intro h <;> linarith
    rw [hfilt, Multiset.count_eq_card_filter_eq]
  rw [hcount, Polynomial.count_roots, Polynomial.rootMultiplicity_eq_multiplicity,
    ite_eq_right (fun h => absurd h hp)]
  have hmult_eq : ∀ k : ℕ, (X - C r) ^ k ∣ p.comp (X + C s) ↔ (X - C (r + s)) ^ k ∣ p := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (X - C s), ?_⟩
      have h1 := congrArg (fun f : ℝ[X] => f.comp (X - C s)) hq
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp] at h1
      have hid1 : (X + C s).comp (X - C s) = X := by
        simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hid2 : (X - C r).comp (X - C s) = X - C (r + s) := by
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
        ring
      rwa [hid1, Polynomial.comp_X, hid2] at h1
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (X + C s), ?_⟩
      have h1 := congrArg (fun f : ℝ[X] => f.comp (X + C s)) hq
      rw [Polynomial.mul_comp, Polynomial.pow_comp] at h1
      have hid2 : (X - C (r + s)).comp (X + C s) = X - C r := by
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
      rwa [hid2] at h1
  have hfin1 : FiniteMultiplicity (X - C r) (p.comp (X + C s)) :=
    Polynomial.finiteMultiplicity_X_sub_C r hcomp_ne
  have hfin2 : FiniteMultiplicity (X - C (r + s)) p :=
    Polynomial.finiteMultiplicity_X_sub_C (r + s) hp
  exact le_antisymm
    (hfin2.pow_dvd_iff_le_multiplicity.mp ((hmult_eq _).mp (hfin1.pow_dvd_iff_le_multiplicity.mpr le_rfl)))
    (hfin1.pow_dvd_iff_le_multiplicity.mp ((hmult_eq _).mpr (hfin2.pow_dvd_iff_le_multiplicity.mpr le_rfl)))

/-- `Φ` is translation-invariant: `Φ (p.comp (X + C s)) = Φ p` for `p ≠ 0`. -/
private lemma Phi_comp_X_add_C {p : ℝ[X]} (hp : p ≠ 0) (s : ℝ) :
    Φ (p.comp (X + C s)) = Φ p := by
  unfold Φ
  rw [roots_comp_X_add_C hp s]
  have hinj : Function.Injective (fun r : ℝ => r - s) := fun _ _ h => by linarith
  have hnodup_iff : (p.roots.map (fun r => r - s)).Nodup ↔ p.roots.Nodup :=
    Multiset.nodup_map_iff_of_injective hinj
  by_cases hnd : p.roots.Nodup
  · have hnd' : (p.roots.map (fun r => r - s)).Nodup := hnodup_iff.mpr hnd
    simp only [hnd', hnd, ↓reduceIte]
    congr 2
    have hto : (p.roots.map (fun r => r - s)).toFinset = p.roots.toFinset.image (fun r => r - s) := by
      ext x
      simp
    rw [hto, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have herase : (p.roots.toFinset.image (fun r => r - s)).erase (i - s) =
        (p.roots.toFinset.erase i).image (fun r => r - s) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, j, hj, rfl⟩
        exact ⟨j, ⟨fun h => hne (by rw [h]), hj⟩, rfl⟩
      · rintro ⟨j, ⟨hne, hj⟩, rfl⟩
        exact ⟨fun h => hne (hinj h), j, hj, rfl⟩
    rw [herase, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (i - s) - (j - s) = i - j := by ring
    rw [this]
  · have hnd' : ¬ (p.roots.map (fun r => r - s)).Nodup := mt hnodup_iff.mp hnd
    simp only [hnd', hnd, ↓reduceIte]

/-- Shift equivariance of `⊞_3` for degree-3 polynomials. -/
private lemma boxplus3_comp_X_add_C (p q : ℝ[X]) (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3)
    (s t : ℝ) :
    (p.comp (X + C s)) (⊞_3) (q.comp (X + C t)) = (p (⊞_3) q).comp (X + C (s + t)) := by
  have hcomp_coeff : ∀ (f : ℝ[X]) (u : ℝ), f.natDegree ≤ 3 →
      f.comp (X + C u) =
        C (f.coeff 3) * X ^ 3 +
        C (3 * f.coeff 3 * u + f.coeff 2) * X ^ 2 +
        C (3 * f.coeff 3 * u ^ 2 + 2 * f.coeff 2 * u + f.coeff 1) * X +
        C (f.coeff 3 * u ^ 3 + f.coeff 2 * u ^ 2 + f.coeff 1 * u + f.coeff 0) := by
    intro f u hf
    have hf_eq : f = C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 +
        C (f.coeff 1) * X + C (f.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | _ | k
      · simp
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    conv_lhs => rw [hf_eq]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff_cubic : ∀ (a3 a2 a1 a0 : ℝ),
      let P : ℝ[X] := C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
      P.coeff 3 = a3 ∧ P.coeff 2 = a2 ∧ P.coeff 1 = a1 ∧ P.coeff 0 = a0 := by
    intro a3 a2 a1 a0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have hp_c := hcomp_coeff p s hp
  have hq_c := hcomp_coeff q t hq
  have hp3 : (p.comp (X + C s)).coeff 3 = p.coeff 3 := by
    rw [hp_c]; exact (hcoeff_cubic _ _ _ _).1
  have hp2 : (p.comp (X + C s)).coeff 2 = 3 * p.coeff 3 * s + p.coeff 2 := by
    rw [hp_c]; exact (hcoeff_cubic _ _ _ _).2.1
  have hp1 : (p.comp (X + C s)).coeff 1 = 3 * p.coeff 3 * s ^ 2 + 2 * p.coeff 2 * s + p.coeff 1 := by
    rw [hp_c]; exact (hcoeff_cubic _ _ _ _).2.2.1
  have hp0 : (p.comp (X + C s)).coeff 0 =
      p.coeff 3 * s ^ 3 + p.coeff 2 * s ^ 2 + p.coeff 1 * s + p.coeff 0 := by
    rw [hp_c]; exact (hcoeff_cubic _ _ _ _).2.2.2
  have hq3 : (q.comp (X + C t)).coeff 3 = q.coeff 3 := by
    rw [hq_c]; exact (hcoeff_cubic _ _ _ _).1
  have hq2 : (q.comp (X + C t)).coeff 2 = 3 * q.coeff 3 * t + q.coeff 2 := by
    rw [hq_c]; exact (hcoeff_cubic _ _ _ _).2.1
  have hq1 : (q.comp (X + C t)).coeff 1 = 3 * q.coeff 3 * t ^ 2 + 2 * q.coeff 2 * t + q.coeff 1 := by
    rw [hq_c]; exact (hcoeff_cubic _ _ _ _).2.2.1
  have hq0 : (q.comp (X + C t)).coeff 0 =
      q.coeff 3 * t ^ 3 + q.coeff 2 * t ^ 2 + q.coeff 1 * t + q.coeff 0 := by
    rw [hq_c]; exact (hcoeff_cubic _ _ _ _).2.2.2
  have hr_deg : (p (⊞_3) q).natDegree ≤ 3 := by
    rw [boxplus3_eq]
    have h0 : (C (p.coeff 3 * q.coeff 3) * X ^ 3).natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have h1 : (C (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * X ^ 2).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have h2 : (C (p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 +
        p.coeff 1 * q.coeff 3) * X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have h3 : (C (p.coeff 3 * q.coeff 0 + (1 / 3 : ℝ) * p.coeff 2 * q.coeff 1 +
        (1 / 3 : ℝ) * p.coeff 1 * q.coeff 2 + p.coeff 0 * q.coeff 3)).natDegree = 0 :=
      Polynomial.natDegree_C _
    have ha := Polynomial.natDegree_add_le
      (C (p.coeff 3 * q.coeff 3) * X ^ 3 +
        C (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * X ^ 2 +
        C (p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 +
          p.coeff 1 * q.coeff 3) * X)
      (C (p.coeff 3 * q.coeff 0 + (1 / 3 : ℝ) * p.coeff 2 * q.coeff 1 +
        (1 / 3 : ℝ) * p.coeff 1 * q.coeff 2 + p.coeff 0 * q.coeff 3))
    have hb := Polynomial.natDegree_add_le
      (C (p.coeff 3 * q.coeff 3) * X ^ 3 +
        C (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * X ^ 2)
      (C (p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 +
        p.coeff 1 * q.coeff 3) * X)
    have hc := Polynomial.natDegree_add_le
      (C (p.coeff 3 * q.coeff 3) * X ^ 3)
      (C (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * X ^ 2)
    omega
  have hr_c := hcomp_coeff (p (⊞_3) q) (s + t) hr_deg
  have hr3 : (p (⊞_3) q).coeff 3 = p.coeff 3 * q.coeff 3 := by
    rw [boxplus3_eq]; exact (hcoeff_cubic _ _ _ _).1
  have hr2 : (p (⊞_3) q).coeff 2 = p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3 := by
    rw [boxplus3_eq]; exact (hcoeff_cubic _ _ _ _).2.1
  have hr1 : (p (⊞_3) q).coeff 1 =
      p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 + p.coeff 1 * q.coeff 3 := by
    rw [boxplus3_eq]; exact (hcoeff_cubic _ _ _ _).2.2.1
  have hr0 : (p (⊞_3) q).coeff 0 =
      p.coeff 3 * q.coeff 0 + (1 / 3 : ℝ) * p.coeff 2 * q.coeff 1 +
      (1 / 3 : ℝ) * p.coeff 1 * q.coeff 2 + p.coeff 0 * q.coeff 3 := by
    rw [boxplus3_eq]; exact (hcoeff_cubic _ _ _ _).2.2.2
  rw [hr_c, hr3, hr2, hr1, hr0, boxplus3_eq, hp3, hp2, hp1, hp0, hq3, hq2, hq1, hq0]
  have heq2 : p.coeff 3 * (3 * q.coeff 3 * t + q.coeff 2) +
      (3 * p.coeff 3 * s + p.coeff 2) * q.coeff 3 =
      3 * (p.coeff 3 * q.coeff 3) * (s + t) +
        (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) := by ring
  have heq1 : p.coeff 3 * (3 * q.coeff 3 * t ^ 2 + 2 * q.coeff 2 * t + q.coeff 1) +
      (2 / 3 : ℝ) * (3 * p.coeff 3 * s + p.coeff 2) * (3 * q.coeff 3 * t + q.coeff 2) +
      (3 * p.coeff 3 * s ^ 2 + 2 * p.coeff 2 * s + p.coeff 1) * q.coeff 3 =
      3 * (p.coeff 3 * q.coeff 3) * (s + t) ^ 2 +
        2 * (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * (s + t) +
        (p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 +
          p.coeff 1 * q.coeff 3) := by ring
  have heq0 : p.coeff 3 * (q.coeff 3 * t ^ 3 + q.coeff 2 * t ^ 2 + q.coeff 1 * t + q.coeff 0) +
      (1 / 3 : ℝ) * (3 * p.coeff 3 * s + p.coeff 2) *
        (3 * q.coeff 3 * t ^ 2 + 2 * q.coeff 2 * t + q.coeff 1) +
      (1 / 3 : ℝ) * (3 * p.coeff 3 * s ^ 2 + 2 * p.coeff 2 * s + p.coeff 1) *
        (3 * q.coeff 3 * t + q.coeff 2) +
      (p.coeff 3 * s ^ 3 + p.coeff 2 * s ^ 2 + p.coeff 1 * s + p.coeff 0) * q.coeff 3 =
      (p.coeff 3 * q.coeff 3) * (s + t) ^ 3 +
        (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * (s + t) ^ 2 +
        (p.coeff 3 * q.coeff 1 + (2 / 3 : ℝ) * p.coeff 2 * q.coeff 2 +
          p.coeff 1 * q.coeff 3) * (s + t) +
        (p.coeff 3 * q.coeff 0 + (1 / 3 : ℝ) * p.coeff 2 * q.coeff 1 +
          (1 / 3 : ℝ) * p.coeff 1 * q.coeff 2 + p.coeff 0 * q.coeff 3) := by ring
  rw [heq2, heq1, heq0]

/-- `1 / Φ₃` for a centered monic cubic `(X - C r₁) * (X - C r₂) * (X - C r₃)` with
`r₁ + r₂ + r₃ = 0`. -/
private lemma inv_Phi_centered_cubic (r₁ r₂ r₃ : ℝ) (hsum : r₁ + r₂ + r₃ = 0) :
    let u := -(r₁ * r₂ + r₂ * r₃ + r₃ * r₁)
    let b := -(r₁ * r₂ * r₃)
    let f := (X - C r₁) * (X - C r₂) * (X - C r₃)
    f = X ^ 3 - C u * X + C b ∧
    0 ≤ u ∧
    0 ≤ 4 * u ^ 3 - 27 * b ^ 2 ∧
    (u = 0 → b = 0) ∧
    (0 < u → 1 / Φ f = ENNReal.ofReal ((4 * u ^ 3 - 27 * b ^ 2) / (18 * u ^ 2))) := by
  intro u b f
  have hf_eq : f = X ^ 3 - C u * X + C b := by
    dsimp only [f, u, b]
    simp only [map_neg, map_add, map_mul]
    have hsumC : C r₁ + C r₂ + C r₃ = 0 := by rw [← map_add, ← map_add, hsum, map_zero]
    linear_combination -X ^ 2 * hsumC
  have hu_nn : 0 ≤ u := by
    have h2u : 2 * u = r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by
      dsimp only [u]; linear_combination -(r₁ + r₂ + r₃) * hsum
    nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
  have hdisc : 4 * u ^ 3 - 27 * b ^ 2 = ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := by
    dsimp only [u, b]
    have hr3 : r₃ = -(r₁ + r₂) := by linarith
    rw [hr3]
    ring
  have hdisc_nn : 0 ≤ 4 * u ^ 3 - 27 * b ^ 2 := by
    rw [hdisc]; exact sq_nonneg _
  have hu0 : u = 0 → b = 0 := by
    intro hu
    have h2u : 2 * u = r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by
      dsimp only [u]; linear_combination -(r₁ + r₂ + r₃) * hsum
    have h1 : r₁ = 0 := by nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
    dsimp only [b]; rw [h1]; ring
  refine ⟨hf_eq, hu_nn, hdisc_nn, hu0, ?_⟩
  intro hu_pos
  have hf_ne : f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂))
      (Polynomial.X_sub_C_ne_zero r₃)
  have hroots : f.roots = {r₁, r₂, r₃} := by
    dsimp only [f]
    rw [Polynomial.roots_mul hf_ne, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  by_cases hdist : r₁ ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₃ ≠ r₁
  · obtain ⟨h12, h23, h31⟩ := hdist
    have h13 : r₁ ≠ r₃ := Ne.symm h31
    have h21 : r₂ ≠ r₁ := Ne.symm h12
    have h32 : r₃ ≠ r₂ := Ne.symm h23
    have hnodup : f.roots.Nodup := by
      rw [hroots]
      simp [h12, h13, h23]
    have hfinset : f.roots.toFinset = {r₁, r₂, r₃} := by
      rw [hroots]; ext x; simp
    have hsum_phi : ∑ i ∈ ({r₁, r₂, r₃} : Finset ℝ),
        (∑ j ∈ ({r₁, r₂, r₃} : Finset ℝ).erase i, 1 / (i - j)) ^ 2 =
        18 * u ^ 2 / (4 * u ^ 3 - 27 * b ^ 2) := by
      have h1_notin : r₁ ∉ ({r₂, r₃} : Finset ℝ) := by simp [h12, h13]
      rw [Finset.sum_insert h1_notin, Finset.sum_pair h23]
      have he1 : ({r₁, r₂, r₃} : Finset ℝ).erase r₁ = {r₂, r₃} := by
        ext x; simp [h12, h13]
      have he2 : ({r₁, r₂, r₃} : Finset ℝ).erase r₂ = {r₁, r₃} := by
        ext x; simp; aesop
      have he3 : ({r₁, r₂, r₃} : Finset ℝ).erase r₃ = {r₁, r₂} := by
        ext x; simp; aesop
      rw [he1, he2, he3, Finset.sum_pair h23, Finset.sum_pair h13, Finset.sum_pair h12]
      rw [hdisc]
      have hd12 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
      have hd13 : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr h13
      have hd21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h21
      have hd23 : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr h23
      have hd31 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr h31
      have hd32 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr h32
      have hprod_ne : ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hd12 hd23) hd31)
      have hr3 : r₃ = -(r₁ + r₂) := by linarith
      dsimp only [u]
      field_simp [hd12, hd13, hd21, hd23, hd31, hd32, hprod_ne]
      rw [hr3]
      ring
    have hΦ : Φ f = ENNReal.ofReal (18 * u ^ 2 / (4 * u ^ 3 - 27 * b ^ 2)) := by
      unfold Φ
      simp only [hnodup, ↓reduceIte]
      rw [hfinset, hsum_phi]
      rfl
    have hdisc_pos : 0 < 4 * u ^ 3 - 27 * b ^ 2 := by
      rw [hdisc]
      exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12)
        (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h31))
    have hphi_pos : 0 < 18 * u ^ 2 / (4 * u ^ 3 - 27 * b ^ 2) := by positivity
    rw [hΦ, one_div, ← ENNReal.ofReal_inv_of_pos hphi_pos, inv_div]
  · have hdisc0 : 4 * u ^ 3 - 27 * b ^ 2 = 0 := by
      rw [hdisc]
      by_cases h12 : r₁ = r₂
      · simp [h12]
      · by_cases h23 : r₂ = r₃
        · simp [h23]
        · have h31 : r₃ = r₁ := by tauto
          simp [h31]
    have hnot : ¬ f.roots.Nodup := by
      rw [hroots]
      by_cases h12 : r₁ = r₂
      · simp [h12]
      · by_cases h23 : r₂ = r₃
        · simp [h23]
        · have h31 : r₃ = r₁ := by tauto
          simp [h31]
    simp [Φ, hnot, hdisc0]

/-- Any centered monic cubic `X^3 - C u * X + C b` with `0 < u` and `0 < 4 * u^3 - 27 * b^2`
splits into three distinct linear factors `(X - C r₁) * (X - C r₂) * (X - C r₃)` with
`r₁ + r₂ + r₃ = 0`. -/
private lemma centered_cubic_splits {u b : ℝ} (hu : 0 < u) (hΔ : 0 < 4 * u ^ 3 - 27 * b ^ 2) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ + r₂ + r₃ = 0 ∧
      X ^ 3 - C u * X + C b = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  let f : ℝ[X] := X ^ 3 - C u * X + C b
  let c : ℝ := Real.sqrt (u / 3)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = u / 3 := Real.sq_sqrt (by positivity)
  have hfc_val : ∀ x : ℝ, f.eval x = x ^ 3 - u * x + b := fun x => by simp [f]
  have h2uc_gt : |b| < 2 * u * c / 3 := by
    have hsq : b ^ 2 < (2 * u * c / 3) ^ 2 := by
      have : (2 * u * c / 3) ^ 2 = 4 * u ^ 2 * c ^ 2 / 9 := by ring
      rw [this, hc_sq]
      linarith
    have hpos : 0 < 2 * u * c / 3 := by positivity
    rw [← abs_of_pos hpos]
    exact sq_lt_sq.mp hsq
  have hneg_c : 0 < f.eval (-c) := by
    rw [hfc_val]
    have h1 : (-c) ^ 3 - u * (-c) = 2 * u * c / 3 := by
      calc (-c) ^ 3 - u * (-c) = -c * c ^ 2 + u * c := by ring
        _ = -c * (u / 3) + u * c := by rw [hc_sq]
        _ = 2 * u * c / 3 := by ring
    have hb_ge : -(2 * u * c / 3) < b := (abs_lt.mp h2uc_gt).1
    linarith
  have hpos_c : f.eval c < 0 := by
    rw [hfc_val]
    have h1 : c ^ 3 - u * c = -(2 * u * c / 3) := by
      calc c ^ 3 - u * c = c * c ^ 2 - u * c := by ring
        _ = c * (u / 3) - u * c := by rw [hc_sq]
        _ = -(2 * u * c / 3) := by ring
    have hb_le : b < 2 * u * c / 3 := (abs_lt.mp h2uc_gt).2
    linarith
  let M : ℝ := max (c + 1) (u + |b| + 1)
  have hMc : c < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM1 : 1 ≤ M := le_trans (by linarith [abs_nonneg b]) (le_max_right _ _)
  have hMbig : u + |b| + 1 ≤ M := le_max_right _ _
  have hpos_M : 0 < f.eval M := by
    rw [hfc_val]
    have hMsq : M ^ 2 ≥ M := by nlinarith
    have hM3 : M ^ 3 ≥ M * (u + |b| + 1) := by nlinarith
    have h1 : M * (u + |b| + 1) ≥ u * M + |b| + 1 := by nlinarith [abs_nonneg b]
    have hb_ge : -|b| ≤ b := neg_abs_le b
    linarith
  have hneg_M : f.eval (-M) < 0 := by
    rw [hfc_val]
    have hMsq : M ^ 2 ≥ M := by nlinarith
    have hM3 : M ^ 3 ≥ M * (u + |b| + 1) := by nlinarith
    have h1 : M * (u + |b| + 1) ≥ u * M + |b| + 1 := by nlinarith [abs_nonneg b]
    have hb_le : b ≤ |b| := le_abs_self b
    linarith
  have hcont : Continuous (fun x : ℝ => f.eval x) := f.continuous
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := intermediate_value_Ioo (by linarith : -M ≤ -c)
    hcont.continuousOn ⟨hneg_M, hneg_c⟩
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := intermediate_value_Ioo' (by linarith : -c ≤ c)
    hcont.continuousOn ⟨hpos_c, hneg_c⟩
  obtain ⟨r₃, hr₃_mem, hr₃⟩ := intermediate_value_Ioo (by linarith : c ≤ M)
    hcont.continuousOn ⟨hpos_c, hpos_M⟩
  have h12 : r₁ < r₂ := lt_trans hr₁_mem.2 hr₂_mem.1
  have h23 : r₂ < r₃ := lt_trans hr₂_mem.2 hr₃_mem.1
  have h13 : r₁ < r₃ := lt_trans h12 h23
  -- Factor f = (X - C r₁) * (X - C r₂) * (X - C r₃)
  have hf_monic : f.Monic := by
    have hdeg1 : (C u * X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le u X) (by simp)
    have hdeg2 : (C b : ℝ[X]).natDegree = 0 := Polynomial.natDegree_C b
    have hdeg_lt : (C b - C u * X).natDegree < (X ^ 3 : ℝ[X]).natDegree := by
      have hsub := Polynomial.natDegree_sub_le (C b) (C u * X)
      rw [Polynomial.natDegree_X_pow]
      omega
    have heq : f = X ^ 3 + (C b - C u * X) := by dsimp only [f]; ring
    rw [heq]
    exact (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hdeg_lt)
  have hf_deg : f.natDegree = 3 := by
    have hdeg1 : (C u * X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le u X) (by simp)
    have hdeg2 : (C b : ℝ[X]).natDegree = 0 := Polynomial.natDegree_C b
    have hdeg_lt : (C b - C u * X).natDegree < (X ^ 3 : ℝ[X]).natDegree := by
      have hsub := Polynomial.natDegree_sub_le (C b) (C u * X)
      rw [Polynomial.natDegree_X_pow]
      omega
    have heq : f = X ^ 3 + (C b - C u * X) := by dsimp only [f]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hdvd1 : X - C r₁ ∣ f := Polynomial.dvd_iff_isRoot.mpr hr₁
  obtain ⟨g₁, hg₁⟩ := hdvd1
  have hg₁_r2 : g₁.eval r₂ = 0 := by
    have h0 := congrArg (Polynomial.eval r₂) hg₁
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hr₂] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr (ne_of_gt h12))
  obtain ⟨g₂, hg₂⟩ := Polynomial.dvd_iff_isRoot.mpr hg₁_r2
  have hg₂_r3 : g₂.eval r₃ = 0 := by
    have h0 := congrArg (Polynomial.eval r₃) (hg₁.trans (by rw [hg₂]))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hr₃] at h0
    have hne1 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h13)
    have hne2 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h23)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hne1)).resolve_left hne2
  obtain ⟨g₃, hg₃⟩ := Polynomial.dvd_iff_isRoot.mpr hg₂_r3
  have hf_prod : f = (X - C r₁) * (X - C r₂) * (X - C r₃) * g₃ := by
    rw [hg₁, hg₂, hg₃]; ring
  have hg₃_ne : g₃ ≠ 0 := fun h0 => hf_monic.ne_zero (by rw [hf_prod, h0, mul_zero])
  have hp3_monic : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul (Polynomial.monic_X_sub_C r₃)
  have hp3_deg : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
        (Polynomial.X_sub_C_ne_zero r₂)) (Polynomial.X_sub_C_ne_zero r₃),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hg₃_deg : g₃.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hf_prod
    rw [hf_deg, Polynomial.natDegree_mul hp3_monic.ne_zero hg₃_ne, hp3_deg] at h1
    omega
  have hg₃_one : g₃ = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hf_prod
    rw [hf_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp3_monic.leadingCoeff, one_mul] at hlc
    have h0 : g₃.coeff 0 = 1 := by
      rw [← hg₃_deg]
      exact hlc.symm
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg₃_deg, h0, map_one]
  rw [hg₃_one, mul_one] at hf_prod
  have hsum : r₁ + r₂ + r₃ = 0 := by
    have hc2 := congrArg (fun p : ℝ[X] => p.coeff 2) hf_prod
    have hlhs : f.coeff 2 = 0 := by
      dsimp only [f]
      simp [Polynomial.coeff_X_pow]
    have hrhs : ((X - C r₁) * (X - C r₂) * (X - C r₃)).coeff 2 = -(r₁ + r₂ + r₃) := by
      have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
          X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X +
          C (-(r₁ * r₂ * r₃)) := by
        simp only [map_neg, map_add, map_mul]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    linarith
  exact ⟨r₁, r₂, r₃, hsum, hf_prod⟩

/-- Pure algebraic Stam identity for centered cubics. -/
private lemma stam_cubic_ineq {u₁ c₁ u₂ c₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    (4 * u₁ ^ 3 - 27 * c₁ ^ 2) / (18 * u₁ ^ 2) +
    (4 * u₂ ^ 3 - 27 * c₂ ^ 2) / (18 * u₂ ^ 2) ≤
    (4 * (u₁ + u₂) ^ 3 - 27 * (c₁ + c₂) ^ 2) / (18 * (u₁ + u₂) ^ 2) := by
  have hu12 : 0 < u₁ + u₂ := add_pos hu₁ hu₂
  have hid :
      (4 * (u₁ + u₂) ^ 3 - 27 * (c₁ + c₂) ^ 2) / (18 * (u₁ + u₂) ^ 2) -
      ((4 * u₁ ^ 3 - 27 * c₁ ^ 2) / (18 * u₁ ^ 2) +
       (4 * u₂ ^ 3 - 27 * c₂ ^ 2) / (18 * u₂ ^ 2)) =
      3 * ((c₁ * u₂ ^ 2 - c₂ * u₁ ^ 2) ^ 2 +
        2 * u₁ * u₂ * (c₁ ^ 2 * u₂ ^ 2 + c₂ ^ 2 * u₁ ^ 2)) /
        (2 * u₁ ^ 2 * u₂ ^ 2 * (u₁ + u₂) ^ 2) := by
    field_simp [hu₁.ne', hu₂.ne', hu12.ne']
    ring
  have hnn : 0 ≤ 3 * ((c₁ * u₂ ^ 2 - c₂ * u₁ ^ 2) ^ 2 +
      2 * u₁ * u₂ * (c₁ ^ 2 * u₂ ^ 2 + c₂ ^ 2 * u₁ ^ 2)) /
      (2 * u₁ ^ 2 * u₂ ^ 2 * (u₁ + u₂) ^ 2) := by positivity
  linarith

end Helpers

/-- Verbatim statement of `Arxiv.«2602.05192».four_2` from
`FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`. -/
theorem four_2 : ∀ (p q : ℝ[X]), FourProp p q 2 := by
  intro p q hp_deg hp_rc hq_deg hq_rc hp_monic hq_monic
  have hp_nd : p.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hp_deg
  have hq_nd : q.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hq_deg
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hp_rc
  obtain ⟨c, d, hcd⟩ := Multiset.card_eq_two.mp hq_rc
  have hp_fac : p = (X - C a) * (X - C b) := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic
      (by omega : p.roots.card = p.natDegree)
    rw [hab] at h1
    simpa [mul_comm] using h1.symm
  have hq_fac : q = (X - C c) * (X - C d) := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_monic
      (by omega : q.roots.card = q.natDegree)
    rw [hcd] at h1
    simpa [mul_comm] using h1.symm
  -- Factor p (⊞_2) q explicitly
  let m : ℝ := (a + b + c + d) / 2
  let δ : ℝ := Real.sqrt (((a - b) ^ 2 + (c - d) ^ 2) / 4)
  have hδ_sq : δ ^ 2 = ((a - b) ^ 2 + (c - d) ^ 2) / 4 :=
    Real.sq_sqrt (by positivity)
  have hr_fac : p (⊞_2) q = (X - C (m + δ)) * (X - C (m - δ)) := by
    have hexp : ∀ u v : ℝ, (X - C u) * (X - C v) = X ^ 2 + C (-(u + v)) * X + C (u * v) := by
      intro u v; simp only [map_neg, map_add, map_mul]; ring
    have hq_c : ∀ u v : ℝ,
        ((X - C u) * (X - C v)).coeff 2 = 1 ∧
        ((X - C u) * (X - C v)).coeff 1 = -(u + v) ∧
        ((X - C u) * (X - C v)).coeff 0 = u * v := by
      intro u v
      refine ⟨?_, ?_, ?_⟩ <;> (rw [hexp]; simp)
    rw [boxplus2_eq, hp_fac, hq_fac, (hq_c a b).1, (hq_c a b).2.1, (hq_c a b).2.2,
      (hq_c c d).1, (hq_c c d).2.1, (hq_c c d).2.2, hexp (m + δ) (m - δ)]
    have h1 : 1 * -(c + d) + -(a + b) * 1 = -((m + δ) + (m - δ)) := by dsimp only [m]; ring
    have h2 : 1 * (c * d) + 1 / 2 * -(a + b) * -(c + d) + a * b * 1 = (m + δ) * (m - δ) := by
      have : (m + δ) * (m - δ) = m ^ 2 - δ ^ 2 := by ring
      rw [this, hδ_sq]
      dsimp only [m]
      ring
    rw [h1, h2]
    simp
  rw [hr_fac, hp_fac, hq_fac, inv_Phi_quad, inv_Phi_quad, inv_Phi_quad,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hdiff : ((m + δ) - (m - δ)) ^ 2 / 2 = (a - b) ^ 2 / 2 + (c - d) ^ 2 / 2 := by
    have : ((m + δ) - (m - δ)) ^ 2 / 2 = 2 * δ ^ 2 := by ring
    rw [this, hδ_sq]
    ring
  rw [hdiff]

/-- Verbatim statement of `Arxiv.«2602.05192».four_3` from
`FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`. -/
theorem four_3 : ∀ (p q : ℝ[X]), FourProp p q 3 := by
  intro p q hp_deg hp_rc hq_deg hq_rc hp_monic hq_monic
  have hp_nd : p.natDegree = 3 := Polynomial.natDegree_eq_of_degree_eq_some hp_deg
  have hq_nd : q.natDegree = 3 := Polynomial.natDegree_eq_of_degree_eq_some hq_deg
  obtain ⟨a₁, a₂, a₃, ha⟩ := Multiset.card_eq_three.mp hp_rc
  obtain ⟨b₁, b₂, b₃, hb⟩ := Multiset.card_eq_three.mp hq_rc
  have hp_fac : p = (X - C a₁) * (X - C a₂) * (X - C a₃) := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic
      (by omega : p.roots.card = p.natDegree)
    rw [ha] at h1
    simpa [mul_assoc] using h1.symm
  have hq_fac : q = (X - C b₁) * (X - C b₂) * (X - C b₃) := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_monic
      (by omega : q.roots.card = q.natDegree)
    rw [hb] at h1
    simpa [mul_assoc] using h1.symm
  -- Shift p and q to centered cubics p₀ and q₀
  let s : ℝ := (a₁ + a₂ + a₃) / 3
  let t : ℝ := (b₁ + b₂ + b₃) / 3
  let p₀ : ℝ[X] := p.comp (X + C s)
  let q₀ : ℝ[X] := q.comp (X + C t)
  have hp₀_fac : p₀ = (X - C (a₁ - s)) * (X - C (a₂ - s)) * (X - C (a₃ - s)) := by
    dsimp only [p₀]
    rw [hp_fac]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_sub]
    ring
  have hq₀_fac : q₀ = (X - C (b₁ - t)) * (X - C (b₂ - t)) * (X - C (b₃ - t)) := by
    dsimp only [q₀]
    rw [hq_fac]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_sub]
    ring
  have hsum_p : (a₁ - s) + (a₂ - s) + (a₃ - s) = 0 := by dsimp only [s]; ring
  have hsum_q : (b₁ - t) + (b₂ - t) + (b₃ - t) = 0 := by dsimp only [t]; ring
  obtain ⟨hp₀_eq, hu₁_nn, hΔ₁_nn, hu₁_0, hΦp₀⟩ :=
    inv_Phi_centered_cubic (a₁ - s) (a₂ - s) (a₃ - s) hsum_p
  obtain ⟨hq₀_eq, hu₂_nn, hΔ₂_nn, hu₂_0, hΦq₀⟩ :=
    inv_Phi_centered_cubic (b₁ - t) (b₂ - t) (b₃ - t) hsum_q
  set u₁ := -((a₁ - s) * (a₂ - s) + (a₂ - s) * (a₃ - s) + (a₃ - s) * (a₁ - s))
  set c₁ := -((a₁ - s) * (a₂ - s) * (a₃ - s))
  set u₂ := -((b₁ - t) * (b₂ - t) + (b₂ - t) * (b₃ - t) + (b₃ - t) * (b₁ - t))
  set c₂ := -((b₁ - t) * (b₂ - t) * (b₃ - t))
  rw [← hp₀_fac] at hp₀_eq
  rw [← hq₀_fac] at hq₀_eq
  -- Compute p₀ (⊞_3) q₀ = X^3 - C (u₁ + u₂) * X + C (c₁ + c₂)
  have hr₀_eq : p₀ (⊞_3) q₀ = X ^ 3 - C (u₁ + u₂) * X + C (c₁ + c₂) := by
    rw [boxplus3_eq, hp₀_eq, hq₀_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    ring
  -- Reduce to centered polynomials via translation invariance of Φ and ⊞_3
  have hr_ne : p (⊞_3) q ≠ 0 := by
    intro h0
    have hshift := boxplus3_comp_X_add_C p q (by omega) (by omega) s t
    rw [h0, Polynomial.zero_comp] at hshift
    have hc3 := congrArg (fun f : ℝ[X] => f.coeff 3) (hr₀_eq.symm.trans hshift)
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_zero] at hc3
    norm_num at hc3
  have hΦ_eq_p : Φ p = Φ p₀ := (Phi_comp_X_add_C hp_monic.ne_zero s).symm
  have hΦ_eq_q : Φ q = Φ q₀ := (Phi_comp_X_add_C hq_monic.ne_zero t).symm
  have hΦ_eq_r : Φ (p (⊞_3) q) = Φ (p₀ (⊞_3) q₀) := by
    rw [← Phi_comp_X_add_C hr_ne (s + t), ← boxplus3_comp_X_add_C p q (by omega) (by omega) s t]
  rw [hΦ_eq_p, hΦ_eq_q, hΦ_eq_r]
  -- Case split on whether u₁ = 0 or u₂ = 0
  rcases eq_or_lt_of_le hu₁_nn with hu₁_eq0 | hu₁_pos
  · have hu1 : u₁ = 0 := hu₁_eq0.symm
    have hc1 : c₁ = 0 := hu₁_0 hu1
    have hp₀_x3 : p₀ = X ^ 3 := by rw [hp₀_eq, hu1, hc1]; simp
    have hΦp0 : 1 / Φ p₀ = 0 := by
      have hnot : ¬ p₀.roots.Nodup := by
        rw [hp₀_x3, Polynomial.roots_X_pow]
        intro hnd
        have hle := Multiset.nodup_iff_count_le_one.mp hnd 0
        simp at hle
      simp [Φ, hnot]
    have hr₀_q₀ : p₀ (⊞_3) q₀ = q₀ := by rw [hr₀_eq, hq₀_eq, hu1, hc1]; simp
    rw [hΦp0, zero_add, hr₀_q₀]
  · rcases eq_or_lt_of_le hu₂_nn with hu₂_eq0 | hu₂_pos
    · have hu2 : u₂ = 0 := hu₂_eq0.symm
      have hc2 : c₂ = 0 := hu₂_0 hu2
      have hq₀_x3 : q₀ = X ^ 3 := by rw [hq₀_eq, hu2, hc2]; simp
      have hΦq0 : 1 / Φ q₀ = 0 := by
        have hnot : ¬ q₀.roots.Nodup := by
          rw [hq₀_x3, Polynomial.roots_X_pow]
          intro hnd
          have hle := Multiset.nodup_iff_count_le_one.mp hnd 0
          simp at hle
        simp [Φ, hnot]
      have hr₀_p₀ : p₀ (⊞_3) q₀ = p₀ := by rw [hr₀_eq, hp₀_eq, hu2, hc2]; simp
      rw [hΦq0, add_zero, hr₀_p₀]
    · -- Both u₁ > 0 and u₂ > 0
      rw [← hp₀_fac] at hΦp₀
      rw [← hq₀_fac] at hΦq₀
      rw [hΦp₀ hu₁_pos, hΦq₀ hu₂_pos]
      have hu12_pos : 0 < u₁ + u₂ := add_pos hu₁_pos hu₂_pos
      have hstam_le := stam_cubic_ineq (c₁ := c₁) (c₂ := c₂) hu₁_pos hu₂_pos
      -- If both Δ₁ = 0 and Δ₂ = 0, LHS is 0 ≤ RHS trivially
      by_cases hboth0 : 4 * u₁ ^ 3 - 27 * c₁ ^ 2 = 0 ∧ 4 * u₂ ^ 3 - 27 * c₂ ^ 2 = 0
      · simp [hboth0.1, hboth0.2]
      · -- Otherwise at least one discriminant is strictly positive, so Δ(r₀) > 0!
        have hsum_pos : 0 < (4 * u₁ ^ 3 - 27 * c₁ ^ 2) / (18 * u₁ ^ 2) +
            (4 * u₂ ^ 3 - 27 * c₂ ^ 2) / (18 * u₂ ^ 2) := by
          rcases eq_or_lt_of_le hΔ₁_nn with h1 | h1
          · have h2 : 0 < 4 * u₂ ^ 3 - 27 * c₂ ^ 2 := by
              rcases eq_or_lt_of_le hΔ₂_nn with h2' | h2'
              · exact absurd ⟨h1.symm, h2'.symm⟩ hboth0
              · exact h2'
            have : 0 < (4 * u₂ ^ 3 - 27 * c₂ ^ 2) / (18 * u₂ ^ 2) := by positivity
            rw [← h1, zero_div]; linarith
          · have : 0 < (4 * u₁ ^ 3 - 27 * c₁ ^ 2) / (18 * u₁ ^ 2) := by positivity
            have : 0 ≤ (4 * u₂ ^ 3 - 27 * c₂ ^ 2) / (18 * u₂ ^ 2) := by positivity
            linarith
        have hΔr_pos : 0 < 4 * (u₁ + u₂) ^ 3 - 27 * (c₁ + c₂) ^ 2 := by
          have hfrac_pos : 0 < (4 * (u₁ + u₂) ^ 3 - 27 * (c₁ + c₂) ^ 2) / (18 * (u₁ + u₂) ^ 2) := by
            linarith
          have hden_pos : 0 < 18 * (u₁ + u₂) ^ 2 := by positivity
          exact (div_pos_iff_of_pos_right hden_pos).mp hfrac_pos
        -- By centered_cubic_splits, r₀ splits into 3 distinct real roots!
        obtain ⟨r₁, r₂, r₃, hr_sum, hr_split⟩ := centered_cubic_splits hu12_pos hΔr_pos
        obtain ⟨hr_eq', -, -, -, hΦr₀⟩ := inv_Phi_centered_cubic r₁ r₂ r₃ hr_sum
        -- Match coefficients of X^3 - C(u₁+u₂)*X + C(c₁+c₂) = X^3 - C u_r * X + C c_r
        have hcoeff_eq : X ^ 3 - C (u₁ + u₂) * X + C (c₁ + c₂) =
            X ^ 3 - C (-(r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-(r₁ * r₂ * r₃)) :=
          hr_split.trans hr_eq'
        have hu_match : -(r₁ * r₂ + r₂ * r₃ + r₃ * r₁) = u₁ + u₂ := by
          have h1 := congrArg (fun f : ℝ[X] => f.coeff 1) hcoeff_eq
          simp at h1
          linarith
        have hc_match : -(r₁ * r₂ * r₃) = c₁ + c₂ := by
          have h0 := congrArg (fun f : ℝ[X] => f.coeff 0) hcoeff_eq
          simp at h0
          linarith
        have hΦr_val : 1 / Φ (p₀ (⊞_3) q₀) =
            ENNReal.ofReal ((4 * (u₁ + u₂) ^ 3 - 27 * (c₁ + c₂) ^ 2) / (18 * (u₁ + u₂) ^ 2)) := by
          rw [hr₀_eq, hr_split, hΦr₀ (by rwa [hu_match]), hu_match, hc_match]
        rw [hΦr_val, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end Arxiv.«2602.05192»

#print axioms Arxiv.«2602.05192».four_2
#print axioms Arxiv.«2602.05192».four_3
