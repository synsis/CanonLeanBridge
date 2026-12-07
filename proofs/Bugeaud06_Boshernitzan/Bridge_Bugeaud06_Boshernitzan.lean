import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Boshernitzan's Theorem (1994): Zero Hausdorff Dimension of Non-Dense Dilations of Sublacunary Sequences

This file proves `Bugeaud06.boshernitzan` from
`FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean`:
for every unbounded positive sequence `r : ℕ → ℝ` with `r (n + 1) / r n → 1`,
`dimH {ξ : ℝ | ¬ Dense (Set.range fun n => (↑(ξ * r n) : AddCircle (1 : ℝ)))} = 0`.

## Proof Architecture (Pure Mathlib `v4.36.0`)
1. **Countable reduction**: a sequence in `AddCircle 1` fails to be dense iff it misses some open
   rational ball `Metric.ball (q : AddCircle 1) (1 / (k + 4))`. By `dimH_iUnion`, it suffices to show
   `dimH F = 0` for each `F = {ξ ∈ [-M, M] | ∀ n, ε ≤ ‖toCircle (ξ * r n - c)‖}` with `0 < ε ≤ 1/4`.
2. **Sublacunary approximation**: `r (n + 1) / r n → 1` and `¬ BddAbove (Set.range r)` imply that
   for any `γ > 0`, there is `R₀ > 0` such that every `x ≥ R₀` admits `n` with `x ≤ r n ≤ (1 + γ) * x`.
3. **Fejér kernel + discrete Parseval covering lemma**: fix `d = ⌈8 / ε²⌉₊ + 1` and any `L ≥ 1`,
   set `P = 2 * d * L` and `γ = ε / (4 * L)`. For any interval `I = [ξ₀, ξ₀ + Δ]` with `Δ ≤ 1 / R₀`,
   partition `I` into `P` subintervals `I_a` (`a < P`). For every `a` with `I_a ∩ F ≠ ∅` and every
   `j ∈ {1, ..., L}`, `θ_j + j * a / P - c` stays at distance `≥ ε / 2` from `0` in `AddCircle 1`.
   Applying the Fejér kernel `K_d(x) = (1/d) * ‖∑_{k < d} e(k x)‖² ≤ 1/8` together with Cauchy–Schwarz
   and exact discrete Parseval on `Fin P` yields `#A ≤ 11 * d^3` (independent of `L`).
4. **Iterated Cantor covering**: for any target dimension `s > 0`, choose `L` so that
   `11 * d^3 ≤ (2 * d * L)^s`. Iterating the `P`-fold subdivision gives finite covers of `F` of mesh
   `Δ₀ / P^t → 0` and `s`-dimensional covering sum `≤ N₀ * Δ₀^s < ∞`, whence `μH[s] F ≠ ∞` by
   `MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum` and `dimH F ≤ s` by
   `dimH_le_of_hausdorffMeasure_ne_top`.
-/

namespace Bugeaud06

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal Real

private abbrev toCircle (x : ℝ) : AddCircle (1 : ℝ) := (x : AddCircle (1 : ℝ))

section FourierHelpers

/-- Complex character `e(x) = exp (2π i x)`. -/
private noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma eChar_zero : eChar 0 = 1 := by simp [eChar]

private lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  simp only [eChar, Complex.ofReal_neg, mul_neg]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  simp only [eChar]
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  simp only [eChar]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma eChar_nat_mul (k : ℕ) (x : ℝ) : eChar ((k : ℝ) * x) = (eChar x) ^ k := by
  induction k with
  | zero => simp [eChar_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, eChar_add, ih, pow_succ]

private lemma norm_toCircle_le_abs (y : ℝ) : ‖toCircle y‖ ≤ |y| := by
  have h : ‖(y : AddCircle (1 : ℝ))‖ ≤ ‖y‖ := QuotientAddGroup.norm_mk_le_norm
  simpa [toCircle, Real.norm_eq_abs] using h

private lemma norm_one_sub_eChar_ge (x : ℝ) :
    4 * ‖toCircle x‖ ≤ ‖(1 : ℂ) - eChar x‖ := by
  set k : ℤ := round x
  set u : ℝ := x - (k : ℝ)
  have hu_norm : ‖toCircle x‖ = |u| := by
    simpa [toCircle, u, k] using (UnitAddCircle.norm_eq (x := x))
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round x
  have heq : eChar x = eChar u := by
    have hx : x = u + (k : ℝ) := by simp [u]
    rw [hx, eChar_add, eChar_int, mul_one]
  rw [hu_norm, heq]
  have hnorm_sq : ‖(1 : ℂ) - eChar u‖ ^ 2 = (2 * Real.sin (Real.pi * |u|)) ^ 2 := by
    have hre : (eChar u).re = Real.cos (2 * Real.pi * u) := by
      simp only [eChar]
      have : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    have him : (eChar u).im = Real.sin (2 * Real.pi * u) := by
      simp only [eChar]
      have : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him, zero_sub]
    have htrig : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
      rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.cos_two_mul', Real.cos_sq']
      ring
    have hsin_sq : Real.sin (Real.pi * u) ^ 2 = Real.sin (Real.pi * |u|) ^ 2 := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
      · rw [abs_of_neg hu0, mul_neg, Real.sin_neg, neg_sq]
    have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    nlinarith [htrig, hsin_sq, hpyth]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos, mul_le_mul_of_nonneg_left hu_le Real.pi_pos.le])
  have hjordan : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    have hle_half : Real.pi * |u| ≤ Real.pi / 2 := by
      linarith [mul_le_mul_of_nonneg_left hu_le Real.pi_pos.le]
    have h1 := Real.mul_le_sin (by positivity) hle_half
    have h2 : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hnorm_eq : ‖(1 : ℂ) - eChar u‖ = 2 * Real.sin (Real.pi * |u|) := by
    nlinarith [norm_nonneg ((1 : ℂ) - eChar u), hsin_nonneg, hnorm_sq]
  linarith

/-- Fejér kernel identity: `(1 / d) * ‖∑_{k < d} e(k x)‖² = 1 + 2 * ∑_{m=1}^{d-1} (1 - m/d) Re(e(m x))`. -/
private lemma fejer_norm_sq_eq (d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    (1 / (d : ℝ)) * ‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2 =
      1 + 2 * ∑ m ∈ Finset.Ico 1 d, (1 - (m : ℝ) / (d : ℝ)) * (eChar ((m : ℝ) * x)).re := by
  have hnorm : (‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2 : ℝ) =
      (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, eChar (((k : ℤ) - (l : ℤ) : ℝ) * x)).re := by
    have hmul : ((Complex.normSq (∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)) : ℝ) : ℂ) =
        (∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)) *
          star (∑ l ∈ Finset.range d, eChar ((l : ℝ) * x)) :=
      (Complex.mul_conj _).symm
    have h1 : (‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2 : ℝ) =
        ((∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)) *
          star (∑ l ∈ Finset.range d, eChar ((l : ℝ) * x))).re := by
      rw [← hmul, Complex.ofReal_re, Complex.sq_norm]
    rw [h1, star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← eChar_neg, ← eChar_add]
    congr 1; push_cast; ring
  have hre_split :
      (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, eChar (((k : ℤ) - (l : ℤ) : ℝ) * x)).re =
      (d : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re := by
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hdiag : ∀ k ∈ Finset.range d,
        ∑ l ∈ Finset.range d, (eChar (((k : ℤ) - (l : ℤ) : ℝ) * x)).re =
        1 + (∑ l ∈ Finset.range k, (eChar (((k - l : ℕ) : ℝ) * x)).re) +
          (∑ l ∈ Finset.Ico (k + 1) d, (eChar (((l - k : ℕ) : ℝ) * x)).re) := by
      intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      have hpart : Finset.range d = Finset.range k ∪ ({k} ∪ Finset.Ico (k + 1) d) := by
        ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
      · have h0 : (eChar (((k : ℤ) - (k : ℤ) : ℝ) * x)).re = 1 := by simp [eChar_zero]
        have hlt : ∑ l ∈ Finset.range k, (eChar (((k : ℤ) - (l : ℤ) : ℝ) * x)).re =
            ∑ l ∈ Finset.range k, (eChar (((k - l : ℕ) : ℝ) * x)).re := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlk : l < k := Finset.mem_range.mp hl
          congr 2; rw [Nat.cast_sub hlk.le]; push_cast; ring
        have hgt : ∑ l ∈ Finset.Ico (k + 1) d, (eChar (((k : ℤ) - (l : ℤ) : ℝ) * x)).re =
            ∑ l ∈ Finset.Ico (k + 1) d, (eChar (((l - k : ℕ) : ℝ) * x)).re := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hkl : k < l := by have := (Finset.mem_Ico.mp hl).1; omega
          have hneg : (((k : ℤ) - (l : ℤ) : ℝ) * x) = -(((l - k : ℕ) : ℝ) * x) := by
            rw [Nat.cast_sub hkl.le]; push_cast; ring
          rw [hneg, eChar_neg, Complex.star_def, Complex.conj_re]
        rw [h0, hlt, hgt]; ring
      · rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_union_right]
        refine ⟨by rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega, ?_⟩
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_range, Finset.mem_Ico] at ha1 ha2; omega
    have hsum1 : ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range k, (eChar (((k - l : ℕ) : ℝ) * x)).re =
        ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re := by
      have hbij : ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range k, (eChar (((k - l : ℕ) : ℝ) * x)).re =
          ∑ m ∈ Finset.Ico 1 d, ∑ _l ∈ Finset.range (d - m), (eChar ((m : ℝ) * x)).re := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨k, l⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          omega
        · intro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ h
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨h1, rfl⟩
          have hk1 : k₁ = k₂ := by omega
          subst hk1; rfl
        · intro ⟨m, l⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
          refine ⟨⟨m + l, l⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp
        · intro ⟨k, l⟩ _; rfl
      rw [hbij]
      refine Finset.sum_congr rfl fun m _ => by simp
    have hsum2 : ∑ k ∈ Finset.range d, ∑ l ∈ Finset.Ico (k + 1) d, (eChar (((l - k : ℕ) : ℝ) * x)).re =
        ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re := by
      have hbij : ∑ k ∈ Finset.range d, ∑ l ∈ Finset.Ico (k + 1) d, (eChar (((l - k : ℕ) : ℝ) * x)).re =
          ∑ m ∈ Finset.Ico 1 d, ∑ _k ∈ Finset.range (d - m), (eChar ((m : ℝ) * x)).re := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨k, l⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          omega
        · intro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ h
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp₁ hp₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨h1, rfl⟩
          have hl1 : l₁ = l₂ := by omega
          subst hl1; rfl
        · intro ⟨m, k⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
          refine ⟨⟨k, k + m⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
          · simp
        · intro ⟨k, l⟩ _; rfl
      rw [hbij]
      refine Finset.sum_congr rfl fun m _ => by simp
    calc
      ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, (eChar (((k : ℤ) - (l : ℤ) : ℝ) * x)).re
          = ∑ k ∈ Finset.range d, (1 + (∑ l ∈ Finset.range k, (eChar (((k - l : ℕ) : ℝ) * x)).re) +
              (∑ l ∈ Finset.Ico (k + 1) d, (eChar (((l - k : ℕ) : ℝ) * x)).re)) :=
            Finset.sum_congr rfl hdiag
      _ = (∑ _k ∈ Finset.range d, (1 : ℝ)) +
          (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range k, (eChar (((k - l : ℕ) : ℝ) * x)).re) +
          (∑ k ∈ Finset.range d, ∑ l ∈ Finset.Ico (k + 1) d, (eChar (((l - k : ℕ) : ℝ) * x)).re) := by
            simp only [Finset.sum_add_distrib]
      _ = (d : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re := by
            rw [hsum1, hsum2]; simp; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [hnorm, hre_split]
  have hterm_eq :
      (1 / (d : ℝ)) * ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re =
      ∑ m ∈ Finset.Ico 1 d, (1 - (m : ℝ) / (d : ℝ)) * (eChar ((m : ℝ) * x)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m ≤ d := (Finset.mem_Ico.mp hm).2.le
    rw [Nat.cast_sub hmd]
    field_simp [hd_pos.ne']
  calc
    (1 / (d : ℝ)) * ((d : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re)
        = (1 / (d : ℝ)) * (d : ℝ) +
          2 * ((1 / (d : ℝ)) * ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * (eChar ((m : ℝ) * x)).re) := by ring
    _ = 1 + 2 * ∑ m ∈ Finset.Ico 1 d, (1 - (m : ℝ) / (d : ℝ)) * (eChar ((m : ℝ) * x)).re := by
          rw [one_div_mul_cancel hd_pos.ne', hterm_eq]

/-- Upper bound on the Fejér kernel away from `0` in `AddCircle 1`. -/
private lemma fejer_norm_sq_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : δ ≤ ‖toCircle x‖) :
    (1 / (d : ℝ)) * ‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2 ≤
      1 / (4 * (d : ℝ) * δ ^ 2) := by
  have h1sub : 4 * δ ≤ ‖(1 : ℂ) - eChar x‖ :=
    (mul_le_mul_of_nonneg_left hx (by norm_num)).trans (norm_one_sub_eChar_ge x)
  have hne : eChar x ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h1sub
    linarith
  have hgeom : ∑ k ∈ Finset.range d, eChar ((k : ℝ) * x) =
      ((1 : ℂ) - (eChar x) ^ d) / ((1 : ℂ) - eChar x) := by
    simp_rw [eChar_nat_mul]
    rw [geom_sum_eq hne]
    have hne' : (1 : ℂ) - eChar x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hne'' : eChar x - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hne', hne'']
    ring
  have hnum : ‖(1 : ℂ) - (eChar x) ^ d‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - (eChar x) ^ d‖ ≤ ‖(1 : ℂ)‖ + ‖(eChar x) ^ d‖ := norm_sub_le _ _
      _ = 1 + ‖eChar x‖ ^ d := by rw [norm_one, norm_pow]
      _ = 2 := by rw [norm_eChar, one_pow]; norm_num
  have hsum_le : ‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ≤ 1 / (2 * δ) := by
    rw [hgeom, norm_div]
    calc
      ‖(1 : ℂ) - (eChar x) ^ d‖ / ‖(1 : ℂ) - eChar x‖
          ≤ 2 / (4 * δ) := div_le_div₀ (by norm_num) hnum (by positivity) h1sub
      _ = 1 / (2 * δ) := by field_simp; ring
  have hsq : ‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2 ≤ 1 / (4 * δ ^ 2) := by
    calc
      ‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2
          ≤ (1 / (2 * δ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ = 1 / (4 * δ ^ 2) := by ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc
    (1 / (d : ℝ)) * ‖∑ k ∈ Finset.range d, eChar ((k : ℝ) * x)‖ ^ 2
        ≤ (1 / (d : ℝ)) * (1 / (4 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (d : ℝ) * δ ^ 2) := by ring

/-- Exact discrete Parseval identity on `Fin P`. -/
private lemma discrete_parseval (P : ℕ) (hP : 1 ≤ P) (A : Finset (Fin P)) :
    ∑ n ∈ Finset.range P, ‖∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))‖ ^ 2 =
      (P : ℝ) * (A.card : ℝ) := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hterm : ∀ n ∈ Finset.range P,
      ‖∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))‖ ^ 2 =
      (∑ a ∈ A, ∑ b ∈ A, eChar (((n : ℝ) * ((a.val : ℤ) - (b.val : ℤ) : ℝ)) / (P : ℝ))).re := by
    intro n _
    have hmul : ((Complex.normSq (∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))) : ℝ) : ℂ) =
        (∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))) *
          star (∑ b ∈ A, eChar (((n : ℝ) * (b.val : ℝ)) / (P : ℝ))) := (Complex.mul_conj _).symm
    have h1 : ‖∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))‖ ^ 2 =
        ((∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))) *
          star (∑ b ∈ A, eChar (((n : ℝ) * (b.val : ℝ)) / (P : ℝ)))).re := by
      rw [← hmul, Complex.ofReal_re, Complex.sq_norm]
    rw [h1, star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← eChar_neg, ← eChar_add]
    congr 1; push_cast; ring
  have horth : ∀ a b : Fin P,
      ∑ n ∈ Finset.range P, eChar (((n : ℝ) * ((a.val : ℤ) - (b.val : ℤ) : ℝ)) / (P : ℝ)) =
        if a = b then (P : ℂ) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [eChar_zero]
    · simp only [hab, ↓reduceIte]
      set z : ℂ := eChar (((a.val : ℤ) - (b.val : ℤ) : ℝ) / (P : ℝ))
      have hz_ne : z ≠ 1 := by
        intro h1
        have hnorm0 : ‖(1 : ℂ) - z‖ = 0 := by rw [h1, sub_self, norm_zero]
        have hge := norm_one_sub_eChar_ge (((a.val : ℤ) - (b.val : ℤ) : ℝ) / (P : ℝ))
        have hzero : ‖toCircle (((a.val : ℤ) - (b.val : ℤ) : ℝ) / (P : ℝ))‖ = 0 :=
          le_antisymm (by linarith) (norm_nonneg _)
        rw [UnitAddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at hzero
        set q : ℤ := round (((a.val : ℤ) - (b.val : ℤ) : ℝ) / (P : ℝ))
        have hmul : ((a.val : ℤ) - (b.val : ℤ) : ℝ) = (q : ℝ) * (P : ℝ) :=
          (div_eq_iff hPpos.ne').mp hzero
        have hint : (a.val : ℤ) - (b.val : ℤ) = q * (P : ℤ) := by exact_mod_cast hmul
        have ha : a.val < P := a.isLt
        have hb : b.val < P := b.isLt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, zero_mul] at hint
        exact hab (Fin.ext (by omega))
      have hzP : z ^ P = 1 := by
        simp only [z, ← eChar_nat_mul]
        have : (P : ℝ) * (((a.val : ℤ) - (b.val : ℤ) : ℝ) / (P : ℝ)) =
            (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp [hPpos.ne']
        rw [this, eChar_int]
      have hrewrite :
          ∑ n ∈ Finset.range P, eChar (((n : ℝ) * ((a.val : ℤ) - (b.val : ℤ) : ℝ)) / (P : ℝ)) =
          ∑ n ∈ Finset.range P, z ^ n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [z, ← eChar_nat_mul]
        congr 1; ring
      rw [hrewrite, geom_sum_eq hz_ne, hzP, sub_self, zero_div]
  calc
    ∑ n ∈ Finset.range P, ‖∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))‖ ^ 2
        = ∑ n ∈ Finset.range P,
            (∑ a ∈ A, ∑ b ∈ A, eChar (((n : ℝ) * ((a.val : ℤ) - (b.val : ℤ) : ℝ)) / (P : ℝ))).re :=
          Finset.sum_congr rfl hterm
    _ = (∑ n ∈ Finset.range P, ∑ a ∈ A, ∑ b ∈ A,
            eChar (((n : ℝ) * ((a.val : ℤ) - (b.val : ℤ) : ℝ)) / (P : ℝ))).re := by
          rw [Complex.re_sum]
    _ = (∑ a ∈ A, ∑ b ∈ A, ∑ n ∈ Finset.range P,
            eChar (((n : ℝ) * ((a.val : ℤ) - (b.val : ℤ) : ℝ)) / (P : ℝ))).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = (∑ a ∈ A, ∑ b ∈ A, if a = b then (P : ℂ) else 0).re := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => horth a b
    _ = (P : ℝ) * (A.card : ℝ) := by
          simp [mul_comm]

/-- Key combinatorial-Fourier bound: if `A ⊆ Fin P` (`P = 2 * d * L`) has the property that for
every `j ∈ Icc 1 L` there is a shift `φ j` with `δ ≤ ‖toCircle (φ j + j * a / P)‖` for all
`a ∈ A`, and `4 * d * δ² ≥ 8`, then `A.card ≤ 11 * d^3`. -/
private lemma card_avoiding_finset_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (hd_big : 8 ≤ 4 * (d : ℝ) * δ ^ 2)
    (A : Finset (Fin (2 * d * L))) (φ : ℕ → ℝ)
    (havoid : ∀ j ∈ Finset.Icc 1 L, ∀ a ∈ A,
      δ ≤ ‖toCircle (φ j + (j : ℝ) * (a.val : ℝ) / ((2 * d * L : ℕ) : ℝ))‖) :
    A.card ≤ 11 * d ^ 3 := by
  let P : ℕ := 2 * d * L
  have hP1 : 1 ≤ P := by
    have : 1 ≤ 2 * d * L := by nlinarith
    exact this
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hstep_j : ∀ j ∈ Finset.Icc 1 L,
      (7 / 8 : ℝ) * (A.card : ℝ) ≤
        2 * ∑ m ∈ Finset.Ico 1 d,
          ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ := by
    intro j hj
    have hK_le : ∀ a ∈ A,
        (1 / (d : ℝ)) *
          ‖∑ k ∈ Finset.range d,
            eChar ((k : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))‖ ^ 2 ≤ 1 / 8 := by
      intro a ha
      exact (fejer_norm_sq_le hd hδ (havoid j hj a ha)).trans
        (one_div_le_one_div_of_le (by norm_num) hd_big)
    have hsum_le :
        (A.card : ℝ) +
        2 * ∑ m ∈ Finset.Ico 1 d, (1 - (m : ℝ) / (d : ℝ)) *
          (∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re ≤
        (1 / 8 : ℝ) * (A.card : ℝ) := by
      have h1 : ∑ a ∈ A, (1 / (d : ℝ)) *
          ‖∑ k ∈ Finset.range d,
            eChar ((k : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))‖ ^ 2 ≤
          ∑ _a ∈ A, (1 / 8 : ℝ) := Finset.sum_le_sum hK_le
      simp only [fejer_norm_sq_eq d hd, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      have hrew : ∑ m ∈ Finset.Ico 1 d, ∑ a ∈ A,
          (1 - (m : ℝ) / (d : ℝ)) * (eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re =
          ∑ m ∈ Finset.Ico 1 d, (1 - (m : ℝ) / (d : ℝ)) *
            (∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, Complex.re_sum]
      rw [hrew] at h1
      linarith
    have hneg_le : ∀ m ∈ Finset.Ico 1 d,
        -((1 - (m : ℝ) / (d : ℝ)) *
          (∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re) ≤
        ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ := by
      intro m hm
      have hmd : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).2.le
      have hw0 : 0 ≤ 1 - (m : ℝ) / (d : ℝ) := sub_nonneg.mpr ((div_le_one hdpos).mpr hmd)
      have hw1 : 1 - (m : ℝ) / (d : ℝ) ≤ 1 := by
        have : 0 ≤ (m : ℝ) / (d : ℝ) := by positivity
        linarith
      have hfact : ∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ))) =
          eChar ((m : ℝ) * φ j) *
            ∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← eChar_add]
        congr 1; push_cast; ring
      have hre_bound :
          -(∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re ≤
          ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ := by
        calc
          -(∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re
              ≤ |((∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re)| :=
                neg_le_abs _
          _ ≤ ‖∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))‖ :=
                Complex.abs_re_le_norm _
          _ = ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ := by
                rw [hfact, norm_mul, norm_eChar, one_mul]
      calc
        -((1 - (m : ℝ) / (d : ℝ)) *
            (∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re)
            = (1 - (m : ℝ) / (d : ℝ)) *
              (-(∑ a ∈ A, eChar ((m : ℝ) * (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))).re) := by ring
        _ ≤ (1 - (m : ℝ) / (d : ℝ)) *
              ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ :=
              mul_le_mul_of_nonneg_left hre_bound hw0
        _ ≤ 1 * ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ :=
              mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
        _ = ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ := one_mul _
    have hsum_neg := Finset.sum_le_sum hneg_le
    rw [Finset.sum_neg_distrib] at hsum_neg
    linarith
  have hsq_j : ∀ j ∈ Finset.Icc 1 L,
      (49 / 256 : ℝ) * (A.card : ℝ) ^ 2 ≤
        (d : ℝ) * ∑ m ∈ Finset.Ico 1 d,
          ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 := by
    intro j hj
    have h1 := hstep_j j hj
    have hsq : ((7 / 16 : ℝ) * (A.card : ℝ)) ^ 2 ≤
        (∑ m ∈ Finset.Ico 1 d,
          ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hcs :
        (∑ m ∈ Finset.Ico 1 d,
          ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖) ^ 2 ≤
        ((Finset.Ico 1 d).card : ℝ) * ∑ m ∈ Finset.Ico 1 d,
          ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 := by
      let s := Finset.Ico 1 d
      let f : ℕ → ℝ := fun m => ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖
      have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
          2 * ((s.card : ℝ) * ∑ x ∈ s, f x ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
        have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
            (s.card : ℝ) * f x ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, f y ^ 2 := by
          intro x _
          calc ∑ y ∈ s, (f x - f y) ^ 2
              = ∑ y ∈ s, (f x ^ 2 - 2 * f x * f y + f y ^ 2) :=
                Finset.sum_congr rfl fun y _ => by ring
            _ = (∑ _y ∈ s, f x ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, f y ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (s.card : ℝ) * f x ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, f y ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hmid : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
          rw [← Finset.sum_mul]
          have : ∑ x ∈ s, 2 * f x = 2 * ∑ x ∈ s, f x := (Finset.mul_sum ..).symm
          rw [this]; ring
        rw [hmid]; ring
      linarith
    have hcard_le : ((Finset.Ico 1 d).card : ℝ) ≤ (d : ℝ) := by
      simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le d 1
    calc
      (49 / 256 : ℝ) * (A.card : ℝ) ^ 2 = ((7 / 16 : ℝ) * (A.card : ℝ)) ^ 2 := by ring
      _ ≤ (∑ m ∈ Finset.Ico 1 d,
            ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖) ^ 2 := hsq
      _ ≤ ((Finset.Ico 1 d).card : ℝ) * ∑ m ∈ Finset.Ico 1 d,
            ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 := hcs
      _ ≤ (d : ℝ) * ∑ m ∈ Finset.Ico 1 d,
            ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hinner : ∀ m ∈ Finset.Ico 1 d,
      ∑ j ∈ Finset.Icc 1 L, ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 ≤
        (P : ℝ) * (A.card : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmd : m < d := (Finset.mem_Ico.mp hm).2
    have hinj : Set.InjOn (fun j : ℕ => m * j) (Finset.Icc 1 L) := by
      intro j₁ _ j₂ _ heq
      exact mul_left_cancel₀ (by omega : m ≠ 0) heq
    have hsub : (Finset.Icc 1 L).image (fun j => m * j) ⊆ Finset.range P := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
      have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
      rw [Finset.mem_range]
      have hle : m * j ≤ d * L := Nat.mul_le_mul hmd.le hjL
      have hlt : d * L < 2 * d * L := by nlinarith
      exact lt_of_le_of_lt hle hlt
    calc
      ∑ j ∈ Finset.Icc 1 L, ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2
          = ∑ n ∈ (Finset.Icc 1 L).image (fun j => m * j),
              ‖∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))‖ ^ 2 := by
            rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ n ∈ Finset.range P,
              ‖∑ a ∈ A, eChar (((n : ℝ) * (a.val : ℝ)) / (P : ℝ))‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = (P : ℝ) * (A.card : ℝ) := discrete_parseval P hP1 A
  have htotal :
      (L : ℝ) * ((49 / 256 : ℝ) * (A.card : ℝ) ^ 2) ≤
        2 * (d : ℝ) ^ 3 * (L : ℝ) * (A.card : ℝ) := by
    calc
      (L : ℝ) * ((49 / 256 : ℝ) * (A.card : ℝ) ^ 2)
          = ∑ _j ∈ Finset.Icc 1 L, ((49 / 256 : ℝ) * (A.card : ℝ) ^ 2) := by
            simp [Nat.card_Icc]
      _ ≤ ∑ j ∈ Finset.Icc 1 L, (d : ℝ) * ∑ m ∈ Finset.Ico 1 d,
            ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 :=
            Finset.sum_le_sum hsq_j
      _ = (d : ℝ) * ∑ m ∈ Finset.Ico 1 d, ∑ j ∈ Finset.Icc 1 L,
            ‖∑ a ∈ A, eChar (((m * j : ℕ) : ℝ) * (a.val : ℝ) / (P : ℝ))‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (d : ℝ) * ∑ _m ∈ Finset.Ico 1 d, ((P : ℝ) * (A.card : ℝ)) := by
            gcongr with m hm
            exact hinner m hm
      _ = (d : ℝ) * (((Finset.Ico 1 d).card : ℝ) * ((P : ℝ) * (A.card : ℝ))) := by simp
      _ ≤ (d : ℝ) * ((d : ℝ) * ((P : ℝ) * (A.card : ℝ))) := by
            have hcard_le : ((Finset.Ico 1 d).card : ℝ) ≤ (d : ℝ) := by
              simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le d 1
            gcongr
      _ = 2 * (d : ℝ) ^ 3 * (L : ℝ) * (A.card : ℝ) := by
            simp only [P]; push_cast; ring
  have hcardR : (A.card : ℝ) ≤ 11 * (d : ℝ) ^ 3 := by
    by_cases hA0 : A.card = 0
    · simp [hA0]
    · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
      have h1 : (49 / 256 : ℝ) * (A.card : ℝ) ≤ 2 * (d : ℝ) ^ 3 := by
        nlinarith [mul_pos hLpos hApos]
      nlinarith
  exact_mod_cast hcardR

end FourierHelpers

section Covering

/-- Sublacunary density: if `r > 0` is unbounded and `r (n + 1) / r n → 1`, then for every `γ > 0`
there is `R₀ > 0` such that every `x ≥ R₀` has some `n` with `x ≤ r n ≤ (1 + γ) * x`. -/
private lemma exists_sublacunary_approx {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hunb : ¬ BddAbove (Set.range r))
    (hsub : Tendsto (fun n => r (n + 1) / r n) atTop (nhds 1))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : ℝ, R₀ ≤ x → ∃ n : ℕ, x ≤ r n ∧ r n ≤ (1 + γ) * x := by
  have hev : ∀ᶠ n in atTop, r (n + 1) / r n < 1 + γ :=
    (hsub.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + γ)))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨r N₀ + 1, by linarith [hr N₀], fun x hx => ?_⟩
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ x ≤ r n := by
    by_contra hnot
    push Not at hnot
    apply hunb
    let B := max x (Finset.sup' (Finset.range (N₀ + 1)) (by simp) r)
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : N₀ ≤ n
    · exact (hnot n hn).le.trans (le_max_left _ _)
    · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' r hmem).trans (le_max_right _ _)
  classical
  let m := Nat.find hex
  have hm_spec : N₀ ≤ m ∧ x ≤ r m := Nat.find_spec hex
  have hm_gt : N₀ < m := by
    by_contra hle
    have hmeq : m = N₀ := by omega
    rw [hmeq] at hm_spec
    linarith
  have hm_prev : r (m - 1) < x := by
    by_contra hge
    push Not at hge
    have hlt : m - 1 < m := by omega
    exact Nat.find_min hex hlt ⟨by omega, hge⟩
  have hrat : r m / r (m - 1) < 1 + γ := by
    have h := hN₀ (m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at h
  have hrm_le : r m ≤ (1 + γ) * x := by
    have h1 : r m < (1 + γ) * r (m - 1) := (div_lt_iff₀ (hr (m - 1))).mp hrat
    nlinarith [hr (m - 1)]
  exact ⟨m, hm_spec.2, hrm_le⟩

/-- Single subdivision step: if `I = [ξ₀, ξ₀ + Δ]` has `0 < Δ` and `1 / Δ ≥ R₀`, then `F ∩ I`
is covered by at most `11 * d^3` closed intervals of length `Δ / (2 * d * L)`. -/
private lemma subdivide_interval {r : ℕ → ℝ} {c ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hd_big : 8 ≤ (d : ℝ) * ε ^ 2)
    {R₀ : ℝ} (happrox : ∀ x : ℝ, R₀ ≤ x → ∃ n : ℕ, x ≤ r n ∧ r n ≤ (1 + ε / (4 * (L : ℝ))) * x)
    {ξ₀ Δ : ℝ} (hΔ : 0 < Δ) (hR₀ : R₀ ≤ 1 / Δ) :
    ∃ T : Finset ℝ, T.card ≤ 11 * d ^ 3 ∧
      ({ξ : ℝ | ∀ n, ε ≤ ‖toCircle (ξ * r n - c)‖} ∩ Icc ξ₀ (ξ₀ + Δ)) ⊆
        ⋃ ξ' ∈ T, Icc ξ' (ξ' + Δ / ((2 * d * L : ℕ) : ℝ)) := by
  classical
  let P : ℕ := 2 * d * L
  have hP1 : 1 ≤ P := by
    have : 1 ≤ 2 * d * L := by nlinarith
    exact this
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set F : Set ℝ := {ξ : ℝ | ∀ n, ε ≤ ‖toCircle (ξ * r n - c)‖}
  let Isub (a : Fin P) : Set ℝ :=
    Icc (ξ₀ + (a.val : ℝ) / (P : ℝ) * Δ) (ξ₀ + (a.val : ℝ) / (P : ℝ) * Δ + Δ / (P : ℝ))
  let A : Finset (Fin P) := Finset.univ.filter fun a => (F ∩ Isub a).Nonempty
  have hpick : ∀ j ∈ Finset.Icc 1 L, ∃ n : ℕ,
      (j : ℝ) / Δ ≤ r n ∧ r n ≤ (1 + ε / (4 * (L : ℝ))) * ((j : ℝ) / Δ) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    apply happrox
    calc R₀ ≤ 1 / Δ := hR₀
      _ ≤ (j : ℝ) / Δ := div_le_div_of_nonneg_right hj1 hΔ.le
  choose nj hnj_lo hnj_hi using fun j (hj : j ∈ Finset.Icc 1 L) => hpick j hj
  let φ : ℕ → ℝ := fun j => if hj : j ∈ Finset.Icc 1 L then ξ₀ * r (nj j hj) - c else 0
  have havoid : ∀ j ∈ Finset.Icc 1 L, ∀ a ∈ A,
      ε / 2 ≤ ‖toCircle (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ))‖ := by
    intro j hj a ha
    have hne : (F ∩ Isub a).Nonempty := (Finset.mem_filter.mp ha).2
    obtain ⟨ξ, hξF, hξI⟩ := hne
    have hF_dist : ε ≤ ‖toCircle (ξ * r (nj j hj) - c)‖ := hξF (nj j hj)
    set u : ℝ := (ξ - ξ₀) / Δ
    have hu_lo : (a.val : ℝ) / (P : ℝ) ≤ u := by
      have h1 : ξ₀ + (a.val : ℝ) / (P : ℝ) * Δ ≤ ξ := hξI.1
      rw [le_div_iff₀ hΔ]; linarith
    have hu_hi : u ≤ (a.val : ℝ) / (P : ℝ) + 1 / (P : ℝ) := by
      have h2 : ξ ≤ ξ₀ + (a.val : ℝ) / (P : ℝ) * Δ + Δ / (P : ℝ) := hξI.2
      rw [div_le_iff₀ hΔ]
      have hrew : ((a.val : ℝ) / (P : ℝ) + 1 / (P : ℝ)) * Δ =
          (a.val : ℝ) / (P : ℝ) * Δ + Δ / (P : ℝ) := by ring
      linarith
    have hu0 : 0 ≤ u := le_trans (by positivity) hu_lo
    have hu1 : u ≤ 1 := by
      have haP : (a.val : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast a.isLt
      have : (a.val : ℝ) / (P : ℝ) + 1 / (P : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hPpos]; exact haP
      exact hu_hi.trans this
    have hjL : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hΔr_lo : (j : ℝ) ≤ Δ * r (nj j hj) := (div_le_iff₀' hΔ).mp (hnj_lo j hj)
    have hΔr_hi : Δ * r (nj j hj) - (j : ℝ) ≤ ε / 4 := by
      have hhi0 : r (nj j hj) ≤ ((1 + ε / (4 * (L : ℝ))) * (j : ℝ)) / Δ := by
        have := hnj_hi j hj; rwa [← mul_div_assoc] at this
      have hhi : Δ * r (nj j hj) ≤ (1 + ε / (4 * (L : ℝ))) * (j : ℝ) :=
        (le_div_iff₀' hΔ).mp hhi0
      have hsub : Δ * r (nj j hj) - (j : ℝ) ≤ ε * (j : ℝ) / (4 * (L : ℝ)) := by
        have : (1 + ε / (4 * (L : ℝ))) * (j : ℝ) = (j : ℝ) + ε * (j : ℝ) / (4 * (L : ℝ)) := by ring
        linarith
      calc Δ * r (nj j hj) - (j : ℝ) ≤ ε * (j : ℝ) / (4 * (L : ℝ)) := hsub
        _ ≤ ε * (L : ℝ) / (4 * (L : ℝ)) := by gcongr
        _ = ε / 4 := by field_simp [hLpos.ne']
    have hdiff_eq :
        (ξ * r (nj j hj) - c) - (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)) =
        u * (Δ * r (nj j hj) - (j : ℝ)) + (j : ℝ) * (u - (a.val : ℝ) / (P : ℝ)) := by
      simp only [φ, hj, ↓reduceDIte]
      have hξu : ξ = ξ₀ + u * Δ := by
        simp only [u]; field_simp [hΔ.ne']; ring
      rw [hξu]; ring
    have hterm1 : |u * (Δ * r (nj j hj) - (j : ℝ))| ≤ ε / 4 := by
      rw [abs_of_nonneg (mul_nonneg hu0 (by linarith))]
      calc u * (Δ * r (nj j hj) - (j : ℝ)) ≤ 1 * (ε / 4) :=
            mul_le_mul hu1 hΔr_hi (by linarith) (by norm_num)
        _ = ε / 4 := one_mul _
    have hterm2 : |(j : ℝ) * (u - (a.val : ℝ) / (P : ℝ))| ≤ ε / 4 := by
      have hnn : 0 ≤ (j : ℝ) * (u - (a.val : ℝ) / (P : ℝ)) :=
        mul_nonneg (by positivity) (by linarith)
      rw [abs_of_nonneg hnn]
      have hd_ge : (2 : ℝ) / ε ≤ (d : ℝ) := by
        rw [div_le_iff₀ hε0]
        nlinarith
      have h1 : (j : ℝ) * (u - (a.val : ℝ) / (P : ℝ)) ≤ (L : ℝ) / (P : ℝ) := by
        calc (j : ℝ) * (u - (a.val : ℝ) / (P : ℝ))
            ≤ (L : ℝ) * (1 / (P : ℝ)) := mul_le_mul hjL (by linarith) (by linarith) (by positivity)
          _ = (L : ℝ) / (P : ℝ) := by ring
      have h2 : (L : ℝ) / (P : ℝ) = 1 / (2 * (d : ℝ)) := by
        simp only [P]; push_cast
        field_simp [hLpos.ne', (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd).ne']
      rw [h2] at h1
      have h3 : 1 / (2 * (d : ℝ)) ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ hε0).mp hd_ge
        linarith
      exact h1.trans h3
    have habs_diff :
        |(ξ * r (nj j hj) - c) - (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ))| ≤ ε / 2 := by
      rw [hdiff_eq]
      exact (abs_add_le _ _).trans (by linarith)
    have hnorm_diff :
        ‖toCircle ((ξ * r (nj j hj) - c) - (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))‖ ≤ ε / 2 :=
      (norm_toCircle_le_abs _).trans habs_diff
    have htri :
        ‖toCircle (ξ * r (nj j hj) - c)‖ ≤
        ‖toCircle (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ))‖ +
        ‖toCircle ((ξ * r (nj j hj) - c) - (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)))‖ := by
      have heq : toCircle (ξ * r (nj j hj) - c) =
          toCircle (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ)) +
          toCircle ((ξ * r (nj j hj) - c) - (φ j + (j : ℝ) * (a.val : ℝ) / (P : ℝ))) := by
        simp only [toCircle, ← QuotientAddGroup.mk_add]
        congr 1; ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith
  have hd_big' : 8 ≤ 4 * (d : ℝ) * (ε / 2) ^ 2 := by linarith
  have hAcard : A.card ≤ 11 * d ^ 3 :=
    card_avoiding_finset_le hd hL (by positivity) hd_big' A φ havoid
  let T : Finset ℝ := A.image fun a => ξ₀ + (a.val : ℝ) / (P : ℝ) * Δ
  refine ⟨T, Finset.card_image_le.trans hAcard, ?_⟩
  intro ξ ⟨hξF, hξ_lo, hξ_hi⟩
  set t : ℕ := min (P - 1) ⌊(ξ - ξ₀) / Δ * (P : ℝ)⌋₊
  have ht_lt : t < P := by
    have : t ≤ P - 1 := min_le_left _ _
    omega
  let a : Fin P := ⟨t, ht_lt⟩
  have hξ_in : ξ ∈ Isub a := by
    have h0 : 0 ≤ (ξ - ξ₀) / Δ * (P : ℝ) := by positivity
    by_cases hfl : ⌊(ξ - ξ₀) / Δ * (P : ℝ)⌋₊ < P
    · have ht_eq : t = ⌊(ξ - ξ₀) / Δ * (P : ℝ)⌋₊ := min_eq_right (by omega)
      have ha_lo : (t : ℝ) ≤ (ξ - ξ₀) / Δ * (P : ℝ) := by
        rw [ht_eq]; exact Nat.floor_le h0
      have ha_hi : (ξ - ξ₀) / Δ * (P : ℝ) ≤ (t : ℝ) + 1 := by
        rw [ht_eq]; exact (Nat.lt_floor_add_one _).le
      constructor
      · have hmul : (t : ℝ) * Δ ≤ (ξ - ξ₀) * (P : ℝ) := by
          have := mul_le_mul_of_nonneg_right ha_lo hΔ.le
          have hsimp : (ξ - ξ₀) / Δ * (P : ℝ) * Δ = (ξ - ξ₀) * (P : ℝ) := by
            field_simp [hΔ.ne']
          linarith
        have hdiv : (t : ℝ) / (P : ℝ) * Δ ≤ ξ - ξ₀ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hPpos]; exact hmul
        change ξ₀ + (t : ℝ) / (P : ℝ) * Δ ≤ ξ
        linarith
      · have h1 : (ξ - ξ₀) * (P : ℝ) ≤ ((t : ℝ) + 1) * Δ := by
          have := mul_le_mul_of_nonneg_right ha_hi hΔ.le
          have hsimp : (ξ - ξ₀) / Δ * (P : ℝ) * Δ = (ξ - ξ₀) * (P : ℝ) := by
            field_simp [hΔ.ne']
          linarith
        have h2 : ((t : ℝ) / (P : ℝ) * Δ + Δ / (P : ℝ)) * (P : ℝ) = ((t : ℝ) + 1) * Δ := by
          field_simp [hPpos.ne']
        have h3 : ξ - ξ₀ ≤ (t : ℝ) / (P : ℝ) * Δ + Δ / (P : ℝ) := by nlinarith
        change ξ ≤ ξ₀ + (t : ℝ) / (P : ℝ) * Δ + Δ / (P : ℝ)
        linarith
    · have ht_eq : t = P - 1 := min_eq_left (by omega)
      have hgeP : (P : ℝ) ≤ (ξ - ξ₀) / Δ * (P : ℝ) := (Nat.le_floor_iff h0).mp (by omega)
      have hξ_eq : ξ = ξ₀ + Δ := by
        have hdiv1 : (ξ - ξ₀) / Δ = 1 :=
          le_antisymm ((div_le_one hΔ).mpr (by linarith)) (by nlinarith)
        have := (div_eq_iff hΔ.ne').mp hdiv1
        linarith
      have hPcast : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub hP1]; simp
      simp only [Isub, a, ht_eq, hPcast, hξ_eq, mem_Icc]
      constructor
      · have : ((P : ℝ) - 1) / (P : ℝ) * Δ ≤ Δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hPpos]; linarith
        linarith
      · have : ((P : ℝ) - 1) / (P : ℝ) * Δ + Δ / (P : ℝ) = Δ := by
          field_simp [hPpos.ne']; ring
        linarith
  have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ξ, hξF, hξ_in⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨ξ₀ + (a.val : ℝ) / (P : ℝ) * Δ,
    Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩, hξ_in⟩

/-- Core Hausdorff dimension zero theorem for a bounded avoiding set `F`. -/
private lemma dimH_avoiding_eq_zero {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hunb : ¬ BddAbove (Set.range r))
    (hsub : Tendsto (fun n => r (n + 1) / r n) atTop (nhds 1))
    (M : ℕ) (hM : 1 ≤ M) (c : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    dimH {ξ : ℝ | ξ ∈ Icc (-(M : ℝ)) (M : ℝ) ∧ ∀ n, ε ≤ ‖toCircle (ξ * r n - c)‖} = 0 := by
  classical
  set F : Set ℝ := {ξ : ℝ | ξ ∈ Icc (-(M : ℝ)) (M : ℝ) ∧ ∀ n, ε ≤ ‖toCircle (ξ * r n - c)‖}
  suffices hle : ∀ s : ℝ≥0, 0 < s → dimH F ≤ (s : ℝ≥0∞) by
    apply le_antisymm _ zero_le
    exact ENNReal.le_of_forall_pos_le_add fun s hs _ => by simpa using hle s hs
  intro s hs
  apply dimH_le_of_hausdorffMeasure_ne_top
  set d : ℕ := Nat.ceil (8 / ε ^ 2) + 1
  have hd1 : 1 ≤ d := by omega
  have hd_big : 8 ≤ (d : ℝ) * ε ^ 2 := by
    have hceil : 8 / ε ^ 2 ≤ (d : ℝ) := by
      have : 8 / ε ^ 2 ≤ (Nat.ceil (8 / ε ^ 2) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (8 / ε ^ 2) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    exact (div_le_iff₀ (sq_pos_of_pos hε0)).mp hceil
  have hsR : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hexL : ∃ L : ℕ, 1 ≤ L ∧ (11 * (d : ℝ) ^ 3) ≤ ((2 * d * L : ℕ) : ℝ) ^ (s : ℝ) := by
    have htend : Tendsto (fun L : ℕ => ((2 * d * L : ℕ) : ℝ) ^ (s : ℝ)) atTop atTop := by
      have hlin : Tendsto (fun L : ℕ => ((2 * d * L : ℕ) : ℝ)) atTop atTop := by
        have h2d : (0 : ℝ) < (2 * d : ℝ) := by positivity
        have : (fun L : ℕ => ((2 * d * L : ℕ) : ℝ)) = fun L : ℕ => (2 * d : ℝ) * (L : ℝ) := by
          ext L; push_cast; ring
        rw [this]
        exact Tendsto.const_mul_atTop h2d tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atTop hsR).comp hlin
    obtain ⟨L, hL⟩ := (htend.eventually_ge_atTop (11 * (d : ℝ) ^ 3)).exists_forall_of_atTop
    exact ⟨max L 1, le_max_right _ _, hL (max L 1) (le_max_left _ _)⟩
  obtain ⟨L, hL1, hLbound⟩ := hexL
  let P : ℕ := 2 * d * L
  have hP2 : 2 ≤ P := by
    have : 2 ≤ 2 * d * L := by nlinarith
    exact this
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  obtain ⟨R₀, hR₀_pos, happrox⟩ :=
    exists_sublacunary_approx hr hunb hsub (γ := ε / (4 * (L : ℝ))) (by positivity)
  set N₀ : ℕ := Nat.ceil (2 * (M : ℝ) * R₀) + 1
  have hN₀_pos : 0 < N₀ := by omega
  set Δ₀ : ℝ := 2 * (M : ℝ) / (N₀ : ℝ)
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  have hR₀_le_inv : R₀ ≤ 1 / Δ₀ := by
    have hceil : 2 * (M : ℝ) * R₀ ≤ (N₀ : ℝ) := by
      have h1 : 2 * (M : ℝ) * R₀ ≤ (Nat.ceil (2 * (M : ℝ) * R₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (M : ℝ) * R₀) : ℝ) ≤ (N₀ : ℝ) := by
        have : Nat.ceil (2 * (M : ℝ) * R₀) ≤ N₀ := Nat.le_succ _
        exact_mod_cast this
      linarith
    rw [le_div_iff₀ hΔ₀_pos]
    simp only [Δ₀]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hcov : ∀ t : ℕ, ∃ C : Finset ℝ,
      C.card ≤ N₀ * (11 * d ^ 3) ^ t ∧
      F ⊆ ⋃ ξ' ∈ C, Icc ξ' (ξ' + Δ₀ / (P : ℝ) ^ t) := by
    intro t
    induction t with
    | zero =>
      let C₀ : Finset ℝ := (Finset.range N₀).image fun (k : ℕ) => -(M : ℝ) + (k : ℝ) * Δ₀
      refine ⟨C₀, by simp [C₀]; exact Finset.card_image_le.trans (by simp), ?_⟩
      intro ξ ⟨⟨hlo, hhi⟩, _⟩
      set k : ℕ := min (N₀ - 1) ⌊(ξ + (M : ℝ)) / Δ₀⌋₊
      have hk_lt : k < N₀ := by
        have : k ≤ N₀ - 1 := min_le_left _ _
        omega
      refine Set.mem_iUnion₂.mpr ⟨-(M : ℝ) + (k : ℝ) * Δ₀,
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩, ?_⟩
      simp only [pow_zero, div_one, mem_Icc]
      have h0 : 0 ≤ (ξ + (M : ℝ)) / Δ₀ := div_nonneg (by linarith) hΔ₀_pos.le
      by_cases hfl : ⌊(ξ + (M : ℝ)) / Δ₀⌋₊ < N₀
      · have hk_eq : k = ⌊(ξ + (M : ℝ)) / Δ₀⌋₊ := min_eq_right (by omega)
        have h1 : (k : ℝ) ≤ (ξ + (M : ℝ)) / Δ₀ := by rw [hk_eq]; exact Nat.floor_le h0
        have h2 : (ξ + (M : ℝ)) / Δ₀ ≤ (k : ℝ) + 1 := by rw [hk_eq]; exact (Nat.lt_floor_add_one _).le
        constructor
        · have := (le_div_iff₀ hΔ₀_pos).mp h1; linarith
        · have := (div_le_iff₀ hΔ₀_pos).mp h2; linarith
      · have hk_eq : k = N₀ - 1 := min_eq_left (by omega)
        have hge : (N₀ : ℝ) ≤ (ξ + (M : ℝ)) / Δ₀ := (Nat.le_floor_iff h0).mp (by omega)
        have hM2 : (N₀ : ℝ) * Δ₀ = 2 * (M : ℝ) := by
          simp only [Δ₀]; field_simp [(show (0 : ℝ) < (N₀ : ℝ) by exact_mod_cast hN₀_pos).ne']
        have hξM : ξ = (M : ℝ) := by
          have := (le_div_iff₀ hΔ₀_pos).mp hge; linarith
        have hkcast : (k : ℝ) = (N₀ : ℝ) - 1 := by rw [hk_eq, Nat.cast_sub (by omega)]; simp
        rw [hkcast, hξM]
        constructor <;> linarith
    | succ t ih =>
      obtain ⟨C, hCcard, hCcov⟩ := ih
      set Δt : ℝ := Δ₀ / (P : ℝ) ^ t
      have hΔt_pos : 0 < Δt := by positivity
      have hR₀_t : R₀ ≤ 1 / Δt := by
        have h1 : (1 : ℝ) ≤ (P : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (show 1 ≤ P by omega))
        have hΔt_le : Δt ≤ Δ₀ := div_le_self hΔ₀_pos.le h1
        exact hR₀_le_inv.trans (one_div_le_one_div_of_le hΔt_pos hΔt_le)
      have hsub_each : ∀ ξ₀ : ℝ, ∃ T : Finset ℝ, T.card ≤ 11 * d ^ 3 ∧
          ({ξ : ℝ | ∀ n, ε ≤ ‖toCircle (ξ * r n - c)‖} ∩ Icc ξ₀ (ξ₀ + Δt)) ⊆
            ⋃ ξ' ∈ T, Icc ξ' (ξ' + Δt / (P : ℝ)) :=
        fun ξ₀ => subdivide_interval hε0 hε1 hd1 hL1 hd_big happrox hΔt_pos hR₀_t
      choose Tof hTcard hTcov using hsub_each
      refine ⟨C.biUnion Tof, ?_, ?_⟩
      · calc
          (C.biUnion Tof).card ≤ ∑ ξ₀ ∈ C, (Tof ξ₀).card := Finset.card_biUnion_le
          _ ≤ ∑ _ξ₀ ∈ C, (11 * d ^ 3) := Finset.sum_le_sum fun ξ₀ _ => hTcard ξ₀
          _ = C.card * (11 * d ^ 3) := by simp
          _ ≤ N₀ * (11 * d ^ 3) ^ t * (11 * d ^ 3) := Nat.mul_le_mul_right _ hCcard
          _ = N₀ * (11 * d ^ 3) ^ (t + 1) := by rw [pow_succ]; ring
      · intro ξ hξ
        obtain ⟨ξ₀, hξ₀C, hξI⟩ := Set.mem_iUnion₂.mp (hCcov hξ)
        obtain ⟨ξ', hξ'T, hξI'⟩ := Set.mem_iUnion₂.mp (hTcov ξ₀ ⟨hξ.2, hξI⟩)
        refine Set.mem_iUnion₂.mpr ⟨ξ', Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀C, hξ'T⟩, ?_⟩
        have hlen : Δt / (P : ℝ) = Δ₀ / (P : ℝ) ^ (t + 1) := by
          simp only [Δt, pow_succ]; ring
        rwa [hlen] at hξI'
  choose Cseq hCcard hCcov using hcov
  have hr_tend : Tendsto (fun t : ℕ => ENNReal.ofReal (Δ₀ / (P : ℝ) ^ t)) atTop (𝓝 0) := by
    have hR : Tendsto (fun t : ℕ => Δ₀ / (P : ℝ) ^ t) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℕ => (P : ℝ) ^ t) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < P by omega))
      exact tendsto_const_nhds.div_atTop hpow
    simpa using ENNReal.tendsto_ofReal hR
  have hmeas_le : μH[(s : ℝ)] F ≤ ENNReal.ofReal ((N₀ : ℝ) * Δ₀ ^ (s : ℝ)) := by
    let ι : ℕ → Type := fun t => {ξ' : ℝ // ξ' ∈ Cseq t}
    let cover : ∀ t : ℕ, ι t → Set ℝ := fun t i => Icc i.val (i.val + Δ₀ / (P : ℝ) ^ t)
    have hdiam : ∀ t : ℕ, ∀ i : ι t, Metric.ediam (cover t i) ≤ ENNReal.ofReal (Δ₀ / (P : ℝ) ^ t) := by
      intro t i
      rw [Real.ediam_Icc]
      simp [add_sub_cancel_left]
    have hle_liminf := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d := (s : ℝ)) (s := F)
      (l := atTop) (r := fun t => ENNReal.ofReal (Δ₀ / (P : ℝ) ^ t)) hr_tend cover
      (Eventually.of_forall hdiam)
      (Eventually.of_forall fun t => by
        intro ξ hξ
        obtain ⟨ξ', hξ'C, hξI⟩ := Set.mem_iUnion₂.mp (hCcov t hξ)
        exact Set.mem_iUnion.mpr ⟨⟨ξ', hξ'C⟩, hξI⟩)
    refine hle_liminf.trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun t => ?_).frequently
    have hratio_le : ((11 * d ^ 3 : ℕ) : ℝ) / ((P : ℝ) ^ (s : ℝ)) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hPpos _)]
      exact_mod_cast hLbound
    have hpow_le : (((11 * d ^ 3 : ℕ) : ℝ) / ((P : ℝ) ^ (s : ℝ))) ^ t ≤ 1 :=
      pow_le_one₀ (by positivity) hratio_le
    calc
      ∑ i : ι t, Metric.ediam (cover t i) ^ (s : ℝ)
          ≤ ∑ _i : ι t, (ENNReal.ofReal (Δ₀ / (P : ℝ) ^ t)) ^ (s : ℝ) :=
            Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam t i) hsR.le
      _ = ((Cseq t).card : ℝ≥0∞) * ENNReal.ofReal ((Δ₀ / (P : ℝ) ^ t) ^ (s : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hsR.le]
      _ = ENNReal.ofReal (((Cseq t).card : ℝ) * (Δ₀ / (P : ℝ) ^ t) ^ (s : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((N₀ : ℝ) * Δ₀ ^ (s : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            have hcardR : ((Cseq t).card : ℝ) ≤ (N₀ : ℝ) * ((11 * d ^ 3 : ℕ) : ℝ) ^ t := by
              exact_mod_cast hCcard t
            have hrpow : (Δ₀ / (P : ℝ) ^ t) ^ (s : ℝ) = Δ₀ ^ (s : ℝ) / ((P : ℝ) ^ (s : ℝ)) ^ t := by
              rw [Real.div_rpow hΔ₀_pos.le (by positivity),
                ← Real.rpow_natCast (P : ℝ) t, ← Real.rpow_mul hPpos.le,
                mul_comm (t : ℝ) (s : ℝ), Real.rpow_mul hPpos.le, Real.rpow_natCast]
            rw [hrpow]
            calc
              ((Cseq t).card : ℝ) * (Δ₀ ^ (s : ℝ) / ((P : ℝ) ^ (s : ℝ)) ^ t)
                  ≤ ((N₀ : ℝ) * ((11 * d ^ 3 : ℕ) : ℝ) ^ t) *
                      (Δ₀ ^ (s : ℝ) / ((P : ℝ) ^ (s : ℝ)) ^ t) := by gcongr
              _ = ((N₀ : ℝ) * Δ₀ ^ (s : ℝ)) *
                    (((11 * d ^ 3 : ℕ) : ℝ) / ((P : ℝ) ^ (s : ℝ))) ^ t := by
                    rw [div_pow]; ring
              _ ≤ ((N₀ : ℝ) * Δ₀ ^ (s : ℝ)) * 1 := by gcongr
              _ = (N₀ : ℝ) * Δ₀ ^ (s : ℝ) := mul_one _
  exact ne_of_lt (hmeas_le.trans_lt ENNReal.ofReal_lt_top)

end Covering

/-- **Boshernitzan's theorem** [Bos94]. Given a real sublacunary sequence $r$, the set of
real numbers $\xi$ for which $(\{\xi r_n\})_{n \ge 1}$ is *not* dense modulo one has
Hausdorff dimension zero. -/
theorem boshernitzan (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hunb : ¬ BddAbove (Set.range r))
    (hsub : Tendsto (fun n => r (n + 1) / r n) atTop (nhds 1)) :
    dimH {ξ : ℝ | ¬ Dense (Set.range fun n => (↑(ξ * r n) : AddCircle (1 : ℝ)))} = 0 := by
  set E : Set ℝ := {ξ : ℝ | ¬ Dense (Set.range fun n => (↑(ξ * r n) : AddCircle (1 : ℝ)))}
  let Piece : ℕ × ℚ × ℕ → Set ℝ := fun ⟨M, q, k⟩ =>
    {ξ : ℝ | ξ ∈ Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) ∧
      ∀ n, (1 / ((k + 4 : ℕ) : ℝ)) ≤ ‖toCircle (ξ * r n - (q : ℝ))‖}
  have hsubE : E ⊆ ⋃ idx : ℕ × ℚ × ℕ, Piece idx := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq, Metric.dense_iff] at hξ
    push Not at hξ
    obtain ⟨x₀, δ, hδ_pos, hdisj⟩ := hξ
    obtain ⟨c₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show c₀ - δ / 2 < c₀ + δ / 2 by linarith)
    have hqc : |(q : ℝ) - c₀| < δ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
    set M : ℕ := Nat.ceil |ξ|
    refine Set.mem_iUnion.mpr ⟨⟨M, q, k⟩, ?_, ?_⟩
    · have hM : |ξ| ≤ ((M + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil |ξ|).trans (by exact_mod_cast Nat.le_succ M)
      exact abs_le.mp hM
    · intro n
      have hnot_in : toCircle (ξ * r n) ∉ Metric.ball (toCircle c₀) δ := by
        intro hmem
        have hne : (Metric.ball (toCircle c₀) δ ∩
            Set.range (fun n => toCircle (ξ * r n))).Nonempty :=
          ⟨_, hmem, n, rfl⟩
        exact hne.ne_empty hdisj
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot_in
      have hsub_mk : toCircle (ξ * r n) - toCircle c₀ = toCircle (ξ * r n - c₀) := by
        simp [toCircle, ← QuotientAddGroup.mk_sub]
      rw [hsub_mk] at hnot_in
      have hqc_norm : ‖toCircle ((q : ℝ) - c₀)‖ ≤ δ / 2 :=
        (norm_toCircle_le_abs _).trans hqc.le
      have htri :
          ‖toCircle (ξ * r n - c₀)‖ ≤
          ‖toCircle (ξ * r n - (q : ℝ))‖ + ‖toCircle ((q : ℝ) - c₀)‖ := by
        have heq : toCircle (ξ * r n - c₀) =
            toCircle (ξ * r n - (q : ℝ)) + toCircle ((q : ℝ) - c₀) := by
          simp only [toCircle, ← QuotientAddGroup.mk_add]
          congr 1; ring
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      have hk4 : (1 : ℝ) / ((k + 4 : ℕ) : ℝ) ≤ δ / 2 := by
        have h1 : (1 : ℝ) / ((k + 4 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast; linarith
        exact h1.trans hk.le
      linarith
  have hzero : ∀ idx : ℕ × ℚ × ℕ, dimH (Piece idx) = 0 := by
    rintro ⟨M, q, k⟩
    have hε0 : (0 : ℝ) < 1 / ((k + 4 : ℕ) : ℝ) := by positivity
    have hε1 : (1 : ℝ) / ((k + 4 : ℕ) : ℝ) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast; linarith
    exact dimH_avoiding_eq_zero hr hunb hsub (M + 1) (by omega) (q : ℝ) hε0 hε1
  apply le_antisymm _ zero_le
  calc
    dimH E ≤ dimH (⋃ idx : ℕ × ℚ × ℕ, Piece idx) := dimH_mono hsubE
    _ = ⨆ idx : ℕ × ℚ × ℕ, dimH (Piece idx) := dimH_iUnion _
    _ = 0 := by simp [hzero]

end Bugeaud06

#print axioms Bugeaud06.boshernitzan
