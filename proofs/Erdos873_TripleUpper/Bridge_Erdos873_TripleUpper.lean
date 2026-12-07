/-
Verified Lean 4.36.0 proof for FormalConjectures/ErdosProblems/873.lean:
  - `Erdos873.erdos_873.variants.triple_upper_bound`:
    `∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), 0 < a 0 → StrictMono a →
       ∀ᶠ X : ℝ in Filter.atTop,
         (F a X 3 : EReal) ≤ (C * X ^ (1 / 3 : ℝ) * Real.log X).toEReal`
    (Erdős [Er92c], bound (2): for any strictly increasing sequence of positive integers `a`,
    the number of indices `i` with `lcm(a_i, a_{i+1}, a_{i+2}) < X` is `O(X^{1/3} log X)`.)

Zero conflicting open PRs found via `gh pr list -R google-deepmind/formal-conjectures
--state open --search "873"` on 2026-12-07.
Self-contained Mathlib v4.36.0 proof (standard Lean axioms only).

Proof architecture:
  1. Elementary divisibility identity for positive naturals `x, y, z`:
     `x * y * z ≤ Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z`
     (proved directly from `Nat.gcd_mul_lcm` and `Nat.gcd (x * y) z ∣ Nat.gcd x z * Nat.gcd y z`).
  2. For strictly increasing positive integers `a_i < a_{i+1} < a_{i+2}` with
     `lcm(a_i, a_{i+1}, a_{i+2}) < X`, each pairwise gcd is bounded by the corresponding difference,
     giving `(a_i : ℝ)^3 < X * ((a_{i+2} : ℝ) - (a_i : ℝ))^3`, hence
     `(1 + X ^ (-(1/3 : ℝ))) * (a_i : ℝ) < (a_{i+2} : ℝ)`.
  3. Splitting the finite index set `I = {i | lcm(a_i, a_{i+1}, a_{i+2}) < X}` by parity into
     even and odd indices, any two consecutive elements of either half differ by at least `2`,
     so `a` grows geometrically along each half by factor `1 + X ^ (-(1/3 : ℝ))` while staying
     below `X`. Using `Real.log (1 + u) ≥ u / 2` on `(0, 1]`, each half has size at most
     `1 + 2 * X ^ (1/3 : ℝ) * Real.log X`, yielding `F a X 3 ≤ 6 * X ^ (1/3 : ℝ) * Real.log X`
     for all `X ≥ 3`.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace Erdos873

/-- Let $a$ be some sequence of natural numbers. We set $F(A,X,k)$ to be the count of
the number of $i$ such that $[a_i,a_{i+1}, \dots ,a_{i+k−1}] < X$,
where the left-hand side is the least common multiple. -/
noncomputable abbrev F (a : ℕ → ℕ) (X : ℝ) (k : ℕ) : ℕ∞ :=
  {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard

section Helpers

private lemma gcd_mul_dvd_mul_gcd (x y z : ℕ) :
    Nat.gcd (x * y) z ∣ Nat.gcd x z * Nat.gcd y z := by
  by_cases hxz : Nat.gcd x z = 0
  · have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp hxz).1
    have hz0 : z = 0 := (Nat.gcd_eq_zero_iff.mp hxz).2
    simp [hx0, hz0]
  · set d := Nat.gcd x z
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hxz
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x z
    obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right x z
    have hcop : Nat.Coprime x' z' := by
      have h1 : d * Nat.gcd x' z' = d := by
        rw [← Nat.gcd_mul_left, ← hx', ← hz']
      exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using h1)
    have hmul : Nat.gcd (x * y) z = d * Nat.gcd (x' * y) z' := by
      have h1 : x * y = d * (x' * y) := by rw [hx', mul_assoc]
      have h2 : z = d * z' := hz'
      rw [h1, h2, Nat.gcd_mul_left]
    rw [hmul, hcop.gcd_mul_left_cancel y]
    exact Nat.mul_dvd_mul_left d (Nat.gcd_dvd_gcd_of_dvd_right y ⟨d, by rw [hz', mul_comm]⟩)

private lemma mul_mul_le_lcm_mul_gcds {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z) :
    x * y * z ≤ Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z := by
  have h1 : x * y = Nat.gcd x y * Nat.lcm x y := (Nat.gcd_mul_lcm x y).symm
  have h2 : Nat.lcm x y * z = Nat.gcd (Nat.lcm x y) z * Nat.lcm (Nat.lcm x y) z :=
    (Nat.gcd_mul_lcm (Nat.lcm x y) z).symm
  have hdvd1 : Nat.gcd (Nat.lcm x y) z ∣ Nat.gcd (x * y) z :=
    Nat.gcd_dvd_gcd_of_dvd_left z (Nat.lcm_dvd (dvd_mul_right x y) (dvd_mul_left y x))
  have hdvd2 : Nat.gcd (Nat.lcm x y) z ∣ Nat.gcd x z * Nat.gcd y z :=
    dvd_trans hdvd1 (gcd_mul_dvd_mul_gcd x y z)
  have hpos : 0 < Nat.gcd x z * Nat.gcd y z :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left z hx) (Nat.gcd_pos_of_pos_left z hy)
  have hle : Nat.gcd (Nat.lcm x y) z ≤ Nat.gcd x z * Nat.gcd y z :=
    Nat.le_of_dvd hpos hdvd2
  calc
    x * y * z = Nat.gcd x y * (Nat.lcm x y * z) := by rw [h1, mul_assoc]
    _ = Nat.gcd x y * (Nat.gcd (Nat.lcm x y) z * Nat.lcm (Nat.lcm x y) z) := by rw [h2]
    _ = Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd (Nat.lcm x y) z := by ring
    _ ≤ Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * (Nat.gcd x z * Nat.gcd y z) :=
      Nat.mul_le_mul_left _ hle
    _ = Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z := by ring

private lemma gcd_le_sub {x y : ℕ} (hxy : x < y) : Nat.gcd x y ≤ y - x := by
  have hdvd : Nat.gcd x y ∣ y - x :=
    (Nat.dvd_sub_iff_left (le_of_lt hxy) (Nat.gcd_dvd_left x y)).mpr (Nat.gcd_dvd_right x y)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hdvd

private lemma lcm_range_three (f : ℕ → ℕ) :
    (Finset.range 3).lcm f = Nat.lcm (Nat.lcm (f 0) (f 1)) (f 2) := by
  have hrange : Finset.range 3 = {0, 1, 2} := by decide
  rw [hrange]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, normalize_eq]
  exact (Nat.lcm_assoc (f 0) (f 1) (f 2)).symm

private lemma log_one_add_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  -- From 1 - 1 / (1 + u) ≤ log (1 + u), and u / 2 ≤ u / (1 + u) for 0 ≤ u ≤ 1.
  have hpos : 0 < 1 + u := by linarith
  have hlog : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [hpos.ne']; ring]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
    nlinarith
  linarith

private lemma triple_step_ratio {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a)
    {X : ℝ} (hX : 1 < X) {i : ℕ}
    (hi : (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X) :
    (1 + X ^ (-(1 / 3 : ℝ))) * (a i : ℝ) < (a (i + 2) : ℝ) := by
  have hpos_i : 0 < a i := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le i))
  have h01 : a i < a (i + 1) := hmono (by omega)
  have h12 : a (i + 1) < a (i + 2) := hmono (by omega)
  have h02 : a i < a (i + 2) := lt_trans h01 h12
  have hpos_1 : 0 < a (i + 1) := lt_trans hpos_i h01
  have hpos_2 : 0 < a (i + 2) := lt_trans hpos_1 h12
  have hlcm_eq : (Finset.range 3).lcm (fun m => a (i + m)) =
      Nat.lcm (Nat.lcm (a i) (a (i + 1))) (a (i + 2)) := by
    simpa using lcm_range_three (fun m => a (i + m))
  have hnat_mul :
      a i * a (i + 1) * a (i + 2) ≤
        (Finset.range 3).lcm (fun m => a (i + m)) *
          (a (i + 1) - a i) * (a (i + 2) - a (i + 1)) * (a (i + 2) - a i) := by
    rw [hlcm_eq]
    have hbase := mul_mul_le_lcm_mul_gcds hpos_i hpos_1 hpos_2
    have hg1 : Nat.gcd (a i) (a (i + 1)) ≤ a (i + 1) - a i := gcd_le_sub h01
    have hg2 : Nat.gcd (a (i + 1)) (a (i + 2)) ≤ a (i + 2) - a (i + 1) := gcd_le_sub h12
    have hg3 : Nat.gcd (a i) (a (i + 2)) ≤ a (i + 2) - a i := gcd_le_sub h02
    exact le_trans hbase (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg1) hg2) hg3)
  have hcube_nat : a i ^ 3 < a i * a (i + 1) * a (i + 2) := by
    have h1 : a i * a i < a i * a (i + 1) := Nat.mul_lt_mul_of_pos_left h01 hpos_i
    have h2 : a i * a i * a i < a i * a (i + 1) * a (i + 2) :=
      Nat.mul_lt_mul'' h1 h02
    simpa [pow_three, mul_assoc] using h2
  have hdiff_le : (a (i + 1) - a i) * (a (i + 2) - a (i + 1)) * (a (i + 2) - a i) ≤
      (a (i + 2) - a i) ^ 3 := by
    have h1 : a (i + 1) - a i ≤ a (i + 2) - a i := by omega
    have h2 : a (i + 2) - a (i + 1) ≤ a (i + 2) - a i := by omega
    have h3 : (a (i + 1) - a i) * (a (i + 2) - a (i + 1)) ≤ (a (i + 2) - a i) * (a (i + 2) - a i) :=
      Nat.mul_le_mul h1 h2
    have h4 := Nat.mul_le_mul_right (a (i + 2) - a i) h3
    simpa [pow_three, mul_assoc] using h4
  have hcube_lt_nat :
      a i ^ 3 < (Finset.range 3).lcm (fun m => a (i + m)) * (a (i + 2) - a i) ^ 3 := by
    calc
      a i ^ 3 < a i * a (i + 1) * a (i + 2) := hcube_nat
      _ ≤ (Finset.range 3).lcm (fun m => a (i + m)) *
            ((a (i + 1) - a i) * (a (i + 2) - a (i + 1)) * (a (i + 2) - a i)) := by
          simpa [mul_assoc] using hnat_mul
      _ ≤ (Finset.range 3).lcm (fun m => a (i + m)) * (a (i + 2) - a i) ^ 3 :=
          Nat.mul_le_mul_left _ hdiff_le
  have hdiff_pos : (0 : ℝ) < (a (i + 2) : ℝ) - (a i : ℝ) := by
    have : (a i : ℝ) < (a (i + 2) : ℝ) := Nat.cast_lt.mpr h02
    linarith
  have hcube_real : ((a i : ℝ)) ^ 3 < X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
    have hcast : ((a i : ℝ)) ^ 3 <
        (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) *
          ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
      have hsub : (((a (i + 2) - a i : ℕ) : ℝ)) = (a (i + 2) : ℝ) - (a i : ℝ) :=
        Nat.cast_sub (le_of_lt h02)
      have := (Nat.cast_lt (α := ℝ)).mpr hcube_lt_nat
      push_cast at this
      rwa [hsub] at this
    exact lt_of_lt_of_le hcast (mul_le_mul_of_nonneg_right hi.le (by positivity))
  have hXpos : 0 < X := by linarith
  have hrpow3 : (X ^ (1 / 3 : ℝ)) ^ 3 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hlin : (a i : ℝ) < X ^ (1 / 3 : ℝ) * ((a (i + 2) : ℝ) - (a i : ℝ)) := by
    by_contra hge
    push Not at hge
    have hpow : (X ^ (1 / 3 : ℝ) * ((a (i + 2) : ℝ) - (a i : ℝ))) ^ 3 ≤ (a i : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    rw [mul_pow, hrpow3] at hpow
    linarith
  have hmul : X ^ (-(1 / 3 : ℝ)) * (a i : ℝ) < (a (i + 2) : ℝ) - (a i : ℝ) := by
    have hpos_r : 0 < X ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hXpos _
    have h1 := mul_lt_mul_of_pos_left hlin hpos_r
    have hinv : X ^ (-(1 / 3 : ℝ)) * X ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hXpos]
      norm_num
    rw [← mul_assoc, hinv, one_mul] at h1
    exact h1
  linarith

private lemma card_parity_slice_le {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a)
    {X : ℝ} (hX : 2 ≤ X) (S : Finset ℕ)
    (hS_lcm : ∀ i ∈ S, (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X)
    (hS_gap : ∀ i ∈ S, ∀ j ∈ S, i < j → i + 2 ≤ j) :
    (S.card : ℝ) ≤ 1 + 2 * X ^ (1 / 3 : ℝ) * Real.log X := by
  by_cases h0 : S.card = 0
  · rw [h0, Nat.cast_zero]
    have hXpos : 0 < X := by linarith
    have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hpow : 0 ≤ X ^ (1 / 3 : ℝ) := Real.rpow_nonneg hXpos.le _
    nlinarith
  · set m := S.card
    have hm : 1 ≤ m := Nat.pos_of_ne_zero h0
    let emb : Fin m ↪o ℕ := S.orderEmbOfFin rfl
    have hemb_mem : ∀ r : Fin m, emb r ∈ S := fun r => S.orderEmbOfFin_mem rfl r
    set u : ℝ := X ^ (-(1 / 3 : ℝ))
    have hXpos : 0 < X := by linarith
    have hu0 : 0 < u := Real.rpow_pos_of_pos hXpos _
    have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hgeom : ∀ (r : ℕ) (hr : r < m), (1 + u) ^ r ≤ (a (emb ⟨r, hr⟩) : ℝ) := by
      intro r
      induction r with
      | zero =>
        intro hr
        rw [pow_zero]
        have h1 : 1 ≤ a (emb ⟨0, hr⟩) :=
          le_trans ha0 (hmono.monotone (Nat.zero_le _))
        exact_mod_cast h1
      | succ r ih =>
        intro hr
        have hr0 : r < m := Nat.lt_of_succ_lt hr
        have hlt_emb : emb ⟨r, hr0⟩ < emb ⟨r + 1, hr⟩ :=
          emb.strictMono (by exact Nat.lt_succ_self r)
        have hgap : emb ⟨r, hr0⟩ + 2 ≤ emb ⟨r + 1, hr⟩ :=
          hS_gap _ (hemb_mem ⟨r, hr0⟩) _ (hemb_mem ⟨r + 1, hr⟩) hlt_emb
        have hstep := triple_step_ratio ha0 hmono (by linarith : 1 < X) (hS_lcm _ (hemb_mem ⟨r, hr0⟩))
        have ha_le : (a (emb ⟨r, hr0⟩ + 2) : ℝ) ≤ (a (emb ⟨r + 1, hr⟩) : ℝ) :=
          Nat.cast_le.mpr (hmono.monotone hgap)
        have hih := ih hr0
        calc
          (1 + u) ^ (r + 1) = (1 + u) * (1 + u) ^ r := by ring
          _ ≤ (1 + u) * (a (emb ⟨r, hr0⟩) : ℝ) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
          _ ≤ (a (emb ⟨r, hr0⟩ + 2) : ℝ) := hstep.le
          _ ≤ (a (emb ⟨r + 1, hr⟩) : ℝ) := ha_le
    have hlast_idx : m - 1 < m := Nat.sub_lt hm zero_lt_one
    have hlast_ge := hgeom (m - 1) hlast_idx
    have hlast_lt : (a (emb ⟨m - 1, hlast_idx⟩) : ℝ) < X := by
      have hdiv : a (emb ⟨m - 1, hlast_idx⟩) ∣
          (Finset.range 3).lcm (fun k => a (emb ⟨m - 1, hlast_idx⟩ + k)) := by
        simpa using Finset.dvd_lcm (f := fun k => a (emb ⟨m - 1, hlast_idx⟩ + k))
          (by simp : (0 : ℕ) ∈ Finset.range 3)
      have hlcm_pos : 0 < (Finset.range 3).lcm (fun k => a (emb ⟨m - 1, hlast_idx⟩ + k)) := by
        rw [lcm_range_three]
        have h0p : 0 < a (emb ⟨m - 1, hlast_idx⟩ + 0) :=
          lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
        have h1p : 0 < a (emb ⟨m - 1, hlast_idx⟩ + 1) :=
          lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
        have h2p : 0 < a (emb ⟨m - 1, hlast_idx⟩ + 2) :=
          lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
        exact Nat.lcm_pos (Nat.lcm_pos h0p h1p) h2p
      have hle : a (emb ⟨m - 1, hlast_idx⟩) ≤
          (Finset.range 3).lcm (fun k => a (emb ⟨m - 1, hlast_idx⟩ + k)) :=
        Nat.le_of_dvd hlcm_pos hdiv
      exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (hS_lcm _ (hemb_mem ⟨m - 1, hlast_idx⟩))
    have hpow_lt : (1 + u) ^ (m - 1) < X := lt_of_le_of_lt hlast_ge hlast_lt
    have hlog_le : ((m - 1 : ℕ) : ℝ) * Real.log (1 + u) ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity : 0 < (1 + u) ^ (m - 1)) hpow_lt.le
      rwa [Real.log_pow] at h1
    have hlog_u : u / 2 ≤ Real.log (1 + u) := log_one_add_ge_half hu0.le hu1
    have hprod : ((m - 1 : ℕ) : ℝ) * (u / 2) ≤ Real.log X :=
      le_trans (mul_le_mul_of_nonneg_left hlog_u (Nat.cast_nonneg _)) hlog_le
    have hinv : X ^ (1 / 3 : ℝ) * u = 1 := by
      dsimp only [u]
      rw [← Real.rpow_add hXpos]
      norm_num
    have hmul : ((m - 1 : ℕ) : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) * Real.log X := by
      have hpos_r : 0 < 2 * X ^ (1 / 3 : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hprod hpos_r.le
      have h2 : 2 * X ^ (1 / 3 : ℝ) * (((m - 1 : ℕ) : ℝ) * (u / 2)) = ((m - 1 : ℕ) : ℝ) := by
        calc
          2 * X ^ (1 / 3 : ℝ) * (((m - 1 : ℕ) : ℝ) * (u / 2))
              = ((m - 1 : ℕ) : ℝ) * (X ^ (1 / 3 : ℝ) * u) := by ring
          _ = ((m - 1 : ℕ) : ℝ) := by rw [hinv, mul_one]
      linarith
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub hm
    linarith

end Helpers

/-- The upper bound (2). -/
theorem erdos_873.variants.triple_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℕ → ℕ), 0 < a 0 → StrictMono a →
        ∀ᶠ X : ℝ in Filter.atTop,
          (F a X 3 : EReal) ≤
            (C * X ^ (1 / 3 : ℝ) * Real.log X).toEReal := by
  refine ⟨6, by norm_num, fun a ha0 hmono => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with X hX
  -- Show the index set is contained in Finset.range (⌈X⌉₊ + 1)
  have hsub : {i : ℕ | (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X} ⊆
      ↑(Finset.range (⌈X⌉₊ + 1)) := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    simp only [Finset.mem_coe, Finset.mem_range]
    have hdiv : a i ∣ (Finset.range 3).lcm (fun m => a (i + m)) := by
      simpa using Finset.dvd_lcm (f := fun m => a (i + m)) (by simp : (0 : ℕ) ∈ Finset.range 3)
    have hlcm_pos : 0 < (Finset.range 3).lcm (fun m => a (i + m)) := by
      rw [lcm_range_three]
      exact Nat.lcm_pos
        (Nat.lcm_pos (lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _)))
          (lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))))
        (lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _)))
    have hai_lt : (a i : ℝ) < X :=
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd hlcm_pos hdiv)) hi
    have hi_le : i ≤ a i := hmono.id_le i
    have hi_lt : (i : ℝ) < X := lt_of_le_of_lt (Nat.cast_le.mpr hi_le) hai_lt
    have : i ≤ ⌈X⌉₊ := Nat.le_ceil _ |> fun h => by
      have : (i : ℝ) ≤ (⌈X⌉₊ : ℝ) := le_trans hi_lt.le h
      exact_mod_cast this
    omega
  let I : Finset ℕ := (Finset.range (⌈X⌉₊ + 1)).filter
    (fun i => (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X)
  have hset_eq : {i : ℕ | (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X} = (I : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, I, Finset.mem_filter]
    exact ⟨fun hi => ⟨Finset.mem_coe.mp (hsub hi), hi⟩, fun h => h.2⟩
  let Ieven : Finset ℕ := I.filter (fun i => i % 2 = 0)
  let Iodd : Finset ℕ := I.filter (fun i => ¬ i % 2 = 0)
  have hcard_split : I.card = Ieven.card + Iodd.card :=
    (Finset.card_filter_add_card_filter_not (s := I) (p := fun i => i % 2 = 0)).symm
  have heven_le : (Ieven.card : ℝ) ≤ 1 + 2 * X ^ (1 / 3 : ℝ) * Real.log X := by
    apply card_parity_slice_le ha0 hmono (by linarith) Ieven
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    · intro i hi j hj hij
      have h1 : i % 2 = 0 := (Finset.mem_filter.mp hi).2
      have h2 : j % 2 = 0 := (Finset.mem_filter.mp hj).2
      omega
  have hodd_le : (Iodd.card : ℝ) ≤ 1 + 2 * X ^ (1 / 3 : ℝ) * Real.log X := by
    apply card_parity_slice_le ha0 hmono (by linarith) Iodd
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    · intro i hi j hj hij
      have h1 : i % 2 ≠ 0 := (Finset.mem_filter.mp hi).2
      have h2 : j % 2 ≠ 0 := (Finset.mem_filter.mp hj).2
      omega
  have hX_ge_e : Real.exp 1 ≤ X := le_trans (by linarith [Real.exp_one_lt_d9]) hX
  have hlog_ge_one : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hX_ge_e
    rwa [Real.log_exp] at this
  have hpow_ge_one : 1 ≤ X ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hcard_real : (I.card : ℝ) ≤ 6 * X ^ (1 / 3 : ℝ) * Real.log X := by
    have hsplit_r : (I.card : ℝ) = (Ieven.card : ℝ) + (Iodd.card : ℝ) := by
      exact_mod_cast hcard_split
    have hprod_ge : 1 ≤ X ^ (1 / 3 : ℝ) * Real.log X := by nlinarith
    linarith
  have hF_eq : F a X 3 = (I.card : ℕ∞) := by
    unfold F
    rw [hset_eq, Set.encard_coe_eq_coe_finsetCard]
  rw [hF_eq]
  change ((I.card : ℕ) : EReal) ≤ ((6 * X ^ (1 / 3 : ℝ) * Real.log X : ℝ) : EReal)
  rw [show ((I.card : ℕ) : EReal) = ((I.card : ℝ) : EReal) from rfl]
  exact EReal.coe_le_coe_iff.mpr hcard_real

end Erdos873

#print axioms Erdos873.erdos_873.variants.triple_upper_bound
