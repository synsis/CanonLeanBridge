import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Bridge: Eisenstein's Theorem on Algebraic Power Series (`LittProblems/1.lean`)

Proves `LamLitt.lam_litt.variants.eisenstein` using 100% pure Mathlib:
every power series `f ∈ ℚ[[X]]` algebraic over `ℚ[X]` has coefficients in `ℤ[1/N]`
for some `N : ℕ`.
-/

namespace BridgeLamLittEisenstein

open PowerSeries Polynomial

namespace LamLitt

def ℤAdjoinInvNat (N : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(1 / N : ℚ)}

def IsCoeffIntegralAdjointInvNat (f : PowerSeries ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n f ∈ ℤAdjoinInvNat N

/-! ### Helper 1: Membership in `ℤ[1/N]` from denominator divisibility -/

private lemma mem_adjoinInvNat_of_den_dvd {N : ℕ} (hN : N ≠ 0) {q : ℚ} (hdvd : q.den ∣ N) :
    q ∈ ℤAdjoinInvNat N := by
  obtain ⟨m, hm⟩ := hdvd
  have hq : q = algebraMap ℤ ℚ (q.num * (m : ℤ)) * (1 / (N : ℚ)) := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hm_q : (N : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    rw [eq_intCast, Int.cast_mul, Int.cast_natCast, one_div]
    conv_lhs => rw [← Rat.num_div_den q]
    field_simp [hden_ne, hN_ne]
    rw [hm_q]
    ring
  rw [hq]
  exact (ℤAdjoinInvNat N).mul_mem
    ((ℤAdjoinInvNat N).algebraMap_mem _)
    (Algebra.subset_adjoin (Set.mem_singleton _))

private lemma inv_mem_adjoinInvNat_of_num_dvd {N : ℕ} (hN : N ≠ 0) {c : ℚ} (hc : c ≠ 0)
    (hdvd : c.num.natAbs ∣ N) :
    c⁻¹ ∈ ℤAdjoinInvNat N := by
  apply mem_adjoinInvNat_of_den_dvd hN
  have h1 : (c⁻¹).den = c.num.natAbs := by
    simp [hc]
  rw [h1]
  exact hdvd

/-! ### Helper 2: Binomial Taylor expansion `(a + b)^m` -/

private lemma add_pow_taylor {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (a + b) ^ m = a ^ m + (m : R) * a ^ (m - 1) * b +
      b ^ 2 * ∑ j ∈ Finset.range (m - 1), (m.choose (j + 2) : R) * a ^ (m - (j + 2)) * b ^ j := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [add_comm a b, add_pow]
      rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ']
      have htail :
          ∑ x ∈ Finset.range (m + 1), b ^ (x + 1 + 1) * a ^ (m + 1 + 1 - (x + 1 + 1)) *
            ((m + 1 + 1).choose (x + 1 + 1) : R) =
          b ^ 2 * ∑ j ∈ Finset.range (m + 1),
            ((m + 1 + 1).choose (j + 2) : R) * a ^ (m + 1 + 1 - (j + 2)) * b ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow : b ^ (j + 1 + 1) = b ^ 2 * b ^ j := by ring
        rw [hpow]
        ring
      rw [htail]
      simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_add]
      ring

private lemma add_pow_sub_dvd {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ∃ q : R, (a + b) ^ m - a ^ m = b * q := by
  rw [add_pow_taylor]
  refine ⟨(m : R) * a ^ (m - 1) +
    b * ∑ j ∈ Finset.range (m - 1), (m.choose (j + 2) : R) * a ^ (m - (j + 2)) * b ^ j, ?_⟩
  ring

/-! ### Helper 3: Polynomial `X^k` factorization -/

private lemma poly_eq_X_pow_mul {p : Polynomial ℚ} {k : ℕ}
    (hzero : ∀ i < k, p.coeff i = 0) :
    ∃ u : Polynomial ℚ, p = Polynomial.X ^ k * u ∧ ∀ i, u.coeff i = p.coeff (i + k) := by
  let u : Polynomial ℚ :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff (i + k))
  have hu_coeff : ∀ i, u.coeff i = p.coeff (i + k) := by
    intro i
    dsimp only [u]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · rw [Finset.sum_eq_zero]
      · symm
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      · intro b hb
        have hbi : b ≠ i := by
          have := Finset.mem_range.mp hb
          omega
        simp [hbi]
  refine ⟨u, ?_, hu_coeff⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [hu_coeff, Nat.sub_add_cancel hkn]
  · exact hzero n (Nat.lt_of_not_ge hkn)

/-! ### Helper 4: Coefficient subalgebra closure up to `< n` -/

private lemma coeff_mul_mem_of_lt {R : Subalgebra ℤ ℚ} {F G : PowerSeries ℚ} {n : ℕ}
    (hF : ∀ i < n, PowerSeries.coeff i F ∈ R)
    (hG : ∀ i < n, PowerSeries.coeff i G ∈ R) :
    ∀ i < n, PowerSeries.coeff i (F * G) ∈ R := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine R.sum_mem fun p hp => ?_
  have hp_sum : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
  exact R.mul_mem (hF p.1 (by omega)) (hG p.2 (by omega))

private lemma coeff_pow_mem_of_lt {R : Subalgebra ℤ ℚ} {F : PowerSeries ℚ} {n : ℕ}
    (hF : ∀ i < n, PowerSeries.coeff i F ∈ R) (j : ℕ) :
    ∀ i < n, PowerSeries.coeff i (F ^ j) ∈ R := by
  induction j with
  | zero =>
    intro i _
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | succ j ih =>
    rw [pow_succ]
    exact coeff_mul_mem_of_lt ih hF

private lemma coeff_X_pow_mul_mem_of_lt {R : Subalgebra ℤ ℚ} {F : PowerSeries ℚ} {k n : ℕ}
    (hF : ∀ i < n, PowerSeries.coeff i F ∈ R) :
    ∀ i < n, PowerSeries.coeff i (PowerSeries.X ^ k * F) ∈ R := by
  intro i hi
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hki
  · exact hF (i - k) (by omega)
  · exact R.zero_mem

private lemma coeff_coe_poly_mem {R : Subalgebra ℤ ℚ} {p : Polynomial ℚ}
    (hp : ∀ i, p.coeff i ∈ R) (i : ℕ) :
    PowerSeries.coeff i (p : PowerSeries ℚ) ∈ R := by
  rw [Polynomial.coeff_coe]
  exact hp i

/-! ### Helper 5: Relating `Polynomial.eval` over `Polynomial ℚ` and `Polynomial.aeval` in `PowerSeries ℚ` -/

private lemma aeval_coe_eq_coe_eval (P : Polynomial (Polynomial ℚ)) (f₀ : Polynomial ℚ) :
    Polynomial.aeval (f₀ : PowerSeries ℚ) P = ((P.eval f₀ : Polynomial ℚ) : PowerSeries ℚ) := by
  rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  change ∑ x ∈ Finset.range (P.natDegree + 1),
      Polynomial.coeToPowerSeries.ringHom (P.coeff x) *
        (Polynomial.coeToPowerSeries.ringHom f₀) ^ x =
    Polynomial.coeToPowerSeries.ringHom (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f₀ ^ i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]

/-! ### Main Theorem: Eisenstein's Theorem (1852) -/

theorem lam_litt.variants.eisenstein (f : PowerSeries ℚ) (hAlg : IsAlgebraic (Polynomial ℚ) f) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  classical
  -- Step 1: Choose a nonzero polynomial P ∈ (ℚ[X])[Y] of minimal natDegree annihilating f.
  have hExDeg : ∃ d : ℕ, ∃ P : Polynomial (Polynomial ℚ),
      P ≠ 0 ∧ P.natDegree = d ∧ Polynomial.aeval f P = 0 := by
    obtain ⟨P, hP0, hPf⟩ := hAlg
    exact ⟨P.natDegree, P, hP0, rfl, hPf⟩
  let d := Nat.find hExDeg
  obtain ⟨P, hP0, hPdeg, hPf⟩ := Nat.find_spec hExDeg
  have hmin : ∀ Q : Polynomial (Polynomial ℚ), Q ≠ 0 → Polynomial.aeval f Q = 0 →
      d ≤ Q.natDegree := fun Q hQ0 hQf => Nat.find_min' hExDeg ⟨Q, hQ0, rfl, hQf⟩
  -- Step 2: P has natDegree ≥ 1, so P' = derivative P is nonzero with natDegree < d,
  -- hence g := aeval f P' ≠ 0.
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_eq] at hP0 hPf
    have hc0 : P.coeff 0 ≠ 0 := by simpa using hP0
    have hcoe0 : ((P.coeff 0 : Polynomial ℚ) : PowerSeries ℚ) = 0 := by
      rwa [Polynomial.aeval_C] at hPf
    have hcoeff_eq : P.coeff 0 = 0 := by
      ext n
      have := congrArg (PowerSeries.coeff n) hcoe0
      simpa [Polynomial.coeff_coe] using this
    exact hc0 hcoeff_eq
  let P' : Polynomial (Polynomial ℚ) := Polynomial.derivative P
  have hP'_ne : P' ≠ 0 := by
    intro h0
    have hlead : P'.coeff (d - 1) = (d : Polynomial ℚ) * P.coeff d := by
      rw [Polynomial.coeff_derivative]
      have hsub : d - 1 + 1 = d := by omega
      have hcast : ((d - 1 : ℕ) : Polynomial ℚ) + 1 = (d : Polynomial ℚ) := by
        exact_mod_cast hsub
      rw [hsub, ← hcast]
      ring
    rw [h0, Polynomial.coeff_zero] at hlead
    have hd_ne : (d : Polynomial ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPlead_ne : P.coeff d ≠ 0 := by
      dsimp only [d]
      rw [← hPdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact mul_ne_zero hd_ne hPlead_ne hlead.symm
  have hP'_deg : P'.natDegree < d := by
    calc P'.natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
      _ = d - 1 := by rw [hPdeg]
      _ < d := by omega
  let g : PowerSeries ℚ := Polynomial.aeval f P'
  have hg_ne : g ≠ 0 := by
    intro hg0
    have := hmin P' hP'_ne hg0
    omega
  -- Step 3: Let k be the least index where coeff k g ≠ 0, and c := coeff k g ≠ 0.
  have hg_ex : ∃ n : ℕ, PowerSeries.coeff n g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg_ne
    ext n
    simpa using hall n
  let k : ℕ := Nat.find hg_ex
  let c : ℚ := PowerSeries.coeff k g
  have hc_ne : c ≠ 0 := Nat.find_spec hg_ex
  have hg_lt : ∀ i < k, PowerSeries.coeff i g = 0 := fun i hi => by
    by_contra hne
    exact Nat.find_min hg_ex hi hne
  -- Step 4: Split f = f₀ + X^(k+1) * h.
  let f₀ : Polynomial ℚ :=
    ∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (PowerSeries.coeff i f)
  let h : PowerSeries ℚ := PowerSeries.mk fun n => PowerSeries.coeff (n + (k + 1)) f
  let δ : PowerSeries ℚ := PowerSeries.X ^ (k + 1) * h
  have hf_split : f = (f₀ : PowerSeries ℚ) + δ := by
    ext n
    rw [map_add, Polynomial.coeff_coe]
    have hf₀_coeff : f₀.coeff n = if n < k + 1 then PowerSeries.coeff n f else 0 := by
      dsimp only [f₀]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hn : n < k + 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hn h), Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [hb]
        · intro hni; exact absurd (Finset.mem_range.mpr hn) hni
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hn), Finset.sum_eq_zero]
        intro b hb
        have hbn : b ≠ n := by
          have := Finset.mem_range.mp hb
          omega
        simp [hbn]
    rw [hf₀_coeff]
    dsimp only [δ]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hn : n < k + 1
    · have hnot : ¬ k + 1 ≤ n := by omega
      simp [hn, hnot]
    · have hge : k + 1 ≤ n := by omega
      simp only [hn, hge, ↓reduceIte, zero_add, h, PowerSeries.coeff_mk]
      rw [Nat.sub_add_cancel hge]
  -- Step 5: Show p₁ := P'.eval f₀ agrees with g through degree k, so p₁ = X^k * u with u.coeff 0 = c.
  let p₁ : Polynomial ℚ := P'.eval f₀
  have hp₁_agree : ∀ i ≤ k, p₁.coeff i = PowerSeries.coeff i g := by
    intro i hi
    have hdiff_dvd : ∃ Q : PowerSeries ℚ, g - (p₁ : PowerSeries ℚ) = δ * Q := by
      have hg_eq : g = Polynomial.aeval ((f₀ : PowerSeries ℚ) + δ) P' := by
        dsimp only [g]; rw [← hf_split]
      have hp₁_eq : (p₁ : PowerSeries ℚ) = Polynomial.aeval (f₀ : PowerSeries ℚ) P' :=
        (aeval_coe_eq_coe_eval P' f₀).symm
      rw [hg_eq, hp₁_eq]
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.range (P'.natDegree + 1), ∃ q : PowerSeries ℚ,
          algebraMap (Polynomial ℚ) (PowerSeries ℚ) (P'.coeff m) * ((f₀ : PowerSeries ℚ) + δ) ^ m -
          algebraMap (Polynomial ℚ) (PowerSeries ℚ) (P'.coeff m) * (f₀ : PowerSeries ℚ) ^ m =
          δ * q := by
        intro m _
        obtain ⟨q, hq⟩ := add_pow_sub_dvd (f₀ : PowerSeries ℚ) δ m
        refine ⟨algebraMap (Polynomial ℚ) (PowerSeries ℚ) (P'.coeff m) * q, ?_⟩
        rw [← mul_sub, hq]
        ring
      choose q hq using hterm
      refine ⟨∑ m ∈ Finset.range (P'.natDegree + 1),
        if hm : m ∈ Finset.range (P'.natDegree + 1) then q m hm else 0, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hm, ↓reduceDIte]
      exact hq m hm
    obtain ⟨Q, hQ⟩ := hdiff_dvd
    have hcoeff_diff : PowerSeries.coeff i (g - (p₁ : PowerSeries ℚ)) = 0 := by
      rw [hQ]
      dsimp only [δ]
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with hki
      · omega
      · rfl
    rw [map_sub, Polynomial.coeff_coe] at hcoeff_diff
    linarith
  have hp₁_lt : ∀ i < k, p₁.coeff i = 0 := fun i hi => by
    rw [hp₁_agree i (le_of_lt hi)]
    exact hg_lt i hi
  obtain ⟨u, hu_eq, hu_coeff⟩ := poly_eq_X_pow_mul hp₁_lt
  have hu0 : u.coeff 0 = c := by
    rw [hu_coeff 0, zero_add]
    exact hp₁_agree k le_rfl
  -- Step 6: Taylor-expand 0 = P.aeval (f₀ + δ) = p₀ + p₁ * δ + δ^2 * R_tail.
  let p₀ : Polynomial ℚ := P.eval f₀
  let B : ℕ → ℕ → Polynomial ℚ := fun m j =>
    P.coeff m * (m.choose (j + 2) : Polynomial ℚ) * f₀ ^ (m - (j + 2))
  let R_tail : PowerSeries ℚ :=
    ∑ m ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (m - 1),
      ((B m j : Polynomial ℚ) : PowerSeries ℚ) * δ ^ j
  have htaylor : (p₀ : PowerSeries ℚ) + (p₁ : PowerSeries ℚ) * δ + δ ^ 2 * R_tail = 0 := by
    have h1 : Polynomial.aeval ((f₀ : PowerSeries ℚ) + δ) P = 0 := by
      rw [← hf_split]; exact hPf
    rw [← h1]
    have hp₀_eq : (p₀ : PowerSeries ℚ) = Polynomial.aeval (f₀ : PowerSeries ℚ) P :=
      (aeval_coe_eq_coe_eval P f₀).symm
    have hp₁_eq : (p₁ : PowerSeries ℚ) = Polynomial.aeval (f₀ : PowerSeries ℚ) P' :=
      (aeval_coe_eq_coe_eval P' f₀).symm
    rw [hp₀_eq, hp₁_eq]
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.aeval_def]
    have hP'_sum : Polynomial.eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ))
        (f₀ : PowerSeries ℚ) P' =
        ∑ m ∈ Finset.range (d + 1),
          algebraMap (Polynomial ℚ) (PowerSeries ℚ) (P.coeff m) *
            ((m : PowerSeries ℚ) * (f₀ : PowerSeries ℚ) ^ (m - 1)) := by
      rw [Polynomial.eval₂_eq_sum_range' (n := d) (hn := hP'_deg)]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [P', Polynomial.coeff_derivative, map_mul, map_add, map_one, map_natCast,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [hP'_sum]
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, hPdeg]
    dsimp only [R_tail, B]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_pow_taylor (f₀ : PowerSeries ℚ) δ m]
    have hB_sum :
        δ ^ 2 * ∑ j ∈ Finset.range (m - 1),
          (((P.coeff m * (m.choose (j + 2) : Polynomial ℚ) * f₀ ^ (m - (j + 2)) :
            Polynomial ℚ) : PowerSeries ℚ) * δ ^ j) =
        algebraMap (Polynomial ℚ) (PowerSeries ℚ) (P.coeff m) *
          (δ ^ 2 * ∑ j ∈ Finset.range (m - 1),
            (m.choose (j + 2) : PowerSeries ℚ) * (f₀ : PowerSeries ℚ) ^ (m - (j + 2)) * δ ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hhom : ∀ q : Polynomial ℚ, (q : PowerSeries ℚ) = algebraMap (Polynomial ℚ) (PowerSeries ℚ) q :=
        fun _ => rfl
      simp only [hhom, map_mul, map_pow, map_natCast]
      ring
    rw [hB_sum]
    ring
  -- Step 7: Show p₀ = X^(2k+1) * r₀, then cancel X^(2k+1).
  have hp₀_lt : ∀ i < 2 * k + 1, p₀.coeff i = 0 := by
    intro i hi
    have h0 := congrArg (PowerSeries.coeff i) htaylor
    rw [map_zero, map_add, map_add, Polynomial.coeff_coe] at h0
    have hterm1 : PowerSeries.coeff i ((p₁ : PowerSeries ℚ) * δ) = 0 := by
      have hp₁_coe : (p₁ : PowerSeries ℚ) = PowerSeries.X ^ k * (u : PowerSeries ℚ) := by
        rw [hu_eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      rw [hp₁_coe]
      dsimp only [δ]
      have hre : PowerSeries.X ^ k * (u : PowerSeries ℚ) * (PowerSeries.X ^ (k + 1) * h) =
          PowerSeries.X ^ (2 * k + 1) * ((u : PowerSeries ℚ) * h) := by
        have hexp : k + (k + 1) = 2 * k + 1 := by omega
        rw [← hexp, pow_add]
        ring
      rw [hre, PowerSeries.coeff_X_pow_mul']
      split_ifs with hki
      · omega
      · rfl
    have hterm2 : PowerSeries.coeff i (δ ^ 2 * R_tail) = 0 := by
      dsimp only [δ]
      have hre : (PowerSeries.X ^ (k + 1) * h) ^ 2 * R_tail =
          PowerSeries.X ^ (2 * k + 2) * (h ^ 2 * R_tail) := by
        have hexp : (k + 1) * 2 = 2 * k + 2 := by omega
        rw [mul_pow, ← pow_mul, hexp]
        ring
      rw [hre, PowerSeries.coeff_X_pow_mul']
      split_ifs with hki
      · omega
      · rfl
    rw [hterm1, hterm2, add_zero, add_zero] at h0
    exact h0
  obtain ⟨r₀, hr₀_eq, _⟩ := poly_eq_X_pow_mul hp₀_lt
  have hmain_eq : (r₀ : PowerSeries ℚ) + (u : PowerSeries ℚ) * h +
      PowerSeries.X * (h ^ 2 * R_tail) = 0 := by
    have hmul : PowerSeries.X ^ (2 * k + 1) *
        ((r₀ : PowerSeries ℚ) + (u : PowerSeries ℚ) * h +
          PowerSeries.X * (h ^ 2 * R_tail)) = 0 := by
      have hp₀_coe : (p₀ : PowerSeries ℚ) = PowerSeries.X ^ (2 * k + 1) * (r₀ : PowerSeries ℚ) := by
        rw [hr₀_eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      have hp₁_coe : (p₁ : PowerSeries ℚ) = PowerSeries.X ^ k * (u : PowerSeries ℚ) := by
        rw [hu_eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      have hrewrite :
          PowerSeries.X ^ (2 * k + 1) *
            ((r₀ : PowerSeries ℚ) + (u : PowerSeries ℚ) * h + PowerSeries.X * (h ^ 2 * R_tail)) =
          (p₀ : PowerSeries ℚ) + (p₁ : PowerSeries ℚ) * δ + δ ^ 2 * R_tail := by
        rw [hp₀_coe, hp₁_coe]
        dsimp only [δ]
        have h1 : (PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1) =
            PowerSeries.X ^ k * PowerSeries.X ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1) * PowerSeries.X =
            (PowerSeries.X ^ (k + 1)) ^ 2 := by
          rw [← pow_succ, ← pow_mul]; congr 1; omega
        calc PowerSeries.X ^ (2 * k + 1) *
              ((r₀ : PowerSeries ℚ) + (u : PowerSeries ℚ) * h + PowerSeries.X * (h ^ 2 * R_tail))
            = PowerSeries.X ^ (2 * k + 1) * (r₀ : PowerSeries ℚ) +
              PowerSeries.X ^ (2 * k + 1) * ((u : PowerSeries ℚ) * h) +
              (PowerSeries.X ^ (2 * k + 1) * PowerSeries.X) * (h ^ 2 * R_tail) := by ring
          _ = PowerSeries.X ^ (2 * k + 1) * (r₀ : PowerSeries ℚ) +
              (PowerSeries.X ^ k * PowerSeries.X ^ (k + 1)) * ((u : PowerSeries ℚ) * h) +
              (PowerSeries.X ^ (k + 1)) ^ 2 * (h ^ 2 * R_tail) := by rw [← h1, h2]
          _ = PowerSeries.X ^ (2 * k + 1) * (r₀ : PowerSeries ℚ) +
              PowerSeries.X ^ k * (u : PowerSeries ℚ) * (PowerSeries.X ^ (k + 1) * h) +
              (PowerSeries.X ^ (k + 1) * h) ^ 2 * R_tail := by ring
      rw [hrewrite]
      exact htaylor
    ext n
    have h1 := congrArg (PowerSeries.coeff (n + (2 * k + 1))) hmul
    rw [PowerSeries.coeff_X_pow_mul, map_zero] at h1
    simpa using h1
  -- Step 8: Construct N clearing denominators of f₀, r₀, u, all B m j, and c.num.natAbs.
  let polyDenom (q : Polynomial ℚ) : ℕ :=
    ∏ i ∈ q.support, (q.coeff i).den
  have hpolyDenom_pos : ∀ q : Polynomial ℚ, polyDenom q ≠ 0 := fun q =>
    Finset.prod_ne_zero_iff.mpr fun i _ => (q.coeff i).den_nz
  have hpolyDenom_dvd : ∀ (q : Polynomial ℚ) (i : ℕ), (q.coeff i).den ∣ polyDenom q := by
    intro q i
    by_cases hi : i ∈ q.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0]
      exact one_dvd _
  let BDenom : ℕ :=
    ∏ m ∈ Finset.range (d + 1), ∏ j ∈ Finset.range (m - 1), polyDenom (B m j)
  have hBDenom_ne : BDenom ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ =>
      Finset.prod_ne_zero_iff.mpr fun _ _ => hpolyDenom_pos _
  have hc_num_ne : c.num.natAbs ≠ 0 := by
    intro h0
    apply hc_ne
    have hnum0 : c.num = 0 := Int.natAbs_eq_zero.mp h0
    rw [← Rat.num_div_den c, hnum0, Int.cast_zero, zero_div]
  let N : ℕ := c.num.natAbs * polyDenom f₀ * polyDenom r₀ * polyDenom u * BDenom
  have hN_ne : N ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_num_ne ?_) ?_) ?_) hBDenom_ne
    · exact hpolyDenom_pos f₀
    · exact hpolyDenom_pos r₀
    · exact hpolyDenom_pos u
  have hf₀_mem : ∀ i, f₀.coeff i ∈ ℤAdjoinInvNat N := fun i =>
    mem_adjoinInvNat_of_den_dvd hN_ne <|
      dvd_trans (hpolyDenom_dvd f₀ i)
        ⟨c.num.natAbs * polyDenom r₀ * polyDenom u * BDenom, by dsimp only [N]; ring⟩
  have hr₀_mem : ∀ i, r₀.coeff i ∈ ℤAdjoinInvNat N := fun i =>
    mem_adjoinInvNat_of_den_dvd hN_ne <|
      dvd_trans (hpolyDenom_dvd r₀ i)
        ⟨c.num.natAbs * polyDenom f₀ * polyDenom u * BDenom, by dsimp only [N]; ring⟩
  have hu_mem : ∀ i, u.coeff i ∈ ℤAdjoinInvNat N := fun i =>
    mem_adjoinInvNat_of_den_dvd hN_ne <|
      dvd_trans (hpolyDenom_dvd u i)
        ⟨c.num.natAbs * polyDenom f₀ * polyDenom r₀ * BDenom, by dsimp only [N]; ring⟩
  have hB_mem : ∀ m ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (m - 1), ∀ i,
      (B m j).coeff i ∈ ℤAdjoinInvNat N := by
    intro m hm j hj i
    apply mem_adjoinInvNat_of_den_dvd hN_ne
    have h1 : ((B m j).coeff i).den ∣ polyDenom (B m j) := hpolyDenom_dvd _ i
    have h2 : polyDenom (B m j) ∣ ∏ j' ∈ Finset.range (m - 1), polyDenom (B m j') :=
      Finset.dvd_prod_of_mem _ hj
    have h3 : (∏ j' ∈ Finset.range (m - 1), polyDenom (B m j')) ∣ BDenom :=
      Finset.dvd_prod_of_mem _ hm
    have h4 : BDenom ∣ N :=
      ⟨c.num.natAbs * polyDenom f₀ * polyDenom r₀ * polyDenom u, by dsimp only [N]; ring⟩
    exact dvd_trans h1 (dvd_trans h2 (dvd_trans h3 h4))
  have hc_inv_mem : c⁻¹ ∈ ℤAdjoinInvNat N :=
    inv_mem_adjoinInvNat_of_num_dvd hN_ne hc_ne
      ⟨polyDenom f₀ * polyDenom r₀ * polyDenom u * BDenom, by dsimp only [N]; ring⟩
  -- Step 9: Strong induction on n proving coeff n h ∈ ℤAdjoinInvNat N.
  have hh_mem : ∀ n : ℕ, PowerSeries.coeff n h ∈ ℤAdjoinInvNat N := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hR_lt : ∀ i < n, PowerSeries.coeff i R_tail ∈ ℤAdjoinInvNat N := by
        intro i hi
        dsimp only [R_tail]
        rw [map_sum]
        refine (ℤAdjoinInvNat N).sum_mem fun m hm => ?_
        rw [map_sum]
        refine (ℤAdjoinInvNat N).sum_mem fun j hj => ?_
        apply coeff_mul_mem_of_lt (n := n) _ _ i hi
        · intro t _
          exact coeff_coe_poly_mem (hB_mem m hm j hj) t
        · exact coeff_pow_mem_of_lt (coeff_X_pow_mul_mem_of_lt ih) j
      have hh2R_lt : ∀ i < n, PowerSeries.coeff i (h ^ 2 * R_tail) ∈ ℤAdjoinInvNat N :=
        coeff_mul_mem_of_lt (coeff_pow_mem_of_lt ih 2) hR_lt
      have hXtail_mem : PowerSeries.coeff n (PowerSeries.X * (h ^ 2 * R_tail)) ∈ ℤAdjoinInvNat N := by
        cases n with
        | zero =>
          rw [PowerSeries.coeff_zero_X_mul]
          exact (ℤAdjoinInvNat N).zero_mem
        | succ m =>
          rw [PowerSeries.coeff_succ_X_mul]
          exact hh2R_lt m (Nat.lt_succ_self m)
      have hcoeff_eq := congrArg (PowerSeries.coeff n) hmain_eq
      rw [map_zero, map_add, map_add] at hcoeff_eq
      have huh_split : PowerSeries.coeff n ((u : PowerSeries ℚ) * h) =
          c * PowerSeries.coeff n h +
            ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
              u.coeff p.1 * PowerSeries.coeff p.2 h := by
        rw [PowerSeries.coeff_mul]
        have hmem0 : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
        rw [← Finset.add_sum_erase _ _ hmem0]
        simp only [Polynomial.coeff_coe, hu0]
      have hrest_mem : ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
          u.coeff p.1 * PowerSeries.coeff p.2 h ∈ ℤAdjoinInvNat N := by
        refine (ℤAdjoinInvNat N).sum_mem fun p hp => ?_
        have hne : p ≠ (0, n) := (Finset.mem_erase.mp hp).1
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        have hp2_lt : p.2 < n := by
          by_contra hge
          have hp2_eq : p.2 = n := by omega
          have hp1_eq : p.1 = 0 := by omega
          exact hne (Prod.ext hp1_eq hp2_eq)
        exact (ℤAdjoinInvNat N).mul_mem (hu_mem p.1) (ih p.2 hp2_lt)
      have hc_mul_mem : c * PowerSeries.coeff n h ∈ ℤAdjoinInvNat N := by
        have hsolve : c * PowerSeries.coeff n h =
            -(PowerSeries.coeff n (r₀ : PowerSeries ℚ) +
              ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
                u.coeff p.1 * PowerSeries.coeff p.2 h +
              PowerSeries.coeff n (PowerSeries.X * (h ^ 2 * R_tail))) := by
          rw [huh_split] at hcoeff_eq
          linarith
        rw [hsolve]
        exact (ℤAdjoinInvNat N).neg_mem
          ((ℤAdjoinInvNat N).add_mem
            ((ℤAdjoinInvNat N).add_mem (coeff_coe_poly_mem hr₀_mem n) hrest_mem)
            hXtail_mem)
      have hfin : PowerSeries.coeff n h = c⁻¹ * (c * PowerSeries.coeff n h) := by
        field_simp [hc_ne]
      rw [hfin]
      exact (ℤAdjoinInvNat N).mul_mem hc_inv_mem hc_mul_mem
  -- Step 10: Conclude for all coefficients of f.
  refine ⟨N, fun n => ?_⟩
  by_cases hn : n < k + 1
  · have hfn : PowerSeries.coeff n f = f₀.coeff n := by
      have h1 := congrArg (PowerSeries.coeff n) hf_split
      rw [map_add, Polynomial.coeff_coe] at h1
      dsimp only [δ] at h1
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h => by omega), add_zero] at h1
      exact h1
    rw [hfn]
    exact hf₀_mem n
  · have hfn : PowerSeries.coeff n f = PowerSeries.coeff (n - (k + 1)) h := by
      simp only [h, PowerSeries.coeff_mk]
      rw [Nat.sub_add_cancel (by omega)]
    rw [hfn]
    exact hh_mem (n - (k + 1))

end LamLitt

#print axioms LamLitt.lam_litt.variants.eisenstein

end BridgeLamLittEisenstein
