import Mathlib

open Finset Filter

namespace Erdos973

section Erdos973LeOneProof

private noncomputable def expTruncPoly (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C ((j.factorial : ℂ)⁻¹) * Polynomial.X ^ j

private noncomputable def expTruncReal (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), x ^ j / (j.factorial : ℝ)

private lemma expTruncPoly_eval_ofReal (m : ℕ) (x : ℝ) :
    (expTruncPoly m).eval (x : ℂ) = ((expTruncReal m x : ℝ) : ℂ) := by
  unfold expTruncPoly expTruncReal
  change (Polynomial.evalRingHom (x : ℂ))
      (∑ j ∈ Finset.range (m + 1), Polynomial.C ((j.factorial : ℂ)⁻¹) * Polynomial.X ^ j) = _
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma expTruncPoly_coeff (m k : ℕ) :
    (expTruncPoly m).coeff k = if k ≤ m then (k.factorial : ℂ)⁻¹ else 0 := by
  have hsum : (expTruncPoly m).coeff k =
      ∑ j ∈ Finset.range (m + 1), (Polynomial.C ((j.factorial : ℂ)⁻¹) * Polynomial.X ^ j).coeff k :=
    map_sum (Polynomial.lcoeff ℂ k) _ _
  rw [hsum]
  by_cases hkm : k ≤ m
  · simp only [hkm, ite_true]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjk
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm]
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).elim
  · simp only [hkm, ite_false]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk]

private lemma expTruncPoly_natDegree (m : ℕ) : (expTruncPoly m).natDegree = m := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [expTruncPoly_coeff]
    simp only [show ¬ k ≤ m by omega, ite_false]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [expTruncPoly_coeff]
    simp only [le_refl, ite_true]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

private lemma expTruncPoly_leadingCoeff (m : ℕ) :
    (expTruncPoly m).leadingCoeff = (m.factorial : ℂ)⁻¹ := by
  rw [Polynomial.leadingCoeff, expTruncPoly_natDegree, expTruncPoly_coeff]
  simp only [le_refl, ite_true]

private lemma expTruncPoly_eval_zero (m : ℕ) : (expTruncPoly m).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, expTruncPoly_coeff]
  simp

private lemma expTruncPoly_comp_C_mul_X (m : ℕ) (w : ℂ) :
    (expTruncPoly m).comp (Polynomial.C w * Polynomial.X) =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (w ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j := by
  simp only [expTruncPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, div_eq_inv_mul]

private lemma powerSeries_geom_mul (u : ℂ) :
    (PowerSeries.mk fun k => u ^ (k + 1)) * (1 - PowerSeries.C u * PowerSeries.X) =
      PowerSeries.C u := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk, PowerSeries.coeff_C]
    simp [pow_succ]

private lemma powerSeries_sum_mul_prod {m : ℕ} (u : Fin m → ℂ) :
    (PowerSeries.mk fun k => ∑ i : Fin m, u i ^ (k + 1)) *
      (∏ i : Fin m, (1 - PowerSeries.C (u i) * PowerSeries.X)) =
    ∑ i : Fin m,
      PowerSeries.C (u i) * ∏ l ∈ Finset.univ.erase i, (1 - PowerSeries.C (u l) * PowerSeries.X) := by
  have hmk : (PowerSeries.mk fun k => ∑ i : Fin m, u i ^ (k + 1)) =
      ∑ i : Fin m, PowerSeries.mk (fun k => u i ^ (k + 1)) := by
    ext k; simp
  rw [hmk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun l => 1 - PowerSeries.C (u l) * PowerSeries.X) (Finset.mem_univ i),
    ← mul_assoc, powerSeries_geom_mul]

private lemma polynomial_derivative_finset_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℂ) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ l ∈ s.erase i, f l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma polynomial_derivative_prod_one_sub {m : ℕ} (u : Fin m → ℂ) :
    Polynomial.derivative (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)) =
      -(∑ i : Fin m,
        Polynomial.C (u i) * ∏ l ∈ Finset.univ.erase i, (1 - Polynomial.C (u l) * Polynomial.X)) := by
  rw [polynomial_derivative_finset_prod, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Polynomial.derivative (1 - Polynomial.C (u i) * Polynomial.X) = -Polynomial.C (u i) := by
    simp
  rw [hd]
  ring

private lemma expTrunc_scaled_coeff (m : ℕ) (w : ℂ) (r : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      Polynomial.C (w ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j).coeff r =
    if r ≤ m then w ^ r / (r.factorial : ℂ) else 0 := by
  change (Polynomial.lcoeff ℂ r)
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (w ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j) = _
  rw [map_sum]
  by_cases hrm : r ≤ m
  · simp only [hrm, ite_true]
    rw [Finset.sum_eq_single r]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjr; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjr.symm]
    · intro hr; exact (hr (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm))).elim
  · simp only [hrm, ite_false]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjr : r ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjr]

private lemma polynomial_derivative_expTrunc_scaled (m : ℕ) (w : ℂ) :
    Polynomial.derivative
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (w ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j) =
      Polynomial.C w *
        (∑ j ∈ Finset.range (m + 1), Polynomial.C (w ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j) -
        Polynomial.C (w ^ (m + 1) / (m.factorial : ℂ)) * Polynomial.X ^ m := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, expTrunc_scaled_coeff m w (k + 1),
    expTrunc_scaled_coeff m w k]
  by_cases hkm : k < m
  · have h1 : k + 1 ≤ m := by omega
    have h2 : k ≤ m := by omega
    have h3 : k ≠ m := by omega
    simp only [h1, h2, h3, ite_true, ite_false, mul_zero, sub_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hkf]
    ring
  · by_cases hkeq : k = m
    · rw [hkeq]
      simp only [show ¬ (m + 1 ≤ m) by omega, le_refl, ite_true, ite_false, zero_mul, mul_one]
      ring
    · have h1 : ¬ (k + 1 ≤ m) := by omega
      have h2 : ¬ (k ≤ m) := by omega
      simp [h1, h2, hkeq]

private lemma newton_expTrunc_powerSums {m : ℕ} (hm : 1 ≤ m) (w : ℂ) (u : Fin m → ℂ)
    (hfac : (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)) =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (w ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j) :
    (∀ k, 2 ≤ k → k ≤ m → ∑ i : Fin m, u i ^ k = 0) ∧
    (∑ i : Fin m, u i ^ (m + 1) = w ^ (m + 1) / (m.factorial : ℂ)) ∧
    (∑ i : Fin m, u i ^ (m + 2) = -(w ^ (m + 2) / (m.factorial : ℂ))) := by
  let φ : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  let Ppoly : Polynomial ℂ := ∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)
  let P : PowerSeries ℂ := φ Ppoly
  let S : PowerSeries ℂ := PowerSeries.mk fun k => ∑ i : Fin m, u i ^ (k + 1)
  have hφ_C : ∀ c : ℂ, φ (Polynomial.C c) = PowerSeries.C c := fun c => Polynomial.coe_C c
  have hφ_X : φ Polynomial.X = PowerSeries.X := Polynomial.coe_X
  have hP_prod : P = ∏ i : Fin m, (1 - PowerSeries.C (u i) * PowerSeries.X) := by
    simp only [P, Ppoly, map_prod, map_sub, map_one, map_mul, hφ_C, hφ_X]
  have hSP_eq : S * P = -φ (Polynomial.derivative Ppoly) := by
    rw [hP_prod, powerSeries_sum_mul_prod, polynomial_derivative_prod_one_sub u]
    simp only [map_neg, neg_neg, map_sum, map_mul, map_prod, map_sub, map_one, hφ_C, hφ_X]
  have hdP : Polynomial.derivative Ppoly =
      Polynomial.C w * Ppoly - Polynomial.C (w ^ (m + 1) / (m.factorial : ℂ)) * Polynomial.X ^ m := by
    simp only [Ppoly, hfac]
    exact polynomial_derivative_expTrunc_scaled m w
  have hmaster : (S + PowerSeries.C w) * P =
      PowerSeries.C (w ^ (m + 1) / (m.factorial : ℂ)) * PowerSeries.X ^ m := by
    rw [add_mul, hSP_eq, hdP]
    simp only [map_sub, map_mul, map_pow, hφ_C, hφ_X]
    change -(PowerSeries.C w * P - PowerSeries.C (w ^ (m + 1) / (m.factorial : ℂ)) * PowerSeries.X ^ m) +
        PowerSeries.C w * P = _
    ring
  set T : PowerSeries ℂ := S + PowerSeries.C w
  have hPcoeff : ∀ r : ℕ, PowerSeries.coeff r P =
      if r ≤ m then w ^ r / (r.factorial : ℂ) else 0 := by
    intro r
    have hc : PowerSeries.coeff r P = Ppoly.coeff r := Polynomial.coeff_coe Ppoly r
    rw [hc]
    simp only [Ppoly, hfac]
    exact expTrunc_scaled_coeff m w r
  have hP0 : PowerSeries.coeff 0 P = 1 := by rw [hPcoeff 0]; simp
  have hP1 : PowerSeries.coeff 1 P = w := by rw [hPcoeff 1]; simp [hm]
  have hT_zero : ∀ k < m, PowerSeries.coeff k T = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm
      have hTP := congrArg (PowerSeries.coeff k) hmaster
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hTP
      simp only [show k ≠ m by omega, ite_false, mul_zero] at hTP
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a T * PowerSeries.coeff b P),
        Finset.sum_range_succ, Nat.sub_self, hP0, mul_one] at hTP
      have hrest : ∑ x ∈ Finset.range k, PowerSeries.coeff x T * PowerSeries.coeff (k - x) P = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxk : x < k := Finset.mem_range.mp hx
        rw [ih x hxk (by omega), zero_mul]
      rw [hrest, zero_add] at hTP
      exact hTP
  have hTm : PowerSeries.coeff m T = w ^ (m + 1) / (m.factorial : ℂ) := by
    have hTP := congrArg (PowerSeries.coeff m) hmaster
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hTP
    simp only [ite_true, mul_one] at hTP
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a T * PowerSeries.coeff b P),
      Finset.sum_range_succ, Nat.sub_self, hP0, mul_one] at hTP
    have hrest : ∑ x ∈ Finset.range m, PowerSeries.coeff x T * PowerSeries.coeff (m - x) P = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hT_zero x (Finset.mem_range.mp hx), zero_mul]
    rw [hrest, zero_add] at hTP
    exact hTP
  have hTm1 : PowerSeries.coeff (m + 1) T = -(w ^ (m + 2) / (m.factorial : ℂ)) := by
    have hTP := congrArg (PowerSeries.coeff (m + 1)) hmaster
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hTP
    simp only [show m + 1 ≠ m by omega, ite_false, mul_zero] at hTP
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a T * PowerSeries.coeff b P),
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, Nat.add_sub_cancel_left,
      hP0, hP1, hTm, mul_one] at hTP
    have hrest : ∑ x ∈ Finset.range m, PowerSeries.coeff x T * PowerSeries.coeff (m + 1 - x) P = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hT_zero x (Finset.mem_range.mp hx), zero_mul]
    rw [hrest, zero_add] at hTP
    have : PowerSeries.coeff (m + 1) T = -(w ^ (m + 1) / (m.factorial : ℂ) * w) :=
      eq_neg_of_add_eq_zero_right hTP
    rw [this]
    ring
  have hT_succ : ∀ k ≥ 1, PowerSeries.coeff k T = ∑ i : Fin m, u i ^ (k + 1) := by
    intro k hk
    simp only [T, map_add, S, PowerSeries.coeff_mk, PowerSeries.coeff_C, show k ≠ 0 by omega,
      ite_false, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2 hkm
    have h1 := hT_zero (k - 1) (by omega)
    rw [hT_succ (k - 1) (by omega), show k - 1 + 1 = k by omega] at h1
    exact h1
  · have h1 := hTm
    rw [hT_succ m hm] at h1
    exact h1
  · have h1 := hTm1
    rw [hT_succ (m + 1) (by omega)] at h1
    exact h1

private lemma exists_from_expTrunc_root {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (_hnm : n ≤ m + 1)
    {B : ℝ} (_hB : 0 < B) (hroot : ∃ w₀ : ℝ, -B < w₀ ∧ w₀ < 0 ∧ expTruncReal m w₀ = 0) :
    ∃ z : ℕ → ℂ,
      z 1 = 1 ∧
      (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
      (∀ k ∈ Icc 2 m, ∑ i ∈ Icc 1 n, z i ^ k = 0) ∧
      ‖∑ i ∈ Icc 1 n, z i ^ (m + 1)‖ ≤ B ^ (m + 1) / (m.factorial : ℝ) ∧
      ‖∑ i ∈ Icc 1 n, z i ^ (m + 2)‖ ≤ B ^ (m + 2) / (m.factorial : ℝ) := by
  obtain ⟨w₀, hw₀_gt, hw₀_lt, hw₀_root⟩ := hroot
  set E := expTruncPoly m
  have hE_ne : E ≠ 0 := by
    intro h
    have := expTruncPoly_eval_zero m
    rw [show expTruncPoly m = E from rfl, h, Polynomial.eval_zero] at this
    exact zero_ne_one this
  have hE_splits : E.Splits := IsAlgClosed.splits E
  have hcard_roots : E.roots.card = m := by
    rw [Polynomial.splits_iff_card_roots.mp hE_splits, expTruncPoly_natDegree]
  let L : List ℂ := E.roots.toList
  have hL_len : L.length = m := by
    rw [Multiset.length_toList, hcard_roots]
  let r : Fin m → ℂ := fun i => L[i.val]'(by omega)
  have hroots_eq : E.roots = Finset.univ.val.map r := by
    have h1 : E.roots = (L : Multiset ℂ) := (Multiset.coe_toList E.roots).symm
    rw [h1]
    have h2 : (List.ofFn r : Multiset ℂ) = Finset.univ.val.map r := by
      simp [List.ofFn_eq_map]
    have h3 : List.ofFn r = L := by
      apply List.ext_getElem (by simp [hL_len])
      intro i hi1 hi2
      simp [r]
    rw [← h3, h2]
  have hr_mem : ∀ i : Fin m, r i ∈ E.roots := by
    intro i
    rw [hroots_eq]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hr_ne0 : ∀ i : Fin m, r i ≠ 0 := by
    intro i h0
    have hrt := (Polynomial.mem_roots hE_ne).mp (hr_mem i)
    rw [Polynomial.IsRoot, h0, expTruncPoly_eval_zero] at hrt
    exact one_ne_zero hrt
  have hw₀_mem : (w₀ : ℂ) ∈ E.roots := by
    rw [Polynomial.mem_roots hE_ne, Polynomial.IsRoot, expTruncPoly_eval_ofReal, hw₀_root,
      Complex.ofReal_zero]
  have hj₀ : ∃ j₀ : Fin m, r j₀ = (w₀ : ℂ) := by
    rw [hroots_eq, Multiset.mem_map] at hw₀_mem
    obtain ⟨j₀, _, hj₀⟩ := hw₀_mem
    exact ⟨j₀, hj₀⟩
  obtain ⟨j₀, hj₀_eq⟩ := hj₀
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin m => ‖r i‖) huniv_ne
  set w₁ : ℂ := r i₀
  have hw₁_ne0 : w₁ ≠ 0 := hr_ne0 i₀
  have hw₁_le : ‖w₁‖ ≤ B := by
    calc ‖w₁‖ ≤ ‖r j₀‖ := hi₀_min j₀ (Finset.mem_univ j₀)
      _ = ‖(w₀ : ℂ)‖ := by rw [hj₀_eq]
      _ = |w₀| := by simp
      _ ≤ B := by rw [abs_of_neg hw₀_lt]; linarith
  let u : Fin m → ℂ := fun i => w₁ / r i
  have hu_le1 : ∀ i : Fin m, ‖u i‖ ≤ 1 := by
    intro i
    simp only [u, norm_div]
    rw [div_le_one (norm_pos_iff.mpr (hr_ne0 i))]
    exact hi₀_min i (Finset.mem_univ i)
  have hE_prod : E = Polynomial.C (m.factorial : ℂ)⁻¹ *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i)) := by
    have hp := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (hcard_roots.trans (expTruncPoly_natDegree m).symm)
    rw [expTruncPoly_leadingCoeff, hroots_eq, Multiset.map_map] at hp
    simpa [Finset.prod_eq_multiset_prod, Function.comp] using hp.symm
  have hprod_neg_r : (m.factorial : ℂ)⁻¹ * ∏ i : Fin m, (-r i) = 1 := by
    have h0 := congrArg (Polynomial.evalRingHom (0 : ℂ)) hE_prod
    simp only [map_mul, map_prod, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at h0
    rw [show E.eval 0 = 1 from expTruncPoly_eval_zero m] at h0
    exact h0.symm
  have hfac : (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)) =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (w₁ ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j := by
    rw [← expTruncPoly_comp_C_mul_X]
    change _ = E.comp (Polynomial.C w₁ * Polynomial.X)
    rw [hE_prod, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    have h1 : (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)) =
        Polynomial.C ((m.factorial : ℂ)⁻¹ * ∏ i : Fin m, (-r i)) *
          ∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X) := by
      rw [hprod_neg_r, map_one, one_mul]
    rw [h1, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hri : r i ≠ 0 := hr_ne0 i
    have hmul : (-r i) * (w₁ / r i) = -w₁ := by field_simp [hri]
    calc Polynomial.C (-r i) * (1 - Polynomial.C (u i) * Polynomial.X)
        = Polynomial.C (-r i) - Polynomial.C ((-r i) * (w₁ / r i)) * Polynomial.X := by
          simp only [u, map_mul]; ring
      _ = Polynomial.C w₁ * Polynomial.X - Polynomial.C (r i) := by
          rw [hmul, map_neg, map_neg]; ring
  have hnewton := newton_expTrunc_powerSums (by omega) w₁ u hfac
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ i₀
  let z : ℕ → ℂ := fun i =>
    if h : 1 ≤ i ∧ i ≤ m then u (σ ⟨i - 1, by omega⟩) else 0
  have hz1 : z 1 = 1 := by
    have hcond : 1 ≤ 1 ∧ 1 ≤ m := ⟨le_refl 1, by omega⟩
    simp only [z, hcond, and_self, dite_true]
    have h0 : (⟨1 - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := rfl
    rw [h0]
    simp only [σ, Equiv.swap_apply_left, u]
    exact div_self hw₁_ne0
  have hz_le1 : ∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1 := by
    intro i _
    simp only [z]
    split_ifs
    · exact hu_le1 _
    · simp
  have hsum_eq : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Icc 1 n, z i ^ k = ∑ i : Fin m, u i ^ k := by
    intro k hk
    have hsub : Icc 1 m ⊆ Icc 1 n := Finset.Icc_subset_Icc_right hmn
    have h1 : ∑ i ∈ Icc 1 n, z i ^ k = ∑ i ∈ Icc 1 m, z i ^ k := by
      symm
      apply Finset.sum_subset hsub
      intro i hi hni
      simp only [Finset.mem_Icc] at hi hni
      have hcond : ¬ (1 ≤ i ∧ i ≤ m) := fun h => hni h
      simp [z, hcond, zero_pow (by omega : k ≠ 0)]
    rw [h1]
    have hbij : ∑ i ∈ Icc 1 m, z i ^ k = ∑ j : Fin m, (u (σ j)) ^ k := by
      refine Finset.sum_bij (fun i hi => ⟨i - 1, by simp only [Finset.mem_Icc] at hi; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          simp only [Finset.mem_Icc] at hi₁ hi₂
          have := congrArg Fin.val h
          simp at this
          omega)
        (fun j _ => ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
        (fun i hi => by
          simp only [Finset.mem_Icc] at hi
          simp [z, hi.1, hi.2])
    rw [hbij]
    exact Equiv.sum_comp σ (fun j => u j ^ k)
  refine ⟨z, hz1, hz_le1, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [hsum_eq k (by omega)]
    exact hnewton.1 k hk.1 hk.2
  · rw [hsum_eq (m + 1) (by omega), hnewton.2.1, norm_div, norm_pow]
    have hfac_norm : ‖(m.factorial : ℂ)‖ = (m.factorial : ℝ) := by simp
    rw [hfac_norm]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw₁_le _) (Nat.cast_nonneg _)
  · rw [hsum_eq (m + 2) (by omega), hnewton.2.2, norm_neg, norm_div, norm_pow]
    have hfac_norm : ‖(m.factorial : ℂ)‖ = (m.factorial : ℝ) := by simp
    rw [hfac_norm]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw₁_le _) (Nat.cast_nonneg _)

-- Elementary upper Stirling bound: k! ≤ 3 * √k * (k / e)^k for all k ≥ 1
private lemma two_mul_le_log_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * u
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * u ^ 2 / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith
    have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
    have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
        ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
      hnum.div hden h1m.ne'
    have hlog := hdiv.log (div_pos h1p h1m).ne'
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    have hsub := hlog.sub hlin
    convert hsub using 1
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
    field_simp [h1p.ne', h1m.ne', h1mu2]
    ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have huIcc : u ∈ Set.Icc (0 : ℝ) t := interior_subset hu
      rw [(hf_deriv u huIcc).deriv]
      have hu1 : u < 1 := lt_of_le_of_lt huIcc.2 ht1
      have hden : 0 < 1 - u ^ 2 := by nlinarith [huIcc.1]
      exact div_nonneg (by positivity) hden.le
  have h0le := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hf0 : f 0 = 0 := by simp [f]
  linarith [show 0 ≤ f t by rwa [← hf0]]

private lemma exp_le_pow_half (k : ℕ) (hk : 1 ≤ k) :
    Real.exp 1 ≤ ((k + 1 : ℝ) / (k : ℝ)) ^ k * Real.sqrt ((k + 1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) := by positivity
  have ht1 : (1 : ℝ) / (2 * (k : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hlog := two_mul_le_log_div ht0 ht1
  have hratio : (1 + (1 : ℝ) / (2 * (k : ℝ) + 1)) / (1 - (1 : ℝ) / (2 * (k : ℝ) + 1)) =
      ((k : ℝ) + 1) / (k : ℝ) := by
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
    field_simp [h2k, hk_pos.ne']
    ring
  rw [hratio] at hlog
  have h1le : (1 : ℝ) ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hsimp : ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * (k : ℝ) + 1))) = 1 := by
      have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
      field_simp [h2k]
    rwa [hsimp] at hmul
  have hexp := Real.exp_le_exp.mpr h1le
  have hrpos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
  have hrhs : Real.exp (((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ))) =
      (((k : ℝ) + 1) / (k : ℝ)) ^ k * Real.sqrt (((k : ℝ) + 1) / (k : ℝ)) := by
    rw [add_mul, Real.exp_add, mul_comm (k : ℝ), mul_comm ((1 : ℝ) / 2),
      ← Real.rpow_def_of_pos hrpos, ← Real.rpow_def_of_pos hrpos]
    congr 1
    · rw [Real.rpow_natCast]
    · rw [Real.sqrt_eq_rpow]
  rwa [hrhs] at hexp

private lemma factorial_le_three_stirling (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ 3 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, mul_one, pow_one]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [mul_one_div, le_div_iff₀ (Real.exp_pos 1)]
      linarith
    | succ k =>
      set n := k + 1
      have hn : 1 ≤ n := by omega
      have hih := ih hn
      have hstep := exp_le_pow_half n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * (3 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
            mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
        _ ≤ 3 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
            push_cast
            have hsqrt_div : Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) =
                Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ) :=
              Real.sqrt_div (by linarith) (n : ℝ)
            rw [hsqrt_div] at hstep
            have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            have h1 : Real.exp 1 * Real.sqrt (n : ℝ) * (n : ℝ) ^ n ≤
                Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := by
              rw [div_pow] at hstep
              have hmul := mul_le_mul_of_nonneg_right hstep
                (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ n * Real.sqrt (n : ℝ))
              have hL : Real.exp 1 * ((n : ℝ) ^ n * Real.sqrt (n : ℝ)) =
                  Real.exp 1 * Real.sqrt (n : ℝ) * (n : ℝ) ^ n := by ring
              have hR : ((n : ℝ) + 1) ^ n / (n : ℝ) ^ n *
                  (Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ)) *
                  ((n : ℝ) ^ n * Real.sqrt (n : ℝ)) =
                  Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := by
                field_simp [hn_pos.ne', hsn_pos.ne']
              linarith
            rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
              div_le_div_iff₀ (by positivity) (by positivity)]
            rw [pow_succ (Real.exp 1) n, pow_succ ((n : ℝ) + 1) n]
            have hfac_nonneg : (0 : ℝ) ≤ 3 * ((n : ℝ) + 1) * Real.exp 1 ^ n := by positivity
            have h2 := mul_le_mul_of_nonneg_left h1 hfac_nonneg
            linarith

private lemma two_stirling_le_factorial (m : ℕ) (hm : 1 ≤ m) :
    2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hst := Stirling.le_factorial_stirling m
  have hpi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hsqrt : Real.sqrt (2 * Real.pi * (m : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by positivity) (m : ℝ)
  rw [hsqrt] at hst
  have hnonneg : 0 ≤ Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  calc 2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m
      = 2 * (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
    _ ≤ Real.sqrt (2 * Real.pi) * (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
        mul_le_mul_of_nonneg_right hpi hnonneg
    _ = Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by ring
    _ ≤ (m.factorial : ℝ) := hst

-- Alternating tail bound for exp(-x) with m odd and 0 < x < m + 2
private lemma exp_neg_sub_expTruncReal_ge {m : ℕ} (hodd : Odd m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx_lt : x ≤ (m : ℝ) + 2) :
    (x ^ (m + 1) / ((m + 1).factorial : ℝ)) * (1 - x / ((m : ℝ) + 2)) ≤
      Real.exp (-x) - expTruncReal m (-x) := by
  have hsum : HasSum (fun k : ℕ => (-x) ^ k / (k.factorial : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x)
  have hsplit := (hasSum_nat_add_iff' (m + 1)).mpr hsum
  have htail_eq : ∑' k : ℕ, (-x) ^ (k + (m + 1)) / ((k + (m + 1)).factorial : ℝ) =
      Real.exp (-x) - expTruncReal m (-x) := by
    have h1 := hsplit.tsum_eq
    simpa [expTruncReal] using h1
  rw [← htail_eq]
  let f : ℕ → ℝ := fun k => (-x) ^ (k + (m + 1)) / ((k + (m + 1)).factorial : ℝ)
  have hpair_nonneg : ∀ j : ℕ, 0 ≤ f (2 * j) + f (2 * j + 1) := by
    intro j
    have heven : Even (2 * j + (m + 1)) := by
      rcases hodd with ⟨r, rfl⟩
      exact ⟨j + r + 1, by omega⟩
    have hodd' : Odd (2 * j + 1 + (m + 1)) := by
      rcases hodd with ⟨r, rfl⟩
      exact ⟨j + r + 1, by omega⟩
    simp only [f]
    rw [heven.neg_pow, hodd'.neg_pow]
    have hfac : ((2 * j + 1 + (m + 1)).factorial : ℝ) =
        ((2 * j + (m + 1) + 1 : ℕ) : ℝ) * ((2 * j + (m + 1)).factorial : ℝ) := by
      rw [show 2 * j + 1 + (m + 1) = (2 * j + (m + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, show 2 * j + 1 + (m + 1) = (2 * j + (m + 1)) + 1 by omega, pow_succ]
    have hdenom : (0 : ℝ) < ((2 * j + (m + 1) + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < ((2 * j + (m + 1)).factorial : ℝ) := by positivity
    have hle : x ≤ ((2 * j + (m + 1) + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) + 2 ≤ ((2 * j + (m + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hrew : x ^ (2 * j + (m + 1)) / ((2 * j + (m + 1)).factorial : ℝ) +
        -(x ^ (2 * j + (m + 1)) * x) / (((2 * j + (m + 1) + 1 : ℕ) : ℝ) * ((2 * j + (m + 1)).factorial : ℝ)) =
        (x ^ (2 * j + (m + 1)) / ((2 * j + (m + 1)).factorial : ℝ)) *
          (1 - x / ((2 * j + (m + 1) + 1 : ℕ) : ℝ)) := by
      field_simp [hdenom.ne', hfac_pos.ne']
      ring
    rw [hrew]
    have h1sub : 0 ≤ 1 - x / ((2 * j + (m + 1) + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hdenom]
      exact hle
    exact mul_nonneg (by positivity) h1sub
  have hsum_f : Summable f := hsplit.summable
  have hpair_ge : ∀ N : ℕ, 1 ≤ N → f 0 + f 1 ≤ ∑ k ∈ Finset.range (2 * N), f k := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      cases N with
      | zero => simp [Finset.sum_range_succ]
      | succ N =>
        rw [show 2 * (N + 1 + 1) = 2 * (N + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        linarith [ih (by omega), hpair_nonneg (N + 1)]
  have hmul2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), f k) atTop (nhds (∑' k, f k)) :=
    hsum_f.hasSum.tendsto_sum_nat.comp hmul2
  have hge_tsum : f 0 + f 1 ≤ ∑' k, f k :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hpair_ge⟩)
  have hf01 : f 0 + f 1 = (x ^ (m + 1) / ((m + 1).factorial : ℝ)) * (1 - x / ((m : ℝ) + 2)) := by
    have heven : Even (m + 1) := hodd.add_one
    have hodd' : Odd (m + 2) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
    simp only [f, zero_add, show 1 + (m + 1) = m + 2 by omega]
    rw [heven.neg_pow, hodd'.neg_pow, show m + 2 = (m + 1) + 1 by omega,
      Nat.factorial_succ (m + 1), pow_succ x (m + 1)]
    have hcast : (((m + 1 + 1) * (m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hmf : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm2, hmf]
    ring
  rw [← hf01]
  exact hge_tsum

-- Induction helper for IVT inequality: 15 * √(m + 1) < (63 / 50) ^ m for all m ≥ 19
private lemma ivt_ind_bound (m : ℕ) (hm : 19 ≤ m) :
    15 * Real.sqrt ((m : ℝ) + 1) < ((63 : ℝ) / 50) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hsq : (15 * Real.sqrt ((19 : ℝ) + 1)) ^ 2 < (((63 : ℝ) / 50) ^ 19) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg ((19 : ℝ) + 1), pow_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 50) 19]
  | succ k hk ih =>
    push_cast
    rw [pow_succ]
    have hsqrt_step : Real.sqrt ((k : ℝ) + 1 + 1) ≤ ((63 : ℝ) / 50) * Real.sqrt ((k : ℝ) + 1) := by
      have hsq : (Real.sqrt ((k : ℝ) + 1 + 1)) ^ 2 ≤ (((63 : ℝ) / 50) * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        have hkR : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      nlinarith [Real.sqrt_nonneg ((k : ℝ) + 1 + 1), Real.sqrt_nonneg ((k : ℝ) + 1)]
    nlinarith

-- For odd m ≥ 19, expTruncReal m (-m / 3) < 0
private lemma expTruncReal_neg_third_lt_zero {m : ℕ} (hodd : Odd m) (hm : 19 ≤ m) :
    expTruncReal m (-((m : ℝ) / 3)) < 0 := by
  have hx0 : 0 ≤ (m : ℝ) / 3 := by positivity
  have hx_lt : (m : ℝ) / 3 ≤ (m : ℝ) + 2 := by linarith
  have htail := exp_neg_sub_expTruncReal_ge hodd hx0 hx_lt
  suffices hlt : Real.exp (-((m : ℝ) / 3)) <
      (((m : ℝ) / 3) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (1 - ((m : ℝ) / 3) / ((m : ℝ) + 2)) by
    linarith
  have hfac := factorial_le_three_stirling (m + 1) (by omega)
  have h1sub : (2 : ℝ) / 3 ≤ 1 - ((m : ℝ) / 3) / ((m : ℝ) + 2) := by
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [le_sub_comm, div_le_iff₀ hm2]
    linarith
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hst_pos : (0 : ℝ) < 3 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  have hlower :
      (((m : ℝ) / 3) ^ (m + 1) /
        (3 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))) * (2 / 3) ≤
      (((m : ℝ) / 3) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (1 - ((m : ℝ) / 3) / ((m : ℝ) + 2)) := by
    apply mul_le_mul _ h1sub (by norm_num) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
  refine lt_of_lt_of_le ?_ hlower
  rw [mul_comm _ ((2 : ℝ) / 3), mul_div_assoc', lt_div_iff₀ hst_pos]
  suffices hgoal : 3 * Real.sqrt ((m : ℝ) + 1) * (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) <
      (2 / 3) * ((m : ℝ) / 3) ^ (m + 1) * Real.exp ((m : ℝ) / 3) by
    have hmul := mul_lt_mul_of_pos_left hgoal (Real.exp_pos (-((m : ℝ) / 3)))
    have hcancel : Real.exp (-((m : ℝ) / 3)) * ((2 / 3) * ((m : ℝ) / 3) ^ (m + 1) * Real.exp ((m : ℝ) / 3)) =
        (2 / 3) * ((m : ℝ) / 3) ^ (m + 1) := by
      have : Real.exp (-((m : ℝ) / 3)) * Real.exp ((m : ℝ) / 3) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-((m : ℝ) / 3)) * ((2 / 3) * ((m : ℝ) / 3) ^ (m + 1) * Real.exp ((m : ℝ) / 3))
          = (2 / 3) * ((m : ℝ) / 3) ^ (m + 1) * (Real.exp (-((m : ℝ) / 3)) * Real.exp ((m : ℝ) / 3)) := by ring
        _ = (2 / 3) * ((m : ℝ) / 3) ^ (m + 1) := by rw [this, mul_one]
    rw [hcancel] at hmul
    simpa [Nat.cast_add, Nat.cast_one] using hmul
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1m_pow : (((m : ℝ) + 1) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    have h1 : ((m : ℝ) + 1) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      have := Real.add_one_le_exp (1 / (m : ℝ))
      have hrew : 1 / (m : ℝ) + 1 = ((m : ℝ) + 1) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      linarith
    calc (((m : ℝ) + 1) / (m : ℝ)) ^ m
        ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by congr 1; field_simp [hm_pos.ne']
  have h1m_succ : (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) ≤ 3 := by
    rw [pow_succ]
    have hm19 : (19 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hfac1 : ((m : ℝ) + 1) / (m : ℝ) ≤ 20 / 19 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 19)]
      linarith
    have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hmul : (((m : ℝ) + 1) / (m : ℝ)) ^ m * (((m : ℝ) + 1) / (m : ℝ)) ≤ 2.72 * (20 / 19) :=
      mul_le_mul (h1m_pow.trans he_lt.le) hfac1 (by positivity) (by norm_num)
    linarith
  have he43 : (63 : ℝ) / 50 ≤ Real.exp (4 / 3 : ℝ) / 3 := by
    have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hcube : ((63 : ℝ) / 50 * 3) ^ 3 < (Real.exp (4 / 3 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc ((63 : ℝ) / 50 * 3) ^ 3 < (2.718 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    have hlt : (63 : ℝ) / 50 * 3 < Real.exp (4 / 3 : ℝ) := by
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (Real.exp_pos _).le hle 3
      linarith
    linarith
  have he_div3 : (9 : ℝ) / 10 ≤ Real.exp 1 / 3 := by
    linarith [Real.exp_one_gt_d9]
  have hind := ivt_ind_bound m hm
  have h1 : 9 * Real.sqrt ((m : ℝ) + 1) < (2 / 3) * (Real.exp 1 / 3) * (Real.exp (4 / 3 : ℝ) / 3) ^ m := by
    have hpow_ge : ((63 : ℝ) / 50) ^ m ≤ (Real.exp (4 / 3 : ℝ) / 3) ^ m :=
      pow_le_pow_left₀ (by norm_num) he43 m
    have hstep1 : (2 / 3) * ((9 : ℝ) / 10) * ((63 : ℝ) / 50) ^ m ≤
        (2 / 3) * (Real.exp 1 / 3) * (Real.exp (4 / 3 : ℝ) / 3) ^ m := by
      have hcoef : (2 / 3) * ((9 : ℝ) / 10) ≤ (2 / 3) * (Real.exp 1 / 3) := by linarith
      exact mul_le_mul hcoef hpow_ge (by positivity) (by positivity)
    linarith
  have h2 : 3 * Real.sqrt ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) <
      (2 / 3) * (Real.exp 1 / 3) * (Real.exp (4 / 3 : ℝ) / 3) ^ m := by
    have : 3 * Real.sqrt ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) ≤
        3 * Real.sqrt ((m : ℝ) + 1) * 3 :=
      mul_le_mul_of_nonneg_left h1m_succ (by positivity)
    linarith
  have hpos_fac : 0 < ((m : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have h3 := mul_lt_mul_of_pos_right h2 hpos_fac
  have hL : 3 * Real.sqrt ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) *
      ((m : ℝ) / Real.exp 1) ^ (m + 1) =
      3 * Real.sqrt ((m : ℝ) + 1) * (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp [hm_pos.ne', (Real.exp_pos 1).ne']
  have hR : (2 / 3) * (Real.exp 1 / 3) * (Real.exp (4 / 3 : ℝ) / 3) ^ m *
      ((m : ℝ) / Real.exp 1) ^ (m + 1) =
      (2 / 3) * ((m : ℝ) / 3) ^ (m + 1) * Real.exp ((m : ℝ) / 3) := by
    have hexp_split : (Real.exp (4 / 3 : ℝ)) ^ m = (Real.exp 1) ^ m * Real.exp ((m : ℝ) / 3) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [div_pow, div_pow, div_pow, hexp_split, pow_succ (Real.exp 1), pow_succ (3 : ℝ), pow_succ (m : ℝ)]
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [he_ne]
  rw [hL, hR] at h3
  exact h3

-- Induction helper for power sum bound: m^3 < 289 * (121 / 100) ^ m for all m ≥ 19
private lemma pow_sum_ind_bound (m : ℕ) (hm : 19 ≤ m) :
    ((m : ℝ) ^ 3) < 289 * ((121 : ℝ) / 100) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ ((121 : ℝ) / 100)]
    have hstep : ((k : ℝ) + 1) ^ 3 ≤ ((121 : ℝ) / 100) * (k : ℝ) ^ 3 := by
      have hkR : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 21 * (k : ℝ) ≥ 399 := by linarith
      have h2 : (21 * (k : ℝ) - 300) * (k : ℝ) ^ 2 ≥ 99 * (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith

private lemma large_m_bound (m : ℕ) (hm : 19 ≤ m) :
    ((m : ℝ) / 3) ^ (m + 2) / (m.factorial : ℝ) < ((1001 : ℝ) / 1000) ^ (-((m + 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hst := two_stirling_le_factorial m (by omega)
  have hst_pos : 0 < 2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hfac_div : ((m : ℝ) / 3) ^ (m + 2) / (m.factorial : ℝ) ≤
      ((m : ℝ) / 3) ^ (m + 2) / (2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
    div_le_div_of_nonneg_left (by positivity) hst_pos hst
  refine lt_of_le_of_lt hfac_div ?_
  have hC_pos : (0 : ℝ) < (1001 : ℝ) / 1000 := by norm_num
  rw [Real.rpow_neg hC_pos.le, Real.rpow_natCast, lt_inv_comm₀ (by positivity) (by positivity)]
  rw [inv_div, lt_div_iff₀ (by positivity)]
  have hsimp : ((m : ℝ) / 3) ^ (m + 2) * ((1001 : ℝ) / 1000) ^ (m + 1) =
      ((m : ℝ) ^ 2 / 9) * ((1001 : ℝ) / 1000) *
        ((Real.exp 1 / 3 * ((1001 : ℝ) / 1000)) ^ m * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [← mul_pow, pow_succ ((1001 : ℝ) / 1000), show m + 2 = m + 1 + 1 by omega,
      pow_succ ((m : ℝ) / 3), pow_succ ((m : ℝ) / 3)]
    have hmul : (Real.exp 1 / 3 * ((1001 : ℝ) / 1000) * ((m : ℝ) / Real.exp 1)) =
        ((m : ℝ) / 3) * ((1001 : ℝ) / 1000) := by
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he_ne]
    rw [hmul, mul_pow]
    ring
  rw [mul_comm (((1001 : ℝ) / 1000) ^ (m + 1)), hsimp]
  have hbase_pos : 0 < ((m : ℝ) / Real.exp 1) ^ m := by positivity
  suffices hgoal : ((m : ℝ) ^ 2 / 9) * ((1001 : ℝ) / 1000) *
      (Real.exp 1 / 3 * ((1001 : ℝ) / 1000)) ^ m < 2 * Real.sqrt (m : ℝ) by
    have := mul_lt_mul_of_pos_right hgoal hbase_pos
    linarith
  have hratio : Real.exp 1 / 3 * ((1001 : ℝ) / 1000) ≤ (10 : ℝ) / 11 := by
    linarith [Real.exp_one_lt_d9]
  have hpow_le : (Real.exp 1 / 3 * ((1001 : ℝ) / 1000)) ^ m ≤ ((10 : ℝ) / 11) ^ m :=
    pow_le_pow_left₀ (by positivity) hratio m
  have hstep1 : ((m : ℝ) ^ 2 / 9) * ((1001 : ℝ) / 1000) *
      (Real.exp 1 / 3 * ((1001 : ℝ) / 1000)) ^ m ≤
      ((m : ℝ) ^ 2 / (17 / 2)) * ((10 : ℝ) / 11) ^ m := by
    have hcoef : ((m : ℝ) ^ 2 / 9) * ((1001 : ℝ) / 1000) ≤ (m : ℝ) ^ 2 / (17 / 2) := by
      have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
      linarith
    exact mul_le_mul hcoef hpow_le (by positivity) (by positivity)
  refine lt_of_le_of_lt hstep1 ?_
  have hind := pow_sum_ind_bound m hm
  have hsq : ((m : ℝ) ^ 2) ^ 2 < (17 * Real.sqrt (m : ℝ) * ((11 : ℝ) / 10) ^ m) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, ← pow_mul ((11 : ℝ) / 10), mul_comm m 2, pow_mul]
    have h121 : (((11 : ℝ) / 10) ^ 2) ^ m = ((121 : ℝ) / 100) ^ m := by norm_num
    rw [h121]
    have h4 : ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) * (m : ℝ) ^ 3 := by ring
    rw [h4]
    have hmul := mul_lt_mul_of_pos_left hind hm_pos
    linarith
  have hlt1 : (m : ℝ) ^ 2 < 17 * Real.sqrt (m : ℝ) * ((11 : ℝ) / 10) ^ m := by
    have hRnn : 0 ≤ 17 * Real.sqrt (m : ℝ) * ((11 : ℝ) / 10) ^ m := by positivity
    nlinarith [sq_nonneg (m : ℝ)]
  have h1011 : ((10 : ℝ) / 11) ^ m * ((11 : ℝ) / 10) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have h2 := mul_lt_mul_of_pos_right hlt1 (by positivity : (0 : ℝ) < ((10 : ℝ) / 11) ^ m)
  have hR : 17 * Real.sqrt (m : ℝ) * ((11 : ℝ) / 10) ^ m * ((10 : ℝ) / 11) ^ m =
      17 * Real.sqrt (m : ℝ) := by
    calc 17 * Real.sqrt (m : ℝ) * ((11 : ℝ) / 10) ^ m * ((10 : ℝ) / 11) ^ m
        = 17 * Real.sqrt (m : ℝ) * (((10 : ℝ) / 11) ^ m * ((11 : ℝ) / 10) ^ m) := by ring
      _ = 17 * Real.sqrt (m : ℝ) := by rw [h1011, mul_one]
  rw [hR] at h2
  have hdiv : (m : ℝ) ^ 2 / (17 / 2) * ((10 : ℝ) / 11) ^ m =
      (2 / 17) * ((m : ℝ) ^ 2 * ((10 : ℝ) / 11) ^ m) := by ring
  rw [hdiv]
  linarith

-- Small cases helpers
private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma complex_norm_lt_of_sq_lt {z : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : z.re ^ 2 + z.im ^ 2 < b ^ 2) : ‖z‖ < b := by
  have hsq : ‖z‖ ^ 2 < b ^ 2 := by rw [complex_norm_sq_eq]; exact h
  nlinarith [norm_nonneg z]

private lemma complex_norm_le_one_of_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≤ 1) : ‖z‖ ≤ 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by rw [complex_norm_sq_eq]; linarith
  nlinarith [norm_nonneg z]

private lemma conj_pair_pow_add (a b : ℝ) (k : ℕ) :
    (⟨a, b⟩ : ℂ) ^ k + (⟨a, -b⟩ : ℂ) ^ k = ((2 * ((⟨a, b⟩ : ℂ) ^ k).re : ℝ) : ℂ) := by
  have hconj : (⟨a, -b⟩ : ℂ) = starRingEnd ℂ (⟨a, b⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [hconj, ← map_pow, Complex.add_conj]

private lemma small_n_2_to_4 {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
      ∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
  let w : ℂ := ⟨4 / 10, 5 / 10⟩
  let z : ℕ → ℂ := fun i => if i = 1 then 1 else if i = 2 then w else 0
  have hw_le : ‖w‖ ≤ 1 := complex_norm_le_one_of_sq (by norm_num [w])
  have hbound : (995 : ℝ) / 1000 ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
    have hC : (1 : ℝ) ≤ (1001 : ℝ) / 1000 := by norm_num
    have h1 : ((1001 : ℝ) / 1000) ^ (-(4 : ℝ)) ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hC (by exact_mod_cast (by omega : -(4 : ℤ) ≤ -(n : ℤ)))
    refine le_trans ?_ h1
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  refine ⟨z, by simp [z], ?_, ?_⟩
  · intro i _
    simp only [z]
    split_ifs <;> simp [hw_le]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := hk.1
    have hsum : ∑ i ∈ Icc 1 n, z i ^ k = 1 + w ^ k := by
      have hsub : Icc 1 2 ⊆ Icc 1 n := Finset.Icc_subset_Icc_right hn2
      rw [← Finset.sum_subset hsub]
      · simp [z, Finset.sum_Icc_succ_top]
      · intro i hi hni
        simp only [Finset.mem_Icc] at hi hni
        have hi1 : i ≠ 1 := by omega
        have hi2 : i ≠ 2 := by omega
        simp [z, hi1, hi2, zero_pow (by omega : k ≠ 0)]
    rw [hsum]
    refine lt_of_lt_of_le ?_ hbound
    apply complex_norm_lt_of_sq_lt (by norm_num)
    have hk5 : k ≤ 5 := by omega
    interval_cases k <;> norm_num [w, pow_succ, Complex.mul_re, Complex.mul_im]

private lemma small_n_5_to_8 {n : ℕ} (hn5 : 5 ≤ n) (hn8 : n ≤ 8) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
      ∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
  let w1 : ℂ := ⟨4 / 5, 9 / 20⟩
  let w2 : ℂ := ⟨3 / 10, 3 / 4⟩
  let z : ℕ → ℂ := fun i =>
    match i with
    | 1 => 1
    | 2 => w1
    | 3 => ⟨4 / 5, -(9 / 20)⟩
    | 4 => w2
    | 5 => ⟨3 / 10, -(3 / 4)⟩
    | _ => 0
  have hbound : (95 : ℝ) / 100 ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
    have h1 : ((1001 : ℝ) / 1000) ^ (-(8 : ℝ)) ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : -(8 : ℤ) ≤ -(n : ℤ)))
    refine le_trans ?_ h1
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  refine ⟨z, rfl, ?_, ?_⟩
  · intro i _
    rcases i with _ | _ | _ | _ | _ | _ | i
    · simp [z]
    · simp [z]
    · exact complex_norm_le_one_of_sq (by norm_num [z, w1])
    · exact complex_norm_le_one_of_sq (by norm_num [z])
    · exact complex_norm_le_one_of_sq (by norm_num [z, w2])
    · exact complex_norm_le_one_of_sq (by norm_num [z])
    · simp [z]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := hk.1
    have hsum : ∑ i ∈ Icc 1 n, z i ^ k =
        ((1 + 2 * (w1 ^ k).re + 2 * (w2 ^ k).re : ℝ) : ℂ) := by
      have hsub : Icc 1 5 ⊆ Icc 1 n := Finset.Icc_subset_Icc_right hn5
      rw [← Finset.sum_subset hsub]
      · have h5 : Icc 1 5 = {1, 2, 3, 4, 5} := by decide
        rw [h5]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
        simp only [z, one_pow]
        have hp1' : w1 ^ k + (⟨4 / 5, -(9 / 20)⟩ : ℂ) ^ k = ((2 * (w1 ^ k).re : ℝ) : ℂ) :=
          conj_pair_pow_add (4 / 5) (9 / 20) k
        have hp2' : w2 ^ k + (⟨3 / 10, -(3 / 4)⟩ : ℂ) ^ k = ((2 * (w2 ^ k).re : ℝ) : ℂ) :=
          conj_pair_pow_add (3 / 10) (3 / 4) k
        push_cast at hp1' hp2' ⊢
        linear_combination hp1' + hp2'
      · intro i hi hni
        simp only [Finset.mem_Icc] at hi hni
        rcases i with _ | _ | _ | _ | _ | _ | i
        all_goals try omega
        simp [z, zero_pow (by omega : k ≠ 0)]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ hbound
    have hk9 : k ≤ 9 := by omega
    interval_cases k <;> norm_num [w1, w2, pow_succ, Complex.mul_re, Complex.mul_im]

private lemma small_n_9_to_12 {n : ℕ} (hn9 : 9 ≤ n) (hn12 : n ≤ 12) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
      ∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
  let w1 : ℂ := ⟨-(2 / 20), 12 / 20⟩
  let w2 : ℂ := ⟨18 / 20, 6 / 20⟩
  let w3 : ℂ := ⟨11 / 20, 13 / 20⟩
  let w4 : ℂ := ⟨4 / 20, 13 / 20⟩
  let z : ℕ → ℂ := fun i =>
    match i with
    | 1 => 1
    | 2 => w1
    | 3 => ⟨-(2 / 20), -(12 / 20)⟩
    | 4 => w2
    | 5 => ⟨18 / 20, -(6 / 20)⟩
    | 6 => w3
    | 7 => ⟨11 / 20, -(13 / 20)⟩
    | 8 => w4
    | 9 => ⟨4 / 20, -(13 / 20)⟩
    | _ => 0
  have hbound : (90 : ℝ) / 100 ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
    have h1 : ((1001 : ℝ) / 1000) ^ (-(12 : ℝ)) ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : -(12 : ℤ) ≤ -(n : ℤ)))
    refine le_trans ?_ h1
    rw [show (-(12 : ℝ)) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  refine ⟨z, rfl, ?_, ?_⟩
  · intro i _
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · simp [z]
    · simp [z]
    · exact complex_norm_le_one_of_sq (by norm_num [z, w1])
    · exact complex_norm_le_one_of_sq (by norm_num [z])
    · exact complex_norm_le_one_of_sq (by norm_num [z, w2])
    · exact complex_norm_le_one_of_sq (by norm_num [z])
    · exact complex_norm_le_one_of_sq (by norm_num [z, w3])
    · exact complex_norm_le_one_of_sq (by norm_num [z])
    · exact complex_norm_le_one_of_sq (by norm_num [z, w4])
    · exact complex_norm_le_one_of_sq (by norm_num [z])
    · simp [z]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := hk.1
    have hsum : ∑ i ∈ Icc 1 n, z i ^ k =
        ((1 + 2 * (w1 ^ k).re + 2 * (w2 ^ k).re + 2 * (w3 ^ k).re + 2 * (w4 ^ k).re : ℝ) : ℂ) := by
      have hsub : Icc 1 9 ⊆ Icc 1 n := Finset.Icc_subset_Icc_right hn9
      rw [← Finset.sum_subset hsub]
      · have h9 : Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
        rw [h9]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
        simp only [z, one_pow]
        have hp1 : w1 ^ k + (⟨-(2 / 20), -(12 / 20)⟩ : ℂ) ^ k = ((2 * (w1 ^ k).re : ℝ) : ℂ) :=
          conj_pair_pow_add (-(2 / 20)) (12 / 20) k
        have hp2 : w2 ^ k + (⟨18 / 20, -(6 / 20)⟩ : ℂ) ^ k = ((2 * (w2 ^ k).re : ℝ) : ℂ) :=
          conj_pair_pow_add (18 / 20) (6 / 20) k
        have hp3 : w3 ^ k + (⟨11 / 20, -(13 / 20)⟩ : ℂ) ^ k = ((2 * (w3 ^ k).re : ℝ) : ℂ) :=
          conj_pair_pow_add (11 / 20) (13 / 20) k
        have hp4 : w4 ^ k + (⟨4 / 20, -(13 / 20)⟩ : ℂ) ^ k = ((2 * (w4 ^ k).re : ℝ) : ℂ) :=
          conj_pair_pow_add (4 / 20) (13 / 20) k
        push_cast at hp1 hp2 hp3 hp4 ⊢
        linear_combination hp1 + hp2 + hp3 + hp4
      · intro i hi hni
        simp only [Finset.mem_Icc] at hi hni
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
        all_goals try omega
        simp [z, zero_pow (by omega : k ≠ 0)]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ hbound
    have hk13 : k ≤ 13 := by omega
    interval_cases k <;> norm_num [w1, w2, w3, w4, pow_succ, Complex.mul_re, Complex.mul_im]

private lemma expTruncReal_continuous (m : ℕ) : Continuous (expTruncReal m) := by
  unfold expTruncReal
  induction (Finset.range (m + 1)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((continuous_pow a).div_const _).add ih

private lemma expTruncReal_has_root_of_neg {m : ℕ} {B : ℝ} (hB : 0 < B)
    (hneg : expTruncReal m (-B) < 0) :
    ∃ w₀ : ℝ, -B < w₀ ∧ w₀ < 0 ∧ expTruncReal m w₀ = 0 := by
  have hcont : ContinuousOn (expTruncReal m) (Set.Icc (-B) 0) :=
    (expTruncReal_continuous m).continuousOn
  have h0 : expTruncReal m 0 = 1 := by
    unfold expTruncReal
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  have hmem : (0 : ℝ) ∈ Set.Icc (expTruncReal m (-B)) (expTruncReal m 0) := ⟨hneg.le, by linarith⟩
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := intermediate_value_Icc (by linarith : -B ≤ 0) hcont hmem
  refine ⟨w₀, ?_, ?_, hw₀_eq⟩
  · exact lt_of_le_of_ne hw₀_mem.1 (fun h => by rw [h, hw₀_eq] at hneg; linarith)
  · exact lt_of_le_of_ne hw₀_mem.2 (fun h => by rw [h, h0] at hw₀_eq; linarith)

private lemma small_expTrunc_case {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hnm : n ≤ m + 1)
    {B : ℝ} (hB1 : 1 ≤ B) (hneg : expTruncReal m (-B) < 0)
    (hBbound : B ^ (m + 2) / (m.factorial : ℝ) < ((1001 : ℝ) / 1000) ^ (-((m + 1 : ℕ) : ℝ))) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
      ∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) := by
  have hroot := expTruncReal_has_root_of_neg (by linarith : 0 < B) hneg
  obtain ⟨z, hz1, hz_le, hzero, hm1, hm2⟩ := exists_from_expTrunc_root hm hmn hnm (by linarith) hroot
  have hC_mono : ((1001 : ℝ) / 1000) ^ (-((m + 1 : ℕ) : ℝ)) ≤ ((1001 : ℝ) / 1000) ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : -((m + 1 : ℕ) : ℤ) ≤ -(n : ℤ)))
  have hBpow : B ^ (m + 1) / (m.factorial : ℝ) ≤ B ^ (m + 2) / (m.factorial : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_right₀ hB1 (by omega)
  refine ⟨z, hz1, hz_le, ?_⟩
  intro k hk
  simp only [Finset.mem_Icc] at hk
  by_cases hkm : k ≤ m
  · rw [hzero k (Finset.mem_Icc.mpr ⟨hk.1, hkm⟩), norm_zero]
    positivity
  · by_cases hkm1 : k = m + 1
    · subst hkm1
      exact lt_of_le_of_lt (hm1.trans hBpow) (lt_of_lt_of_le hBbound hC_mono)
    · have hkm2 : k = m + 2 := by omega
      subst hkm2
      exact lt_of_le_of_lt hm2 (lt_of_lt_of_le hBbound hC_mono)

end Erdos973LeOneProof

/--
Erdős proved (as described on p.35 of [Tu84b]) that such a sequence does exist with
$\lvert z_i\rvert\leq 1$. Indeed, Erdős' construction gives a value of $C\approx 1.32$.
-/
theorem erdos_973.variants.le_one :
    ∃ C : ℝ, C > 1 ∧
      ∀ n : ℕ, n ≥ 2 → ∃ z : ℕ → ℂ,
        z 1 = 1 ∧
        (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
        (∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < C ^ (-(n : ℝ))) := by
  refine ⟨(1001 : ℝ) / 1000, by norm_num, ?_⟩
  intro n hn
  by_cases h4 : n ≤ 4
  · exact small_n_2_to_4 hn h4
  by_cases h8 : n ≤ 8
  · exact small_n_5_to_8 (by omega) h8
  by_cases h12 : n ≤ 12
  · exact small_n_9_to_12 (by omega) h12
  by_cases h14 : n ≤ 14
  · refine small_expTrunc_case (m := 13) (by omega) (by omega) (by omega) (B := 112 / 25) (by norm_num) ?_ ?_
    · norm_num [expTruncReal, Finset.sum_range_succ, Nat.factorial]
    · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num [Nat.factorial]
  by_cases h16 : n ≤ 16
  · refine small_expTrunc_case (m := 15) (by omega) (by omega) (by omega) (B := 51 / 10) (by norm_num) ?_ ?_
    · norm_num [expTruncReal, Finset.sum_range_succ, Nat.factorial]
    · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num [Nat.factorial]
  by_cases h18 : n ≤ 18
  · refine small_expTrunc_case (m := 17) (by omega) (by omega) (by omega) (B := 57 / 10) (by norm_num) ?_ ?_
    · norm_num [expTruncReal, Finset.sum_range_succ, Nat.factorial]
    · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num [Nat.factorial]
  -- General case: n ≥ 19
  set m := if Odd n then n else n - 1
  have hm_odd : Odd m := by
    by_cases h : Odd n
    · simp [m, h]
    · simp only [m, h, ite_false]
      have hev : Even n := Nat.not_odd_iff_even.mp h
      rcases hev with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
  have hm19 : 19 ≤ m := by
    by_cases h : Odd n
    · simp only [m, h, ite_true]; omega
    · simp only [m, h, ite_false]
      have hev : Even n := Nat.not_odd_iff_even.mp h
      rcases hev with ⟨r, hr⟩
      omega
  have hmn : m ≤ n := by
    by_cases h : Odd n <;> simp only [m, h, ite_true, ite_false] <;> omega
  have hnm : n ≤ m + 1 := by
    by_cases h : Odd n <;> simp only [m, h, ite_true, ite_false] <;> omega
  have hB1 : (1 : ℝ) ≤ (m : ℝ) / 3 := by
    have : (19 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm19
    linarith
  exact small_expTrunc_case (m := m) (by omega) hmn hnm hB1
    (expTruncReal_neg_third_lt_zero hm_odd hm19) (large_m_bound m hm19)

end Erdos973

#print axioms Erdos973.erdos_973.variants.le_one
