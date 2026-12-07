import Mathlib

open Polynomial
open scoped Real

namespace Erdos990

open scoped Classical in
/--
The number of roots of `f`, counted with multiplicity, whose argument lies in `I`. The argument
is normalised to `[0, 2π)`.
-/
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

/--
For $f = a_0 + \cdots + a_dx^d$, the quantity
$M=\frac{\lvert a_0\rvert+\cdots +\lvert a_d\rvert}{(\lvert a_0\rvert\lvert a_d\rvert)^{1/2}}$.
-/
noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

section Erdos990CounterexampleProof

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  exact map_sum (Polynomial.lcoeff R n) f s

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hprod_nonneg (hfa.trans hfga)

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_real s (fun _ => (1 : ℝ)) f (fun _ _ => by norm_num) hf

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_real s f (fun _ => (1 : ℝ)) h0 h1

private lemma descPochhammer_monic (k : ℕ) : (descPochhammer ℝ k).Monic := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma lagrange_coeff_top {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : Function.Injective d)
    (P : ℝ[X]) (hP : P.natDegree ≤ m) :
    ∑ j : Fin (m + 1),
      (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ * P.eval (d j : ℝ) =
      P.coeff m := by
  let v : Fin (m + 1) → ℝ := fun i => (d i : ℝ)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (m + 1))) := by
    intro i _ j _ hij
    exact hd (Nat.cast_injective hij)
  have hdeg : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  have hinterp := Lagrange.eq_interpolate hv hdeg
  have hcoeff := congrArg (fun q : ℝ[X] => q.coeff m) hinterp
  rw [Lagrange.interpolate_apply, coeff_finset_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]
  congr 1
  have hbasis : Lagrange.basis Finset.univ v j =
      Polynomial.C (∏ i ∈ Finset.univ.erase j, (v j - v i))⁻¹ *
        ∏ i ∈ Finset.univ.erase j, (X - Polynomial.C (v i)) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib]
    rw [← map_prod, Finset.prod_inv_distrib]
  rw [hbasis, Polynomial.coeff_C_mul]
  have hmonic : (∏ i ∈ Finset.univ.erase j, (X - Polynomial.C (v i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (v i)
  have hnd : (∏ i ∈ Finset.univ.erase j, (X - Polynomial.C (v i))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (v i)]
    simp
  have htop : (∏ i ∈ Finset.univ.erase j, (X - Polynomial.C (v i))).coeff m = 1 := by
    have hmc := hmonic.coeff_natDegree
    rwa [hnd] at hmc
  rw [htop, mul_one]

private lemma descPochhammer_eval_nat (n k : ℕ) :
    (descPochhammer ℝ k).eval (n : ℝ) = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
    · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

private lemma choose_eq_eval_descPochhammer (n k : ℕ) :
    (n.choose k : ℝ) = ((k.factorial : ℝ)⁻¹) * (descPochhammer ℝ k).eval (n : ℝ) := by
  rw [descPochhammer_eval_nat]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnat : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  rw [hnat, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma sum_a_choose_zero {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : Function.Injective d)
    (k : ℕ) (hk : k < m) :
    ∑ j : Fin (m + 1),
      (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ * (d j).choose k = 0 := by
  have hP : (descPochhammer ℝ k).natDegree ≤ m := by
    rw [descPochhammer_natDegree]; omega
  have hlag := lagrange_coeff_top d hd (descPochhammer ℝ k) hP
  have hcm : (descPochhammer ℝ k).coeff m = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega)
  rw [hcm] at hlag
  calc ∑ j : Fin (m + 1),
        (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ * ((d j).choose k : ℝ)
      = ∑ j : Fin (m + 1),
        (k.factorial : ℝ)⁻¹ *
          ((∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ *
            (descPochhammer ℝ k).eval (d j : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [choose_eq_eval_descPochhammer]; ring
    _ = (k.factorial : ℝ)⁻¹ *
        ∑ j : Fin (m + 1),
          (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ *
            (descPochhammer ℝ k).eval (d j : ℝ) := by rw [← Finset.mul_sum]
    _ = 0 := by rw [hlag, mul_zero]

private lemma sum_a_choose_top {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : Function.Injective d) :
    ∑ j : Fin (m + 1),
      (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ * (d j).choose m =
      (m.factorial : ℝ)⁻¹ := by
  have hP : (descPochhammer ℝ m).natDegree ≤ m := by rw [descPochhammer_natDegree]
  have hlag := lagrange_coeff_top d hd (descPochhammer ℝ m) hP
  have hcm : (descPochhammer ℝ m).coeff m = 1 := by
    have hnd : (descPochhammer ℝ m).natDegree = m := descPochhammer_natDegree ℝ m
    have hmonic := descPochhammer_monic m
    have hcoeff := hmonic.coeff_natDegree
    rwa [hnd] at hcoeff
  rw [hcm] at hlag
  calc ∑ j : Fin (m + 1),
        (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ * ((d j).choose m : ℝ)
      = (m.factorial : ℝ)⁻¹ *
        ∑ j : Fin (m + 1),
          (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹ *
            (descPochhammer ℝ m).eval (d j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [choose_eq_eval_descPochhammer]; ring
    _ = (m.factorial : ℝ)⁻¹ := by rw [hlag, mul_one]

private lemma rootMultiplicity_eq_of_taylor {f : ℂ[X]} (hf : f ≠ 0) (x : ℂ) (m : ℕ)
    (h0 : ∀ k < m, (Polynomial.taylor x f).coeff k = 0)
    (hm : (Polynomial.taylor x f).coeff m ≠ 0) :
    f.rootMultiplicity x = m := by
  have hcomp : Polynomial.taylor x f = f.comp (X + C x) := rfl
  have hdvd : (X - C x) ^ m ∣ f := by
    have hXm : (X : ℂ[X]) ^ m ∣ Polynomial.taylor x f := by
      rw [Polynomial.X_pow_dvd_iff]
      exact h0
    rcases hXm with ⟨q, hq⟩
    refine ⟨q.comp (X - C x), ?_⟩
    have h1 := congrArg (fun p : ℂ[X] => p.comp (X - C x)) hq
    simp only [hcomp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp,
      Polynomial.pow_comp] at h1
    exact h1
  have hndvd : ¬ (X - C x) ^ (m + 1) ∣ f := by
    intro h
    rcases h with ⟨q, hq⟩
    have h1 := congrArg (fun p : ℂ[X] => p.comp (X + C x)) hq
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right] at h1
    have hXm1 : (X : ℂ[X]) ^ (m + 1) ∣ Polynomial.taylor x f := ⟨q.comp (X + C x), h1⟩
    rw [Polynomial.X_pow_dvd_iff] at hXm1
    exact hm (hXm1 m (Nat.lt_succ_self m))
  have hge : m ≤ f.rootMultiplicity x := (Polynomial.le_rootMultiplicity_iff hf).2 hdvd
  have hlt : f.rootMultiplicity x < m + 1 := by
    by_contra hle
    push Not at hle
    exact hndvd ((Polynomial.le_rootMultiplicity_iff hf).1 hle)
  omega

private lemma exists_K_bound (m B : ℕ) (hB : 1 ≤ B) :
    ∃ K : ℕ, 50 ≤ K ∧
      (2 * ((K * B ^ (m - 1) : ℕ) : ℝ)) ^ m ≤ ((50 : ℝ) / 49) ^ K := by
  have h1 : (1 : ℝ) < (50 : ℝ) / 49 := by norm_num
  have htend := tendsto_pow_const_div_const_pow_of_one_lt m h1
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hCpos : 0 < (2 * (B ^ (m - 1) : ℝ)) ^ m := by positivity
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr hCpos))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  set K := max N 50
  refine ⟨K, le_max_right _ _, ?_⟩
  have hK : (K : ℝ) ^ m / ((50 : ℝ) / 49) ^ K < ((2 * (B ^ (m - 1) : ℝ)) ^ m)⁻¹ :=
    hN K (le_max_left _ _)
  have hpowpos : (0 : ℝ) < ((50 : ℝ) / 49) ^ K := by positivity
  rw [div_lt_iff₀ hpowpos] at hK
  have hmul : (2 * (B ^ (m - 1) : ℝ)) ^ m * (K : ℝ) ^ m < ((50 : ℝ) / 49) ^ K := by
    have := mul_lt_mul_of_pos_left hK hCpos
    rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this
  have hrew : (2 * (((K * B ^ (m - 1) : ℕ) : ℝ))) ^ m =
      (2 * (B ^ (m - 1) : ℝ)) ^ m * (K : ℝ) ^ m := by
    push_cast
    rw [← mul_pow]
    congr 1
    ring
  rw [hrew]
  exact hmul.le

private lemma bernoulli_inv_bound (m B : ℕ) (hB : 50 * m ≤ B) (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ m) :
    ((B : ℝ) / ((B : ℝ) - 1)) ^ k ≤ (50 : ℝ) / 49 := by
  have hBpos : (1 : ℝ) < (B : ℝ) := by
    have : 50 ≤ B := by omega
    exact_mod_cast (by omega : 1 < B)
  have hBm1 : (0 : ℝ) < (B : ℝ) - 1 := sub_pos.mpr hBpos
  have hstep : 1 - (k : ℝ) * ((1 : ℝ) / (B : ℝ)) ≤ (1 - (1 : ℝ) / (B : ℝ)) ^ k := by
    have h1le : (1 : ℝ) / (B : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hBpos.le
    have hbern := one_add_mul_le_pow (a := -((1 : ℝ) / (B : ℝ))) (by linarith) k
    simpa [sub_eq_add_neg, mul_neg] using hbern
  have hkB : (k : ℝ) * ((1 : ℝ) / (B : ℝ)) ≤ (1 : ℝ) / 50 := by
    have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    have hB_ge : (50 : ℝ) * (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hBpos' : (0 : ℝ) < (B : ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hBpos' (by norm_num : (0 : ℝ) < 50)]
    nlinarith
  have h49 : (49 : ℝ) / 50 ≤ (1 - (1 : ℝ) / (B : ℝ)) ^ k := by linarith
  have hrew : (1 - (1 : ℝ) / (B : ℝ)) ^ k = (((B : ℝ) / ((B : ℝ) - 1)) ^ k)⁻¹ := by
    rw [← inv_pow, inv_div]
    congr 1
    field_simp [hBpos.ne', hBm1.ne']
  rw [hrew] at h49
  have hpos_rhs : (0 : ℝ) < ((B : ℝ) / ((B : ℝ) - 1)) ^ k := by positivity
  rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 49 / 50) hpos_rhs] at h49
  simpa [inv_div] using h49

private lemma taylor_coeff_lacunary {m : ℕ} (d : Fin (m + 1) → ℕ) (a : Fin (m + 1) → ℝ)
    (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    (Polynomial.taylor ((r⁻¹ : ℝ) : ℂ)
      (∑ j : Fin (m + 1), Polynomial.monomial (d j) ((a j * r ^ (d j) : ℝ) : ℂ))).coeff k =
      ((r ^ k * ∑ j : Fin (m + 1), a j * ((d j).choose k : ℝ) : ℝ) : ℂ) := by
  rw [map_sum, coeff_finset_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
  by_cases hkj : k ≤ d j
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hpow : (r : ℂ) ^ (d j) * ((r : ℂ)⁻¹) ^ (d j - k) = (r : ℂ) ^ k := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hrC), ← pow_add, Nat.add_sub_cancel' hkj]
    calc ((d j).choose k : ℂ) * ((a j : ℂ) * (r : ℂ) ^ d j) * ((r : ℂ)⁻¹) ^ (d j - k)
        = (a j : ℂ) * ((d j).choose k : ℂ) * ((r : ℂ) ^ d j * ((r : ℂ)⁻¹) ^ (d j - k)) := by ring
      _ = (r : ℂ) ^ k * ((a j : ℂ) * ((d j).choose k : ℂ)) := by rw [hpow]; ring
  · have hch : (d j).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]

private lemma middle_ratio_bound {m B D : ℕ} (hm2 : 2 ≤ m) (hB_def : B = 50 * m)
    (hD_ge : 50 * B ^ (m - 1) ≤ D)
    (d : Fin (m + 1) → ℕ)
    (hd_strict : StrictMono d)
    (hd0 : d 0 = 0)
    (hdm : d ⟨m, Nat.lt_succ_self m⟩ = D)
    (hd_mid : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → d j = B ^ j.val)
    (j : Fin (m + 1))
    (hj : j ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨m, Nat.lt_succ_self m⟩) :
    (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ)) /
      (∏ i ∈ Finset.univ.erase j, |(d j : ℝ) - (d i : ℝ)|) ≤
      if j.val = 1 then ((50 : ℝ) / 49) ^ 2
      else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1) := by
  let midSet : Finset (Fin (m + 1)) :=
    (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨m, Nat.lt_succ_self m⟩
  have hB2 : 2 ≤ B := by omega
  have hjm : j ≠ ⟨m, Nat.lt_succ_self m⟩ := (Finset.mem_erase.mp hj).1
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hj0' : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
  have hjm' : j.val < m := lt_of_le_of_ne (Fin.is_le j) (fun h => hjm (Fin.ext h))
  have hdj_eq : d j = B ^ j.val := hd_mid j hj0' hjm'
  have hdj_le : d j ≤ B ^ (m - 1) := by
    rw [hdj_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hdj_pos_nat : 0 < d j := by rw [hdj_eq]; exact pow_pos (by omega) _
  have hratio_aj :
      (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ)) /
        (∏ i ∈ Finset.univ.erase j, |(d j : ℝ) - (d i : ℝ)|) =
      ((D : ℝ) / ((D : ℝ) - (d j : ℝ))) *
        ∏ i ∈ midSet.erase j, (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| := by
    have hnum : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ) =
        (d j : ℝ) * ((D : ℝ) * ∏ i ∈ midSet.erase j, (d i : ℝ)) := by
      have hmmem0 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
      have h1 : Finset.univ.erase (0 : Fin (m + 1)) = insert ⟨m, Nat.lt_succ_self m⟩ midSet :=
        (Finset.insert_erase hmmem0).symm
      rw [h1, Finset.prod_insert (Finset.notMem_erase _ _), hdm,
        ← Finset.mul_prod_erase midSet _ hj]
      ring
    have hden : ∏ i ∈ Finset.univ.erase j, |(d j : ℝ) - (d i : ℝ)| =
        (d j : ℝ) * (((D : ℝ) - (d j : ℝ)) * ∏ i ∈ midSet.erase j, |(d j : ℝ) - (d i : ℝ)|) := by
      have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩
      have hmmem : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ (Finset.univ.erase j).erase 0 :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ _⟩⟩
      have hset : ((Finset.univ.erase j).erase 0).erase ⟨m, Nat.lt_succ_self m⟩ = midSet.erase j := by
        ext i; simp only [midSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [← Finset.mul_prod_erase _ _ h0mem, ← Finset.mul_prod_erase _ _ hmmem, hset,
        hd0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _), hdm]
      have hdj_lt_D : (d j : ℝ) < (D : ℝ) := Nat.cast_lt.mpr (by omega)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdj_lt_D.le)]
    rw [hnum, hden]
    have hdj_ne : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdj_pos_nat.ne'
    rw [mul_div_mul_left _ _ hdj_ne, mul_div_mul_comm, Finset.prod_div_distrib]
  rw [hratio_aj]
  have hD_fac : (D : ℝ) / ((D : ℝ) - (d j : ℝ)) ≤ (50 : ℝ) / 49 := by
    have h50 : (50 : ℝ) * (d j : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 50 * d j ≤ D by omega)
    have hdj_posR : (0 : ℝ) < (d j : ℝ) := Nat.cast_pos.mpr hdj_pos_nat
    have hsub : (0 : ℝ) < (D : ℝ) - (d j : ℝ) := by linarith
    rw [div_le_div_iff₀ hsub (by norm_num : (0 : ℝ) < 49)]
    linarith
  have hsplit : ∏ i ∈ midSet.erase j, (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| =
      (∏ i ∈ (midSet.erase j).filter (fun i => i < j), (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|) *
      (∏ i ∈ (midSet.erase j).filter (fun i => ¬ i < j), (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|) :=
    (Finset.prod_filter_mul_prod_filter_not (midSet.erase j) (fun i => i < j) _).symm
  have hupper : ∏ i ∈ (midSet.erase j).filter (fun i => ¬ i < j),
      (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| ≤ (50 : ℝ) / 49 := by
    have hle1 : ∏ i ∈ (midSet.erase j).filter (fun i => ¬ i < j),
        (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| ≤
        ∏ _i ∈ (midSet.erase j).filter (fun i => ¬ i < j), ((B : ℝ) / ((B : ℝ) - 1)) := by
      apply prod_le_prod_real
      · intro i _; positivity
      · intro i hi
        have hi_mem := (Finset.mem_filter.mp hi).1
        have hi_notlt := (Finset.mem_filter.mp hi).2
        have hij_ne : i ≠ j := (Finset.mem_erase.mp hi_mem).1
        have hji : j < i := lt_of_le_of_ne (not_lt.mp hi_notlt) hij_ne.symm
        have hi_mid := (Finset.mem_erase.mp hi_mem).2
        have hi0' : 0 < i.val := Nat.pos_of_ne_zero (fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi_mid).2).1 (Fin.ext h))
        have him' : i.val < m := lt_of_le_of_ne (Fin.is_le i) (fun h =>
          (Finset.mem_erase.mp hi_mid).1 (Fin.ext h))
        have hdi_eq : d i = B ^ i.val := hd_mid i hi0' him'
        have hBdj_le : B * d j ≤ d i := by
          rw [hdj_eq, hdi_eq, ← pow_succ']
          exact Nat.pow_le_pow_right (by omega) hji
        have hdi_gt : (d j : ℝ) < (d i : ℝ) := Nat.cast_lt.mpr (hd_strict hji)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdi_gt.le)]
        have hBsub : (0 : ℝ) < (B : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
          linarith
        have hBdj_leR : (B : ℝ) * (d j : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hBdj_le
        rw [div_le_div_iff₀ (sub_pos.mpr hdi_gt) hBsub]
        nlinarith
    rw [Finset.prod_const] at hle1
    refine hle1.trans (bernoulli_inv_bound m B (by omega) (by omega) _ ?_)
    calc ((midSet.erase j).filter (fun i => ¬ i < j)).card
        ≤ (midSet.erase j).card := Finset.card_filter_le _ _
      _ ≤ midSet.card := Finset.card_erase_le
      _ ≤ (Finset.univ.erase (0 : Fin (m + 1))).card := Finset.card_erase_le
      _ = m := by simp
  have hlower_each : ∀ i ∈ (midSet.erase j).filter (fun i => i < j),
      (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| ≤ 1 / ((B : ℝ) - 1) := by
    intro i hi
    have hi_mem := (Finset.mem_filter.mp hi).1
    have hij : i < j := (Finset.mem_filter.mp hi).2
    have hi_mid := (Finset.mem_erase.mp hi_mem).2
    have hi0' : 0 < i.val := Nat.pos_of_ne_zero (fun h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi_mid).2).1 (Fin.ext h))
    have him' : i.val < m := lt_of_le_of_ne (Fin.is_le i) (fun h =>
      (Finset.mem_erase.mp hi_mid).1 (Fin.ext h))
    have hdi_eq : d i = B ^ i.val := hd_mid i hi0' him'
    have hBdi_le : B * d i ≤ d j := by
      rw [hdi_eq, hdj_eq, ← pow_succ']
      exact Nat.pow_le_pow_right (by omega) hij
    have hdj_gt : (d i : ℝ) < (d j : ℝ) := Nat.cast_lt.mpr (hd_strict hij)
    rw [abs_of_nonneg (sub_nonneg.mpr hdj_gt.le)]
    have hBsub : (0 : ℝ) < (B : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      linarith
    have hBdi_leR : (B : ℝ) * (d i : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hBdi_le
    rw [div_le_div_iff₀ (sub_pos.mpr hdj_gt) hBsub]
    nlinarith
  have hinv_B_le1 : 1 / ((B : ℝ) - 1) ≤ 1 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
    rw [div_le_one (by linarith)]
    linarith
  rw [hsplit]
  split_ifs with hj1
  · have hempty : (midSet.erase j).filter (fun i => i < j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi
      have hi_mid := (Finset.mem_erase.mp hi).2
      have hi0' : 0 < i.val := Nat.pos_of_ne_zero (fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi_mid).2).1 (Fin.ext h))
      change ¬ (i.val < j.val)
      omega
    rw [hempty, Finset.prod_empty, one_mul, sq]
    exact mul_le_mul hD_fac hupper (by positivity) (by norm_num)
  · have h1_mem : (⟨1, by omega⟩ : Fin (m + 1)) ∈ (midSet.erase j).filter (fun i => i < j) := by
      simp only [Finset.mem_filter, Finset.mem_erase, midSet, Finset.mem_univ, and_true, Fin.lt_def]
      refine ⟨⟨fun h => hj1 (congrArg Fin.val h).symm,
        fun h => by have := congrArg Fin.val h; simp at this; omega,
        fun h => by have := congrArg Fin.val h; simp at this⟩, by omega⟩
    have hBsub_pos : (0 : ℝ) < (B : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      linarith
    have hBsub_nonneg : (0 : ℝ) ≤ 1 / ((B : ℝ) - 1) := div_nonneg (by norm_num) hBsub_pos.le
    have hlower_le : ∏ i ∈ (midSet.erase j).filter (fun i => i < j),
        (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| ≤ 1 / ((B : ℝ) - 1) := by
      rw [← Finset.mul_prod_erase _ _ h1_mem]
      have hrest : ∏ i ∈ ((midSet.erase j).filter (fun i => i < j)).erase ⟨1, by omega⟩,
          (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)| ≤ 1 := by
        apply prod_le_one_real
        · intro i _; positivity
        · intro i hi
          exact (hlower_each i (Finset.mem_erase.mp hi).2).trans hinv_B_le1
      have h1_le := hlower_each ⟨1, by omega⟩ h1_mem
      calc (d ⟨1, by omega⟩ : ℝ) / |(d j : ℝ) - (d ⟨1, by omega⟩ : ℝ)| *
            ∏ i ∈ ((midSet.erase j).filter (fun i => i < j)).erase ⟨1, by omega⟩,
              (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|
          ≤ (1 / ((B : ℝ) - 1)) * 1 :=
            mul_le_mul h1_le hrest (by positivity) hBsub_nonneg
        _ = 1 / ((B : ℝ) - 1) := mul_one _
    have hprod_le : (∏ i ∈ (midSet.erase j).filter (fun i => i < j), (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|) *
        (∏ i ∈ (midSet.erase j).filter (fun i => ¬ i < j), (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|) ≤
        (1 / ((B : ℝ) - 1)) * ((50 : ℝ) / 49) :=
      mul_le_mul hlower_le hupper (by positivity) hBsub_nonneg
    calc ((D : ℝ) / ((D : ℝ) - (d j : ℝ))) *
          ((∏ i ∈ (midSet.erase j).filter (fun i => i < j), (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|) *
           (∏ i ∈ (midSet.erase j).filter (fun i => ¬ i < j), (d i : ℝ) / |(d j : ℝ) - (d i : ℝ)|))
        ≤ ((50 : ℝ) / 49) * ((1 / ((B : ℝ) - 1)) * ((50 : ℝ) / 49)) :=
          mul_le_mul hD_fac hprod_le (by positivity) (by norm_num)
      _ = ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1) := by ring

private lemma final_M_ineq {a0 s : ℝ} (ha0 : 0 < a0) (hs : s ≤ (6 / 5 : ℝ) * a0) :
    (3 * a0 + s) / (Real.sqrt 2 * a0) < 3 := by
  have hden_pos : 0 < Real.sqrt 2 * a0 := by positivity
  rw [div_lt_iff₀ hden_pos]
  have hsqrt2 : (21 : ℝ) / 15 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith

private lemma mid_sum_const_bound {m B : ℕ} (hm2 : 2 ≤ m) (hB_def : B = 50 * m)
    {c : ℕ} (hc : c ≤ m - 1) :
    ((50 : ℝ) / 49) * (((50 : ℝ) / 49) ^ 2 + (c : ℝ) * (((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1))) ≤
      (6 / 5 : ℝ) := by
  have hBsub_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 100 ≤ B by omega)
    linarith
  have hcard_le : (c : ℝ) ≤ (m : ℝ) - 1 := by
    have hcR : (c : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcR
  have hfrac_le : (c : ℝ) / ((B : ℝ) - 1) ≤ (1 : ℝ) / 49 := by
    rw [div_le_div_iff₀ hBsub_pos (by norm_num : (0 : ℝ) < 49)]
    have hB_eq : (B : ℝ) = 50 * (m : ℝ) := by exact_mod_cast hB_def
    have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  have hrew : (c : ℝ) * (((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1)) =
      ((50 : ℝ) / 49) ^ 2 * ((c : ℝ) / ((B : ℝ) - 1)) := by ring
  rw [hrew]
  nlinarith

end Erdos990CounterexampleProof

/--
An internal OpenAI model (see [APSSV26b]) has disproved the conjecture, constructing, for every
$n\geq 1$, a polynomial $f$ with $n$ non-zero coefficients such that $M<3$ and with a positive real
zero of multiplicity $n-1$.
-/
theorem erdos_990.variants.counterexample :
    ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1, by simp, ?_, ?_, 1, by norm_num, ?_⟩
    · have hsupp : (1 : ℂ[X]).support = {0} := by
        ext k
        simp only [Polynomial.mem_support_iff, Finset.mem_singleton]
        rcases k with _ | k <;> simp [Polynomial.coeff_one]
      rw [hsupp]
      decide
    · unfold M
      norm_num
    · rw [Polynomial.rootMultiplicity_eq_zero_iff]
      intro h
      simp [Polynomial.IsRoot] at h
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨X - C (1 : ℂ), by simp, ?_, ?_, 1, by norm_num, ?_⟩
    · have hsupp : (X - C (1 : ℂ)).support = {0, 1} := by
        ext k
        simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
          Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        rcases k with _ | _ | k
        · simp
        · simp
        · simp
      rw [hsupp]
      decide
    · unfold M
      have hnd : (X - C (1 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C (1 : ℂ)
      have hlc : (X - C (1 : ℂ)).leadingCoeff = 1 := (Polynomial.monic_X_sub_C (1 : ℂ)).leadingCoeff
      have hc0 : (X - C (1 : ℂ)).coeff 0 = -1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
        ring
      have hc1 : (X - C (1 : ℂ)).coeff 1 = 1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
        simp
      rw [hnd, hlc, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
      norm_num
    · simpa using (Polynomial.rootMultiplicity_X_sub_C_self (x := (1 : ℂ)))
  -- Main case: n ≥ 3
  set m := n - 1 with hm_def
  have hm2 : 2 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  set B := 50 * m with hB_def
  have hB1 : 1 ≤ B := by omega
  obtain ⟨K, hK50, hKbound⟩ := exists_K_bound m B hB1
  set D := K * B ^ (m - 1) with hD_def
  have hBm1_pos : 0 < B ^ (m - 1) := pow_pos (by omega) _
  have hD_ge : 50 * B ^ (m - 1) ≤ D := Nat.mul_le_mul_right _ hK50
  -- Define strictly increasing exponents d : Fin (m + 1) → ℕ
  let d : Fin (m + 1) → ℕ := fun j =>
    if j.val = 0 then 0
    else if j.val < m then B ^ j.val
    else D
  have hd_strict : StrictMono d := by
    intro i j hij
    simp only [d]
    have hi_lt : i.val < m := by omega
    by_cases hi0 : i.val = 0
    · simp only [hi0, ite_true, show j.val ≠ 0 by omega, ite_false]
      split_ifs with hjm
      · exact pow_pos (by omega) _
      · omega
    · simp only [hi0, hi_lt, ite_true, ite_false, show j.val ≠ 0 by omega]
      split_ifs with hjm
      · exact Nat.pow_lt_pow_right (by omega : 1 < B) hij
      · have hle : B ^ i.val ≤ B ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  have hd_inj : Function.Injective d := hd_strict.injective
  have hd0 : d 0 = 0 := by simp [d]
  have hdm : d ⟨m, Nat.lt_succ_self m⟩ = D := by
    simp [d, show m ≠ 0 by omega]
  have hd_mid : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → d j = B ^ j.val := by
    intro j hj0 hjm
    have hjne : j.val ≠ 0 := by omega
    simp only [d, hjne, ite_false, hjm, ite_true]
  -- Lagrange coefficients a : Fin (m + 1) → ℝ
  let a : Fin (m + 1) → ℝ := fun j =>
    (∏ i ∈ Finset.univ.erase j, ((d j : ℝ) - (d i : ℝ)))⁻¹
  have ha_ne : ∀ j, a j ≠ 0 := by
    intro j
    apply inv_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (hd_inj.ne hij.symm))
  have ha0_abs : |a 0| = (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ))⁻¹ := by
    simp only [a, abs_inv, Finset.abs_prod, hd0, Nat.cast_zero, zero_sub, abs_neg]
    congr 1
    refine Finset.prod_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
  have ham_abs : |a ⟨m, Nat.lt_succ_self m⟩| =
      (∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ)))⁻¹ := by
    simp only [a, abs_inv, Finset.abs_prod, hdm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have him : i < ⟨m, Nat.lt_succ_self m⟩ := lt_of_le_of_ne (Fin.le_last i) (Finset.mem_erase.mp hi).1
    have hdi_lt : d i < D := by rw [← hdm]; exact hd_strict him
    exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hdi_lt.le))
  -- Define scaling parameter r > 0 so that |a m| * r^D = 2 * |a 0|
  have ha0_pos : 0 < |a 0| := abs_pos.mpr (ha_ne 0)
  have ham_pos : 0 < |a ⟨m, Nat.lt_succ_self m⟩| := abs_pos.mpr (ha_ne _)
  set ratio := 2 * |a 0| / |a ⟨m, Nat.lt_succ_self m⟩| with hratio_def
  have hratio_pos : 0 < ratio := by positivity
  set r : ℝ := ratio ^ ((D : ℝ)⁻¹) with hr_def
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hratio_pos _
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hr_pow_D : r ^ D = ratio := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
      inv_mul_cancel₀ hD_pos.ne', Real.rpow_one]
  -- Define g(X) = ∑ j, monomial (d j) ((a j * r ^ d j : ℝ) : ℂ)
  let g : ℂ[X] := ∑ j : Fin (m + 1), Polynomial.monomial (d j) ((a j * r ^ (d j) : ℝ) : ℂ)
  have hg_coeff_d : ∀ j : Fin (m + 1), g.coeff (d j) = ((a j * r ^ (d j) : ℝ) : ℂ) := by
    intro j
    rw [coeff_finset_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne (hd_inj.ne hij).symm
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hg_coeff_other : ∀ k : ℕ, (∀ j, d j ≠ k) → g.coeff k = 0 := by
    intro k hk
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne (hk j).symm
  have hg_coeff_ne : ∀ j : Fin (m + 1), g.coeff (d j) ≠ 0 := by
    intro j
    rw [hg_coeff_d]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (ha_ne j) (pow_ne_zero _ hr_pos.ne'))
  -- 1. g.coeff 0 ≠ 0
  have hg0_ne : g.coeff 0 ≠ 0 := by
    rw [← hd0]; exact hg_coeff_ne 0
  have hg_ne : g ≠ 0 := fun h => hg0_ne (by simp [h])
  -- 2. g.support = Finset.univ.image d, so g.support.card = n
  have hg_supp : g.support = Finset.univ.image d := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_contra h
      push Not at h
      exact hk (hg_coeff_other k h)
    · rintro ⟨j, rfl⟩
      exact hg_coeff_ne j
  have hg_card : g.support.card = n := by
    rw [hg_supp, Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_fin, ← hnm]
  -- 3. g.natDegree = D and leadingCoeff
  have hg_natDeg : g.natDegree = D := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      apply hg_coeff_other
      intro j hj
      have hle : d j ≤ D := by
        rw [← hdm]
        exact hd_strict.monotone (Fin.le_last j)
      omega
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [← hdm]; exact hg_coeff_ne _)
  have hg_lc : g.leadingCoeff = ((a ⟨m, Nat.lt_succ_self m⟩ * r ^ D : ℝ) : ℂ) := by
    rw [Polynomial.leadingCoeff, hg_natDeg, ← hdm, hg_coeff_d, hdm]
  -- 4. Root multiplicity at x = r⁻¹ > 0 is n - 1 = m
  have hg_mult : g.rootMultiplicity ((r⁻¹ : ℝ) : ℂ) = m := by
    apply rootMultiplicity_eq_of_taylor hg_ne ((r⁻¹ : ℝ) : ℂ) m
    · intro k hk
      rw [taylor_coeff_lacunary d a r hr_pos.ne' k, sum_a_choose_zero d hd_inj k hk, mul_zero,
        Complex.ofReal_zero]
    · rw [taylor_coeff_lacunary d a r hr_pos.ne' m, sum_a_choose_top d hd_inj]
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hr_pos.ne')
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))))
  -- 5. Bound 1 ≤ ratio ≤ (2 * D) ^ m
  have hLpos : 0 < ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
    exact Nat.cast_pos.mpr (by rw [← hd0]; exact hd_strict (show (0 : Fin (m + 1)) < i from hi0))
  have hratio_ge1 : 1 ≤ ratio := by
    rw [hratio_def, ha0_abs, ham_abs, div_inv_eq_mul, mul_assoc, inv_mul_eq_div]
    have hprod_le : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ) ≤
        ∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ)) := by
      have hmmem0 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
      have h0memm : (0 : Fin (m + 1)) ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
      have hL : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ) =
          (D : ℝ) * ∏ i ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨m, Nat.lt_succ_self m⟩, (d i : ℝ) := by
        rw [← hdm, ← Finset.mul_prod_erase _ _ hmmem0]
      have hR : ∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ)) =
          (D : ℝ) * ∏ i ∈ (Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).erase 0, ((D : ℝ) - (d i : ℝ)) := by
        rw [← Finset.mul_prod_erase _ _ h0memm, hd0, Nat.cast_zero, sub_zero]
      rw [hL, hR, Finset.erase_right_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply prod_le_prod_real
      · intro i _; exact Nat.cast_nonneg _
      · intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have him : i ≠ ⟨m, Nat.lt_succ_self m⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi0' : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
        have hi_lt : i.val < m := lt_of_le_of_ne (Fin.is_le i) (fun h => him (Fin.ext h))
        have hdi_le : d i ≤ B ^ (m - 1) := by
          rw [hd_mid i hi0' hi_lt]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have : (2 : ℝ) * (d i : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 2 * d i ≤ D by omega)
        linarith
    have hdiv_ge1 : 1 ≤ (∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ))) /
        (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ)) :=
      (one_le_div hLpos).mpr hprod_le
    linarith
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow hratio_ge1 (inv_nonneg.mpr hD_pos.le)
  have hratio_le : ratio ≤ (2 * (D : ℝ)) ^ m := by
    rw [hratio_def, ha0_abs, ham_abs, div_inv_eq_mul, mul_assoc, inv_mul_eq_div]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ) := by
      apply one_le_prod_real
      intro i hi
      have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
      have hpos : 0 < d i := by rw [← hd0]; exact hd_strict (show (0 : Fin (m + 1)) < i from hi0)
      exact_mod_cast hpos
    have hprod_leD : ∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ)) ≤ (D : ℝ) ^ m := by
      calc ∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ))
          ≤ ∏ _i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), (D : ℝ) := by
            apply prod_le_prod_real
            · intro i hi
              have him : i < ⟨m, Nat.lt_succ_self m⟩ := lt_of_le_of_ne (Fin.le_last i) (Finset.mem_erase.mp hi).1
              have hlt : d i < D := by rw [← hdm]; exact hd_strict him
              exact sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)
            · intro i _; linarith [Nat.cast_nonneg (α := ℝ) (d i)]
        _ = (D : ℝ) ^ m := by simp
    have hdiv_le : (∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ))) /
        (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ)) ≤ (D : ℝ) ^ m := by
      rw [div_le_iff₀ hLpos]
      have hDm_nonneg : (0 : ℝ) ≤ (D : ℝ) ^ m := by positivity
      calc ∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ))
          ≤ (D : ℝ) ^ m := hprod_leD
        _ = (D : ℝ) ^ m * 1 := (mul_one _).symm
        _ ≤ (D : ℝ) ^ m * ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_ge1 hDm_nonneg
    calc 2 * ((∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)), ((D : ℝ) - (d i : ℝ))) /
          (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ)))
        ≤ 2 * (D : ℝ) ^ m := by linarith
      _ ≤ 2 ^ m * (D : ℝ) ^ m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ m)
          simpa using this
      _ = (2 * (D : ℝ)) ^ m := by rw [mul_pow]
  have hr_B_le : r ^ (B ^ (m - 1)) ≤ (50 : ℝ) / 49 := by
    have h1 : (r ^ (B ^ (m - 1))) ^ K = ratio := by
      rw [← pow_mul, mul_comm, ← hD_def, hr_pow_D]
    have h2 : (r ^ (B ^ (m - 1))) ^ K ≤ ((50 : ℝ) / 49) ^ K := by
      rw [h1]
      exact hratio_le.trans hKbound
    exact le_of_pow_le_pow_left₀ (by omega : K ≠ 0) (by norm_num) h2
  -- 6. Bound M g < 3
  let midSet : Finset (Fin (m + 1)) :=
    (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨m, Nat.lt_succ_self m⟩
  have hmid_bound : ∀ j ∈ midSet,
      |a j| / |a 0| ≤
        if j.val = 1 then ((50 : ℝ) / 49) ^ 2
        else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1) := by
    intro j hj
    have hrew : |a j| / |a 0| =
        (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (d i : ℝ)) /
          (∏ i ∈ Finset.univ.erase j, |(d j : ℝ) - (d i : ℝ)|) := by
      rw [ha0_abs]
      simp only [a, abs_inv, Finset.abs_prod, div_inv_eq_mul, inv_mul_eq_div]
    rw [hrew]
    exact middle_ratio_bound hm2 hB_def hD_ge d hd_strict hd0 hdm hd_mid j hj
  have hM_lt : M g < 3 := by
    unfold M
    rw [hg_natDeg, hg_lc, ← hd0, hg_coeff_d 0, hd0, pow_zero, mul_one]
    have hnorm0 : ‖((a 0 : ℝ) : ℂ)‖ = |a 0| := by simp
    have hnorm_lc : ‖((a ⟨m, Nat.lt_succ_self m⟩ * r ^ D : ℝ) : ℂ)‖ = 2 * |a 0| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _),
        hr_pow_D, hratio_def]
      field_simp [ham_pos.ne']
    rw [hnorm0, hnorm_lc]
    have hsqrt : Real.sqrt (|a 0| * (2 * |a 0|)) = Real.sqrt 2 * |a 0| := by
      have : |a 0| * (2 * |a 0|) = 2 * |a 0| ^ 2 := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha0_pos.le]
    rw [hsqrt]
    have hsum_eq : ∑ i ∈ Finset.range (D + 1), ‖g.coeff i‖ =
        ∑ j : Fin (m + 1), |a j| * r ^ (d j) := by
      rw [← Finset.sum_subset (s₁ := g.support) (s₂ := Finset.range (D + 1))]
      · rw [hg_supp, Finset.sum_image (fun i _ j _ h => hd_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hg_coeff_d, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hr_pos.le _)]
      · intro k hk
        rw [Finset.mem_range]
        have hle : k ≤ g.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
        omega
      · intro k _ hk
        rw [Polynomial.notMem_support_iff.mp hk, norm_zero]
    rw [hsum_eq]
    have hsum_split : ∑ j : Fin (m + 1), |a j| * r ^ (d j) =
        3 * |a 0| + ∑ j ∈ midSet, |a j| * r ^ (d j) := by
      have h0mem : (0 : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ _
      have hmmem : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hmmem]
      have h0term : |a 0| * r ^ (d 0) = |a 0| := by rw [hd0, pow_zero, mul_one]
      have hmterm : |a ⟨m, Nat.lt_succ_self m⟩| * r ^ (d ⟨m, Nat.lt_succ_self m⟩) = 2 * |a 0| := by
        rw [hdm, hr_pow_D, hratio_def]
        field_simp [ham_pos.ne']
      rw [h0term, hmterm]
      ring
    rw [hsum_split]
    have hBsub_pos : (0 : ℝ) < (B : ℝ) - 1 := by
      have : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 100 ≤ B by omega)
      linarith
    have hmid_sum : ∑ j ∈ midSet, |a j| * r ^ (d j) ≤ (6 / 5 : ℝ) * |a 0| := by
      have hterm : ∀ j ∈ midSet, |a j| * r ^ (d j) ≤
          |a 0| * (((50 : ℝ) / 49) * (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
            else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1))) := by
        intro j hj
        have hjm : j ≠ ⟨m, Nat.lt_succ_self m⟩ := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj0' : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        have hjm' : j.val < m := lt_of_le_of_ne (Fin.is_le j) (fun h => hjm (Fin.ext h))
        have hdj_le : d j ≤ B ^ (m - 1) := by
          rw [hd_mid j hj0' hjm']; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hrdj : r ^ (d j) ≤ (50 : ℝ) / 49 :=
          (pow_le_pow_right₀ hr_ge1 hdj_le).trans hr_B_le
        have haj_le := hmid_bound j hj
        have haj_mul : |a j| ≤ |a 0| * (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
            else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1)) := by
          rwa [div_le_iff₀ ha0_pos, mul_comm] at haj_le
        have hrhs_nonneg : 0 ≤ |a 0| * (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
            else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1)) := by
          split_ifs <;> positivity
        calc |a j| * r ^ (d j)
            ≤ (|a 0| * (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
                else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1))) * ((50 : ℝ) / 49) :=
              mul_le_mul haj_mul hrdj (by positivity) hrhs_nonneg
          _ = |a 0| * (((50 : ℝ) / 49) * (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
                else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1))) := by ring
      have h1_in : (⟨1, by omega⟩ : Fin (m + 1)) ∈ midSet := by
        simp only [midSet, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this⟩
      have hmid_inner : ((50 : ℝ) / 49) * ∑ j ∈ midSet, (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
          else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1)) ≤ (6 / 5 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ h1_in]
        simp only [ite_true]
        have hsum_rest : ∑ j ∈ midSet.erase ⟨1, by omega⟩,
            (if j.val = 1 then ((50 : ℝ) / 49) ^ 2 else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1)) =
            ∑ _j ∈ midSet.erase ⟨1, by omega⟩, (((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp only [hne, ite_false]
        rw [hsum_rest, Finset.sum_const, nsmul_eq_mul]
        have hc : (midSet.erase ⟨1, by omega⟩).card ≤ m - 1 := by
          have hmid_card : midSet.card ≤ m := by
            calc midSet.card ≤ (Finset.univ.erase (0 : Fin (m + 1))).card := Finset.card_erase_le
              _ = m := by simp
          have h1c : (midSet.erase ⟨1, by omega⟩).card = midSet.card - 1 :=
            Finset.card_erase_of_mem h1_in
          omega
        exact mid_sum_const_bound hm2 hB_def hc
      calc ∑ j ∈ midSet, |a j| * r ^ (d j)
          ≤ ∑ j ∈ midSet, |a 0| * (((50 : ℝ) / 49) * (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
              else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1))) := Finset.sum_le_sum hterm
        _ = |a 0| * (((50 : ℝ) / 49) * ∑ j ∈ midSet, (if j.val = 1 then ((50 : ℝ) / 49) ^ 2
              else ((50 : ℝ) / 49) ^ 2 / ((B : ℝ) - 1))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ |a 0| * (6 / 5 : ℝ) := mul_le_mul_of_nonneg_left hmid_inner ha0_pos.le
        _ = (6 / 5 : ℝ) * |a 0| := mul_comm _ _
    exact final_M_ineq ha0_pos hmid_sum
  exact ⟨g, hg0_ne, hg_card, hM_lt, r⁻¹, inv_pos.mpr hr_pos, hg_mult⟩

end Erdos990

#print axioms Erdos990.erdos_990.variants.counterexample
