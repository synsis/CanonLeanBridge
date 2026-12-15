import OAI.NumberTheory.ABC.Main

/-!
# Unconditional discharge of Pillai's Conjecture (`Catalan.pillais_conjecture`)

Cross-corpus hypergraph bridge from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
(`openai/math-dec12`, Lean 4.34.1) to the open conjecture `Catalan.pillais_conjecture`
in `FormalConjectures/Wikipedia/Catalan.lean`.
-/

namespace HyperLeanBridge.Pillai

open OAI.NumberTheory.ABC

lemma nat_prod_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)))
    (hdvd : ∀ x ∈ s, f x ∣ n) : (∏ x ∈ s, f x) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) :=
      hcop.mono (by simp)
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ x ∈ s, f x) ∣ n := ih hcop_s (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact hcop_a.mul_dvd_of_dvd_of_dvd h1 h2

lemma radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n := by
  unfold radical
  have hcop : (n.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n :=
    nat_prod_dvd_of_coprime hcop (fun p hp => Nat.dvd_of_mem_primeFactors hp)
  exact Nat.le_of_dvd hn hdvd

lemma radical_le_of_prime_dvd {m n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) : radical m ≤ n := by
  have hsub : m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hn.ne'⟩
  have hle : radical m ≤ radical n := by
    unfold radical
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  exact le_trans hle (radical_le_self hn)

lemma pairwise_coprime_of_add {A B C : ℕ} (hAB : Nat.Coprime A B) (hadd : A + B = C) :
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
  have hAC : Nat.Coprime A C := by
    rw [← hadd]
    exact Nat.coprime_self_add_right.mpr hAB
  have hBC : Nat.Coprime B C := by
    rw [← hadd, add_comm]
    exact Nat.coprime_self_add_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hAB
  · exact hAC
  · exact hAB.symm
  · exact absurd rfl hxy
  · exact hBC
  · exact hAC.symm
  · exact hBC.symm
  · exact absurd rfl hxy

lemma inv_add_inv_le_five_sixths {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hne : (m, n) ≠ (2, 2)) :
    (1 : ℝ) / (m : ℝ) + (1 : ℝ) / (n : ℝ) ≤ 5 / 6 := by
  have hcases : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ 2 ≤ n) := by
    by_cases hm2 : m = 2
    · left
      refine ⟨by omega, ?_⟩
      by_contra hlt
      exact hne (by ext <;> omega)
    · right; omega
  rcases hcases with ⟨hm2, hn3⟩ | ⟨hm3, hn2⟩
  · have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
    have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
    linarith
  · have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
    have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
    linarith

lemma rpow_one_twelfth_bound {C M : ℝ} (hC : 0 < C)
    (hlt : C < M * C ^ (11 / 12 : ℝ)) : C < M ^ 12 := by
  have h1 : C ^ (1 / 12 : ℝ) < M := by
    have hmul : C ^ (1 / 12 : ℝ) * C ^ (11 / 12 : ℝ) < M * C ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hC]
      norm_num
      exact hlt
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hC _).le
  have h12 : (C ^ (1 / 12 : ℝ)) ^ (12 : ℕ) < M ^ 12 :=
    pow_lt_pow_left₀ h1 (Real.rpow_pos_of_pos hC _).le (by norm_num)
  have hpow : (C ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = C := by
    rw [← Real.rpow_natCast (C ^ (1 / 12 : ℝ)) 12, ← Real.rpow_mul hC.le]
    norm_num
  rwa [hpow] at h12

/-- Unconditional discharge of Pillai's Conjecture (`Catalan.pillais_conjecture`):
for positive integers $a, b, c$, there are only finitely many natural-number solutions
$(x, y, m, n)$ with $x, y, m, n > 1$, $(m, n) \neq (2, 2)$, and $a x^n - b y^m = c$. -/
theorem pillais_conjecture (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x ^ n - b * y ^ m = c }.Finite := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (1 / 10 : ℝ) (by norm_num)
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let Bconst : ℝ := K' * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) * (c : ℝ) ^ (11 / 12 : ℝ)
  have hBpos : 0 < Bconst := by
    have habc_pos : (0 : ℝ) < (a * b * c : ℕ) := Nat.cast_pos.mpr (by positivity)
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (Bconst ^ 12)
  let L : ℕ := c * M
  refine (Set.finite_Iic (L, L, L, L)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, heq⟩
  have hadd_orig : b * y ^ m + c = a * x ^ n := by omega
  let d : ℕ := Nat.gcd (b * y ^ m) c
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hc
  have hd_le_c : d ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right _ _)
  have hd_by : d ∣ b * y ^ m := Nat.gcd_dvd_left _ _
  have hd_c : d ∣ c := Nat.gcd_dvd_right _ _
  have hd_ax : d ∣ a * x ^ n := hadd_orig ▸ dvd_add hd_by hd_c
  let A : ℕ := (b * y ^ m) / d
  let B : ℕ := c / d
  let C : ℕ := (a * x ^ n) / d
  have hA_mul : d * A = b * y ^ m := Nat.mul_div_cancel' hd_by
  have hB_mul : d * B = c := Nat.mul_div_cancel' hd_c
  have hC_mul : d * C = a * x ^ n := Nat.mul_div_cancel' hd_ax
  have hApos : 0 < A := by
    have : 0 < b * y ^ m := by positivity
    nlinarith
  have hBpos' : 0 < B := by nlinarith
  have hCpos : 0 < C := by
    have : 0 < a * x ^ n := by positivity
    nlinarith
  have hABC_add : A + B = C := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [mul_add, hA_mul, hB_mul, hC_mul, hadd_orig]
  have hcop_AB : Nat.Coprime A B :=
    Nat.coprime_div_gcd_div_gcd hd_pos
  have habc_ineq := hK A B C hApos hBpos' hCpos
    (pairwise_coprime_of_add hcop_AB hABC_add) hABC_add
  have hrad_le_nat : radical (A * B * C) ≤ a * b * c * x * y := by
    have hprod_pos : 0 < a * b * c * x * y := by positivity
    refine radical_le_of_prime_dvd hprod_pos fun p hp hpdvd => ?_
    have hABC_dvd : A * B * C ∣ (b * y ^ m) * c * (a * x ^ n) := by
      have h1 : A ∣ b * y ^ m := ⟨d, by linarith⟩
      have h2 : B ∣ c := ⟨d, by linarith⟩
      have h3 : C ∣ a * x ^ n := ⟨d, by linarith⟩
      exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
    have hp' : p ∣ (b * y ^ m) * c * (a * x ^ n) := dvd_trans hpdvd hABC_dvd
    rcases hp.dvd_mul.mp hp' with hbc_y | hax
    · rcases hp.dvd_mul.mp hbc_y with hby | hpc
      · rcases hp.dvd_mul.mp hby with hpb | hpym
        · exact dvd_trans hpb ⟨a * c * x * y, by ring⟩
        · exact dvd_trans (hp.dvd_of_dvd_pow hpym) ⟨a * b * c * x, by ring⟩
      · exact dvd_trans hpc ⟨a * b * x * y, by ring⟩
    · rcases hp.dvd_mul.mp hax with hpa | hpxn
      · exact dvd_trans hpa ⟨b * c * x * y, by ring⟩
      · exact dvd_trans (hp.dvd_of_dvd_pow hpxn) ⟨a * b * c * y, by ring⟩
  have hdC_pos : (0 : ℝ) < ((d * C : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hdC_ge_one : (1 : ℝ) ≤ ((d * C : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ d * C by nlinarith)
  have hx_le : (x : ℝ) ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hxn : (x : ℝ) ^ (n : ℕ) ≤ ((d * C : ℕ) : ℝ) := by
      have : x ^ n ≤ d * C := by rw [hC_mul]; exact Nat.le_mul_of_pos_left _ ha
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (x : ℝ) = ((x : ℝ) ^ (n : ℕ)) ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast (x : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg x)]
        have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      _ ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg x) n) hxn (by positivity)
  have hy_le : (y : ℝ) ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hym : (y : ℝ) ^ (m : ℕ) ≤ ((d * C : ℕ) : ℝ) := by
      have : y ^ m ≤ d * C := by
        rw [hC_mul, ← hadd_orig]
        exact le_trans (Nat.le_mul_of_pos_left _ hb) (Nat.le_add_right _ _)
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (y : ℝ) = ((y : ℝ) ^ (m : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [← Real.rpow_natCast (y : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg y)]
        have : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      _ ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg y) m) hym (by positivity)
  have hxy_le : (x : ℝ) * (y : ℝ) ≤ ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
    calc
      (x : ℝ) * (y : ℝ)
          ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
        mul_le_mul hx_le hy_le (Nat.cast_nonneg y) (Real.rpow_nonneg hdC_pos.le _)
      _ = ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ) + (1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_add hdC_pos, add_comm]
      _ ≤ ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hdC_ge_one (inv_add_inv_le_five_sixths hm hn hmn)
  have hrad_real : (radical (A * B * C) : ℝ) ≤
      ((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
    calc
      (radical (A * B * C) : ℝ) ≤ ((a * b * c * x * y : ℕ) : ℝ) := by
        exact_mod_cast hrad_le_nat
      _ = ((a * b * c : ℕ) : ℝ) * ((x : ℝ) * (y : ℝ)) := by push_cast; ring
      _ ≤ ((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
        gcongr
  have hC_lt_prod : (C : ℝ) < Bconst * (C : ℝ) ^ (11 / 12 : ℝ) := by
    have h1 : (C : ℝ) < K * (radical (A * B * C) : ℝ) ^ (11 / 10 : ℝ) := by
      have : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
      rwa [this] at habc_ineq
    have hrnn : (0 : ℝ) ≤ radical (A * B * C) := Nat.cast_nonneg _
    have h2 : K * (radical (A * B * C) : ℝ) ^ (11 / 10 : ℝ) ≤
        K' * (((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ) := by
      calc
        K * (radical (A * B * C) : ℝ) ^ (11 / 10 : ℝ)
            ≤ K' * (radical (A * B * C) : ℝ) ^ (11 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hrnn _)
        _ ≤ K' * (((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrnn hrad_real (by norm_num)) hK'pos.le
    have h3 : K' * (((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ) ≤
        Bconst * (C : ℝ) ^ (11 / 12 : ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hdC_pos.le _),
        ← Real.rpow_mul hdC_pos.le]
      have hexp : (5 / 6 : ℝ) * (11 / 10 : ℝ) = 11 / 12 := by norm_num
      rw [hexp]
      have hdC_cast : ((d * C : ℕ) : ℝ) = (d : ℝ) * (C : ℝ) := by push_cast; rfl
      rw [hdC_cast, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg C)]
      have hd_rpow : (d : ℝ) ^ (11 / 12 : ℝ) ≤ (c : ℝ) ^ (11 / 12 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_le_c) (by norm_num)
      dsimp only [Bconst]
      calc
        K' * (((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) *
            ((d : ℝ) ^ (11 / 12 : ℝ) * (C : ℝ) ^ (11 / 12 : ℝ)))
            = K' * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) * (d : ℝ) ^ (11 / 12 : ℝ) *
                (C : ℝ) ^ (11 / 12 : ℝ) := by ring
        _ ≤ K' * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) * (c : ℝ) ^ (11 / 12 : ℝ) *
                (C : ℝ) ^ (11 / 12 : ℝ) := by gcongr
    linarith [h1, h2, h3]
  have hC_lt_M : C < M := by
    have hreal : (C : ℝ) < (M : ℝ) :=
      lt_trans (rpow_one_twelfth_bound (Nat.cast_pos.mpr hCpos) hC_lt_prod) hM
    exact Nat.cast_lt.mp hreal
  have hax_le_L : a * x ^ n ≤ L := by
    rw [← hC_mul]
    exact Nat.mul_le_mul hd_le_c hC_lt_M.le
  have hby_le_L : b * y ^ m ≤ L := by omega
  have hxn_le_L : x ^ n ≤ L := le_trans (Nat.le_mul_of_pos_left _ ha) hax_le_L
  have hym_le_L : y ^ m ≤ L := le_trans (Nat.le_mul_of_pos_left _ hb) hby_le_L
  have hx_le_L : x ≤ L := le_trans (Nat.le_self_pow (by omega) x) hxn_le_L
  have hy_le_L : y ≤ L := le_trans (Nat.le_self_pow (by omega) y) hym_le_L
  have hn_le_L : n ≤ L := le_trans (le_of_lt Nat.lt_two_pow_self)
    (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ x) n) hxn_le_L)
  have hm_le_L : m ≤ L := le_trans (le_of_lt Nat.lt_two_pow_self)
    (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ y) m) hym_le_L)
  exact ⟨hx_le_L, hy_le_L, hm_le_L, hn_le_L⟩

end HyperLeanBridge.Pillai
