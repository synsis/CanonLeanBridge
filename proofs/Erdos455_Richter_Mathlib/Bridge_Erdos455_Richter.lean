import Mathlib

open Filter ENNReal Finset

namespace Erdos455

private noncomputable def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private noncomputable def primorial (k : ℕ) : ℕ := ∏ j ∈ Finset.range k, nthPrime j

private lemma nthPrime_prime (k : ℕ) : (nthPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrime_zero : nthPrime 0 = 2 := by
  simp [nthPrime, Nat.nth_prime_zero_eq_two]

private lemma nthPrime_one : nthPrime 1 = 3 := by
  simp [nthPrime, Nat.nth_prime_one_eq_three]

private lemma nthPrime_two : nthPrime 2 = 5 := by
  simp [nthPrime, Nat.nth_prime_two_eq_five]

private lemma nthPrime_three : nthPrime 3 = 7 := by
  have hlt : nthPrime 2 < nthPrime 3 := nthPrime_strictMono (by norm_num)
  rw [nthPrime_two] at hlt
  have hle : nthPrime 3 ≤ 7 := by
    have h7 : (7 : ℕ).Prime := by norm_num
    have hcount : Nat.count Nat.Prime 7 = 3 := by decide
    have := Nat.nth_count h7
    rw [hcount] at this
    exact le_of_eq this
  have h6 : nthPrime 3 ≠ 6 := by
    intro h
    have hp := nthPrime_prime 3
    rw [h] at hp
    norm_num at hp
  omega

private lemma nthPrime_four : nthPrime 4 = 11 := by
  have hlt : nthPrime 3 < nthPrime 4 := nthPrime_strictMono (by norm_num)
  rw [nthPrime_three] at hlt
  have hle : nthPrime 4 ≤ 11 := by
    have h11 : (11 : ℕ).Prime := by norm_num
    have hcount : Nat.count Nat.Prime 11 = 4 := by decide
    have := Nat.nth_count h11
    rw [hcount] at this
    exact le_of_eq this
  have h8 : nthPrime 4 ≠ 8 := fun h => by have := nthPrime_prime 4; rw [h] at this; norm_num at this
  have h9 : nthPrime 4 ≠ 9 := fun h => by have := nthPrime_prime 4; rw [h] at this; norm_num at this
  have h10 : nthPrime 4 ≠ 10 := fun h => by have := nthPrime_prime 4; rw [h] at this; norm_num at this
  omega

private lemma nthPrime_succ_le_two_mul (k : ℕ) : nthPrime (k + 1) ≤ 2 * nthPrime k := by
  have hp := nthPrime_prime k
  obtain ⟨r, hr_prime, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime k) hp.ne_zero
  have hcount_k : Nat.count Nat.Prime (nthPrime k) = k :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have hlt_count : k < Nat.count Nat.Prime r := by
    rw [← hcount_k]
    exact Nat.count_strict_mono hp hr_gt
  have hle_nth : nthPrime (k + 1) ≤ nthPrime (Nat.count Nat.Prime r) :=
    nthPrime_strictMono.monotone (Nat.succ_le_of_lt hlt_count)
  have hnth_r : nthPrime (Nat.count Nat.Prime r) = r := Nat.nth_count hr_prime
  rw [hnth_r] at hle_nth
  exact le_trans hle_nth hr_le

private lemma primorial_zero : primorial 0 = 1 := by simp [primorial]

private lemma primorial_succ (k : ℕ) : primorial (k + 1) = primorial k * nthPrime k := by
  simp [primorial, Finset.prod_range_succ]

private lemma primorial_one : primorial 1 = 2 := by
  rw [primorial_succ, primorial_zero, nthPrime_zero, one_mul]

private lemma primorial_two : primorial 2 = 6 := by
  rw [primorial_succ, primorial_one, nthPrime_one]

private lemma primorial_three : primorial 3 = 30 := by
  rw [primorial_succ, primorial_two, nthPrime_two]

private lemma primorial_four : primorial 4 = 210 := by
  rw [primorial_succ, primorial_three, nthPrime_three]

private lemma primorial_pos (k : ℕ) : 0 < primorial k := by
  induction k with
  | zero => rw [primorial_zero]; omega
  | succ k ih => rw [primorial_succ]; exact Nat.mul_pos ih (nthPrime_prime k).pos

private lemma primorial_dvd_of_le {a b : ℕ} (h : a ≤ b) : primorial a ∣ primorial b := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih =>
    rw [primorial_succ]
    exact dvd_mul_of_dvd_left ih _

private lemma nthPrime_dvd_primorial {j k : ℕ} (hjk : j < k) : nthPrime j ∣ primorial k := by
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hjk)

private lemma coprime_primorial_nthPrime (k : ℕ) : Nat.Coprime (primorial k) (nthPrime k) := by
  unfold primorial
  refine Nat.Coprime.prod_left fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hne : nthPrime j ≠ nthPrime k := ne_of_lt (nthPrime_strictMono hjk)
  exact (Nat.coprime_primes (nthPrime_prime j) (nthPrime_prime k)).mpr hne

private lemma primorial_dvd_of_forall_dvd {D k : ℕ} (h : ∀ j < k, nthPrime j ∣ D) :
    primorial k ∣ D := by
  induction k with
  | zero => rw [primorial_zero]; exact one_dvd D
  | succ k ih =>
    rw [primorial_succ]
    have h1 : primorial k ∣ D := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 : nthPrime k ∣ D := h k (Nat.lt_succ_self k)
    exact (coprime_primorial_nthPrime k).mul_dvd_of_dvd_of_dvd h1 h2

private lemma nthPrime_lt_primorial {k : ℕ} (hk : 2 ≤ k) : nthPrime k < primorial k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [nthPrime_two, primorial_two]
    omega
  | succ k hk ih =>
    rw [primorial_succ]
    have h2 : nthPrime (k + 1) ≤ 2 * nthPrime k := nthPrime_succ_le_two_mul k
    have hp_ge : 5 ≤ nthPrime k := by
      calc 5 = nthPrime 2 := nthPrime_two.symm
        _ ≤ nthPrime k := nthPrime_strictMono.monotone hk
    have hL_ge : 6 ≤ primorial k := by
      have hdvd := primorial_dvd_of_le hk
      rw [primorial_two] at hdvd
      exact Nat.le_of_dvd (primorial_pos k) hdvd
    nlinarith

private lemma primorial_add_four_ge (m : ℕ) : 210 * 2 ^ m ≤ primorial (4 + m) := by
  induction m with
  | zero => simp [primorial_four]
  | succ m ih =>
    have hadd : 4 + (m + 1) = (4 + m) + 1 := by omega
    rw [hadd, primorial_succ, pow_succ]
    have hp : 2 ≤ nthPrime (4 + m) := (nthPrime_prime (4 + m)).two_le
    nlinarith

private lemma k_le_primorial (k : ℕ) : k ≤ primorial k := by
  induction k with
  | zero => simp [primorial_zero]
  | succ k ih =>
    rw [primorial_succ]
    have hp : 2 ≤ nthPrime k := (nthPrime_prime k).two_le
    have hpos : 1 ≤ primorial k := primorial_pos k
    nlinarith

private lemma card_multiples_Icc (m X : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 X).filter (fun D => m ∣ D)).card = X / m := by
  have hbij : ((Finset.Icc 1 X).filter (fun D => m ∣ D)) =
      (Finset.Icc 1 (X / m)).image (fun t => m * t) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hX⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra ht
        have : t = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hm).mpr (by linarith)
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨t, rfl⟩⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le hm).mp ht2
        linarith
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hm.ne' h)]
  simp

private lemma prime_ap_bound_three {q : ℕ → ℕ} (hq_prime : ∀ n, (q n).Prime)
    (hq_ge5 : ∀ n ≥ 2, 5 ≤ q n) {a m D : ℕ} (ha : 2 ≤ a) (hD_not3 : ¬ (3 ∣ D))
    (hap : ∀ j ≤ m, q (a + j) = q a + j * D) : m ≤ 1 := by
  by_contra hm
  push Not at hm
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hD_ne : (D : ZMod 3) ≠ 0 := by
    intro h0
    exact hD_not3 ((ZMod.natCast_eq_zero_iff D 3).mp h0)
  let j₀ : ℕ := (-(q a : ZMod 3) * (D : ZMod 3)⁻¹).val
  have hj₀_lt : j₀ < 3 := ZMod.val_lt _
  have hj₀_le : j₀ ≤ m := by omega
  have hmod : ((q a + j₀ * D : ℕ) : ZMod 3) = 0 := by
    push_cast
    have hj_cast : (j₀ : ZMod 3) = -(q a : ZMod 3) * (D : ZMod 3)⁻¹ := ZMod.natCast_zmod_val _
    rw [hj_cast, mul_assoc, inv_mul_cancel₀ hD_ne, mul_one, add_neg_cancel]
  have hdvd : 3 ∣ q (a + j₀) := by
    rw [hap j₀ hj₀_le]
    exact (ZMod.natCast_eq_zero_iff _ 3).mp hmod
  have hprime := hq_prime (a + j₀)
  have heq : 3 = q (a + j₀) := (Nat.prime_dvd_prime_iff_eq (by norm_num) hprime).mp hdvd
  have hge := hq_ge5 (a + j₀) (by omega)
  omega

private lemma prime_ap_bound_gt {q : ℕ → ℕ} (hq_prime : ∀ n, (q n).Prime)
    {a m D p : ℕ} (hp : p.Prime) (hD_gt : p < D) (hD_notp : ¬ (p ∣ D))
    (hap : ∀ j ≤ m, q (a + j) = q a + j * D) : m ≤ p - 1 := by
  by_contra hm
  push Not at hm
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have hD_ne : (D : ZMod p) ≠ 0 := by
    intro h0
    exact hD_notp ((ZMod.natCast_eq_zero_iff D p).mp h0)
  let j₀ : ℕ := (-(q a : ZMod p) * (D : ZMod p)⁻¹).val
  have hj₀_lt : j₀ < p := ZMod.val_lt _
  have hmod : ((q a + j₀ * D : ℕ) : ZMod p) = 0 := by
    push_cast
    have hj_cast : (j₀ : ZMod p) = -(q a : ZMod p) * (D : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    rw [hj_cast, mul_assoc, inv_mul_cancel₀ hD_ne, mul_one, add_neg_cancel]
  have hdvd₀ : p ∣ q a + j₀ * D := (ZMod.natCast_eq_zero_iff _ p).mp hmod
  by_cases hj₀_zero : j₀ = 0
  · rw [hj₀_zero, zero_mul, add_zero] at hdvd₀
    have hp_le_m : p ≤ m := by omega
    have hdvd_p : p ∣ q (a + p) := by
      rw [hap p hp_le_m]
      exact dvd_add hdvd₀ (dvd_mul_right p D)
    have hprime := hq_prime (a + p)
    have heq : p = q (a + p) := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd_p
    have hval := hap p hp_le_m
    nlinarith
  · have hj₀_pos : 1 ≤ j₀ := Nat.pos_of_ne_zero hj₀_zero
    have hj₀_le_m : j₀ ≤ m := by omega
    have hdvd : p ∣ q (a + j₀) := by rw [hap j₀ hj₀_le_m]; exact hdvd₀
    have hprime := hq_prime (a + j₀)
    have heq : p = q (a + j₀) := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
    have hval := hap j₀ hj₀_le_m
    nlinarith

private lemma geom_half_sum_le_two (K : ℕ) :
    ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m ≤ 2 := by
  have h : ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
  linarith

private lemma weight_sum_bound (M : ℕ) :
    (1 / 2 : ℝ) + 3 / 6 +
      ∑ j ∈ Finset.Ico 2 M,
        (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) ≤ 23 / 21 := by
  have hterm_nonneg : ∀ j,
      (0 : ℝ) ≤ (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) := by
    intro j; positivity
  let M' := max M 4
  have hsub : Finset.Ico 2 M ⊆ Finset.Ico 2 M' := by
    intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (le_max_left M 4)⟩
  have hle_M' :
      ∑ j ∈ Finset.Ico 2 M, (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) ≤
      ∑ j ∈ Finset.Ico 2 M', (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hterm_nonneg j)
  have hsplit : Finset.Ico 2 M' = Finset.Ico 2 4 ∪ Finset.Ico 4 M' := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union]
    have h4 : 4 ≤ M' := le_max_right M 4
    omega
  have hdisj : Disjoint (Finset.Ico 2 4) (Finset.Ico 4 M') := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hle_M'
  have hIco24 : Finset.Ico 2 4 = {2, 3} := by decide
  have h23 :
      ∑ j ∈ Finset.Ico 2 4, (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) =
      1 / 15 + 2 / 105 := by
    rw [hIco24, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
    have h2 : nthPrime 2 = 5 := nthPrime_two
    have h3 : nthPrime 3 = 7 := nthPrime_three
    have h4 : nthPrime 4 = 11 := nthPrime_four
    have hL3 : primorial 3 = 30 := primorial_three
    have hL4 : primorial 4 = 210 := primorial_four
    norm_num [h2, h3, h4, hL3, hL4]
  have htail :
      ∑ j ∈ Finset.Ico 4 M', (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) ≤
      1 / 105 := by
    have hstep1 :
        ∑ j ∈ Finset.Ico 4 M', (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) ≤
        ∑ j ∈ Finset.Ico 4 M', (1 : ℝ) / (primorial j : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hdiff : nthPrime (j + 1) - nthPrime j ≤ nthPrime j := by
        have := nthPrime_succ_le_two_mul j
        omega
      have hp_pos : (0 : ℝ) < (nthPrime j : ℝ) := Nat.cast_pos.mpr (nthPrime_prime j).pos
      have hL_pos : (0 : ℝ) < (primorial j : ℝ) := Nat.cast_pos.mpr (primorial_pos j)
      rw [primorial_succ, Nat.cast_mul, div_le_div_iff₀ (mul_pos hL_pos hp_pos) hL_pos]
      have hdiff_r : ((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) ≤ (nthPrime j : ℝ) := by
        exact_mod_cast hdiff
      nlinarith
    have hstep2 :
        ∑ j ∈ Finset.Ico 4 M', (1 : ℝ) / (primorial j : ℝ) =
        ∑ m ∈ Finset.range (M' - 4), (1 : ℝ) / (primorial (4 + m) : ℝ) := by
      refine Finset.sum_bij (fun j _ => j - 4) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        simp only [Finset.mem_range]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Ico] at ha hb
        omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨4 + m, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        have : 4 ≤ M' := le_max_right M 4
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have heq : 4 + (j - 4) = j := by omega
        rw [heq]
    have hstep3 :
        ∑ m ∈ Finset.range (M' - 4), (1 : ℝ) / (primorial (4 + m) : ℝ) ≤
        ∑ m ∈ Finset.range (M' - 4), (1 / 210 : ℝ) * (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hge := primorial_add_four_ge m
      have hge_r : (210 : ℝ) * (2 : ℝ) ^ m ≤ (primorial (4 + m) : ℝ) := by
        exact_mod_cast hge
      have hpos1 : (0 : ℝ) < (primorial (4 + m) : ℝ) := Nat.cast_pos.mpr (primorial_pos _)
      have hpos2 : (0 : ℝ) < (210 : ℝ) * (2 : ℝ) ^ m := by positivity
      calc (1 : ℝ) / (primorial (4 + m) : ℝ)
          ≤ 1 / ((210 : ℝ) * (2 : ℝ) ^ m) := one_div_le_one_div_of_le hpos2 hge_r
        _ = (1 / 210 : ℝ) * (1 / 2 : ℝ) ^ m := by
            rw [one_div_pow]
            ring
    have hstep4 :
        ∑ m ∈ Finset.range (M' - 4), (1 / 210 : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / 105 := by
      rw [← Finset.mul_sum]
      have hsum := geom_half_sum_le_two (M' - 4)
      linarith
    linarith
  linarith

/-- Let `q : ℕ → ℕ` be a strictly increasing sequence of primes such that
`q (n + 2) - q (n + 1) ≥ q (n + 1) - q n`. Then `liminf q n / (n ^ 2) > 0.352`, and this is proved in
[Ri76]. -/
theorem erdos_455.variants.liminf : ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop > 0.352 := by
  intro q hq_mono hq_prop
  have hq_prime : ∀ n, (q n).Prime := fun n => (hq_prop n).1
  have hq0_ge2 : 2 ≤ q 0 := (hq_prime 0).two_le
  have hq1_ge3 : 3 ≤ q 1 := by
    have hlt := hq_mono (by norm_num : 0 < 1)
    omega
  have hq2_ge5 : 5 ≤ q 2 := by
    have hlt := hq_mono (by norm_num : 1 < 2)
    have hne4 : q 2 ≠ 4 := fun h => by have := hq_prime 2; rw [h] at this; norm_num at this
    omega
  have hq_ge5 : ∀ n ≥ 2, 5 ≤ q n := fun n hn => le_trans hq2_ge5 (hq_mono.monotone hn)
  let d : ℕ → ℕ := fun n => q (n + 1) - q n
  have hd_mono : Monotone d := monotone_nat_of_le_succ fun n => (hq_prop n).2
  have hd_pos : ∀ n, 1 ≤ d n := fun n => by
    have hlt : q n < q (n + 1) := hq_mono (Nat.lt_succ_self n)
    dsimp [d]
    omega
  have hq_add : ∀ n, q (n + 1) = q n + d n := fun n => by
    have hlt : q n < q (n + 1) := hq_mono (Nat.lt_succ_self n)
    dsimp [d]
    omega
  have hd_even : ∀ n ≥ 1, 2 ∣ d n := fun n hn => by
    have h1 : 3 ≤ q n := le_trans hq1_ge3 (hq_mono.monotone hn)
    have h2 : 3 ≤ q (n + 1) := le_trans h1 (hq_mono.monotone (Nat.le_succ n))
    have hodd1 : q n % 2 = 1 := by
      rcases (hq_prime n).eq_two_or_odd with h | h
      · omega
      · exact h
    have hodd2 : q (n + 1) % 2 = 1 := by
      rcases (hq_prime (n + 1)).eq_two_or_odd with h | h
      · omega
      · exact h
    have hlt : q n < q (n + 1) := hq_mono (Nat.lt_succ_self n)
    dsimp [d]
    omega
  -- Key step: for every N ≥ 2, 21 * (N - 1) ≤ 23 * d N
  have hlinear : ∀ N ≥ 2, 21 * (N - 1) ≤ 23 * d N := by
    intro N hN
    let X : ℕ := d N
    have hX_pos : 1 ≤ X := hd_pos N
    -- Partition Icc 2 N by values of d i ∈ Icc 1 X
    have hmaps : ∀ i ∈ Finset.Icc 2 N, d i ∈ Finset.Icc 1 X := by
      intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      exact ⟨hd_pos i, hd_mono hi.2⟩
    have hcard_eq : N - 1 = ∑ D ∈ Finset.Icc 1 X, ((Finset.Icc 2 N).filter (fun i => d i = D)).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise hmaps
      have hcard_Icc : (Finset.Icc 2 N).card = N - 1 := by simp
      rw [← hcard_Icc]
      exact hpart
    -- Pointwise upper bound on each fiber cardinality
    let w : ℕ → ℕ := fun D =>
      (if 2 ∣ D then 1 else 0) +
      (if 6 ∣ D then 3 else 0) +
      ∑ j ∈ Finset.Ico 2 (X + 2), if primorial (j + 1) ∣ D then nthPrime (j + 1) - nthPrime j else 0
    have hfiber_le : ∀ D ∈ Finset.Icc 1 X,
        ((Finset.Icc 2 N).filter (fun i => d i = D)).card ≤ w D := by
      intro D hDX
      simp only [Finset.mem_Icc] at hDX
      set S := (Finset.Icc 2 N).filter (fun i => d i = D)
      by_cases hS : S.Nonempty
      · let a := S.min' hS
        let b := S.max' hS
        have ha_mem : a ∈ S := Finset.min'_mem S hS
        have hb_mem : b ∈ S := Finset.max'_mem S hS
        have ha_ge2 : 2 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).1
        have ha_eq : d a = D := (Finset.mem_filter.mp ha_mem).2
        have hb_eq : d b = D := (Finset.mem_filter.mp hb_mem).2
        have hab : a ≤ b := Finset.min'_le S b hb_mem
        have hD_even : 2 ∣ D := by rw [← ha_eq]; exact hd_even a (by omega)
        have hS_sub : S ⊆ Finset.Icc a b := fun i hi =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S i hi, Finset.le_max' S i hi⟩
        have hcard_S : S.card ≤ b - a + 1 := by
          have hle := Finset.card_le_card hS_sub
          rw [Nat.card_Icc] at hle
          omega
        -- For every j ≤ b - a + 1, q (a + j) = q a + j * D
        have hap : ∀ j ≤ b - a + 1, q (a + j) = q a + j * D := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hmid_le : a + j ≤ b := by omega
            have hd_mid : d (a + j) = D := by
              have h1 : d a ≤ d (a + j) := hd_mono (by omega)
              have h2 : d (a + j) ≤ d b := hd_mono hmid_le
              omega
            have hstep : q (a + (j + 1)) = q (a + j) + d (a + j) := by
              rw [← Nat.add_assoc]
              exact hq_add (a + j)
            rw [hstep, hprev, hd_mid]
            ring
        -- Let k be the least index such that ¬ (nthPrime k ∣ D)
        have hex : ∃ k, ¬ (nthPrime k ∣ D) := by
          refine ⟨D + 1, ?_⟩
          intro hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          have hge : D + 1 ≤ nthPrime (D + 1) := nthPrime_strictMono.id_le (D + 1)
          omega
        classical
        let k := Nat.find hex
        have hk_not : ¬ (nthPrime k ∣ D) := Nat.find_spec hex
        have hk_lt_dvd : ∀ j < k, nthPrime j ∣ D := fun j hj => by
          by_contra hnot
          exact Nat.find_min hex hj hnot
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, nthPrime_zero] at hk_not
          exact hk_not hD_even
        have hLk_dvd : primorial k ∣ D := primorial_dvd_of_forall_dvd hk_lt_dvd
        -- Case split k = 1 vs k ≥ 2
        by_cases hk1 : k = 1
        · have hnot3 : ¬ (3 ∣ D) := by rwa [hk1, nthPrime_one] at hk_not
          have hm_le : b - a + 1 ≤ 1 :=
            prime_ap_bound_three hq_prime hq_ge5 ha_ge2 hnot3 hap
          have hw_ge1 : 1 ≤ w D := by
            dsimp [w]
            simp only [hD_even, ↓reduceIte]
            omega
          omega
        · have hk2 : 2 ≤ k := by omega
          have h6_dvd : 6 ∣ D := by
            rw [← primorial_two]
            exact dvd_trans (primorial_dvd_of_le hk2) hLk_dvd
          have hD_gt_pk : nthPrime k < D :=
            lt_of_lt_of_le (nthPrime_lt_primorial hk2) (Nat.le_of_dvd (by omega) hLk_dvd)
          have hm_le : b - a + 1 ≤ nthPrime k - 1 :=
            prime_ap_bound_gt hq_prime (nthPrime_prime k) hD_gt_pk hk_not hap
          -- Also k ≤ X + 2 since k ≤ primorial k ≤ D ≤ X
          have hk_le_X : k ≤ X :=
            le_trans (k_le_primorial k) (le_trans (Nat.le_of_dvd (by omega) hLk_dvd) hDX.2)
          -- Lower bound w D by telescoping on Ico 2 k ⊆ Ico 2 (X + 2)
          have hIco_sub : Finset.Ico 2 k ⊆ Finset.Ico 2 (X + 2) := by
            intro j hj
            simp only [Finset.mem_Ico] at hj ⊢
            exact ⟨hj.1, by omega⟩
          have hsum_ge :
              ∑ j ∈ Finset.Ico 2 k, (nthPrime (j + 1) - nthPrime j) ≤
              ∑ j ∈ Finset.Ico 2 (X + 2),
                if primorial (j + 1) ∣ D then nthPrime (j + 1) - nthPrime j else 0 := by
            calc ∑ j ∈ Finset.Ico 2 k, (nthPrime (j + 1) - nthPrime j)
                = ∑ j ∈ Finset.Ico 2 k,
                    if primorial (j + 1) ∣ D then nthPrime (j + 1) - nthPrime j else 0 := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  simp only [Finset.mem_Ico] at hj
                  have hdvd_j : primorial (j + 1) ∣ D :=
                    dvd_trans (primorial_dvd_of_le (Nat.succ_le_of_lt hj.2)) hLk_dvd
                  simp [hdvd_j]
              _ ≤ ∑ j ∈ Finset.Ico 2 (X + 2),
                    if primorial (j + 1) ∣ D then nthPrime (j + 1) - nthPrime j else 0 :=
                  Finset.sum_le_sum_of_subset hIco_sub
          have htelescope : ∑ j ∈ Finset.Ico 2 k, (nthPrime (j + 1) - nthPrime j) = nthPrime k - 5 := by
            have htel : ∀ r, 2 ≤ r → ∑ j ∈ Finset.Ico 2 r, (nthPrime (j + 1) - nthPrime j) = nthPrime r - nthPrime 2 := by
              intro r hr
              induction r, hr using Nat.le_induction with
              | base => simp
              | succ r hr ih =>
                rw [Finset.sum_Ico_succ_top hr, ih]
                have hle1 : nthPrime 2 ≤ nthPrime r := nthPrime_strictMono.monotone hr
                have hle2 : nthPrime r ≤ nthPrime (r + 1) := nthPrime_strictMono.monotone (Nat.le_succ r)
                omega
            rw [htel k hk2, nthPrime_two]
          have hp_ge5 : 5 ≤ nthPrime k := by
            calc 5 = nthPrime 2 := nthPrime_two.symm
              _ ≤ nthPrime k := nthPrime_strictMono.monotone hk2
          have hw_ge : nthPrime k - 1 ≤ w D := by
            dsimp [w]
            simp only [hD_even, h6_dvd, ↓reduceIte]
            omega
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _
    -- Sum hfiber_le over D ∈ Icc 1 X
    have hsum_nat : N - 1 ≤ ∑ D ∈ Finset.Icc 1 X, w D := by
      rw [hcard_eq]
      exact Finset.sum_le_sum hfiber_le
    -- Evaluate ∑ D ∈ Icc 1 X, w D
    have hw_sum :
        ∑ D ∈ Finset.Icc 1 X, w D =
        X / 2 + 3 * (X / 6) +
        ∑ j ∈ Finset.Ico 2 (X + 2), (nthPrime (j + 1) - nthPrime j) * (X / primorial (j + 1)) := by
      simp only [w, Finset.sum_add_distrib]
      have h1 : ∑ D ∈ Finset.Icc 1 X, (if 2 ∣ D then 1 else 0) = X / 2 := by
        rw [Finset.sum_boole, Nat.cast_id]
        exact card_multiples_Icc 2 X (by norm_num)
      have h2 : ∑ D ∈ Finset.Icc 1 X, (if 6 ∣ D then 3 else 0) = 3 * (X / 6) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [card_multiples_Icc 6 X (by norm_num)]
      have h3 :
          ∑ D ∈ Finset.Icc 1 X,
            ∑ j ∈ Finset.Ico 2 (X + 2),
              (if primorial (j + 1) ∣ D then nthPrime (j + 1) - nthPrime j else 0) =
          ∑ j ∈ Finset.Ico 2 (X + 2),
            (nthPrime (j + 1) - nthPrime j) * (X / primorial (j + 1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [card_multiples_Icc (primorial (j + 1)) X (primorial_pos _)]
      rw [h1, h2, h3]
    -- Move to ℝ and bound by (23 / 21) * X
    have hreal : ((N - 1 : ℕ) : ℝ) ≤ (23 / 21 : ℝ) * (X : ℝ) := by
      have hsum_r : ((N - 1 : ℕ) : ℝ) ≤ ((∑ D ∈ Finset.Icc 1 X, w D : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      rw [hw_sum] at hsum_r
      push_cast at hsum_r
      have hdiv2 : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
        exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := X) (n := 2))
      have hdiv6 : ((X / 6 : ℕ) : ℝ) ≤ (X : ℝ) / 6 := by
        exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := X) (n := 6))
      have hdivj :
          ∑ j ∈ Finset.Ico 2 (X + 2),
            ((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) * ((X / primorial (j + 1) : ℕ) : ℝ) ≤
          (X : ℝ) * ∑ j ∈ Finset.Ico 2 (X + 2),
            (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hd : ((X / primorial (j + 1) : ℕ) : ℝ) ≤ (X : ℝ) / (primorial (j + 1) : ℝ) :=
          Nat.cast_div_le
        have hnn : (0 : ℝ) ≤ ((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) := Nat.cast_nonneg _
        calc ((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) * ((X / primorial (j + 1) : ℕ) : ℝ)
            ≤ ((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) * ((X : ℝ) / (primorial (j + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hd hnn
          _ = (X : ℝ) * (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) := by ring
      have hwb := weight_sum_bound (X + 2)
      have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      calc ((N - 1 : ℕ) : ℝ)
          ≤ ((X / 2 : ℕ) : ℝ) + 3 * ((X / 6 : ℕ) : ℝ) +
              ∑ j ∈ Finset.Ico 2 (X + 2),
                ((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) * ((X / primorial (j + 1) : ℕ) : ℝ) := hsum_r
        _ ≤ (X : ℝ) / 2 + 3 * ((X : ℝ) / 6) +
              (X : ℝ) * ∑ j ∈ Finset.Ico 2 (X + 2),
                (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ)) := by linarith
        _ = (X : ℝ) * ((1 / 2 : ℝ) + 3 / 6 +
              ∑ j ∈ Finset.Ico 2 (X + 2),
                (((nthPrime (j + 1) - nthPrime j : ℕ) : ℝ) / (primorial (j + 1) : ℝ))) := by ring
        _ ≤ (X : ℝ) * (23 / 21 : ℝ) := mul_le_mul_of_nonneg_left hwb hX_nn
        _ = (23 / 21 : ℝ) * (X : ℝ) := by ring
    have hmul : (21 : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ (23 : ℝ) * (X : ℝ) := by linarith
    exact_mod_cast hmul
  -- Sum hlinear to get 357 * n^2 ≤ 920 * q n for all n ≥ 20
  have htele_all : ∀ m ≥ 2, q 2 + ∑ i ∈ Finset.Ico 2 m, d i = q m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ← Nat.add_assoc, ih, hq_add k]
  have htri_all : ∀ m ≥ 2, 2 * ∑ i ∈ Finset.Ico 2 m, (i - 1) = (m - 1) * (m - 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
      have hk1 : k + 1 - 1 = k := by omega
      have hk2 : k + 1 - 2 = k - 1 := by omega
      rw [hk1, hk2]
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega]
      ring
  have hquad : ∀ n ≥ 20, 357 * n ^ 2 ≤ 920 * q n := by
    intro n hn
    have htele : q 2 + ∑ i ∈ Finset.Ico 2 n, d i = q n := htele_all n (by omega)
    have hsum_lin : 21 * ∑ i ∈ Finset.Ico 2 n, (i - 1) ≤ 23 * ∑ i ∈ Finset.Ico 2 n, d i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact hlinear i (Finset.mem_Ico.mp hi).1
    have htri : 2 * ∑ i ∈ Finset.Ico 2 n, (i - 1) = (n - 1) * (n - 2) := htri_all n (by omega)
    have h1 : 21 * ((n - 1) * (n - 2)) ≤ 46 * q n := by
      have hle_q : ∑ i ∈ Finset.Ico 2 n, d i ≤ q n := by omega
      nlinarith
    have h2 : 17 * n ^ 2 ≤ 20 * ((n - 1) * (n - 2)) := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
      nlinarith
    nlinarith
  -- Conclude liminf ≥ 357 / 920 > 0.352 in ℝ≥0∞
  have hle_liminf : ((357 : ℝ≥0∞) / 920) ≤ Filter.liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_atTop]
    refine ⟨20, fun n hn => ?_⟩
    have hq_ineq := hquad n hn
    have hcast : (357 : ℝ≥0∞) * (n : ℝ≥0∞) ^ 2 ≤ (920 : ℝ≥0∞) * (q n : ℝ≥0∞) := by
      exact_mod_cast hq_ineq
    have h920_ne0 : (920 : ℝ≥0∞) ≠ 0 := by norm_num
    have h920_ne_top : (920 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hn2_ne0 : (n : ℝ≥0∞) ^ 2 ≠ 0 := by
      have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by omega)
      exact pow_ne_zero 2 hn_ne0
    have hn2_ne_top : (n : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
    rw [ENNReal.div_le_iff_le_mul (Or.inl h920_ne0) (Or.inl h920_ne_top)]
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn2_ne0) (Or.inl hn2_ne_top)]
    calc (357 : ℝ≥0∞) * (n : ℝ≥0∞) ^ 2
        ≤ (920 : ℝ≥0∞) * (q n : ℝ≥0∞) := hcast
      _ = (q n : ℝ≥0∞) * 920 := mul_comm _ _
  have hgt : (0.352 : ℝ≥0∞) < ((357 : ℝ≥0∞) / 920) := by
    have h1 : (0.352 : ℝ≥0∞) = ((0.352 : NNReal) : ℝ≥0∞) := rfl
    have h2 : ((357 : ℝ≥0∞) / 920) = ((357 / 920 : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num : (920 : NNReal) ≠ 0)]
      norm_num
    rw [h1, h2, ENNReal.coe_lt_coe]
    norm_num
  exact lt_of_lt_of_le hgt hle_liminf

#print axioms erdos_455.variants.liminf

end Erdos455
