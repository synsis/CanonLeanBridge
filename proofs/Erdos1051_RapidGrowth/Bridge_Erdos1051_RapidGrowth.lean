import Papers.arxiv_2101_05257.ErdosStraus

/-!
# Bridge: `FormalConjectures/ErdosProblems/1051.lean` (`erdos_1051.variants.rapid_growth`)

Proves `Erdos1051.erdos_1051.variants.rapid_growth` (Erdős 1988: if $a_0 < a_1 < \cdots$ is a
strictly increasing sequence of integers satisfying $a_{n+1} \ge C a_n^2$ for some $C > 0$, then
$\sum_{n=0}^\infty \frac{1}{a_n a_{n+1}}$ is irrational) from
`Papers.arxiv_2101_05257.erdos_straus_thm_2_1` in
`google-deepmind/formal-papers-2021 :: arxiv/2101.05257`
(Angeliki Koutsoukou-Argyraki, Wenda Li, and Lawrence C. Paulson,
*Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL*,
`arXiv:2101.05257v2`).
-/

open Filter Finset
open scoped Topology

namespace Erdos1051

/--
The series $\sum_{n=0}^\infty \frac{1}{a_n \cdot a_{n+1}}$.
-/
noncomputable def ErdosSeries (a : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))

private lemma two_pow_ge_add_sq : ∀ k : ℕ, 6 ≤ k → k * k + k ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2 : (m + 1) * (m + 1) + (m + 1) ≤ 2 * (m * m + m) := by nlinarith
    omega

/--
Erdős [Er88c] notes that if the sequence grows rapidly to infinity (specifically, if
$a_{n+1} \geq C \cdot a_n^2$ for some constant $C > 0$), then the series is irrational.
-/
theorem erdos_1051.variants.rapid_growth (a : ℕ → ℤ) (h_mono : StrictMono a)
    (h_rapid : ∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) :
    Irrational (ErdosSeries a) := by
  obtain ⟨C, hC_pos, hC⟩ := h_rapid
  -- Since `a` is strictly increasing in `ℤ`, `a n → +∞`.
  have ha_ge : ∀ n : ℕ, a 0 + (n : ℤ) ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hlt : a k < a (k + 1) := h_mono (Nat.lt_succ_self k)
      omega
  -- Choose a shift `N₀` such that for all `k`, `a (N₀ + k) ≥ 2` and `C * a (N₀ + k) ≥ 2`.
  obtain ⟨N₀, hN₀_ge⟩ : ∃ N₀ : ℕ, (max 2 (2 / C) : ℝ) ≤ (a N₀ : ℝ) := by
    let B : ℤ := Int.ceil (max 2 (2 / C)) + |a 0| + 1
    refine ⟨B.toNat, ?_⟩
    have hB_nn : (0 : ℤ) ≤ B := by
      have h2 : (2 : ℝ) ≤ max 2 (2 / C) := le_max_left _ _
      have hceil : (2 : ℤ) ≤ Int.ceil (max 2 (2 / C)) := by
        exact_mod_cast (show (2 : ℝ) ≤ (Int.ceil (max 2 (2 / C)) : ℝ) from h2.trans (Int.le_ceil _))
      have habs : (0 : ℤ) ≤ |a 0| := abs_nonneg _
      omega
    have h1 : a 0 + B ≤ a B.toNat := by
      have := ha_ge B.toNat
      rwa [Int.toNat_of_nonneg hB_nn] at this
    have h2 : Int.ceil (max 2 (2 / C)) ≤ a B.toNat := by
      have := neg_abs_le (a 0)
      omega
    exact (Int.le_ceil _).trans (by exact_mod_cast h2)
  let u : ℕ → ℤ := fun k ↦ a (N₀ + k)
  have hu_mono : StrictMono u := fun i j hij ↦ h_mono (Nat.add_lt_add_left hij N₀)
  have hu_ge : ∀ k : ℕ, (max 2 (2 / C) : ℝ) ≤ (u k : ℝ) := fun k ↦
    hN₀_ge.trans (by exact_mod_cast hu_mono.monotone (Nat.zero_le k))
  have hu_two : ∀ k : ℕ, 2 ≤ u k := fun k ↦ by
    have h := (le_max_left (2 : ℝ) (2 / C)).trans (hu_ge k)
    exact_mod_cast h
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by have := hu_two k; omega
  have hu_rapid : ∀ k : ℕ, C * (u k : ℝ) ^ 2 ≤ (u (k + 1) : ℝ) := fun k ↦ by
    simpa [u, Nat.add_assoc] using hC (N₀ + k)
  -- Scaled sequence `v k = C * u k` satisfies `v k ≥ 2` and `v (k + 1) ≥ (v k)^2`.
  let v : ℕ → ℝ := fun k ↦ C * (u k : ℝ)
  have hv_two : ∀ k : ℕ, 2 ≤ v k := fun k ↦ by
    have h := (le_max_right (2 : ℝ) (2 / C)).trans (hu_ge k)
    dsimp only [v]
    have := (div_le_iff₀ hC_pos).mp h
    linarith
  have hv_sq : ∀ k : ℕ, (v k) ^ 2 ≤ v (k + 1) := fun k ↦ by
    dsimp only [v]
    have h := mul_le_mul_of_nonneg_left (hu_rapid k) hC_pos.le
    linarith [show C * (C * (u k : ℝ) ^ 2) = (C * (u k : ℝ)) ^ 2 by ring]
  have hv_exp : ∀ k : ℕ, (2 : ℝ) ^ (2 ^ k) ≤ v k := by
    intro k
    induction k with
    | zero => simpa using hv_two 0
    | succ m ih =>
      have hpow : (2 : ℝ) ^ (2 ^ (m + 1)) = ((2 : ℝ) ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hpow]
      exact (pow_le_pow_left₀ (by positivity) ih 2).trans (hv_sq m)
  have hv_prod : ∀ k : ℕ, (∏ i ∈ Finset.range k, v i) ≤ v k := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.prod_range_zero]
      linarith [hv_two 0]
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hv_nn : 0 ≤ v m := by linarith [hv_two m]
      calc (∏ i ∈ Finset.range m, v i) * v m
          ≤ v m * v m := mul_le_mul_of_nonneg_right ih hv_nn
        _ = (v m) ^ 2 := (sq _).symm
        _ ≤ v (m + 1) := hv_sq m
  -- Set up Erdős–Straus sequences `α` and `b` so `b k / ∏_{i ≤ k} α i = 1 / (u k * u (k + 1))`.
  let α : ℕ → ℤ := fun k ↦ match k with
    | 0 => u 0 * u 1
    | m + 1 => u (m + 2)
  let b : ℕ → ℤ := fun k ↦ match k with
    | 0 => 1
    | m + 1 => ∏ i ∈ Finset.range (m + 1), u i
  have hα_pos : ∀ k, 0 < α k := by
    intro k
    cases k with
    | zero => exact mul_pos (hu_pos 0) (hu_pos 1)
    | succ m => exact hu_pos (m + 2)
  have hα_gt : ∀ᶠ k in atTop, 1 < α k := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    cases k with
    | zero =>
      have h0 := hu_two 0; have h1 := hu_two 1
      dsimp only [α]; nlinarith
    | succ m =>
      have := hu_two (m + 2); dsimp only [α]; omega
  have hb_pos : ∀ k, 0 < b k := by
    intro k
    cases k with
    | zero => simp [b]
    | succ m =>
      dsimp only [b]
      exact Finset.prod_pos fun i _ ↦ hu_pos i
  have hprod_α : ∀ k : ℕ, (∏ i ∈ Finset.Iic k, α i) = ∏ i ∈ Finset.range (k + 2), u i := by
    intro k
    induction k with
    | zero =>
      simp [α, Finset.prod_range_succ]
    | succ m ih =>
      have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
        ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hIic, Finset.prod_insert (by simp), ih, mul_comm]
      exact (Finset.prod_range_succ u (m + 2)).symm
  have hterm_eq : ∀ k : ℕ,
      (b k : ℝ) / (∏ i ∈ Finset.Iic k, (α i : ℝ)) = 1 / ((u k : ℝ) * (u (k + 1) : ℝ)) := by
    intro k
    have hprod_r : (∏ i ∈ Finset.Iic k, (α i : ℝ)) = ∏ i ∈ Finset.range (k + 2), (u i : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) (hprod_α k)
      simpa using this
    rw [hprod_r, Finset.prod_range_succ, Finset.prod_range_succ]
    have hu_ne : ∀ i, (u i : ℝ) ≠ 0 := fun i ↦ by
      have : (0 : ℝ) < (u i : ℝ) := by exact_mod_cast hu_pos i
      exact this.ne'
    cases k with
    | zero =>
      simp [b]
    | succ m =>
      have hbr : (b (m + 1) : ℝ) = ∏ i ∈ Finset.range (m + 1), (u i : ℝ) := by
        dsimp only [b]; push_cast; rfl
      rw [hbr]
      have hp_ne : (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu_ne i
      field_simp [hp_ne, hu_ne (m + 1), hu_ne (m + 2)]
  -- Show `(b k : ℝ) / (α k : ℝ) → 0`.
  have hratio_zero : Tendsto (fun k : ℕ ↦ (b k : ℝ) / (α k : ℝ)) atTop (𝓝 0) := by
    let M : ℝ := max 1 (1 / C)
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hinvC_le : 1 / C ≤ M := le_max_right _ _
    -- Find `K ≥ 6` such that `M ≤ 2 ^ K`.
    obtain ⟨K, hK6, hMK⟩ : ∃ K : ℕ, 6 ≤ K ∧ M ≤ (2 : ℝ) ^ K := by
      obtain ⟨n, hn⟩ := exists_nat_gt M
      refine ⟨max 6 n, le_max_left _ _, ?_⟩
      have h1 : (n : ℝ) ≤ (max 6 n : ℕ) := by exact_mod_cast le_max_right 6 n
      have h2 : ((max 6 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (max 6 n) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := max 6 n)).le
      linarith
    have hbound : ∀ k : ℕ, K ≤ k →
        |(b k : ℝ) / (α k : ℝ)| ≤ C * (1 / 2 : ℝ) ^ k := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        have hpos_ratio : 0 ≤ (b (m + 1) : ℝ) / (α (m + 1) : ℝ) := by
          have hb0 : (0 : ℝ) < (b (m + 1) : ℝ) := by exact_mod_cast hb_pos (m + 1)
          have hα0 : (0 : ℝ) < (α (m + 1) : ℝ) := by exact_mod_cast hα_pos (m + 1)
          positivity
        rw [abs_of_nonneg hpos_ratio]
        have hbr : (b (m + 1) : ℝ) = ∏ i ∈ Finset.range (m + 1), (u i : ℝ) := by
          dsimp only [b]; push_cast; rfl
        have hαr : (α (m + 1) : ℝ) = (u (m + 2) : ℝ) := rfl
        rw [hbr, hαr]
        have hprod_u : C ^ (m + 1) * (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) ≤
            C * (u (m + 1) : ℝ) := by
          have hv := hv_prod (m + 1)
          have hfact : (∏ i ∈ Finset.range (m + 1), v i) =
              C ^ (m + 1) * (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) := by
            simp only [v, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          rwa [hfact] at hv
        have hu1_pos : (0 : ℝ) < (u (m + 1) : ℝ) := by exact_mod_cast hu_pos (m + 1)
        have hu2_pos : (0 : ℝ) < (u (m + 2) : ℝ) := by exact_mod_cast hu_pos (m + 2)
        have hstep1 : (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) / (u (m + 2) : ℝ) ≤
            C * (1 / C) ^ (m + 1) / v (m + 1) := by
          have hCpow : 0 < C ^ (m + 1) := pow_pos hC_pos _
          have hv1_pos : 0 < v (m + 1) := by dsimp only [v]; positivity
          have hrap := hu_rapid (m + 1)
          rw [div_le_div_iff₀ hu2_pos hv1_pos]
          have hprod_le : (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) ≤
              C * (u (m + 1) : ℝ) * (1 / C) ^ (m + 1) := by
            have := mul_le_mul_of_nonneg_left hprod_u (by positivity : 0 ≤ (1 / C) ^ (m + 1))
            have hcancel : (1 / C) ^ (m + 1) * (C ^ (m + 1) *
                ∏ i ∈ Finset.range (m + 1), (u i : ℝ)) =
                ∏ i ∈ Finset.range (m + 1), (u i : ℝ) := by
              rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hC_pos.ne', one_pow, one_mul]
            linarith
          calc (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) * v (m + 1)
              ≤ (C * (u (m + 1) : ℝ) * (1 / C) ^ (m + 1)) * (C * (u (m + 1) : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod_le hv1_pos.le
            _ = C * (1 / C) ^ (m + 1) * (C * (u (m + 1) : ℝ) ^ 2) := by ring
            _ ≤ C * (1 / C) ^ (m + 1) * (u (m + 2) : ℝ) :=
                mul_le_mul_of_nonneg_left hrap (by positivity)
        have hstep2 : C * (1 / C) ^ (m + 1) / v (m + 1) ≤
            C * M ^ (m + 1) / (2 : ℝ) ^ (2 ^ (m + 1)) := by
          have hpow1 : (1 / C) ^ (m + 1) ≤ M ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) hinvC_le _
          have hexp1 : (2 : ℝ) ^ (2 ^ (m + 1)) ≤ v (m + 1) := hv_exp (m + 1)
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (m + 1)) := by positivity
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow1 hC_pos.le)
            h2pos hexp1
        have hstep3 : M ^ (m + 1) / (2 : ℝ) ^ (2 ^ (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
          have hM_le : M ^ (m + 1) ≤ (2 : ℝ) ^ ((m + 1) * (m + 1)) := by
            have hK_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (m + 1) :=
              pow_le_pow_right₀ (by norm_num) hk
            calc M ^ (m + 1)
                ≤ ((2 : ℝ) ^ (m + 1)) ^ (m + 1) :=
                  pow_le_pow_left₀ (by positivity) (hMK.trans hK_le) _
              _ = (2 : ℝ) ^ ((m + 1) * (m + 1)) := (pow_mul _ _ _).symm
          have hexp_le : (m + 1) * (m + 1) + (m + 1) ≤ 2 ^ (m + 1) :=
            two_pow_ge_add_sq (m + 1) (by omega)
          have h2le : (2 : ℝ) ^ ((m + 1) * (m + 1)) * (2 : ℝ) ^ (m + 1) ≤
              (2 : ℝ) ^ (2 ^ (m + 1)) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hexp_le
          rw [div_le_iff₀ (by positivity), one_div, inv_pow, mul_comm, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          calc M ^ (m + 1) * (2 : ℝ) ^ (m + 1)
              ≤ (2 : ℝ) ^ ((m + 1) * (m + 1)) * (2 : ℝ) ^ (m + 1) :=
                mul_le_mul_of_nonneg_right hM_le (by positivity)
            _ ≤ (2 : ℝ) ^ (2 ^ (m + 1)) := h2le
        calc (∏ i ∈ Finset.range (m + 1), (u i : ℝ)) / (u (m + 2) : ℝ)
            ≤ C * M ^ (m + 1) / (2 : ℝ) ^ (2 ^ (m + 1)) := hstep1.trans hstep2
          _ = C * (M ^ (m + 1) / (2 : ℝ) ^ (2 ^ (m + 1))) := mul_div_assoc _ _ _
          _ ≤ C * (1 / 2 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left hstep3 hC_pos.le
    have hgeom : Tendsto (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
    refine squeeze_zero_norm' ?_ hgeom
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [Real.norm_eq_abs]
    exact hbound k hk
  -- Deduce Erdős–Straus hypothesis `|(b k : ℝ)| / ((α (k - 1) : ℝ) * α k) → 0`.
  have hes_lim : Tendsto (fun k : ℕ ↦ |(b k : ℝ)| / ((α (k - 1) : ℝ) * (α k : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ by
      have h1 : (0 : ℝ) < (α (k - 1) : ℝ) := by exact_mod_cast hα_pos (k - 1)
      have h2 : (0 : ℝ) < (α k : ℝ) := by exact_mod_cast hα_pos k
      positivity) (fun k ↦ ?_) hratio_zero
    have h1 : (1 : ℝ) ≤ (α (k - 1) : ℝ) := by exact_mod_cast hα_pos (k - 1)
    have h2 : (0 : ℝ) < (α k : ℝ) := by exact_mod_cast hα_pos k
    have hb0 : (0 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast (hb_pos k).le
    rw [abs_of_nonneg hb0]
    exact div_le_div_of_nonneg_left hb0 h2 (le_mul_of_one_le_left h2.le h1)
  -- Apply `Papers.arxiv_2101_05257.erdos_straus_thm_2_1` to prove the tail series is irrational.
  have htail_summable : Summable (fun k : ℕ ↦ (b k : ℝ) / ∏ i ∈ Finset.Iic k, (α i : ℝ)) :=
    Papers.arxiv_2101_05257.summable_div_prod_of_tendsto_zero b α hα_pos hα_gt hes_lim
  have htail_irr : Irrational (∑' k : ℕ, (b k : ℝ) / ∏ i ∈ Finset.Iic k, (α i : ℝ)) := by
    intro hrat
    obtain ⟨B, hB_pos, c, hc⟩ :=
      (Papers.arxiv_2101_05257.erdos_straus_thm_2_1 b α hα_pos hα_gt hes_lim).mp hrat
    have hB_ratio : Tendsto (fun k : ℕ ↦ (B : ℝ) * ((b k : ℝ) / (α k : ℝ))) atTop (𝓝 0) := by
      simpa using hratio_zero.const_mul (B : ℝ)
    have hsmall : ∀ᶠ k in atTop, (B : ℝ) * ((b k : ℝ) / (α k : ℝ)) < 1 / 2 :=
      hB_ratio.eventually (gt_mem_nhds (by norm_num))
    have hc_zero : ∀ᶠ k in atTop, c k = 0 := by
      filter_upwards [hc, hsmall] with k ⟨hrec, hck1⟩ hsm
      have hα_pos_r : (0 : ℝ) < (α k : ℝ) := by exact_mod_cast hα_pos k
      have hb_pos_r : (0 : ℝ) < (b k : ℝ) := by exact_mod_cast hb_pos k
      have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hrec_r : (B : ℝ) * (b k : ℝ) = (c k : ℝ) * (α k : ℝ) - (c (k + 1) : ℝ) := by
        exact_mod_cast hrec
      have hck_eq : (c k : ℝ) = (B : ℝ) * ((b k : ℝ) / (α k : ℝ)) + (c (k + 1) : ℝ) / (α k : ℝ) := by
        field_simp [hα_pos_r.ne']
        linarith
      have hlt1 : |(c k : ℝ)| < 1 := by
        have h2 : |(c (k + 1) : ℝ) / (α k : ℝ)| < 1 / 2 := by
          rw [abs_div, abs_of_pos hα_pos_r, div_lt_iff₀ hα_pos_r]
          linarith
        have h1 : |(B : ℝ) * ((b k : ℝ) / (α k : ℝ))| < 1 / 2 := by
          rw [abs_of_pos (by positivity)]
          exact hsm
        rw [hck_eq]
        exact (abs_add_le _ _).trans_lt (by linarith)
      have hlt1_int : |c k| < 1 := by exact_mod_cast hlt1
      exact abs_lt.mp hlt1_int |> fun ⟨h1, h2⟩ ↦ by omega
    have hboth : ∀ᶠ k in atTop, B * b k = c k * α k - c (k + 1) ∧ c k = 0 ∧ c (k + 1) = 0 := by
      filter_upwards [hc, hc_zero, (tendsto_add_atTop_nat 1).eventually hc_zero] with k h1 h2 h3
      exact ⟨h1.1, h2, h3⟩
    obtain ⟨k, hrec, hck, hck1⟩ := hboth.exists
    rw [hck, hck1] at hrec
    have : 0 < B * b k := mul_pos hB_pos (hb_pos k)
    omega
  -- Relate `ErdosSeries a` to a rational finite prefix plus the shifted tail series.
  have hshift_summable : Summable (fun k : ℕ ↦ 1 / ((a (k + N₀) : ℝ) * (a (k + N₀ + 1) : ℝ))) := by
    refine htail_summable.congr fun k ↦ ?_
    rw [hterm_eq k]
    simp only [u, Nat.add_comm k N₀, Nat.add_assoc]
  have hfull_summable : Summable (fun n : ℕ ↦ 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) :=
    (summable_nat_add_iff N₀).mp hshift_summable
  have hsplit : ErdosSeries a =
      (∑ i ∈ Finset.range N₀, (1 / ((a i : ℝ) * (a (i + 1) : ℝ)))) +
      (∑' k : ℕ, (b k : ℝ) / ∏ i ∈ Finset.Iic k, (α i : ℝ)) := by
    rw [ErdosSeries, ← hfull_summable.sum_add_tsum_nat_add N₀]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [hterm_eq k]
    simp only [u, Nat.add_comm k N₀, Nat.add_assoc]
  have hprefix_rat : (∑ i ∈ Finset.range N₀, (1 / ((a i : ℝ) * (a (i + 1) : ℝ)))) ∈
      Set.range ((↑) : ℚ → ℝ) := by
    refine ⟨∑ i ∈ Finset.range N₀, (1 / ((a i : ℚ) * (a (i + 1) : ℚ))), ?_⟩
    push_cast
    rfl
  obtain ⟨q, hq⟩ := hprefix_rat
  rw [hsplit, ← hq]
  exact htail_irr.ratCast_add q

end Erdos1051

#print axioms Erdos1051.erdos_1051.variants.rapid_growth
