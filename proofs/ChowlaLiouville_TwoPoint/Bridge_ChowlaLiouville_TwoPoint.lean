import OAI.NumberTheory.TwoPointCorrelations.FinalMain

/-!
# Certified Cross-Repo Bridge: Closure of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.{averaged_two_point, logarithmic_two_point}`

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean`):
  - `chowla_liouville_conjecture.variants.averaged_two_point` (`@[category research solved, AMS 11]`, unlinked `sorry`, 0 open PRs)
  - `chowla_liouville_conjecture.variants.logarithmic_two_point` (`@[category research solved, AMS 11]`, unlinked `sorry`, 0 open PRs)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean`):
  - `OAI.OrdinaryTwoPointCorrelations.liouville_log_saving`

Proof architecture:
1. Specialize `OAI.OrdinaryTwoPointCorrelations.liouville_log_saving` to `(a₁, a₂, b₁, b₂) = (1, 1, 0, a)`
   for any `a ≥ 1`, identifying `‖affineSum liouville liouville 1 1 0 a N‖` with
   `|∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ)|`
   to deduce `|S a N| / N → 0` as `N → ∞`.
2. `averaged_two_point` follows immediately by taking `H ≥ 1` and intersecting the finitely many
   eventual bounds `|S h N| / N < ε` over `h ∈ Finset.Icc 1 H`.
3. `logarithmic_two_point` follows from `|S a N| / N → 0` via exact summation by parts
   `∑_{n=1}^N f(n)/n = S(N)/N + ∑_{n=1}^{N-1} S(n) · (1/n - 1/(n+1))` and the elementary
   telescoping inequality `∑_{k=1}^{N-1} 1/(k+1) ≤ log N`.
-/

namespace LeanHarvest.ChowlaLiouvilleTwoPointBridge

open Filter

private def twoPointTerm (a n : ℕ) : ℝ :=
  (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ)

private def twoPointSum (a N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, twoPointTerm a n

private lemma norm_affineSum_eq_abs_twoPointSum (a N : ℕ) :
    ‖OAI.TwoPointCorrelations.affineSum
        OAI.TwoPointCorrelations.liouville OAI.TwoPointCorrelations.liouville 1 1 0 a N‖ =
      |twoPointSum a N| := by
  have hcast :
      OAI.TwoPointCorrelations.affineSum
        OAI.TwoPointCorrelations.liouville OAI.TwoPointCorrelations.liouville 1 1 0 a N =
      ((twoPointSum a N : ℝ) : ℂ) := by
    unfold OAI.TwoPointCorrelations.affineSum OAI.TwoPointCorrelations.liouville
      twoPointSum twoPointTerm
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    simp
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

private lemma tendsto_abs_twoPointSum_div (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun N : ℕ => |twoPointSum a N| / (N : ℝ)) atTop (nhds 0) := by
  obtain ⟨c, hc, hsave⟩ := OAI.OrdinaryTwoPointCorrelations.liouville_log_saving
  obtain ⟨C, hC, hbound⟩ := hsave 1 1 0 a (by omega) (by omega) (by omega)
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun N : ℕ => Real.rpow (Real.log (N : ℝ)) c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp hlog_top
  have hzero : Tendsto (fun N : ℕ => C / Real.rpow (Real.log (N : ℝ)) c) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow_top
  refine squeeze_zero' ?_ ?_ hzero
  · exact Eventually.of_forall fun N => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 3] with N hN3
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hb := hbound (N : ℝ) hN_real
    rw [Nat.floor_natCast, norm_affineSum_eq_abs_twoPointSum] at hb
    rw [div_le_iff₀ hN_pos]
    calc |twoPointSum a N|
        ≤ C * (N : ℝ) / Real.rpow (Real.log (N : ℝ)) c := hb
      _ = C / Real.rpow (Real.log (N : ℝ)) c * (N : ℝ) := by ring

/-- Certified closure of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point`. -/
theorem averaged_two_point (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      (∑ h ∈ Finset.Icc 1 H,
        |∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
            (N : ℝ)) / (H : ℝ) < ε := by
  filter_upwards [eventually_ge_atTop 1] with H hH1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hne : (Finset.Icc 1 H).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩⟩
  have hcard : ((Finset.Icc 1 H).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : H + 1 - 1 = H)
  have hall : ∀ᶠ N : ℕ in atTop, ∀ h ∈ Finset.Icc 1 H, |twoPointSum h N| / (N : ℝ) < ε := by
    rw [Filter.eventually_all_finset]
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    exact (tendsto_abs_twoPointSum_div h hh1).eventually (gt_mem_nhds hε)
  filter_upwards [hall] with N hN
  rw [div_lt_iff₀ hH_pos]
  calc ∑ h ∈ Finset.Icc 1 H, |twoPointSum h N| / (N : ℝ)
      < ∑ _h ∈ Finset.Icc 1 H, ε := Finset.sum_lt_sum_of_nonempty hne hN
    _ = ε * (H : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

private lemma summation_by_parts (a : ℕ) : ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 N, twoPointTerm a n / (n : ℝ) =
      twoPointSum a N / (N : ℝ) +
        ∑ n ∈ Finset.Icc 1 (N - 1),
          twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [twoPointSum]
  | succ k hk ih =>
    have hIcc_k1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hS_step : twoPointSum a (k + 1) = twoPointSum a k + twoPointTerm a (k + 1) := by
      unfold twoPointSum
      rw [hIcc_k1, Finset.sum_insert hnotmem, add_comm]
    have hIcc_tail : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem_k : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_k1, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    rw [hIcc_tail, Finset.sum_insert hnotmem_k, hS_step]
    ring

private lemma harmonic_tail_le_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    simp only [Nat.add_sub_cancel]
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        ring
      linarith
    linarith

/-- Certified closure of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point`. -/
theorem logarithmic_two_point (a : ℕ) (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
            Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_abs_twoPointSum_div a ha) (ε / 4) (by positivity)
  let M : ℕ := max M₀ 3
  have hM_ge : ∀ n : ℕ, M ≤ n → |twoPointSum a n| ≤ (ε / 4) * (n : ℝ) := by
    intro n hn
    have h1 := hM₀ n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 3 ≤ n := (le_max_right _ _).trans hn
      positivity
    exact (div_le_iff₀ hn_pos).mp h1.le
  let K : ℝ := ∑ n ∈ Finset.Icc 1 (M - 1),
    |twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlog_top.eventually (eventually_ge_atTop (max 1 (4 * K / ε + 1))))
  refine ⟨max (max N₀ (M + 1)) 3, fun N hN => ?_⟩
  have hN_N0 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_M1 : M + 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (le_max_left _ _).trans (hN₀ N hN_N0)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_big : 4 * K / ε + 1 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans (hN₀ N hN_N0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos]
  change |∑ n ∈ Finset.Icc 1 N, twoPointTerm a n / (n : ℝ)| / Real.log (N : ℝ) < ε
  rw [summation_by_parts a N hN1]
  -- Split the summation-by-parts sum at M - 1
  have hsplit : Finset.Icc 1 (N - 1) = Finset.Icc 1 (M - 1) ∪ Finset.Icc M (N - 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M (N - 1)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hterm1 : |twoPointSum a N / (N : ℝ)| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    exact hM_ge N (by omega)
  have hterm2 : |∑ n ∈ Finset.Icc 1 (M - 1),
      twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤ K :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm3 : |∑ n ∈ Finset.Icc M (N - 1),
      twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤ (ε / 4) * Real.log (N : ℝ) := by
    calc |∑ n ∈ Finset.Icc M (N - 1),
            twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Icc M (N - 1),
            |twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc M (N - 1), (ε / 4) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnM : M ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 3 ≤ n := (le_max_right _ _).trans hnM
            positivity
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hdiff : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp [hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
            ring
          rw [abs_mul, hdiff,
            abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by positivity)]
          calc |twoPointSum a n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
              ≤ ((ε / 4) * (n : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right (hM_ge n hnM) (by positivity)
            _ = (ε / 4) * (1 / ((n + 1 : ℕ) : ℝ)) := by
                field_simp [hn_pos.ne', hn1_pos.ne']
      _ = (ε / 4) * ∑ n ∈ Finset.Icc M (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / 4) * ∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [Finset.mem_Icc] at hn ⊢
            omega
          · intro n _ _; positivity
      _ ≤ (ε / 4) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left (harmonic_tail_le_log N hN1) (by positivity)
  have htri : |twoPointSum a N / (N : ℝ) +
      ((∑ n ∈ Finset.Icc 1 (M - 1),
          twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Finset.Icc M (N - 1),
          twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))))| ≤
      ε / 4 + K + (ε / 4) * Real.log (N : ℝ) := by
    have h1 := abs_add_le (twoPointSum a N / (N : ℝ))
      ((∑ n ∈ Finset.Icc 1 (M - 1),
          twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Finset.Icc M (N - 1),
          twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))))
    have h2 := abs_add_le
      (∑ n ∈ Finset.Icc 1 (M - 1),
        twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
      (∑ n ∈ Finset.Icc M (N - 1),
        twoPointSum a n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
    linarith
  have hK_lt : K < (ε / 4) * Real.log (N : ℝ) := by
    have h1 : 4 * K / ε < Real.log (N : ℝ) := by linarith
    have h2 : 4 * K < Real.log (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  rw [div_lt_iff₀ hlog_pos]
  nlinarith

#print axioms averaged_two_point
#print axioms logarithmic_two_point

end LeanHarvest.ChowlaLiouvilleTwoPointBridge
