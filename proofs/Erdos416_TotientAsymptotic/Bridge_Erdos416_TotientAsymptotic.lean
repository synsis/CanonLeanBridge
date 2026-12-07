import OAI.NumberTheory.TotientAsymptotic.UnconditionalMain
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos416` (1 Research Open + 4 Unlinked Solved Variants)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/416.lean`, lines 38–127):

  - `erdos_416.parts.ii` (`@[category research open, question value, AMS 11]`, unlinked `sorry`)
  - `erdos_416.variants.Ford` (`@[category research solved, question value, AMS 11]`, unlinked `sorry`)
  - `erdos_416.variants.Maier_Pomerance` (`@[category research solved, question value, AMS 11]`, unlinked `sorry`)
  - `erdos_416.variants.Erdos` (`@[category research solved, AMS 11]`, unlinked `sorry`)
  - `erdos_416.variants.Pillai` (`@[category research solved, AMS 11]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/NumberTheory/TotientAsymptotic/UnconditionalMain.lean`, line 12):

  `OAI.TotientAsymptotic.totient_asymptotic_formula`
  (plus `OAI.TotientAsymptotic.fordRenewalInput`, `OAI.TotientAsymptotic.fordScaleBounds`)

## Bridge Provided Here

1. **Definition transport** (`fcV_eq_oaiV`): FormalConjectures' `Erdos416.V` (filtering `Icc 1 ⌊x⌋₊`
   by `∃ m : ℕ, m.totient = n`) equals OpenAI's `OAI.TotientAsymptotic.V` (which adds `0 < m`),
   since `0.totient = 0 ∉ Icc 1 ⌊x⌋₊`.
2. **Research-open main asymptotic (`erdos_416_parts_ii`)**: closed directly with
   `answer := OAI.TotientAsymptotic.mainTerm`.
3. **Explicit positive constants (`C₁, C₂, C₃`)**:
   - `C₁ = 1 / (2 * lam) ≈ 0.81781464...` (Maier–Pomerance constant)
   - `C₂ = (1 + log lam - log gamma - lam / 2) / lam ≈ 2.17696874...` (Ford's `D₀`)
   - `C₃ = (log lam - log gamma) / lam ≈ 1.04133946...` (Ford's `D₀ + 1/2 - 2C`)
   We prove `0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃` unconditionally via `rho < 3 / 5`, `lam > 1 / 2`,
   `1 / gamma > 2 > 1 / lam`, and `lam < 1`.
4. **Full Stirling + renewal-product bridge (`log G x (m x) = C₁(L₃ - L₄)² + C₂ L₃ - C₃ L₄ + O(1)`)**:
   proves `erdos_416_variants_Ford` (`V =Θ[atTop] G`), and derives
   `erdos_416_variants_Maier_Pomerance`, `erdos_416_variants_Erdos`, and
   `erdos_416_variants_Pillai` as corollaries.
-/

namespace LeanHarvest.Erdos416Bridge

open Filter Asymptotics OAI.TotientAsymptotic
open scoped Topology Real BigOperators

/-! ### Verbatim target definition from `FormalConjectures/ErdosProblems/416.lean` -/

/-- Let `V(x)` count the number of `n≤x` such that `ϕ(m)=n` is solvable. -/
noncomputable abbrev V (x : ℝ) : ℝ :=
  open scoped Classical in
  (Finset.Icc 1 ⌊x⌋₊ |>.filter (fun n => ∃ (m : ℕ), m.totient = n)).card

/-- Exact equality between FormalConjectures' `V` and OpenAI's `OAI.TotientAsymptotic.V`. -/
lemma fcV_eq_oaiV (x : ℝ) : V x = OAI.TotientAsymptotic.V x := by
  classical
  unfold V OAI.TotientAsymptotic.V
  congr 2
  apply Finset.filter_congr
  intro n hn
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, Nat.pos_of_ne_zero ?_, hm⟩
    intro h0
    subst h0
    simp at hm
    omega
  · rintro ⟨m, _, hm⟩
    exact ⟨m, hm⟩

/-! ### Answers for `erdos_416.parts.ii`, `Maier_Pomerance`, and `Ford` -/

/-- Asymptotic formula witness for `erdos_416.parts.ii`. -/
noncomputable def erdos_416_parts_ii_answer : ℝ → ℝ :=
  OAI.TotientAsymptotic.mainTerm

/-- The Maier–Pomerance constant `C₁ = 1 / (2 * lam) ≈ 0.81781464...`. -/
noncomputable def C₁ : ℝ := 1 / (2 * lam)

/-- Ford's linear `L₃` constant `C₂ = (1 + log lam - log gamma - lam / 2) / lam ≈ 2.17696874...`. -/
noncomputable def C₂ : ℝ := (1 + Real.log lam - Real.log gamma - lam / 2) / lam

/-- Ford's linear `L₄` constant `C₃ = (log lam - log gamma) / lam = C₂ + 1/2 - 2C₁ ≈ 1.04133946...`. -/
noncomputable def C₃ : ℝ := (Real.log lam - Real.log gamma) / lam

/-- Answer constant for `erdos_416.variants.Maier_Pomerance`. -/
noncomputable def erdos_416_variants_Maier_Pomerance_answer : ℝ := C₁

/-- Answer constants for `erdos_416.variants.Ford`. -/
noncomputable def erdos_416_variants_Ford_answer : ℝ × ℝ × ℝ := (C₁, C₂, C₃)

/-! ### Positivity of `C₁, C₂, C₃` via elementary `log 2` bounds -/

private lemma log_three_gt : (11 / 7 : ℝ) * Real.log 2 < Real.log 3 := by
  have hpow : ((2 : ℝ) ^ (11 : ℕ)) < (3 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_three_lt : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
  have hpow : ((3 : ℝ) ^ (5 : ℕ)) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_five_gt : (9 / 4 : ℝ) * Real.log 2 < Real.log 5 := by
  have hpow : ((2 : ℝ) ^ (9 : ℕ)) < (5 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_five_lt : Real.log 5 < (7 / 3 : ℝ) * Real.log 2 := by
  have hpow : ((5 : ℝ) ^ (3 : ℕ)) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_four_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h, Real.log_pow]
  norm_num

private lemma log_six_eq : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
  have h : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]

private lemma a_one_bounds : (386 / 1000 : ℝ) < a 1 ∧ a 1 < (387 / 1000 : ℝ) := by
  have h1 : a 1 = 2 * Real.log 2 - 1 := by
    unfold a; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  constructor <;> linarith

private lemma a_two_bounds : (88 / 100 : ℝ) < a 2 ∧ a 2 < (95 / 100 : ℝ) := by
  have h2 : a 2 = 3 * Real.log 3 - 2 * Real.log 2 - 1 := by
    unfold a; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have h3lo := log_three_gt
  have h3hi := log_three_lt
  constructor <;> linarith

private lemma a_three_gt : (121 / 100 : ℝ) < a 3 := by
  have h3 : a 3 = 4 * Real.log 4 - 3 * Real.log 3 - 1 := by
    unfold a; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have h3hi := log_three_lt
  rw [log_four_eq] at h3
  linarith

private lemma a_four_gt : (125 / 100 : ℝ) < a 4 := by
  have h4 : a 4 = 5 * Real.log 5 - 4 * Real.log 4 - 1 := by
    unfold a; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have h5lo := log_five_gt
  rw [log_four_eq] at h4
  linarith

private lemma a_five_gt : (160 / 100 : ℝ) < a 5 := by
  have h5 : a 5 = 6 * Real.log 6 - 5 * Real.log 5 - 1 := by
    unfold a; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have h3lo := log_three_gt
  have h5hi := log_five_lt
  rw [log_six_eq] at h5
  linarith

private lemma renewalSeries_three_fifths_gt_one : (1 : ℝ) < renewalSeries (3 / 5) := by
  have hsum : Summable (fun j : ℕ => a (j + 1) * (3 / 5 : ℝ) ^ (j + 1)) :=
    summable_renewal (by norm_num) (by norm_num)
  have hle : (∑ j ∈ Finset.range 5, a (j + 1) * (3 / 5 : ℝ) ^ (j + 1)) ≤
      renewalSeries (3 / 5) := by
    unfold renewalSeries
    exact hsum.sum_le_tsum (Finset.range 5) (fun j _ =>
      mul_nonneg (a_pos (by omega)).le (pow_nonneg (by norm_num) _))
  have hpart : (1 : ℝ) < ∑ j ∈ Finset.range 5, a (j + 1) * (3 / 5 : ℝ) ^ (j + 1) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have ha1 := a_one_bounds.1
    have ha2 := a_two_bounds.1
    have ha3 := a_three_gt
    have ha4 := a_four_gt
    have ha5 := a_five_gt
    norm_num at ha1 ha2 ha3 ha4 ha5 ⊢
    nlinarith
  exact lt_of_lt_of_le hpart hle

private lemma rho_lt_three_fifths : rho < (3 / 5 : ℝ) := by
  by_contra! hle
  have hm := renewalSeries_strictMonoOn.monotoneOn
    (show (3 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num)
    (show rho ∈ Set.Ico (0 : ℝ) 1 from ⟨rho_pos.le, rho_lt_one⟩) hle
  rw [renewalSeries_rho] at hm
  linarith [renewalSeries_three_fifths_gt_one]

private lemma half_lt_lam : (1 / 2 : ℝ) < lam := by
  unfold lam
  have h53 : (5 / 3 : ℝ) < 1 / rho := by
    rw [lt_div_iff₀ rho_pos]
    linarith [rho_lt_three_fifths]
  have hlog : Real.log (5 / 3 : ℝ) < Real.log (1 / rho) :=
    Real.log_lt_log (by norm_num) h53
  have hexp : Real.exp (1 / 2 : ℝ) < (5 / 3 : ℝ) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      have he := Real.exp_one_lt_d9
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hhalf : (1 / 2 : ℝ) < Real.log (5 / 3 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  exact hhalf.trans hlog

private lemma gamma_lt_half : gamma < (1 / 2 : ℝ) := by
  unfold gamma
  have hpos_sum : 0 < ∑' j : ℕ, (j + 1 : ℝ) * a (j + 1) * rho ^ (j + 1) := by
    have h1 := gamma_pos
    unfold gamma at h1
    exact inv_pos.mp h1
  rw [inv_lt_comm₀ hpos_sum (by norm_num : (0 : ℝ) < 1 / 2)]
  have htwo : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [htwo]
  have h_mom : Summable (fun j : ℕ => (j + 1 : ℝ) * a (j + 1) * rho ^ (j + 1)) :=
    summable_moment
  have h_ren : Summable (fun j : ℕ => a (j + 1) * rho ^ (j + 1)) :=
    summable_renewal rho_pos.le rho_lt_one
  -- Compare `(j + 1)` with `3 - 2*1_{j=0} - 1_{j=1}` termwise:
  let f : ℕ → ℝ := fun j =>
    (3 : ℝ) * (a (j + 1) * rho ^ (j + 1)) -
    (if j = 0 then 2 * (a 1 * rho ^ 1) else 0) -
    (if j = 1 then a 2 * rho ^ 2 else 0)
  have hf_le : ∀ j : ℕ, f j ≤ (j + 1 : ℝ) * a (j + 1) * rho ^ (j + 1) := by
    intro j
    have hterm_nonneg : 0 ≤ a (j + 1) * rho ^ (j + 1) :=
      mul_nonneg (a_pos (by omega)).le (pow_nonneg rho_pos.le _)
    rcases j with _ | j
    · simp only [f, ↓reduceIte, zero_ne_one, sub_zero, Nat.cast_zero, zero_add,
        one_mul, pow_one]
      linarith
    · rcases j with _ | j
      · simp only [f, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
        norm_num
        linarith
      · simp only [f, Nat.succ_ne_zero, ↓reduceIte, Nat.succ.injEq, sub_zero]
        have h3le : (3 : ℝ) ≤ ((j + 2 : ℕ) + 1 : ℝ) := by
          exact_mod_cast (show 3 ≤ j + 2 + 1 by omega)
        nlinarith
  have hsum_if0 : Summable (fun j : ℕ => if j = 0 then 2 * (a 1 * rho ^ 1) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun j hj => ite_eq_right (by simpa using hj))
  have hsum_if1 : Summable (fun j : ℕ => if j = 1 then a 2 * rho ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {1}) (fun j hj => ite_eq_right (by simpa using hj))
  have hf_sum : Summable f := ((h_ren.mul_left 3).sub hsum_if0).sub hsum_if1
  have htsum_f : (∑' j : ℕ, f j) = 3 - 2 * (a 1 * rho) - a 2 * rho ^ 2 := by
    have h1 : (∑' j : ℕ, (3 : ℝ) * (a (j + 1) * rho ^ (j + 1))) = 3 := by
      rw [tsum_mul_left]
      have hrho : (∑' j : ℕ, a (j + 1) * rho ^ (j + 1)) = 1 := renewalSeries_rho
      rw [hrho, mul_one]
    have h2 : (∑' j : ℕ, if j = 0 then 2 * (a 1 * rho ^ 1) else 0) = 2 * (a 1 * rho) := by
      rw [tsum_ite_eq, pow_one]
    have h3 : (∑' j : ℕ, if j = 1 then a 2 * rho ^ 2 else 0) = a 2 * rho ^ 2 := by
      rw [tsum_ite_eq]
    have hsub1 : (∑' j : ℕ, f j) =
        (∑' j : ℕ, ((3 : ℝ) * (a (j + 1) * rho ^ (j + 1)) -
          if j = 0 then 2 * (a 1 * rho ^ 1) else 0)) -
        (∑' j : ℕ, if j = 1 then a 2 * rho ^ 2 else 0) :=
      (h_ren.mul_left 3 |>.sub hsum_if0).tsum_sub hsum_if1
    have hsub2 : (∑' j : ℕ, ((3 : ℝ) * (a (j + 1) * rho ^ (j + 1)) -
          if j = 0 then 2 * (a 1 * rho ^ 1) else 0)) =
        (∑' j : ℕ, (3 : ℝ) * (a (j + 1) * rho ^ (j + 1))) -
        (∑' j : ℕ, if j = 0 then 2 * (a 1 * rho ^ 1) else 0) :=
      (h_ren.mul_left 3).tsum_sub hsum_if0
    rw [hsub1, hsub2, h1, h2, h3]
  have hle_tsum : (∑' j : ℕ, f j) ≤ ∑' j : ℕ, (j + 1 : ℝ) * a (j + 1) * rho ^ (j + 1) :=
    hf_sum.tsum_le_tsum hf_le h_mom
  rw [htsum_f] at hle_tsum
  have ha1 := a_one_bounds.2
  have ha2 := a_two_bounds.2
  have hrho_pos := rho_pos
  have hrho_hi := rho_lt_three_fifths
  have ha1_pos : 0 < a 1 := a_pos (by omega)
  have ha2_pos : 0 < a 2 := a_pos (by omega)
  have hprod1 : a 1 * rho < (387 / 1000 : ℝ) * (3 / 5) :=
    mul_lt_mul'' ha1 hrho_hi ha1_pos.le hrho_pos.le
  have hprod2 : a 2 * rho ^ 2 < (95 / 100 : ℝ) * (3 / 5) ^ 2 := by
    have hsq : rho ^ 2 < (3 / 5 : ℝ) ^ 2 := by nlinarith
    exact mul_lt_mul'' ha2 hsq ha2_pos.le (sq_nonneg rho)
  linarith

private lemma C₁_pos : 0 < C₁ := by
  unfold C₁
  exact div_pos zero_lt_one (mul_pos two_pos lam_pos)

private lemma C₃_pos : 0 < C₃ := by
  unfold C₃
  have hgl : gamma < lam := gamma_lt_half.trans half_lt_lam
  exact div_pos (sub_pos.mpr (Real.log_lt_log gamma_pos hgl)) lam_pos

private lemma C₂_pos : 0 < C₂ := by
  have hrel : C₂ = C₃ + 1 / lam - 1 / 2 := by
    unfold C₂ C₃
    have hne : lam ≠ 0 := lam_pos.ne'
    field_simp
    ring
  have hinv : (1 : ℝ) < 1 / lam := by
    rw [lt_div_iff₀ lam_pos, one_mul]
    exact lam_lt_one
  linarith [C₃_pos]

/-! ### Stirling + Renewal-Product Asymptotic for `G x (m x)` -/

/-- Elementary `log (1 + t)` bound for `|t| ≤ 1 / 2`: `|log (1 + t)| ≤ 2 * |t|`. -/
private lemma abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have hpos : 0 < 1 + t := by
    have := (abs_le.mp ht).1
    linarith
  have hupper : Real.log (1 + t) ≤ 2 * |t| := by
    calc Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos hpos]
      _ ≤ |t| := le_abs_self t
      _ ≤ 2 * |t| := by linarith [abs_nonneg t]
  have hlower : -(2 * |t|) ≤ Real.log (1 + t) := by
    have hinv_le : (1 + t)⁻¹ ≤ 1 + 2 * |t| := by
      rw [inv_le_comm₀ hpos (by positivity)]
      have h1 : (1 + t) * (1 + 2 * |t|) ≥ 1 := by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
          nlinarith
        · rw [abs_of_neg ht0]
          have hge : -(1 / 2) ≤ t := (abs_le.mp ht).1
          nlinarith
      exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)
    have hlog_inv : -Real.log (1 + t) ≤ 2 * |t| := by
      rw [← Real.log_inv]
      calc Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        _ ≤ (1 + 2 * |t|) - 1 := by linarith
        _ = 2 * |t| := by ring
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Elementary `log (1 - u)` two-sided bound for `0 ≤ u ≤ 1 / 2`: `-u - 2 * u ^ 2 ≤ log (1 - u) ≤ -u`. -/
private lemma log_one_sub_bounds {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have hpos : 0 < 1 - u := by linarith
  constructor
  · have hinv : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      nlinarith
    have hlog_inv : -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [← Real.log_inv]
      calc Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        _ ≤ (1 + u + 2 * u ^ 2) - 1 := by linarith
        _ = u + 2 * u ^ 2 := by ring
    linarith
  · linarith [Real.log_le_sub_one_of_pos hpos]

/-- Bounded logarithmic error of the renewal product `∏ i ∈ Icc 1 n, g i`. -/
private lemma sum_log_g_error_bounded :
    ∃ K : ℝ, ∀ n : ℕ,
      |(∑ i ∈ Finset.Icc 1 n, Real.log (g i)) -
        ((n : ℝ) * Real.log gamma + lam * ((n : ℝ) * ((n : ℝ) + 1) / 2))| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := fordRenewalInput
  -- Choose threshold N₀ so that `(C / gamma) * rho ^ i ≤ 1 / 2` for all `i ≥ N₀`
  have htend : Tendsto (fun i : ℕ => (C / gamma) * rho ^ i) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt_one).const_mul (C / gamma)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hrho_term (i : ℕ) :
      Real.log (gamma * (rho ^ i)⁻¹) = Real.log gamma + (i : ℝ) * lam := by
    rw [Real.log_mul gamma_pos.ne' (inv_pos.mpr (pow_pos rho_pos i)).ne',
      Real.log_inv, Real.log_pow]
    unfold lam
    rw [one_div, Real.log_inv]
    ring
  -- Define error term `e i = Real.log (g i) - Real.log (gamma * (rho ^ i)⁻¹)`
  let e : ℕ → ℝ := fun i => Real.log (g i) - Real.log (gamma * (rho ^ i)⁻¹)
  have he_tail : ∀ i ≥ N₀, |e i| ≤ (2 * C / gamma) * rho ^ i := by
    intro i hi
    have hsmall : (C / gamma) * rho ^ i ≤ 1 / 2 := by
      have := hN₀ i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hC0 gamma_pos.le)
        (pow_nonneg rho_pos.le i))] at this
      exact this.le
    have hgi_pos : 0 < g i := g_pos i
    have hbase_pos : 0 < gamma * (rho ^ i)⁻¹ := mul_pos gamma_pos (inv_pos.mpr (pow_pos rho_pos i))
    let t : ℝ := (g i - gamma * (rho ^ i)⁻¹) / (gamma * (rho ^ i)⁻¹)
    have ht_eq : 1 + t = g i / (gamma * (rho ^ i)⁻¹) := by
      dsimp [t]
      rw [sub_div, div_self hbase_pos.ne']
      ring
    have ht_abs : |t| ≤ (C / gamma) * rho ^ i := by
      dsimp [t]
      rw [abs_div, abs_of_pos hbase_pos]
      have h1 : |g i - gamma * (rho ^ i)⁻¹| ≤ C := hC i
      have hdiv : |g i - gamma * (rho ^ i)⁻¹| / (gamma * (rho ^ i)⁻¹) ≤
          C / (gamma * (rho ^ i)⁻¹) :=
        div_le_div_of_nonneg_right h1 hbase_pos.le
      have hrew : C / (gamma * (rho ^ i)⁻¹) = (C / gamma) * rho ^ i := by
        field_simp [gamma_pos.ne', (pow_pos rho_pos i).ne']
      rwa [hrew] at hdiv
    have he_eq : e i = Real.log (1 + t) := by
      dsimp [e]
      rw [ht_eq, Real.log_div hgi_pos.ne' hbase_pos.ne']
    rw [he_eq]
    calc |Real.log (1 + t)| ≤ 2 * |t| := abs_log_one_add_le (ht_abs.trans hsmall)
      _ ≤ 2 * ((C / gamma) * rho ^ i) := by linarith
      _ = (2 * C / gamma) * rho ^ i := by ring
  have hgeom : HasSum (fun i : ℕ => (2 * C / gamma) * rho ^ i)
      ((2 * C / gamma) * (1 - rho)⁻¹) :=
    (hasSum_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left (2 * C / gamma)
  let K_pref : ℝ := ∑ i ∈ Finset.range N₀, |e i|
  let K_tail : ℝ := (2 * C / gamma) * (1 - rho)⁻¹
  refine ⟨K_pref + K_tail, fun n => ?_⟩
  have hsum_base : (∑ i ∈ Finset.Icc 1 n, Real.log (gamma * (rho ^ i)⁻¹)) =
      (n : ℝ) * Real.log gamma + lam * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    have h1 : (∑ i ∈ Finset.Icc 1 n, Real.log (gamma * (rho ^ i)⁻¹)) =
        ∑ i ∈ Finset.Icc 1 n, (Real.log gamma + (i : ℝ) * lam) :=
      Finset.sum_congr rfl (fun i _ => hrho_term i)
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hnat : (∑ i ∈ Finset.Icc 1 n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      clear h1
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    rw [hnat]
    ring
  rw [← hsum_base, ← Finset.sum_sub_distrib]
  have hsub_eq : (∑ i ∈ Finset.Icc 1 n, (Real.log (g i) - Real.log (gamma * (rho ^ i)⁻¹))) =
      ∑ i ∈ Finset.Icc 1 n, e i := rfl
  rw [hsub_eq]
  calc |∑ i ∈ Finset.Icc 1 n, e i|
      ≤ ∑ i ∈ Finset.Icc 1 n, |e i| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ (Finset.Icc 1 n).filter (· < N₀), |e i|) +
        (∑ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ i < N₀), |e i|) := by
          rw [Finset.sum_filter_add_sum_filter_not]
    _ ≤ K_pref + K_tail := by
      apply add_le_add
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ _; exact abs_nonneg _
      · calc (∑ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ i < N₀), |e i|)
            ≤ ∑ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ i < N₀),
                (2 * C / gamma) * rho ^ i := by
              apply Finset.sum_le_sum
              intro i hi
              exact he_tail i (not_lt.mp (Finset.mem_filter.mp hi).2)
          _ ≤ ∑' i : ℕ, (2 * C / gamma) * rho ^ i :=
              hgeom.summable.sum_le_tsum _ (fun i _ =>
                mul_nonneg (div_nonneg (mul_nonneg two_pos.le hC0) gamma_pos.le)
                  (pow_nonneg rho_pos.le i))
          _ = K_tail := hgeom.tsum_eq

/-- Bounded logarithmic error of Stirling's approximation for `n!`. -/
private lemma log_factorial_stirling_bounded :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      |Real.log (Nat.factorial n : ℝ) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ))| ≤ K := by
  have htend := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlog_tend : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop
      (nhds (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp htend
  have hbdd : ∀ᶠ n : ℕ in atTop,
      |Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)| ≤ 1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_tend 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN n hn
    rw [Real.dist_eq] at h
    exact h.le
  refine ⟨|Real.log (Real.sqrt Real.pi)| + |1 / 2 * Real.log 2| + 1, ?_⟩
  filter_upwards [hbdd, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hf := Stirling.log_stirlingSeq_formula n
  rw [Real.log_mul two_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hf
  have hdiff : Real.log (Nat.factorial n : ℝ) -
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)) =
      (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)) +
      Real.log (Real.sqrt Real.pi) + (1 / 2 : ℝ) * Real.log 2 := by
    linarith
  rw [hdiff]
  calc |(Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)) +
        Real.log (Real.sqrt Real.pi) + (1 / 2 : ℝ) * Real.log 2|
      ≤ |(Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)) +
          Real.log (Real.sqrt Real.pi)| + |(1 / 2 : ℝ) * Real.log 2| := abs_add_le _ _
    _ ≤ |Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)| +
          |Real.log (Real.sqrt Real.pi)| + |(1 / 2 : ℝ) * Real.log 2| := by
            linarith [abs_add_le (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))
              (Real.log (Real.sqrt Real.pi))]
    _ ≤ |Real.log (Real.sqrt Real.pi)| + |1 / 2 * Real.log 2| + 1 := by linarith

/-- Helper: `(Real.log t) ^ 2 / t → 0` as `t → ∞`. -/
private lemma tendsto_log_sq_div_self :
    Tendsto (fun t : ℝ => (Real.log t) ^ 2 / t) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simpa using h

/-- Helper: `Real.log t / t → 0` as `t → ∞`. -/
private lemma tendsto_log_div_self :
    Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using h

/-- The Ford exponent `E_Ford(x) = C₁ (L₃ - L₄)² + C₂ L₃ - C₃ L₄`. -/
private noncomputable def fordExp (x : ℝ) : ℝ :=
  C₁ * (x.log.log.log - x.log.log.log.log) ^ 2 + C₂ * x.log.log.log - C₃ * x.log.log.log.log

/-- Key analytical bridge: `log (G x (m x)) - fordExp x` is eventually bounded. -/
private lemma log_G_sub_fordExp_bounded :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, |Real.log (G x (m x)) - fordExp x| ≤ K := by
  obtain ⟨Kg, hKg⟩ := sum_log_g_error_bounded
  obtain ⟨Ks, hKs⟩ := log_factorial_stirling_bounded
  have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
  have hL2 : Tendsto (fun x : ℝ => x.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL1
  have hL3 : Tendsto (fun x : ℝ => x.log.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL2
  have hL4 : Tendsto (fun x : ℝ => x.log.log.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL3
  have hm_tend : Tendsto m atTop atTop := by
    have hpsi : Tendsto (fun x => psi (B x)) atTop atTop := psi_tendsto.comp hL2
    exact tendsto_nat_floor_atTop.comp hpsi
  have hu_tend : Tendsto (fun x : ℝ => (x.log.log.log.log + lam * theta x) / x.log.log.log)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x.log.log.log.log / x.log.log.log) atTop (nhds 0) :=
      tendsto_log_div_self.comp hL3
    have h2 : Tendsto (fun x : ℝ => lam * theta x / x.log.log.log) atTop (nhds 0) := by
      apply squeeze_zero_norm' (a := fun x => lam / x.log.log.log)
      · filter_upwards [theta_eventually_mem, hL3.eventually (eventually_gt_atTop 0)] with x hth h3
        rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, abs_of_nonneg (mul_nonneg lam_pos.le hth.1)]
        exact div_le_div_of_nonneg_right (by nlinarith [hth.2, lam_pos]) h3.le
      · simpa using (tendsto_const_nhds (x := lam)).div_atTop hL3
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr (fun x => by ring)
  have hu2_tend : Tendsto (fun x : ℝ =>
      (x.log.log.log.log + lam * theta x) ^ 2 / x.log.log.log) atTop (nhds 0) := by
    have hsq : Tendsto (fun x : ℝ => (x.log.log.log.log) ^ 2 / x.log.log.log) atTop (nhds 0) :=
      tendsto_log_sq_div_self.comp hL3
    have hlin : Tendsto (fun x : ℝ => x.log.log.log.log / x.log.log.log) atTop (nhds 0) :=
      tendsto_log_div_self.comp hL3
    have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x.log.log.log) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hL3
    apply squeeze_zero_norm' (a := fun x =>
      ((x.log.log.log.log) ^ 2 / x.log.log.log) +
      2 * lam * (x.log.log.log.log / x.log.log.log) +
      lam ^ 2 * ((1 : ℝ) / x.log.log.log))
    · filter_upwards [theta_eventually_mem, hL3.eventually (eventually_gt_atTop 0),
        hL4.eventually (eventually_gt_atTop 0)] with x hth h3 h4
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) h3.le)]
      have hnum : (x.log.log.log.log + lam * theta x) ^ 2 ≤
          x.log.log.log.log ^ 2 + 2 * lam * x.log.log.log.log + lam ^ 2 := by
        have hlt : lam * theta x ≤ lam := by nlinarith only [hth.2, lam_pos]
        have h0 : 0 ≤ lam * theta x := mul_nonneg lam_pos.le hth.1
        nlinarith only [h4, lam_pos, hlt, h0]
      have hdiv := div_le_div_of_nonneg_right hnum h3.le
      linarith [show (x.log.log.log.log ^ 2 + 2 * lam * x.log.log.log.log + lam ^ 2) / x.log.log.log =
        x.log.log.log.log ^ 2 / x.log.log.log + 2 * lam * (x.log.log.log.log / x.log.log.log) +
        lam ^ 2 * (1 / x.log.log.log) by ring]
    · have hcomb := (hsq.add (hlin.const_mul (2 * lam))).add (hinv.const_mul (lam ^ 2))
      simpa using hcomb
  refine ⟨Kg + Ks + lam / 2 + |1 + Real.log lam - Real.log gamma - lam / 2| +
      |(1 / 2 : ℝ) * Real.log lam| + 3 / lam + 3, ?_⟩
  filter_upwards [hm_tend.eventually hKs, hm_tend.eventually (eventually_ge_atTop 1),
    theta_eventually_mem,
    hL2.eventually (eventually_gt_atTop 1),
    hL3.eventually (eventually_gt_atTop 1),
    hL4.eventually (eventually_gt_atTop 0),
    hu_tend.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
    hu2_tend.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1))]
    with x hst hm1 hth h2 h3 h4 hu_ball hu2_ball
  set L2 := x.log.log
  set L3 := x.log.log.log
  set L4 := x.log.log.log.log
  set M : ℝ := (m x : ℝ)
  set th := theta x
  set u := (L4 + lam * th) / L3
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hL2_pos : 0 < L2 := lt_trans zero_lt_one h2
  have hL3_pos : 0 < L3 := lt_trans zero_lt_one h3
  have hth0 : 0 ≤ th := hth.1
  have hth1 : th < 1 := hth.2
  have hu_nonneg : 0 ≤ u := div_nonneg (by nlinarith only [h4, lam_pos, hth0]) hL3_pos.le
  have hu_le_half : u ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nonneg] at hu_ball
    exact hu_ball.le
  have hu2_le_one : (L4 + lam * th) ^ 2 / L3 ≤ 1 := by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hL3_pos.le)] at hu2_ball
    exact hu2_ball.le
  -- `lam * M = L3 - L4 - lam * th = L3 * (1 - u)`
  have hlamM : lam * M = L3 - L4 - lam * th := by
    have hth_def : th = psi L2 - M := rfl
    unfold psi at hth_def
    have hlam_ne : lam ≠ 0 := lam_pos.ne'
    have h1 : M = (L3 - L4) / lam - th := by linarith only [hth_def]
    rw [h1]
    field_simp [hlam_ne]
  have hM_eq : M = L3 * (1 - u) / lam := by
    have hlam_ne : lam ≠ 0 := lam_pos.ne'
    have h1 : L3 * (1 - u) = L3 - L4 - lam * th := by
      dsimp [u]; field_simp [hL3_pos.ne']; ring
    rw [h1, ← hlamM]
    field_simp [hlam_ne]
  have h1u_pos : 0 < 1 - u := by linarith only [hu_le_half]
  have hlogM : Real.log M = L4 - Real.log lam + Real.log (1 - u) := by
    rw [hM_eq, Real.log_div (mul_pos hL3_pos h1u_pos).ne' lam_pos.ne',
      Real.log_mul hL3_pos.ne' h1u_pos.ne']
    ring
  -- Expand `Real.log (G x (m x))`
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (m x), g i :=
    Finset.prod_pos (fun i _ => g_pos i)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m x) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m x)
  have hlogG : Real.log (G x (m x)) =
      M * L3 - Real.log (Nat.factorial (m x) : ℝ) - ∑ i ∈ Finset.Icc 1 (m x), Real.log (g i) := by
    unfold G B
    rw [Real.log_div (pow_pos hL2_pos _).ne' (mul_pos hfac_pos hprod_pos).ne',
      Real.log_pow, Real.log_mul hfac_pos.ne' hprod_pos.ne',
      Real.log_prod (fun i _ => (g_pos i).ne')]
    change M * L3 - (Real.log (Nat.factorial (m x) : ℝ) +
      ∑ i ∈ Finset.Icc 1 (m x), Real.log (g i)) = _
    ring
  -- Bound `M * Real.log (1 - u) + L4 / lam`
  have hlog1u := log_one_sub_bounds hu_nonneg hu_le_half
  have h1lam_pos : 0 < 1 / lam := div_pos zero_lt_one lam_pos
  have hM_log1u : |M * Real.log (1 - u) + L4 / lam| ≤ 1 + 3 / lam := by
    have hMu : M * u = (L4 + lam * th) / lam - (L4 + lam * th) ^ 2 / (lam * L3) := by
      rw [hM_eq]
      dsimp [u]
      field_simp [lam_pos.ne', hL3_pos.ne']
    have hMu2 : M * u ^ 2 ≤ (1 / lam) * ((L4 + lam * th) ^ 2 / L3) := by
      rw [hM_eq]
      have h1 : L3 * (1 - u) / lam * u ^ 2 ≤ L3 / lam * u ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg u)
        exact div_le_div_of_nonneg_right (by nlinarith only [hL3_pos, hu_nonneg]) lam_pos.le
      have h2 : L3 / lam * u ^ 2 = (1 / lam) * ((L4 + lam * th) ^ 2 / L3) := by
        dsimp [u]
        field_simp [lam_pos.ne', hL3_pos.ne']
      linarith only [h1, h2]
    have hdiv_le : (L4 + lam * th) ^ 2 / (lam * L3) ≤ 1 / lam := by
      have hrew : (L4 + lam * th) ^ 2 / (lam * L3) = (1 / lam) * ((L4 + lam * th) ^ 2 / L3) := by
        ring
      rw [hrew]
      nlinarith only [h1lam_pos, hu2_le_one]
    have hhi : M * Real.log (1 - u) + L4 / lam ≤ 1 / lam := by
      have hle : M * Real.log (1 - u) ≤ M * (-u) :=
        mul_le_mul_of_nonneg_left hlog1u.2 hM_pos.le
      have hid : M * (-u) + L4 / lam = -th + (L4 + lam * th) ^ 2 / (lam * L3) := by
        rw [mul_neg, hMu]
        field_simp [lam_pos.ne']
        ring
      linarith only [hle, hid, hth0, hdiv_le]
    have hlo : -(1 + 3 / lam) ≤ M * Real.log (1 - u) + L4 / lam := by
      have hge : M * (-u - 2 * u ^ 2) ≤ M * Real.log (1 - u) :=
        mul_le_mul_of_nonneg_left hlog1u.1 hM_pos.le
      have hid : M * (-u - 2 * u ^ 2) + L4 / lam =
          -th + (L4 + lam * th) ^ 2 / (lam * L3) - 2 * (M * u ^ 2) := by
        have h1 : M * (-u - 2 * u ^ 2) = -(M * u) - 2 * (M * u ^ 2) := by ring
        rw [h1, hMu]
        field_simp [lam_pos.ne']
        ring
      have hpos2 : 0 ≤ (L4 + lam * th) ^ 2 / (lam * L3) :=
        div_nonneg (sq_nonneg _) (mul_pos lam_pos hL3_pos).le
      have h2bound : 2 * (M * u ^ 2) ≤ 2 / lam := by
        have h1 : (1 / lam) * ((L4 + lam * th) ^ 2 / L3) ≤ 1 / lam := by
          nlinarith only [h1lam_pos, hu2_le_one]
        have h3 : (2 : ℝ) / lam = 2 * (1 / lam) := by ring
        linarith only [hMu2, h1, h3]
      have h3lam : (3 : ℝ) / lam = 3 * (1 / lam) := by ring
      have h2lam : (2 : ℝ) / lam = 2 * (1 / lam) := by ring
      linarith only [hge, hid, hth1, hpos2, h2bound, h1lam_pos, h2lam, h3lam]
    have h3lam : (3 : ℝ) / lam = 3 * (1 / lam) := by ring
    exact abs_le.mpr ⟨hlo, by linarith only [hhi, h1lam_pos, h3lam]⟩
  -- Bound `(1 / 2) * Real.log (1 - u)`
  have hhalf_log1u : |(1 / 2 : ℝ) * Real.log (1 - u)| ≤ 1 := by
    rw [abs_le]
    have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu_nonneg, hu_le_half]
    constructor <;> linarith only [hlog1u.1, hlog1u.2, hu_nonneg, hu_le_half, hu_sq]
  -- Algebraic identity for the main deterministic part (without Stirling/renewal/log(1-u) errors):
  set Eg := (∑ i ∈ Finset.Icc 1 (m x), Real.log (g i)) -
      (M * Real.log gamma + lam * (M * (M + 1) / 2))
  set Es := Real.log (Nat.factorial (m x) : ℝ) -
      (M * Real.log M - M + (1 / 2 : ℝ) * Real.log M)
  have hmain_id :
      Real.log (G x (m x)) - fordExp x =
        -Eg - Es - (M * Real.log (1 - u) + L4 / lam) - (1 / 2 : ℝ) * Real.log (1 - u)
        - (lam / 2) * th ^ 2
        - (1 + Real.log lam - Real.log gamma - lam / 2) * th
        + (1 / 2 : ℝ) * Real.log lam := by
    rw [hlogG]
    unfold fordExp C₁ C₂ C₃
    have hM_sub : M = (L3 - L4) / lam - th := by
      have hlam_ne : lam ≠ 0 := lam_pos.ne'
      field_simp [hlam_ne]
      linarith only [hlamM]
    have hlogM' : Real.log M = L4 - Real.log lam + Real.log (1 - u) := hlogM
    have hEg_def : (∑ i ∈ Finset.Icc 1 (m x), Real.log (g i)) =
        Eg + (M * Real.log gamma + lam * (M * (M + 1) / 2)) := by dsimp [Eg]; ring
    have hEs_def : Real.log (Nat.factorial (m x) : ℝ) =
        Es + (M * Real.log M - M + (1 / 2 : ℝ) * Real.log M) := by dsimp [Es]; ring
    rw [hEg_def, hEs_def, hlogM', hM_sub]
    have hlam_ne : lam ≠ 0 := lam_pos.ne'
    field_simp [hlam_ne]
    ring
  rw [hmain_id]
  have hEg_abs : |Eg| ≤ Kg := hKg (m x)
  have hEs_abs : |Es| ≤ Ks := hst
  have hth_sq : |(lam / 2) * th ^ 2| ≤ lam / 2 := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg lam_pos.le two_pos.le) (sq_nonneg th))]
    have hsq1 : th ^ 2 ≤ 1 := by nlinarith only [hth0, hth1]
    nlinarith only [lam_pos, hsq1]
  have hth_lin : |(1 + Real.log lam - Real.log gamma - lam / 2) * th| ≤
      |1 + Real.log lam - Real.log gamma - lam / 2| := by
    rw [abs_mul, abs_of_nonneg hth0]
    nlinarith only [hth1, abs_nonneg (1 + Real.log lam - Real.log gamma - lam / 2)]
  -- Triangle inequality over the 7 terms
  have habs_tri : ∀ a b c d e f g : ℝ,
      |(-a) - b - c - d - e - f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
    intro a b c d e f g
    have h1 := abs_add_le ((-a) - b - c - d - e - f) g
    have h2 := abs_sub ((-a) - b - c - d - e) f
    have h3 := abs_sub ((-a) - b - c - d) e
    have h4 := abs_sub ((-a) - b - c) d
    have h5 := abs_sub ((-a) - b) c
    have h6 := abs_sub (-a) b
    rw [abs_neg] at h6
    linarith only [h1, h2, h3, h4, h5, h6]
  have hbound := habs_tri Eg Es (M * Real.log (1 - u) + L4 / lam)
    ((1 / 2 : ℝ) * Real.log (1 - u)) ((lam / 2) * th ^ 2)
    ((1 + Real.log lam - Real.log gamma - lam / 2) * th) ((1 / 2 : ℝ) * Real.log lam)
  linarith only [hbound, hEg_abs, hEs_abs, hM_log1u, hhalf_log1u, hth_sq, hth_lin]

/-! ### Certified Closures of All 5 Unlinked `Erdos416` Theorems -/

/-- **Research Open** — Verbatim closure of `Erdos416.erdos_416.parts.ii`
from `FormalConjectures/ErdosProblems/416.lean` with `answer := OAI.TotientAsymptotic.mainTerm`. -/
theorem erdos_416_parts_ii :
    Filter.Tendsto (fun x => V x / erdos_416_parts_ii_answer x) atTop (𝓝 1) := by
  have h := OAI.TotientAsymptotic.totient_asymptotic_formula.2.2.1
  simpa only [fcV_eq_oaiV, erdos_416_parts_ii_answer] using h

/-- Exact two-sided multiplicative bound for `V` against Ford's function. -/
private lemma V_ford_two_sided :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ x : ℝ in atTop,
        c₁ * (x / x.log * Real.exp (fordExp x)) ≤ V x ∧
        V x ≤ c₂ * (x / x.log * Real.exp (fordExp x)) := by
  obtain ⟨cMinus, cPlus, hcMinus, hford⟩ := fordScaleBounds
  obtain ⟨K, hK⟩ := log_G_sub_fordExp_bounded
  have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
  have hL2 : Tendsto (fun x : ℝ => x.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL1
  have hcPlus_pos : 0 < cPlus := by
    obtain ⟨x, hx⟩ := hford.exists
    linarith [hx.1, hx.2]
  refine ⟨cMinus * Real.exp (-K), cPlus * Real.exp K,
    mul_pos hcMinus (Real.exp_pos _), mul_pos hcPlus_pos (Real.exp_pos _), ?_⟩
  filter_upwards [hford, hK, scale_eventually_pos,
    eventually_gt_atTop (1 : ℝ), hL2.eventually (eventually_gt_atTop 0)] with x hfx hKx hsc hx1 hB
  rw [fcV_eq_oaiV]
  have hxl_pos : 0 < x / x.log := div_pos (lt_trans zero_lt_one hx1) (Real.log_pos hx1)
  have hG_pos : 0 < G x (m x) := G_pos hB (m x)
  have hG_lo : Real.exp (-K) * Real.exp (fordExp x) ≤ G x (m x) := by
    rw [← Real.exp_add, ← Real.exp_log hG_pos]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hKx).1]
  have hG_hi : G x (m x) ≤ Real.exp K * Real.exp (fordExp x) := by
    rw [← Real.exp_add, ← Real.exp_log hG_pos]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hKx).2]
  have hV_lo : cMinus * (x / x.log * G x (m x)) ≤ OAI.TotientAsymptotic.V x :=
    (le_div_iff₀ hsc).mp hfx.1
  have hV_hi : OAI.TotientAsymptotic.V x ≤ cPlus * (x / x.log * G x (m x)) :=
    (div_le_iff₀ hsc).mp hfx.2
  constructor
  · calc cMinus * Real.exp (-K) * (x / x.log * Real.exp (fordExp x))
        = cMinus * (x / x.log * (Real.exp (-K) * Real.exp (fordExp x))) := by ring
      _ ≤ cMinus * (x / x.log * G x (m x)) := by
          apply mul_le_mul_of_nonneg_left _ hcMinus.le
          exact mul_le_mul_of_nonneg_left hG_lo hxl_pos.le
      _ ≤ OAI.TotientAsymptotic.V x := hV_lo
  · calc OAI.TotientAsymptotic.V x
        ≤ cPlus * (x / x.log * G x (m x)) := hV_hi
      _ ≤ cPlus * (x / x.log * (Real.exp K * Real.exp (fordExp x))) := by
          apply mul_le_mul_of_nonneg_left _ hcPlus_pos.le
          exact mul_le_mul_of_nonneg_left hG_hi hxl_pos.le
      _ = cPlus * Real.exp K * (x / x.log * Real.exp (fordExp x)) := by ring

/-- Verbatim closure of `Erdos416.erdos_416.variants.Ford`
from `FormalConjectures/ErdosProblems/416.lean` (unlinked `sorry`). -/
theorem erdos_416_variants_Ford :
    let (C₁, C₂, C₃) : ℝ × ℝ × ℝ := erdos_416_variants_Ford_answer
    0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    let G (x : ℝ) : ℝ := x / x.log * (rexp <| C₁ * (x.log.log.log - x.log.log.log.log) ^ 2
        + C₂ * x.log.log.log - C₃ * x.log.log.log.log)
    V =Θ[atTop] G := by
  dsimp only [erdos_416_variants_Ford_answer]
  refine ⟨C₁_pos, C₂_pos, C₃_pos, ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := V_ford_two_sided
  have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₂, ?_⟩
    filter_upwards [hbounds, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hG_pos : 0 < x / x.log * Real.exp (fordExp x) :=
      mul_pos (div_pos (lt_trans zero_lt_one hx1) (Real.log_pos hx1)) (Real.exp_pos _)
    have hV_nonneg : 0 ≤ V x := le_trans (mul_pos hc₁ hG_pos).le hx.1
    change ‖V x‖ ≤ c₂ * ‖x / x.log * Real.exp (fordExp x)‖
    rw [Real.norm_of_nonneg hV_nonneg, Real.norm_of_nonneg hG_pos.le]
    exact hx.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₁⁻¹, ?_⟩
    filter_upwards [hbounds, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hG_pos : 0 < x / x.log * Real.exp (fordExp x) :=
      mul_pos (div_pos (lt_trans zero_lt_one hx1) (Real.log_pos hx1)) (Real.exp_pos _)
    have hV_nonneg : 0 ≤ V x := le_trans (mul_pos hc₁ hG_pos).le hx.1
    change ‖x / x.log * Real.exp (fordExp x)‖ ≤ c₁⁻¹ * ‖V x‖
    rw [Real.norm_of_nonneg hV_nonneg, Real.norm_of_nonneg hG_pos.le]
    exact (le_inv_mul_iff₀ hc₁).mpr hx.1

/-- Verbatim closure of `Erdos416.erdos_416.variants.Maier_Pomerance`
from `FormalConjectures/ErdosProblems/416.lean` (unlinked `sorry`). -/
theorem erdos_416_variants_Maier_Pomerance :
    0 < erdos_416_variants_Maier_Pomerance_answer ∧ ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ᶠ x in Filter.atTop, (V x : ℝ) = x / x.log *
        (rexp <| (erdos_416_variants_Maier_Pomerance_answer + f x) * x.log.log.log ^ 2) := by
  dsimp only [erdos_416_variants_Maier_Pomerance_answer]
  refine ⟨C₁_pos, ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := V_ford_two_sided
  let f : ℝ → ℝ := fun x => Real.log (V x / (x / x.log)) / x.log.log.log ^ 2 - C₁
  refine ⟨f, ?_, ?_⟩
  · -- Prove `f =o[atTop] 1` (i.e. `f → 0`)
    change f =o[atTop] (fun _ : ℝ => (1 : ℝ))
    rw [Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)]
    have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
    have hL2 : Tendsto (fun x : ℝ => x.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL1
    have hL3 : Tendsto (fun x : ℝ => x.log.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL2
    have hL4 : Tendsto (fun x : ℝ => x.log.log.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL3
    have hratio : Tendsto (fun x : ℝ => x.log.log.log.log / x.log.log.log) atTop (nhds 0) :=
      tendsto_log_div_self.comp hL3
    have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x.log.log.log) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hL3
    have hinv2 : Tendsto (fun x : ℝ => (1 : ℝ) / x.log.log.log ^ 2) atTop (nhds 0) := by
      simpa [sq, div_mul_div_comm] using hinv.mul hinv
    let M := max |Real.log c₁| |Real.log c₂|
    apply squeeze_zero_norm' (a := fun x =>
      2 * C₁ * (x.log.log.log.log / x.log.log.log) +
      C₁ * (x.log.log.log.log / x.log.log.log) ^ 2 +
      C₂ * ((1 : ℝ) / x.log.log.log) +
      C₃ * ((x.log.log.log.log / x.log.log.log) * ((1 : ℝ) / x.log.log.log)) +
      M * ((1 : ℝ) / x.log.log.log ^ 2))
    · filter_upwards [hbounds, eventually_gt_atTop (1 : ℝ),
        hL3.eventually (eventually_gt_atTop 0), hL4.eventually (eventually_gt_atTop 0)]
        with x hx hx1 h3 h4
      have hxl_pos : 0 < x / x.log := div_pos (lt_trans zero_lt_one hx1) (Real.log_pos hx1)
      have hV_pos : 0 < V x := lt_of_lt_of_le (mul_pos hc₁ (mul_pos hxl_pos (Real.exp_pos _))) hx.1
      have hratio_lo : c₁ * Real.exp (fordExp x) ≤ V x / (x / x.log) :=
        (le_div_iff₀ hxl_pos).mpr (by linarith [hx.1])
      have hratio_hi : V x / (x / x.log) ≤ c₂ * Real.exp (fordExp x) :=
        (div_le_iff₀ hxl_pos).mpr (by linarith [hx.2])
      have hlog_lo : Real.log c₁ + fordExp x ≤ Real.log (V x / (x / x.log)) := by
        have := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) hratio_lo
        rwa [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      have hlog_hi : Real.log (V x / (x / x.log)) ≤ Real.log c₂ + fordExp x := by
        have := Real.log_le_log (div_pos hV_pos hxl_pos) hratio_hi
        rwa [Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      have hlog_err : |Real.log (V x / (x / x.log)) - fordExp x| ≤ M := by
        rw [abs_le]
        constructor
        · have : -M ≤ Real.log c₁ := by
            have := neg_abs_le (Real.log c₁)
            have := le_max_left |Real.log c₁| |Real.log c₂|
            linarith
          linarith
        · have : Real.log c₂ ≤ M := (le_abs_self _).trans (le_max_right _ _)
          linarith
      have hf_eq : f x = (Real.log (V x / (x / x.log)) - fordExp x) / x.log.log.log ^ 2 +
          (-2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
            C₂ * x.log.log.log - C₃ * x.log.log.log.log) / x.log.log.log ^ 2 := by
        dsimp [f, fordExp]
        field_simp [h3.ne']
        ring
      rw [Real.norm_eq_abs, hf_eq]
      have htri := abs_add_le
        ((Real.log (V x / (x / x.log)) - fordExp x) / x.log.log.log ^ 2)
        ((-2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
          C₂ * x.log.log.log - C₃ * x.log.log.log.log) / x.log.log.log ^ 2)
      have h1 : |(Real.log (V x / (x / x.log)) - fordExp x) / x.log.log.log ^ 2| ≤
          M * (1 / x.log.log.log ^ 2) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos h3)]
        have := div_le_div_of_nonneg_right hlog_err (sq_nonneg x.log.log.log)
        linarith [show M / x.log.log.log ^ 2 = M * (1 / x.log.log.log ^ 2) by ring]
      have h2 : |(-2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
          C₂ * x.log.log.log - C₃ * x.log.log.log.log) / x.log.log.log ^ 2| ≤
          2 * C₁ * (x.log.log.log.log / x.log.log.log) +
          C₁ * (x.log.log.log.log / x.log.log.log) ^ 2 +
          C₂ * (1 / x.log.log.log) +
          C₃ * ((x.log.log.log.log / x.log.log.log) * (1 / x.log.log.log)) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos h3)]
        have hnum_abs : |-2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
            C₂ * x.log.log.log - C₃ * x.log.log.log.log| ≤
            2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
            C₂ * x.log.log.log + C₃ * x.log.log.log.log := by
          have hp1 : 0 ≤ 2 * C₁ * x.log.log.log * x.log.log.log.log := by
            have := C₁_pos; positivity
          have hp2 : 0 ≤ C₁ * x.log.log.log.log ^ 2 := by have := C₁_pos; positivity
          have hp3 : 0 ≤ C₂ * x.log.log.log := by have := C₂_pos; positivity
          have hp4 : 0 ≤ C₃ * x.log.log.log.log := by have := C₃_pos; positivity
          rw [abs_le]; constructor <;> linarith
        calc |-2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
              C₂ * x.log.log.log - C₃ * x.log.log.log.log| / x.log.log.log ^ 2
            ≤ (2 * C₁ * x.log.log.log * x.log.log.log.log + C₁ * x.log.log.log.log ^ 2 +
              C₂ * x.log.log.log + C₃ * x.log.log.log.log) / x.log.log.log ^ 2 :=
                div_le_div_of_nonneg_right hnum_abs (sq_nonneg _)
          _ = _ := by field_simp [h3.ne']
      linarith
    · have hcomb := ((((hratio.const_mul (2 * C₁)).add
        ((hratio.pow 2).const_mul C₁)).add
        (hinv.const_mul C₂)).add
        ((hratio.mul hinv).const_mul C₃)).add
        (hinv2.const_mul M)
      simpa using hcomb
  · -- Prove exact equality eventually
    have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
    have hL2 : Tendsto (fun x : ℝ => x.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL1
    have hL3 : Tendsto (fun x : ℝ => x.log.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL2
    filter_upwards [hbounds, eventually_gt_atTop (1 : ℝ),
      hL3.eventually (eventually_gt_atTop 0)] with x hx hx1 h3
    have hxl_pos : 0 < x / x.log := div_pos (lt_trans zero_lt_one hx1) (Real.log_pos hx1)
    have hV_pos : 0 < V x := lt_of_lt_of_le (mul_pos hc₁ (mul_pos hxl_pos (Real.exp_pos _))) hx.1
    have harg : (C₁ + f x) * x.log.log.log ^ 2 = Real.log (V x / (x / x.log)) := by
      dsimp [f]
      field_simp [h3.ne']
      ring
    rw [harg, Real.exp_log (div_pos hV_pos hxl_pos), mul_div_cancel₀ _ hxl_pos.ne']

/-- Verbatim closure of `Erdos416.erdos_416.variants.Erdos`
from `FormalConjectures/ErdosProblems/416.lean` (unlinked `sorry`). -/
theorem erdos_416_variants_Erdos :
    ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ᶠ x in Filter.atTop, V x = x * x.log ^ (-1 + f x) := by
  obtain ⟨hC₁, g, hg_o, hg_eq⟩ := erdos_416_variants_Maier_Pomerance
  let f : ℝ → ℝ := fun x =>
    (erdos_416_variants_Maier_Pomerance_answer + g x) * x.log.log.log ^ 2 / x.log.log
  refine ⟨f, ?_, ?_⟩
  · change f =o[atTop] (fun _ : ℝ => (1 : ℝ))
    rw [Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)]
    have hg_zero : Tendsto g atTop (nhds 0) :=
      (Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)).mp
        (show g =o[atTop] (fun _ : ℝ => (1 : ℝ)) from hg_o)
    have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
    have hL2 : Tendsto (fun x : ℝ => x.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL1
    have hq : Tendsto (fun x : ℝ => x.log.log.log ^ 2 / x.log.log) atTop (nhds 0) :=
      tendsto_log_sq_div_self.comp hL2
    have hcoef : Tendsto (fun x : ℝ => erdos_416_variants_Maier_Pomerance_answer + g x) atTop
        (nhds erdos_416_variants_Maier_Pomerance_answer) := by
      simpa using hg_zero.const_add erdos_416_variants_Maier_Pomerance_answer
    have hmul := hcoef.mul hq
    rw [mul_zero] at hmul
    exact hmul.congr (fun x => by dsimp [f]; ring)
  · have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
    have hL2 : Tendsto (fun x : ℝ => x.log.log) atTop atTop := Real.tendsto_log_atTop.comp hL1
    filter_upwards [hg_eq, eventually_gt_atTop (1 : ℝ), hL2.eventually (eventually_gt_atTop 0)]
      with x hgx hx1 h2
    have hlog_pos : 0 < x.log := Real.log_pos hx1
    rw [hgx, Real.rpow_def_of_pos hlog_pos]
    have hexp_eq : x.log.log * (-1 + f x) =
        -x.log.log + (erdos_416_variants_Maier_Pomerance_answer + g x) * x.log.log.log ^ 2 := by
      dsimp [f]
      field_simp [h2.ne']
    rw [hexp_eq, Real.exp_add, Real.exp_neg, Real.exp_log hlog_pos]
    ring

/-- Verbatim closure of `Erdos416.erdos_416.variants.Pillai`
from `FormalConjectures/ErdosProblems/416.lean` (unlinked `sorry`). -/
theorem erdos_416_variants_Pillai : V =o[atTop] id := by
  obtain ⟨f, hf_o, hf_eq⟩ := erdos_416_variants_Erdos
  rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0; exact (hx.ne' h0).elim)]
  have hf_zero : Tendsto f atTop (nhds 0) :=
    (Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)).mp
      (show f =o[atTop] (fun _ : ℝ => (1 : ℝ)) from hf_o)
  have hL1 : Tendsto (fun x : ℝ => x.log) atTop atTop := Real.tendsto_log_atTop
  have hrpow : Tendsto (fun x : ℝ => x.log ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL1
  apply squeeze_zero_norm' (a := fun x => x.log ^ (-(1 / 2 : ℝ)))
  · filter_upwards [hf_eq, eventually_gt_atTop (Real.exp 1),
      hf_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with x hfx hx hfb
    have hlog_gt1 : 1 < x.log := by
      have := Real.log_lt_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hf_le : f x ≤ 1 / 2 := by
      rw [Real.dist_eq, sub_zero] at hfb
      exact (abs_le.mp hfb.le).2
    rw [hfx, id, mul_div_cancel_left₀ _ hx_pos.ne', Real.norm_of_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hlog_gt1) _).le]
    exact Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
  · exact hrpow

#print axioms erdos_416_parts_ii
#print axioms erdos_416_variants_Ford
#print axioms erdos_416_variants_Maier_Pomerance
#print axioms erdos_416_variants_Erdos
#print axioms erdos_416_variants_Pillai

end LeanHarvest.Erdos416Bridge
