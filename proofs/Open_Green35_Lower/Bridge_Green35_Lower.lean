import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Pure-Mathlib Proof of `Green35.green_35.lower` (`FormalConjectures/GreensOpenProblems/35.lean`)

Proves `Green35.green_35.lower` (improving Green's `c(2) ≥ √(4/7)` to `c(2) ≥ √(400/699)`).
Uses a completely elementary, zero-Bochner, zero-`native_decide`, closed-form 20-term orthogonal
cosine dual certificate:
$$\Phi(t) = 1 + \sum_{k=0}^{19} \frac{2}{\omega_k} \cos(\omega_k t), \qquad \omega_k = \frac{(4k+3)\pi}{2}.$$
1. **Tonelli energy identity**: for any unit-interval density `f`,
   `∫⁻ s, ‖(f ⋆ f) s‖ₑ ^ 2 = ∫⁻ t, ‖g t‖ₑ ^ 2` where `g t = ∫ u, f (u + t) * f u`.
2. **Trigonometric positivity**: `∫ t, g t * cos (ω t) = (∫ f cos)^2 + (∫ f sin)^2 ≥ 0`,
   hence `1 ≤ ∫ t in Ioc (-1) 1, g t * Φ t`.
3. **Cauchy–Schwarz on `(-1, 1]`**: `1 ≤ (∫_{-1}^1 g^2) * (∫_{-1}^1 Φ^2)`.
4. **Exact orthogonality**: `∫_{-1}^1 Φ(t)^2 dt = 2 - (16/π^2) * ∑_{k=0}^{19} 1/(4k+3)^2 ≤ 699/400`.
5. Hence `400/699 ≤ ∫ (f ⋆ f)^2`, giving `ENNReal.ofReal (Real.sqrt (4/7)) < ENNReal.ofReal (Real.sqrt (400/699)) ≤ c 2`.
-/

namespace Green35

open MeasureTheory
open scoped BigOperators Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

/-- Explicit lower-bound witness `green_35.lower.answer`. -/
noncomputable def green_35.lower.answer : ℝ≥0∞ → ℝ≥0∞ :=
  fun p ↦ if p = 2 then ENNReal.ofReal (Real.sqrt (400 / 699)) else 0

section OrthogonalCosine

/-- Frequency `ω k = (4k + 3) * π / 2`. -/
private noncomputable def ω (k : ℕ) : ℝ :=
  ((4 * k + 3 : ℕ) : ℝ) * Real.pi / 2

private lemma ω_pos (k : ℕ) : 0 < ω k := by
  unfold ω
  have h1 : (0 : ℝ) < ((4 * k + 3 : ℕ) : ℝ) := by positivity
  have h2 : 0 < Real.pi := Real.pi_pos
  positivity

private lemma sin_ω (k : ℕ) : Real.sin (ω k) = -1 := by
  unfold ω
  have h : ((4 * k + 3 : ℕ) : ℝ) * Real.pi / 2 =
      3 * Real.pi / 2 + (k : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_nat_mul_two_pi]
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma sin_ω_add (j k : ℕ) : Real.sin (ω j + ω k) = 0 := by
  unfold ω
  have h : ((4 * j + 3 : ℕ) : ℝ) * Real.pi / 2 + ((4 * k + 3 : ℕ) : ℝ) * Real.pi / 2 =
      ((2 * j + 2 * k + 3 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_nat_mul_pi]

private lemma sin_ω_sub (j k : ℕ) : Real.sin (ω j - ω k) = 0 := by
  unfold ω
  have h : ((4 * j + 3 : ℕ) : ℝ) * Real.pi / 2 - ((4 * k + 3 : ℕ) : ℝ) * Real.pi / 2 =
      ((2 * (j : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_int_mul_pi]

private lemma integral_cos_mul_Icc (a : ℝ) (ha : a ≠ 0) :
    ∫ t in (-1 : ℝ)..1, Real.cos (a * t) = 2 * Real.sin a / a := by
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => Real.sin (a * x) / a) (Real.cos (a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => a * x) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun x => Real.sin (a * x)) (Real.cos (a * t) * a) t :=
      (Real.hasDerivAt_sin (a * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ ha] using h2.div_const a
  have hint : IntervalIntegrable (fun t => Real.cos (a * t)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_neg, Real.sin_neg]
  ring

private lemma integral_cos_ω (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, Real.cos (ω k * t) = -(2 / ω k) := by
  rw [integral_cos_mul_Icc (ω k) (ω_pos k).ne', sin_ω k]
  ring

private lemma integral_cos_ω_mul_cos_ω (j k : ℕ) :
    ∫ t in (-1 : ℝ)..1, Real.cos (ω j * t) * Real.cos (ω k * t) = if j = k then 1 else 0 := by
  have hprod : ∀ t : ℝ, Real.cos (ω j * t) * Real.cos (ω k * t) =
      (Real.cos ((ω j - ω k) * t) + Real.cos ((ω j + ω k) * t)) / 2 := by
    intro t
    have h1 : (ω j - ω k) * t = ω j * t - ω k * t := by ring
    have h2 : (ω j + ω k) * t = ω j * t + ω k * t := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  have hint1 : IntervalIntegrable (fun t => Real.cos ((ω j - ω k) * t)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => Real.cos ((ω j + ω k) * t)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2]
  have hadd_ne : ω j + ω k ≠ 0 := (add_pos (ω_pos j) (ω_pos k)).ne'
  rw [integral_cos_mul_Icc (ω j + ω k) hadd_ne, sin_ω_add j k]
  simp only [mul_zero, zero_div, add_zero]
  split_ifs with hjk
  · subst hjk
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  · have hsub_ne : ω j - ω k ≠ 0 := by
      unfold ω
      intro heq
      have h1 : ((4 * j + 3 : ℕ) : ℝ) = ((4 * k + 3 : ℕ) : ℝ) := by
        have hmul : (((4 * j + 3 : ℕ) : ℝ) - ((4 * k + 3 : ℕ) : ℝ)) * Real.pi / 2 = 0 := by linarith
        nlinarith [Real.pi_pos]
      have h2 : 4 * j + 3 = 4 * k + 3 := by exact_mod_cast h1
      omega
    rw [integral_cos_mul_Icc (ω j - ω k) hsub_ne, sin_ω_sub j k]
    norm_num

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [h1, Finset.sum_insert hx]
    have hx_int : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hs_int : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      intervalIntegrable_sum_finset s f a b fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add hx_int hs_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Our 20-term orthogonal cosine dual certificate `Φ`. -/
private noncomputable def Φ (t : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range 20, (2 / ω k) * Real.cos (ω k * t)

private lemma continuous_Φ : Continuous Φ := by
  unfold Φ
  have hS : Continuous (fun t => ∑ k ∈ Finset.range 20, (2 / ω k) * Real.cos (ω k * t)) :=
    continuous_sum_finset (Finset.range 20) (fun k t => (2 / ω k) * Real.cos (ω k * t)) fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact continuous_const.add hS

/-- Exact `L^2` norm squared of `Φ` on `[-1, 1]`. -/
private lemma integral_Φ_sq :
    ∫ t in (-1 : ℝ)..1, Φ t ^ 2 = 2 - 4 * ∑ k ∈ Finset.range 20, (1 / (ω k ^ 2)) := by
  let S : ℝ → ℝ := fun t => ∑ k ∈ Finset.range 20, (2 / ω k) * Real.cos (ω k * t)
  have hS_cont : Continuous S :=
    continuous_sum_finset _ _ fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hexp : ∀ t, Φ t ^ 2 = 1 + 2 * S t + S t ^ 2 := fun t => by unfold Φ; ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 1 := continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => 2 * S t) volume (-1) 1 := (continuous_const.mul hS_cont).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t => S t ^ 2) volume (-1) 1 := (hS_cont.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hT1 : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by
    simp [intervalIntegral.integral_const]; norm_num
  have hT2 : ∫ t in (-1 : ℝ)..1, 2 * S t = -8 * ∑ k ∈ Finset.range 20, (1 / (ω k ^ 2)) := by
    rw [intervalIntegral.integral_const_mul]
    simp only [S]
    rw [intervalIntegral_sum_finset]
    · have hterm : ∀ k ∈ Finset.range 20,
          ∫ t in (-1 : ℝ)..1, (2 / ω k) * Real.cos (ω k * t) = -4 * (1 / ω k ^ 2) := by
        intro k _
        rw [intervalIntegral.integral_const_mul, integral_cos_ω k]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      ring
    · intro k _
      exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hT3 : ∫ t in (-1 : ℝ)..1, S t ^ 2 = 4 * ∑ k ∈ Finset.range 20, (1 / (ω k ^ 2)) := by
    have hsq : ∀ t, S t ^ 2 =
        ∑ j ∈ Finset.range 20, ∑ k ∈ Finset.range 20,
          ((2 / ω j) * (2 / ω k)) * (Real.cos (ω j * t) * Real.cos (ω k * t)) := by
      intro t
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      ring
    simp_rw [hsq]
    rw [intervalIntegral_sum_finset]
    · have hinner : ∀ j ∈ Finset.range 20,
          (∫ t in (-1 : ℝ)..1, ∑ k ∈ Finset.range 20,
            ((2 / ω j) * (2 / ω k)) * (Real.cos (ω j * t) * Real.cos (ω k * t))) =
          4 * (1 / ω j ^ 2) := by
        intro j hj
        rw [intervalIntegral_sum_finset]
        · have ht : ∀ k ∈ Finset.range 20,
              (∫ t in (-1 : ℝ)..1, ((2 / ω j) * (2 / ω k)) * (Real.cos (ω j * t) * Real.cos (ω k * t))) =
              if j = k then 4 * (1 / ω j ^ 2) else 0 := by
            intro k _
            rw [intervalIntegral.integral_const_mul, integral_cos_ω_mul_cos_ω j k]
            split_ifs with hjk
            · subst hjk; ring
            · ring
          rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq (Finset.range 20) j]
          simp [hj]
        · intro k _
          exact (continuous_const.mul
            ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    · intro j _
      exact (continuous_sum_finset _ _ fun k _ =>
        continuous_const.mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hT1, hT2, hT3]
  ring

/-- Numerical upper bound `∫_{-1}^1 Φ(t)^2 dt ≤ 699 / 400`. -/
private lemma integral_Φ_sq_le :
    ∫ t in (-1 : ℝ)..1, Φ t ^ 2 ≤ 699 / 400 := by
  rw [integral_Φ_sq]
  have hsum_eq : 4 * ∑ k ∈ Finset.range 20, (1 / (ω k ^ 2)) =
      (16 / Real.pi ^ 2) * ∑ k ∈ Finset.range 20, (1 / (((4 * k + 3 : ℕ) : ℝ) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold ω
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hk : ((4 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpi, hk]
    ring
  rw [hsum_eq]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi2_lt : Real.pi ^ 2 < 9.87 := by nlinarith [Real.pi_pos]
  have hrat_sum : (15577 : ℝ) / 100000 ≤ ∑ k ∈ Finset.range 20, (1 / (((4 * k + 3 : ℕ) : ℝ) ^ 2)) := by
    norm_num [Finset.sum_range_succ]
  have h16_ge : (16 : ℝ) / 9.87 < 16 / Real.pi ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos Real.pi_pos) hpi2_lt
  have hprod_ge : (16 : ℝ) / 9.87 * (15577 / 100000) ≤
      (16 / Real.pi ^ 2) * ∑ k ∈ Finset.range 20, (1 / (((4 * k + 3 : ℕ) : ℝ) ^ 2)) :=
    mul_le_mul h16_ge.le hrat_sum (by norm_num) (by positivity)
  linarith

end OrthogonalCosine

section AutoconvolutionEnergy

/-- Tonelli energy identity in `ℝ≥0∞`:
`∫⁻ s, (∫⁻ x, F x * F (s - x))^2 = ∫⁻ t, (∫⁻ u, F (u + t) * F u)^2` for any measurable `F`. -/
private lemma lintegral_conv_sq_eq_autocorr_sq {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, (∫⁻ x, F x * F (s - x)) ^ 2 = ∫⁻ t, (∫⁻ u, F (u + t) * F u) ^ 2 := by
  have hm_sub : Measurable (fun p : ℝ × ℝ => F p.1 * F (p.2 - p.1)) :=
    (hF.comp measurable_fst).mul (hF.comp (measurable_snd.sub measurable_fst))
  have hm_add : Measurable (fun p : ℝ × ℝ => F (p.1 + p.2) * F p.1) :=
    (hF.comp (measurable_fst.add measurable_snd)).mul (hF.comp measurable_fst)
  -- Step 1: Expand square on LHS
  have hstep1 : ∀ s : ℝ, (∫⁻ x, F x * F (s - x)) ^ 2 =
      ∫⁻ x, ∫⁻ y, (F x * F (s - x)) * (F y * F (s - y)) := by
    intro s
    rw [sq]
    have hmx : Measurable (fun x => F x * F (s - x)) := hF.mul (hF.comp (measurable_const.sub measurable_id))
    rw [← lintegral_mul_const _ hmx]
    congr 1; ext x
    rw [← lintegral_const_mul _ hmx]
  simp_rw [hstep1]
  -- Step 2: Swap s with x, then s with y
  have hswap1 : (∫⁻ s, ∫⁻ x, ∫⁻ y, (F x * F (s - x)) * (F y * F (s - y))) =
      ∫⁻ x, ∫⁻ s, ∫⁻ y, (F x * F (s - x)) * (F y * F (s - y)) := by
    refine lintegral_lintegral_swap ?_
    have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ => (F p.1.2 * F (p.1.1 - p.1.2)) * (F p.2 * F (p.1.1 - p.2))) :=
      ((hF.comp (measurable_snd.comp measurable_fst)).mul
        (hF.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))).mul
      ((hF.comp measurable_snd).mul
        (hF.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)))
    exact hm3.lintegral_prod_right'.aemeasurable
  rw [hswap1]
  have hswap2 : ∀ x : ℝ, (∫⁻ s, ∫⁻ y, (F x * F (s - x)) * (F y * F (s - y))) =
      ∫⁻ y, (F x * F y) * (∫⁻ u, F u * F (u + (x - y))) := by
    intro x
    rw [lintegral_lintegral_swap]
    · congr 1; ext y
      have hrearr : ∀ s : ℝ, (F x * F (s - x)) * (F y * F (s - y)) =
          (F x * F y) * (F (s - x) * F (s - y)) := fun s => by ring
      simp_rw [hrearr]
      have hms : Measurable (fun s : ℝ => F (s - x) * F (s - y)) :=
        (hF.comp (measurable_id.sub measurable_const)).mul
          (hF.comp (measurable_id.sub measurable_const))
      rw [lintegral_const_mul _ hms]
      congr 1
      -- Substitute s = u + x
      rw [← lintegral_add_right_eq_self (fun s => F (s - x) * F (s - y)) x]
      congr 1; ext u
      have h1 : u + x - x = u := by ring
      have h2 : u + x - y = u + (x - y) := by ring
      rw [h1, h2]
    · exact (((hF.comp measurable_const).mul (hF.comp (measurable_fst.sub measurable_const))).mul
        ((hF.comp measurable_snd).mul (hF.comp (measurable_fst.sub measurable_snd)))).aemeasurable
  simp_rw [hswap2]
  -- Step 3: Swap x and y, then substitute x = t + y
  have hswap3 : (∫⁻ x, ∫⁻ y, (F x * F y) * (∫⁻ u, F u * F (u + (x - y)))) =
      ∫⁻ y, ∫⁻ t, (F (t + y) * F y) * (∫⁻ u, F (u + t) * F u) := by
    rw [lintegral_lintegral_swap]
    · congr 1; ext y
      rw [← lintegral_add_right_eq_self (fun x => (F x * F y) * (∫⁻ u, F u * F (u + (x - y)))) y]
      congr 1; ext t
      have hsub : t + y - y = t := by ring
      rw [hsub]
      congr 1; congr 1; ext u; rw [mul_comm]
    · have hmu : Measurable (fun p : (ℝ × ℝ) × ℝ => F p.2 * F (p.2 + (p.1.1 - p.1.2))) :=
        (hF.comp measurable_snd).mul
          (hF.comp (measurable_snd.add ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))))
      exact (((hF.comp measurable_fst).mul (hF.comp measurable_snd)).mul hmu.lintegral_prod_right').aemeasurable
  rw [hswap3]
  -- Step 4: Swap y and t, factor out ∫⁻ u, F (u + t) * F u
  rw [lintegral_lintegral_swap]
  · congr 1; ext t
    have hmy : Measurable (fun y : ℝ => F (t + y) * F y) :=
      (hF.comp (measurable_const.add measurable_id)).mul hF
    rw [lintegral_mul_const _ hmy]
    have hcomm : (∫⁻ y, F (t + y) * F y) = ∫⁻ u, F (u + t) * F u := by
      congr 1; ext y; rw [add_comm]
    rw [hcomm, sq]
  · have hmu : Measurable (fun p : ℝ × ℝ => F (p.2 + p.1) * F p.2) :=
      (hF.comp (measurable_snd.add measurable_fst)).mul (hF.comp measurable_snd)
    have hinner : Measurable (fun t : ℝ => ∫⁻ u, F (u + t) * F u) :=
      hmu.lintegral_prod_right'
    exact (((hF.comp (measurable_snd.add measurable_fst)).mul (hF.comp measurable_fst)).mul
      (hinner.comp measurable_snd)).aemeasurable

/-- Elementary Cauchy–Schwarz on a measure space: `(∫ g * h)^2 ≤ (∫ g^2) * (∫ h^2)`. -/
private lemma sq_integral_mul_le {μ : Measure ℝ} {g h : ℝ → ℝ}
    (hg2 : Integrable (fun x => g x ^ 2) μ) (hh2 : Integrable (fun x => h x ^ 2) μ)
    (hgh : Integrable (fun x => g x * h x) μ) :
    (∫ x, g x * h x ∂μ) ^ 2 ≤ (∫ x, g x ^ 2 ∂μ) * (∫ x, h x ^ 2 ∂μ) := by
  set A := ∫ x, g x ^ 2 ∂μ
  set B := ∫ x, h x ^ 2 ∂μ
  set C := ∫ x, g x * h x ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ x, (g x - t * h x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : ∀ x, (g x - t * h x) ^ 2 = (g x ^ 2 - 2 * t * (g x * h x)) + t ^ 2 * h x ^ 2 :=
      fun x => by ring
    simp_rw [hexp] at hnn
    have hadd_eq :
        (∫ x, (g x ^ 2 - 2 * t * (g x * h x)) + t ^ 2 * h x ^ 2 ∂μ) =
        (∫ x, g x ^ 2 - 2 * t * (g x * h x) ∂μ) + ∫ x, t ^ 2 * h x ^ 2 ∂μ :=
      integral_add (hg2.sub (hgh.const_mul (2 * t))) (hh2.const_mul (t ^ 2))
    have hsub_eq :
        (∫ x, g x ^ 2 - 2 * t * (g x * h x) ∂μ) =
        (∫ x, g x ^ 2 ∂μ) - ∫ x, 2 * t * (g x * h x) ∂μ :=
      integral_sub hg2 (hgh.const_mul (2 * t))
    rw [hadd_eq, hsub_eq, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le hB0 with hBeq | hBpos
  · have hC0 : C = 0 := by
      by_contra hCne
      have h1 := hquad (A / (2 * C) + C)
      rw [← hBeq] at h1
      have hbad : A - 2 * (A / (2 * C) + C) * C + (A / (2 * C) + C) ^ 2 * 0 = -2 * C ^ 2 := by
        field_simp [hCne]; ring
      rw [hbad] at h1
      nlinarith [sq_pos_of_ne_zero hCne]
    rw [hC0, ← hBeq]; norm_num
  · have h1 := hquad (C / B)
    have hsimp : A - 2 * (C / B) * C + (C / B) ^ 2 * B = (A * B - C ^ 2) / B := by
      field_simp [hBpos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Key lower bound: for any unit-interval density `f`, `ENNReal.ofReal (Real.sqrt (400 / 699)) ≤ eLpNorm (f ⋆ f) 2`. -/
private lemma sqrt_400_div_699_le_eLpNorm_conv (f : ℝ → ℝ) (hf : IsUnitIntervalDensity f) :
    ENNReal.ofReal (Real.sqrt (400 / 699)) ≤ eLpNorm (f ⋆ f) 2 := by
  obtain ⟨hf_int, hf_nn, hf_supp, hf_one⟩ := hf
  -- Replace f by a genuinely measurable representative f' supported on [0, 1] and ≥ 0 everywhere
  obtain ⟨f', hf'_meas, hf'_nn, hf'_supp, hff'⟩ :
      ∃ f' : ℝ → ℝ, Measurable f' ∧ (∀ x, 0 ≤ f' x) ∧
        Function.support f' ⊆ Set.Icc (0 : ℝ) 1 ∧ f =ᵐ[volume] f' := by
    let f₀ := hf_int.aestronglyMeasurable.mk f
    have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hff₀ : f =ᵐ[volume] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
    refine ⟨fun x => if x ∈ Set.Icc (0 : ℝ) 1 then max 0 (f₀ x) else 0, ?_, ?_, ?_, ?_⟩
    · exact Measurable.ite measurableSet_Icc (measurable_const.max hf₀_meas) measurable_const
    · intro x; dsimp only; split_ifs; exact le_max_left _ _; exact le_rfl
    · intro x hx
      rw [Function.mem_support] at hx
      split_ifs at hx with hI
      · exact hI
      · exact absurd rfl hx
    · filter_upwards [hff₀] with x hx
      split_ifs with hI
      · rw [← hx, max_eq_right (hf_nn x)]
      · by_contra hne
        exact hI (hf_supp hne)
  have hf'_int : Integrable f' := hf_int.congr hff'
  have hf'_one : ∫ x, f' x = 1 := by rw [← integral_congr_ae hff', hf_one]
  -- f ⋆ f = f' ⋆ f' everywhere!
  have hconv_eq : f ⋆ f = f' ⋆ f' := by
    ext s
    simp only [convolution_def]
    refine integral_congr_ae ?_
    have hshift : (fun x : ℝ => f (s - x)) =ᵐ[volume] (fun x : ℝ => f' (s - x)) := by
      have hmp : MeasurePreserving (fun x : ℝ => s - x) (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_sub_left (volume : Measure ℝ) s
      exact hmp.quasiMeasurePreserving.ae_eq_comp hff'
    filter_upwards [hff', hshift] with x hx1 hx2
    rw [hx1, hx2]
  rw [hconv_eq]
  -- Define F = ENNReal.ofReal ∘ f' and g t = ∫ u, f' (u + t) * f' u
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f' x)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hf'_meas
  have hF_lint : ∫⁻ x, F x = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf'_int (ae_of_all _ hf'_nn), hf'_one, ENNReal.ofReal_one]
  -- Product integrability of (x, s) ↦ f' x * f' (s - x) and (u, t) ↦ f' (u + t) * f' u
  have hprod_conv : Integrable (fun p : ℝ × ℝ => f' p.1 * f' (p.2 - p.1)) (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (volume.prod volume) (volume.prod volume) := by
      have hm : Measurable (Function.uncurry fun x y : ℝ => y - x) :=
        measurable_snd.sub measurable_fst
      exact MeasurePreserving.skew_product (MeasurePreserving.id volume) hm
        (ae_of_all _ fun x => (measurePreserving_sub_right volume x).map_eq)
    have hprod : Integrable (fun p : ℝ × ℝ => f' p.1 * f' p.2) (volume.prod volume) :=
      hf'_int.mul_prod hf'_int
    exact hmp.integrable_comp_of_integrable hprod
  have hprod_auto : Integrable (fun p : ℝ × ℝ => f' (p.1 + p.2) * f' p.1) (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.1)) (volume.prod volume) (volume.prod volume) := by
      have hm : Measurable (Function.uncurry fun x y : ℝ => y + x) :=
        measurable_snd.add measurable_fst
      have h1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + p.1)) (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.skew_product (MeasurePreserving.id volume) hm
          (ae_of_all _ fun x => (measurePreserving_add_right volume x).map_eq)
      have h2 := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp h1
      simpa [Function.comp_def, add_comm] using h2
    have hprod : Integrable (fun p : ℝ × ℝ => f' p.1 * f' p.2) (volume.prod volume) :=
      hf'_int.mul_prod hf'_int
    exact hmp.integrable_comp_of_integrable hprod
  -- Relate eLpNorm (f' ⋆ f') 2 to ∫⁻ s, (∫⁻ x, F x * F (s - x)) ^ 2
  have hconv_ae : ∀ᵐ s ∂volume, ‖(f' ⋆ f') s‖ₑ = ∫⁻ x, F x * F (s - x) := by
    have hae_int : ∀ᵐ s ∂volume, Integrable (fun x => f' x * f' (s - x)) volume :=
      hprod_conv.swap.prod_right_ae
    filter_upwards [hae_int] with s hs
    have hnn : 0 ≤ (f' ⋆ f') s := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact integral_nonneg fun x => mul_nonneg (hf'_nn x) (hf'_nn (s - x))
    rw [Real.eNorm_eq_ofReal hnn]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun x => mul_nonneg (hf'_nn x) (hf'_nn (s - x)))]
    congr 1; ext x
    exact ENNReal.ofReal_mul (hf'_nn x)
  let g : ℝ → ℝ := fun t => ∫ u, f' (u + t) * f' u
  have hg_nn : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun u => mul_nonneg (hf'_nn _) (hf'_nn _)
  have hg_ae : ∀ᵐ t ∂volume, ENNReal.ofReal (g t) = ∫⁻ u, F (u + t) * F u := by
    have hae_int : ∀ᵐ t ∂volume, Integrable (fun u => f' (u + t) * f' u) volume :=
      hprod_auto.swap.prod_right_ae
    filter_upwards [hae_int] with t ht
    rw [ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun u => mul_nonneg (hf'_nn _) (hf'_nn _))]
    congr 1; ext u
    exact ENNReal.ofReal_mul (hf'_nn _)
  -- eLpNorm (f' ⋆ f') 2 = (∫⁻ t, ENNReal.ofReal (g t) ^ 2) ^ (1 / 2 : ℝ)
  have hconv_meas : AEStronglyMeasurable (f' ⋆ f') volume := by
    have heq : (f' ⋆ f') = fun s => ∫ x, f' x * f' (s - x) := by
      ext s; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [heq]
    exact ((hf'_meas.comp measurable_fst).mul
      (hf'_meas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  have help_eq : eLpNorm (f' ⋆ f') 2 = (∫⁻ t, ENNReal.ofReal (g t) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hconv_meas]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    have h1 : (∫⁻ s, ‖(f' ⋆ f') s‖ₑ ^ (2 : ℝ)) = ∫⁻ s, (∫⁻ x, F x * F (s - x)) ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hconv_ae] with s hs
      rw [hs, ENNReal.rpow_two]
    have h2 : (∫⁻ t, (∫⁻ u, F (u + t) * F u) ^ 2) = ∫⁻ t, ENNReal.ofReal (g t) ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae] with t ht
      rw [ht]
    rw [h1, lintegral_conv_sq_eq_autocorr_sq hF_meas, h2]
  rw [help_eq]
  -- Case split on whether ∫⁻ t, ENNReal.ofReal (g t) ^ 2 = ⊤
  by_cases htop : ∫⁻ t, ENNReal.ofReal (g t) ^ 2 = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
  -- Now g^2 is integrable!
  have hg_meas : StronglyMeasurable g :=
    (hf'_meas.comp (measurable_fst.add measurable_snd) |>.mul (hf'_meas.comp measurable_fst)).stronglyMeasurable.integral_prod_left
  have hg2_int : Integrable (fun t => g t ^ 2) volume := by
    refine ⟨(hg_meas.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ t, ‖g t ^ 2‖ₑ) = ∫⁻ t, ENNReal.ofReal (g t) ^ 2 := by
      congr 1; ext t
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (hg_nn t)]
    rw [heq]
    exact lt_top_iff_ne_top.2 htop
  -- Show 400 / 699 ≤ ∫ t, g t ^ 2
  have hg_supp : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → g t = 0 := by
    intro t ht
    have hzero : ∀ u : ℝ, f' (u + t) * f' u = 0 := by
      intro u
      by_contra hne
      have h1 : u + t ∈ Set.Icc (0 : ℝ) 1 := hf'_supp (left_ne_zero_of_mul hne)
      have h2 : u ∈ Set.Icc (0 : ℝ) 1 := hf'_supp (right_ne_zero_of_mul hne)
      exact ht ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    simp [g, hzero]
  have hg_int_eq_one : ∫ t, g t = 1 := by
    have hswap := integral_integral_swap (f := fun u t => f' (u + t) * f' u) hprod_auto
    simp only [g]
    rw [← hswap]
    have hinner : ∀ u, (∫ t, f' (u + t) * f' u) = f' u := by
      intro u
      rw [integral_mul_const, integral_add_left_eq_self f' u, hf'_one, one_mul]
    simp_rw [hinner, hf'_one]
  -- Positivity of ∫ t, g t * cos (ω k * t) ≥ 0
  have hcos_nonneg : ∀ k : ℕ, 0 ≤ ∫ t, g t * Real.cos (ω k * t) := by
    intro k
    have hprod_cos : Integrable (fun p : ℝ × ℝ => f' (p.1 + p.2) * f' p.1 * Real.cos (ω k * p.2)) (volume.prod volume) := by
      refine hprod_auto.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact ((hf'_meas.comp (measurable_fst.add measurable_snd)).mul (hf'_meas.comp measurable_fst)).mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)) |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hf'_nn _) (hf'_nn _))]
        exact mul_le_of_le_one_right (mul_nonneg (hf'_nn _) (hf'_nn _)) (Real.abs_cos_le_one _)
    have hstep_pull : ∀ t, g t * Real.cos (ω k * t) = ∫ u, f' (u + t) * f' u * Real.cos (ω k * t) := by
      intro t; simp only [g, integral_mul_const]
    simp_rw [hstep_pull]
    rw [← integral_integral_swap (f := fun u t => f' (u + t) * f' u * Real.cos (ω k * t)) hprod_cos]
    have hshift_u : ∀ u, (∫ t, f' (u + t) * f' u * Real.cos (ω k * t)) =
        f' u * Real.cos (ω k * u) * (∫ v, f' v * Real.cos (ω k * v)) +
        f' u * Real.sin (ω k * u) * (∫ v, f' v * Real.sin (ω k * v)) := by
      intro u
      rw [← integral_add_left_eq_self (fun t => f' (u + t) * f' u * Real.cos (ω k * t)) (-u)]
      have hrew : ∀ v, f' (u + (-u + v)) * f' u * Real.cos (ω k * (-u + v)) =
          (f' u * Real.cos (ω k * u)) * (f' v * Real.cos (ω k * v)) +
          (f' u * Real.sin (ω k * u)) * (f' v * Real.sin (ω k * v)) := by
        intro v
        have h1 : u + (-u + v) = v := by ring
        have h2 : ω k * (-u + v) = ω k * v - ω k * u := by ring
        rw [h1, h2, Real.cos_sub]
        ring
      simp_rw [hrew]
      have hi_cos : Integrable (fun v => f' v * Real.cos (ω k * v)) := by
        refine hf'_int.mono' (hf'_meas.mul (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
          (ae_of_all _ fun v => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf'_nn v)]
        exact mul_le_of_le_one_right (hf'_nn v) (Real.abs_cos_le_one _)
      have hi_sin : Integrable (fun v => f' v * Real.sin (ω k * v)) := by
        refine hf'_int.mono' (hf'_meas.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
          (ae_of_all _ fun v => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf'_nn v)]
        exact mul_le_of_le_one_right (hf'_nn v) (Real.abs_sin_le_one _)
      rw [integral_add (hi_cos.const_mul _) (hi_sin.const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [hshift_u]
    have hi_cos : Integrable (fun u => f' u * Real.cos (ω k * u)) := by
      refine hf'_int.mono' (hf'_meas.mul (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf'_nn v)]
      exact mul_le_of_le_one_right (hf'_nn v) (Real.abs_cos_le_one _)
    have hi_sin : Integrable (fun u => f' u * Real.sin (ω k * u)) := by
      refine hf'_int.mono' (hf'_meas.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf'_nn v)]
      exact mul_le_of_le_one_right (hf'_nn v) (Real.abs_sin_le_one _)
    rw [integral_add (hi_cos.mul_const _) (hi_sin.mul_const _), integral_mul_const, integral_mul_const]
    nlinarith [sq_nonneg (∫ u, f' u * Real.cos (ω k * u)), sq_nonneg (∫ u, f' u * Real.sin (ω k * u))]
  -- Hence 1 ≤ ∫ t, g t * Φ t
  have hg_int : Integrable g volume := hprod_auto.integral_prod_right
  have h1_le_gΦ : 1 ≤ ∫ t, g t * Φ t := by
    have hexp : ∀ t, g t * Φ t = g t + ∑ k ∈ Finset.range 20, (2 / ω k) * (g t * Real.cos (ω k * t)) := by
      intro t; unfold Φ; rw [mul_add, mul_one, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [hexp]
    have hi_term : ∀ k ∈ Finset.range 20, Integrable (fun t => (2 / ω k) * (g t * Real.cos (ω k * t))) := by
      intro k _
      have h1 : Integrable (fun t => g t * Real.cos (ω k * t)) volume := by
        refine hg_int.mono' (hg_meas.measurable.mul (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn t)]
        exact mul_le_of_le_one_right (hg_nn t) (Real.abs_cos_le_one _)
      exact h1.const_mul _
    have hsum_int : ∀ s : Finset ℕ, (∀ k ∈ s, Integrable (fun t => (2 / ω k) * (g t * Real.cos (ω k * t))) volume) →
        Integrable (fun t => ∑ k ∈ s, (2 / ω k) * (g t * Real.cos (ω k * t))) volume ∧
          ∫ t, ∑ k ∈ s, (2 / ω k) * (g t * Real.cos (ω k * t)) =
            ∑ k ∈ s, ∫ t, (2 / ω k) * (g t * Real.cos (ω k * t)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have h1 : (fun t => ∑ k ∈ insert a s, (2 / ω k) * (g t * Real.cos (ω k * t))) =
            fun t => (2 / ω a) * (g t * Real.cos (ω a * t)) +
              ∑ k ∈ s, (2 / ω k) * (g t * Real.cos (ω k * t)) := by
          ext t; exact Finset.sum_insert ha
        have ha_int := hs a (Finset.mem_insert_self a s)
        have ⟨hs_int, hs_eq⟩ := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
        refine ⟨?_, ?_⟩
        · rw [h1]; exact ha_int.add hs_int
        · rw [h1, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
    have ⟨hi_sum, heq_sum⟩ := hsum_int (Finset.range 20) hi_term
    rw [integral_add hg_int hi_sum, hg_int_eq_one, heq_sum]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 20, ∫ t, (2 / ω k) * (g t * Real.cos (ω k * t)) := by
      apply Finset.sum_nonneg
      intro k _
      rw [integral_const_mul]
      exact mul_nonneg (div_nonneg (by norm_num) (ω_pos k).le) (hcos_nonneg k)
    linarith
  -- Restrict integrals to Set.Ioc (-1) 1 (since g = 0 outside Icc (-1) 1 and {-1} has measure 0)
  have hIoc_eq_full : ∀ (w : ℝ → ℝ), ∫ t in Set.Ioc (-1 : ℝ) 1, g t * w t = ∫ t, g t * w t := by
    intro w
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    rw [hg_supp t ht, zero_mul]
  have hIoc_g2 : ∫ t in Set.Ioc (-1 : ℝ) 1, g t ^ 2 = ∫ t, g t ^ 2 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    rw [hg_supp t ht]; norm_num
  have hΦ2_int : Integrable (fun t => Φ t ^ 2) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (continuous_Φ.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgΦ_int : Integrable (fun t => g t * Φ t) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    have hbdd : ∃ C : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖Φ t‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous_Φ.continuousOn
      exact ⟨C, hC⟩
    obtain ⟨C, hC⟩ := hbdd
    refine (hg_int.restrict.mul_const C).mono' (hg_meas.mul continuous_Φ.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn t)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC t (Set.Ioc_subset_Icc_self ht)) (hg_nn t)
  have hCS := sq_integral_mul_le hg2_int.restrict hΦ2_int hgΦ_int
  rw [hIoc_eq_full Φ, hIoc_g2] at hCS
  have hΦ_Ioc : ∫ t in Set.Ioc (-1 : ℝ) 1, Φ t ^ 2 = ∫ t in (-1 : ℝ)..1, Φ t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hΦ_Ioc] at hCS
  have h1_le_prod : 1 ≤ (∫ t, g t ^ 2) * (699 / 400 : ℝ) := by
    have h1sq : (1 : ℝ) ≤ (∫ t, g t * Φ t) ^ 2 := by nlinarith
    have hg2_nn : 0 ≤ ∫ t, g t ^ 2 := integral_nonneg fun t => sq_nonneg _
    calc (1 : ℝ) ≤ (∫ t, g t * Φ t) ^ 2 := h1sq
      _ ≤ (∫ t, g t ^ 2) * (∫ t in (-1 : ℝ)..1, Φ t ^ 2) := hCS
      _ ≤ (∫ t, g t ^ 2) * (699 / 400) := mul_le_mul_of_nonneg_left integral_Φ_sq_le hg2_nn
  have h400_le : (400 / 699 : ℝ) ≤ ∫ t, g t ^ 2 := by linarith
  -- Convert back to ENNReal via Real.sqrt
  have hlint_eq : ∫⁻ t, ENNReal.ofReal (g t) ^ 2 = ENNReal.ofReal (∫ t, g t ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun t => sq_nonneg _)]
    congr 1; ext t
    exact (ENNReal.ofReal_pow (hg_nn t) 2).symm
  have hrpow : ENNReal.ofReal (∫ t, g t ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∫ t, g t ^ 2) ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun t => sq_nonneg (g t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hlint_eq, hrpow, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h400_le)

end AutoconvolutionEnergy

/-- Certified proof of `Green35.green_35.lower`. -/
theorem green_35.lower :
    (∀ p, 1 < p → green_35.lower.answer p ≤ c p) ∧
      (ENNReal.ofReal (Real.sqrt (4 / 7)) < green_35.lower.answer 2 ∨
        0.64 < green_35.lower.answer ∞) := by
  constructor
  · intro p _
    unfold green_35.lower.answer
    split_ifs with hp
    · subst hp
      refine le_sInf ?_
      rintro r ⟨f, hf, rfl⟩
      exact sqrt_400_div_699_le_eLpNorm_conv f hf
    · exact zero_le
  · left
    simp only [green_35.lower.answer, ↓reduceIte]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by norm_num))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Green35

#print axioms Green35.green_35.lower
