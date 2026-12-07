import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1048.lean`

Proves `Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero` (Pommerenke [Po61]):
for $r > 1$ and $f(z) = z^n - r^n$, every connected component of the closed lemniscate
$\{z \in \mathbb{C} \mid |f(z)| \le 1\}$ has diameter tending to $0$ as $n \to \infty$.

Proof architecture:
- For any $z$ with $\|z^n - r^n\| \le 1$ ($r > 1$, $n \ge 1$):
  1. $r^n - 1 \le \|z\|^n \le r^n + 1$, so for large $n$ we have $\|z\| \in [r - \eta, r + \eta]$
     for any prescribed $\eta \in (0, r - 1)$.
  2. $\operatorname{Re}(z^n) \ge r^n - 1 > 0$, so writing $z = \|z\| e^{i\theta}$ we have
     $\cos(n\theta) > 0$, hence $|\theta - 2\pi k / n| < \pi / (2n)$ for some $k \in \mathbb{Z}$.
  3. Letting $u = e^{-2\pi i k / n}$ (so $\|u\| = 1$ and $u^n = 1$), the two disjoint open sets
     $U = \{w \mid \operatorname{Re}(u w) > \|w\| \cos(\pi/(2n))\}$ and
     $V = \{w \mid \operatorname{Re}(u w) < \|w\| \cos(\pi/(2n))\}$ cover `levelSet f`, because
     equality $\operatorname{Re}(u w) = \|w\| \cos(\pi/(2n))$ forces $\operatorname{Re}(w^n) = 0$.
  4. Since $z \in U$, connectedness gives `connectedComponentIn (levelSet f) z ⊆ U ∩ levelSet f`.
  5. For every $w \in U \cap \text{levelSet } f$,
     $\|w - r u^{-1}\|^2 = \|u w - r\|^2 \le (\|w\| - r)^2 + 2 r \|w\| (1 - \cos(\pi/(2n))) < (\varepsilon/4)^2$
     for large $n$, so the component has diameter $\le \varepsilon / 2 < \varepsilon$.
-/

-- ============================================================================
-- Verbatim definition from FormalConjectures/ErdosProblems/1043.lean
-- ============================================================================

namespace Erdos1043

open Polynomial

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert\leq 1\}$ -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

end Erdos1043

namespace Erdos1048

open Polynomial Erdos1043

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private lemma re_pow_eq_zero_of_re_eq_cos {n : ℕ} (hn : 1 ≤ n) {u w : ℂ}
    (hu_norm : ‖u‖ = 1) (hu_pow : u ^ n = 1)
    (hre : (u * w).re = ‖w‖ * Real.cos (Real.pi / (2 * n))) :
    (w ^ n).re = 0 := by
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (by omega : n ≠ 0), Complex.zero_re]
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  have hnorm_uw : ‖u * w‖ = ‖w‖ := by rw [norm_mul, hu_norm, one_mul]
  have hsq : (u * w).re ^ 2 + (u * w).im ^ 2 = ‖w‖ ^ 2 := by
    have h1 := Complex.sq_norm (u * w)
    rw [Complex.normSq_apply, hnorm_uw] at h1
    linarith
  have him_sq : (u * w).im ^ 2 = (‖w‖ * Real.sin θ) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [hre] at hsq
    nlinarith
  have him : (u * w).im = ‖w‖ * Real.sin θ ∨ (u * w).im = -(‖w‖ * Real.sin θ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp him_sq
  have hpow_uw : (u * w) ^ n = w ^ n := by rw [mul_pow, hu_pow, one_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rcases him with him_pos | him_neg
  · have huw_eq : u * w = (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [Complex.exp_ofReal_mul_I_re, hre]
      · simp [Complex.exp_ofReal_mul_I_im, him_pos]
    have hwn : w ^ n = ((‖w‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← hpow_uw, huw_eq, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
      congr 1; congr 1; push_cast; ring
    have hnθ : (n : ℝ) * θ = Real.pi / 2 := by dsimp [θ]; field_simp [hnR]
    rw [hwn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, hnθ, Real.cos_pi_div_two, mul_zero]
  · have huw_eq : u * w = (‖w‖ : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      · rw [him_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
    have hwn : w ^ n = ((‖w‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * (-θ) : ℝ) : ℂ) * Complex.I) := by
      rw [← hpow_uw, huw_eq, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
      congr 1; congr 1; push_cast; ring
    have hnθ : (n : ℝ) * (-θ) = -(Real.pi / 2) := by dsimp [θ]; field_simp [hnR]
    rw [hwn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, hnθ, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

private lemma exists_rot_cone {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hre_pos : 0 < (z ^ n).re) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ n = 1 ∧
      ‖z‖ * Real.cos (Real.pi / (2 * n)) < (u * z).re := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0), Complex.zero_re] at hre_pos
    linarith
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set φ : ℝ := z.arg
  have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hzn_re : (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * φ) := by
    have hzn : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_polar]
      rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
      congr 1; congr 1; push_cast; ring
    rw [hzn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hcos_pos : 0 < Real.cos ((n : ℝ) * φ) := by
    rw [hzn_re] at hre_pos
    exact pos_of_mul_pos_right hre_pos (by positivity)
  -- Pick integer k = ⌊(n * φ) / (2π) + 1/2⌋ so that |n * φ - 2πk| ≤ π.
  let k : ℤ := ⌊(n : ℝ) * φ / (2 * Real.pi) + 1 / 2⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_lo : (k : ℝ) ≤ (n : ℝ) * φ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hk_hi : (n : ℝ) * φ / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set δ : ℝ := (n : ℝ) * φ - (k : ℝ) * (2 * Real.pi)
  have hδ_abs : |δ| ≤ Real.pi := by
    have h1 : -Real.pi ≤ δ := by
      have := mul_le_mul_of_nonneg_right hk_lo (le_of_lt h2pi)
      have hmul : ((n : ℝ) * φ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) =
          (n : ℝ) * φ + Real.pi := by field_simp [h2pi.ne']
      dsimp [δ]; linarith
    have h2 : δ < Real.pi := by
      have := mul_lt_mul_of_pos_right hk_hi h2pi
      have hmul : ((n : ℝ) * φ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) =
          (n : ℝ) * φ + Real.pi := by field_simp [h2pi.ne']
      dsimp [δ]; linarith
    exact abs_le.mpr ⟨h1, le_of_lt h2⟩
  have hcos_δ : Real.cos δ = Real.cos ((n : ℝ) * φ) := by
    dsimp [δ]
    rw [sub_eq_add_neg, show -((k : ℝ) * (2 * Real.pi)) = ((-k : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_add_int_mul_two_pi _ (-k)
  have hδ_lt_half : |δ| < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hcos_nonpos : Real.cos |δ| ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    rw [Real.cos_abs, hcos_δ] at hcos_nonpos
    linarith
  -- Define u = exp(-i * 2πk / n).
  let ψ : ℝ := -((k : ℝ) * (2 * Real.pi) / (n : ℝ))
  let u : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨u, ?_, ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I ψ
  · dsimp [u]
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * ((ψ : ℂ) * Complex.I) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [ψ]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      push_cast
      field_simp [hnC]
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  · -- Compute (u * z).re = ‖z‖ * cos(δ / n) > ‖z‖ * cos(π / (2n)).
    have huz : u * z = (‖z‖ : ℂ) * Complex.exp (((δ / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_polar]
      dsimp [u]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 1; congr 1
      have harg : ψ + φ = δ / (n : ℝ) := by
        dsimp [ψ, δ]; field_simp [hn_pos.ne']; ring
      have hargC : (ψ : ℂ) + (φ : ℂ) = ((δ / (n : ℝ) : ℝ) : ℂ) := by
        exact_mod_cast harg
      calc (ψ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = ((ψ : ℂ) + (φ : ℂ)) * Complex.I := by ring
        _ = ((δ / (n : ℝ) : ℝ) : ℂ) * Complex.I := by rw [hargC]
    rw [huz]
    have hre_eq : ((‖z‖ : ℂ) * Complex.exp (((δ / (n : ℝ) : ℝ) : ℂ) * Complex.I)).re =
        ‖z‖ * Real.cos (δ / (n : ℝ)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre_eq]
    have hdiv_lt : |δ / (n : ℝ)| < Real.pi / (2 * (n : ℝ)) := by
      rw [abs_div, abs_of_pos hn_pos, show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring]
      exact div_lt_div_of_pos_right hδ_lt_half hn_pos
    have hpi_le : Real.pi / (2 * (n : ℝ)) ≤ Real.pi := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : Real.pi ≤ Real.pi * (2 * (n : ℝ)) := by nlinarith [Real.pi_pos]
      exact (div_le_iff₀ (by positivity)).mpr this
    have hcos_gt : Real.cos (Real.pi / (2 * (n : ℝ))) < Real.cos (δ / (n : ℝ)) := by
      rw [← Real.cos_abs (δ / (n : ℝ))]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, le_trans (le_of_lt hdiv_lt) hpi_le⟩
        ⟨by positivity, hpi_le⟩ hdiv_lt
    exact mul_lt_mul_of_pos_left hcos_gt hz_norm_pos

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    nlinarith
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := sq_le_sq.mpr h2
    simpa [sq_abs] using this
  linarith

-- ============================================================================
-- Main Theorem: `erdos_1048.variants.pommerenke_diam_tendsto_zero`
-- ============================================================================

/--
Pommerenke [Po61] proved the answer is no for $r>1$, showing that if $f(z)=z^n-r^n$ then
$\{ z: \lvert f(z)\rvert \leq 1\}$ has $n$ connected components, all with diameter
$\to 0$ as $n\to \infty$.
-/
theorem erdos_1048.variants.pommerenke_diam_tendsto_zero (r : ℝ) (hr : 1 < r) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε := by
  -- Choose radial tolerance η = min (ε / 8) ((r - 1) / 2) > 0.
  let η : ℝ := min (ε / 8) ((r - 1) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_eps : η ≤ ε / 8 := min_le_left _ _
  have hη_r : η ≤ (r - 1) / 2 := min_le_right _ _
  have hr_pos : 0 < r := by linarith
  -- Choose N₁ so that for n ≥ N₁, r^n ≥ 2.
  have htend_r : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have hev_r2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ r ^ n :=
    htend_r.eventually (Filter.eventually_ge_atTop 2)
  -- Choose N₂ so that for n ≥ N₂, (1 - η / r)^n < 1 / 2.
  have hratio_lt1 : 1 - η / r < 1 := by
    have : 0 < η / r := div_pos hη_pos hr_pos
    linarith
  have hratio_nonneg : 0 ≤ 1 - η / r := by
    have : η / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    linarith
  have htend_lo : Filter.Tendsto (fun n : ℕ => (1 - η / r) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
  have hev_lo : ∀ᶠ n : ℕ in Filter.atTop, (1 - η / r) ^ n < 1 / 2 :=
    htend_lo.eventually (gt_mem_nhds (by norm_num))
  -- Choose N₃ so that for n ≥ N₃, (r + η)^n > r^n + 1 (since (1 + η/r)^n → ∞).
  have hratio_gt1 : 1 < 1 + η / r := by
    have : 0 < η / r := div_pos hη_pos hr_pos
    linarith
  have htend_hi : Filter.Tendsto (fun n : ℕ => (1 + η / r) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt1
  have hev_hi : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) < (1 + η / r) ^ n :=
    htend_hi.eventually (Filter.eventually_gt_atTop 2)
  -- Choose N₄ so that angular error r * (r + η) * (π / (2n))^2 < (ε / 8)^2 and n ≥ 1.
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (Real.pi * Real.sqrt (r * (r + η)) / (2 * (ε / 8)))
  have hev_ang : ∀ᶠ n : ℕ in Filter.atTop, max N₄ 1 ≤ n := Filter.eventually_ge_atTop (max N₄ 1)
  filter_upwards [hev_r2, hev_lo, hev_hi, hev_ang] with n hr2 hlo hhi hN4
  intro f hf z hz
  subst hf
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hN4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Helper: any w ∈ levelSet f has ‖w^n - r^n‖ ≤ 1, hence Re(w^n) ≥ r^n - 1 ≥ 1 > 0 and |‖w‖ - r| ≤ η.
  have hmem_props : ∀ w ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)),
      0 < (w ^ n).re ∧ r - η ≤ ‖w‖ ∧ ‖w‖ ≤ r + η := by
    intro w hw
    simp only [levelSet, Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_C] at hw
    have hre : r ^ n - 1 ≤ (w ^ n).re := by
      have h1 : |(w ^ n - (r : ℂ) ^ n).re| ≤ ‖w ^ n - (r : ℂ) ^ n‖ := Complex.abs_re_le_norm _
      have h2 : (w ^ n - (r : ℂ) ^ n).re = (w ^ n).re - r ^ n := by
        simp [← Complex.ofReal_pow]
      rw [h2] at h1
      linarith [(abs_le.mp (le_trans h1 hw)).1]
    have hnorm_lo : r ^ n - 1 ≤ ‖w‖ ^ n := by
      have h1 : ‖(r : ℂ) ^ n‖ - ‖w ^ n‖ ≤ ‖(r : ℂ) ^ n - w ^ n‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at h1
      have h2 : ‖(r : ℂ) ^ n‖ = r ^ n := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      rw [h2, norm_pow] at h1
      linarith
    have hnorm_hi : ‖w‖ ^ n ≤ r ^ n + 1 := by
      have h1 : ‖w ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖w ^ n - (r : ℂ) ^ n‖ := norm_sub_norm_le _ _
      have h2 : ‖(r : ℂ) ^ n‖ = r ^ n := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      rw [h2, norm_pow] at h1
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · -- r - η ≤ ‖w‖ since (r - η)^n < r^n / 2 ≤ r^n - 1 ≤ ‖w‖^n.
      have hpow_lo : (r - η) ^ n < ‖w‖ ^ n := by
        have hfac : r - η = r * (1 - η / r) := by field_simp [hr_pos.ne']
        rw [hfac, mul_pow]
        have h1 : r ^ n * (1 - η / r) ^ n < r ^ n * (1 / 2) :=
          mul_lt_mul_of_pos_left hlo (by positivity)
        linarith
      by_contra hlt
      push Not at hlt
      have := pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hlt) n
      linarith
    · -- ‖w‖ ≤ r + η since ‖w‖^n ≤ r^n + 1 < 2 r^n < (r + η)^n.
      have hpow_hi : ‖w‖ ^ n < (r + η) ^ n := by
        have hfac : r + η = r * (1 + η / r) := by field_simp [hr_pos.ne']
        rw [hfac, mul_pow]
        have h1 : r ^ n * 2 < r ^ n * (1 + η / r) ^ n :=
          mul_lt_mul_of_pos_left hhi (by positivity)
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_le_pow_left₀ (by linarith) (le_of_lt hgt) n
      linarith
  -- Find rotation u placing z in the open cone U.
  obtain ⟨u, hu_norm, hu_pow, hu_cone⟩ := exists_rot_cone hn1 (hmem_props z hz).1
  let c : ℝ := Real.cos (Real.pi / (2 * (n : ℝ)))
  let U : Set ℂ := {w : ℂ | ‖w‖ * c < (u * w).re}
  let V : Set ℂ := {w : ℂ | (u * w).re < ‖w‖ * c}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_norm.mul continuous_const)
      (Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have hV_open : IsOpen V :=
    isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id))
      (continuous_norm.mul continuous_const)
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro w hU hV
    simp only [U, V, Set.mem_ofPred_eq] at hU hV
    linarith
  have hcover : levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) ⊆ U ∪ V := by
    intro w hw
    rcases lt_trichotomy (‖w‖ * c) (u * w).re with hlt | heq | hgt
    · exact Or.inl hlt
    · have hre0 := re_pow_eq_zero_of_re_eq_cos hn1 hu_norm hu_pow heq.symm
      have hpos := (hmem_props w hw).1
      linarith
    · exact Or.inr hgt
  -- Connected component of z in levelSet f lies inside U.
  have hcomp_sub_level : connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z ⊆
      levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) :=
    connectedComponentIn_subset _ _
  have hcomp_sub_U : connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z ⊆ U := by
    have hpre : IsPreconnected (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z) :=
      isPreconnected_connectedComponentIn
    have hsub_UV : connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z ⊆ U ∪ V :=
      Set.Subset.trans hcomp_sub_level hcover
    rcases hpre.subset_or_subset hU_open hV_open hUV_disj hsub_UV with hL | hR
    · exact hL
    · have hz_mem : z ∈ connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z :=
        mem_connectedComponentIn hz
      have hz_V : z ∈ V := hR hz_mem
      exact absurd hz_V (Set.disjoint_left.mp hUV_disj hu_cone)
  -- Bound distance from every w in the component to the centre r * u⁻¹.
  have hang_bound : r * (r + η) * (Real.pi / (2 * (n : ℝ))) ^ 2 < (ε / 8) ^ 2 := by
    have hN4_lt : Real.pi * Real.sqrt (r * (r + η)) / (2 * (ε / 8)) < (n : ℝ) :=
      lt_of_lt_of_le hN₄ (by exact_mod_cast le_trans (le_max_left _ _) hN4)
    have hmul : Real.pi * Real.sqrt (r * (r + η)) < 2 * (n : ℝ) * (ε / 8) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (ε / 8))).mp hN4_lt
      linarith
    have hdiv : Real.pi / (2 * (n : ℝ)) * Real.sqrt (r * (r + η)) < ε / 8 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    have hnonneg : 0 ≤ Real.pi / (2 * (n : ℝ)) * Real.sqrt (r * (r + η)) := by positivity
    have hsq := sq_lt_sq' (by linarith) hdiv
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hcenter_bound : ∀ w ∈ connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z,
      dist w ((r : ℂ) * u⁻¹) ≤ ε / 4 := by
    intro w hw
    have hw_level : w ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) := hcomp_sub_level hw
    have hw_U : ‖w‖ * c < (u * w).re := hcomp_sub_U hw
    obtain ⟨_, hlo_w, hhi_w⟩ := hmem_props w hw_level
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hdist_eq : dist w ((r : ℂ) * u⁻¹) = ‖u * w - (r : ℂ)‖ := by
      rw [dist_eq_norm]
      have hmul : u * (w - (r : ℂ) * u⁻¹) = u * w - (r : ℂ) := by
        rw [mul_sub, mul_left_comm, mul_inv_cancel₀ hu_ne, mul_one]
      calc ‖w - (r : ℂ) * u⁻¹‖ = ‖u‖ * ‖w - (r : ℂ) * u⁻¹‖ := by rw [hu_norm, one_mul]
        _ = ‖u * (w - (r : ℂ) * u⁻¹)‖ := (norm_mul _ _).symm
        _ = ‖u * w - (r : ℂ)‖ := by rw [hmul]
    rw [hdist_eq]
    have hsq_uw : ‖u * w - (r : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * r * (u * w).re + r ^ 2 := by
      have h1 := Complex.sq_norm (u * w - (r : ℂ))
      have h2 := Complex.sq_norm (u * w)
      rw [norm_mul, hu_norm, one_mul] at h2
      rw [Complex.normSq_apply] at h1 h2
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1
      linarith
    have h1mc : 1 - c ≤ (Real.pi / (2 * (n : ℝ))) ^ 2 / 2 := one_sub_cos_le_half_sq _
    have hsq_lt : ‖u * w - (r : ℂ)‖ ^ 2 ≤ (ε / 4) ^ 2 := by
      have hwr : (‖w‖ - r) ^ 2 ≤ η ^ 2 := by nlinarith
      have hη2 : η ^ 2 ≤ (ε / 8) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hη_pos, abs_of_pos (by linarith)]; exact hη_eps)
      have h2rw : 2 * r * ‖w‖ * (1 - c) ≤ r * (r + η) * (Real.pi / (2 * (n : ℝ))) ^ 2 := by
        have h1 : 2 * r * ‖w‖ * (1 - c) ≤ 2 * r * ‖w‖ * ((Real.pi / (2 * (n : ℝ))) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1mc (by positivity)
        have h2 : 2 * r * ‖w‖ * ((Real.pi / (2 * (n : ℝ))) ^ 2 / 2) =
            r * ‖w‖ * (Real.pi / (2 * (n : ℝ))) ^ 2 := by ring
        have h3 : r * ‖w‖ * (Real.pi / (2 * (n : ℝ))) ^ 2 ≤
            r * (r + η) * (Real.pi / (2 * (n : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi_w (le_of_lt hr_pos)) (by positivity)
        linarith
      have hre_step : ‖w‖ ^ 2 - 2 * r * (u * w).re + r ^ 2 ≤
          (‖w‖ - r) ^ 2 + 2 * r * ‖w‖ * (1 - c) := by
        have : 2 * r * (‖w‖ * c) < 2 * r * (u * w).re := mul_lt_mul_of_pos_left hw_U (by positivity)
        nlinarith
      nlinarith
    nlinarith [norm_nonneg (u * w - (r : ℂ))]
  -- Conclude ediam ≤ ofReal (ε / 2) < ofReal ε.
  have hediam_le : Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z) ≤
      ENNReal.ofReal (ε / 2) := by
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    calc dist x y ≤ dist x ((r : ℂ) * u⁻¹) + dist ((r : ℂ) * u⁻¹) y := dist_triangle _ _ _
      _ = dist x ((r : ℂ) * u⁻¹) + dist y ((r : ℂ) * u⁻¹) := by rw [dist_comm ((r : ℂ) * u⁻¹) y]
      _ ≤ ε / 4 + ε / 4 := add_le_add (hcenter_bound x hx) (hcenter_bound y hy)
      _ = ε / 2 := by ring
  exact lt_of_le_of_lt hediam_le (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))

end Erdos1048

#print axioms Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero
