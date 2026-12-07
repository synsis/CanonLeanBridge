import OAI.Analysis.IntegralMeans.Spectrum

/-!
# Bridge: OAI/Analysis/IntegralMeans -> FormalConjectures/Wikipedia/Brennanconjecture

This file reproduces verbatim the definitions and target statements from
`FormalConjectures/Wikipedia/Brennanconjecture.lean` and proves:
- `BrennanConjecture.brennan_universalSpectrumBounded` (`[category research open, AMS 30]`, unlinked!)
- `BrennanConjecture.brennan_universalSpectrum` (`[category research solved, AMS 30]`)
- `BrennanConjecture.brennan_spectra_eq` (`[category API, AMS 30]`)
- `BrennanConjecture.brennan` (`[category API, AMS 30]`)

Mathematical bridge:
1. Convert `FormalConjectures`'s `IsUnivalentNormalized` (`AnalyticOn ℂ f unitDisk`) to
   `OAI.Brennan.Schlicht` (`DifferentiableOn ℂ f disk`) and bridge `OAI.Brennan.uniform_inverse_square_bound`
   to the `ℝ`-valued `integralMeansSpectrum f (-2) ≤ 1` for every `f ∈ S`.
2. Construct the explicit bounded univalent cardioid witness `cardioidMap z = z + z^2 / 2`,
   proving `IsUnivalentNormalized cardioidMap`, `Bornology.IsBounded (cardioidMap '' unitDisk)`,
   and `1 ≤ integralMeansSpectrum cardioidMap (-2)` via an elementary arc lower bound near `z = -1`.
   Since `OAI/Analysis/IntegralMeans` only used the unbounded Koebe function for the lower bound,
   our bounded witness closes the unlinked `research open` bounded Brennan conjecture
   `universalSpectrumBounded (-2) = 1` alongside `universalSpectrum (-2) = 1`.
-/

namespace BrennanConjecture

open Complex Filter MeasureTheory Set Topology

-- Verbatim definitions from FormalConjectures/Wikipedia/Brennanconjecture.lean

def unitDisk : Set ℂ := {z | ‖z‖ < 1}

/-- The standard class $\mathcal{S}$ of normalised univalent functions on $\mathbb{D}$. -/
structure IsUnivalentNormalized (f : ℂ → ℂ) : Prop where
  analyticOn : AnalyticOn ℂ f unitDisk
  injOn      : InjOn f unitDisk
  map_zero   : f 0 = 0
  deriv_zero : deriv f 0 = 1

/-- $\beta_f(\tau) := \limsup_{r \to 1^-}
\frac{\log \int_{-\pi}^{\pi} |f'(re^{i\theta})|^\tau \, d\theta}{|\log(1-r)|}$ -/
noncomputable def integralMeansSpectrum (f : ℂ → ℂ) (τ : ℝ) : ℝ :=
  limsup
    (fun r => Real.log (∫ θ in Ioc (-Real.pi) Real.pi,
        ‖deriv f (r • exp (Complex.I * θ))‖ ^ τ) /
      |Real.log (1 - r)|)
    (𝓝[Iio 1] (1 : ℝ))

noncomputable def universalSpectrum (τ : ℝ) : ℝ :=
  sSup {β | ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧ β = integralMeansSpectrum f τ}

noncomputable def universalSpectrumBounded (τ : ℝ) : ℝ :=
  sSup {β | ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧
    Bornology.IsBounded (f '' unitDisk) ∧ β = integralMeansSpectrum f τ}

-- Bridge lemmas

private lemma unitDisk_eq_disk : unitDisk = OAI.Brennan.disk := by
  ext z
  simp [unitDisk, OAI.Brennan.disk]

private lemma IsUnivalentNormalized.toSchlicht {f : ℂ → ℂ} (hf : IsUnivalentNormalized f) :
    OAI.Brennan.Schlicht f := by
  refine ⟨⟨?_, ?_⟩, hf.map_zero, hf.deriv_zero⟩
  · rw [← unitDisk_eq_disk]
    exact hf.analyticOn.differentiableOn
  · rw [← unitDisk_eq_disk]
    exact hf.injOn

private lemma fcIntegral_eq_two_pi_mul_integralMean (f : ℂ → ℂ) (τ r : ℝ) :
    (∫ θ in Ioc (-Real.pi) Real.pi, ‖deriv f (r • exp (Complex.I * θ))‖ ^ τ) =
      2 * Real.pi * OAI.Brennan.integralMean f τ r := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← intervalIntegral.integral_of_le hpi]
  dsimp [OAI.Brennan.integralMean]
  rw [mul_inv_cancel_left₀ h2pi]
  congr 1
  ext θ
  rw [mul_comm Complex.I (θ : ℂ)]

private lemma abs_log_one_sub_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    |Real.log (1 - r)| = Real.log (1 / (1 - r)) := by
  have hd : 0 < 1 - r := by linarith
  have hd1 : 1 - r < 1 := by linarith
  have hneg : Real.log (1 - r) < 0 := Real.log_neg hd hd1
  rw [abs_of_neg hneg, one_div, Real.log_inv]

private lemma real_limsup_le_of_eventually_le {α : Type*} {l : Filter α} {u : α → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ᶠ x in l, u x ≤ b) :
    limsup u l ≤ b := by
  rw [Filter.limsup_eq]
  by_cases hbdd : BddBelow {a : ℝ | ∀ᶠ x in l, u x ≤ a}
  · exact csInf_le hbdd h
  · rw [Real.sInf_of_not_bddBelow hbdd]
    exact hb

private lemma integralMeansSpectrum_eventually_le {f : ℂ → ℂ} (hf : IsUnivalentNormalized f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[Iio 1] (1 : ℝ),
      Real.log (∫ θ in Ioc (-Real.pi) Real.pi,
          ‖deriv f (r • exp (Complex.I * θ))‖ ^ (-2 : ℝ)) /
        |Real.log (1 - r)| ≤ 1 + 2 * ε := by
  obtain ⟨C, hC, hbound⟩ := OAI.Brennan.uniform_inverse_square_bound ε hε
  have hC' : 0 < 2 * Real.pi * C := by positivity
  have hlim : Tendsto (fun r : ℝ => Real.log (2 * Real.pi * C) / Real.log (1 / (1 - r)))
      (𝓝[Iio 1] (1 : ℝ)) (𝓝 0) :=
    OAI.Brennan.tendsto_log_boundary.const_div_atTop (Real.log (2 * Real.pi * C))
  have hev : ∀ᶠ r : ℝ in 𝓝[Iio 1] (1 : ℝ),
      Real.log (2 * Real.pi * C) / Real.log (1 / (1 - r)) ≤ ε :=
    hlim.eventually (Iic_mem_nhds hε)
  filter_upwards [OAI.Brennan.eventually_radius, hev] with r hr hlogε
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := hr.2
  rw [fcIntegral_eq_two_pi_mul_integralMean, abs_log_one_sub_eq hr0 hr1]
  have hMpos : 0 < 2 * Real.pi * OAI.Brennan.integralMean f (-2) r :=
    mul_pos (by positivity) (OAI.Brennan.integralMean_pos hf.toSchlicht.1 hr0.le hr1 (-2))
  have hMle : 2 * Real.pi * OAI.Brennan.integralMean f (-2) r ≤
      (2 * Real.pi * C) * (1 - r) ^ (-(1 + ε)) := by
    have hb := hbound f hf.toSchlicht r hr.1 hr1
    calc
      2 * Real.pi * OAI.Brennan.integralMean f (-2) r
          ≤ 2 * Real.pi * (C * (1 - r) ^ (-1 - ε)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 * Real.pi * C) * (1 - r) ^ (-(1 + ε)) := by
            rw [show (-1 - ε : ℝ) = -(1 + ε) by ring]; ring
  have hstep := OAI.Brennan.log_power_upper hMpos hC' hr0 hr1 hMle
  linarith

private lemma integralMeansSpectrum_le_one {f : ℂ → ℂ} (hf : IsUnivalentNormalized f) :
    integralMeansSpectrum f (-2) ≤ 1 := by
  by_contra h
  push Not at h
  set ε : ℝ := (integralMeansSpectrum f (-2) - 1) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hle : integralMeansSpectrum f (-2) ≤ 1 + 2 * ε :=
    real_limsup_le_of_eventually_le (by linarith) (integralMeansSpectrum_eventually_le hf hε)
  dsimp [ε] at hle
  linarith

-- Explicit bounded univalent witness: cardioid map f₀(z) = z + z²/2

private noncomputable def cardioidMap (z : ℂ) : ℂ := z + z ^ 2 / 2

private lemma cardioidMap_hasDerivAt (z : ℂ) :
    HasDerivAt cardioidMap (1 + z) z := by
  have h1 : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
  have h2 : HasDerivAt (fun w : ℂ => w ^ 2 / 2) ((2 * z ^ (2 - 1)) / 2) z :=
    ((hasDerivAt_pow 2 z).div_const (2 : ℂ))
  have h3 : HasDerivAt cardioidMap (1 + (2 * z ^ (2 - 1)) / 2) z := h1.add h2
  convert h3 using 1
  norm_num

private lemma cardioidMap_isUnivalentNormalized : IsUnivalentNormalized cardioidMap where
  analyticOn := by
    have h1 : AnalyticOn ℂ (fun z : ℂ => z) unitDisk := analyticOn_id
    have h2 : AnalyticOn ℂ (fun z : ℂ => z ^ 2 / 2) unitDisk :=
      (h1.pow 2).div analyticOn_const (fun _ _ => by norm_num)
    exact h1.add h2
  injOn := by
    intro z hz w hw hzw
    have hz' : ‖z‖ < 1 := hz
    have hw' : ‖w‖ < 1 := hw
    have hfac : (z - w) * (1 + (z + w) / 2) = 0 := by
      dsimp [cardioidMap] at hzw
      linear_combination hzw
    have hne : 1 + (z + w) / 2 ≠ 0 := by
      intro h0
      have heq : (z + w) / 2 = -1 := by linear_combination h0
      have hnorm : ‖(z + w) / 2‖ = 1 := by rw [heq]; simp
      have hlt : ‖(z + w) / 2‖ < 1 := by
        rw [norm_div, Complex.norm_ofNat]
        have htri : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
        linarith
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  map_zero := by simp [cardioidMap]
  deriv_zero := by
    simpa using (cardioidMap_hasDerivAt 0).deriv

private lemma cardioidMap_isBounded : Bornology.IsBounded (cardioidMap '' unitDisk) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ < 1 := hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖cardioidMap z‖ = ‖z + z ^ 2 / 2‖ := rfl
    _ ≤ ‖z‖ + ‖z ^ 2 / 2‖ := norm_add_le _ _
    _ = ‖z‖ + ‖z‖ ^ 2 / 2 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
    _ ≤ 2 := by nlinarith [norm_nonneg z]

private lemma cardioid_arc_deriv_bound {r θ : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ 1 - r) :
    ‖deriv cardioidMap (-OAI.Brennan.circlePoint r θ)‖ ≤ 2 * (1 - r) := by
  have hr0 : 0 ≤ r := by linarith
  have hδ : 0 < 1 - r := by linarith
  have he : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    simpa [mul_comm] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
  rw [(cardioidMap_hasDerivAt (-OAI.Brennan.circlePoint r θ)).deriv]
  have hident : (1 : ℂ) + -OAI.Brennan.circlePoint r θ =
      ((1 - r : ℝ) : ℂ) - (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
    simp only [OAI.Brennan.circlePoint, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hident]
  calc
    ‖((1 - r : ℝ) : ℂ) - (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖
        ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ :=
          norm_sub_le _ _
    _ ≤ (1 - r) + r * |θ| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hr0)
    _ ≤ 2 * (1 - r) := by nlinarith [abs_nonneg θ]

private lemma cardioid_arc_inverse_lower {r θ : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ 1 - r) :
    1 / (4 * (1 - r) ^ 2) ≤
      ‖deriv cardioidMap (-OAI.Brennan.circlePoint r θ)‖ ^ (-2 : ℝ) := by
  have hn : 0 < ‖deriv cardioidMap (-OAI.Brennan.circlePoint r θ)‖ := by
    rw [(cardioidMap_hasDerivAt _).deriv]
    refine norm_pos_iff.mpr ?_
    intro h0
    have hcp : ‖OAI.Brennan.circlePoint r θ‖ < 1 := by
      have hm := OAI.Brennan.circlePoint_mem_disk (by linarith : 0 ≤ r) hr1 θ
      simpa [OAI.Brennan.disk] using hm
    have heq : OAI.Brennan.circlePoint r θ = 1 := by linear_combination -h0
    rw [heq] at hcp
    simp at hcp
  have hb := Real.rpow_le_rpow_of_nonpos hn (cardioid_arc_deriv_bound hr hr1 hθ) (by norm_num : (-2 : ℝ) ≤ 0)
  have hid : 1 / (4 * (1 - r) ^ 2) = (2 * (1 - r)) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two]
    ring
  exact hid.trans_le hb

private lemma cardioid_mean_lower {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    1 / (2 * (1 - r)) ≤
      ∫ θ in Ioc (-Real.pi) Real.pi,
        ‖deriv cardioidMap (r • exp (Complex.I * θ))‖ ^ (-2 : ℝ) := by
  rw [fcIntegral_eq_two_pi_mul_integralMean]
  let F : ℝ → ℝ := fun θ => ‖deriv cardioidMap (OAI.Brennan.circlePoint r θ)‖ ^ (-2 : ℝ)
  let G : ℝ → ℝ := fun θ => ‖deriv cardioidMap (-OAI.Brennan.circlePoint r θ)‖ ^ (-2 : ℝ)
  have hF := (OAI.Brennan.continuous_circle_deriv_rpow cardioidMap_isUnivalentNormalized.toSchlicht.1
    (by linarith) hr1 (-2)).intervalIntegrable (μ := volume)
  have hG := (OAI.Brennan.continuous_neg_circle_deriv_rpow cardioidMap_isUnivalentNormalized.toSchlicht.1
    (by linarith) hr1 (-2)).intervalIntegrable (μ := volume)
  have hfull : (∫ θ in -Real.pi..Real.pi, G θ) = ∫ θ in -Real.pi..Real.pi, F θ := by
    have he (θ : ℝ) : G θ = F (θ + Real.pi) := by
      dsimp [G, F]
      congr 3
      simp [OAI.Brennan.circlePoint, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]
    simp_rw [he]
    rw [intervalIntegral.integral_comp_add_right (f := F) Real.pi]
    have hp := ((OAI.Brennan.periodic_circlePoint r).comp
      (fun z => ‖deriv cardioidMap z‖ ^ (-2 : ℝ))).intervalIntegral_add_eq (-Real.pi) 0
    convert hp.symm using 1 <;> congr 1 <;> ring
  have hpart := intervalIntegral.integral_mono_on (by linarith : -(1 - r) ≤ 1 - r)
    (intervalIntegrable_const (a := -(1 - r)) (b := 1 - r) (c := 1 / (4 * (1 - r) ^ 2)))
    (hG (-(1 - r)) (1 - r)) (fun θ hθ => cardioid_arc_inverse_lower hr hr1 (abs_le.mpr hθ))
  have heq : (∫ _ in -(1 - r)..(1 - r), 1 / (4 * (1 - r) ^ 2)) = 1 / (2 * (1 - r)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hd : 1 - r ≠ 0 := by linarith
    field_simp [hd]
    ring
  rw [heq] at hpart
  have hlarge := intervalIntegral.integral_mono_interval
    (by linarith [Real.pi_gt_three] : -Real.pi ≤ -(1 - r))
    (by linarith : -(1 - r) ≤ 1 - r)
    (by linarith [Real.pi_gt_three] : 1 - r ≤ Real.pi)
    (Eventually.of_forall (fun θ => Real.rpow_nonneg (norm_nonneg _) (-2)))
    (hG (-Real.pi) Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc
    1 / (2 * (1 - r)) ≤ ∫ θ in -Real.pi..Real.pi, G θ := hpart.trans hlarge
    _ = ∫ θ in -Real.pi..Real.pi, F θ := hfull
    _ = 2 * Real.pi * OAI.Brennan.integralMean cardioidMap (-2) r := by
          dsimp [OAI.Brennan.integralMean, F, OAI.Brennan.circlePoint]
          rw [mul_inv_cancel_left₀ h2pi]

private lemma cardioidMap_spectrum_ge_one :
    1 ≤ integralMeansSpectrum cardioidMap (-2) := by
  have hlim : Tendsto (fun r : ℝ => Real.log (1 / 2) / Real.log (1 / (1 - r)) + 1)
      (𝓝[Iio 1] (1 : ℝ)) (𝓝 1) := by
    simpa using (OAI.Brennan.tendsto_log_boundary.const_div_atTop (Real.log (1 / 2))).add_const 1
  have hbd_above : IsBoundedUnder (· ≤ ·) (𝓝[Iio 1] (1 : ℝ))
      (fun r => Real.log (∫ θ in Ioc (-Real.pi) Real.pi,
          ‖deriv cardioidMap (r • exp (Complex.I * θ))‖ ^ (-2 : ℝ)) /
        |Real.log (1 - r)|) :=
    ⟨1 + 2 * 1, Filter.eventually_map.mpr
      (integralMeansSpectrum_eventually_le cardioidMap_isUnivalentNormalized zero_lt_one)⟩
  have hbd_below : IsCoboundedUnder (· ≤ ·) (𝓝[Iio 1] (1 : ℝ))
      (fun r : ℝ => Real.log (1 / 2) / Real.log (1 / (1 - r)) + 1) :=
    hlim.isBoundedUnder_ge.isCoboundedUnder_le
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_ hbd_below hbd_above
  filter_upwards [OAI.Brennan.eventually_radius] with r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := hr.2
  have hd : 0 < 1 - r := by linarith
  have hl : 0 < Real.log (1 / (1 - r)) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  rw [abs_log_one_sub_eq hr0 hr1]
  have hlow := cardioid_mean_lower hr.1 hr1
  have hpos : 0 < (1 / 2 : ℝ) * (1 / (1 - r)) := by positivity
  have hid : 1 / (2 * (1 - r)) = (1 / 2 : ℝ) * (1 / (1 - r)) := by
    field_simp [hd.ne']
  rw [hid] at hlow
  have hlog := Real.log_le_log hpos hlow
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne', one_mul]
  exact hlog

private lemma cardioidMap_spectrum_eq_one :
    integralMeansSpectrum cardioidMap (-2) = 1 :=
  le_antisymm (integralMeansSpectrum_le_one cardioidMap_isUnivalentNormalized)
    cardioidMap_spectrum_ge_one

-- Target theorems (verbatim signatures from FormalConjectures/Wikipedia/Brennanconjecture.lean)

theorem brennan_universalSpectrum :
    universalSpectrum (-2) = 1 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨1, cardioidMap, cardioidMap_isUnivalentNormalized, cardioidMap_spectrum_eq_one.symm⟩
    · rintro β ⟨f, hf, rfl⟩
      exact integralMeansSpectrum_le_one hf
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro β ⟨f, hf, rfl⟩
      exact integralMeansSpectrum_le_one hf
    · exact ⟨cardioidMap, cardioidMap_isUnivalentNormalized, cardioidMap_spectrum_eq_one.symm⟩

theorem brennan_universalSpectrumBounded :
    universalSpectrumBounded (-2) = 1 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨1, cardioidMap, cardioidMap_isUnivalentNormalized, cardioidMap_isBounded,
        cardioidMap_spectrum_eq_one.symm⟩
    · rintro β ⟨f, hf, _, rfl⟩
      exact integralMeansSpectrum_le_one hf
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro β ⟨f, hf, _, rfl⟩
      exact integralMeansSpectrum_le_one hf
    · exact ⟨cardioidMap, cardioidMap_isUnivalentNormalized, cardioidMap_isBounded,
        cardioidMap_spectrum_eq_one.symm⟩

theorem brennan_spectra_eq :
    universalSpectrum (-2) = universalSpectrumBounded (-2) := by
  rw [brennan_universalSpectrum, brennan_universalSpectrumBounded]

theorem brennan :
    universalSpectrum (-2) = 1 ∧ universalSpectrumBounded (-2) = 1 :=
  ⟨brennan_universalSpectrum, brennan_universalSpectrumBounded⟩

end BrennanConjecture

#print axioms BrennanConjecture.brennan_universalSpectrumBounded
#print axioms BrennanConjecture.brennan_universalSpectrum
#print axioms BrennanConjecture.brennan_spectra_eq
#print axioms BrennanConjecture.brennan
