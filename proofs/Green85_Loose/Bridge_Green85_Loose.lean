import Mathlib

/-!
# Standalone Lean 4 Proof of `Green85.green_85_loose`

Target: `FormalConjectures/GreensOpenProblems/85.lean#L60-L71`
(`Green85.green_85_loose`, `@[category research solved, AMS 28 52]`).

Proof: Fubini + Cauchy–Schwarz gives $\iint_{[0,1]^2} g(x_1, x_2)\,dx_1\,dx_2 \ge \alpha^2$
where $g(x_1, x_2) = \mu(\{y : (x_1, y) \in A \land (x_2, y) \in A\})$. Removing the diagonal
strip $|x_1 - x_2| \le \alpha^2/4$ (measure $\le \alpha^2/2$) leaves integral $\ge \alpha^2/2$,
while integrating $1/|x_1 - x_2|$ over the complement is $\le 2\log(4/\alpha^2) < 6\log(1/\alpha)$
for $\alpha \in (0, 1/4)$. Thus some $(x_1, x_2)$ has $|x_1 - x_2|\,g(x_1, x_2) > \frac{\alpha^2}{16\log(1/\alpha)}$,
and the vertical fiber contains $y_1, y_2$ with $|y_1 - y_2| \ge g(x_1, x_2)/2$.
-/

open Filter MeasureTheory Set Topology

namespace Green85

/-- Every subset `S ⊆ [0, 1]` of positive Lebesgue measure contains two points at distance
at least `(volume S).toReal / 2`. -/
private lemma exists_two_mem_dist_ge_half_measure {S : Set ℝ} (hS : S ⊆ Icc 0 1)
    (hpos : 0 < (volume S).toReal) :
    ∃ y₁ ∈ S, ∃ y₂ ∈ S, (volume S).toReal / 2 ≤ |y₁ - y₂| := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  have hbddA : BddAbove S := ⟨1, fun y hy => (hS hy).2⟩
  have hbddB : BddBelow S := ⟨0, fun y hy => (hS hy).1⟩
  have hsub : S ⊆ Icc (sInf S) (sSup S) := fun y hy => ⟨csInf_le hbddB hy, le_csSup hbddA hy⟩
  have hfin : volume (Icc (sInf S) (sSup S)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hle_m : volume S ≤ volume (Icc (sInf S) (sSup S)) := measure_mono hsub
  have hle_r : (volume S).toReal ≤ (volume (Icc (sInf S) (sSup S))).toReal :=
    ENNReal.toReal_mono hfin hle_m
  have hinf_le_sup : sInf S ≤ sSup S := by
    obtain ⟨y, hy⟩ := hne
    exact (csInf_le hbddB hy).trans (le_csSup hbddA hy)
  have hdiff : (volume S).toReal ≤ sSup S - sInf S := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hinf_le_sup)] at hle_r
    exact hle_r
  obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hne
    (by linarith : sInf S < sInf S + (volume S).toReal / 4)
  obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hne
    (by linarith : sSup S - (volume S).toReal / 4 < sSup S)
  refine ⟨y₁, hy₁, y₂, hy₂, ?_⟩
  have h1 : (volume S).toReal / 2 ≤ y₂ - y₁ := by linarith
  have h2 : y₂ - y₁ ≤ |y₁ - y₂| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- For fixed `x ∈ [0, 1]` and `0 < δ < 1`, the integral of `|x - t|⁻¹` over
`{t ∈ [0, 1] | δ < |x - t|}` is at most `2 * log (1 / δ)`. -/
private lemma integral_inv_abs_sub_le {x δ : ℝ} (hx : x ∈ Icc 0 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ t in {t ∈ Icc (0 : ℝ) 1 | δ < |x - t|}, |x - t|⁻¹ ≤ 2 * Real.log (1 / δ) := by
  let S₁ : Set ℝ := Icc 0 1 ∩ Ioi (x + δ)
  let S₂ : Set ℝ := Icc 0 1 ∩ Iio (x - δ)
  have hset : {t ∈ Icc (0 : ℝ) 1 | δ < |x - t|} = S₁ ∪ S₂ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio,
      S₁, S₂, lt_abs]
    constructor
    · rintro ⟨ht, h1 | h2⟩
      · right; exact ⟨ht, by linarith⟩
      · left; exact ⟨ht, by linarith⟩
    · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
      · exact ⟨ht, Or.inr (by linarith)⟩
      · exact ⟨ht, Or.inl (by linarith)⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun t h1 h2 => by
    have hgt : x + δ < t := h1.2
    have hlt : t < x - δ := h2.2
    linarith
  -- Bound integral on S₁
  have hS₁_sub : S₁ ⊆ Ioc (x + δ) (x + 1) := by
    intro t ⟨ht, hgt⟩
    exact ⟨hgt, by linarith [ht.2, hx.1]⟩
  have hint_Ioc1 : IntegrableOn (fun t : ℝ => (t - x)⁻¹) (Ioc (x + δ) (x + 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => (t - x)⁻¹) (Icc (x + δ) (x + 1)) := by
      intro t ht
      refine (continuousAt_id.sub continuousAt_const).inv₀ ?_ |>.continuousWithinAt
      change t - x ≠ 0
      linarith [ht.1]
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hI1 : ∫ t in S₁, |x - t|⁻¹ ≤ Real.log (1 / δ) := by
    have heq : ∫ t in S₁, |x - t|⁻¹ = ∫ t in S₁, (t - x)⁻¹ := by
      refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Ioi) fun t ht => ?_
      have hgt : x + δ < t := ht.2
      have hpos : 0 < t - x := by linarith
      rw [abs_sub_comm, abs_of_pos hpos]
    rw [heq]
    have hle : ∫ t in S₁, (t - x)⁻¹ ≤ ∫ t in Ioc (x + δ) (x + 1), (t - x)⁻¹ := by
      refine setIntegral_mono_set hint_Ioc1 ?_ (ae_of_all _ fun t ht => hS₁_sub ht)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht =>
        inv_nonneg.mpr (by linarith [ht.1]))
    have hval : ∫ t in Ioc (x + δ) (x + 1), (t - x)⁻¹ = Real.log (1 / δ) := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) x]
      simp only [add_sub_cancel_left]
      rw [integral_inv_of_pos hδ0 zero_lt_one]
    linarith
  -- Bound integral on S₂
  have hS₂_sub : S₂ ⊆ Icc (x - 1) (x - δ) := by
    intro t ⟨ht, hlt⟩
    have hlt' : t < x - δ := hlt
    exact ⟨by linarith [ht.1, hx.2], hlt'.le⟩
  have hint_Icc2 : IntegrableOn (fun t : ℝ => (x - t)⁻¹) (Icc (x - 1) (x - δ)) := by
    have hcont : ContinuousOn (fun t : ℝ => (x - t)⁻¹) (Icc (x - 1) (x - δ)) := by
      intro t ht
      refine (continuousAt_const.sub continuousAt_id).inv₀ ?_ |>.continuousWithinAt
      change x - t ≠ 0
      linarith [ht.2]
    exact hcont.integrableOn_Icc
  have hI2 : ∫ t in S₂, |x - t|⁻¹ ≤ Real.log (1 / δ) := by
    have heq : ∫ t in S₂, |x - t|⁻¹ = ∫ t in S₂, (x - t)⁻¹ := by
      refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Iio) fun t ht => ?_
      have hlt : t < x - δ := ht.2
      have hpos : 0 < x - t := by linarith
      rw [abs_of_pos hpos]
    rw [heq]
    have hle : ∫ t in S₂, (x - t)⁻¹ ≤ ∫ t in Icc (x - 1) (x - δ), (x - t)⁻¹ := by
      refine setIntegral_mono_set hint_Icc2 ?_ (ae_of_all _ fun t ht => hS₂_sub ht)
      exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun t ht =>
        inv_nonneg.mpr (by linarith [ht.2]))
    have hval : ∫ t in Icc (x - 1) (x - δ), (x - t)⁻¹ = Real.log (1 / δ) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) x]
      simp only [sub_sub_cancel]
      rw [integral_inv_of_pos hδ0 zero_lt_one]
    linarith
  have hint1 : IntegrableOn (fun t : ℝ => |x - t|⁻¹) S₁ := by
    have heq : EqOn (fun t : ℝ => |x - t|⁻¹) (fun t : ℝ => (t - x)⁻¹) S₁ := fun t ht => by
      dsimp only
      have hgt : x + δ < t := ht.2
      rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact (hint_Ioc1.mono_set hS₁_sub).congr_fun heq.symm (measurableSet_Icc.inter measurableSet_Ioi)
  have hint2 : IntegrableOn (fun t : ℝ => |x - t|⁻¹) S₂ := by
    have heq : EqOn (fun t : ℝ => |x - t|⁻¹) (fun t : ℝ => (x - t)⁻¹) S₂ := fun t ht => by
      dsimp only
      have hlt : t < x - δ := ht.2
      rw [abs_of_pos (by linarith)]
    exact (hint_Icc2.mono_set hS₂_sub).congr_fun heq.symm (measurableSet_Icc.inter measurableSet_Iio)
  rw [hset, setIntegral_union hdisj (measurableSet_Icc.inter measurableSet_Iio) hint1 hint2]
  linarith

theorem green_85_loose :
    ∃ c > 0, ∀ᶠ α in 𝓝[>] 0,
    ∀ A : Set (ℝ × ℝ),
    IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
    A.Nonempty →
    α = (volume A).toReal →
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      c * α ^ 2 * (Real.log (1/α))⁻¹ ≤ |x₁ - x₂| * |y₁ - y₂| := by
  refine ⟨1 / 32, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with α hα
  rcases hα with ⟨hα0, hα14⟩
  intro A hA_open hA_sub _ hα_eq
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  let I : Set ℝ := Icc 0 1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  let indA : ℝ × ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hindA_meas : Measurable indA := measurable_const.indicator hA_meas
  have hI_vol : volume I = 1 := by simp [I]
  have hI_vol_real : volume.real I = 1 := by simp [Measure.real, hI_vol]
  have hII_vol : volume (I ×ˢ I) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hI_vol, mul_one]
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ, hI_vol]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (I ×ˢ I)) :=
    ⟨by rw [Measure.restrict_apply_univ, hII_vol]; exact ENNReal.one_lt_top⟩
  -- Step 1: `∫ y in I, f y = α`, where `f y = ∫ x in I, indA (x, y)`.
  let f : ℝ → ℝ := fun y => ∫ x in I, indA (x, y)
  have hindA_int : IntegrableOn indA (I ×ˢ I) := by
    refine Integrable.mono' (g := fun _ : ℝ × ℝ => (1 : ℝ))
      (integrableOn_const (by rw [hII_vol]; exact ENNReal.one_ne_top))
      hindA_meas.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [indA, Real.norm_eq_abs]
    by_cases hp : p ∈ A <;> simp [hp]
  have hf_int : ∫ y in I, f y = α := by
    have hfub : ∫ p in I ×ˢ I, indA p = ∫ y in I, ∫ x in I, indA (x, y) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    have hA_eq : ∫ p in I ×ˢ I, indA p = α := by
      rw [hα_eq]
      simp only [indA]
      rw [setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub, setIntegral_const,
        smul_eq_mul, mul_one]
      rfl
    linarith
  -- Step 2: Cauchy–Schwarz on `f` over `I`: `α^2 ≤ ∫ y in I, (f y)^2`.
  have hf_smeas : StronglyMeasurable f := MeasureTheory.StronglyMeasurable.integral_prod_left (f := fun x y => indA (x, y)) hindA_meas.stronglyMeasurable
  have hf_bdd : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := by
    intro y
    constructor
    · exact setIntegral_nonneg hI_meas fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · calc ∫ x in I, indA (x, y)
          ≤ ∫ _ in I, (1 : ℝ) := by
            refine setIntegral_mono_on ?_
              (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
              hI_meas fun x _ => ?_
            · refine Integrable.mono' (g := fun _ => (1 : ℝ))
                (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
                (hindA_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
              filter_upwards with x
              simp only [indA, Real.norm_eq_abs]
              by_cases h : (x, y) ∈ A <;> simp [h]
            · simp only [indA]
              by_cases h : (x, y) ∈ A <;> simp [h]
        _ = 1 := by simp [hI_vol_real]
  have hf_int_on : IntegrableOn f I := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ))
      (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
      hf_smeas.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd y).1]; exact (hf_bdd y).2)
  have hf2_int_on : IntegrableOn (fun y => (f y) ^ 2) I := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ))
      (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
      (hf_smeas.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hf_bdd y).1, (hf_bdd y).2])
  have hCS : α ^ 2 ≤ ∫ y in I, (f y) ^ 2 := by
    have hnn : 0 ≤ ∫ y in I, (f y - α) ^ 2 :=
      setIntegral_nonneg hI_meas fun y _ => sq_nonneg _
    have hexp : ∫ y in I, (f y - α) ^ 2 = (∫ y in I, (f y) ^ 2) - α ^ 2 := by
      have h1 : (fun y => (f y - α) ^ 2) = fun y => (f y ^ 2 - (2 * α) * f y) + α ^ 2 := by
        ext y; ring
      rw [h1]
      have hsub : IntegrableOn (fun y => f y ^ 2 - (2 * α) * f y) I :=
        hf2_int_on.sub (hf_int_on.const_mul (2 * α))
      have hc : IntegrableOn (fun _ : ℝ => α ^ 2) I :=
        integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top)
      rw [integral_add hsub hc, integral_sub hf2_int_on (hf_int_on.const_mul (2 * α)),
        integral_const_mul, hf_int, setIntegral_const, smul_eq_mul, hI_vol_real]
      ring
    linarith
  -- Step 3: Define `g (x₁, x₂) = ∫ y in I, indA (x₁, y) * indA (x₂, y)` and show
  -- `∫ p in I ×ˢ I, g p = ∫ y in I, (f y)^2`.
  let g : ℝ × ℝ → ℝ := fun p => ∫ y in I, indA (p.1, y) * indA (p.2, y)
  have hF_meas : Measurable (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2)) :=
    (hindA_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hindA_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hF_int : Integrable (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2))
      ((volume.restrict (I ×ˢ I)).prod (volume.restrict I)) := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ))
      (integrable_const (1 : ℝ))
      hF_meas.aestronglyMeasurable ?_
    filter_upwards with q
    simp only [indA, Real.norm_eq_abs]
    by_cases h1 : (q.1.1, q.2) ∈ A <;> by_cases h2 : (q.1.2, q.2) ∈ A <;> simp [h1, h2]
  have hg_int_eq : ∫ p in I ×ˢ I, g p = ∫ y in I, (f y) ^ 2 := by
    have h1 : ∫ p in I ×ˢ I, g p =
        ∫ y in I, ∫ p in I ×ˢ I, indA (p.1, y) * indA (p.2, y) := by
      have hsymm := integral_prod_symm
        (μ := volume.restrict (I ×ˢ I)) (ν := volume.restrict I)
        (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2)) hF_int
      have hprod := integral_prod
        (μ := volume.restrict (I ×ˢ I)) (ν := volume.restrict I)
        (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2)) hF_int
      exact hprod.symm.trans hsymm
    rw [h1]
    refine setIntegral_congr_fun hI_meas fun y _ => ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun x => indA (x, y)) (g := fun x => indA (x, y)), sq]
  have hg_smeas : StronglyMeasurable g := hF_meas.stronglyMeasurable.integral_prod_right
  have hg_bdd : ∀ p, 0 ≤ g p ∧ g p ≤ 1 := by
    intro p
    constructor
    · exact setIntegral_nonneg hI_meas fun y _ =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · calc ∫ y in I, indA (p.1, y) * indA (p.2, y)
          ≤ ∫ _ in I, (1 : ℝ) := by
            refine setIntegral_mono_on ?_
              (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
              hI_meas fun y _ => ?_
            · refine Integrable.mono' (g := fun _ => (1 : ℝ))
                (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
                ((hindA_meas.comp (measurable_const.prodMk measurable_id)).mul
                  (hindA_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
              filter_upwards with y
              simp only [indA, Real.norm_eq_abs]
              by_cases h1 : (p.1, y) ∈ A <;> by_cases h2 : (p.2, y) ∈ A <;> simp [h1, h2]
            · simp only [indA]
              by_cases h1 : (p.1, y) ∈ A <;> by_cases h2 : (p.2, y) ∈ A <;> simp [h1, h2]
        _ = 1 := by simp [hI_vol_real]
  have hg_int_on : IntegrableOn g (I ×ˢ I) := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ))
      (integrableOn_const (by rw [hII_vol]; exact ENNReal.one_ne_top))
      hg_smeas.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bdd p).1]; exact (hg_bdd p).2)
  -- Step 4: Remove the diagonal strip `D = {(x₁, x₂) ∈ I ×ˢ I | |x₁ - x₂| ≤ δ}` where `δ = α^2 / 4`.
  let δ : ℝ := α ^ 2 / 4
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : α ^ 2 < 1 / 16 := by nlinarith
    simp only [δ]
    linarith
  let D : Set (ℝ × ℝ) := {p ∈ I ×ˢ I | |p.1 - p.2| ≤ δ}
  let E : Set (ℝ × ℝ) := {p ∈ I ×ˢ I | δ < |p.1 - p.2|}
  have hD_sub : D ⊆ I ×ˢ I := fun _ hp => hp.1
  have hE_sub : E ⊆ I ×ˢ I := fun _ hp => hp.1
  have hD_meas : MeasurableSet D :=
    (hI_meas.prod hI_meas).inter
      (measurableSet_le ((measurable_fst.sub measurable_snd).abs) measurable_const)
  have hE_meas : MeasurableSet E :=
    (hI_meas.prod hI_meas).inter
      (measurableSet_lt measurable_const ((measurable_fst.sub measurable_snd).abs))
  have hDE_union : D ∪ E = I ×ˢ I := by
    ext p
    simp only [D, E, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt |p.1 - p.2| δ with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hDE_disj : Disjoint D E :=
    Set.disjoint_left.mpr fun p h1 h2 => not_lt_of_ge h1.2 h2.2
  have hD_int_le : ∫ p in D, g p ≤ α ^ 2 / 2 := by
    have h1 : ∫ p in D, g p ≤ ∫ p in I ×ˢ I, D.indicator (fun _ => (1 : ℝ)) p := by
      rw [setIntegral_indicator hD_meas, inter_eq_right.mpr hD_sub]
      refine setIntegral_mono_on (hg_int_on.mono_set hD_sub)
        (integrableOn_const (measure_mono hD_sub |>.trans_lt
          (by rw [hII_vol]; exact ENNReal.one_lt_top) |>.ne))
        hD_meas fun p _ => (hg_bdd p).2
    have h2 : ∫ p in I ×ˢ I, D.indicator (fun _ => (1 : ℝ)) p ≤ α ^ 2 / 2 := by
      have hindD_int : Integrable (D.indicator (fun _ => (1 : ℝ)))
          ((volume.restrict I).prod (volume.restrict I)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (integrableOn_const (by rw [hII_vol]; exact ENNReal.one_ne_top)).indicator hD_meas
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hindD_int]
      calc ∫ x₁ in I, ∫ x₂ in I, D.indicator (fun _ => (1 : ℝ)) (x₁, x₂)
          ≤ ∫ _ in I, (2 * δ) := by
            refine setIntegral_mono_on hindD_int.integral_prod_left
              (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
              hI_meas fun x₁ _ => ?_
            have hslice : ∫ x₂ in I, D.indicator (fun _ => (1 : ℝ)) (x₁, x₂)
                ≤ ∫ _ in Icc (x₁ - δ) (x₁ + δ), (1 : ℝ) := by
              have hsub : {x₂ | (x₁, x₂) ∈ D} ⊆ Icc (x₁ - δ) (x₁ + δ) := by
                intro x₂ hx₂
                have hle := abs_sub_le_iff.mp hx₂.2
                exact ⟨by linarith, by linarith⟩
              have hms : MeasurableSet {x₂ | (x₁, x₂) ∈ D} :=
                hD_meas.preimage (measurable_const.prodMk measurable_id)
              have heq : (fun x₂ => D.indicator (fun _ => (1 : ℝ)) (x₁, x₂)) =
                  ({x₂ | (x₁, x₂) ∈ D}).indicator (fun _ => (1 : ℝ)) := by
                ext x₂; simp [Set.indicator]
              rw [heq, setIntegral_indicator hms]
              refine setIntegral_mono_set
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                (ae_of_all _ fun _ => zero_le_one)
                (ae_of_all _ fun x₂ hx₂ => hsub hx₂.2)
            have hvol : ∫ _ in Icc (x₁ - δ) (x₁ + δ), (1 : ℝ) = 2 * δ := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith)]
              ring
            linarith
        _ = 2 * δ := by simp [hI_vol_real]
        _ = α ^ 2 / 2 := by simp [δ]; ring
    linarith
  have hE_int_ge : α ^ 2 / 2 ≤ ∫ p in E, g p := by
    have hsplit : ∫ p in I ×ˢ I, g p = (∫ p in D, g p) + ∫ p in E, g p := by
      rw [← hDE_union, setIntegral_union hDE_disj hE_meas
        (hg_int_on.mono_set hD_sub) (hg_int_on.mono_set hE_sub)]
    linarith
  -- Step 5: Show there exists `(x₁, x₂) ∈ E` with `|x₁ - x₂| * g (x₁, x₂) > M`,
  -- where `M = (1 / 16) * α ^ 2 * (Real.log (1 / α))⁻¹`.
  have hlog_gt : Real.log 4 < Real.log (1 / α) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hα0]; linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (1 / α) := hlog4_pos.trans hlog_gt
  let M : ℝ := (1 / 16) * α ^ 2 * (Real.log (1 / α))⁻¹
  have hM_pos : 0 < M := by positivity
  have hex_E : ∃ p ∈ E, M < |p.1 - p.2| * g p := by
    by_contra hcontra
    push Not at hcontra
    have hbound_E : ∫ p in E, g p ≤ M * ∫ p in E, |p.1 - p.2|⁻¹ := by
      rw [← integral_const_mul]
      have hinv_int : IntegrableOn (fun p : ℝ × ℝ => |p.1 - p.2|⁻¹) E := by
        refine Integrable.mono' (g := fun _ => δ⁻¹)
          (integrableOn_const (measure_mono hE_sub |>.trans_lt
            (by rw [hII_vol]; exact ENNReal.one_lt_top) |>.ne))
          ((measurable_fst.sub measurable_snd).abs.inv).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hE_meas] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg (p.1 - p.2)))]
        exact inv_anti₀ hδ0 hp.2.le
      refine setIntegral_mono_on (hg_int_on.mono_set hE_sub)
        (hinv_int.const_mul M) hE_meas fun p hp => ?_
      have habs_pos : 0 < |p.1 - p.2| := hδ0.trans hp.2
      have hle := hcontra p hp
      rw [← div_eq_mul_inv, le_div_iff₀ habs_pos, mul_comm]
      exact hle
    have hinv_le : ∫ p in E, |p.1 - p.2|⁻¹ ≤ 2 * Real.log (1 / δ) := by
      have hind_eq : ∫ p in E, |p.1 - p.2|⁻¹ =
          ∫ p in I ×ˢ I, E.indicator (fun p : ℝ × ℝ => |p.1 - p.2|⁻¹) p := by
        rw [setIntegral_indicator hE_meas, inter_eq_right.mpr hE_sub]
      rw [hind_eq]
      have hinv_ind_int : Integrable (E.indicator (fun p : ℝ × ℝ => |p.1 - p.2|⁻¹))
          ((volume.restrict I).prod (volume.restrict I)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine Integrable.mono' (g := fun _ => δ⁻¹)
          (integrableOn_const (by rw [hII_vol]; exact ENNReal.one_ne_top))
          (((measurable_fst.sub measurable_snd).abs.inv).indicator hE_meas).aestronglyMeasurable ?_
        filter_upwards with p
        by_cases hp : p ∈ E
        · rw [Set.indicator_of_mem hp, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (abs_nonneg (p.1 - p.2)))]
          exact inv_anti₀ hδ0 hp.2.le
        · simp [Set.indicator_of_notMem hp, inv_nonneg.mpr hδ0.le]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hinv_ind_int]
      calc ∫ x₁ in I, ∫ x₂ in I, E.indicator (fun p : ℝ × ℝ => |p.1 - p.2|⁻¹) (x₁, x₂)
          ≤ ∫ _ in I, (2 * Real.log (1 / δ)) := by
            refine setIntegral_mono_on hinv_ind_int.integral_prod_left
              (integrableOn_const (by rw [hI_vol]; exact ENNReal.one_ne_top))
              hI_meas fun x₁ hx₁ => ?_
            have hslice : ∫ x₂ in I, E.indicator (fun p : ℝ × ℝ => |p.1 - p.2|⁻¹) (x₁, x₂)
                = ∫ x₂ in {t ∈ Icc (0 : ℝ) 1 | δ < |x₁ - t|}, |x₁ - x₂|⁻¹ := by
              have hms : MeasurableSet {t : ℝ | δ < |x₁ - t|} :=
                measurableSet_lt measurable_const ((measurable_const.sub measurable_id).abs)
              have heq : EqOn (fun x₂ => E.indicator (fun p : ℝ × ℝ => |p.1 - p.2|⁻¹) (x₁, x₂))
                  (({t : ℝ | δ < |x₁ - t|}).indicator (fun x₂ => |x₁ - x₂|⁻¹)) I := by
                intro x₂ hx₂
                by_cases hgt : δ < |x₁ - x₂|
                · have hmem : (x₁, x₂) ∈ E := ⟨⟨hx₁, hx₂⟩, hgt⟩
                  simp [hmem, hgt]
                · have hnmem : (x₁, x₂) ∉ E := fun h => hgt h.2
                  simp [hnmem, hgt]
              rw [setIntegral_congr_fun hI_meas heq, setIntegral_indicator hms]
              rfl
            rw [hslice]
            exact integral_inv_abs_sub_le hx₁ hδ0 hδ1
        _ = 2 * Real.log (1 / δ) := by simp [hI_vol_real]
    have hlogδ : Real.log (1 / δ) < 3 * Real.log (1 / α) := by
      have h1 : 1 / δ = 4 * (1 / α) ^ 2 := by
        simp only [δ]
        field_simp
      rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith
    have hcomb : ∫ p in E, g p < (3 / 8) * α ^ 2 := by
      calc ∫ p in E, g p
          ≤ M * (2 * Real.log (1 / δ)) := hbound_E.trans (mul_le_mul_of_nonneg_left hinv_le hM_pos.le)
        _ < M * (6 * Real.log (1 / α)) :=
            mul_lt_mul_of_pos_left (by linarith) hM_pos
        _ = (3 / 8) * α ^ 2 := by
            simp only [M]
            have hne : Real.log (1 / α) ≠ 0 := hlog_pos.ne'
            field_simp [hne]
            ring
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
    linarith
  -- Step 6: Extract `y₁, y₂` from the vertical fiber `S = {y ∈ I | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}`.
  obtain ⟨⟨x₁, x₂⟩, hpE, hMg⟩ := hex_E
  let S : Set ℝ := {y ∈ I | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}
  have hS_sub : S ⊆ Icc 0 1 := fun y hy => hy.1
  have hS_meas : MeasurableSet S :=
    hI_meas.inter ((hA_meas.preimage (measurable_const.prodMk measurable_id)).inter
      (hA_meas.preimage (measurable_const.prodMk measurable_id)))
  have hg_eq_vol : g (x₁, x₂) = (volume S).toReal := by
    have heq : EqOn (fun y => indA (x₁, y) * indA (x₂, y)) (S.indicator (fun _ => (1 : ℝ))) I := by
      intro y hy
      by_cases h1 : (x₁, y) ∈ A <;> by_cases h2 : (x₂, y) ∈ A <;>
        simp [indA, S, hy, h1, h2]
    change ∫ y in I, indA (x₁, y) * indA (x₂, y) = (volume S).toReal
    rw [setIntegral_congr_fun hI_meas heq, setIntegral_indicator hS_meas,
      inter_eq_right.mpr hS_sub, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hS_pos : 0 < (volume S).toReal := by
    rw [← hg_eq_vol]
    have habs_pos : 0 < |x₁ - x₂| := hδ0.trans hpE.2
    by_contra hle
    push Not at hle
    have : |x₁ - x₂| * g (x₁, x₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos habs_pos.le hle
    linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hdist⟩ := exists_two_mem_dist_ge_half_measure hS_sub hS_pos
  refine ⟨x₁, x₂, y₁, y₂, ?_, ?_⟩
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hy₁.2.1
    · exact hy₁.2.2
    · exact hy₂.2.2
    · exact hy₂.2.1
  · have h1 : (1 / 32) * α ^ 2 * (Real.log (1 / α))⁻¹ = M / 2 := by
      simp only [M]; ring
    rw [h1]
    have h2 : M / 2 < |x₁ - x₂| * (g (x₁, x₂) / 2) := by linarith
    have h3 : |x₁ - x₂| * (g (x₁, x₂) / 2) ≤ |x₁ - x₂| * |y₁ - y₂| := by
      rw [hg_eq_vol]
      exact mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    linarith

end Green85

#print axioms Green85.green_85_loose
