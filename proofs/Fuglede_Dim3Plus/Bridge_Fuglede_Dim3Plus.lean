import Papers.arxiv_2607_15632.MainTheorems
import PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrality

open Real Set Complex MeasureTheory
open scoped InnerProductSpace Pointwise

/-- The translate of a set `Ω` by a vector `t`.-/
def translateSet {d : ℕ} (Ω : Set (Fin d → ℝ)) (t : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {x | x - t ∈ Ω}

/-- The exponential character `x ↦ exp(2π i ⟪ξ, x⟫)`. -/
noncomputable def exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (∑ i, ξ i * x i))

/-- The exponential character is continuous. -/
theorem continuous_exponentialCharacter {d : ℕ} (ξ : Fin d → ℝ) :
    Continuous (exponentialCharacter ξ) := by
  unfold exponentialCharacter
  continuity

/-- The exponential character has norm one. -/
theorem norm_exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) :
    ‖exponentialCharacter ξ x‖ = 1 := by
  unfold exponentialCharacter
  have h_simp :
      2 * π * Complex.I * (∑ i, ξ i * x i) =
        Complex.I * ((2 * π * ∑ i, ξ i * x i) : ℝ) := by
    simp
    ring
  rw [h_simp, Complex.norm_exp_I_mul_ofReal]

/-- On a finite-measure set, every exponential character belongs to `L^2`. -/
theorem exponentialCharacter_memLp {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_finite : volume Ω ≠ ⊤) (ξ : Fin d → ℝ) :
    MemLp (exponentialCharacter ξ) 2 (volume.restrict Ω) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm
    (continuous_exponentialCharacter ξ).aestronglyMeasurable]
  simp_rw [norm_exponentialCharacter]
  change IntegrableOn (fun _ ↦ (1 : ℝ) ^ 2) Ω volume
  simpa using
    (MeasureTheory.integrableOn_const (μ := volume) (s := Ω) (C := (1 : ℝ)) hΩ_finite)

/--
(Ω, Λ) is called a spectral pair if Ω is a (Lebesgue) measurable set of positive finite
measure and Λ is a spectrum for Ω, i.e. a set Λ of frequencies such that the associated
exponential characters form an orthogonal basis of L^2(Ω).
-/
def spectralPair {d : ℕ} (Ω Λ : Set (Fin d → ℝ)) : Prop :=
  NullMeasurableSet Ω volume ∧ 0 < volume Ω ∧
  ∃ hΩ_finite : volume Ω ≠ ⊤,
    let e : (Fin d → ℝ) → MeasureTheory.Lp ℂ 2 (volume.restrict Ω) := fun ξ ↦
      MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_finite ξ)
    (∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → ⟪e ξ₁, e ξ₂⟫_ℂ = 0) ∧
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) ↦ e ξ.1)) = ⊤

/-- A set is spectral if it belongs to a spectral pair. -/
def isSpectral {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ Λ : Set (Fin d → ℝ), spectralPair Ω Λ

/--
A set Ω tiles ℝ^d by translation if there exists a set T of translation vectors
such that the translates of Ω by T cover ℝ^d without overlap.
-/
def tilesByTranslation {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ T : Set (Fin d → ℝ), T.Countable ∧
    volume (Set.univ \ (⋃ t ∈ T, translateSet Ω t)) = 0 ∧
    (∀ {t₁ t₂ : Fin d → ℝ}, t₁ ∈ T → t₂ ∈ T → t₁ ≠ t₂ →
      volume (translateSet Ω t₁ ∩ translateSet Ω t₂) = 0)

namespace Fuglede

/--
**Fuglede's conjecture** in dimension `n`: A bounded subset of ℝ^n with positive Lebesgue measure
is spectral iff it tiles ℝ^n by translation.
-/
def FugledeConjectureFor (n : ℕ) : Prop :=
  ∀ Ω : Set (Fin n → ℝ),
    Bornology.IsBounded Ω → MeasurableSet Ω → 0 < volume Ω →
      (isSpectral Ω ↔ tilesByTranslation Ω)

private lemma posExpChar_eq_exponentialCharacter {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) :
    MeasureTheory.posExpChar ξ (WithLp.toLp 2 x) =
      exponentialCharacter (WithLp.ofLp ξ) x := by
  rw [MeasureTheory.posExpChar_eq_exp, exponentialCharacter]
  congr 1
  have hinn : (⟪ξ, WithLp.toLp 2 x⟫_ℝ : ℂ) = ∑ i : Fin d, ((WithLp.ofLp ξ i : ℂ) * (x i : ℂ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hinn]
  push_cast
  rfl

private lemma inner_compMeasurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α ≃ᵐ β} (hf : MeasurePreserving f μ ν)
    (x y : Lp ℂ 2 ν) :
    ⟪Lp.compMeasurePreserving f hf x, Lp.compMeasurePreserving f hf y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 := Lp.coeFn_compMeasurePreserving x hf
  have h2 := Lp.coeFn_compMeasurePreserving y hf
  have hae : (fun a ↦ ⟪(Lp.compMeasurePreserving f hf x : α → ℂ) a,
      (Lp.compMeasurePreserving f hf y : α → ℂ) a⟫_ℂ) =ᵐ[μ]
      fun a ↦ ⟪(x : β → ℂ) (f a), (y : β → ℂ) (f a)⟫_ℂ := by
    filter_upwards [h1, h2] with a ha1 ha2
    rw [ha1, ha2]; rfl
  rw [integral_congr_ae hae]
  exact hf.integral_comp f.measurableEmbedding fun b ↦ ⟪(x : β → ℂ) b, (y : β → ℂ) b⟫_ℂ

private lemma isSpectral_preimage_toLp {d : ℕ} {Ω_euc : Set (EuclideanSpace ℝ (Fin d))}
    (hspec : MeasureTheory.IsSpectralSet Ω_euc) :
    isSpectral ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' Ω_euc) := by
  obtain ⟨Λ_euc, hΛ⟩ := MeasureTheory.exists_hasLebesgueSpectrum_iff_isSpectralSet.mpr hspec
  obtain ⟨hmeas_euc, hpos_euc, hfin_euc, hpair, hdense⟩ :=
    MeasureTheory.hasLebesgueSpectrum_iff_orthogonal.mp hΛ
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let Ω : Set (Fin d → ℝ) := e ⁻¹' Ω_euc
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmp : MeasurePreserving e volume volume := hmp_symm.symm
  have hvol : volume Ω = volume Ω_euc := hmp.measure_preimage hmeas_euc.nullMeasurableSet
  have hmeas : MeasurableSet Ω := hmeas_euc.preimage e.measurable
  have hpos : 0 < volume Ω := hvol ▸ hpos_euc
  have hfin : volume Ω ≠ ⊤ := hvol ▸ hfin_euc.ne
  have hmp_res : MeasurePreserving e (volume.restrict Ω) (volume.restrict Ω_euc) :=
    hmp.restrict_preimage hmeas_euc
  have hmp_symm_res : MeasurePreserving e.symm (volume.restrict Ω_euc) (volume.restrict Ω) := by
    have hpre : e.symm ⁻¹' Ω = Ω_euc := by
      ext y; simp [Ω]
    simpa [hpre] using hmp_symm.restrict_preimage hmeas
  let U : Lp ℂ 2 (volume.restrict Ω_euc) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    Lp.compMeasurePreservingₗᵢ ℂ e hmp_res
  let Uinv : Lp ℂ 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω_euc) :=
    Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp_symm_res
  have hU_surj : Function.Surjective U := by
    intro g
    refine ⟨Uinv g, ?_⟩
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (Uinv g) hmp_res
    have h2 := hmp_res.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hmp_symm_res)
    filter_upwards [h1, h2] with x hx1 hx2
    change ((Lp.compMeasurePreserving (⇑e) hmp_res (Uinv g) : Lp ℂ 2 _) : (Fin d → ℝ) → ℂ) x =
      (g : (Fin d → ℝ) → ℂ) x
    rw [hx1]
    change ((Lp.compMeasurePreserving (⇑e.symm) hmp_symm_res g : Lp ℂ 2 _) : _) (e x) = _
    simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hx2
  have hU_char : ∀ ξ : EuclideanSpace ℝ (Fin d),
      U (MeasureTheory.posExpCharLp Ω_euc ξ) =
        MemLp.toLp (exponentialCharacter (WithLp.ofLp ξ))
          (exponentialCharacter_memLp hfin (WithLp.ofLp ξ)) := fun ξ ↦ by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (MeasureTheory.posExpCharLp Ω_euc ξ) hmp_res
    have h2 := hmp_res.quasiMeasurePreserving.ae_eq_comp
      (MeasureTheory.posExpCharLp_ae_eq hfin_euc ξ)
    have h3 := MemLp.coeFn_toLp (exponentialCharacter_memLp hfin (WithLp.ofLp ξ))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    change ((Lp.compMeasurePreserving (⇑e) hmp_res
        (MeasureTheory.posExpCharLp Ω_euc ξ) : Lp ℂ 2 _) : (Fin d → ℝ) → ℂ) x = _
    rw [hx1, hx3]
    have hx2' : ((MeasureTheory.posExpCharLp Ω_euc ξ : EuclideanSpace ℝ (Fin d) → ℂ) ∘ ⇑e) x =
        MeasureTheory.posExpChar ξ (e x) := hx2
    exact hx2'.trans (posExpChar_eq_exponentialCharacter ξ x)
  have horth : ∀ ξ₁ ∈ WithLp.ofLp '' Λ_euc, ∀ ξ₂ ∈ WithLp.ofLp '' Λ_euc, ξ₁ ≠ ξ₂ →
      ⟪MemLp.toLp (exponentialCharacter ξ₁) (exponentialCharacter_memLp hfin ξ₁),
        MemLp.toLp (exponentialCharacter ξ₂) (exponentialCharacter_memLp hfin ξ₂)⟫_ℂ = 0 := by
    rintro _ ⟨ξ₁, hξ₁, rfl⟩ _ ⟨ξ₂, hξ₂, rfl⟩ hne
    have hne' : (⟨ξ₁, hξ₁⟩ : Λ_euc) ≠ ⟨ξ₂, hξ₂⟩ := fun h ↦
      hne (congrArg (fun z : Λ_euc ↦ WithLp.ofLp z.1) h)
    have hp0 : ⟪MeasureTheory.posExpCharLp Ω_euc ξ₁, MeasureTheory.posExpCharLp Ω_euc ξ₂⟫_ℂ = 0 :=
      @hpair ⟨ξ₁, hξ₁⟩ ⟨ξ₂, hξ₂⟩ hne'
    rw [← hU_char ξ₁, ← hU_char ξ₂]
    exact (inner_compMeasurePreserving hmp_res _ _).trans hp0
  have hdense' : Submodule.topologicalClosure
      (Submodule.span ℂ (Set.range fun ξ : (WithLp.ofLp '' Λ_euc : Set (Fin d → ℝ)) ↦
        MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hfin ξ.1))) = ⊤ := by
    have himg_span :
        (Submodule.span ℂ (Set.range fun l : Λ_euc ↦ MeasureTheory.posExpCharLp Ω_euc l.1)).map
          U.toLinearMap =
        Submodule.span ℂ (Set.range fun ξ : (WithLp.ofLp '' Λ_euc : Set (Fin d → ℝ)) ↦
          MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hfin ξ.1)) := by
      rw [Submodule.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨⟨ξ, hξ⟩, rfl⟩, rfl⟩
        exact ⟨⟨WithLp.ofLp ξ, ⟨ξ, hξ, rfl⟩⟩, (hU_char ξ).symm⟩
      · rintro ⟨⟨_, ⟨ξ, hξ, rfl⟩⟩, rfl⟩
        exact ⟨MeasureTheory.posExpCharLp Ω_euc ξ, ⟨⟨ξ, hξ⟩, rfl⟩, hU_char ξ⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨f, rfl⟩ := hU_surj g
    have hf : f ∈ closure ((Submodule.span ℂ
        (Set.range fun l : Λ_euc ↦ MeasureTheory.posExpCharLp Ω_euc l.1) : Submodule ℂ _) :
        Set (Lp ℂ 2 (volume.restrict Ω_euc))) := by
      change f ∈ (Submodule.span ℂ
        (Set.range fun l : Λ_euc ↦ MeasureTheory.posExpCharLp Ω_euc l.1)).topologicalClosure
      rw [hdense]; trivial
    change U f ∈ closure ((Submodule.span ℂ
      (Set.range fun ξ : (WithLp.ofLp '' Λ_euc : Set (Fin d → ℝ)) ↦
        MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hfin ξ.1)) :
      Submodule ℂ _) : Set (Lp ℂ 2 (volume.restrict Ω)))
    have hsub : (U '' ((Submodule.span ℂ
        (Set.range fun l : Λ_euc ↦ MeasureTheory.posExpCharLp Ω_euc l.1) : Submodule ℂ _) :
        Set (Lp ℂ 2 (volume.restrict Ω_euc)))) =
        ((Submodule.span ℂ
          (Set.range fun ξ : (WithLp.ofLp '' Λ_euc : Set (Fin d → ℝ)) ↦
            MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hfin ξ.1)) :
          Submodule ℂ _) : Set (Lp ℂ 2 (volume.restrict Ω))) := by
      rw [← himg_span]; rfl
    rw [← hsub]
    exact image_closure_subset_closure_image U.continuous ⟨f, hf, rfl⟩
  exact ⟨WithLp.ofLp '' Λ_euc, hmeas.nullMeasurableSet, hpos, hfin, horth, hdense'⟩

private lemma not_tilesByTranslation_prod (k : ℕ) :
    ¬ tilesByTranslation
        ((MeasurableEquiv.toLp 2 (Fin (2 + k) → ℝ)) ⁻¹'
          MeasureTheory.prodEuclideanSet Papers.arxiv_2607_15632.planarSpectralPlus97
            (MeasureTheory.unitCubeIcc k)) := by
  let e := MeasurableEquiv.toLp 2 (Fin (2 + k) → ℝ)
  let P := MeasureTheory.prodEuclideanEquiv 2 k
  let Ω₂ := Papers.arxiv_2607_15632.planarSpectralPlus97
  let Q := MeasureTheory.unitCubeIcc k
  let Ω_euc := MeasureTheory.prodEuclideanSet Ω₂ Q
  let Ω : Set (Fin (2 + k) → ℝ) := e ⁻¹' Ω_euc
  rintro ⟨T, hT_cnt, hcov, hdisj⟩
  let Φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin k) ≃ᵐ (Fin (2 + k) → ℝ) :=
    P.toHomeomorph.toMeasurableEquiv.trans e.symm
  have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2 + k))).comp
      (MeasureTheory.measurePreserving_prodEuclideanEquiv 2 k)
  have hmem_Φ : ∀ (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin k))
      (t : Fin (2 + k) → ℝ),
      Φ p ∈ translateSet Ω t ↔
        p.1 ∈ (P.symm (e t)).1 +ᵥ Ω₂ ∧ p.2 ∈ (P.symm (e t)).2 +ᵥ Q := fun p t ↦ by
    have hsub : e (Φ p - t) = P (p.1 - (P.symm (e t)).1, p.2 - (P.symm (e t)).2) := by
      have h1 : e (Φ p - t) = e (Φ p) - e t := rfl
      have h2 : e (Φ p) = P p := by simp [Φ]
      rw [h1, h2]
      conv_lhs => rw [← P.apply_symm_apply (e t)]
      rw [← P.map_sub]
      rfl
    change Φ p - t ∈ Ω ↔ _
    change e (Φ p - t) ∈ Ω_euc ↔ _
    rw [hsub, MeasureTheory.prodEuclideanSet_mem_iff]
    simp only [P, ContinuousLinearEquiv.symm_apply_apply, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_add_eq_sub]
  have hcov_ae : ∀ᵐ p ∂(volume.prod volume), ∃ t ∈ T, Φ p ∈ translateSet Ω t := by
    have hnull : (volume.prod volume) (Φ ⁻¹' (Set.univ \ ⋃ t ∈ T, translateSet Ω t)) = 0 := by
      rw [hmp_Φ.measure_preimage_emb Φ.measurableEmbedding, hcov]
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hnull
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion]
    rintro ⟨t, ht, hxt⟩
    exact hp ⟨t, ht, hxt⟩
  have hdisj_ae : ∀ᵐ p ∂(volume.prod volume),
      ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
        ¬ (Φ p ∈ translateSet Ω t₁ ∧ Φ p ∈ translateSet Ω t₂) := by
    rw [ae_ball_iff hT_cnt]
    intro t₁ ht₁
    rw [ae_ball_iff hT_cnt]
    intro t₂ ht₂
    by_cases hne : t₁ = t₂
    · exact ae_of_all _ fun _ h ↦ absurd hne h
    · have hnull : (volume.prod volume) (Φ ⁻¹' (translateSet Ω t₁ ∩ translateSet Ω t₂)) = 0 := by
        rw [hmp_Φ.measure_preimage_emb Φ.measurableEmbedding, hdisj ht₁ ht₂ hne]
      rw [ae_iff]
      refine measure_mono_null (fun p hp ↦ ?_) hnull
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      push Not at hp
      exact hp.2
  have hboth_swap : ∀ᵐ q ∂(volume.prod volume :
      Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 2))),
      (∃ t ∈ T, Φ q.swap ∈ translateSet Ω t) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
        ¬ (Φ q.swap ∈ translateSet Ω t₁ ∧ Φ q.swap ∈ translateSet Ω t₂)) := by
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hcov_ae.and hdisj_ae)
  have hae_y : ∀ᵐ y : EuclideanSpace ℝ (Fin k) ∂volume,
      ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
        (∃ t ∈ T, Φ (x, y) ∈ translateSet Ω t) ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
          ¬ (Φ (x, y) ∈ translateSet Ω t₁ ∧ Φ (x, y) ∈ translateSet Ω t₂)) := by
    simpa [Prod.swap] using Measure.ae_ae_of_ae_prod hboth_swap
  obtain ⟨y₀, hy₀⟩ := hae_y.exists
  let T₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u | ∃ t ∈ T, (P.symm (e t)).1 = u ∧ y₀ ∈ (P.symm (e t)).2 +ᵥ Q}
  have htile : MeasureTheory.IsTranslationalTile Ω₂ := by
    rw [MeasureTheory.isTranslationalTile_iff_exists_ae_unique]
    refine ⟨Papers.arxiv_2607_15632.isSpectralSet_planarSpectralPlus97.measurableSet,
      Papers.arxiv_2607_15632.isSpectralSet_planarSpectralPlus97.volume_pos,
      Papers.arxiv_2607_15632.isSpectralSet_planarSpectralPlus97.volume_lt_top, T₀, ?_⟩
    filter_upwards [hy₀] with x ⟨⟨t, ht, hxt⟩, huniq⟩
    have hxt' := (hmem_Φ (x, y₀) t).mp hxt
    refine ⟨(P.symm (e t)).1, ⟨⟨t, ht, rfl, hxt'.2⟩, hxt'.1⟩, ?_⟩
    rintro u ⟨⟨t', ht', rfl, hy'⟩, hxu⟩
    have hxt'' : Φ (x, y₀) ∈ translateSet Ω t' := (hmem_Φ (x, y₀) t').mpr ⟨hxu, hy'⟩
    by_contra hne_u
    have hne_t : t' ≠ t := fun h ↦ hne_u (by rw [h])
    exact huniq t' ht' t ht hne_t ⟨hxt'', hxt⟩
  exact Papers.arxiv_2607_15632.not_isTranslationalTile_planarSpectralPlus97 htile

/--
**Fuglede's conjecture** fails in every dimension $n \geq 3$: for each such $n$ there is a bounded
subset of $\mathbb{R}^n$ with positive Lebesgue measure that is spectral but does not tile
$\mathbb{R}^n$ by translation, or that tiles $\mathbb{R}^n$ by translation but is not spectral.
(Note that counterexamples in lower dimensions would also disprove the conjecture in higher
dimensions.)
-/
theorem FugledeConjecture.variants.dim_3_or_higher (n : ℕ) (hn : 3 ≤ n) :
    ¬ FugledeConjectureFor n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  intro hFug
  let e := MeasurableEquiv.toLp 2 (Fin (2 + k) → ℝ)
  let Ω_euc := MeasureTheory.prodEuclideanSet Papers.arxiv_2607_15632.planarSpectralPlus97
    (MeasureTheory.unitCubeIcc k)
  let Ω : Set (Fin (2 + k) → ℝ) := e ⁻¹' Ω_euc
  have hspec_euc : MeasureTheory.IsSpectralSet Ω_euc :=
    Papers.arxiv_2607_15632.isSpectralSet_planarSpectralPlus97.prodEuclideanSet
      (MeasureTheory.isSpectralSet_unitCube k)
  have hbdd_cube : Bornology.IsBounded (MeasureTheory.unitCubeIcc k) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt k, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (k : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖x i‖ ^ 2
        _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi := MeasureTheory.mem_unitCubeIcc_iff.mp hx i
            rw [Real.norm_of_nonneg hi.1]
            nlinarith [hi.1, hi.2]
        _ = (k : ℝ) := by simp
    exact Real.le_sqrt_of_sq_le hsq
  have hbdd_euc : Bornology.IsBounded Ω_euc :=
    MeasureTheory.isBounded_prodEuclideanSet_iff.mpr
      (Or.inr (Or.inr ⟨Papers.arxiv_2607_15632.isBounded_planarSpectralPlus97, hbdd_cube⟩))
  have hbdd : Bornology.IsBounded Ω := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd_euc
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R 0, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxe : ‖WithLp.toLp 2 x‖ ≤ R := by
      have hx' : e x ∈ Metric.closedBall 0 R := hR hx
      simpa [e, Metric.mem_closedBall, dist_zero_right] using hx'
    refine (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr fun i ↦ ?_
    exact (PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans (hxe.trans (le_max_left R 0))
  have hmeas : MeasurableSet Ω := hspec_euc.measurableSet.preimage e.measurable
  have hvol : 0 < volume Ω := by
    have hmp : MeasurePreserving e volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2 + k))).symm
    rw [hmp.measure_preimage hspec_euc.measurableSet.nullMeasurableSet]
    exact hspec_euc.volume_pos
  have hspec : isSpectral Ω := isSpectral_preimage_toLp hspec_euc
  exact not_tilesByTranslation_prod k ((hFug Ω hbdd hmeas hvol).mp hspec)

end Fuglede

#print axioms Fuglede.FugledeConjecture.variants.dim_3_or_higher
