# Fuglede's Conjecture in Dimension $n \ge 3$ (`Fuglede.FugledeConjecture.variants.dim_3_or_higher`)

## Target
- **File:** `FormalConjectures/Wikipedia/Fuglede.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Theorem:** `Fuglede.FugledeConjecture.variants.dim_3_or_higher` (`#L70-L73`, `@[category research solved, AMS 42 46 47]`) — **100% unlinked, 0 conflicting open PRs** (open PR `#8867` only touches `FugledeConjecture.variants.dim_2`).
- **Statement (verbatim):**
  ```lean
  theorem FugledeConjecture.variants.dim_3_or_higher (n : ℕ) (hn : 3 ≤ n) :
      ¬ FugledeConjectureFor n
  ```

## Upstream Proof
- **Repository:** `google-deepmind/formal-papers-2026` (SHA `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`)
- **Paper:** `arxiv/2607.15632` — Tao Zhang, *Both directions of Fuglede's conjecture fail in dimension two* (arXiv:2607.15632v1)
- **Key Upstream Theorems:**
  - `Papers/arxiv_2607_15632/MainTheorems.lean#L239-L272`: `isBounded_planarSpectralPlus97`, `isSpectralSet_planarSpectralPlus97`, `not_isTranslationalTile_planarSpectralPlus97` ($\Omega_+^{(97)} = A_+[97] + [0, 1)^2 \subset \mathbb{R}^2$ is bounded, spectral, and not a translational tile).
  - `PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrality`: `IsSpectralSet.prodEuclideanSet`, `isBounded_prodEuclideanSet_iff`, `measurePreserving_prodEuclideanEquiv`.
  - `PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede`: `isSpectralSet_unitCube`, `isTranslationalTile_iff_exists_ae_unique`.
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`.

## Bridge Composition
```
Write n = 2 + k (k = n - 2) and set Ω_euc := prodEuclideanSet planarSpectralPlus97 (unitCubeIcc k)
and Ω := (MeasurableEquiv.toLp 2 (Fin (2 + k) → ℝ))⁻¹(Ω_euc):
  ├─ Bounded, measurable, positive volume: from planarSpectralPlus97 × [0,1]^k + volume_preserving_symm_measurableEquiv_toLp
  ├─ Spectral (isSpectral Ω):
  │    IsSpectralSet.prodEuclideanSet + isSpectralSet_unitCube k ──▶ IsSpectralSet Ω_euc
  │    ──▶ isSpectral_preimage_toLp (unitary transport U = Lp.compMeasurePreservingₗᵢ + inner_compMeasurePreserving
  │        + image_closure_subset_closure_image ──▶ Fuglede.isSpectral Ω)
  └─ Non-tiling (¬ tilesByTranslation Ω):
       Suppose T ⊆ ℝ^{2+k} is a countable translational tiling of Ω.
       Pull back along Φ = prodEuclideanEquiv 2 k ∘ e.symm; by Fubini (Measure.ae_ae_of_ae_prod + swap),
       pick a slice y₀ ∈ ℝ^k where coverage and pairwise a.e. disjointness hold for a.e. x ∈ ℝ².
       The projected slice T₀ = {t₁ | ∃ t ∈ T, (t₁, t₂) = P⁻¹(t) ∧ y₀ ∈ t₂ + [0,1]^k} satisfies
       ∀ᵐ x, ∃! t₁ ∈ T₀, x ∈ t₁ + planarSpectralPlus97 ──▶ IsTranslationalTile planarSpectralPlus97,
       contradicting not_isTranslationalTile_planarSpectralPlus97.
```

## Our Contribution
- Audited and built `google-deepmind/formal-papers-2026/arxiv/2607.15632` + `PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrality` cleanly under `leanprover/lean4:v4.36.0`.
- Wrote `Bridge_Fuglede_Dim3Plus.lean` reproducing `translateSet`, `exponentialCharacter`, `spectralPair`, `isSpectral`, `tilesByTranslation`, `FugledeConjectureFor`, and `FugledeConjecture.variants.dim_3_or_higher` verbatim from `FormalConjectures/Wikipedia/Fuglede.lean` + `FormalConjecturesForMathlib/Analysis/Fourier/SpectralSets.lean`.
- Proved both the `EuclideanSpace ℝ (Fin d)` ↔ `(Fin d → ℝ)` unitary spectral-pair transfer (`isSpectral_preimage_toLp`) and the Fubini slice non-tiling descent (`not_tilesByTranslation_prod`), lifting the 2D spectral non-tile $\Omega_+^{(97)}$ to a bounded spectral non-tile $\Omega_+^{(97)} \times [0, 1]^{n-2} \subset \mathbb{R}^n$ for every $n \ge 3$.

## Kernel Verification
- Command: `lake env lean Bridge_Fuglede_Dim3Plus.lean` (exit code 0, zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Fuglede.FugledeConjecture.variants.dim_3_or_higher' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
