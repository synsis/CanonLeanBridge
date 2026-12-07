# BrennanConjecture (`FormalConjectures/Wikipedia/Brennanconjecture.lean`) — Bounded & Full Brennan Conjecture Closure

## Status
- **Kernel-Verified**: YES (`lake env lean -j 1 Bridge_BrennanConjecture.lean` -> exit code `0`, zero warnings, zero errors)
- **Toolchain**: `leanprover/lean4:v4.34.1` + Mathlib `d13f23b7`
- **Staged Files**: `Bridge_BrennanConjecture.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SUMMARY.md`

## Target & Upstream Links
- **FormalConjectures Target File**:
  `/public_fast_storage/yaolin/datasets/formal_math/formal-conjectures/FormalConjectures/Wikipedia/Brennanconjecture.lean`
  - **`BrennanConjecture.brennan_universalSpectrumBounded`** (`@[category research open, AMS 30]` — **UNLINKED `research open`**):
    `universalSpectrumBounded (-2) = 1`
  - `BrennanConjecture.brennan_universalSpectrum` (`@[category research solved, AMS 30]`):
    `universalSpectrum (-2) = 1`
  - `BrennanConjecture.brennan_spectra_eq` (`@[category API, AMS 30]`):
    `universalSpectrum (-2) = universalSpectrumBounded (-2)`
  - `BrennanConjecture.brennan` (`@[category API, AMS 30]`):
    `universalSpectrum (-2) = 1 ∧ universalSpectrumBounded (-2) = 1`
- **Upstream Proof Slice**:
  `/public_fast_storage/yaolin/datasets/formal_math/openai-math/lean/OAI/Analysis/IntegralMeans/Spectrum.lean`
  (minimal transitive slice: 32 modules, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`; built cleanly via `lake build OAI.Analysis.IntegralMeans.Spectrum`, 8955/8955 jobs)

## Composition Diagram
```
OAI.Brennan.uniform_inverse_square_bound (∀ ε > 0, ∃ C > 0, ∀ f ∈ Schlicht, integralMean f (-2) r ≤ C (1-r)^(-1-ε))
  │
  ├── [Representation bridge: Analytically normalized f ∈ S (FC) ↦ Schlicht f (OAI),
  │    Ioc (-π) π integral = 2π · integralMean, |log(1-r)| = log(1/(1-r)),
  │    ℝ-valued limsup upper bound without junk-value dependence]
  ▼
integralMeansSpectrum f (-2) ≤ 1   (for ALL f : IsUnivalentNormalized f)
  │
  │     ┌── [Original bounded univalent witness: cardioid map f₀(z) = z + z²/2]
  │     │   • IsUnivalentNormalized cardioidMap (polynomial, injective on 𝔻, f₀(0)=0, f₀'(0)=1)
  │     │   • Bornology.IsBounded (cardioidMap '' unitDisk) (contained in closedBall 0 2)
  │     │   • Explicit arc lower bound on |θ| ≤ 1 - r: |1 - r e^(iθ)| ≤ 2(1 - r)
  │     │     ⇒ ∫_{-π}^{π} |f₀'(r e^(iθ))|^(-2) dθ ≥ 1 / (2(1 - r))
  │     │     ⇒ 1 ≤ integralMeansSpectrum cardioidMap (-2)
  │     ▼
  ├──► integralMeansSpectrum cardioidMap (-2) = 1
  ▼
BrennanConjecture.brennan_universalSpectrumBounded : universalSpectrumBounded (-2) = 1
BrennanConjecture.brennan_universalSpectrum        : universalSpectrum (-2) = 1
BrennanConjecture.brennan_spectra_eq               : universalSpectrum (-2) = universalSpectrumBounded (-2)
BrennanConjecture.brennan                          : universalSpectrum (-2) = 1 ∧ universalSpectrumBounded (-2) = 1
```

## Our Mathematical Contribution
1. **Closing the unlinked `research open` bounded Brennan conjecture (`brennan_universalSpectrumBounded`)**:
   Upstream `OAI/Analysis/IntegralMeans/Spectrum.lean` established `spectrum (-2) = 1` using the **unbounded** Koebe function `k(z) = z / (1 - z)²` as its lower-bound witness, leaving the bounded universal spectrum `universalSpectrumBounded (-2) = 1` unproved and marked `research open` in `FormalConjectures`. We construct the explicit **bounded** univalent cardioid witness `cardioidMap z = z + z² / 2`, verify `IsUnivalentNormalized cardioidMap` and `Bornology.IsBounded (cardioidMap '' unitDisk)`, and prove `integralMeansSpectrum cardioidMap (-2) ≥ 1` via an elementary arc lower bound near `z = -1`.
2. **Bridging `EReal`-valued `DifferentiableOn` OAI definitions to `ℝ`-valued `AnalyticOn` FormalConjectures definitions**:
   `FormalConjectures` defines `integralMeansSpectrum` via `ℝ`-valued `Filter.limsup` over `Ioc (-π) π` with `|log(1 - r)|` and `AnalyticOn ℂ f unitDisk`, whereas `OAI` uses `EReal`-valued `Filter.limsup` over `-π..π` with `log(1/(1-r))` and `DifferentiableOn ℂ f disk`. Our bridge handles the `ConditionallyCompleteLinearOrder ℝ` boundedness conditions cleanly with zero `sorry`.

## Exact `#print axioms` Output
Command: `lake env lean -j 1 Bridge_BrennanConjecture.lean` (exit code `0`)
```text
'BrennanConjecture.brennan_universalSpectrumBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrennanConjecture.brennan_universalSpectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrennanConjecture.brennan_spectra_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrennanConjecture.brennan' depends on axioms: [propext, Classical.choice, Quot.sound]
```
