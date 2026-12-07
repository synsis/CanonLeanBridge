# BorsukConjecture (`FormalConjectures/Wikipedia/BorsukConjecture.lean`) — Universal Disproof for All Dimensions `n ≥ 9`

## Status
- **Kernel-Verified**: YES (`lake env lean -j 1 Bridge_BorsukConjecture.lean` -> exit code `0`, zero warnings, zero errors)
- **Toolchain**: `leanprover/lean4:v4.34.1` + Mathlib `d13f23b7`
- **Staged Files**: `Bridge_BorsukConjecture.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SUMMARY.md`

## Target & Upstream Links
- **FormalConjectures Target File**:
  `/public_fast_storage/yaolin/datasets/formal_math/formal-conjectures/FormalConjectures/Wikipedia/BorsukConjecture.lean`
  - **`Borsuk.borsuk_conjecture.not_of_nine_le`** (`@[category research solved, AMS 52]` — **UNLINKED!**):
    `(n : ℕ) (hn : 9 ≤ n) : ¬ BorsukConjecture n`
  - `Borsuk.borsuk_conjecture.not_nine` (`@[category research solved, AMS 52]`):
    `¬ BorsukConjecture 9`
  - `Borsuk.borsuk_conjecture` (`@[category research solved, AMS 52]`):
    `¬ ∀ n, 4 ≤ n → n ≤ 62 → BorsukConjecture n`
- **Upstream Proof Slice**:
  `/public_fast_storage/yaolin/datasets/formal_math/openai-math/lean/OAI/Geometry/Borsuk/Main.lean`
  (269 modules, 78,964 lines, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`; built cleanly via `lake build OAI.Geometry.Borsuk.Main`, 9192/9192 jobs)

## Composition Diagram
```
OAI.BorsukNine.main_theorem + coordinates9_diam + coordinates9_cover_pullback
  │  (compact set X₉ = coordinates9 '' projectorSet ⊆ ℝ⁹, diam X₉ = √2, no 10-part cover of diam < √2)
  │
  ├── [Original sphere-norm verification: coordinates9_projector_norm_sq]
  │   ∀ u ∈ S³ (‖u‖ = 1), ‖coordinates9 (projector u)‖² = 3/4 < 1 = (√2)² / 2
  ▼
baseNine : SphericalCounterexample 9   (R₀² = 3/4 < 1, diam = √2, ¬ HasBorsukCover 10 X₉)
  │
  ├── [Original spherical cone-lifting induction: step : SphericalCounterexample n → SphericalCounterexample (n + 1)]
  │   Set h = √(2 - R²), t = (1 - R²) / h,
  │   embed x = (x, -t) ∈ ℝⁿ⁺¹ (isometry), apex = (0, h - t) ∈ ℝⁿ⁺¹, S' = insert apex (embed '' S):
  │   • dist (embed x) apex = √(R² + h²) = √2  for ALL x ∈ S  ⇒  diam S' = √2
  │   • ‖embed x‖² = ‖apex‖² = R² + t² = 1 / (2 - R²) =: R'² < 1   (invariant preserved!)
  │   • Any (n + 2)-part cover of S' with ediam < √2 isolates apex in its own piece c i₀;
  │     pulling back the remaining n + 1 pieces via i₀.succAbove yields an (n + 1)-part Borsuk cover of S, ⊥!
  ▼
counterexampleFromNine : ∀ k : ℕ, SphericalCounterexample (9 + k)
  │
  ├──► Borsuk.borsuk_conjecture.not_of_nine_le : ∀ n ≥ 9, ¬ BorsukConjecture n
  ├──► Borsuk.borsuk_conjecture.not_nine       : ¬ BorsukConjecture 9
  └──► Borsuk.borsuk_conjecture                : ¬ ∀ n, 4 ≤ n → n ≤ 62 → BorsukConjecture n
```

## Our Mathematical Contribution
1. **Formalizing Corollary 7.1 of [OAI26] (`borsuk_conjecture.not_of_nine_le`, unlinked in FormalConjectures)**:
   Upstream `OAI/Geometry/Borsuk/Main.lean` only proves the 9-dimensional counterexample (`euclidean_nine_counterexample`), leaving the all-dimensions extension `∀ n ≥ 9, ¬ BorsukConjecture n` unproved and unlinked in `FormalConjectures`.
2. **Spherical cone-lifting induction**:
   We prove that every point of `X₉ = coordinates9 '' projectorSet` lies on the centered sphere of squared radius `R₀² = 3/4 < 1` (`coordinates9_projector_norm_sq`), and formalize a clean inductive lifting step `SphericalCounterexample n → SphericalCounterexample (n + 1)` via `Fin.snoc` and `Fin.succAbove` that maintains `diam = √2` and constant squared norm `R'² = 1 / (2 - R²) < 1` at every dimension `n ≥ 9`.
3. **Metric-to-EMetric diameter bridge**:
   Bridges `OAI`'s `Metric.diam < √2` formulation to `FormalConjectures`'s `Metric.ediam < ediam s` (`HasBorsukCover`) formulation via `Metric.isBounded_iff_ediam_ne_top`.

## Exact `#print axioms` Output
Command: `lake env lean -j 1 Bridge_BorsukConjecture.lean` (exit code `0`)
```text
'Borsuk.borsuk_conjecture.not_of_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Borsuk.borsuk_conjecture.not_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Borsuk.borsuk_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```
