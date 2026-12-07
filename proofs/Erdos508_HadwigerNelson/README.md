# Certified Proof: Hadwiger–Nelson Lower Bound ≥ 5 (`Erdos508.HadwigerNelsonAtLeastFive`)

## 1. Target Problem Proved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos508.HadwigerNelsonAtLeastFive` | `research solved, AMS 52` (unlinked `sorry`) | [`ErdosProblems/508.lean#L67-L69`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/508.lean#L67-L69) | `LeanHarvest.Erdos508HadwigerNelsonBridge.HadwigerNelsonAtLeastFive` |

Target definition reproduced byte-for-byte verbatim:
- `SimpleGraph.UnitDistancePlaneGraph` — [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph.lean#L32-L34`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph.lean#L32-L34)

*(Note: `HadwigerNelsonAtLeastSix : 6 ≤ χ(ℝ²)` is also proved as an intermediate theorem in the same bridge, from which `5 ≤ χ(ℝ²)` follows immediately by monotonicity.)*

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Geometry/PlaneColoring/Five.lean::no_proper_five_coloring
              (¬ ∃ c : ℂ → Fin 5, ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y)
  + [openai/math] OAI/Geometry/PlaneColoring/Coloring.lean::ProperColoring
  + [Mathlib]     SimpleGraph.chromaticNumber, SimpleGraph.le_chromaticNumber_iff_colorable,
                  SimpleGraph.Colorable.mono, PiLp.dist_eq_of_L2
  + [Ours]        complexToPlane + dist_complexToPlane  (isometry ℂ → EuclideanSpace ℝ (Fin 2))
  + [Ours]        not_colorable_five                    (¬ (UnitDistancePlaneGraph Set.univ).Colorable 5)
  + [Ours]        HadwigerNelsonAtLeastSix              (6 ≤ χ(ℝ²) via le_chromaticNumber_iff_colorable)
  + [Ours]        HadwigerNelsonAtLeastFive             (5 ≤ χ(ℝ²) by transitivity)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Erdos508.HadwigerNelsonAtLeastFive   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Non-5-colorability of the Euclidean plane | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Geometry/PlaneColoring/Five.lean#L124`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PlaneColoring/Five.lean#L124) (`OAI.EuclideanFiveColor.no_proper_five_coloring`) | Proves no `c : ℂ → Fin 5` separates all unit-distance pairs in `ℂ` (70-file transitive closure across `PlaneColoring`, `PlaneSpectrum`, `CompactFactors`; 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Upstream coloring definition | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Geometry/PlaneColoring/Coloring.lean#L7-L8`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PlaneColoring/Coloring.lean#L7-L8) | Defines proper `k`-colorings of `ℂ` at unit distance `‖x - y‖ = 1` |
| Chromatic number & `L²` metric interfaces | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `SimpleGraph.chromaticNumber`, `SimpleGraph.le_chromaticNumber_iff_colorable`, `PiLp.dist_eq_of_L2` | Bridges non-`Colorable 5` to `6 ≤ χ(ℝ²)` in `ℕ∞` |
| Cross-repo transport & lower-bound deduction | **This repo** ([`Bridge_Erdos508_HadwigerNelsonAtLeastFive.lean`](./Bridge_Erdos508_HadwigerNelsonAtLeastFive.lean)) | `complexToPlane`, `dist_complexToPlane`, `not_colorable_five`, `HadwigerNelsonAtLeastSix`, `HadwigerNelsonAtLeastFive` | Embeds `ℂ` isometrically into `EuclideanSpace ℝ (Fin 2)` (`Set.univ` subtype), transports `SimpleGraph.Coloring (Fin 5)` to `ProperColoring 5`, proves `6 ≤ χ(ℝ²)` and deduces `5 ≤ χ(ℝ²)` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof that the Euclidean plane `ℂ` admits no proper 5-coloring (`OAI/Geometry/PlaneColoring/`, `OAI/Analysis/PlaneSpectrum/`, `OAI/MeasureTheory/CompactFactors/`, 70 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery:** Connected the unlinked `sorry` theorem `Erdos508.HadwigerNelsonAtLeastFive` to `OAI.EuclideanFiveColor.no_proper_five_coloring`.
  2. **Geometric & Graph-Theoretic Interface Transport:** Constructed the isometric embedding `complexToPlane : ℂ → EuclideanSpace ℝ (Fin 2)`, transported `SimpleGraph.Colorable 5` on `UnitDistancePlaneGraph Set.univ` to `OAI.EuclideanFiveColor.ProperColoring 5`, and established `6 ≤ χ(ℝ²)` and `5 ≤ χ(ℝ²)` in `ℕ∞`.
  3. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos508HadwigerNelsonBridge.HadwigerNelsonAtLeastSix' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos508HadwigerNelsonBridge.HadwigerNelsonAtLeastFive' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
