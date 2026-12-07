# Certified Closure: Erdős Problem #174 (`Erdos174.erdos_174` Classification & `erdos_174.variants.spherical`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos174.erdos_174` | `research open, question value, AMS 5 52` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/174.lean#L80-L82`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L80-L82) | `LeanHarvest.Erdos174FullBridge.erdos_174` |
| `Erdos174.erdos_174.variants.spherical` (EGMRSS 1973) | `research solved, AMS 5 52` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/174.lean#L89-L91`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L89-L91) | `LeanHarvest.Erdos174FullBridge.erdos_174_spherical` |

Target definition reproduced verbatim:
- `Erdos174.IsRamsey` — [`FormalConjectures/ErdosProblems/174.lean#L45-L48`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L45-L48)

Explicit non-circular witness for `erdos_174.answer` ([`FormalConjectures/ErdosProblems/174.lean#L70`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L70)):
- `erdos_174_answer n` characterizes Euclidean Ramsey subsets of `ℝⁿ` purely algebraically (without circularly mentioning `IsRamsey`): empty sets, singletons, and finite sets of `s ≥ 2` points congruent to a full-affine-span configuration `b : Fin s → ℝ^d` (`d ≥ 1`) satisfying `OAI.EuclideanRamsey.FieldCriterion b` (existence of a symmetric-like tensor matrix `P` over `K ⊗_ℚ K`, where `K = ℚ(coords(b))`, annihilating augmented coordinate tensors at every vertex and multiplying to the identity matrix on `Fin d`).

Companion result (staged separately in `staged_proofs/Erdos174_GrahamRefutation/`):
- `Erdos174.erdos_174.variants.graham` (`research open, AMS 5 52`) is **refuted** by `not_erdos_174_graham`.

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/EuclideanRamsey/Main.lean::classification_nonempty
              (indexed finite injective a : Fin s → ℝ^D, s > 0: Ramsey a ↔ s = 1 ∨ ∃ full-span congruent b, FieldCriterion b)
  + [openai/math] OAI/Combinatorics/EuclideanRamsey/Spherical.lean::ramsey_cospherical
                  (indexed finite injective a : Fin s → ℝ^d: Ramsey a → Cospherical (Set.range a))
  + [openai/math] OAI/Combinatorics/EuclideanRamsey/Model.lean::{Space, Congruent, Ramsey, FieldCriterion}
  + [Mathlib]     Congruent, congruent_iff_dist_eq, EuclideanGeometry.Cospherical, Set.Finite.fintype
  + [Ours]        isRamsey_empty        (closes empty set A = ∅)
  + [Ours]        isRamsey_range_iff    (exact bi-implication IsRamsey (Set.range a) ↔ OAI.EuclideanRamsey.Ramsey a,
                                         bridging k = 1, d = 0, unindexed sets vs Fin s enumerations, and Mathlib.Congruent vs OAI.Congruent)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Erdos174.erdos_174  +  Erdos174.erdos_174.variants.spherical   (both kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Full Euclidean Ramsey classification | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/EuclideanRamsey/Main.lean#L128-L132`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/EuclideanRamsey/Main.lean#L128-L132) (`OAI.EuclideanRamsey.classification_nonempty`) | Characterizes nonempty indexed finite Ramsey configurations via `FieldCriterion` (31-file transitive closure, 0 `sorry`, 0 `axiom`, 0 `native_decide`) |
| Spherical necessity (EGMRSS 1973) | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/EuclideanRamsey/Spherical.lean#L15-L17`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/EuclideanRamsey/Spherical.lean#L15-L17) (`OAI.EuclideanRamsey.ramsey_cospherical`) | Proves every indexed finite Ramsey configuration is `EuclideanGeometry.Cospherical` |
| Upstream Ramsey & tensor-field model | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/EuclideanRamsey/Model.lean#L11-L40`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/EuclideanRamsey/Model.lean#L11-L40) (`Congruent`, `Ramsey`, `FieldCriterion`) | Defines `r ≥ 2`, `D ≥ 1` indexed Ramsey property and the algebraic tensor-field criterion |
| Cross-repo bi-implication & empty-set/edge-case closure | **This bridge** ([`Bridge_Erdos174_Full.lean`](./Bridge_Erdos174_Full.lean)) | `erdos_174_answer`, `isRamsey_empty`, `isRamsey_range_iff`, `erdos_174_spherical`, `erdos_174` | Bridges unindexed finite subsets `A : Set (EuclideanSpace ℝ (Fin n))` (`k ≥ 1`, `d : ℕ`) to indexed injective tuples `a : Fin s → Space n` (`r ≥ 2`, `D ≥ 1`), including `A = ∅`, `k = 1`, and `d = 0` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the algebraic `FieldCriterion` characterization (`classification_nonempty`) and cospherical necessity (`ramsey_cospherical`) (`OAI/Combinatorics/EuclideanRamsey/`, 31 files) is authored by `openai/math`.
- **Our Contribution:**
  1. **Unlinked Cross-Library Discovery:** Matched the unlinked `research open` problem `Erdos174.erdos_174` and the unlinked `research solved` theorem `Erdos174.erdos_174.variants.spherical` to `OAI.Combinatorics.EuclideanRamsey`.
  2. **Complete Interface Bi-Implication (`isRamsey_range_iff`):** Proved exact equivalence between `FormalConjectures`' unindexed `Set`-based `IsRamsey` (with `k ≥ 1`, `d : ℕ`, Mathlib `Congruent`) and `OAI`'s indexed `Fin s`-based `Ramsey` (with `r ≥ 2`, `D ≥ 1`, pointwise `dist` equality), explicitly resolving the three interface gaps:
     - `d = 0` (forces all pairwise distances in `a` to be `0`, lifting to constant `0` in `ℝ¹`),
     - `k = 1` (resolved by the identity map `Subtype.val` in `ℝⁿ` with unique color `0 : Fin 1`),
     - `A = ∅` (`isRamsey_empty`).
  3. **Independent Kernel & Axiom Certification:** Verified both theorems in Lean `v4.34.1` with exit code 0, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `lake env lean Bridge_Erdos174_Full.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos174FullBridge.erdos_174_spherical' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos174FullBridge.erdos_174' depends on axioms: [propext, Classical.choice, Quot.sound]
```
