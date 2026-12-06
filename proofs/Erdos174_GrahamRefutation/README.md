# Certified Refutation: Graham's Spherical Ramsey Conjecture (`Erdos174.erdos_174.variants.graham`)

## 1. Target Problem Refuted

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos174.erdos_174.variants.graham` | `research open, AMS 5 52` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/174.lean#L97-L99`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L97-L99) | `LeanHarvest.Erdos174GrahamRefutationBridge.not_erdos_174_graham` |

Target definition reproduced verbatim:
- `Erdos174.IsRamsey` — [`FormalConjectures/ErdosProblems/174.lean#L45-L48`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L45-L48)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/SphericalRamsey/Main.lean::full_main
              (12-point witness on S¹ ⊂ ℝ², avoids monochromatic isometric copies
               in 50-colorings of ℝ^d for every d > 0)
  + [openai/math] OAI/Combinatorics/SphericalRamsey/Model.lean::{witness, vertex, AvoidsCopy, FullAuthoredResult}
  + [Mathlib]     EuclideanGeometry.Cospherical, Metric.mem_sphere, Congruent, congruent_iff_edist_eq
  + [Ours]        isometry_of_congruent     (Congruent Subtype.val p → Isometry p)
  + [Ours]        not_congruent_to_zero     (closes d = 0 edge case: 12-point set cannot embed into subsingleton ℝ⁰)
  + [Ours]        witness_counterexample    (Finite ∧ Cospherical ∧ ¬ IsRamsey witness)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    ¬ (∀ {n} (A : Set (EuclideanSpace ℝ (Fin n))), A.Finite → Cospherical A → IsRamsey A)
    (exact negation of Erdos174.erdos_174.variants.graham, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Explicit 12-point spherical non-Ramsey witness | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/SphericalRamsey/Main.lean#L23`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SphericalRamsey/Main.lean#L23) (`OAI.GrahamSpherical.full_main`) | Proves `witness.ncard = 12`, `witness ⊆ Metric.sphere 0 1`, and 50-color avoidance in every positive dimension `d > 0` (18-file transitive closure, 0 `sorry`, 0 `axiom`, 0 `native_decide`) |
| Upstream witness & Ramsey model | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/SphericalRamsey/Model.lean#L37-L62`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SphericalRamsey/Model.lean#L37-L62) (`witness`, `AvoidsCopy`, `EuclideanRamsey`, `FullAuthoredResult`) | Defines the 12-point planar witness on the unit circle and the `Isometry`-based Ramsey property |
| Congruence & sphere interfaces | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `Congruent`, `congruent_iff_edist_eq`, `EuclideanGeometry.Cospherical`, `Set.finite_range` | Supplies the target predicates used by `FormalConjectures` |
| Cross-repo transport & `d = 0` closure | **This bridge** ([`Bridge_Erdos174_GrahamRefutation.lean`](./Bridge_Erdos174_GrahamRefutation.lean)) | `isometry_of_congruent`, `not_congruent_to_zero`, `witness_counterexample`, `not_erdos_174_graham` | Transports `Congruent` ↔ `Isometry`, `Metric.sphere` → `Cospherical`, `Set.range` → `Finite`, and rules out `d = 0` in `FormalConjectures`' unconstrained `∃ d : ℕ` quantifier |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The transcendental/derivation-energy construction and 50-coloring obstruction for the 12-point unit-circle witness (`OAI/Combinatorics/SphericalRamsey/`, 18 files) are entirely authored by `openai/math`.
- **Our Contribution:**
  1. **Unlinked Cross-Library Discovery:** Matched the unlinked `research open` conjecture `Erdos174.erdos_174.variants.graham` (Graham's spherical Ramsey conjecture) in `FormalConjectures/ErdosProblems/174.lean` to `OAI.GrahamSpherical.full_main`.
  2. **Formal Interface Transport:** Bridged `FormalConjectures`' `Congruent (Subtype.val) p` to `OAI`'s `Isometry p`, `Metric.sphere 0 1` containment to `EuclideanGeometry.Cospherical`, and `Set.range vertex` to `Set.Finite`.
  3. **Missing `d = 0` Edge Case:** `OAI.GrahamSpherical.Specification.FullAuthoredResult` supplies 50-colorings only for `0 < d`, whereas `Erdos174.IsRamsey` quantifies over `∃ d : ℕ`. We proved `not_congruent_to_zero` showing that no 12-element set can map congruently into the subsingleton `ℝ⁰`.
  4. **Independent Kernel & Axiom Certification:** Verified the complete refutation in Lean `v4.34.1` with exit code 0, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `lake env lean Bridge_Erdos174_GrahamRefutation.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos174GrahamRefutationBridge.witness_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LeanHarvest.Erdos174GrahamRefutationBridge.not_erdos_174_graham' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
