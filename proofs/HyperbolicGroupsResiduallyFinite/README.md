# Certified Closure: Non-Residually-Finite Hyperbolic Groups (`HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite` | `research solved, question, AMS 20` (unlinked `sorry`) | [`Other/HyperbolicGroupsResiduallyFinite.lean#L58-L61`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Other/HyperbolicGroupsResiduallyFinite.lean#L58-L61) | `LeanHarvest.HyperbolicResiduallyFiniteBridge.hyperbolic_residuallyFinite` |

Target definitions reproduced byte-for-byte verbatim:
- `Metric.IsHyperbolicWith` — [`FormalConjecturesForMathlib/Topology/MetricSpace/Hyperbolic.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Topology/MetricSpace/Hyperbolic.lean)
- `Group.Generators.IsHyperbolicWith`, `Group.IsHyperbolic` — [`FormalConjecturesForMathlib/Geometry/Group/Hyperbolic.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Geometry/Group/Hyperbolic.lean)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/GroupTheory/Hyperbolic/Main.lean::main
              (∃ G [Group G], TorsionFree G ∧ WordHyperbolic G ∧ ¬ Group.ResiduallyFinite G)
  + [Mathlib] Mathlib.Geometry.Group.WordMetric, Mathlib.Topology.MetricSpace.GromovProduct
  + [Ours]    wordLength_eq_mulCayley_dist          (exact isometry: word metric = mulCayley graph distance)
  + [Ours]    four_point_nat_of_thin_triangles      (Bridson–Haefliger Prop. III.H.1.22: δ-thin ⇒ 4-point with 2δ + 1/2)
  + [Ours]    groupIsHyperbolic_of_wordHyperbolic   (WordHyperbolic G → Group.IsHyperbolic G)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Non-residually-finite word-hyperbolic group | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/GroupTheory/Hyperbolic/Main.lean#L7`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GroupTheory/Hyperbolic/Main.lean#L7) (`OAI.Release075.main`) | Constructs a torsion-free `WordHyperbolic` group that is not residually finite (29-module transitive slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Word-metric isometry & thin-triangle → Gromov 4-point equivalence | **This repo** ([`Bridge_HyperbolicGroupsResiduallyFinite.lean`](./Bridge_HyperbolicGroupsResiduallyFinite.lean)) | `wordLength_eq_mulCayley_dist`, `four_point_nat_of_thin_triangles`, `groupIsHyperbolic_of_wordHyperbolic`, `hyperbolic_residuallyFinite` | Supplies the missing mathematical equivalence explicitly noted in FormalConjectures' docstring (Cayley graph distance = word metric, and Bridson–Haefliger III.H.1.22 thin triangles ⇒ 4-point hyperbolicity) |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The construction of a non-residually-finite `WordHyperbolic` group (`OAI/GroupTheory/Hyperbolic/`, 29 modules) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Word Metric ↔ Cayley Graph Distance Isometry (`wordLength_eq_mulCayley_dist`):** Proved exact equality `P.wordLength (u⁻¹ * v) = (SimpleGraph.mulCayley S).dist u v`.
  2. **Bridson–Haefliger Prop. III.H.1.22 (`four_point_nat_of_thin_triangles` / `groupIsHyperbolic_of_wordHyperbolic`):** Proved that uniformly `δ`-thin geodesic triangles (`SideThin`) imply Gromov's four-point `Metric.IsHyperbolicWith` condition with constant `2 * δ + 1 / 2` — closing the exact missing link called out in `FormalConjectures`' docstring.
  3. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.HyperbolicResiduallyFiniteBridge.hyperbolic_residuallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
