# Certified Closure: Planar Unit-Distance Upper Bound (`Erdos1085.erdos_1085.variants.upper_d2`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos1085.erdos_1085.variants.upper_d2` (Spencer–Szemerédi–Trotter) | `research solved, AMS 52` (unlinked `sorry`) | [`ErdosProblems/1085.lean#L51-L52`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/1085.lean#L51-L52) | `LeanHarvest.Erdos1085UpperD2Bridge.erdos_1085_upper_d2` |

Target definitions/notations reproduced byte-for-byte verbatim:
- `ℝ^ n` (`EuclideanSpace ℝ (Fin n)`) — [`FormalConjecturesForMathlib/Geometry/Euclidean.lean#L22`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Geometry/Euclidean.lean#L22)
- `unitDistNum` — [`FormalConjecturesForMathlib/Geometry/Metric.lean#L35`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Geometry/Metric.lean#L35)
- `Erdos1085.f` — [`ErdosProblems/1085.lean#L39`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/1085.lean#L39)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Geometry/UnitDistances/Main.lean::PlanarUnitDistances.main
              (∃ C > 0, β ∈ [1, 4/3), ∀ n, u n ≤ C * n^β)
  + [openai/math] OAI/Geometry/UnitDistances/Basic.lean::{Plane, IsUnitPair, unitPairCount, u}
  + [Ours]        unitDistNum_eq_unitPairCount  (Quot.out-based unitDistNum = OAI unitPairCount via p.out_eq)
  + [Ours]        f_two_le_u                    (ciSup_le' over all n-point sets s : Finset (ℝ^ 2))
  + [Ours]        erdos_1085_upper_d2           (f 2 n ≤ u n ≤ C * n^β ≤ C * n^(4/3))
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Erdos1085.erdos_1085.variants.upper_d2   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Sub-`4/3` planar unit-distance upper bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Geometry/UnitDistances/Main.lean#L129-L130`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/UnitDistances/Main.lean#L129-L130) (`OAI.PlanarUnitDistances.main`) | Supplies `∃ C β, 0 < C ∧ 1 ≤ β ∧ β < 4/3 ∧ ∀ n, (u n : ℝ) ≤ C * n^β` (40-module self-contained slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| `unitDistNum` ↔ `unitPairCount` bridge & `O(n^{4/3})` closure | **This repo** ([`Bridge_Erdos1085_UpperD2.lean`](./Bridge_Erdos1085_UpperD2.lean)) | `unitDistNum_eq_unitPairCount`, `f_two_le_u`, `erdos_1085_upper_d2` | Bridges `Quot.out`-based `unitDistNum` and indexed `⨆` `f 2 n` to `OAI.PlanarUnitDistances.u n` and derives `f 2 n = O(n^{4/3})` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the sub-`4/3` planar unit-distance bound (`OAI/Geometry/UnitDistances/`, 40 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Exact Pair-Count Equivalence (`unitDistNum_eq_unitPairCount`):** Proved `unitDistNum s = OAI.PlanarUnitDistances.unitPairCount s` via `p.out_eq : s(p.out.1, p.out.2) = p`.
  2. **Indexed Supremum Bound & Asymptotic Closure (`f_two_le_u`, `erdos_1085_upper_d2`):** Proved `f 2 n ≤ u n` via `ciSup_le'` and deduced `f 2 n = O(n^{4/3})` from `β < 4/3`.
  3. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos1085UpperD2Bridge.erdos_1085_upper_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
