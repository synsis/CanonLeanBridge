# Certified Proofs: Erdős–Gallai Cycle Decomposition Variants (`Erdos184`)

## 1. Target Problems Proved (3 Unlinked `sorry` Theorems)

All three target declarations below are unlinked `by sorry` theorems in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos184.erdos_184.variants.n_log_n` | `research solved, AMS 5` (unlinked `sorry`) | [`ErdosProblems/184.lean#L77-L85`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/184.lean#L77-L85) | `LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_n_log_n` |
| `Erdos184.erdos_184.variants.bucic_montgomery` | `research solved, AMS 5` (unlinked `sorry`) | [`ErdosProblems/184.lean#L123-L131`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/184.lean#L123-L131) | `LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_bucic_montgomery` |
| `Erdos184.erdos_184.variants.conlon_fox_sudakov` | `research solved, AMS 5` (unlinked `sorry`) | [`ErdosProblems/184.lean#L139-L148`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/184.lean#L139-L148) | `LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_conlon_fox_sudakov` |

Target definitions reproduced byte-for-byte verbatim:
- `Erdos184.IsCycleOrEdge` — [`ErdosProblems/184.lean#L48-L50`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/184.lean#L48-L50)
- `SimpleGraph.IsDecomposition` — [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean#L37-L39`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean#L37-L39)
- `Real.iteratedLog` — [`FormalConjecturesForMathlib/Analysis/SpecialFunctions/Log/Basic.lean#L30-L31`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Analysis/SpecialFunctions/Log/Basic.lean#L30-L31)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Combinatorics/CycleDecomposition/Main.lean::erdos_gallai
              (∃ C > 0, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ k ≤ C * n, EdgeDecomposition G k)
  + [openai/math] OAI/Combinatorics/CycleDecomposition/Decomposition.lean::{CycleOrSingleEdge, EdgeDecomposition}
  + [Mathlib]     SimpleGraph.Subgraph, SimpleGraph.Walk.rotate, SimpleGraph.Walk.isCycle_rotate,
                  Asymptotics.isBigO_iff, Real.log_le_sub_one_of_pos
  + [Ours]        singleEdgeSubgraph + singleEdgeSubgraph_isCycleOrEdge
  + [Ours]        cycleSubgraph + cycleSubgraph_isCycleOrEdge (connected + 2-regular via Walk.rotate)
  + [Ours]        erdos_184_linear (universe-polymorphic Fin n ≃ V transport to Finset G.Subgraph)
  + [Ours]        one_le_iteratedLog_of_two_le (n ≥ 2 → 1 ≤ iteratedLog n)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    1. erdos_184.variants.n_log_n            (O(n) ≤ O(n log n))
    2. erdos_184.variants.bucic_montgomery   (O(n) ≤ O(n · log* n))
    3. erdos_184.variants.conlon_fox_sudakov (O(n) bound under minDegree ≥ εn)
    (all 3 byte-identical FormalConjectures statements, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Linear Erdős–Gallai cycle-and-edge decomposition | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/CycleDecomposition/Main.lean#L207`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CycleDecomposition/Main.lean#L207) (`OAI.ErdosGallai.erdos_gallai`) | Proves every graph on `Fin n` decomposes into `k ≤ C * n` cycle/single-edge sets (34-file self-contained slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Upstream edge-set decomposition definitions | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/CycleDecomposition/Decomposition.lean#L13-L22`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CycleDecomposition/Decomposition.lean#L13-L22) | Defines `CycleOrSingleEdge` and `EdgeDecomposition` over `Set (Sym2 V)` |
| Walks, subgraphs & Big-O | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `SimpleGraph.Walk.rotate`, `SimpleGraph.Subgraph`, `Asymptotics.isBigO_iff` | Supports cycle 2-regularity proof and Big-O domination |
| Subgraph transport, `iteratedLog` lower bound & 3 variant proofs | **This repo** ([`Bridge_Erdos184_Variants.lean`](./Bridge_Erdos184_Variants.lean)) | `singleEdgeSubgraph_isCycleOrEdge`, `cycleSubgraph_isCycleOrEdge`, `erdos_184_linear`, `one_le_iteratedLog_of_two_le`, and the 3 variant theorems | Bridges `Fin n` `Set (Sym2 V)` edge partitions to universe-polymorphic `V : Type*` `Finset G.Subgraph` decompositions and proves all 3 unlinked variants |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the linear Erdős–Gallai cycle-and-edge decomposition theorem (`OAI/Combinatorics/CycleDecomposition/`, 34 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery (3 Targets):** Connected all three unlinked `sorry` variants (`n_log_n`, `bucic_montgomery`, `conlon_fox_sudakov`) in `FormalConjectures/ErdosProblems/184.lean` to `OAI.ErdosGallai.erdos_gallai`.
  2. **Non-trivial Graph-Interface Transport:** Bridged `Fin k → Set (Sym2 (Fin n))` edge partitions using `Walk.IsCycle` to universe-polymorphic `Finset G.Subgraph` decompositions satisfying `(H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1`.
  3. **Asymptotic Domination & `iteratedLog` Bound:** Proved `1 ≤ Real.iteratedLog n` for `n ≥ 2` and all three Big-O bounds.
  4. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos184VariantsBridge.erdos_184_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_n_log_n' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_bucic_montgomery' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_conlon_fox_sudakov' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
