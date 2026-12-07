# Certified Closure: Erdős Problem #551 (`Erdos551.erdos_551` & `.sufficiently_large`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos551.erdos_551` (Erdős–Faudree–Rousseau–Schelp) | `research open, AMS 5` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/551.lean#L48-L52`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/551.lean#L48-L52) | `LeanHarvest.Erdos551Bridge.erdos_551` |
| `Erdos551.erdos_551.variants.sufficiently_large` (Keevash–Long–Skokan 2021) | `research solved, AMS 5` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/551.lean#L62-L66`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/551.lean#L62-L66) | `LeanHarvest.Erdos551Bridge.erdos_551_sufficiently_large` |

Target definition reproduced verbatim:
- `SimpleGraph.graphRamsey` — [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean#L88-L90`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean#L88-L90)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/Ramsey/CycleClique/Construction/Main.lean::cycle_clique_main_unconditional
              (for 3 ≤ n ≤ m, (m, n) ≠ (3, 3): IsRamseyNumber m n ((m - 1) * (n - 1) + 1))
  + [openai/math] OAI/Combinatorics/Ramsey/CycleClique/Construction/Definitions.lean::{cycleNext, HasCycle, HasIndependent, RamseyProperty, IsRamseyNumber}
  + [Mathlib]     SimpleGraph.cycleGraph, SimpleGraph.completeGraph, SimpleGraph.Copy, SimpleGraph.IsContained, Nat.sInf_le, Nat.sInf_mem
  + [Ours]        cycleNext_eq_add_one                 (Fin (m + 2) successor identity)
  + [Ours]        isContained_cycleGraph_iff           ((cycleGraph k).IsContained C ↔ HasCycle C k for k ≥ 3)
  + [Ours]        isContained_completeGraph_compl_iff  ((completeGraph (Fin n)).IsContained Cᶜ ↔ HasIndependent C n)
  + [Ours]        ramseyProperty_iff                   (equivalence of OAI RamseyProperty and FC graphRamsey forcing predicate)
  + [Ours]        erdos_551 + erdos_551_sufficiently_large
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Erdos551.erdos_551  +  Erdos551.erdos_551.variants.sufficiently_large  (both kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Unconditional exact cycle–clique Ramsey theorem | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/Ramsey/CycleClique/Construction/Main.lean#L9-L12`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Ramsey/CycleClique/Construction/Main.lean#L9-L12) (`OAI.CycleClique.Construction.cycle_clique_main_unconditional`) | Proves `IsRamseyNumber k n ((k - 1) * (n - 1) + 1)` for all `3 ≤ n ≤ k` with `(k, n) ≠ (3, 3)` (252-file transitive closure, 0 `sorry`, 0 `axiom`, 0 `native_decide`) |
| Upstream cycle/independent-set Ramsey definitions | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/Ramsey/CycleClique/Construction/Definitions.lean#L19-L36`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Ramsey/CycleClique/Construction/Definitions.lean#L19-L36) (`cycleNext`, `HasCycle`, `HasIndependent`, `RamseyProperty`, `IsRamseyNumber`) | Defines red-cycle/blue-clique forcing via injective tuples and cyclic successor `cycleNext` |
| Graph copy & cycle-graph interfaces | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `SimpleGraph.cycleGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.Copy`, `SimpleGraph.IsContained` | Supplies the target graph-copy predicates inside `SimpleGraph.graphRamsey` |
| Cross-repo transport & `sInf` closure | **This bridge** ([`Bridge_Erdos551.lean`](./Bridge_Erdos551.lean)) | `cycleNext_eq_add_one`, `isContained_cycleGraph_iff`, `isContained_completeGraph_compl_iff`, `ramseyProperty_iff`, `erdos_551`, `erdos_551_sufficiently_large` | Transports between Mathlib `SimpleGraph.IsContained` / `cycleGraph` / `completeGraph` / `Cᶜ` / `sInf` and OAI `HasCycle` / `HasIndependent` / `IsRamseyNumber`, and derives the `sufficiently_large` variant |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the exact cycle–clique Ramsey numbers including Chvátal–Erdős Hamiltonicity (`CEHamiltonicity.lean`), finite certificate coverage, and the structural reduction (`OAI/Combinatorics/Ramsey/CycleClique/Construction/`, 252 files) is authored by `openai/math`.
- **Our Contribution:**
  1. **Unlinked Cross-Library Discovery:** Identified that `FormalConjectures/ErdosProblems/551.lean` (`erdos_551` tagged `research open` and `erdos_551.variants.sufficiently_large` tagged `research solved`, both unlinked `sorry`) matches `OAI.CycleClique.Construction.cycle_clique_main_unconditional`.
  2. **Formal Interface Transport (`isContained_cycleGraph_iff`, `isContained_completeGraph_compl_iff`, `ramseyProperty_iff`):** Proved exact equivalence between `FormalConjectures`' `SimpleGraph.IsContained` copy predicates for `SimpleGraph.cycleGraph k` in `C` and `SimpleGraph.completeGraph (Fin n)` in `Cᶜ` versus `OAI`'s `HasCycle C k` (defined via `cycleNext`) and `HasIndependent C n`, and translated `IsRamseyNumber` into the `Nat.sInf` equality defining `SimpleGraph.graphRamsey`.
  3. **Variant Derivation & Independent Kernel Certification:** Derived `erdos_551_sufficiently_large` for `n ≥ 4` and verified both theorems in Lean `v4.34.1` with exit code 0, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `lake env lean Bridge_Erdos551.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos551Bridge.erdos_551' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos551Bridge.erdos_551_sufficiently_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```
