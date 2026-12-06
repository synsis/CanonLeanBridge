# Certified Closure: Erdős Problem #802 (and 3 Classical Variants)

## Summary

- **Status:** Certified **Positive Closure** (4 theorems verified by Lean 4 kernel with exit code 0)
- **Target Conjectures:**
  - Repository: [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  - Commit SHA: `e1528c85e79cbeb98f16943eeef9079c068c79e7`
  - File: [`FormalConjectures/ErdosProblems/802.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean)
  - Definition source: [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean#L35-L36`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean#L35-L36)
  - Closed targets (all unlinked `sorry` at pinned SHA):
    1. `Erdos802.erdos_802` (`@[category research open, question, AMS 5]`, [`#L51-L54`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean#L51-L54))
    2. `Erdos802.erdos_802.variants.r_eq_three` (`@[category research solved, AMS 5]`, AKS 1980, [`#L94-L97`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean#L94-L97))
    3. `Erdos802.erdos_802.variants.aeks` (`@[category research solved, AMS 5]`, AEKS 1981, [`#L64-L67`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean#L64-L67))
    4. `Erdos802.erdos_802.variants.shearer` (`@[category research solved, AMS 5]`, Shearer 1995, [`#L80-L84`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean#L80-L84))
- **Upstream Certified Proof Source (Core Mathematical Proof Credit):**
  - Repository: [openai/math](https://github.com/openai/math) (`lean/OAI/Combinatorics/CliqueFree/`, Apache-2.0)
  - Commit SHA: `231fff3d84657fd4e36282e32c099d048bbe6b68`
  - Theorem: [`OAI.CliqueFreeLog.logarithmic_independence_bound`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CliqueFree/Main.lean#L22-L27)

## What This Bridge Contributes

`FormalConjectures` defines `SimpleGraph.averageDegree` as a `ℚ`-valued degree sum `(∑ v, (G.degree v : ℚ)) / Fintype.card α` and quantifies over all `r : ℕ` and all finite graphs `G : SimpleGraph (Fin n)`. OpenAI's `OAI.CliqueFreeLog.logarithmic_independence_bound` defines `averageDegree` as an `ℝ`-valued edge count `2 * G.edgeFinset.card / Fintype.card V` and restricts to `4 ≤ r` and `2 ≤ averageDegree G`.

[`Bridge_Erdos802.lean`](./Bridge_Erdos802.lean) bridges these incompatible formal interfaces and discharges all remaining edge cases:
1. **Definition transport (`fcAverageDegree_eq_oai`)**: proves `(fcAverageDegree G : ℝ) = OAI.CliqueFreeLog.averageDegree G` via the handshaking identity (`SimpleGraph.sum_degrees_eq_twice_card_edges`), without dividing by zero when `n = 0`.
2. **Clique-number extension (`r < 4`)**: invokes the upstream theorem at `max r 4` via `SimpleGraph.CliqueFree.mono`.
3. **Sparse-graph regime (`averageDegree < 2`)**: handles `d = 0` and `0 < d ≤ 1` via `log d ≤ 0`, and `1 < d < 2` via an elementary maximal independent set bound (`sparse_indepNum_ge`: `G.indepNum ≥ n / 8`).
4. **Classical variants**: derives `erdos_802_r_eq_three`, `erdos_802_aeks`, and `erdos_802_shearer` directly from `erdos_802`.

## Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (OpenAI's pinned environment; target definitions and statements ported verbatim from `formal-conjectures` `v4.33.1`)
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos802Bridge.erdos_802' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos802Bridge.erdos_802_r_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos802Bridge.erdos_802_aeks' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos802Bridge.erdos_802_shearer' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Zero `sorryAx`, zero custom `axiom`, zero `native_decide`.**

## How to Reproduce

```bash
./verify.sh
```

`verify.sh` sparse-checks out only the 30-file self-contained `lean/OAI/Combinatorics/CliqueFree` folder from `openai/math` at SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`, fetches precompiled Mathlib `.olean` artifacts via `lake exe cache get`, compiles `OAI.Combinatorics.CliqueFree.Main`, and kernel-checks `Bridge_Erdos802.lean`.
