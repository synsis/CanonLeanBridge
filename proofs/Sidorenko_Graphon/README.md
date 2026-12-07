# Certified Refutation: Graphon Form of Sidorenko's Conjecture (`SidorenkoConjecture.sidorenko_conjecture_graphon`)

## 1. Target Problem Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `SidorenkoConjecture.sidorenko_conjecture_graphon` (REFUTATION) | `research solved, question, AMS 5` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/Wikipedia/SidorenkoConjecture.lean#L93-L98`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/SidorenkoConjecture.lean#L93-L98) | `LeanHarvest.SidorenkoGraphonBridge.sidorenko_conjecture_graphon` |

Target definitions reproduced verbatim:
- `LimitObjects.UnitInterval`, `LimitObjects.Graphon`, `LimitObjects.Graphon.evalEdge`, `LimitObjects.graphonHomIntegrand`, `LimitObjects.graphonHomDensity`, `LimitObjects.graphonEdgeDensity` — [`FormalConjecturesForMathlib/Combinatorics/LimitObjects/Graphon.lean#L33-L86`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Combinatorics/LimitObjects/Graphon.lean#L33-L86)

Note: As noted explicitly in `FormalConjectures/Wikipedia/SidorenkoConjecture.lean#L87-L90`, the upstream OpenAI proof only proved the finite-host form `sidorenko_conjecture` and did not formalize the step-graphon measure-theoretic reduction for the graphon form `sidorenko_conjecture_graphon`. This standalone bridge formalizes the complete step-graphon reduction and closes `sidorenko_conjecture_graphon`.

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/Sidorenko/RandomHost.lean::SidorenkoCounterexample.main
              (∃ n > 0, G : SimpleGraph (Fin n), homDensity H G < (edgeDensity G)^66)
  + [openai/math] OAI/Combinatorics/Sidorenko/Basic.lean::{faces, PatternVertex, H, homDensity, edgeDensity}
  + [Mathlib]     unitInterval.volume_apply, Real.volume_Ico, Real.volume_Icc, Measure.prod_prod,
                  Measure.pi_pi, integral_map, integral_fintype, SimpleGraph.sum_degrees_eq_twice_card_edges
  + [Ours]        bin + measurable_bin + volume_preimage_bin   (equal-measure n-interval partition of [0, 1])
  + [Ours]        stepGraphon                                  (symmetric measurable step graphon W_G)
  + [Ours]        graphonEdgeDensity_stepGraphon               (graphonEdgeDensity W_G = edgeDensity G)
  + [Ours]        graphonHomDensity_stepGraphon                (graphonHomDensity F W_G = homDensity F G)
  + [Ours]        oai_H_edgeFinset_card + ULift transport      (H' bipartite, e(H') = 66, arbitrary universe Type*)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    SidorenkoConjecture.sidorenko_conjecture_graphon  (kernel-verified REFUTATION, zero sorry, standard axioms)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Finite-host counterexample to Sidorenko's conjecture | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/Sidorenko/RandomHost.lean#L319-L321`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Sidorenko/RandomHost.lean#L319-L321) (`OAI.SidorenkoCounterexample.main`) | Supplies the 35-vertex, 66-edge bipartite pattern `H` and finite host `G` with `homDensity H G < (edgeDensity G)^66` |
| Step-graphon construction, Lebesgue pushforward & universe-polymorphic refutation | **This bridge** ([`Bridge_Sidorenko_Graphon.lean`](./Bridge_Sidorenko_Graphon.lean)) | `bin`, `volume_preimage_bin`, `stepGraphon`, `graphonEdgeDensity_stepGraphon`, `graphonHomDensity_stepGraphon`, `oai_H_edgeFinset_card`, `sidorenko_conjecture_graphon` | Formalizes the step-graphon reduction on `[0, 1]` with Lebesgue measure and refutes the universe-polymorphic `∀ {V : Type*}` graphon statement |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The construction of the 35-vertex bipartite counterexample `H` and the probabilistic proof of `OAI.SidorenkoCounterexample.main` (`OAI/Combinatorics/Sidorenko/`, 35 files) are entirely authored by `openai/math`.
- **Our Contribution:**
  1. **Equal-Measure Partition & Step Graphon (`bin`, `volume_preimage_bin`, `stepGraphon`):** Partitioned `[0, 1]` into `n` measurable bins `[i/n, (i+1)/n)` (closed at the right endpoint for `i = n - 1`), proved each bin has Lebesgue measure `1/n`, and constructed the symmetric measurable step graphon `W_G : Graphon`.
  2. **Exact Measure-Pushforward Density Identities (`graphonEdgeDensity_stepGraphon`, `graphonHomDensity_stepGraphon`):** Pushed forward `volume.prod volume` and `Measure.pi (fun _ => volume)` along `bin` via `integral_map`, `integral_fintype`, `Measure.prod_prod`, and `Measure.pi_pi` to prove `graphonEdgeDensity W_G = edgeDensity G` and `graphonHomDensity F W_G = homDensity F G` for every finite simple graph `F`.
  3. **Pattern Verification & Universe-Polymorphic Refutation (`oai_H_edgeFinset_card`, `sidorenko_conjecture_graphon`):** Proved `H.edgeFinset.card = 66` and `H.IsBipartite`, lifted `H` via `ULift.{u}` so the refutation matches `FormalConjectures`'s universe-polymorphic `∀ {V : Type*}` signature verbatim, and kernel-verified in Lean `v4.34.1` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `LEAN_PATH="/dev/shm/w2_s1_sidorenko_build/.lake/build/lib/lean:/dev/shm/mathlib4_v4341_packages/*/.lake/build/lib/lean" lean Bridge_Sidorenko_Graphon.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.SidorenkoGraphonBridge.sidorenko_conjecture_graphon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
