# Certified Cross-Repo Bridge: Erdős Problem #692 (`Erdos692`) via `formal-papers-2025` (`arXiv:2501.10333`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos692.erdos_692.variants.cambie_local_maxima` | `research solved, AMS 11` (**UNLINKED `sorry`, 0 open PRs**) | [`FormalConjectures/ErdosProblems/692.lean#L117-L120`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/692.lean#L117-L120) | `LeanHarvest.Erdos692Bridge.erdos_692_cambie_local_maxima` |
| `Erdos692.erdos_692.parts.i` | `research solved, question, AMS 11` (existing gist link; 0 open PRs) | [`FormalConjectures/ErdosProblems/692.lean#L72-L74`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/692.lean#L72-L74) | `LeanHarvest.Erdos692Bridge.erdos_692_parts_i` |
| `Erdos692.erdos_692.variants.cambie_three` | `research solved, AMS 11` (existing third-party link; 0 open PRs) | [`FormalConjectures/ErdosProblems/692.lean#L106-L109`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/692.lean#L106-L109) | `LeanHarvest.Erdos692Bridge.erdos_692_cambie_three` |

Target definitions reproduced verbatim:
- `Set.partialDensity`, `Set.HasDensity` — `FormalConjecturesForMathlib/Data/Set/Density.lean`
- `UnimodularOn` — `FormalConjecturesForMathlib/Order/Unimodular.lean`
- `exactlyOneDivisorIn`, `IsDelta₁`, `localMaxima` — `FormalConjectures/ErdosProblems/692.lean`

## 2. Composition Diagram & Sources

```text
[formal-papers-2025] arxiv/2501.10333/Papers/arxiv_2501_10333/{AsymptoticMaxima,DeltaComparison,DivisorDensity}.lean
                     ::{eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one,
                        finite_peaks_divisorIooDensity_one, hasAsymptoticDensity_divisorIooSet,
                        divisorIooDensity_one_three_{six,seven,eight}}
  + [Ours]           fcPartialDensity_eq_natInitialDensity + hasAsymptoticDensity_iff_of_eq_pos
                     (bridges FC Set.HasDensity on ℕ to PaperLib HasAsymptoticDensity on ℕ_{>0})
  + [Ours]           delta_eq_divisorIooDensity (uniqueness of natural density forces δ = divisorIooDensity 1)
  + [Ours]           eventually_pow_add_one_le_exp_sqrt (elementary factorial bound n^k + 1 ≤ (1/11) exp(√n))
  + [Ours]           injective shift j ↦ j + (n + 2) mapping P \ {0} into localMaxima (δ n) (n + 1)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Erdos692.variants.cambie_local_maxima (UNLINKED!) + Erdos692.parts.i + Erdos692.variants.cambie_three
```

- **Upstream source:** `google-deepmind/formal-papers-2025` SHA `9723d7c647bd42b3c8f451f3913d535195da94a2`, `arxiv/2501.10333` (8 files, 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`).

## 3. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- **Command:** `lake env lean Bridge_Erdos692.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos692Bridge.erdos_692_cambie_local_maxima' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos692Bridge.erdos_692_cambie_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos692Bridge.erdos_692_parts_i' depends on axioms: [propext, Classical.choice, Quot.sound]
```
