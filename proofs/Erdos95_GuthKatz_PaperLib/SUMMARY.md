# Bridge Summary: `Erdos95.erdos_95.variants.guth_katz` (**Guth–Katz 2015 Distance Energy Bound**) via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/ErdosProblems/95.lean` (live-verified ZERO open PRs cover `Erdos95`)
- **Definitions reproduced verbatim**:
  - `ℝ²` (`EuclideanSpace ℝ (Fin 2)`, from `FormalConjecturesForMathlib/Geometry/2d.lean`)
  - `distanceSet`, `distanceMultiplicity` (from `FormalConjecturesForMathlib/Geometry/Metric.lean`)
- **Unlinked `research solved` theorem closed**:
  - `Erdos95.erdos_95.variants.guth_katz` (`@[category research solved, AMS 5 52]`, UNLINKED) — **Guth & Katz, *Ann. of Math.* 181 (2015), 155–190**: for every finite planar point set $P \subset \mathbb{R}^2$ with $|P| \ge 2$,
    $$\sum_{u \in \mathrm{distanceSet}(P)} f(u)^2 \le C |P|^3 \log |P|.$$

## Upstream Formalization (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D`:
  - `sum_lineDegree_mul_sub_one_le`, `distanceEnergy_le_cube_add_richPoints`, `elekesSharirLines` (100% axiom-clean, 0 `sorry`, 0 `@[megatheorem]`).

## Bridge Architecture
```text
distanceSet P = P.distinctDistances  and  distanceMultiplicity P r = P.distPairCount r / 2 ≤ P.distPairCount r
        │
        ▼  [sum over r ∈ distanceSet P]
∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2  ≤  (P.distanceEnergy 2 : ℝ)
        │
        ▼  [PaperLib distanceEnergy_le_cube_add_richPoints + sum_lineDegree_mul_sub_one_le]
≤ |P|^3 + C₀ |P|^3 log |P|  ≤  (C₀ + 2) |P|^3 log |P|   (for |P| ≥ 2)
```

## Verification Result
- **Exit code**: `0` (zero warnings, zero errors)
- **Exact `#print axioms` output**:
```text
'Erdos95.erdos_95.variants.guth_katz' depends on axioms: [propext, Classical.choice, Quot.sound]
```
