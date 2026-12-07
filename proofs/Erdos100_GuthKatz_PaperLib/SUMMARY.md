# Bridge Summary: `Erdos100.erdos_100.variants.guth_katz` & `Erdos100.erdos_100.variants.kanold` via `PaperLib`

## Target Statements (`FormalConjectures`)
- **File**: `FormalConjectures/ErdosProblems/100.lean` (live-verified ZERO open PRs cover `Erdos100`)
- **Definitions reproduced verbatim**:
  - `ℝ²` (`EuclideanSpace ℝ (Fin 2)`, from `FormalConjecturesForMathlib/Geometry/2d.lean`)
  - `Erdos100.DistancesSeparated` (from `FormalConjectures/ErdosProblems/100.lean`)
- **Unlinked `research solved` theorems closed (2 theorems)**:
  1. `Erdos100.erdos_100.variants.guth_katz` (`@[category research solved, AMS 52]`, UNLINKED): for any $n$-point planar set $A \subset \mathbb{R}^2$ whose distinct distances are $1$-separated, $\operatorname{diam}(A) \ge C n / \log n$.
  2. `Erdos100.erdos_100.variants.kanold` (`@[category research solved, AMS 52]`, UNLINKED): under the same hypothesis, eventually $\operatorname{diam}(A) \ge n^{3/4}$.

## Upstream Formalization (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D` (`guth_katz_distinctDistances_core`, 100% axiom-clean, 0 `sorry`, 0 `@[megatheorem]`).

## Bridge Architecture
```text
DistancesSeparated A
  ⇒ all distinct nonzero distances d ∈ A.distinctDistances satisfy 1 ≤ d ≤ diam(A)
    and are 1-separated, so d ↦ ⌊d⌋₊ injects A.distinctDistances into Finset.Icc 1 ⌊diam(A)⌋₊
  ⇒ (A.distinctDistances.card : ℝ) ≤ diam(A)
        │
        ▼  [PaperLib guth_katz_distinctDistances_core: c * n / log n ≤ A.distinctDistances.card]
Erdos100.erdos_100.variants.guth_katz  (diam(A) ≥ c * n / log n)
        │
        ▼  [isLittleO_log_rpow_atTop (1/4): eventually log n ≤ c * n^(1/4)]
Erdos100.erdos_100.variants.kanold     (diam(A) ≥ n^(3/4))
```

## Verification Result
- **Exit code**: `0` (zero warnings, zero errors)
- **Exact `#print axioms` output**:
```text
'Erdos100.erdos_100.variants.guth_katz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos100.erdos_100.variants.kanold' depends on axioms: [propext, Classical.choice, Quot.sound]
```
