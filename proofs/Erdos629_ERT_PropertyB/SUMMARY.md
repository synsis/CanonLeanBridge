# Bridge Summary: `Erdos629.erdos_629.variants.property_b` & `Erdos629.erdos_629.variants.ert_bounds` (**Erdős–Rubin–Taylor 1980 — Bipartite List-Chromatic Number & Property B**)

## Target Statements (`FormalConjectures`)
- **File**: `FormalConjectures/ErdosProblems/629.lean` (live-verified ZERO open PRs cover `property_b` or `ert_bounds`; PR `#8294` only touches `n_two`)
- **Definitions reproduced verbatim**:
  - `SimpleGraph.IsKChoosable`, `SimpleGraph.listChromaticNumber` (from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean`)
  - `Finset.IsUniform`, `Finset.IsProperHypergraphColoring`, `Finset.HypergraphColorable`, `Finset.HasHypergraphChromaticNumber`, `Hypergraph.minChromaticEdges` (from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`)
  - `Erdos629.n`, `Erdos629.n_le` (from `FormalConjectures/ErdosProblems/629.lean`)
- **Unlinked `research solved` theorems closed (2 theorems)**:
  1. `Erdos629.erdos_629.variants.property_b` (`@[category research solved, AMS 5]`, UNLINKED): for every $k \ge 2$,
     `m(k) ≤ n(k) ≤ 2 * m(k)`, where `m(k) = (Hypergraph.minChromaticEdges k 3).toNat`.
  2. `Erdos629.erdos_629.variants.ert_bounds` (`@[category research solved, AMS 5]`, UNLINKED): for every $k \ge 1$,
     `2 ^ (k - 1) < n(k) < k ^ 2 * 2 ^ (k + 2)`.

## Proof Architecture
```text
1. Equivalence between bipartite k-choosability and k-uniform Property B:
   - Any non-2-colorable k-uniform hypergraph H on m edges yields K_{m, m} on 2m vertices
     with list chromatic number > k  ⇒  n(k) ≤ 2m.
   - Any bipartite graph G on m vertices whose list-hypergraph H is 2-colorable is k-choosable;
     every non-2-colorable k-uniform H (k ≥ 2) has a minimal 3-chromatic sub-hypergraph H' ⊆ H
     (recoloring one vertex of a removed edge to color 2)  ⇒  m(k) ≤ n(k).

2. Quantitative bounds 2^(k-1) < n(k) < k^2 · 2^(k+2):
   - Lower bound: for k ≥ 2 and 2 ≤ |H| ≤ 2^(k-1), every edge's bad 2-colorings contain the
     all-0 coloring c₀, so |⋃ bad(e)| ≤ 1 + |H|(2·2^(v-k) - 1) < 2^v  ⇒  2-colorable.
   - Upper bound: for k ∈ {1, 2, 3}, complete k-uniform hypergraph on 2k - 1 vertices gives
     n(1) ≤ 2 < 8, n(2) ≤ 6 < 64, n(3) ≤ 20 < 288. For k ≥ 4, Erdős's probabilistic counting
     argument on v = 2k^2 vertices and m = 2k^2 · 2^k - 1 random k-edges uses discrete
     binomial convexity 2·C(k^2, k) ≤ C(a, k) + C(b, k) and Bernoulli's inequality to show
     ∑_c (goodEdges c)^m < C(v, k)^m  ⇒  n(k) ≤ 2m < k^2 · 2^(k+2).
```

## Verification Result
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos629_ERT_PropertyB.lean
```
- **Exit code**: `0` (zero warnings, zero errors)
- **Exact `#print axioms` output**:
```text
'Erdos629.erdos_629.variants.property_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos629.erdos_629.variants.ert_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```
