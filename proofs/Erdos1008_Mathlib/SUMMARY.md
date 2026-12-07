# Bridge Summary: `Erdos1008` (`three_quarters` + `lower_bound`, Pure Mathlib)

## Targets
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1008.lean`
- **Theorems closed (2)**:
  1. `Erdos1008.erdos_1008.variants.three_quarters` (**Folkman / Bollobás–Erdős $m^{3/4}$ disproof**):
     ```lean
     ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
       ∃ H ≤ G, (cycleGraph 4).Free H ∧
         c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ)
     ```
  2. `Erdos1008.erdos_1008.variants.lower_bound` (**Erdős 1971 $m^{1/2}$ lower bound**):
     ```lean
     ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
       ∃ H ≤ G, (cycleGraph 4).Free H ∧
         c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ)
     ```
- **Open PR overlap**: **ZERO** (PR `#8330` only touches `erdos_1008.variants.folkman`, neither `three_quarters` nor `lower_bound`).

## Dependencies
- **Pure Mathlib** (zero `PaperLib` / `TauCeti` imports!).

## Proof Architecture
1. **`erdos_1008.variants.three_quarters`**:
   - Proves `(completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3`.
   - Proves `c4_free_bipartite_edge_bound`: for any `C_4`-free `H ≤ K_{n, m}`, pairs of neighbors in `Fin n` of distinct right vertices `b₁ ≠ b₂ ∈ Fin m` are disjoint, so `∑ b, (d(b).choose 2) ≤ n.choose 2`, hence `#E(H) ≤ m + n.choose 2`.
   - For any `c > 0`, choosing `n > max 2 ((2 / c) ^ 4)` gives `n^2 + n.choose 2 ≤ 2 n^2 < c · n^(9/4) = c · (n^3)^(3/4)`.
2. **`erdos_1008.variants.lower_bound`**:
   - Takes `c = 1 / 2` and a maximal acyclic subgraph `H ≤ G` (`exists_maximal_isAcyclic_of_le_isAcyclic`).
   - `H.IsAcyclic` implies `(cycleGraph 4).Free H`.
   - By maximality of `H` (`IsAcyclic.sup_edge_of_not_reachable`), every edge of `G` connects vertices reachable in `H`, so `G.support ⊆ H.support`.
   - Each connected component of `H` is a tree (`IsAcyclic.isTree_connectedComponent`, `IsTree.ncard_edgeSet_add_one`), so `#H.support ≤ 2 * #E(H)`, while `2 * #E(G) ≤ (#G.support)^2`, giving `#E(G) ≤ 4 * (#E(H))^2`, i.e., `(1 / 2) * (#E(G))^(1/2) ≤ #E(H)`.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos1008.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'BridgeErdos1008.Erdos1008.erdos_1008.variants.three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
  'BridgeErdos1008.Erdos1008.erdos_1008.variants.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
