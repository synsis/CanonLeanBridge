# Bridge Summary: `Erdos573.erdos_573.variants.kst` (Kővári–Sós–Turán 1954)

## Target
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/573.lean`
- **Theorem closed**:
  - `Erdos573.erdos_573.variants.kst`:
    ```lean
    (fun n : ℕ ↦ (cycleExtremalNumber ({4} ∪ {k | Odd k ∧ 3 ≤ k}) n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)
    ```
- **Open PR overlap**: **ZERO** (PR `#8877` only touches `erdos_573`, not `erdos_573.variants.kst`).

## Upstream Source (`google-deepmind/formal-papers` / `PaperLib`)
- `PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound`
  - `SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four`
  - `SimpleGraph.free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two`
- `PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczLower`
  - `SimpleGraph.eventually_rpow_sub_rpow_le_zarankiewicz_symm`

## Composition / Proof Architecture
1. **Upper bound (`#G.edgeFinset ≤ (n / 2)^(3/2) + n`)**:
   - Prove `isBipartite_of_odd_cycle_free` via shortest closed odd walk ⇒ odd simple cycle (`Walk.isCycle_iff_isPath_tail_and_le_length` + `isBipartite_iff_forall_walk_even_length`).
   - Partition `Fin n` into color classes `A, B` (`|A| + |B| = n`) and apply `card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four` in both directions (`A ⊕ B` and `B ⊕ A`) to get `E - n ≤ |A|√|B|` and `E - n ≤ |B|√|A|`, then multiply and apply AM-GM (`|A||B| ≤ (n/2)²`).
2. **Lower bound (`(n/2)^(3/2) - (n/2)^(4/3) ≤ cycleExtremalNumber ... n`)**:
   - Embed any `K_{2,2}`-free bipartite graph `H` on `Fin (n/2) ⊕ Fin (n/2)` into `Fin n` via `H.map emb`; verify `H.map emb` is bipartite (hence odd-cycle-free) and `C_4`-free, yielding `zarankiewicz (n/2) (n/2) 2 2 ≤ cycleExtremalNumber ({4} ∪ {k | Odd k ∧ 3 ≤ k}) n`.
   - Combine with `SimpleGraph.eventually_rpow_sub_rpow_le_zarankiewicz_symm` and squeeze the quotient `(cycleExtremalNumber L n : ℝ) / ((n / 2)^(3/2))` to `1` as `n → ∞`.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos573_KST.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'BridgeErdos573.Erdos573.erdos_573.variants.kst' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
