# TotalColoring_CompleteGraph

- **Target**: `FormalConjectures/Wikipedia/TotalColoringConjecture.lean :: TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph` (`@[category research solved, AMS 5]`)
- **Open PR status**: Verified 0 open PRs on `google-deepmind/formal-conjectures` (`TotalColoring`).
- **Upstream source**: Pure Mathlib (`leanprover-community/mathlib4`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), self-contained Behzad (1965) coloring proof.
- **Proof method**: For odd $m$, color vertex $i$ by $(2i \bmod m)$ and edge $\{i, j\}$ by $(i + j \bmod m)$ in $\mathbb{Z}/m\mathbb{Z}$ to obtain an $m$-total coloring of $K_m$; for even $n$, restrict the $(n+1)$-total coloring of $K_{n+1}$ along `Fin.castSuccEmb`; combine with `maxDegree (completeGraph (Fin (m+1))) ≥ m`.
- **Verification**:
  - Toolchain: `leanprover/lean4:v4.36.0`
  - Exit code: `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`
  - `#print axioms TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph`: `[propext, Classical.choice, Quot.sound]`
