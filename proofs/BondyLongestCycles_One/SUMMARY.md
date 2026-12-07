# BondyLongestCycles_One

- **Target file**: `FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean`
- **Target theorem**: `Arxiv.«2606.03696».bondy_conjecture.variants.one` (`research solved`, 0 open PRs on `variants.one` — PR `#9304` only covers `k = 4`)
- **Mathematical statement**: The $k = 1$ (Dirac 1952) case of Bondy's conjecture: if $G$ is a finite $1$-connected simple graph on $n$ vertices with $\delta(G) \ge n/2$, then for every longest cycle $C$ of $G$, every path in $G - V(C)$ has $P.\mathrm{support.length} + 1 \le 1$ (vacuously, since $C$ is Hamiltonian and $V(G) \setminus V(C) = \emptyset$).
- **Upstream paper**: `google-deepmind/formal-papers-2022 :: arxiv/2211.16446` (Zhora Nikoghosyan, *A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung*, `arXiv:2211.16446v1`), declaration `Papers.arxiv_2211_16446.section1_item_a_dirac` in `Papers.arxiv_2211_16446.Conjectures`.
- **Bridge**: `Bridge_BondyLongestCycles_One.lean` reproduces `SimpleGraph.IsKConnected`, `Arxiv.«2606.03696».offWalk`, and `Arxiv.«2606.03696».bondy_conjecture.variants.one` verbatim (using `SimpleGraph.circumference`, which is definitionally equal to `FormalConjecturesForMathlib`'s `sSup G.cycleLengths`), translates `IsKConnected G 1` to `G.IsVertexConnected 1`, equates `G.extCircumference = G.circumference` via `extCircumference_eq_circumference_of_not_isAcyclic`, and applies `section1_item_a_dirac` + `longestPathOrder_eq_zero_iff` to show `offWalk C` is empty.
- **Verification**: Lean `v4.36.0`, exit code `0`, 0 errors, 0 warnings, 0 `sorry`, `#print axioms`:
  `[propext, Classical.choice, Quot.sound]`.
