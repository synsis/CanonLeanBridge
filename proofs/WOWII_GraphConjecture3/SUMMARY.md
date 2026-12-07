# Bridge Summary: `WOWII_GraphConjecture3`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/WrittenOnTheWallII/GraphConjecture3.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via live `gh pr list -R google-deepmind/formal-conjectures --state open` queries for `"GraphConjecture3"`, `"MaxTemp"`, `"temp_v"`, and `"WrittenOnTheWallII/GraphConjecture3"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem — 100% of `GraphConjecture3.lean`):
  - `WrittenOnTheWallII.GraphConjecture3.conjecture3` (`@[category research solved, AMS 5]`):
    `{G : SimpleGraph α} [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) : G.indepDominationNumber * MaxTemp G ≤ Ls G`
- **Verbatim definitions reproduced**: `SimpleGraph.IsDominating`, `SimpleGraph.IsNIndepDominatingSet`, `SimpleGraph.indepDominationNumber`, `SimpleGraph.temp_v`, `SimpleGraph.MaxTemp`, `SimpleGraph.Ls`.

## Proof Architecture (Pure Mathlib `leanprover/lean4:v4.36.0`)
1. **Independent domination bound (`indepDominationNumber_le_card_sub_degree`)**: For any vertex $v$, extending $\{v\}$ to a maximal independent set $D$ yields an independent dominating set disjoint from $N(v)$, hence $i(G) \le |D| \le |V| - \deg(v)$.
2. **Degree-to-leaves spanning tree bound (`degree_le_Ls`)**: Starting from the star subgraph `starSubgraph G v` (a tree with at least $\deg(v)$ leaves), taking a tree subgraph of maximum vertex count preserving $\ge \deg(v)$ leaves and attaching any missing vertex across a cut edge via `addLeafSubgraph` preserves both `IsTree` and the leaf lower bound (gaining a new leaf $y$ while changing at most one vertex $x$'s leaf status), forcing the maximizer to be a spanning tree with $\ge \deg(v)$ leaves, so $\deg(v) \le \mathrm{Ls}(G)$.
3. **Conclusion**: Choosing $v$ attaining `MaxTemp G`, since $\deg(v) < |V|$ we have $i(G) \cdot \frac{\deg(v)}{|V| - \deg(v)} \le (|V| - \deg(v)) \cdot \frac{\deg(v)}{|V| - \deg(v)} = \deg(v) \le \mathrm{Ls}(G)$.

## Packaging & Verification
- **File**: `Bridge_WOWII_GraphConjecture3.lean`
- **SHA256**: `73c507a7a32d6ee14a4f6ac3f2189d78cb6ac3e0a4cca793a47f5a8f419799dc`
- **Packaging**: Canonical remote git `mathlib4` (`rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), `leanprover/lean4:v4.36.0`, zero local paths.
- **Verification**: Exit code `0`, zero warnings/errors, strictly Mathlib-only `LEAN_PATH`.
```
'WrittenOnTheWallII.GraphConjecture3.conjecture3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
