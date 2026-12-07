# Bridge Summary: `SimpleGraph.theorem1` (Erdős–Fajtlowicz–Staton 1991, Theorem 1) via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` (verified ZERO open PRs touching `theorem1`; PR `#8656` only proves `SimpleGraph.lemma3`)
- **Unlinked `research solved` theorem closed**:
  - `SimpleGraph.theorem1` (`@[category research solved, AMS 5]`, UNLINKED) — **Erdős–Fajtlowicz–Staton (1991), Theorem 1**: every connected triangle-free finite graph with `degreeSequenceMultiplicity G = 2` is bipartite, has `minDegree = 1`, and has a compact degree sequence (`HasCompactdegreeSequence G`).

## Upstream Hypergraph Hits (`PaperLib`, Lean `v4.36.0`, `axiom_tier = "clean"`)
- `PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability`:
  - `SimpleGraph.mantel_card_edgeFinset_le`: Mantel's theorem (`G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4`)
  - `SimpleGraph.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three`: non-bipartite triangle-free edge bound (`(n - 1)^2 / 4 + 1`)

## Proof Architecture
1. Order the `p` vertices by nondecreasing degree and partition `V = A ⊔ B` into the `a = ⌊p/2⌋` smallest-degree and `b = ⌈p/2⌉` largest-degree vertices.
2. Apply the partition degree-difference identity `∑_{v∈B} deg_G(v) + 2|E(G[A])| = ∑_{v∈A} deg_G(v) + 2|E(G[B])|` together with `SimpleGraph.mantel_card_edgeFinset_le` on `G[B]` and the 2-step growth lower bounds from `degreeSequenceMultiplicity G = 2` across all four residue classes `p mod 4`:
   - `p ≡ 1 (mod 4)` is ruled out by contradiction.
   - `p ≡ 0, 2, 3 (mod 4)` force equality everywhere: `|E(G[A])| = 0` (`A` is independent), `|E(G[B])| = ⌊b^2 / 4⌋`, and `HasCompactdegreeSequence G`.
3. Use `SimpleGraph.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three` (plus direct check for `b ≤ 3`) to establish the equality case of Mantel's theorem on `G[B]`: `G[B]` is complete bipartite with balanced parts of sizes `≤ ⌊(b + 1)/2⌋`.
4. Triangle-freeness prevents any vertex in `A` from having neighbors in both parts of `G[B]`, extending the 2-coloring to `G` (`G.IsBipartite`) and bounding every `u ∈ A` by `G.degree u ≤ ⌊(b + 1)/2⌋`, which forces `G.minDegree = 1`.

## Verification Result
- **Lean version**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (0 warnings, 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`)
- **Exact `#print axioms` output**:
```text
'SimpleGraph.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
```
