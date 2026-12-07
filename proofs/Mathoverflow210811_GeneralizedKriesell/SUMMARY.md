# Bridge Summary: `Mathoverflow210811_GeneralizedKriesell`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/Mathoverflow/210811.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via live `gh pr list -R google-deepmind/formal-conjectures --state open` queries for `"210811"`, `"kriesell"`, `"katona_soltesz_varga"`, `"IsMinimallyTough"`, and `"generalized_kriesell"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Mathoverflow210811.generalized_kriesell_conjecture_false` (`@[category research solved, AMS 5]`):
    `¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊`
- **Verbatim definitions reproduced**: `Mathoverflow210811.numComponents`, `Mathoverflow210811.IsTough`, `Mathoverflow210811.HasToughness`, `Mathoverflow210811.IsMinimallyTough`.

## Proof Architecture (Pure Mathlib `leanprover/lean4:v4.36.0`)
We construct the 10-vertex 4-regular circulant graph `circ10` on `ZMod 10` with generating set `{1, 4, 6, 9}` and prove it is minimally $(4/3)$-tough:
1. **4-connectivity (`circ10_numComponents_le_one_of_card_le_three`)**: By translation symmetry and explicit 4 internally vertex-disjoint paths for each non-adjacent difference `d ∈ {2, 3, 5, 7, 8}`, deleting at most 3 vertices leaves the graph connected.
2. **Component upper bounds (`circ10_numComponents_le_four`, `circ10_numComponents_le_three_of_card_le_five`)**: Every 4-vertex independent set in `circ10` has the property that every external vertex is adjacent to at least two of its vertices (`circ10_indep4_external_two_neighbors`). Hence `numComponents circ10 S ≤ 4` for all $S$, and whenever $|S| \le 5$ (so $|S^c| \ge 5$), any 4 vertices from 4 components have a 5th vertex in $S^c$ connecting two of them, forcing `numComponents circ10 S ≤ 3`. Combining these cases gives `IsTough circ10 (4 / 3)`.
3. **Exact toughness (`circ10_not_isTough_gt`)**: For $S_0 = \{0, 2, 5, 7\}$ ($|S_0| = 4$), vertices `1`, `6`, `3` lie in distinct components (`1` and `6` are isolated in `circ10 - S₀`), so $c(\mathrm{circ10} - S_0) \ge 3$ and no $t' > 4/3$ can satisfy `IsTough circ10 t'`.
4. **Edge-minimality (`circ10_isMinimallyTough`)**: Every edge is a translate of `s(0, 1)` or `s(0, 4)`. By isomorphism invariance (`isTough_iff_of_iso` + `circ10_del_translate_iso`), deleting `s(0, 1)` (witness $S_1 = \{2, 4, 5, 7, 9\}$, $|S_1| = 5$, $c \ge 4$) and deleting `s(0, 4)` (witness $S_4 = \{1, 3, 5, 6, 8\}$, $|S_4| = 5$, $c \ge 4$) both violate $(4/3)$-toughness since $\frac{4}{3} \cdot 4 = \frac{16}{3} > 5$.
5. **Contradiction**: Every vertex of `circ10` has degree $4$, whereas $\lceil 2 \cdot (4/3) \rceil_+ = 3 \ne 4$.

## Packaging & Verification
- **File**: `Bridge_Mathoverflow210811_GeneralizedKriesell.lean`
- **SHA256**: `201ab013782c69cd4186e0b488cfbb4a0943ad298ac71673da1bcd53d6d46406`
- **Packaging**: Canonical remote git `mathlib4` (`rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), `leanprover/lean4:v4.36.0`, zero local paths.
- **Verification**: Exit code `0`, zero warnings/errors, strictly Mathlib-only `LEAN_PATH`.
```
'Mathoverflow210811.generalized_kriesell_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```
