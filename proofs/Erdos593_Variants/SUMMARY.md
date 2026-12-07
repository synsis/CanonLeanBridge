# Erdos593_Variants — Erdős Problem 593 Variants (Obligatory Hypergraphs & Bipartite Graphs)

## Targets (3 zero-PR `research solved` theorems)
- **File**: `FormalConjectures/ErdosProblems/593.lean`
- **Theorems**:
  1. `Erdos593.erdos_593.variants.common_pair_not_obligatory` (`@[category research solved, AMS 5]`)
  2. `Erdos593.erdos_593.variants.two_colorable_implies_obligatory` (`@[category research solved, question, AMS 5]`)
  3. `Erdos593.erdos_593.variants.graph_case_bipartite_obligatory` (`@[category research solved, question, AMS 5]`)
- **Open PRs**: 0 for all three variants (verified via live `gh pr list --state open --search`; PR `#8045` only touches the main open conjecture `erdos_593`, not any of these variants).

## Upstream Source
- **Pure Mathlib** (`https://github.com/leanprover-community/mathlib4.git`, `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), self-contained proofs.

## Proof Summary
1. **`common_pair_not_obligatory` & `two_colorable_implies_obligatory`**:
   - Constructs the linear 3-uniform triangle hypergraph `triHypergraph` on ordered pairs of `GroundX = Set (Set (ℕ × ℕ))` (under `WellOrderingRel`).
   - Any two distinct edges share at most one vertex (since any two distinct pairs in a triangle recover all three base vertices `{a, b, c}`), so `commonPair` (`{0,1,2}`, `{0,1,3}`) does not appear in `triHypergraph`.
   - Proves `ℵ₀ < triHypergraph.chromaticCardinal` via a self-contained well-founded Erdős–Rado tree argument: if `PairV → ℕ` had no monochromatic triangle, coding each vertex by the ordered-color relation on its well-founded ancestors yields an injection `Set (Set (ℕ × ℕ)) → Set (ℕ × ℕ)`, contradicting `Function.cantor_injective`.
   - Combining with `commonPair_isTwoColorable` refutes `two_colorable_implies_obligatory`.
2. **`graph_case_bipartite_obligatory` (Erdős–Galvin–Hajnal [EGH75] / Erdős–Hajnal 1966)**:
   - Proves by strong well-founded induction on `#V = κ` that for any `m ≥ 1`, if every `m`-subset of vertices in `G` has only finitely many common neighbors, then `G` admits a proper `ULift ℕ`-coloring (hence `G.chromaticCardinal ≤ ℵ₀`).
   - For `κ > ℵ₀`, enumerates `V` via `κ.ord.ToType`, builds a continuous transfinite chain `C α` closed under `m`-common-neighbors with `#(C α) < κ`, colors each layer `D α = C α \ prev α` locally via IH in `ULift ℕ`, and greedily assigns a second coordinate in `Fin m` by transfinite recursion avoiding the `< m` neighbors of each `x ∈ D α` in `prev α`.
   - Contrapositively, `ℵ₀ < G.chromaticCardinal` yields an `m`-set `A` with infinitely many common neighbors, embedding `K_{m, |W₁|}` and hence every finite bipartite graph `F`.

## Verification
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Result**: Exit `0`, 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms, 0 `native_decide`
- **Axioms**:
  ```
  'Erdos593.erdos_593.variants.common_pair_not_obligatory' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos593.erdos_593.variants.two_colorable_implies_obligatory' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos593.erdos_593.variants.graph_case_bipartite_obligatory' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
