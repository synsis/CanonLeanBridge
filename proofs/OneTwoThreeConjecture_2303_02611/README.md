# Verified Bridge: `google-deepmind/formal-papers-2023` (`arxiv/2303.02611`) → `FormalConjectures/Paper/OneTwoThreeConjecture`

## Target Statements Closed
- **FormalConjectures File**: `FormalConjectures/Paper/OneTwoThreeConjecture.lean` (`namespace OneTwoThreeConjecture`)
- **HEADLINE UNLINKED `research solved` Theorem Closed (0 open PRs)**:
  1. `OneTwoThreeConjecture.one_two_three_conjecture` (`@[category research solved, AMS 5]`):
     Every finite simple graph with no isolated edge admits a `{1, 2, 3}`-edge-weighting whose incident-edge weighted degrees properly color adjacent vertices (Keusch 2024, *JCTB* 166).
- **Immediate Corollaries Verified Verbatim**:
  2. `OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_five` (weights in `{1, …, 5}`)
  3. `OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_thirty` (weights in `{1, …, 30}`)

## Upstream Proof Source
- **Repository**: `https://github.com/google-deepmind/formal-papers-2023` (`arxiv/2303.02611`, Lean `v4.36.0`, `PaperLib` + `TauCeti` + `Mathlib`)
- **Paper**: Ralph Keusch, *A solution to the 1-2-3 conjecture* (`arXiv:2303.02611`, *J. Combin. Theory Ser. B* 166, 2024)
- **Upstream Declarations**:
  - `Papers.arxiv_2303_02611.exists_edgeWeighting_sum_neighborFinset` (`Main.lean`)
  - `SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_three_le_degree_add` & `hasNoIsolatedEdge_iff_forall_component_not_iso_completeGraph_fin2` (`PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring`)
- **Audit**: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 megatheorem axioms.

## Bridge Architecture & Our Contribution
```
NoIsolatedEdge G  (∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v)
  │  hasNoIsolatedEdge_of_noIsolatedEdge
  ▼
G.HasNoIsolatedEdge  ──▶  ∀ C, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin 2))
  │  Papers.arxiv_2303_02611.exists_edgeWeighting_sum_neighborFinset
  ▼
ω : G.EdgeLabeling ℕ with 1 ≤ ω e ≤ 3 and neighborFinset sums distinguishing adjacent vertices
  │  extend to w : Sym2 V → ℕ := fun e => if h : e ∈ G.edgeSet then ω ⟨e, h⟩ else 0
  │  weightedDegree_eq_sum_neighborFinset  (bijection u ↦ s(v, u) between neighborFinset v and incidenceFinset v)
  ▼
OneTwoThreeConjecture.one_two_three_conjecture
  ├──▶ one_two_three_conjecture.variants.one_to_five
  └──▶ one_two_three_conjecture.variants.one_to_thirty
```

## Kernel Verification
- **Command**: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_OneTwoThreeConjecture.lean`
- **Exit Code**: `0` (zero warnings)
- **Exact `#print axioms` Output**:
```
'OneTwoThreeConjecture.one_two_three_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_thirty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
