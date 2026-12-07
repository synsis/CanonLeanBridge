import Papers.arxiv_2303_02611.Main

/-!
# Bridge: google-deepmind/formal-papers-2023 (`arxiv/2303.02611`) -> FormalConjectures/Paper/OneTwoThreeConjecture

This file reproduces verbatim all definitions and target theorem statements from
`FormalConjectures/Paper/OneTwoThreeConjecture.lean` and proves:
- `OneTwoThreeConjecture.one_two_three_conjecture` (`[category research solved, AMS 5]`, UNLINKED!)
- `OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_five` (corollary)
- `OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_thirty` (corollary)

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open SimpleGraph Finset

namespace OneTwoThreeConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

-- ============================================================================
-- Verbatim definitions from FormalConjectures/Paper/OneTwoThreeConjecture.lean
-- ============================================================================

def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

def IsVertexColouringWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → weightedDegree G w u ≠ weightedDegree G w v

def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

-- ============================================================================
-- Bridge lemmas between FormalConjectures and Papers.arxiv_2303_02611
-- ============================================================================

private lemma hasNoIsolatedEdge_of_noIsolatedEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolatedEdge G) :
    G.HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_three_le_degree_add]
  intro u v huv
  have hu : 1 ≤ G.degree u := huv.degree_pos_left
  have hv : 1 ≤ G.degree v := huv.degree_pos_right
  rcases hG u v huv with hu2 | hv2 <;> omega

private lemma weightedDegree_eq_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.EdgeLabeling ℕ) (v : V) :
    weightedDegree G (fun e => if h : e ∈ G.edgeSet then ω ⟨e, h⟩ else 0) v =
      ∑ u ∈ (G.neighborFinset v).attach,
        ω ⟨s(v, u.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.1).mp u.2)⟩ := by
  unfold weightedDegree
  symm
  refine Finset.sum_nbij (fun u => s(v, u.1)) ?_ ?_ ?_ ?_
  · intro u _
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.1).mp u.2), Sym2.mem_mk_left v u.1⟩
  · intro u₁ _ u₂ _ h
    apply Subtype.ext
    have := (Sym2.eq_iff.mp h)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 ((G.mem_neighborFinset v u₂.1).mp u₂.2).ne
  · intro e he
    have he' := Finset.mem_coe.mp he
    rw [SimpleGraph.mem_incidenceFinset] at he'
    rcases he' with ⟨he_edge, hv_mem⟩
    rcases Sym2.mem_iff_exists.mp hv_mem with ⟨u, rfl⟩
    have huv : G.Adj v u := G.mem_edgeSet.mp he_edge
    exact ⟨⟨u, (G.mem_neighborFinset v u).mpr huv⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _), rfl⟩
  · intro u _
    have hmem : s(v, u.1) ∈ G.edgeSet := G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.1).mp u.2)
    simp [hmem]

-- ============================================================================
-- Target theorems (verbatim signatures from FormalConjectures)
-- ============================================================================

theorem one_two_three_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G →
      ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 3) ∧
        IsVertexColouringWeighting G w := by
  intro V _ _ G _ hG
  have hno : G.HasNoIsolatedEdge := hasNoIsolatedEdge_of_noIsolatedEdge G hG
  have hnoK2 : ∀ C : G.ConnectedComponent,
      ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin 2)) :=
    SimpleGraph.hasNoIsolatedEdge_iff_forall_component_not_iso_completeGraph_fin2.mp hno
  obtain ⟨ω, hbdd, hcol⟩ := Papers.arxiv_2303_02611.exists_edgeWeighting_sum_neighborFinset G hnoK2
  refine ⟨fun e => if h : e ∈ G.edgeSet then ω ⟨e, h⟩ else 0, ?_, ?_⟩
  · intro e he
    have hmem : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    simpa [hmem] using hbdd ⟨e, hmem⟩
  · intro u v huv
    rw [weightedDegree_eq_sum_neighborFinset, weightedDegree_eq_sum_neighborFinset]
    exact hcol huv

theorem one_two_three_conjecture.variants.one_to_five
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolatedEdge G) :
    ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 5) ∧
      IsVertexColouringWeighting G w := by
  obtain ⟨w, hbdd, hcol⟩ := one_two_three_conjecture G hG
  exact ⟨w, fun e he => ⟨(hbdd e he).1, le_trans (hbdd e he).2 (by decide)⟩, hcol⟩

theorem one_two_three_conjecture.variants.one_to_thirty
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolatedEdge G) :
    ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 30) ∧
      IsVertexColouringWeighting G w := by
  obtain ⟨w, hbdd, hcol⟩ := one_two_three_conjecture G hG
  exact ⟨w, fun e he => ⟨(hbdd e he).1, le_trans (hbdd e he).2 (by decide)⟩, hcol⟩

end OneTwoThreeConjecture

#print axioms OneTwoThreeConjecture.one_two_three_conjecture
#print axioms OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_five
#print axioms OneTwoThreeConjecture.one_two_three_conjecture.variants.one_to_thirty
