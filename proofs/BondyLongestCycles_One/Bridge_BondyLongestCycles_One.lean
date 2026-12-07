import Papers.arxiv_2211_16446.Conjectures

/-!
# Bridge: `FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean` (`bondy_conjecture.variants.one`)

Proves `Arxiv.«2606.03696».bondy_conjecture.variants.one` (the $k = 1$ Dirac case of Bondy's
conjecture: if $G$ is a finite $1$-connected simple graph with $\delta(G) \ge n/2$, then every
longest cycle $C$ leaves no path of positive order in $G - V(C)$) from
`Papers.arxiv_2211_16446.section1_item_a_dirac` in
`google-deepmind/formal-papers-2022 :: arxiv/2211.16446`
(Zhora Nikoghosyan, *A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung*,
`arXiv:2211.16446v1`).
-/

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

end SimpleGraph

open SimpleGraph

namespace Arxiv.«2606.03696»

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices that a walk does not touch. For a longest cycle `C` this set carries
the graph `G - V(C)` of the conjecture. -/
def offWalk {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

/--
The case $k = 1$ is Dirac's theorem. The condition reads $\delta(G) \geq n/2$, and no path in
$G - V(C)$ can hold a vertex, so a longest cycle covers every vertex.
-/
theorem bondy_conjecture.variants.one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 1) (hd : ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 1 := by
  let _ := ‹DecidableEq V›
  let _ := hP
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hG.1
  have hconn_ind : (G.induce ((∅ : Finset V) : Set V)ᶜ).Connected := hG.2 ∅ (by simp)
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hreach := hconn_ind.preconnected ⟨x, by simp⟩ ⟨y, by simp⟩
    exact hreach.map (SimpleGraph.Embedding.induce _).toHom
  have hvc : G.IsVertexConnected 1 := SimpleGraph.isVertexConnected_one.mpr ⟨hconn, hnt⟩
  have hnotacyc : ¬ G.IsAcyclic := fun hacyc => hacyc C hC
  have hext : G.extCircumference = G.circumference :=
    SimpleGraph.extCircumference_eq_circumference_of_not_isAcyclic hnotacyc
  let Ce : G.ExtCycle := SimpleGraph.ExtCycle.cycle C hC
  have hCe_long : Ce.IsLongest := by
    rw [SimpleGraph.ExtCycle.isLongest_iff, SimpleGraph.ExtCycle.order_cycle, hext, hlong]
  have hzero : (G.induce Ce.vertsᶜ).longestPathOrder = 0 :=
    Papers.arxiv_2211_16446.section1_item_a_dirac hvc hd hCe_long
  have hempty : IsEmpty (Ce.vertsᶜ : Set V) :=
    (SimpleGraph.longestPathOrder_eq_zero_iff (G.induce Ce.vertsᶜ)).mp hzero
  have hu : u.1 ∈ (Ce.vertsᶜ : Set V) := by
    change u.1 ∉ (SimpleGraph.ExtCycle.cycle C hC).verts
    rw [SimpleGraph.ExtCycle.verts_cycle, SimpleGraph.Walk.mem_verts_toSubgraph]
    exact u.2
  exact (hempty.false ⟨u.1, hu⟩).elim

end Arxiv.«2606.03696»

#print axioms Arxiv.«2606.03696».bondy_conjecture.variants.one
