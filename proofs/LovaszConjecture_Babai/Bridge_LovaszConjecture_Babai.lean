import Papers.arxiv_2302_04255.LongestCycleHitting

/-!
# Bridge: `FormalConjectures/Wikipedia/LovaszConjecture.lean` (`lovasz_conjecture.variants.babai`)

Proves `LovaszConjecture.lovasz_conjecture.variants.babai` (Babai 1979: every finite connected
vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length at least $\sqrt{3n}$)
from `Papers.arxiv_2302_04255.babai_theorem` in
`google-deepmind/formal-papers-2023 :: arxiv/2302.04255`
(Matt DeVos, *Longer cycles in vertex transitive graphs*, `arXiv:2302.04255`).
-/

open SimpleGraph

namespace LovaszConjecture

variable {V : Type*}

/-- A graph is **vertex-transitive** if its automorphism group acts transitively on the
vertices: any vertex can be mapped to any other by a graph automorphism. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/--
**Babai (1979): long cycles in vertex-transitive graphs.**

Every finite connected vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length
at least $\sqrt{3n}$.
-/
theorem lovasz_conjecture.variants.babai
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : IsVertexTransitive G) (hcard : 3 ≤ Fintype.card V) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      Real.sqrt (3 * Fintype.card V) ≤ (c.length : ℝ) := by
  have hn : 3 ≤ Nat.card V := by
    simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨m, ⟨v, c, hc, hlen⟩, hsqrt⟩ :=
    Papers.arxiv_2302_04255.babai_theorem hconn htrans hn
  refine ⟨v, c, hc, ?_⟩
  simpa [hlen, Nat.card_eq_fintype_card] using hsqrt

end LovaszConjecture

#print axioms LovaszConjecture.lovasz_conjecture.variants.babai
