import Mathlib
import Papers.arxiv_2312_09999.Main

/-!
# Bridge: Dean's Conjecture for $k = 4$ (`Dean–Lesniak–Saito 1993`)

Proves `Arxiv.«2605.02731».dean_conjecture.variants.four` from
`FormalConjectures/Arxiv/2605.02731/DeanCycles.lean` using
`Papers.arxiv_2312_09999.card_edgeFinset_le_nat_of_not_hasCycleDivFour` from
`google-deepmind/formal-papers-2023` (`arxiv/2312.09999`, Ervin Győri, Binlong Li, Nika Salia,
Casey Tompkins, Kitti Varga, and Manran Zhu, *On graphs without cycles of length 0 modulo 4*,
J. Combin. Theory Ser. B).
-/

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

end SimpleGraph

open SimpleGraph

namespace Arxiv.«2605.02731»

/--
The case $k = 4$, proved by Dean, Lesniak and Saito [DeLeSa93].
-/
theorem dean_conjecture.variants.four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 4 ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, 4 ∣ m := by
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  by_contra hno
  have hno4 : ¬ Papers.arxiv_2312_09999.HasCycleDivFour G := by
    rintro ⟨v, c, hc, hdvd⟩
    exact hno ⟨c.length, ⟨v, c, hc, rfl⟩, hdvd⟩
  have hedge_le : G.edgeFinset.card ≤ 19 * (Fintype.card V - 1) / 12 :=
    Papers.arxiv_2312_09999.card_edgeFinset_le_nat_of_not_hasCycleDivFour G hno4
  have hsum_ge : 4 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 4 * Fintype.card V
        = ∑ _v : V, (4 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v :=
          Finset.sum_le_sum fun v _ ↦ le_trans hG (G.minDegree_le_degree v)
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

end Arxiv.«2605.02731»

#print axioms Arxiv.«2605.02731».dean_conjecture.variants.four
