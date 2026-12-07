import Mathlib
import Papers.arxiv_2202_05557.Main

/-!
# Bridge: Gyárfás–Sumner Conjecture for Trees of Radius Two (`Kierstead–Penrice 1994`)

Proves `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two` from
`FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean` using `Papers.arxiv_2202_05557.kierstead`
from `google-deepmind/formal-papers-2022` (`arxiv/2202.05557`, Alex Scott and Paul Seymour,
*Polynomial bounds for chromatic number. V. Excluding a tree of radius two and a complete
multipartite graph*, J. Combin. Theory Ser. B **164** (2024), 483–501).
-/

open SimpleGraph

namespace GyarfasSumnerConjecture

/-- A class of graphs given by a forbidden induced subgraph `T` is **χ-bounded by `f`** if every
finite graph `G` with no induced copy of `T` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/--
**Trees of radius two (Kierstead–Penrice 1994).**

Every tree of radius at most $2$ (i.e. with a vertex within distance $2$ of every other vertex)
specifies a $\chi$-bounded class.

*Reference:* [KP94].
-/
theorem gyarfas_sumner_conjecture.variants.radius_two
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (hrad : ∃ c : W, ∀ w : W, T.dist c w ≤ 2) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy T f := by
  obtain ⟨c, hc⟩ := hrad
  have hrad_le : T.radius ≤ 2 := by
    refine le_trans (SimpleGraph.radius_le_eccent (G := T) (u := c)) ?_
    rw [SimpleGraph.eccent]
    refine iSup_le fun w ↦ ?_
    have hreach : T.Reachable c w := hT.1.preconnected c w
    have hfin : T.edist c w ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
    have hdist : T.edist c w = (T.dist c w : ℕ∞) := by
      rw [SimpleGraph.dist, ENat.natCast_toNat hfin]
    rw [hdist]
    exact_mod_cast hc w
  obtain ⟨f, hf⟩ := Papers.arxiv_2202_05557.kierstead hT hrad_le
  refine ⟨f, fun {V} _ _ G _ hfree ↦ ?_⟩
  exact hf V G hfree

end GyarfasSumnerConjecture

#print axioms GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two
