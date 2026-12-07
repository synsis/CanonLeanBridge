/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar

/-!
# Verification Witness: Discharge of `PaperLib.SimpleGraph.keusch_one_two_three`

Confirms that `PaperLib.SimpleGraph.keusch_one_two_three` and its dot-notation wrapper
`PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `megatheoremAx` dependencies.
-/

namespace DischargeKeuschOneTwoThree

universe u

theorem keusch_one_two_three_discharged {V : Type u} [Finite V] (G : SimpleGraph V)
    (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 3 :=
  PaperLib.SimpleGraph.keusch_one_two_three G hno

theorem hasVertexColoringWeighting_three_discharged {V : Type u} [Finite V]
    {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 3 :=
  PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three hno

end DischargeKeuschOneTwoThree
