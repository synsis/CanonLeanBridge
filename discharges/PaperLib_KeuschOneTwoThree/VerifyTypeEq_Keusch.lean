/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar

/-!
# Type-Equality Verification for `PaperLib.SimpleGraph.keusch_one_two_three`

Verifies kernel definitional equality between the discharged declarations in
`PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar` and the original
`@[megatheorem]` / `@[megatheorem_corollary]` signatures.
-/

namespace VerifyTypeEqKeusch

universe u

example :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.HasNoIsolatedEdge → G.HasVertexColoringWeighting 3 :=
  @PaperLib.SimpleGraph.keusch_one_two_three.{u}

example :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      G.HasNoIsolatedEdge → G.HasVertexColoringWeighting 3 :=
  @PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three.{u}

#print axioms PaperLib.SimpleGraph.keusch_one_two_three
#print axioms PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three

end VerifyTypeEqKeusch
