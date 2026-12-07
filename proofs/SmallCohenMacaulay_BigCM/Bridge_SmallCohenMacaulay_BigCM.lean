import PaperLib.RingTheory.BigCohenMacaulay.Andre

/-!
# Bridge: Existence of Balanced Big Cohen–Macaulay Modules

Proves `SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay` from
`FormalConjectures/Wikipedia/SmallCohenMacaulayModules.lean` (Conjecture 8 of Wikipedia's
Homological conjectures in commutative algebra; Hochster in equal characteristic, André [An18]
in mixed characteristic; also listed in `FormalConjectures/Subsets/FC100SolvedSet2.lean`),
using the unconditional proof of André's Balanced Big Cohen–Macaulay Theorem in
`PaperLib.RingTheory.BigCohenMacaulay.Andre` (`IsLocalRing.exists_isBalancedBigCohenMacaulay`).

Note: `FormalConjecturesForMathlib.RingTheory.{SystemOfParameters,CohenMacaulayModule}` defines
`IsLocalRing.IsSystemOfParameters` and `Module.IsBalancedBigCohenMacaulay`, whose root names
collide with the definitions of the same names in `PaperLib.RingTheory.BigCohenMacaulay`.
We reproduce the `FormalConjecturesForMathlib` structures verbatim inside `namespace
FormalConjectures` so both definitions coexist cleanly without shadowing, and prove the exact
verbatim theorem `SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay`.
-/

namespace FormalConjectures

namespace IsLocalRing

open _root_.IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R]

/--
Verbatim from `FormalConjecturesForMathlib/RingTheory/SystemOfParameters.lean`.
A *system of parameters* of a local ring `R` is a list of `ringKrullDim R` elements of `R`
generating an ideal whose radical is the maximal ideal.
-/
structure IsSystemOfParameters (rs : List R) : Prop where
  /-- A system of parameters has `ringKrullDim R` elements. -/
  length_eq : (rs.length : WithBot ℕ∞) = ringKrullDim R
  /-- A system of parameters generates an ideal with radical the maximal ideal. -/
  radical_eq : (Ideal.ofList rs).radical = maximalIdeal R

end IsLocalRing

namespace Module

open _root_.IsLocalRing (maximalIdeal)
open FormalConjectures.IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (M : Type*) [AddCommGroup M] [Module R M]

/--
Verbatim from `FormalConjecturesForMathlib/RingTheory/CohenMacaulayModule.lean`.
A *balanced big Cohen-Macaulay module* over a local ring `R` is an `R`-module `M`, not necessarily
finitely generated, with `m • M ≠ M` and such that every system of parameters of `R` is a regular
sequence on `M`.
-/
structure IsBalancedBigCohenMacaulay : Prop where
  /-- The maximal ideal does not act by the identity on the module. -/
  smul_top_ne_top : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤
  /-- Every system of parameters of `R` is a regular sequence on `M`. -/
  isRegular : ∀ rs, IsSystemOfParameters R rs → RingTheory.Sequence.IsRegular M rs

end Module

end FormalConjectures

namespace SmallCohenMacaulayModules

open FormalConjectures.Module

universe u

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/--
**Existence of balanced big Cohen-Macaulay modules.** Every Noetherian local ring has a balanced
big Cohen-Macaulay module: conjecture 8 of the Wikipedia list, and Theorem CMM of [Ho17]. Proved
by Hochster in equal characteristic [Ho75a], and, using perfectoid methods, by André in mixed
characteristic [An18].
-/
theorem exists_isBalancedBigCohenMacaulay :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W), IsBalancedBigCohenMacaulay R W := by
  obtain ⟨W, hAdd, hMod, hBCM⟩ := _root_.IsLocalRing.exists_isBalancedBigCohenMacaulay R
  refine ⟨W, hAdd, hMod, ?_⟩
  rw [_root_.Module.isBalancedBigCohenMacaulay_iff] at hBCM
  rcases hBCM with ⟨hNoeth, hne, hreg⟩
  refine ⟨hne, fun rs hrs ↦ hreg rs ?_⟩
  exact (_root_.IsLocalRing.isListSystemOfParameters_iff_ofList rs).mpr
    ⟨hNoeth, hrs.radical_eq, hrs.length_eq⟩

end SmallCohenMacaulayModules

#print axioms SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay
