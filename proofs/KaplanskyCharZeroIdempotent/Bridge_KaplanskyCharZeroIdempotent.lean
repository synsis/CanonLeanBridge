import OAI.RingTheory.BassTrace.TorsionFree

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Kaplansky.idempotent_conjecture.variants.charZero`

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Wikipedia/Kaplansky.lean`, lines 80–115,
tagged `@[category research solved, AMS 16 20]`, unlinked `sorry`):

  theorem idempotent_conjecture.variants.charZero :
      ∀ (G : Type u) [Group G], (∀ g : G, IsOfFinOrder g → g = 1) →
        ∀ (R : Type v) [CommRing R] [IsDomain R] [CharZero R] (e : MonoidAlgebra R G),
          e ^ 2 = e → e = 0 ∨ e = 1

and its direct specialization to characteristic-zero fields (`idempotent_conjecture_of_charZero`,
using `Monoid.IsTorsionFree` from `FormalConjecturesForMathlib/GroupTheory/Torsion.lean`):

  theorem idempotent_conjecture_charZero_field
      (K : Type v) [Field K] [CharZero K]
      (G : Type u) [Group G] (hG : MonoidIsTorsionFree G)
      (a : MonoidAlgebra K G) (ha : IsIdempotentElem a) :
      a = 0 ∨ a = 1

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/RingTheory/BassTrace/TorsionFree.lean`, line 50):

  OAI.TorsionFreeBass.torsion_free_corollary
-/

namespace LeanHarvest.KaplanskyCharZeroIdempotentBridge

universe u v

/-- Verbatim from `FormalConjecturesForMathlib/GroupTheory/Torsion.lean`. -/
def MonoidIsTorsionFree (G : Type*) [Monoid G] : Prop :=
  ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g

/-- Verbatim universe-polymorphic statement of
`Kaplansky.idempotent_conjecture.variants.charZero` from
`FormalConjectures/Wikipedia/Kaplansky.lean` (unlinked `sorry`). -/
theorem idempotent_conjecture_variants_charZero :
    ∀ (G : Type u) [Group G], (∀ g : G, IsOfFinOrder g → g = 1) →
      ∀ (R : Type v) [CommRing R] [IsDomain R] [CharZero R] (e : MonoidAlgebra R G),
        e ^ 2 = e → e = 0 ∨ e = 1 :=
  fun G _ hG => (OAI.TorsionFreeBass.torsion_free_corollary G hG).2

/-- Closure of `Kaplansky.idempotent_conjecture` over every characteristic-zero field,
bridging `MonoidIsTorsionFree G` and `IsIdempotentElem a` (matching FC's
`Kaplansky.idempotent_conjecture_of_charZero`). -/
theorem idempotent_conjecture_charZero_field
    (K : Type v) [Field K] [CharZero K]
    (G : Type u) [Group G] (hG : MonoidIsTorsionFree G)
    (a : MonoidAlgebra K G) (ha : IsIdempotentElem a) :
    a = 0 ∨ a = 1 :=
  idempotent_conjecture_variants_charZero G
    (fun g hg => by_contra fun hne => hG g hne hg) K a (by rw [sq, ha])

#print axioms idempotent_conjecture_variants_charZero
#print axioms idempotent_conjecture_charZero_field

end LeanHarvest.KaplanskyCharZeroIdempotentBridge
