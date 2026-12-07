import OAI.RingTheory.DirectFiniteness.FinitelyPresented

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Kaplansky.direct_finiteness_conjecture`

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Wikipedia/Kaplansky.lean`, lines 205–221,
both tagged `@[category research solved, AMS 16 20]`, both unlinked `sorry`):

  theorem direct_finiteness_conjecture :
      ¬ ∀ (K : Type) [Field K] (G : Type) [Group G],
        IsDedekindFiniteMonoid (MonoidAlgebra K G)

  theorem direct_finiteness_conjecture.variants.char_two :
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
        ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
          ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/RingTheory/DirectFiniteness/FinitelyPresented.lean`, line 32):

  OAI.KaplanskyCounterexample.finitelyPresented_counterexample :
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
        ∃ (G : Type) (_ : Group G) (_ : Group.IsFinitelyPresented G),
          (∃ (ℓ : ℕ) (_ : ℓ.Prime) (_ : Odd ℓ) (g : G), orderOf g = ℓ) ∧
          ∃ a_out b_out : MonoidAlgebra K G, a_out * b_out = 1 ∧ b_out * a_out ≠ 1
-/

namespace LeanHarvest.KaplanskyDirectFinitenessBridge

/-- Every finitely presented group is finitely generated. -/
private lemma fg_of_isFinitelyPresented {G : Type*} [Group G]
    [hFP : Group.IsFinitelyPresented G] : Group.FG G := by
  classical
  obtain ⟨n, φ, hφ, _⟩ := hFP.out
  refine ⟨⟨Finset.univ.image (fun i : Fin n => φ (FreeGroup.of i)), ?_⟩⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, rfl⟩ := hφ g
  refine FreeGroup.induction_on w (by simp) (fun i => ?_)
    (fun i hi => by simpa [map_inv] using inv_mem hi)
    (fun x y hx hy => by simpa [map_mul] using mul_mem hx hy)
  exact Subgroup.subset_closure (by simp)

/-- Verbatim statement of `Kaplansky.direct_finiteness_conjecture.variants.char_two`
from `FormalConjectures/Wikipedia/Kaplansky.lean` (unlinked `sorry`). -/
theorem direct_finiteness_conjecture_variants_char_two :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
        ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1 := by
  obtain ⟨K, hField, hFin, hChar, G, hGrp, hFP, _, a, b, hab, hba⟩ :=
    OAI.KaplanskyCounterexample.finitelyPresented_counterexample
  exact ⟨K, hField, hFin, hChar, G, hGrp, fg_of_isFinitelyPresented, a, b, hab, hba⟩

/-- Verbatim statement of `Kaplansky.direct_finiteness_conjecture`
from `FormalConjectures/Wikipedia/Kaplansky.lean` (unlinked `sorry`). -/
theorem direct_finiteness_conjecture :
    ¬ ∀ (K : Type) [Field K] (G : Type) [Group G],
      IsDedekindFiniteMonoid (MonoidAlgebra K G) := by
  intro hall
  obtain ⟨K, _, _, _, G, _, _, a, b, hab, hba⟩ :=
    direct_finiteness_conjecture_variants_char_two
  exact hba ((isDedekindFiniteMonoid_iff _).mp (hall K G) hab)

#print axioms direct_finiteness_conjecture_variants_char_two
#print axioms direct_finiteness_conjecture

end LeanHarvest.KaplanskyDirectFinitenessBridge
