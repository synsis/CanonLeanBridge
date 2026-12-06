import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Topology.MetricSpace.Congruence
import OAI.Combinatorics.SphericalRamsey.Main

/-!
# Certified Cross-Repo Bridge: Refutation of Graham's Spherical Ramsey Conjecture (`Erdos174`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/174.lean`):
  - `Erdos174.erdos_174.variants.graham` (`@[category research open, AMS 5 52]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/SphericalRamsey/Main.lean`):
  - `OAI.GrahamSpherical.full_main : OAI.GrahamSpherical.Specification.FullAuthoredResult`

Note on environment: checked in Lean `v4.34.1` (Mathlib `d13f23b7...`, OpenAI's pinned environment;
target definitions and theorem statement ported verbatim from `formal-conjectures`).
-/

namespace LeanHarvest.Erdos174GrahamRefutationBridge

/-- Verbatim definition from `FormalConjectures/ErdosProblems/174.lean`. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

/-- Interface transport: `Congruent Subtype.val p` on a subset `A ⊆ ℝⁿ` is equivalent
to `Isometry p` on the subtype `A`. -/
lemma isometry_of_congruent {n d : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {p : A → EuclideanSpace ℝ (Fin d)}
    (hp : Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p) :
    Isometry p := by
  intro x y
  exact (congruent_iff_edist_eq.mp hp x y).symm

/-- A set of `ncard = 12` points in `ℝ²` cannot admit a congruent map into `ℝ⁰`
because `ℝ⁰` is a subsingleton while any congruent map is injective. -/
lemma not_congruent_to_zero {A : Set (EuclideanSpace ℝ (Fin 2))} (hcard : A.ncard = 12)
    (p : A → EuclideanSpace ℝ (Fin 0))
    (hp : Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin 2))) p) : False := by
  have hinj : Function.Injective p := (isometry_of_congruent hp).injective
  have hsub : A.Subsingleton := by
    intro x hx y hy
    have hEq : (⟨x, hx⟩ : A) = ⟨y, hy⟩ := hinj (Subsingleton.elim _ _)
    exact congrArg Subtype.val hEq
  have hle : A.ncard ≤ 1 := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hEq : A = {x} := Set.Subset.antisymm
        (fun y hy => Set.mem_singleton_iff.mpr (hsub hy hx))
        (Set.singleton_subset_iff.mpr hx)
      rw [hEq, Set.ncard_singleton]
  omega

/-- The 12-point spherical witness of `OAI.GrahamSpherical` is finite, cospherical,
and not `IsRamsey` in the exact sense of `FormalConjectures/ErdosProblems/174.lean`. -/
theorem witness_counterexample :
    OAI.GrahamSpherical.witness.Finite ∧
    EuclideanGeometry.Cospherical OAI.GrahamSpherical.witness ∧
    ¬ IsRamsey OAI.GrahamSpherical.witness := by
  obtain ⟨hcard, hsphere, havoid, _⟩ := OAI.GrahamSpherical.full_main
  have hfin : OAI.GrahamSpherical.witness.Finite :=
    Set.finite_range OAI.GrahamSpherical.vertex
  have hcosph : EuclideanGeometry.Cospherical OAI.GrahamSpherical.witness :=
    ⟨0, 1, fun x hx => by simpa [Metric.mem_sphere] using hsphere hx⟩
  refine ⟨hfin, hcosph, ?_⟩
  intro hRam
  obtain ⟨d, hd⟩ := hRam.2 50 (by decide)
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨p, hp, _, _⟩ := hd (fun _ => 0)
    exact not_congruent_to_zero hcard p hp
  · obtain ⟨color, hno⟩ := havoid d (Nat.pos_of_ne_zero hd0)
    obtain ⟨p, hp, i, hi⟩ := hd color
    exact hno ⟨p, isometry_of_congruent hp, i, hi⟩

/-- Certified refutation of `Erdos174.erdos_174.variants.graham` (Graham's conjecture that
every finite spherical set in `ℝⁿ` is Euclidean Ramsey). -/
theorem not_erdos_174_graham :
    ¬ (∀ {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))),
      A.Finite → EuclideanGeometry.Cospherical A → IsRamsey A) := by
  intro hGraham
  obtain ⟨hfin, hcosph, hnot⟩ := witness_counterexample
  exact hnot (hGraham OAI.GrahamSpherical.witness hfin hcosph)

end LeanHarvest.Erdos174GrahamRefutationBridge

#print axioms LeanHarvest.Erdos174GrahamRefutationBridge.witness_counterexample
#print axioms LeanHarvest.Erdos174GrahamRefutationBridge.not_erdos_174_graham
