import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Topology.MetricSpace.Congruence
import OAI.Combinatorics.EuclideanRamsey.Spherical

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos174` (Euclidean Ramsey Classification & Spherical Necessity)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/174.lean`):
  - `Erdos174.erdos_174` (`@[category research open, question value, AMS 5 52]`, unlinked `sorry`)
  - `Erdos174.erdos_174.variants.spherical` (`@[category research solved, AMS 5 52]`, unlinked `sorry`)

Source certified theorems (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`):
  - `OAI.EuclideanRamsey.classification_nonempty` (`lean/OAI/Combinatorics/EuclideanRamsey/Main.lean`)
  - `OAI.EuclideanRamsey.ramsey_cospherical` (`lean/OAI/Combinatorics/EuclideanRamsey/Spherical.lean`)

Note on environment: checked in Lean `v4.34.1` (Mathlib `d13f23b7...`, OpenAI's pinned environment;
target definitions and theorem statements ported verbatim from `formal-conjectures`).
-/

namespace LeanHarvest.Erdos174FullBridge

/-- Verbatim definition from `FormalConjectures/ErdosProblems/174.lean`. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

/-- Explicit non-circular characterization of Euclidean Ramsey sets in `ℝⁿ` via the
algebraic tensor-field criterion `OAI.EuclideanRamsey.FieldCriterion`:
a set `A ⊆ ℝⁿ` is Ramsey iff it is empty, or it is a finite nonempty set of `s > 0`
distinct points that is either a singleton (`s = 1`) or congruent to a full-dimensional
configuration `b : Fin s → ℝ^d` (`d ≥ 1`) satisfying `FieldCriterion b`. -/
def erdos_174_answer (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {A | A = ∅ ∨ ∃ s : ℕ, 0 < s ∧ ∃ a : Fin s → OAI.EuclideanRamsey.Space n,
    Function.Injective a ∧ Set.range a = A ∧
    (s = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → OAI.EuclideanRamsey.Space d,
      Function.Injective b ∧ OAI.EuclideanRamsey.Congruent a b ∧
      affineSpan ℝ (Set.range b) = ⊤ ∧ OAI.EuclideanRamsey.FieldCriterion b)}

/-- The empty set is `IsRamsey`. -/
lemma isRamsey_empty (n : ℕ) : IsRamsey (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨Set.finite_empty, fun k hk => ⟨0, fun _ => ?_⟩⟩
  refine ⟨fun x => False.elim x.2, ?_, ⟨0, by omega⟩, fun x => False.elim x.2⟩
  intro x
  exact False.elim x.2

/-- Interface transport: for any injective finite enumeration `a : Fin s → ℝⁿ`,
`Erdos174.IsRamsey (Set.range a)` is equivalent to `OAI.EuclideanRamsey.Ramsey a`. -/
lemma isRamsey_range_iff {s n : ℕ} (a : Fin s → OAI.EuclideanRamsey.Space n)
    (ha : Function.Injective a) :
    IsRamsey (Set.range a) ↔ OAI.EuclideanRamsey.Ramsey a := by
  constructor
  · rintro ⟨_, hR⟩ r hr
    obtain ⟨d, hd⟩ := hR r (by omega)
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨1, le_rfl, fun c => ?_⟩
      obtain ⟨p, hp_cong, _, _⟩ := hd (fun _ => ⟨0, by omega⟩)
      refine ⟨fun _ => 0, ?_, c 0, fun _ => rfl⟩
      intro i j
      have hdist0 : dist (a i) (a j) = dist (p ⟨a i, Set.mem_range_self i⟩)
          (p ⟨a j, Set.mem_range_self j⟩) :=
        congruent_iff_dist_eq.mp hp_cong ⟨a i, Set.mem_range_self i⟩ ⟨a j, Set.mem_range_self j⟩
      have hsub : p ⟨a i, Set.mem_range_self i⟩ = p ⟨a j, Set.mem_range_self j⟩ :=
        Subsingleton.elim _ _
      rw [hsub, dist_self] at hdist0
      rw [dist_self, hdist0]
    · refine ⟨d, Nat.pos_of_ne_zero hd0, fun c => ?_⟩
      obtain ⟨p, hp_cong, col, hcol⟩ := hd c
      refine ⟨fun i => p ⟨a i, Set.mem_range_self i⟩, ?_, col, fun i => hcol _⟩
      intro i j
      exact (congruent_iff_dist_eq.mp hp_cong
        ⟨a i, Set.mem_range_self i⟩ ⟨a j, Set.mem_range_self j⟩).symm
  · intro hR
    refine ⟨Set.finite_range a, fun k hk => ?_⟩
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨n, fun c => ⟨Subtype.val, Congruent.refl _, ⟨0, by decide⟩, fun _ => Subsingleton.elim _ _⟩⟩
    · obtain ⟨D, _, hD⟩ := hR k (by omega)
      refine ⟨D, fun c => ?_⟩
      obtain ⟨b, hb_cong, col, hcol⟩ := hD c
      let e : Fin s ≃ Set.range a := Equiv.ofInjective a ha
      refine ⟨fun x => b (e.symm x), ?_, col, fun x => hcol (e.symm x)⟩
      rw [congruent_iff_dist_eq]
      intro x y
      have hx : a (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
      have hy : a (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
      rw [← hx, ← hy]
      exact (hb_cong (e.symm x) (e.symm y)).symm

/-- Certified closure of `Erdos174.erdos_174.variants.spherical` (EGMRSS 1973):
every Euclidean Ramsey set in `ℝⁿ` is cospherical. -/
theorem erdos_174_spherical {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : IsRamsey A) : EuclideanGeometry.Cospherical A := by
  have : Fintype A := hA.1.fintype
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let a : Fin (Fintype.card A) → OAI.EuclideanRamsey.Space n := fun i => (e i).1
  have ha_inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have ha_range : Set.range a = A := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      simp [a]
  have hRa : OAI.EuclideanRamsey.Ramsey a :=
    (isRamsey_range_iff a ha_inj).mp (by rwa [ha_range])
  have hcosph := OAI.EuclideanRamsey.ramsey_cospherical a ha_inj hRa
  rwa [ha_range] at hcosph

/-- Certified closure of `Erdos174.erdos_174`:
exact characterization of Euclidean Ramsey sets in `ℝⁿ` via `erdos_174_answer`. -/
theorem erdos_174 (n : ℕ) :
    {A : Set (EuclideanSpace ℝ (Fin n)) | IsRamsey A} = erdos_174_answer n := by
  ext A
  simp only [Set.mem_ofPred_eq, erdos_174_answer]
  constructor
  · intro hA
    by_cases hne : A = ∅
    · exact Or.inl hne
    · right
      have : Fintype A := hA.1.fintype
      have hpos : 0 < Fintype.card A := by
        rw [Fintype.card_pos_iff]
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        exact ⟨⟨x, hx⟩⟩
      let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
      let a : Fin (Fintype.card A) → OAI.EuclideanRamsey.Space n := fun i => (e i).1
      have ha_inj : Function.Injective a := Subtype.val_injective.comp e.injective
      have ha_range : Set.range a = A := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [a]⟩
      have hRa : OAI.EuclideanRamsey.Ramsey a :=
        (isRamsey_range_iff a ha_inj).mp (by rwa [ha_range])
      exact ⟨Fintype.card A, hpos, a, ha_inj, ha_range,
        (OAI.EuclideanRamsey.classification_nonempty a hpos ha_inj).mp hRa⟩
  · rintro (rfl | ⟨s, hs, a, ha_inj, rfl, hcrit⟩)
    · exact isRamsey_empty n
    · exact (isRamsey_range_iff a ha_inj).mpr
        ((OAI.EuclideanRamsey.classification_nonempty a hs ha_inj).mpr hcrit)

end LeanHarvest.Erdos174FullBridge

#print axioms LeanHarvest.Erdos174FullBridge.erdos_174_spherical
#print axioms LeanHarvest.Erdos174FullBridge.erdos_174
