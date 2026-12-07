import Papers.arxiv_2510_19804.MainTheorems

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos707` (6 Unlinked Theorems)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/707.lean`, lines 66–166, and
`FormalConjecturesForMathlib/{Combinatorics/Basic,Data/ZMod/PerfectDifferenceSet}.lean`;
all 6 targets are **100% UNLINKED `sorry`**, zero `formal_proof` links, zero open PRs):

1. `Erdos707.erdos_707.variants.prime_power` (`@[category research solved, AMS 5 11]`)
2. `Erdos707.erdos_707.variants.prime` (`@[category research solved, AMS 5 11]`)
3. `Erdos707.erdos_707.variants.counterexample_prime` (`@[category research solved, AMS 5 11]`)
4. `Erdos707.erdos_707.variants.counterexample_mian_chowla` (`@[category research solved, AMS 5 11]`)
5. `Erdos707.erdos_707.variants.counterexample_hall` (`@[category research solved, AMS 5 11]`)
6. `Erdos707.erdos_707.variants.singer_construction` (`@[category textbook, AMS 5 11]`)

Source certified proof (`google-deepmind/formal-papers-2025`,
SHA `9723d7c647bd42b3c8f451f3913d535195da94a2`,
`arxiv/2510.19804/Papers/arxiv_2510_19804/MainTheorems.lean`,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  - `Papers.arxiv_2510_19804.not_isPerfectDifferenceSetMod_one_two_four_eight_prime`
  - `Papers.arxiv_2510_19804.not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen`
  - `Papers.arxiv_2510_19804.not_isPerfectDifferenceSetMod_shiftedHallSet`
  - `Papers.arxiv_2510_19804.isAddSidon_one_two_four_eight_nat`
  - `Papers.arxiv_2510_19804.isAddSidon_one_two_four_eight_thirteen_nat`
  - `Papers.arxiv_2510_19804.isAddSidon_shiftedHallSet_nat`
  - `Finset.exists_isDifferenceSet_planar_of_isPrimePow` (via `PaperLib`)
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).
-/

namespace LeanHarvest.Erdos707Bridge

open Function Set

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- Verbatim from `FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet.lean`. -/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

private lemma isSidon_of_isAddSidon {A : Set ℕ} (h : Set.IsAddSidon A) : IsSidon A := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  exact (Set.isAddSidon_iff.mp h) hi₁ hi₂ hj₁ hj₂ hsum

private lemma isPerfectDifferenceSetMod_image_natCast {B : Set ℕ} {n : ℕ}
    (hB : IsPerfectDifferenceSet B n) :
    Papers.arxiv_2510_19804.IsPerfectDifferenceSetMod ((Nat.cast : ℕ → ℤ) '' B) n := by
  rw [Papers.arxiv_2510_19804.isPerfectDifferenceSetMod_iff]
  refine ⟨?mapsTo, ?injOn, ?surjOn⟩
  · rintro ⟨x, y⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩
    have hab : a ≠ b := fun h => hne (congrArg Nat.cast h)
    have hmem := hB.mapsTo (x := (a, b)) ⟨ha, hb, hab⟩
    simpa only [Set.mem_ofPred_eq, Int.cast_natCast] using hmem
  · rintro ⟨x₁, y₁⟩ ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, rfl⟩, hne₁⟩
      ⟨x₂, y₂⟩ ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, rfl⟩, hne₂⟩ heq
    have hab₁ : a₁ ≠ b₁ := fun h => hne₁ (congrArg Nat.cast h)
    have hab₂ : a₂ ≠ b₂ := fun h => hne₂ (congrArg Nat.cast h)
    have heq' : ((a₁ : ZMod n) - (b₁ : ZMod n)) = ((a₂ : ZMod n) - (b₂ : ZMod n)) := by
      simpa only [Int.cast_natCast] using heq
    have hpair := hB.injOn (x₁ := (a₁, b₁)) ⟨ha₁, hb₁, hab₁⟩ (x₂ := (a₂, b₂)) ⟨ha₂, hb₂, hab₂⟩ heq'
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rfl
  · intro x hx
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hdiff⟩ := hB.surjOn hx
    refine ⟨((a : ℤ), (b : ℤ)),
      ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hab (Nat.cast_injective h)⟩, ?_⟩
    simpa only [Int.cast_natCast] using hdiff

/-- Verbatim statement of `Erdos707.erdos_707.variants.counterexample_prime` from
`FormalConjectures/ErdosProblems/707.lean` (unlinked `sorry`). -/
theorem erdos_707_variants_counterexample_prime (A : Set ℕ) (hA : A = {1, 2, 4, 8}) :
    Finite A ∧ IsSidon A ∧
    ∀ (B : Set ℕ) (p : ℕ),
      Nat.Prime p → A ⊆ B → ¬ IsPerfectDifferenceSet B (p ^ 2 + p + 1) := by
  subst hA
  refine ⟨Set.Finite.to_subtype (by simp),
    isSidon_of_isAddSidon Papers.arxiv_2510_19804.isAddSidon_one_two_four_eight_nat, ?_⟩
  intro B p hp hsub hB
  have hsub' : ({1, 2, 4, 8} : Set ℤ) ⊆ (Nat.cast : ℕ → ℤ) '' B := by
    have himg : ((Nat.cast : ℕ → ℤ) '' ({1, 2, 4, 8} : Set ℕ)) = ({1, 2, 4, 8} : Set ℤ) := by
      simp [Set.image_insert_eq]
    rw [← himg]
    exact Set.image_mono hsub
  exact Papers.arxiv_2510_19804.not_isPerfectDifferenceSetMod_one_two_four_eight_prime hp hsub'
    (isPerfectDifferenceSetMod_image_natCast hB)

/-- Verbatim statement of `Erdos707.erdos_707.variants.counterexample_mian_chowla` from
`FormalConjectures/ErdosProblems/707.lean` (unlinked `sorry`). -/
theorem erdos_707_variants_counterexample_mian_chowla (A : Set ℕ) (hA : A = {1, 2, 4, 8, 13}) :
    Finite A ∧ IsSidon A ∧
    ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬ IsPerfectDifferenceSet B n := by
  subst hA
  refine ⟨Set.Finite.to_subtype (by simp),
    isSidon_of_isAddSidon Papers.arxiv_2510_19804.isAddSidon_one_two_four_eight_thirteen_nat, ?_⟩
  intro B n hn hsub hB
  have hsub' : ({1, 2, 4, 8, 13} : Set ℤ) ⊆ (Nat.cast : ℕ → ℤ) '' B := by
    have himg : ((Nat.cast : ℕ → ℤ) '' ({1, 2, 4, 8, 13} : Set ℕ)) = ({1, 2, 4, 8, 13} : Set ℤ) := by
      simp [Set.image_insert_eq]
    rw [← himg]
    exact Set.image_mono hsub
  exact Papers.arxiv_2510_19804.not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen hn hsub'
    (isPerfectDifferenceSetMod_image_natCast hB)

/-- Verbatim statement of `Erdos707.erdos_707.variants.counterexample_hall` from
`FormalConjectures/ErdosProblems/707.lean` (unlinked `sorry`). -/
theorem erdos_707_variants_counterexample_hall (A : Set ℕ) (hA : A = {1, 3, 9, 10, 13}) :
    Finite A ∧ IsSidon A ∧
    ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬ IsPerfectDifferenceSet B n := by
  subst hA
  refine ⟨Set.Finite.to_subtype (by simp),
    isSidon_of_isAddSidon Papers.arxiv_2510_19804.isAddSidon_shiftedHallSet_nat, ?_⟩
  intro B n hn hsub hB
  have hsub' : ({1, 3, 9, 10, 13} : Set ℤ) ⊆ (Nat.cast : ℕ → ℤ) '' B := by
    have himg : ((Nat.cast : ℕ → ℤ) '' ({1, 3, 9, 10, 13} : Set ℕ)) = ({1, 3, 9, 10, 13} : Set ℤ) := by
      simp [Set.image_insert_eq]
    rw [← himg]
    exact Set.image_mono hsub
  exact Papers.arxiv_2510_19804.not_isPerfectDifferenceSetMod_shiftedHallSet hn hsub'
    (isPerfectDifferenceSetMod_image_natCast hB)

/-- Verbatim statement of `Erdos707.erdos_707.variants.prime_power` from
`FormalConjectures/ErdosProblems/707.lean` (unlinked `sorry`). -/
theorem erdos_707_variants_prime_power :
    (∀ (A : Set ℕ) (_h : A.Finite), IsSidon A →
      ∃ (B : Set ℕ) (p : ℕ), IsPrimePow p ∧ A ⊆ B ∧
        IsPerfectDifferenceSet B (p ^ 2 + p + 1)) ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have ⟨_, hSid, hNo⟩ := erdos_707_variants_counterexample_mian_chowla {1, 2, 4, 8, 13} rfl
  obtain ⟨B, p, _, hsub, hB⟩ := h {1, 2, 4, 8, 13} (by simp) hSid
  exact hNo B (p ^ 2 + p + 1) (by positivity) hsub hB

/-- Verbatim statement of `Erdos707.erdos_707.variants.prime` from
`FormalConjectures/ErdosProblems/707.lean` (unlinked `sorry`). -/
theorem erdos_707_variants_prime :
    (∀ (A : Set ℕ) (_h : A.Finite), IsSidon A →
      ∃ B : Set ℕ, ∃ p : ℕ, p.Prime ∧ A ⊆ B ∧
        IsPerfectDifferenceSet B (p ^ 2 + p + 1)) ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have ⟨_, hSid, hNo⟩ := erdos_707_variants_counterexample_prime {1, 2, 4, 8} rfl
  obtain ⟨B, p, hp, hsub, hB⟩ := h {1, 2, 4, 8} (by simp) hSid
  exact hNo B p hp hsub hB

/-- Verbatim statement of `Erdos707.erdos_707.variants.singer_construction` from
`FormalConjectures/ErdosProblems/707.lean` (unlinked `sorry`). -/
theorem erdos_707_variants_singer_construction (p : ℕ) (hp : IsPrimePow p) :
    ∃ (B : Set ℕ), IsPerfectDifferenceSet B (p ^ 2 + p + 1) ∧ B.ncard = p + 1 := by
  set v : ℕ := p ^ 2 + p + 1
  have hv0 : 0 < v := by positivity
  have : NeZero v := ⟨hv0.ne'⟩
  obtain ⟨D, hD⟩ := Finset.exists_isDifferenceSet_planar_of_isPrimePow hp
  have hpds_zmod : Papers.arxiv_2510_19804.IsAddPerfectDifferenceSet (D : Set (ZMod v)) := by
    rw [Papers.arxiv_2510_19804.finset_isAddPerfectDifferenceSet_coe_iff, ZMod.card v, hD.card]
    exact hD
  let B : Set ℕ := (ZMod.val : ZMod v → ℕ) '' (D : Set (ZMod v))
  refine ⟨B, ?_, ?_⟩
  · refine ⟨?mapsTo, ?injOn, ?surjOn⟩
    · rintro ⟨a, b⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩
      have hxy : x ≠ y := fun h => hne (congrArg ZMod.val h)
      have hmem := hpds_zmod.mapsTo (x := (x, y)) ⟨hx, hy, hxy⟩
      simpa only [Set.mem_ofPred_eq, ZMod.natCast_zmod_val] using hmem
    · rintro ⟨a₁, b₁⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨y₁, hy₁, rfl⟩, hne₁⟩
        ⟨a₂, b₂⟩ ⟨⟨x₂, hx₂, rfl⟩, ⟨y₂, hy₂, rfl⟩, hne₂⟩ heq
      have hxy₁ : x₁ ≠ y₁ := fun h => hne₁ (congrArg ZMod.val h)
      have hxy₂ : x₂ ≠ y₂ := fun h => hne₂ (congrArg ZMod.val h)
      have heq' : x₁ - y₁ = x₂ - y₂ := by
        simpa only [ZMod.natCast_zmod_val] using heq
      have hpair := hpds_zmod.injOn (x₁ := (x₁, y₁)) ⟨hx₁, hy₁, hxy₁⟩
        (x₂ := (x₂, y₂)) ⟨hx₂, hy₂, hxy₂⟩ heq'
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rfl
    · intro d hd
      obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hdiff⟩ := hpds_zmod.surjOn hd
      refine ⟨(x.val, y.val),
        ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h => hxy (ZMod.val_injective v h)⟩, ?_⟩
      simpa only [ZMod.natCast_zmod_val] using hdiff
  · rw [Set.ncard_image_of_injective _ (ZMod.val_injective v), Set.ncard_coe_finset, hD.card]

#print axioms erdos_707_variants_prime_power
#print axioms erdos_707_variants_prime
#print axioms erdos_707_variants_counterexample_prime
#print axioms erdos_707_variants_counterexample_mian_chowla
#print axioms erdos_707_variants_counterexample_hall
#print axioms erdos_707_variants_singer_construction

end LeanHarvest.Erdos707Bridge
