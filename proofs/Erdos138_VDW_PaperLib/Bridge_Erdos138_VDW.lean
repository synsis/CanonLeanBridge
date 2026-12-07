import PaperLib.Dynamics.NilfactorGowers.Szemeredi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bridge: PaperLib (`Dynamics.szemeredi_finitary`) -> FormalConjectures/ErdosProblems/138

This file reproduces verbatim the definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`,
`ContainsMonoAPofLength` (from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`),
`monoAP_guarantee_set`, and the unlinked `research solved` theorem statement
`Erdos138.monoAP_guarantee_set_nonempty` (Van der Waerden's Theorem) from
`FormalConjectures/ErdosProblems/138.lean` (zero open PRs touching `monoAP_guarantee_set_nonempty`!).

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

-- ============================================================================
-- Verbatim definitions from FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean
-- ============================================================================

section APDefs

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def ContainsMonoAPofLength {κ : Type} [Finite κ] {M : Set α}
    (coloring : M → κ) (k : ℕ) : Prop :=
  ∃ c : κ, ∃ ap : Set M, ((·.1) '' ap).IsAPOfLength k ∧
    ∀ m ∈ ap, coloring m = c

end APDefs

-- ============================================================================
-- Target definitions & theorem (verbatim from FormalConjectures/ErdosProblems/138.lean)
-- ============================================================================

open Nat Filter

namespace Erdos138

def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k }

/--
Asserts that for any number of colors `r` and any progression length `k`, there
always exists some number `N` large enough to guarantee a monochromatic arithmetic progression.
In other words, the set `monoAP_guarantee_set` is non-empty. This is the fundamental existence
result that allows for the definition of the van der Waerden numbers.
-/
theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨1, fun coloring => ?_⟩
    exact (coloring ⟨1, by simp⟩).elim0
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, fun _ => ⟨⟨0, hr_pos⟩, ∅, ?_, fun _ h => h.elim⟩⟩
    refine ⟨0, 1, ?_, ?_⟩
    · simp
    · ext x; simp
  obtain ⟨N₀, hN₀⟩ := Dynamics.szemeredi_finitary k (δ := (1 : ℝ) / (r : ℝ)) (by positivity)
  let N := max N₀ 1
  refine ⟨N, fun coloring => ?_⟩
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let classFinset (c : Fin r) : Finset ℕ :=
    (Finset.range N).filter fun x =>
      ∃ h : x + 1 ∈ Finset.Icc 1 N, coloring ⟨x + 1, h⟩ = c
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint classFinset := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [classFinset, Finset.mem_filter] at hx₁ hx₂
    obtain ⟨h1, hc1⟩ := hx₁.2
    obtain ⟨h2, hc2⟩ := hx₂.2
    exact hne (hc1.symm.trans hc2)
  have hunion : (Finset.univ : Finset (Fin r)).biUnion classFinset = Finset.range N := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, classFinset, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      have hmem : x + 1 ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      exact ⟨coloring ⟨x + 1, hmem⟩, hx, hmem, rfl⟩
  have hsum : ∑ c : Fin r, (classFinset c).card = N := by
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_range]
  have hex_c : ∃ c : Fin r, (1 : ℝ) / (r : ℝ) * (N : ℝ) ≤ ((classFinset c).card : ℝ) := by
    by_contra! hall
    have hlt : ∑ c : Fin r, ((classFinset c).card : ℝ) < ∑ _c : Fin r, (1 : ℝ) / (r : ℝ) * (N : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩) fun c _ => hall c
    have hsumR : ∑ c : Fin r, ((classFinset c).card : ℝ) = (N : ℝ) := by exact_mod_cast hsum
    have hrhs : ∑ _c : Fin r, (1 : ℝ) / (r : ℝ) * (N : ℝ) = (N : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hr]
    linarith
  obtain ⟨c, hc⟩ := hex_c
  obtain ⟨a, d, hd_pos, hAP⟩ := hN₀ N hN_ge (classFinset c) (Finset.filter_subset _ _) hc
  have hmem_Icc : ∀ i < k, a + 1 + i * d ∈ Finset.Icc 1 N := fun i hi => by
    have hmem := hAP i hi
    simp only [classFinset, Finset.mem_filter, Finset.mem_range] at hmem
    simp only [Finset.mem_Icc]
    omega
  have hcol_eq : ∀ i (hi : i < k), coloring ⟨a + 1 + i * d, hmem_Icc i hi⟩ = c := fun i hi => by
    have hmem := hAP i hi
    simp only [classFinset, Finset.mem_filter] at hmem
    obtain ⟨h1, hc1⟩ := hmem.2
    have hpt : (⟨a + 1 + i * d, hmem_Icc i hi⟩ : {x // x ∈ Finset.Icc 1 N}) =
        ⟨a + i * d + 1, h1⟩ := by
      apply Subtype.ext
      dsimp only
      omega
    rw [hpt, hc1]
  let ap : Set {x // x ∈ Finset.Icc 1 N} :=
    {m | ∃ i : ℕ, ∃ hi : i < k, m = ⟨a + 1 + i * d, hmem_Icc i hi⟩}
  refine ⟨c, ap, ?_, ?_⟩
  · refine ⟨a + 1, d, ?_, ?_⟩
    · have himg : ((fun m : {x // x ∈ Finset.Icc 1 N} => m.1) '' ap) =
          ((fun i : Fin k => a + 1 + i.1 * d) '' Set.univ) := by
        ext x
        simp only [ap, Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
        constructor
        · rintro ⟨m, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨⟨i, hi⟩, rfl⟩
        · rintro ⟨⟨i, hi⟩, rfl⟩
          exact ⟨⟨a + 1 + i * d, hmem_Icc i hi⟩, ⟨i, hi, rfl⟩, rfl⟩
      change ENat.card ↥((fun m : {x // x ∈ Finset.Icc 1 N} => m.1) '' ap) = k
      rw [himg]
      have hinj : Function.Injective (fun i : Fin k => a + 1 + i.1 * d) := by
        intro i j hij
        dsimp only at hij
        have : i.1 * d = j.1 * d := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos this)
      rw [Set.image_univ, ENat.card_congr (Equiv.ofInjective _ hinj).symm,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    · ext x
      simp only [ap, Set.mem_image, Set.mem_ofPred_eq, smul_eq_mul, Nat.cast_lt]
      constructor
      · rintro ⟨m, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨a + 1 + i * d, hmem_Icc i hi⟩, ⟨i, hi, rfl⟩, rfl⟩
  · rintro m ⟨i, hi, rfl⟩
    exact hcol_eq i hi

#print axioms monoAP_guarantee_set_nonempty

end Erdos138
