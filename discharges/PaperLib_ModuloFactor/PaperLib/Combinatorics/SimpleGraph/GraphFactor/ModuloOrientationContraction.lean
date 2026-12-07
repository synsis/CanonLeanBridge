/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphFactor.ModuloOrientationCore

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut Contraction and Orientation Splicing for Modulo-`m` Multigraph Orientations

This module constructs the outer and inner quotient instances `contractOut` (`G / S`) and
`contractIn` (`G / Sᶜ`) for a subset `S ⊆ V \ {z}` of a rooted multigraph instance `I`, proves
that cuts, balances, and modular defects pull back along `liftOut` and `liftIn`, and splices
orientations of `G / S` and `G / Sᶜ` along a tight cut (`cut S = 2m - 2 + q S`) into a global
extending orientation of `I`.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph.ModuloOrientation

namespace RootInst

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Lift a vertex subset `T` of the quotient `Option {x : V // x ∉ S}` (where `none` is the
contracted vertex `S`) back to its preimage in `V`. -/
def liftOut (S : Finset V) (T : Finset (Option {x : V // x ∉ S})) : Finset V :=
  (if none ∈ T then S else ∅) ∪
    Finset.univ.filter (fun x : V ↦ ∃ hx : x ∉ S, some ⟨x, hx⟩ ∈ T)

lemma mem_liftOut_iff (S : Finset V) (T : Finset (Option {x : V // x ∉ S})) (x : V) :
    x ∈ liftOut S T ↔ (x ∈ S ∧ none ∈ T) ∨ ∃ hx : x ∉ S, some ⟨x, hx⟩ ∈ T := by
  unfold liftOut
  by_cases hnone : none ∈ T
  · simp [hnone]
  · simp [hnone]

lemma liftOut_compl (S : Finset V) (T : Finset (Option {x : V // x ∉ S})) :
    liftOut S Tᶜ = (liftOut S T)ᶜ := by
  ext x
  simp only [mem_liftOut_iff, Finset.mem_compl]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- Outer quotient `G / S` obtained by contracting a subset `S` not containing `I.z`. -/
def contractOut (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S) :
    RootInst m (Option {x : V // x ∉ S}) where
  a u v := match u, v with
    | none, none => 0
    | none, some y => ∑ s ∈ S, I.a s y.1
    | some x, none => ∑ s ∈ S, I.a x.1 s
    | some x, some y => I.a x.1 y.1
  a_symm u v := by
    cases u <;> cases v <;> simp only [I.a_symm]
  a_diag v := by
    cases v
    · rfl
    · exact I.a_diag _
  p u := match u with
    | none => (∑ s ∈ S, I.p s) - (I.internalEdges S : ℤ)
    | some x => I.p x.1
  z := some ⟨I.z, hzS⟩
  rOut u := match u with
    | none => ∑ s ∈ S, I.rOut s
    | some x => I.rOut x.1
  rIn u := match u with
    | none => ∑ s ∈ S, I.rIn s
    | some x => I.rIn x.1
  rOut_z := I.rOut_z
  rIn_z := I.rIn_z
  r_sum u := by
    cases u with
    | none =>
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ I.r_sum s
    | some x => exact I.r_sum x.1
  v0 := match I.v0 with
    | none => none
    | some v => if hv : v ∉ S then some (some ⟨v, hv⟩) else none
  v0_spec u hu := by
    cases hvo : I.v0 with
    | none => simp [hvo] at hu
    | some v =>
      simp only [hvo] at hu
      split_ifs at hu with hv
      · injection hu with hu'
        subst hu'
        obtain ⟨hne, hdef⟩ := I.v0_spec v hvo
        refine ⟨fun heq ↦ hne (by simpa using heq), ?_⟩
        have hdeg : (∑ w : Option {x : V // x ∉ S},
            match some (⟨v, hv⟩ : {x : V // x ∉ S}), w with
            | none, none => 0
            | none, some y => ∑ s ∈ S, I.a s y.1
            | some x, none => ∑ s ∈ S, I.a x.1 s
            | some x, some y => I.a x.1 y.1) = ∑ w : V, I.a v w := by
          rw [Fintype.sum_option]
          have hsub : (∑ y : {x : V // x ∉ S}, I.a v y.1) = ∑ y ∈ Sᶜ, I.a v y := by
            rw [← Finset.sum_coe_sort Sᶜ]
            refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun _ ↦ rfl
          change (∑ s ∈ S, I.a v s) + (∑ y : {x : V // x ∉ S}, I.a v y.1) = ∑ w : V, I.a v w
          rw [hsub, Finset.sum_add_sum_compl]
        have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hdeg
        simp only [Nat.cast_sum] at hcast
        dsimp only
        rw [hcast]
        exact hdef

lemma contractOut_deg_none (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S) :
    (I.contractOut S hzS).deg none = I.cut S := by
  unfold deg contractOut cut
  rw [Fintype.sum_option]
  simp only [zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_coe_sort Sᶜ]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun _ ↦ rfl

lemma contractOut_deg_some (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (x : {v : V // v ∉ S}) :
    (I.contractOut S hzS).deg (some x) = I.deg x.1 := by
  unfold deg contractOut
  rw [Fintype.sum_option]
  have hsub : (∑ y : {v : V // v ∉ S}, I.a x.1 y.1) = ∑ y ∈ Sᶜ, I.a x.1 y := by
    rw [← Finset.sum_coe_sort Sᶜ]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun _ ↦ rfl
  rw [hsub, Finset.sum_add_sum_compl]

lemma sum_liftOut (I : RootInst m V) (S : Finset V) (C : Finset (Option {x : V // x ∉ S}))
    {M : Type*} [AddCommMonoid M] (f : V → M) :
    (∑ x ∈ liftOut S C, f x) =
      (if none ∈ C then ∑ s ∈ S, f s else 0) +
        ∑ x ∈ C.erase none, Option.elim x 0 (fun y ↦ f y.1) := by
  classical
  have hdisj : Disjoint (if none ∈ C then S else ∅)
      (Finset.univ.filter fun x : V ↦ ∃ hx : x ∉ S, some ⟨x, hx⟩ ∈ C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨hxS, _⟩
    split_ifs at hx1
    · exact hxS hx1
    · simp at hx1
  unfold liftOut
  rw [Finset.sum_union hdisj]
  congr 1
  · split_ifs <;> simp
  · symm
    refine Finset.sum_nbij (fun o ↦ Option.elim o I.z (fun y ↦ y.1))
      ?_ ?_ ?_ ?_
    · intro o ho
      rcases Finset.mem_erase.mp ho with ⟨hne, hoC⟩
      cases o with
      | none => exact (hne rfl).elim
      | some y => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hoC⟩
    · intro o₁ ho₁ o₂ ho₂ heq
      rcases Finset.mem_erase.mp ho₁ with ⟨h1, _⟩
      rcases Finset.mem_erase.mp ho₂ with ⟨h2, _⟩
      cases o₁ with
      | none => exact (h1 rfl).elim
      | some y₁ =>
        cases o₂ with
        | none => exact (h2 rfl).elim
        | some y₂ => exact congrArg some (Subtype.ext heq)
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxS, hxC⟩
      exact ⟨some ⟨x, hxS⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, hxC⟩, rfl⟩
    · intro o ho
      rcases Finset.mem_erase.mp ho with ⟨hne, _⟩
      cases o with
      | none => exact (hne rfl).elim
      | some y => rfl

lemma sum_split_none {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (A : Finset (Option α)) (g : Option α → M) :
    ∑ u ∈ A, g u = (if none ∈ A then g none else 0) + ∑ u ∈ A.erase none, g u := by
  by_cases h : none ∈ A
  · simp [h, Finset.add_sum_erase A g h]
  · simp [h]

lemma contractOut_cut (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (T : Finset (Option {x : V // x ∉ S})) :
    (I.contractOut S hzS).cut T = I.cut (liftOut S T) := by
  classical
  have hinner : ∀ u ∈ T,
      (∑ v ∈ Tᶜ, (I.contractOut S hzS).a u v) =
        Option.elim u (∑ s ∈ S, ∑ v ∈ (liftOut S T)ᶜ, I.a s v)
          (fun x ↦ ∑ v ∈ (liftOut S T)ᶜ, I.a x.1 v) := by
    intro u hu
    rw [← liftOut_compl S T]
    cases u with
    | none =>
      dsimp only [Option.elim]
      have hnot : none ∉ Tᶜ := by simp [hu]
      rw [sum_split_none Tᶜ]
      simp only [hnot, ↓reduceIte, zero_add]
      have hrhs : ∀ s ∈ S, ∑ v ∈ liftOut S Tᶜ, I.a s v =
          ∑ v ∈ Tᶜ.erase none, Option.elim v 0 (fun y ↦ I.a s y.1) := by
        intro s _
        rw [I.sum_liftOut S Tᶜ (I.a s)]
        simp only [hnot, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases Finset.mem_erase.mp hv with ⟨hne, _⟩
      cases v with
      | none => exact (hne rfl).elim
      | some y => rfl
    | some x =>
      dsimp only [Option.elim]
      rw [I.sum_liftOut S Tᶜ (I.a x.1), sum_split_none Tᶜ]
      congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases Finset.mem_erase.mp hv with ⟨hne, _⟩
      cases v with
      | none => exact (hne rfl).elim
      | some y => rfl
  unfold cut
  rw [Finset.sum_congr rfl hinner, sum_split_none T, I.sum_liftOut S T]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rcases Finset.mem_erase.mp hu with ⟨hne, _⟩
  cases u with
  | none => exact (hne rfl).elim
  | some x => rfl

lemma contractOut_bal (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (T : Finset (Option {x : V // x ∉ S})) :
    (I.contractOut S hzS).bal T = I.bal (liftOut S T) := by
  classical
  unfold bal
  have hp_eq : (∑ x ∈ T.erase none, (I.contractOut S hzS).p x) =
      ∑ x ∈ T.erase none, Option.elim x (0 : ℤ) (fun y ↦ I.p y.1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
    cases x with
    | none => exact (hne rfl).elim
    | some y => rfl
  have hd_eq : (∑ x ∈ T.erase none, ((I.contractOut S hzS).deg x : ℤ)) =
      ∑ x ∈ T.erase none, Option.elim x (0 : ℤ) (fun y ↦ (I.deg y.1 : ℤ)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
    cases x with
    | none => exact (hne rfl).elim
    | some y =>
      dsimp only [Option.elim]
      exact_mod_cast I.contractOut_deg_some S hzS y
  have hlp : ∑ x ∈ liftOut S T, I.p x =
      (if none ∈ T then ∑ s ∈ S, I.p s else 0) +
        ∑ x ∈ T.erase none, (I.contractOut S hzS).p x := by
    rw [I.sum_liftOut S T I.p, ← hp_eq]
  have hld : ∑ x ∈ liftOut S T, (I.deg x : ℤ) =
      (if none ∈ T then ∑ s ∈ S, (I.deg s : ℤ) else 0) +
        ∑ x ∈ T.erase none, ((I.contractOut S hzS).deg x : ℤ) := by
    rw [I.sum_liftOut S T (fun v ↦ (I.deg v : ℤ)), ← hd_eq]
  rw [sum_split_none T (fun v ↦ (I.contractOut S hzS).p v),
      sum_split_none T (fun v ↦ ((I.contractOut S hzS).deg v : ℤ)), hlp, hld]
  by_cases hnone : none ∈ T
  · simp only [hnone, ↓reduceIte, contractOut_deg_none]
    have hdegS : (∑ s ∈ S, (I.deg s : ℤ)) = 2 * (I.internalEdges S : ℤ) + (I.cut S : ℤ) := by
      exact_mod_cast I.sum_deg_eq_two_mul_internalEdges_add_cut S
    change 2 * (((∑ s ∈ S, I.p s) - (I.internalEdges S : ℤ)) + _) - ((I.cut S : ℤ) + _) =
      2 * ((∑ s ∈ S, I.p s) + _) - ((∑ s ∈ S, (I.deg s : ℤ)) + _)
    rw [hdegS]
    ring
  · simp only [hnone, ↓reduceIte, zero_add]

lemma contractOut_q (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (T : Finset (Option {x : V // x ∉ S})) :
    (I.contractOut S hzS).q T = I.q (liftOut S T) := by
  unfold q; rw [I.contractOut_bal S hzS T]

lemma contractOut_totalEdges (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S) :
    (I.contractOut S hzS).totalEdges + I.internalEdges S = I.totalEdges := by
  have h1 : 2 * (I.contractOut S hzS).totalEdges =
      ∑ u : Option {x : V // x ∉ S}, (I.contractOut S hzS).deg u := by
    exact (I.contractOut S hzS).two_mul_internalEdges Finset.univ
  rw [Fintype.sum_option, I.contractOut_deg_none S hzS] at h1
  have hsome : (∑ x : {v : V // v ∉ S}, (I.contractOut S hzS).deg (some x)) =
      ∑ x ∈ Sᶜ, I.deg x := by
    rw [← Finset.sum_coe_sort Sᶜ]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun x ↦ ?_
    exact I.contractOut_deg_some S hzS x
  rw [hsome, I.sum_deg_eq_two_mul_internalEdges_add_cut Sᶜ, I.cut_compl S] at h1
  have htot := I.totalEdges_eq_add_add_cut S
  omega

lemma contractOut_nonRootEdges_le (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S) :
    (I.contractOut S hzS).nonRootEdges ≤ I.nonRootEdges := by
  have htot1 := (I.contractOut S hzS).totalEdges_eq_nonRootEdges_add_deg_root
  have htot2 := I.totalEdges_eq_nonRootEdges_add_deg_root
  have hdz : (I.contractOut S hzS).deg (some ⟨I.z, hzS⟩) = I.deg I.z :=
    I.contractOut_deg_some S hzS ⟨I.z, hzS⟩
  have hadd := I.contractOut_totalEdges S hzS
  change (I.contractOut S hzS).totalEdges =
    (I.contractOut S hzS).nonRootEdges + (I.contractOut S hzS).deg (some ⟨I.z, hzS⟩) at htot1
  omega

lemma contractOut_measure_lt (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (hS2 : 2 ≤ S.card) :
    (I.contractOut S hzS).measure < I.measure := by
  unfold measure
  have hcard : Fintype.card (Option {x : V // x ∉ S}) = Fintype.card V - S.card + 1 := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : V ↦ x ∉ S) = Sᶜ := by ext x; simp
    rw [hfilt, Finset.card_compl]
  have hSle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hnr := I.contractOut_nonRootEdges_le S hzS
  omega

lemma contractOut_admissible (I : RootInst m V) (hI : I.Admissible)
    (S : Finset V) (hS2 : 2 ≤ S.card) (hzS : I.z ∉ S) :
    (I.contractOut S hzS).Admissible where
  sum_mod := by
    rw [Fintype.sum_option]
    change ((∑ s ∈ S, I.p s) - (I.internalEdges S : ℤ)) +
        (∑ x : {v : V // v ∉ S}, I.p x.1) ≡ ((I.contractOut S hzS).totalEdges : ℤ) [ZMOD m]
    have hsub : (∑ x : {v : V // v ∉ S}, I.p x.1) = ∑ x ∈ Sᶜ, I.p x := by
      rw [← Finset.sum_coe_sort Sᶜ]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun _ ↦ rfl
    rw [hsub]
    have hsp : (∑ s ∈ S, I.p s) + (∑ x ∈ Sᶜ, I.p x) = ∑ v : V, I.p v :=
      Finset.sum_add_sum_compl S I.p
    have htot : ((I.contractOut S hzS).totalEdges : ℤ) =
        (I.totalEdges : ℤ) - (I.internalEdges S : ℤ) := by
      have := I.contractOut_totalEdges S hzS
      omega
    have hmod := hI.sum_mod.sub_right (I.internalEdges S : ℤ)
    rw [← htot] at hmod
    have hlhs : ((∑ s ∈ S, I.p s) - (I.internalEdges S : ℤ)) + (∑ x ∈ Sᶜ, I.p x) =
        (∑ v : V, I.p v) - (I.internalEdges S : ℤ) := by linarith
    rwa [hlhs]
  root_mod := by
    have hsum : (∑ u : Option {x : V // x ∉ S}, (I.contractOut S hzS).rOut u) =
        ∑ v : V, I.rOut v := by
      rw [Fintype.sum_option]
      have hsub : (∑ x : {v : V // v ∉ S}, I.rOut x.1) = ∑ x ∈ Sᶜ, I.rOut x := by
        rw [← Finset.sum_coe_sort Sᶜ]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun _ ↦ rfl
      change (∑ s ∈ S, I.rOut s) + (∑ x : {v : V // v ∉ S}, I.rOut x.1) = ∑ v : V, I.rOut v
      rw [hsub, Finset.sum_add_sum_compl S I.rOut]
    have hcast : (∑ u : Option {x : V // x ∉ S}, ((I.contractOut S hzS).rOut u : ℤ)) =
        ∑ v : V, (I.rOut v : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum]
    rw [hcast]
    exact hI.root_mod
  root_deg := by
    change (I.contractOut S hzS).deg (some ⟨I.z, hzS⟩) ≤
      2 * m - 2 + (I.contractOut S hzS).q {some ⟨I.z, hzS⟩}
    rw [I.contractOut_deg_some S hzS ⟨I.z, hzS⟩, I.contractOut_q S hzS]
    have hl : liftOut S {some ⟨I.z, hzS⟩} = {I.z} := by
      ext x
      simp only [mem_liftOut_iff, Finset.mem_singleton, reduceCtorEq, and_false, false_or,
        Option.some.injEq]
      constructor
      · rintro ⟨_, h⟩; exact congrArg Subtype.val h
      · rintro rfl; exact ⟨hzS, rfl⟩
    rw [hl]
    exact hI.root_deg
  cut_bound T hTne hzT hTcompl hv0 := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [I.contractOut_q S hzS T, I.contractOut_cut S hzS T]
    refine hI.cut_bound (liftOut S T) ?_ ?_ ?_ ?_
    · rcases hTne with ⟨u, hu⟩
      cases u with
      | none =>
        rcases hSne with ⟨s, hs⟩
        exact ⟨s, (mem_liftOut_iff S T s).mpr (Or.inl ⟨hs, hu⟩)⟩
      | some x =>
        exact ⟨x.1, (mem_liftOut_iff S T x.1).mpr (Or.inr ⟨x.2, hu⟩)⟩
    · intro hzL
      rcases (mem_liftOut_iff S T I.z).mp hzL with ⟨hzS', _⟩ | ⟨_, hzT'⟩
      · exact hzS hzS'
      · exact hzT hzT'
    · intro heq
      apply hTcompl
      ext u
      simp only [Finset.mem_compl, Finset.mem_singleton]
      cases u with
      | none =>
        simp only [contractOut, reduceCtorEq, not_false_eq_true, iff_true]
        rcases hSne with ⟨s, hs⟩
        have hsne : s ≠ I.z := fun h ↦ hzS (h ▸ hs)
        have hmem : s ∈ liftOut S T := heq.symm ▸ Finset.mem_compl.mpr (by simp [hsne])
        rcases (mem_liftOut_iff S T s).mp hmem with ⟨_, hnone⟩ | ⟨hns, _⟩
        · exact hnone
        · exact (hns hs).elim
      | some x =>
        have hmem := Finset.ext_iff.mp heq x.1
        rw [mem_liftOut_iff, Finset.mem_compl, Finset.mem_singleton] at hmem
        constructor
        · intro hx heqx
          have hx1 : x.1 = I.z := by
            have := Option.some.inj heqx
            exact congrArg Subtype.val this
          exact (hmem.mp (Or.inr ⟨x.2, hx⟩)) hx1
        · intro hne
          have hxne : x.1 ≠ I.z := fun h ↦ hne (congrArg some (Subtype.ext h))
          rcases hmem.mpr hxne with ⟨hxS, _⟩ | ⟨_, hxT⟩
          · exact (x.2 hxS).elim
          · exact hxT
    · intro v hv heq
      by_cases hvS : v ∈ S
      · have hnone : none ∈ T := by
          have hvL : v ∈ liftOut S T := heq.symm ▸ Finset.mem_singleton_self v
          rcases (mem_liftOut_iff S T v).mp hvL with ⟨_, hnone⟩ | ⟨hns, _⟩
          · exact hnone
          · exact (hns hvS).elim
        have hSsub : S ⊆ {v} := fun s hs ↦
          heq ▸ (mem_liftOut_iff S T s).mpr (Or.inl ⟨hs, hnone⟩)
        have hcard1 : S.card ≤ 1 := by
          simpa using Finset.card_le_card hSsub
        omega
      · apply hv0 (some ⟨v, hvS⟩) (by simp [contractOut, hv, hvS])
        ext u
        simp only [Finset.mem_singleton]
        cases u with
        | none =>
          simp only [reduceCtorEq, iff_false]
          intro hnone
          rcases hSne with ⟨s, hs⟩
          have hsL : s ∈ liftOut S T := (mem_liftOut_iff S T s).mpr (Or.inl ⟨hs, hnone⟩)
          rw [heq, Finset.mem_singleton] at hsL
          exact hvS (hsL ▸ hs)
        | some x =>
          have hmem := Finset.ext_iff.mp heq x.1
          rw [mem_liftOut_iff, Finset.mem_singleton] at hmem
          constructor
          · intro hx
            exact congrArg some (Subtype.ext (hmem.mp (Or.inr ⟨x.2, hx⟩)))
          · intro hxeq
            have hx1 : x.1 = v := congrArg Subtype.val (Option.some.inj hxeq)
            rcases hmem.mpr hx1 with ⟨hxS, _⟩ | ⟨_, hxT⟩
            · exact (x.2 hxS).elim
            · exact hxT

/-- Lift a subset `T` of `Option {u : V // u ∈ S}` (where `none` is the contracted root `Sᶜ`)
to a subset of `V`. -/
def liftIn (S : Finset V) (T : Finset (Option {u : V // u ∈ S})) : Finset V :=
  (if none ∈ T then Sᶜ else ∅) ∪
    Finset.univ.filter (fun x : V ↦ ∃ hx : x ∈ S, some ⟨x, hx⟩ ∈ T)

lemma mem_liftIn_iff (S : Finset V) (T : Finset (Option {u : V // u ∈ S})) (x : V) :
    x ∈ liftIn S T ↔ (x ∉ S ∧ none ∈ T) ∨ ∃ hx : x ∈ S, some ⟨x, hx⟩ ∈ T := by
  unfold liftIn
  by_cases hnone : none ∈ T
  · simp [hnone]
  · simp [hnone]

lemma liftIn_compl (S : Finset V) (T : Finset (Option {u : V // u ∈ S})) :
    liftIn S Tᶜ = (liftIn S T)ᶜ := by
  ext x
  simp only [mem_liftIn_iff, Finset.mem_compl]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- Inner quotient `G / Sᶜ` on `Option {u : V // u ∈ S}` with preoriented root `none` (contracted
from `Sᶜ`), where `b u` is the number of boundary edges leaving `u ∈ S` into `Sᶜ`. -/
def contractIn (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) :
    RootInst m (Option {u : V // u ∈ S}) where
  a u v := match u, v with
    | none, none => 0
    | none, some x => ∑ y ∈ Sᶜ, I.a y x.1
    | some x, none => ∑ y ∈ Sᶜ, I.a x.1 y
    | some x, some y => I.a x.1 y.1
  a_symm u v := by
    cases u <;> cases v <;> simp only [I.a_symm]
  a_diag v := by
    cases v
    · rfl
    · exact I.a_diag _
  p u := match u with
    | none => (∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ)
    | some x => I.p x.1
  z := none
  rOut u := match u with
    | none => 0
    | some x => (∑ y ∈ Sᶜ, I.a x.1 y) - b x.1
  rIn u := match u with
    | none => 0
    | some x => b x.1
  rOut_z := rfl
  rIn_z := rfl
  r_sum u := by
    cases u with
    | none => rfl
    | some x =>
      dsimp only
      have hsym : ∑ y ∈ Sᶜ, I.a y x.1 = ∑ y ∈ Sᶜ, I.a x.1 y :=
        Finset.sum_congr rfl fun y _ ↦ I.a_symm y x.1
      rw [hsym]
      have hle := hb x.1 x.2
      omega
  v0 := match I.v0 with
    | none => none
    | some v => if hv : v ∈ S then some (some ⟨v, hv⟩) else none
  v0_spec u hu := by
    cases hvo : I.v0 with
    | none => simp [hvo] at hu
    | some v =>
      simp only [hvo] at hu
      split_ifs at hu with hv
      · injection hu with hu'
        subst hu'
        obtain ⟨_, hdef⟩ := I.v0_spec v hvo
        refine ⟨Option.some_ne_none _, ?_⟩
        have hdeg : (∑ w : Option {u : V // u ∈ S},
            match some (⟨v, hv⟩ : {u : V // u ∈ S}), w with
            | none, none => 0
            | none, some x => ∑ y ∈ Sᶜ, I.a y x.1
            | some x, none => ∑ y ∈ Sᶜ, I.a x.1 y
            | some x, some y => I.a x.1 y.1) = ∑ w : V, I.a v w := by
          rw [Fintype.sum_option]
          have hsub : (∑ y : {u : V // u ∈ S}, I.a v y.1) = ∑ y ∈ S, I.a v y := by
            rw [← Finset.sum_coe_sort S]
          change (∑ y ∈ Sᶜ, I.a v y) + (∑ y : {u : V // u ∈ S}, I.a v y.1) = ∑ w : V, I.a v w
          rw [hsub, add_comm, Finset.sum_add_sum_compl]
        have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hdeg
        simp only [Nat.cast_sum] at hcast
        dsimp only
        rw [hcast]
        exact hdef

lemma sum_liftIn (I : RootInst m V) (S : Finset V) (C : Finset (Option {u : V // u ∈ S}))
    {M : Type*} [AddCommMonoid M] (f : V → M) :
    (∑ x ∈ liftIn S C, f x) =
      (if none ∈ C then ∑ y ∈ Sᶜ, f y else 0) +
        ∑ x ∈ C.erase none, Option.elim x 0 (fun y ↦ f y.1) := by
  classical
  have hdisj : Disjoint (if none ∈ C then Sᶜ else ∅)
      (Finset.univ.filter fun x : V ↦ ∃ hx : x ∈ S, some ⟨x, hx⟩ ∈ C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨hxS, _⟩
    split_ifs at hx1
    · exact (Finset.mem_compl.mp hx1) hxS
    · simp at hx1
  unfold liftIn
  rw [Finset.sum_union hdisj]
  congr 1
  · split_ifs <;> simp
  · symm
    refine Finset.sum_nbij (fun o ↦ Option.elim o I.z (fun y ↦ y.1))
      ?_ ?_ ?_ ?_
    · intro o ho
      rcases Finset.mem_erase.mp ho with ⟨hne, hoC⟩
      cases o with
      | none => exact (hne rfl).elim
      | some y => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hoC⟩
    · intro o₁ ho₁ o₂ ho₂ heq
      rcases Finset.mem_erase.mp ho₁ with ⟨h1, _⟩
      rcases Finset.mem_erase.mp ho₂ with ⟨h2, _⟩
      cases o₁ with
      | none => exact (h1 rfl).elim
      | some y₁ =>
        cases o₂ with
        | none => exact (h2 rfl).elim
        | some y₂ => exact congrArg some (Subtype.ext heq)
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxS, hxC⟩
      exact ⟨some ⟨x, hxS⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, hxC⟩, rfl⟩
    · intro o ho
      rcases Finset.mem_erase.mp ho with ⟨hne, _⟩
      cases o with
      | none => exact (hne rfl).elim
      | some y => rfl

lemma contractIn_deg_none (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) :
    (I.contractIn S b hb).deg none = I.cut S := by
  unfold deg contractIn cut
  rw [Fintype.sum_option]
  simp only [zero_add]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Finset.sum_congr rfl fun y _ ↦ I.a_symm y u.1

lemma contractIn_deg_some (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) (x : {u : V // u ∈ S}) :
    (I.contractIn S b hb).deg (some x) = I.deg x.1 := by
  unfold deg contractIn
  rw [Fintype.sum_option]
  have hsub : (∑ y : {u : V // u ∈ S}, I.a x.1 y.1) = ∑ y ∈ S, I.a x.1 y := by
    rw [← Finset.sum_coe_sort S]
  change (∑ y ∈ Sᶜ, I.a x.1 y) + (∑ y : {u : V // u ∈ S}, I.a x.1 y.1) = ∑ w : V, I.a x.1 w
  rw [hsub, add_comm, Finset.sum_add_sum_compl]

lemma contractIn_cut (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) (T : Finset (Option {u : V // u ∈ S})) :
    (I.contractIn S b hb).cut T = I.cut (liftIn S T) := by
  classical
  have hinner : ∀ u ∈ T,
      (∑ v ∈ Tᶜ, (I.contractIn S b hb).a u v) =
        Option.elim u (∑ y ∈ Sᶜ, ∑ v ∈ (liftIn S T)ᶜ, I.a y v)
          (fun x ↦ ∑ v ∈ (liftIn S T)ᶜ, I.a x.1 v) := by
    intro u hu
    rw [← liftIn_compl S T]
    cases u with
    | none =>
      dsimp only [Option.elim]
      have hnot : none ∉ Tᶜ := by simp [hu]
      rw [sum_split_none Tᶜ]
      simp only [hnot, ↓reduceIte, zero_add]
      have hrhs : ∀ y ∈ Sᶜ, ∑ v ∈ liftIn S Tᶜ, I.a y v =
          ∑ v ∈ Tᶜ.erase none, Option.elim v 0 (fun x ↦ I.a y x.1) := by
        intro y _
        rw [I.sum_liftIn S Tᶜ (I.a y)]
        simp only [hnot, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases Finset.mem_erase.mp hv with ⟨hne, _⟩
      cases v with
      | none => exact (hne rfl).elim
      | some x => rfl
    | some x =>
      dsimp only [Option.elim]
      rw [I.sum_liftIn S Tᶜ (I.a x.1), sum_split_none Tᶜ]
      congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases Finset.mem_erase.mp hv with ⟨hne, _⟩
      cases v with
      | none => exact (hne rfl).elim
      | some y => rfl
  unfold cut
  rw [Finset.sum_congr rfl hinner, sum_split_none T, I.sum_liftIn S T]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rcases Finset.mem_erase.mp hu with ⟨hne, _⟩
  cases u with
  | none => exact (hne rfl).elim
  | some x => rfl

lemma contractIn_bal (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) (T : Finset (Option {u : V // u ∈ S})) :
    (I.contractIn S b hb).bal T = I.bal (liftIn S T) := by
  classical
  unfold bal
  have hp_eq : (∑ x ∈ T.erase none, (I.contractIn S b hb).p x) =
      ∑ x ∈ T.erase none, Option.elim x (0 : ℤ) (fun y ↦ I.p y.1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
    cases x with
    | none => exact (hne rfl).elim
    | some y => rfl
  have hd_eq : (∑ x ∈ T.erase none, ((I.contractIn S b hb).deg x : ℤ)) =
      ∑ x ∈ T.erase none, Option.elim x (0 : ℤ) (fun y ↦ (I.deg y.1 : ℤ)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
    cases x with
    | none => exact (hne rfl).elim
    | some y =>
      dsimp only [Option.elim]
      exact_mod_cast I.contractIn_deg_some S b hb y
  have hlp : ∑ x ∈ liftIn S T, I.p x =
      (if none ∈ T then ∑ y ∈ Sᶜ, I.p y else 0) +
        ∑ x ∈ T.erase none, (I.contractIn S b hb).p x := by
    rw [I.sum_liftIn S T I.p, ← hp_eq]
  have hld : ∑ x ∈ liftIn S T, (I.deg x : ℤ) =
      (if none ∈ T then ∑ y ∈ Sᶜ, (I.deg y : ℤ) else 0) +
        ∑ x ∈ T.erase none, ((I.contractIn S b hb).deg x : ℤ) := by
    rw [I.sum_liftIn S T (fun v ↦ (I.deg v : ℤ)), ← hd_eq]
  rw [sum_split_none T (fun v ↦ (I.contractIn S b hb).p v),
      sum_split_none T (fun v ↦ ((I.contractIn S b hb).deg v : ℤ)), hlp, hld]
  by_cases hnone : none ∈ T
  · simp only [hnone, ↓reduceIte, contractIn_deg_none]
    have hdegSc : (∑ y ∈ Sᶜ, (I.deg y : ℤ)) =
        2 * (I.internalEdges Sᶜ : ℤ) + (I.cut S : ℤ) := by
      have := I.sum_deg_eq_two_mul_internalEdges_add_cut Sᶜ
      rw [I.cut_compl S] at this
      exact_mod_cast this
    change 2 * (((∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ)) + _) - ((I.cut S : ℤ) + _) =
      2 * ((∑ y ∈ Sᶜ, I.p y) + _) - ((∑ y ∈ Sᶜ, (I.deg y : ℤ)) + _)
    rw [hdegSc]
    ring
  · simp only [hnone, ↓reduceIte, zero_add]

lemma contractIn_q (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) (T : Finset (Option {u : V // u ∈ S})) :
    (I.contractIn S b hb).q T = I.q (liftIn S T) := by
  unfold q; rw [I.contractIn_bal S b hb T]

lemma contractIn_totalEdges (I : RootInst m V) (S : Finset V) (b : V → ℕ)
    (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) :
    (I.contractIn S b hb).totalEdges + I.internalEdges Sᶜ = I.totalEdges := by
  have h1 : 2 * (I.contractIn S b hb).totalEdges =
      ∑ u : Option {x : V // x ∈ S}, (I.contractIn S b hb).deg u :=
    (I.contractIn S b hb).two_mul_internalEdges Finset.univ
  rw [Fintype.sum_option, I.contractIn_deg_none S b hb] at h1
  have hsome : (∑ x : {u : V // u ∈ S}, (I.contractIn S b hb).deg (some x)) =
      ∑ x ∈ S, I.deg x := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ ↦ I.contractIn_deg_some S b hb x
  rw [hsome, I.sum_deg_eq_two_mul_internalEdges_add_cut S] at h1
  have htot := I.totalEdges_eq_add_add_cut S
  omega

lemma contractIn_nonRootEdges_le (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (b : V → ℕ) (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) :
    (I.contractIn S b hb).nonRootEdges ≤ I.nonRootEdges := by
  have htot1 := (I.contractIn S b hb).totalEdges_eq_nonRootEdges_add_deg_root
  have hdeg : (I.contractIn S b hb).deg none = I.cut S := I.contractIn_deg_none S b hb
  have hadd := I.contractIn_totalEdges S b hb
  have htot := I.totalEdges_eq_add_add_cut S
  change (I.contractIn S b hb).totalEdges =
    (I.contractIn S b hb).nonRootEdges + (I.contractIn S b hb).deg none at htot1
  have hsub : S ⊆ ({I.z}ᶜ : Finset V) := fun x hx ↦
    Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun heq ↦ hzS (heq ▸ hx))
  have hmono : I.internalEdges S ≤ I.nonRootEdges := I.internalEdges_mono hsub
  omega

lemma contractIn_measure_lt (I : RootInst m V) (S : Finset V) (hzS : I.z ∉ S)
    (hScompl : S ≠ {I.z}ᶜ) (b : V → ℕ) (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y) :
    (I.contractIn S b hb).measure < I.measure := by
  unfold measure
  have hsub : S ⊆ ({I.z}ᶜ : Finset V) := fun x hx ↦
    Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun heq ↦ hzS (heq ▸ hx))
  have hssub : S ⊂ ({I.z}ᶜ : Finset V) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hScompl⟩
  have hlt : S.card < ({I.z}ᶜ : Finset V).card := Finset.card_lt_card hssub
  have hcpl : ({I.z}ᶜ : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have hcard : Fintype.card (Option {u : V // u ∈ S}) = S.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨I.z⟩
  have hnr := I.contractIn_nonRootEdges_le S hzS b hb
  omega

lemma contractIn_admissible (I : RootInst m V) (hm : 1 ≤ m) (hI : I.Admissible)
    (S : Finset V) (hzS : I.z ∉ S) (htight : I.cut S ≤ 2 * m - 2 + I.q S)
    (b : V → ℕ) (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y)
    (hb_sum : (∑ u ∈ S, (b u : ℤ)) ≡ (∑ u ∈ S, I.p u) - (I.internalEdges S : ℤ) [ZMOD m]) :
    (I.contractIn S b hb).Admissible where
  sum_mod := by
    rw [Fintype.sum_option]
    change ((∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ)) +
        (∑ x : {u : V // u ∈ S}, I.p x.1) ≡ ((I.contractIn S b hb).totalEdges : ℤ) [ZMOD m]
    have hsub : (∑ x : {u : V // u ∈ S}, I.p x.1) = ∑ x ∈ S, I.p x := by
      rw [← Finset.sum_coe_sort S]
    rw [hsub]
    have hsp : (∑ x ∈ S, I.p x) + (∑ y ∈ Sᶜ, I.p y) = ∑ v : V, I.p v :=
      Finset.sum_add_sum_compl S I.p
    have htot : ((I.contractIn S b hb).totalEdges : ℤ) =
        (I.totalEdges : ℤ) - (I.internalEdges Sᶜ : ℤ) := by
      have := I.contractIn_totalEdges S b hb
      omega
    have hmod := hI.sum_mod.sub_right (I.internalEdges Sᶜ : ℤ)
    rw [← htot] at hmod
    have hlhs : ((∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ)) + (∑ x ∈ S, I.p x) =
        (∑ v : V, I.p v) - (I.internalEdges Sᶜ : ℤ) := by linarith
    rwa [hlhs]
  root_mod := by
    rw [Fintype.sum_option]
    change (0 : ℤ) + (∑ x : {u : V // u ∈ S}, (((∑ y ∈ Sᶜ, I.a x.1 y) - b x.1 : ℕ) : ℤ)) ≡
      (∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ) [ZMOD m]
    rw [zero_add]
    have hsub : (∑ x : {u : V // u ∈ S}, (((∑ y ∈ Sᶜ, I.a x.1 y) - b x.1 : ℕ) : ℤ)) =
        (I.cut S : ℤ) - (∑ u ∈ S, (b u : ℤ)) := by
      have hcoe : (∑ x : {u : V // u ∈ S}, (((∑ y ∈ Sᶜ, I.a x.1 y) - b x.1 : ℕ) : ℤ)) =
          ∑ u ∈ S, (((∑ y ∈ Sᶜ, I.a u y) - b u : ℕ) : ℤ) :=
        Finset.sum_coe_sort S fun u ↦ (((∑ y ∈ Sᶜ, I.a u y) - b u : ℕ) : ℤ)
      rw [hcoe]
      have hterm : ∀ u ∈ S, (((∑ y ∈ Sᶜ, I.a u y) - b u : ℕ) : ℤ) =
          (∑ y ∈ Sᶜ, (I.a u y : ℤ)) - (b u : ℤ) := by
        intro u hu
        have hle := hb u hu
        have hcast : ((∑ y ∈ Sᶜ, I.a u y : ℕ) : ℤ) = ∑ y ∈ Sᶜ, (I.a u y : ℤ) := by push_cast; rfl
        rw [Nat.cast_sub hle, hcast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      unfold cut
      push_cast
      rfl
    rw [hsub]
    have hsp : (∑ u ∈ S, I.p u) + (∑ y ∈ Sᶜ, I.p y) = ∑ v : V, I.p v :=
      Finset.sum_add_sum_compl S I.p
    have htot : (I.totalEdges : ℤ) =
        (I.internalEdges S : ℤ) + (I.internalEdges Sᶜ : ℤ) + (I.cut S : ℤ) := by
      exact_mod_cast I.totalEdges_eq_add_add_cut S
    have h1 : (I.cut S : ℤ) - (∑ u ∈ S, (b u : ℤ)) ≡
        (I.cut S : ℤ) - ((∑ u ∈ S, I.p u) - (I.internalEdges S : ℤ)) [ZMOD m] :=
      (Int.ModEq.refl (I.cut S : ℤ)).sub hb_sum
    have h2 : (I.cut S : ℤ) - ((∑ u ∈ S, I.p u) - (I.internalEdges S : ℤ)) ≡
        (∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ) [ZMOD m] := by
      have hdiff := hI.sum_mod.symm
      have heq1 : (I.cut S : ℤ) - ((∑ u ∈ S, I.p u) - (I.internalEdges S : ℤ)) =
          (I.totalEdges : ℤ) - (∑ u ∈ S, I.p u) - (I.internalEdges Sᶜ : ℤ) := by linarith
      have heq2 : (∑ y ∈ Sᶜ, I.p y) - (I.internalEdges Sᶜ : ℤ) =
          (∑ v : V, I.p v) - (∑ u ∈ S, I.p u) - (I.internalEdges Sᶜ : ℤ) := by linarith
      rw [heq1, heq2]
      exact (hdiff.sub_right _).sub_right _
    exact h1.trans h2
  root_deg := by
    change (I.contractIn S b hb).deg none ≤ 2 * m - 2 + (I.contractIn S b hb).q {none}
    rw [I.contractIn_deg_none S b hb, I.contractIn_q S b hb]
    have hl : liftIn S {none} = Sᶜ := by
      ext x
      simp [mem_liftIn_iff]
    rw [hl, I.q_compl hm hI.sum_mod S]
    exact htight
  cut_bound T hTne hnoneT hTcompl hv0 := by
    rw [I.contractIn_q S b hb T, I.contractIn_cut S b hb T]
    have hsubS : liftIn S T ⊆ S := by
      intro x hx
      rcases (mem_liftIn_iff S T x).mp hx with ⟨_, hnone⟩ | ⟨hxS, _⟩
      · exact (hnoneT hnone).elim
      · exact hxS
    refine hI.cut_bound (liftIn S T) ?_ ?_ ?_ ?_
    · rcases hTne with ⟨u, hu⟩
      cases u with
      | none => exact (hnoneT hu).elim
      | some x => exact ⟨x.1, (mem_liftIn_iff S T x.1).mpr (Or.inr ⟨x.2, hu⟩)⟩
    · intro hzL
      exact hzS (hsubS hzL)
    · intro heq
      apply hTcompl
      ext u
      simp only [Finset.mem_compl, Finset.mem_singleton]
      cases u with
      | none =>
        simp only [contractIn, not_true_eq_false, iff_false]
        exact hnoneT
      | some x =>
        simp only [contractIn, reduceCtorEq, not_false_eq_true, iff_true]
        have hxne : x.1 ≠ I.z := fun h ↦ hzS (h ▸ x.2)
        have hxL : x.1 ∈ liftIn S T := heq.symm ▸ Finset.mem_compl.mpr (by simp [hxne])
        rcases (mem_liftIn_iff S T x.1).mp hxL with ⟨hns, _⟩ | ⟨_, hxT⟩
        · exact (hns x.2).elim
        · exact hxT
    · intro v hv heq
      have hvS : v ∈ S := hsubS (heq.symm ▸ Finset.mem_singleton_self v)
      apply hv0 (some ⟨v, hvS⟩) (by simp [contractIn, hv, hvS])
      ext u
      simp only [Finset.mem_singleton]
      cases u with
      | none =>
        simp only [reduceCtorEq, iff_false]
        exact hnoneT
      | some x =>
        have hmem := Finset.ext_iff.mp heq x.1
        rw [mem_liftIn_iff, Finset.mem_singleton] at hmem
        constructor
        · intro hx
          exact congrArg some (Subtype.ext (hmem.mp (Or.inr ⟨x.2, hx⟩)))
        · intro hxeq
          have hx1 : x.1 = v := congrArg Subtype.val (Option.some.inj hxeq)
          rcases hmem.mpr hx1 with ⟨hns, _⟩ | ⟨_, hxT⟩
          · exact (hns x.2).elim
          · exact hxT

/-- **Cut-contraction splicing**: if `S ⊆ V \ {I.z}` has `2 ≤ #S`, `S ≠ {I.z}ᶜ`, and satisfies the
tight cut bound `I.cut S ≤ 2 * m - 2 + I.q S`, and if both smaller quotient instances `G / S` and
`G / Sᶜ` admit extensions, then `I` itself admits an extension. -/
theorem hasExtension_of_tight_cut (I : RootInst m V) (hm : 1 ≤ m) (hI : I.Admissible)
    (S : Finset V) (hzS : I.z ∉ S)
    (htight : I.cut S ≤ 2 * m - 2 + I.q S)
    (hExtOut : (I.contractOut S hzS).HasExtension)
    (hExtIn : ∀ (b : V → ℕ) (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y),
      (I.contractIn S b hb).Admissible → (I.contractIn S b hb).HasExtension) :
    I.HasExtension := by
  classical
  rcases hExtOut with ⟨dO, hdO_diag, hdO_sum, hdO_rOut, hdO_rIn, hdO_mod⟩
  -- For each y ∉ S, split dO none (some y) across s ∈ S into cross y s ≤ I.a s y.1,
  -- explicitly choosing cross ⟨I.z, hzS⟩ = I.rIn so the root preorientation is preserved!
  have hsplit : ∀ y : {v : V // v ∉ S},
      ∃ b : V → ℕ, (∀ s ∈ S, b s ≤ I.a s y.1) ∧ ∑ s ∈ S, b s = dO none (some y) ∧
        (y.1 = I.z → ∀ s ∈ S, b s = I.rIn s) := by
    intro y
    by_cases hyz : y.1 = I.z
    · refine ⟨I.rIn, fun s _ ↦ ?_, ?_, fun _ _ _ ↦ rfl⟩
      · have := I.r_sum s
        rw [hyz, I.a_symm s I.z]
        omega
      · have hy_eq : y = ⟨I.z, hzS⟩ := Subtype.ext hyz
        rw [hy_eq]
        exact (hdO_rIn none).symm
    · obtain ⟨b, hble, hbsum⟩ := exists_split_le S (fun s ↦ I.a s y.1) (dO none (some y)) (by
        have hsum := hdO_sum none (some y)
        change dO none (some y) + dO (some y) none = ∑ s ∈ S, I.a s y.1 at hsum
        omega)
      exact ⟨b, hble, hbsum, fun h ↦ (hyz h).elim⟩
  choose cross hcross_le hcross_sum hcross_z using hsplit
  let bOut : V → ℕ := fun u ↦ ∑ y : {v : V // v ∉ S}, cross y u
  have hbOut_le : ∀ u ∈ S, bOut u ≤ ∑ y ∈ Sᶜ, I.a u y := by
    intro u hu
    have hrhs : (∑ y : {v : V // v ∉ S}, I.a u y.1) = ∑ y ∈ Sᶜ, I.a u y := by
      rw [← Finset.sum_coe_sort Sᶜ]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun _ ↦ rfl
    rw [← hrhs]
    exact Finset.sum_le_sum fun y _ ↦ hcross_le y u hu
  have hbOut_sum_nat : ∑ u ∈ S, bOut u = ∑ y : {v : V // v ∉ S}, dO none (some y) := by
    unfold bOut
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ hcross_sum y
  have hbOut_mod : (∑ u ∈ S, (bOut u : ℤ)) ≡
      (∑ u ∈ S, I.p u) - (I.internalEdges S : ℤ) [ZMOD m] := by
    have hcast : (∑ u ∈ S, (bOut u : ℤ)) =
        ∑ y : {v : V // v ∉ S}, (dO none (some y) : ℤ) := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hbOut_sum_nat
      simpa only [Nat.cast_sum] using this
    rw [hcast]
    have hmod := hdO_mod none
    rw [Fintype.sum_option, hdO_diag none] at hmod
    simpa [contractOut] using hmod
  have hInAdm := I.contractIn_admissible hm hI S hzS htight bOut hbOut_le hbOut_mod
  rcases hExtIn bOut hbOut_le hInAdm with ⟨dI, hdI_diag, hdI_sum, hdI_rOut, hdI_rIn, hdI_mod⟩
  -- Splice dI (inside S), dO (outside S), and cross (across the cut).
  let d : V → V → ℕ := fun u v ↦
    if hu : u ∈ S then
      if hv : v ∈ S then dI (some ⟨u, hu⟩) (some ⟨v, hv⟩)
      else cross ⟨v, hv⟩ u
    else
      if hv : v ∈ S then I.a v u - cross ⟨u, hu⟩ v
      else dO (some ⟨u, hu⟩) (some ⟨v, hv⟩)
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · simp [d, hv, hdI_diag]
    · simp [d, hv, hdO_diag]
  · intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simpa [d, hu, hv, contractIn] using hdI_sum (some ⟨u, hu⟩) (some ⟨v, hv⟩)
    · simp only [d, hu, hv, ↓reduceDIte]
      have hle : cross ⟨v, hv⟩ u ≤ I.a u v := hcross_le ⟨v, hv⟩ u hu
      omega
    · simp only [d, hu, hv, ↓reduceDIte]
      have hle : cross ⟨u, hu⟩ v ≤ I.a v u := hcross_le ⟨u, hu⟩ v hv
      rw [I.a_symm u v]
      omega
    · simpa [d, hu, hv, contractOut] using hdO_sum (some ⟨u, hu⟩) (some ⟨v, hv⟩)
  · intro v
    by_cases hv : v ∈ S
    · simp only [d, hzS, hv, ↓reduceDIte]
      rw [hcross_z ⟨I.z, hzS⟩ rfl v hv]
      have := I.r_sum v
      rw [I.a_symm v I.z]
      omega
    · simp only [d, hzS, hv, ↓reduceDIte]
      exact hdO_rOut (some ⟨v, hv⟩)
  · intro v
    by_cases hv : v ∈ S
    · simp only [d, hzS, hv, ↓reduceDIte]
      exact hcross_z ⟨I.z, hzS⟩ rfl v hv
    · simp only [d, hzS, hv, ↓reduceDIte]
      exact hdO_rIn (some ⟨v, hv⟩)
  · intro v
    by_cases hv : v ∈ S
    · have hsum_v : ∑ w : V, d v w = ∑ w : Option {u : V // u ∈ S}, dI (some ⟨v, hv⟩) w := by
        rw [← Finset.sum_add_sum_compl S (fun w ↦ d v w), Fintype.sum_option, add_comm]
        congr 1
        · have hr : dI (some ⟨v, hv⟩) none = bOut v := hdI_rIn (some ⟨v, hv⟩)
          rw [hr]
          change (∑ w ∈ Sᶜ, d v w) = ∑ y : {x : V // x ∉ S}, cross y v
          rw [← Finset.sum_coe_sort Sᶜ]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun x ↦ ?_
          have hx : x.1 ∉ S := Finset.mem_compl.mp x.2
          simp only [d, hv, hx, ↓reduceDIte]
          rfl
        · rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [d, hv, x.2]
      have hcast : (∑ w : V, (d v w : ℤ)) =
          ∑ w : Option {u : V // u ∈ S}, (dI (some ⟨v, hv⟩) w : ℤ) := by
        have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum_v
        simpa only [Nat.cast_sum] using this
      rw [hcast]
      exact hdI_mod (some ⟨v, hv⟩)
    · have hsum_v : ∑ w : V, d v w = ∑ w : Option {x : V // x ∉ S}, dO (some ⟨v, hv⟩) w := by
        rw [← Finset.sum_add_sum_compl S (fun w ↦ d v w), Fintype.sum_option]
        congr 1
        · have hcut_v : ∑ s ∈ S, (I.a s v - cross ⟨v, hv⟩ s) = dO (some ⟨v, hv⟩) none := by
            have hadd : (∑ s ∈ S, (I.a s v - cross ⟨v, hv⟩ s)) + ∑ s ∈ S, cross ⟨v, hv⟩ s =
                ∑ s ∈ S, I.a s v := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hle : cross ⟨v, hv⟩ s ≤ I.a s v := hcross_le ⟨v, hv⟩ s hs
              omega
            rw [hcross_sum ⟨v, hv⟩] at hadd
            have hsumO := hdO_sum none (some ⟨v, hv⟩)
            change dO none (some ⟨v, hv⟩) + dO (some ⟨v, hv⟩) none = ∑ s ∈ S, I.a s v at hsumO
            omega
          rw [← hcut_v]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp [d, hv, hs]
        · rw [← Finset.sum_coe_sort Sᶜ]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun x ↦ ?_
          have hx : x.1 ∉ S := Finset.mem_compl.mp x.2
          simp only [d, hv, hx, ↓reduceDIte]
          rfl
      have hcast : (∑ w : V, (d v w : ℤ)) =
          ∑ w : Option {x : V // x ∉ S}, (dO (some ⟨v, hv⟩) w : ℤ) := by
        have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum_v
        simpa only [Nat.cast_sum] using this
      rw [hcast]
      exact hdO_mod (some ⟨v, hv⟩)

end RootInst

end PaperLib.SimpleGraph.ModuloOrientation
