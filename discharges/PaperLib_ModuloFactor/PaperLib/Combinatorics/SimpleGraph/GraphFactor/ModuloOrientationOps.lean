/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphFactor.ModuloOrientationContraction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Reduction Operations for Modulo-`m` Multigraph Orientations

This module implements the symmetric and directed edge-multiplicity update helpers together with
Operations A and B (single-neighbor zero-defect vertex deletion and zero-defect edge lifting) and
their orientation pullbacks for the inductive `(3m - 3)`-edge-connected modulo-`m` orientation
proof (`m ≥ 3`). Operations C–F live in `ModuloOrientationRootOps`.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph.ModuloOrientation

namespace RootInst

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-! ### 1. Local Multigraph Operations and Pullbacks -/

/-- Add `k` undirected edges between distinct vertices `x` and `y` in `a`. -/
@[expose] def symmAdd (a : V → V → ℕ) (x y : V) (k : ℕ) (u v : V) : ℕ :=
  a u v + (if u = x ∧ v = y then k else 0) + (if u = y ∧ v = x then k else 0)

/-- Delete `1` undirected edge between distinct vertices `x` and `y` in `a`. -/
@[expose] def symmSub (a : V → V → ℕ) (x y : V) (u v : V) : ℕ :=
  a u v - (if u = x ∧ v = y then 1 else 0) - (if u = y ∧ v = x then 1 else 0)

omit [Fintype V] in
lemma symmAdd_symm {a : V → V → ℕ} (hsym : ∀ u v, a u v = a v u) (x y : V) (k : ℕ) (u v : V) :
    symmAdd a x y k u v = symmAdd a x y k v u := by
  unfold symmAdd
  rw [hsym u v, add_right_comm]
  congr 1
  · congr 1
    by_cases h1 : u = x ∧ v = y <;> simp [h1, and_comm]
  · by_cases h2 : u = y ∧ v = x <;> simp [h2, and_comm]

omit [Fintype V] in
lemma symmSub_symm {a : V → V → ℕ} (hsym : ∀ u v, a u v = a v u) (x y : V) (u v : V) :
    symmSub a x y u v = symmSub a x y v u := by
  unfold symmSub
  rw [hsym u v, Nat.sub_right_comm]
  congr 1
  · congr 1
    by_cases h1 : u = x ∧ v = y <;> simp [h1, and_comm]
  · by_cases h2 : u = y ∧ v = x <;> simp [h2, and_comm]

omit [Fintype V] in
lemma symmAdd_diag {a : V → V → ℕ} (hdiag : ∀ v, a v v = 0) {x y : V} (hxy : x ≠ y)
    (k : ℕ) (u : V) : symmAdd a x y k u u = 0 := by
  unfold symmAdd
  have h1 : ¬ (u = x ∧ u = y) := fun ⟨a, b⟩ ↦ hxy (a.symm.trans b)
  have h2 : ¬ (u = y ∧ u = x) := fun ⟨a, b⟩ ↦ hxy (b.symm.trans a)
  simp [hdiag, h1, h2]

omit [Fintype V] in
lemma symmSub_diag {a : V → V → ℕ} (hdiag : ∀ v, a v v = 0) (x y : V) (u : V) :
    symmSub a x y u u = 0 := by
  unfold symmSub
  simp [hdiag]

/-- Add `k` directed edges from `x` to `y` in `d`. -/
@[expose] def dirAdd (d : V → V → ℕ) (x y : V) (k : ℕ) (u v : V) : ℕ :=
  d u v + if u = x ∧ v = y then k else 0

/-- Subtract `k` directed edges from `x` to `y` in `d`. -/
@[expose] def dirSub (d : V → V → ℕ) (x y : V) (k : ℕ) (u v : V) : ℕ :=
  d u v - if u = x ∧ v = y then k else 0

omit [Fintype V] in
lemma dirAdd_symm_sum (d : V → V → ℕ) (x y : V) (k : ℕ) (u v : V) :
    dirAdd d x y k u v + dirAdd d x y k v u = symmAdd (fun a b ↦ d a b + d b a) x y k u v := by
  unfold dirAdd symmAdd
  have heq : (if v = x ∧ u = y then k else 0) = (if u = y ∧ v = x then k else 0) := by
    by_cases h : u = y ∧ v = x <;> simp [h, and_comm]
  rw [heq]
  dsimp only
  omega

omit [Fintype V] in
lemma dirSub_symm_sum (d : V → V → ℕ) {x y : V} (hxy : x ≠ y) (h1 : 1 ≤ d x y) (u v : V) :
    dirSub d x y 1 u v + dirSub d x y 1 v u = symmSub (fun a b ↦ d a b + d b a) x y u v := by
  unfold dirSub symmSub
  by_cases h1' : u = x ∧ v = y
  · rcases h1' with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, hxy, hxy.symm, Nat.sub_zero]
    omega
  · by_cases h2' : u = y ∧ v = x
    · rcases h2' with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hxy, hxy.symm, Nat.sub_zero]
      omega
    · have h3' : ¬ (v = x ∧ u = y) := fun ⟨a, b⟩ ↦ h2' ⟨b, a⟩
      simp [h1', h2', h3']

omit [Fintype V] in
lemma symmSub_symmAdd_cancel (a : V → V → ℕ) {x y : V} (hxy : x ≠ y) (u v : V) :
    symmSub (symmAdd a x y 1) x y u v = a u v := by
  unfold symmSub symmAdd
  by_cases h1 : u = x ∧ v = y
  · rcases h1 with ⟨rfl, rfl⟩
    simp [hxy]
  · by_cases h2 : u = y ∧ v = x
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hxy.symm]
    · simp [h1, h2]

omit [Fintype V] in
lemma symmAdd_symmSub_cancel (a : V → V → ℕ) {x y : V} (hxy : x ≠ y)
    (h1 : 1 ≤ a x y) (h2 : 1 ≤ a y x) (u v : V) :
    symmAdd (symmSub a x y) x y 1 u v = a u v := by
  unfold symmAdd symmSub
  by_cases h1' : u = x ∧ v = y
  · rcases h1' with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, hxy, false_and, Nat.sub_zero, add_zero]
    omega
  · by_cases h2' : u = y ∧ v = x
    · rcases h2' with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hxy.symm, false_and, Nat.sub_zero, add_zero]
      omega
    · simp [h1', h2']

omit [Fintype V] in
lemma symmAdd_comm_edges (a : V → V → ℕ) (x y : V) (k : ℕ) (u v : V) :
    symmAdd a x y k u v = symmAdd a y x k u v := by
  unfold symmAdd; omega

omit [Fintype V] in
lemma symmSub_comm_edges (a : V → V → ℕ) (x y : V) (u v : V) :
    symmSub a x y u v = symmSub a y x u v := by
  unfold symmSub; rw [Nat.sub_right_comm]

lemma sum_dirAdd (d : V → V → ℕ) (x y : V) (k : ℕ) (u : V) :
    ∑ v : V, dirAdd d x y k u v = (∑ v : V, d u v) + if u = x then k else 0 := by
  unfold dirAdd
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hux : u = x
  · subst hux
    simp
  · simp [hux]

lemma sum_dirSub (d : V → V → ℕ) (x y : V) (k : ℕ) (hle : k ≤ d x y) (u : V) :
    ∑ v : V, dirSub d x y k u v = (∑ v : V, d u v) - if u = x then k else 0 := by
  have hadd : (∑ v : V, dirSub d x y k u v) + (if u = x then k else 0) = ∑ v : V, d u v := by
    have h1 : (if u = x then k else 0) = ∑ v : V, (if u = x ∧ v = y then k else 0) := by
      by_cases hux : u = x
      · subst hux; simp
      · simp [hux]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold dirSub
    by_cases h : u = x ∧ v = y
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      omega
    · simp [h]
  omega

lemma cut_indicator (S : Finset V) (x y : V) (k : ℕ) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, (if u = x ∧ v = y then k else 0) =
      if x ∈ S ∧ y ∉ S then k else 0 := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [hx, hy, not_true_eq_false, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    have hvy : v ≠ y := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hy)
    simp [hvy]
  · have hyc : y ∈ Sᶜ := Finset.mem_compl.mpr hy
    simp only [hx, hy, not_false_eq_true, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hvy; simp [hvy]
      · intro h; exact (h hyc).elim
    · intro u _ hux
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hux]
    · intro h; exact (h hx).elim
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
    simp [hux]
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
    simp [hux]

omit [Fintype V] in
lemma internal_indicator (S : Finset V) (x y : V) (k : ℕ) :
    ∑ u ∈ S, ∑ v ∈ S, (if u = x ∧ v = y then k else 0) =
      if x ∈ S ∧ y ∈ S then k else 0 := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [hx, hy, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hvy; simp [hvy]
      · intro h; exact (h hy).elim
    · intro u _ hux
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hux]
    · intro h; exact (h hx).elim
  · simp only [hx, hy, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
    simp [hvy]
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
    simp [hux]
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
    simp [hux]

lemma sum_symmAdd (a : V → V → ℕ) (x y : V) (k : ℕ) (u : V) :
    ∑ v : V, symmAdd a x y k u v =
      (∑ v : V, a u v) + (if u = x then k else 0) + (if u = y then k else 0) := by
  unfold symmAdd
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    by_cases hux : u = x
    · subst hux; simp
    · simp [hux]
  · by_cases huy : u = y
    · subst huy; simp
    · simp [huy]

lemma sum_symmSub (a : V → V → ℕ) (x y : V) (hxy : x ≠ y)
    (hax : 1 ≤ a x y) (hay : 1 ≤ a y x) (u : V) :
    (∑ v : V, symmSub a x y u v) + (if u = x then 1 else 0) + (if u = y then 1 else 0) =
      ∑ v : V, a u v := by
  have h1 : (if u = x then 1 else 0) = ∑ v : V, (if u = x ∧ v = y then 1 else 0) := by
    by_cases h : u = x
    · subst h; simp
    · simp [h]
  have h2 : (if u = y then 1 else 0) = ∑ v : V, (if u = y ∧ v = x then 1 else 0) := by
    by_cases h : u = y
    · subst h; simp
    · simp [h]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold symmSub
  by_cases h1' : u = x ∧ v = y
  · rcases h1' with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, hxy, false_and, add_zero]
    omega
  · by_cases h2' : u = y ∧ v = x
    · rcases h2' with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hxy.symm, false_and]
      omega
    · simp [h1', h2']

lemma cut_symmAdd (a : V → V → ℕ) (x y : V) (k : ℕ) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, symmAdd a x y k u v =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, a u v) +
        (if x ∈ S ∧ y ∉ S then k else 0) + (if y ∈ S ∧ x ∉ S then k else 0) := by
  unfold symmAdd
  simp_rw [Finset.sum_add_distrib]
  rw [cut_indicator S x y k, cut_indicator S y x k]

lemma cut_symmSub (a : V → V → ℕ) (x y : V) (hxy : x ≠ y)
    (hax : 1 ≤ a x y) (hay : 1 ≤ a y x) (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, symmSub a x y u v) +
        (if x ∈ S ∧ y ∉ S then 1 else 0) + (if y ∈ S ∧ x ∉ S then 1 else 0) =
      ∑ u ∈ S, ∑ v ∈ Sᶜ, a u v := by
  rw [← cut_indicator S x y 1, ← cut_indicator S y x 1]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  unfold symmSub
  by_cases h1 : u = x ∧ v = y
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, hxy, false_and, add_zero]
    omega
  · by_cases h2 : u = y ∧ v = x
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hxy.symm, false_and]
      omega
    · simp [h1, h2]

/-! #### Operation A: Deleting a zero-defect vertex with at most one neighbor `x ≠ z` -/

/-- Delete a non-root zero-defect vertex `v` whose neighbors all lie in `{x}` (`x ≠ z, v`),
shifting `p x` by `-a v x / 2`. Handles both isolated vertices (`deg v = 0`) and single-neighbor
vertices (`N(v) = {x}`). -/
def deleteZeroSingle (I : RootInst m V) (v x : V) (hvz : v ≠ I.z) :
    RootInst m {u : V // u ≠ v} where
  a u w := I.a u.1 w.1
  a_symm u w := I.a_symm u.1 w.1
  a_diag u := I.a_diag u.1
  p u := if u.1 = x then I.p x - ((I.a v x / 2 : ℕ) : ℤ) else I.p u.1
  z := ⟨I.z, hvz.symm⟩
  rOut u := I.rOut u.1
  rIn u := I.rIn u.1
  rOut_z := I.rOut_z
  rIn_z := I.rIn_z
  r_sum u := I.r_sum u.1
  v0 := none
  v0_spec _ h := by simp at h

lemma deleteZeroSingle_props (I : RootInst m V) (hm : 1 ≤ m) (hI : I.Admissible)
    (v x : V) (hvz : v ≠ I.z) (hxz : x ≠ I.z) (hxv : x ≠ v)
    (hqv : I.q {v} = 0) (hv0_ok : ∀ w, I.v0 = some w → w = v)
    (honly : ∀ w : V, w ≠ x → I.a v w = 0) :
    let J := I.deleteZeroSingle v x hvz
    J.measure < I.measure ∧ J.Admissible ∧ (J.HasExtension → I.HasExtension) := by
  classical
  intro J
  have hdegv : I.deg v = I.a v x := by
    unfold deg
    rw [Finset.sum_eq_single x]
    · intro w _ hwx; exact honly w hwx
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hparv : (I.deg v : ℤ) ≡ (0 : ℤ) [ZMOD 2] := by
    have h1 := I.q_parity {v}
    rw [hqv, I.cut_singleton v] at h1
    exact h1.symm
  have heven : Even (I.a v x) := by
    rw [← hdegv]
    rw [Int.modEq_zero_iff_dvd] at hparv
    rcases hparv with ⟨k, hk⟩
    refine ⟨k.toNat, ?_⟩
    omega
  let r : ℕ := I.a v x / 2
  have h2r : 2 * r = I.a v x := by
    rcases heven with ⟨k, hk⟩
    dsimp [r]; omega
  have hbalv : I.bal {v} ≡ 0 [ZMOD (2 * (m : ℤ))] := (defect_zero_iff hm (I.bal {v})).mp hqv
  have hpv_mod : I.p v ≡ (r : ℤ) [ZMOD m] := by
    unfold bal at hbalv
    rw [Finset.sum_singleton, Finset.sum_singleton, hdegv, ← h2r] at hbalv
    rw [Int.modEq_iff_dvd] at hbalv ⊢
    rcases hbalv with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    push_cast at hk
    linarith
  have havz : I.a I.z v = 0 := by
    rw [I.a_symm]; exact honly I.z (Ne.symm hxz)
  have hrOut_v : I.rOut v = 0 := by have := I.r_sum v; omega
  have hrIn_v : I.rIn v = 0 := by have := I.r_sum v; omega
  let emb : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hdegJ : ∀ u : {u : V // u ≠ v}, J.deg u = I.deg u.1 - (if u.1 = x then 2 * r else 0) := by
    intro u
    have hsplit : I.deg u.1 = (∑ w ∈ ({v}ᶜ : Finset V), I.a u.1 w) + I.a u.1 v := by
      unfold deg
      rw [← Finset.sum_add_sum_compl {v} (I.a u.1), Finset.sum_singleton, add_comm]
    have hsub : J.deg u = ∑ w ∈ ({v}ᶜ : Finset V), I.a u.1 w := by
      unfold deg J deleteZeroSingle
      rw [← Finset.sum_coe_sort ({v}ᶜ : Finset V)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun _ ↦ rfl
    have hauv : I.a u.1 v = if u.1 = x then 2 * r else 0 := by
      by_cases hux : u.1 = x
      · simp only [hux, ↓reduceIte, I.a_symm, h2r]
      · simp only [hux, ↓reduceIte, I.a_symm, honly u.1 hux]
    omega
  have htotJ : J.totalEdges + 2 * r = I.totalEdges := by
    have h1 : 2 * J.totalEdges = ∑ u : {u : V // u ≠ v}, J.deg u :=
      J.two_mul_internalEdges Finset.univ
    have h2 : 2 * I.totalEdges = ∑ u : V, I.deg u := I.two_mul_internalEdges Finset.univ
    have hsplit : ∑ u : V, I.deg u = (∑ u ∈ ({v}ᶜ : Finset V), I.deg u) + I.deg v := by
      rw [← Finset.sum_add_sum_compl {v} I.deg, Finset.sum_singleton, add_comm]
    have hsub : (∑ u : {u : V // u ≠ v}, J.deg u) + 2 * r = ∑ u ∈ ({v}ᶜ : Finset V), I.deg u := by
      have hterm : (∑ u : {u : V // u ≠ v}, J.deg u) +
          (∑ u : {u : V // u ≠ v}, if u.1 = x then 2 * r else 0) =
          ∑ u : {u : V // u ≠ v}, I.deg u.1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdu := hdegJ u
        have hle : (if u.1 = x then 2 * r else 0) ≤ I.deg u.1 := by
          by_cases hux : u.1 = x
          · simp only [hux, ↓reduceIte]
            rw [h2r]
            have : I.a x v ≤ ∑ w : V, I.a x w :=
              Finset.single_le_sum (f := I.a x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
            rw [I.a_symm] at this; exact this
          · simp [hux]
        omega
      have hkx : ∑ u : {u : V // u ≠ v}, (if u.1 = x then 2 * r else 0) = 2 * r := by
        rw [Finset.sum_eq_single (⟨x, hxv⟩ : {u : V // u ≠ v})]
        · simp
        · intro u _ hne; simp [show u.1 ≠ x from fun h ↦ hne (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hcoe : ∑ u : {u : V // u ≠ v}, I.deg u.1 = ∑ u ∈ ({v}ᶜ : Finset V), I.deg u := by
        rw [← Finset.sum_coe_sort ({v}ᶜ : Finset V)]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun _ ↦ rfl
      rw [hkx, hcoe] at hterm
      exact hterm
    omega
  have hdzJ : J.deg J.z = I.deg I.z := by
    have := hdegJ ⟨I.z, hvz.symm⟩
    simpa [J, deleteZeroSingle, Ne.symm hxz] using this
  have hmeas : J.measure < I.measure := by
    unfold measure
    have hcard : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun u : V ↦ u ≠ v) = {v}ᶜ := by ext u; simp
      rw [this, Finset.card_compl, Finset.card_singleton]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hnr1 := J.totalEdges_eq_nonRootEdges_add_deg_root
    have hnr2 := I.totalEdges_eq_nonRootEdges_add_deg_root
    omega
  have hcut_bal : ∀ T : Finset {u : V // u ≠ v},
      let S0 := T.map emb
      let S := if x ∈ S0 then insert v S0 else S0
      J.cut T = I.cut S ∧ J.bal T ≡ I.bal S [ZMOD (2 * (m : ℤ))] := by
    intro T S0 S
    have hvS0 : v ∉ S0 := by
      simp [S0, emb]
    have hcompl_map : Tᶜ.map emb = S0ᶜ \ {v} := by
      ext u
      simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_singleton, emb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨fun h ↦ hw (by
          rcases Finset.mem_map.mp h with ⟨w', hw', heq⟩
          exact (Subtype.ext heq) ▸ hw'), w.2⟩
      · rintro ⟨huS0, huv⟩
        refine ⟨⟨u, huv⟩, ?_, rfl⟩
        intro hT
        exact huS0 (Finset.mem_map.mpr ⟨⟨u, huv⟩, hT, rfl⟩)
    have hcut_S0 : J.cut T = ∑ u ∈ S0, ∑ w ∈ S0ᶜ \ {v}, I.a u w := by
      unfold cut J deleteZeroSingle
      rw [← hcompl_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    have hbal_S0 : J.bal T = I.bal S0 := by
      unfold bal
      have hp : ∑ u ∈ T, J.p u = (∑ u ∈ S0, I.p u) - (if x ∈ S0 then (r : ℤ) else 0) := by
        have h1 : ∑ u ∈ T, J.p u =
            ∑ u ∈ S0, (I.p u - if u = x then (r : ℤ) else 0) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, deleteZeroSingle, emb, Function.Embedding.coeFn_mk]
          by_cases hux : u.1 = x
          · simp only [hux, ↓reduceIte]; rfl
          · simp only [hux, ↓reduceIte, sub_zero]
        rw [h1, Finset.sum_sub_distrib]
        congr 1
        by_cases hxS0 : x ∈ S0
        · simp only [hxS0, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h hxS0).elim
        · simp only [hxS0, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by
            have hux : u ≠ x := fun h ↦ hxS0 (h ▸ hu)
            simp [hux]
      have hd : ∑ u ∈ T, (J.deg u : ℤ) =
          (∑ u ∈ S0, (I.deg u : ℤ)) - (if x ∈ S0 then 2 * (r : ℤ) else 0) := by
        have h1 : ∑ u ∈ T, (J.deg u : ℤ) =
            ∑ u ∈ S0, ((I.deg u : ℤ) - if u = x then 2 * (r : ℤ) else 0) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hdu := hdegJ u
          have hle : (if u.1 = x then 2 * r else 0) ≤ I.deg u.1 := by
            by_cases hux : u.1 = x
            · simp only [hux, ↓reduceIte]
              rw [h2r]
              have : I.a x v ≤ ∑ w : V, I.a x w :=
                Finset.single_le_sum (f := I.a x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
              rw [I.a_symm] at this; exact this
            · simp [hux]
          have hcast : (J.deg u : ℤ) =
              (I.deg u.1 : ℤ) - ((if u.1 = x then 2 * r else 0 : ℕ) : ℤ) := by omega
          rw [hcast]
          dsimp only [emb, Function.Embedding.coeFn_mk]
          split_ifs <;> push_cast <;> ring
        rw [h1, Finset.sum_sub_distrib]
        congr 1
        by_cases hxS0 : x ∈ S0
        · simp only [hxS0, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h hxS0).elim
        · simp only [hxS0, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by
            have hux : u ≠ x := fun h ↦ hxS0 (h ▸ hu)
            simp [hux]
      rw [hp, hd]
      split_ifs <;> ring
    by_cases hxS0 : x ∈ S0
    · have hS : S = insert v S0 := by simp [S, hxS0]
      have hSc : Sᶜ = S0ᶜ \ {v} := by
        ext u; simp [hS, Finset.mem_sdiff, and_comm]
      constructor
      · rw [hcut_S0, ← hSc]
        unfold cut
        have hzero : ∑ w ∈ Sᶜ, I.a v w = 0 := by
          refine Finset.sum_eq_zero fun w hw ↦ honly w ?_
          intro hwx
          exact (Finset.mem_compl.mp hw) (hS.symm ▸ Finset.mem_insert_of_mem (hwx ▸ hxS0))
        have hsumS : ∑ u ∈ S, ∑ w ∈ Sᶜ, I.a u w =
            (∑ w ∈ Sᶜ, I.a v w) + ∑ u ∈ S0, ∑ w ∈ Sᶜ, I.a u w := by
          rw [hS, Finset.sum_insert hvS0]
        rw [hsumS, hzero, zero_add]
      · rw [hbal_S0, hS]
        have hdisj : Disjoint {v} S0 := Finset.disjoint_singleton_left.mpr hvS0
        have hun : insert v S0 = {v} ∪ S0 := by ext u; simp
        rw [hun, I.bal_union_disjoint hdisj]
        have hadd := hbalv.symm.add_right (I.bal S0)
        simpa using hadd
    · have hS : S = S0 := by simp [S, hxS0]
      constructor
      · rw [hcut_S0, hS]
        unfold cut
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hux : u ≠ x := fun h ↦ hxS0 (h ▸ hu)
        have hvSc : v ∈ S0ᶜ := Finset.mem_compl.mpr hvS0
        have hsplit : ∑ w ∈ S0ᶜ, I.a u w = (∑ w ∈ S0ᶜ \ {v}, I.a u w) + I.a u v := by
          conv_lhs => rw [← Finset.insert_sdiff_self_of_mem hvSc]
          rw [Finset.sum_insert (by simp), add_comm]
        have huv0 : I.a u v = 0 := by rw [I.a_symm]; exact honly u hux
        omega
      · rw [hbal_S0, hS]
  have hAdm : J.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsum_p : ∑ u : {u : V // u ≠ v}, J.p u = (∑ u : V, I.p u) - I.p v - (r : ℤ) := by
        have h1 : ∑ u : {u : V // u ≠ v}, J.p u =
            (∑ u : {u : V // u ≠ v}, I.p u.1) - (r : ℤ) := by
          have h2 : ∑ u : {u : V // u ≠ v}, J.p u =
              ∑ u : {u : V // u ≠ v}, (I.p u.1 - if u.1 = x then (r : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            dsimp only [J, deleteZeroSingle]
            by_cases hux : u.1 = x
            · simp only [hux, ↓reduceIte]; rfl
            · simp only [hux, ↓reduceIte, sub_zero]
          rw [h2, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single (⟨x, hxv⟩ : {u : V // u ≠ v})]
          · simp
          · intro u _ hne; simp [show u.1 ≠ x from fun h ↦ hne (Subtype.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hcoe : ∑ u : {u : V // u ≠ v}, I.p u.1 = ∑ u ∈ ({v}ᶜ : Finset V), I.p u := by
          rw [← Finset.sum_coe_sort ({v}ᶜ : Finset V)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun _ ↦ rfl
        have hsplit : (∑ u ∈ ({v}ᶜ : Finset V), I.p u) + I.p v = ∑ u : V, I.p u := by
          rw [← Finset.sum_add_sum_compl {v} I.p, Finset.sum_singleton, add_comm]
        linarith
      rw [hsum_p]
      have htot_cast : (J.totalEdges : ℤ) = (I.totalEdges : ℤ) - 2 * (r : ℤ) := by omega
      rw [htot_cast]
      have h1 := (hI.sum_mod.sub hpv_mod).sub_right (r : ℤ)
      have hr : (I.totalEdges : ℤ) - (r : ℤ) - (r : ℤ) = (I.totalEdges : ℤ) - 2 * (r : ℤ) := by
        ring
      rwa [hr] at h1
    · have hsum_r : ∑ u : {u : V // u ≠ v}, (J.rOut u : ℤ) = ∑ u : V, (I.rOut u : ℤ) := by
        have hcoe : ∑ u : {u : V // u ≠ v}, (I.rOut u.1 : ℤ) =
            ∑ u ∈ ({v}ᶜ : Finset V), (I.rOut u : ℤ) := by
          rw [← Finset.sum_coe_sort ({v}ᶜ : Finset V)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun _ ↦ rfl
        have hsplit : (∑ u ∈ ({v}ᶜ : Finset V), (I.rOut u : ℤ)) + (I.rOut v : ℤ) =
            ∑ u : V, (I.rOut u : ℤ) := by
          rw [← Finset.sum_add_sum_compl {v} (fun u ↦ (I.rOut u : ℤ)), Finset.sum_singleton,
            add_comm]
        change ∑ u : {u : V // u ≠ v}, (I.rOut u.1 : ℤ) = _
        rw [hcoe]
        rw [hrOut_v] at hsplit
        simpa using hsplit
      change (∑ u : {u : V // u ≠ v}, (J.rOut u : ℤ)) ≡
        (if I.z = x then I.p x - (r : ℤ) else I.p I.z) [ZMOD m]
      rw [hsum_r]
      simp only [Ne.symm hxz, ↓reduceIte]
      exact hI.root_mod
    · have hcb := hcut_bal {J.z}
      have hmapz : ({J.z} : Finset {u : V // u ≠ v}).map emb = {I.z} := by
        ext u; simp [J, deleteZeroSingle, emb]
      have hxnz : x ∉ ({I.z} : Finset V) := by simp [hxz]
      simp only [hmapz, hxnz, ↓reduceIte] at hcb
      rw [hdzJ]
      have hqz : J.q {J.z} = I.q {I.z} := defect_congr hcb.2
      rw [hqz]
      exact hI.root_deg
    · intro T hTne hzT hTcompl _
      have hcb := hcut_bal T
      dsimp only at hcb
      set S0 := T.map emb
      set S := if x ∈ S0 then insert v S0 else S0
      rw [hcb.1, show J.q T = I.q S from defect_congr hcb.2]
      have hSne : S.Nonempty := by
        rcases hTne with ⟨u, hu⟩
        have huS0 : u.1 ∈ S0 := Finset.mem_map.mpr ⟨u, hu, rfl⟩
        by_cases hxS0 : x ∈ S0
        · exact ⟨u.1, by simp [S, hxS0, huS0]⟩
        · exact ⟨u.1, by simp [S, hxS0, huS0]⟩
      have hzS : I.z ∉ S := by
        have hzS0 : I.z ∉ S0 := by
          intro h
          rcases Finset.mem_map.mp h with ⟨u, huT, heq⟩
          exact hzT ((show u = J.z from Subtype.ext heq) ▸ huT)
        by_cases hxS0 : x ∈ S0 <;> simp [S, hxS0, hzS0, hvz.symm]
      have hScompl : S ≠ {I.z}ᶜ := by
        intro heq
        apply hTcompl
        ext u
        simp only [Finset.mem_compl, Finset.mem_singleton]
        constructor
        · intro huT huz
          exact hzT (huz ▸ huT)
        · intro hne
          have hu1z : u.1 ≠ I.z := fun h ↦ hne (Subtype.ext h)
          have huS : u.1 ∈ S := heq.symm ▸ Finset.mem_compl.mpr (by simp [hu1z])
          have huS0 : u.1 ∈ S0 := by
            by_cases hxS0 : x ∈ S0
            · simp only [S, hxS0, ↓reduceIte, Finset.mem_insert] at huS
              exact huS.resolve_left u.2
            · simpa [S, hxS0] using huS
          rcases Finset.mem_map.mp huS0 with ⟨w, hwT, heqw⟩
          exact (Subtype.ext heqw) ▸ hwT
      refine hI.cut_bound S hSne hzS hScompl fun w hw heqS ↦ ?_
      have hwv : w = v := hv0_ok w hw
      rcases hTne with ⟨u, huT⟩
      have huS0 : u.1 ∈ S0 := Finset.mem_map.mpr ⟨u, huT, rfl⟩
      have huS : u.1 ∈ S := by
        by_cases hxS0 : x ∈ S0 <;> simp [S, hxS0, huS0]
      rw [heqS, hwv, Finset.mem_singleton] at huS
      exact u.2 huS
  refine ⟨hmeas, hAdm, fun hExt ↦ ?_⟩
  rcases hExt with ⟨d', hd'_diag, hd'_sum, hd'_rOut, hd'_rIn, hd'_mod⟩
  let d : V → V → ℕ := fun u w ↦
    if hu : u = v then (if w = x then r else 0)
    else if hw : w = v then (if u = x then r else 0)
    else d' ⟨u, hu⟩ ⟨w, hw⟩
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : u = v
    · subst hu; simp [d, Ne.symm hxv]
    · simp [d, hu, hd'_diag]
  · intro u w
    by_cases hu : u = v <;> by_cases hw : w = v
    · subst hu hw; simp [d, Ne.symm hxv, I.a_diag]
    · subst hu
      by_cases hwx : w = x
      · subst hwx; simp [d, hw]; omega
      · simp [d, hw, hwx, honly w hwx]
    · subst hw
      by_cases hux : u = x
      · subst hux
        simp only [d, hu, ↓reduceDIte, ↓reduceIte]
        rw [I.a_symm u w]
        omega
      · simp only [d, hu, hux, ↓reduceDIte, ↓reduceIte, add_zero]
        rw [I.a_symm u w, honly u hux]
    · simp only [d, hu, hw, ↓reduceDIte]
      exact hd'_sum ⟨u, hu⟩ ⟨w, hw⟩
  · intro w
    by_cases hw : w = v
    · subst hw; simp [d, hvz.symm, hxz.symm, hrOut_v]
    · simpa [d, hvz.symm, hw, J, deleteZeroSingle] using hd'_rOut ⟨w, hw⟩
  · intro w
    by_cases hw : w = v
    · subst hw; simp [d, hxz.symm, hrIn_v]
    · simpa [d, hvz.symm, hw, J, deleteZeroSingle] using hd'_rIn ⟨w, hw⟩
  · intro u
    by_cases hu : u = v
    · subst hu
      have hsum : (∑ w : V, (d u w : ℤ)) = (r : ℤ) := by
        rw [Finset.sum_eq_single x]
        · simp [d]
        · intro w _ hwx; simp [d, hwx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [hsum]
      exact hpv_mod.symm
    · have hsum : (∑ w : V, (d u w : ℤ)) =
          (∑ w : {y : V // y ≠ v}, (d' ⟨u, hu⟩ w : ℤ)) + (if u = x then (r : ℤ) else 0) := by
        rw [← Finset.sum_add_sum_compl {v} (fun w ↦ (d u w : ℤ)), Finset.sum_singleton, add_comm]
        congr 1
        · rw [← Finset.sum_coe_sort ({v}ᶜ : Finset V)]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun w ↦ ?_
          have hw : w.1 ≠ v := Finset.notMem_singleton.mp (Finset.mem_compl.mp w.2)
          simp only [d, hu, hw, ↓reduceDIte]
          rfl
        · simp [d, hu]
      rw [hsum]
      have hmod := hd'_mod ⟨u, hu⟩
      dsimp only [J, deleteZeroSingle] at hmod
      by_cases hux : u = x
      · simp only [hux, ↓reduceIte] at hmod ⊢
        have hadd := hmod.add_right (r : ℤ)
        simpa [r, sub_add_cancel] using hadd
      · simp only [hux, ↓reduceIte, add_zero] at hmod ⊢
        exact hmod

/-! #### Operation B: Lifting a zero-defect vertex with two distinct neighbors `x ≠ y` (`y ≠ z`) -/

/-- Replace one edge `vx` and one edge `vy` by one edge `xy` and decrease `p v` by `1`
(preserving root preorientation when `x = z`), designating `v` as the exceptional zero vertex. -/
def liftZeroVertex (I : RootInst m V) (v x y : V)
    (hvz : v ≠ I.z) (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v) (hyz : y ≠ I.z)
    (hvx : 1 ≤ I.a v x) (hvy : 1 ≤ I.a v y) (hqv : I.q {v} = 0) : RootInst m V where
  a := symmAdd (symmSub (symmSub I.a v x) v y) x y 1
  a_symm u w := symmAdd_symm (symmSub_symm (symmSub_symm I.a_symm v x) v y) x y 1 u w
  a_diag u := symmAdd_diag (symmSub_diag (symmSub_diag I.a_diag v x) v y) hxy 1 u
  p u := if u = v then I.p v - 1 else I.p u
  z := I.z
  rOut u :=
    if x = I.z ∧ 1 ≤ I.rOut v then
      I.rOut u - (if u = v then 1 else 0) + (if u = y then 1 else 0)
    else I.rOut u
  rIn u :=
    if x = I.z ∧ I.rOut v = 0 then
      I.rIn u - (if u = v then 1 else 0) + (if u = y then 1 else 0)
    else I.rIn u
  rOut_z := by
    by_cases h : x = I.z ∧ 1 ≤ I.rOut v
    · simp [h, hvz.symm, hyz.symm, I.rOut_z]
    · simp [h, I.rOut_z]
  rIn_z := by
    by_cases h : x = I.z ∧ I.rOut v = 0
    · simp [h, hvz.symm, hyz.symm, I.rIn_z]
    · simp [h, I.rIn_z]
  r_sum u := by
    unfold symmAdd symmSub
    have hr := I.r_sum u
    have hrv := I.r_sum v
    by_cases hxz : x = I.z
    · have hazv : 1 ≤ I.a I.z v := by rw [← hxz, I.a_symm]; exact hvx
      by_cases hou : 1 ≤ I.rOut v
      · have hno : ¬ I.rOut v = 0 := by omega
        simp only [hxz, true_and, hou, hno, ↓reduceIte]
        by_cases huv : u = v
        · subst huv
          simp only [hvz.symm, false_and, ↓reduceIte, hyz.symm, hyv.symm, and_self,
            Nat.sub_zero, add_zero]
          omega
        · by_cases huy : u = y
          · subst huy
            simp only [huv, ↓reduceIte, and_self, hvz.symm, false_and, Nat.sub_zero, hyz.symm]
            omega
          · simp only [huv, huy, ↓reduceIte, and_false, false_and, Nat.sub_zero, add_zero,
              hvz.symm, hyz.symm]
            exact hr
      · have hou0 : I.rOut v = 0 := by omega
        simp only [hxz, true_and, hou0, ↓reduceIte]
        have hno0 : ¬ (1 ≤ 0) := by decide
        simp only [hno0, ↓reduceIte]
        by_cases huv : u = v
        · subst huv
          simp only [hvz.symm, false_and, ↓reduceIte, hyz.symm, hyv.symm, and_self,
            Nat.sub_zero, add_zero]
          omega
        · by_cases huy : u = y
          · subst huy
            simp only [huv, ↓reduceIte, and_self, hvz.symm, false_and, Nat.sub_zero, hyz.symm]
            omega
          · simp only [huv, huy, ↓reduceIte, and_false, false_and, Nat.sub_zero, add_zero,
              hvz.symm, hyz.symm]
            exact hr
    · simp only [hxz, false_and, ↓reduceIte, hvz.symm, hyz.symm, Ne.symm hxz, Nat.sub_zero,
        add_zero]
      exact hr
  v0 := some v
  v0_spec w hw := by
    injection hw with hw'
    subst hw'
    refine ⟨hvz, ?_⟩
    have h1 := sum_symmSub I.a v x hxv.symm hvx (I.a_symm v x ▸ hvx) v
    have hvy' : 1 ≤ symmSub I.a v x v y := by
      unfold symmSub
      simp only [hxy.symm, and_false, hxv.symm, false_and, ↓reduceIte, Nat.sub_zero]
      exact hvy
    have hyv' : 1 ≤ symmSub I.a v x y v := by
      unfold symmSub
      simp only [hyv, false_and, hxy.symm, ↓reduceIte, Nat.sub_zero]
      rw [I.a_symm]; exact hvy
    have h2 := sum_symmSub (symmSub I.a v x) v y hyv.symm hvy' hyv' v
    have h3 := sum_symmAdd (symmSub (symmSub I.a v x) v y) x y 1 v
    have hdeg_new : ∑ u : V, symmAdd (symmSub (symmSub I.a v x) v y) x y 1 v u = I.deg v - 2 := by
      simp only [hxv.symm, hyv.symm, ↓reduceIte, add_zero] at h1 h2 h3
      unfold deg
      omega
    have hdeg_ge2 : 2 ≤ I.deg v := by
      unfold deg
      have hpair : ({x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := I.a v) hpair
      rw [Finset.sum_pair hxy] at hle
      omega
    have hcast : (∑ u : V, ((symmAdd (symmSub (symmSub I.a v x) v y) x y 1 v u : ℕ) : ℤ)) =
        (I.deg v : ℤ) - 2 := by
      rw [← Nat.cast_sum, hdeg_new]
      omega
    simp only [↓reduceIte]
    rw [hcast]
    have hring : 2 * (I.p v - 1) - ((I.deg v : ℤ) - 2) = I.bal {v} := by
      unfold bal; simp; ring
    rw [hring]
    exact hqv

lemma liftZeroVertex_props (I : RootInst m V) (hI : I.Admissible)
    (v x y : V) (hvz : v ≠ I.z) (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v) (hyz : y ≠ I.z)
    (hvx : 1 ≤ I.a v x) (hvy : 1 ≤ I.a v y) (hqv : I.q {v} = 0)
    (hv0_ok : ∀ w, I.v0 = some w → w = v)
    (hslack : ∀ S : Finset V, 2 ≤ S.card → I.z ∉ S → S ≠ {I.z}ᶜ →
      2 * m - 2 + I.q S + 2 ≤ I.cut S) :
    let J := I.liftZeroVertex v x y hvz hxy hxv hyv hyz hvx hvy hqv
    J.measure < I.measure ∧ J.Admissible ∧ (J.HasExtension → I.HasExtension) := by
  intro J
  have hvy' : 1 ≤ symmSub I.a v x v y := by
    unfold symmSub
    simp only [hxy.symm, and_false, hxv.symm, false_and, ↓reduceIte, Nat.sub_zero]
    exact hvy
  have hyv' : 1 ≤ symmSub I.a v x y v := by
    unfold symmSub
    simp only [hyv, false_and, hxy.symm, ↓reduceIte, Nat.sub_zero]
    rw [I.a_symm]; exact hvy
  have hdegJ : ∀ u : V, J.deg u = I.deg u - (if u = v then 2 else 0) := by
    intro u
    have h1 := sum_symmSub I.a v x hxv.symm hvx (I.a_symm v x ▸ hvx) u
    have h2 := sum_symmSub (symmSub I.a v x) v y hyv.symm hvy' hyv' u
    have h3 := sum_symmAdd (symmSub (symmSub I.a v x) v y) x y 1 u
    change ∑ w : V, symmAdd (symmSub (symmSub I.a v x) v y) x y 1 u w = _
    by_cases huv : u = v
    · subst huv
      simp only [hxv.symm, hyv.symm, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
      unfold deg; omega
    · by_cases hux : u = x
      · subst hux
        simp only [huv, hxy, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
        unfold deg; omega
      · by_cases huy : u = y
        · subst huy
          simp only [huv, hux, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
          unfold deg; omega
        · simp only [huv, hux, huy, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
          unfold deg; omega
  have hdegv_ge2 : 2 ≤ I.deg v := by
    unfold deg
    have hle := Finset.sum_le_sum_of_subset (f := I.a v) (Finset.subset_univ ({x, y} : Finset V))
    rw [Finset.sum_pair hxy] at hle
    omega
  have htotJ : J.totalEdges + 1 = I.totalEdges := by
    have h1 : 2 * J.totalEdges = ∑ u : V, J.deg u := J.two_mul_internalEdges Finset.univ
    have h2 : 2 * I.totalEdges = ∑ u : V, I.deg u := I.two_mul_internalEdges Finset.univ
    have hsum : (∑ u : V, J.deg u) + 2 = ∑ u : V, I.deg u := by
      have hterm : (∑ u : V, J.deg u) + (∑ u : V, if u = v then 2 else 0) = ∑ u : V, I.deg u := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have := hdegJ u
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte] at this ⊢; omega
        · simp only [huv, ↓reduceIte] at this ⊢; omega
      simpa using hterm
    omega
  have hdzJ : J.deg I.z = I.deg I.z := by
    have := hdegJ I.z
    simpa [hvz.symm] using this
  have hmeas : J.measure < I.measure := by
    unfold measure
    have hnr1 := J.totalEdges_eq_nonRootEdges_add_deg_root
    have hnr2 := I.totalEdges_eq_nonRootEdges_add_deg_root
    change J.totalEdges = J.nonRootEdges + J.deg I.z at hnr1
    omega
  have hbalJ : ∀ S : Finset V, J.bal S = I.bal S := by
    intro S
    unfold bal
    have hp : ∑ u ∈ S, J.p u = (∑ u ∈ S, I.p u) - (if v ∈ S then 1 else 0) := by
      have h1 : ∑ u ∈ S, J.p u = ∑ u ∈ S, (I.p u - if u = v then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [J, liftZeroVertex]
        split_ifs with h <;> [subst h; skip] <;> ring
      rw [h1, Finset.sum_sub_distrib]
      congr 1
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [huv]
        · intro h; exact (h hvS).elim
      · simp only [hvS, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ v from fun h ↦ hvS (h ▸ hu)]
    have hd : ∑ u ∈ S, (J.deg u : ℤ) = (∑ u ∈ S, (I.deg u : ℤ)) - (if v ∈ S then 2 else 0) := by
      have h1 : ∑ u ∈ S, (J.deg u : ℤ) =
          ∑ u ∈ S, ((I.deg u : ℤ) - if u = v then (2 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdu := hdegJ u
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte] at hdu ⊢; omega
        · simp only [huv, ↓reduceIte] at hdu ⊢; omega
      rw [h1, Finset.sum_sub_distrib]
      congr 1
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [huv]
        · intro h; exact (h hvS).elim
      · simp only [hvS, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ v from fun h ↦ hvS (h ▸ hu)]
    rw [hp, hd]
    split_ifs <;> ring
  have hcutJ : ∀ S : Finset V, I.cut S ≤ J.cut S + 2 := by
    intro S
    have h1 := cut_symmSub I.a v x hxv.symm hvx (I.a_symm v x ▸ hvx) S
    have h2 := cut_symmSub (symmSub I.a v x) v y hyv.symm hvy' hyv' S
    have h3 := cut_symmAdd (symmSub (symmSub I.a v x) v y) x y 1 S
    change ∑ u ∈ S, ∑ w ∈ Sᶜ, I.a u w ≤
      (∑ u ∈ S, ∑ w ∈ Sᶜ, symmAdd (symmSub (symmSub I.a v x) v y) x y 1 u w) + 2
    by_cases hv : v ∈ S <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp only [hv, hx, hy, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ↓reduceIte] at h1 h2 h3 <;> omega
  have hAdm : J.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : ∑ u : V, J.p u = (∑ u : V, I.p u) - 1 := by
        have h1 : ∑ u : V, J.p u = ∑ u : V, (I.p u - if u = v then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, liftZeroVertex]
          split_ifs with h <;> [subst h; skip] <;> ring
        rw [h1, Finset.sum_sub_distrib]
        simp
      rw [hsp, show (J.totalEdges : ℤ) = (I.totalEdges : ℤ) - 1 by omega]
      exact hI.sum_mod.sub_right 1
    · have hsr : ∑ u : V, J.rOut u = ∑ u : V, I.rOut u := by
        dsimp only [J, liftZeroVertex]
        by_cases h : x = I.z ∧ 1 ≤ I.rOut v
        · simp only [h, and_self, ↓reduceIte]
          have hsub : (∑ u : V, (I.rOut u - if u = v then 1 else 0)) +
              (∑ u : V, if u = v then 1 else 0) = ∑ u : V, I.rOut u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases huv : u = v
            · subst huv; simp only [↓reduceIte]; omega
            · simp [huv]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsub ⊢
          omega
        · simp only [h, ↓reduceIte]
      have hcast : ∑ u : V, (J.rOut u : ℤ) = ∑ u : V, (I.rOut u : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, hsr]
      change ∑ u : V, (J.rOut u : ℤ) ≡ (if I.z = v then I.p v - 1 else I.p I.z) [ZMOD m]
      rw [hcast]
      simp only [hvz.symm, ↓reduceIte]
      exact hI.root_mod
    · change J.deg I.z ≤ 2 * m - 2 + defect m (J.bal {I.z})
      rw [hdzJ, hbalJ]
      exact hI.root_deg
    · intro S hSne hzS hScompl hv0S
      change 2 * m - 2 + defect m (J.bal S) ≤ J.cut S
      rw [hbalJ S]
      by_cases hcard1 : S.card = 1
      · rcases Finset.card_eq_one.mp hcard1 with ⟨u, rfl⟩
        have huv : u ≠ v := fun h ↦ hv0S v rfl (by simp [h])
        rw [J.cut_singleton u, hdegJ u]
        simp only [huv, ↓reduceIte, Nat.sub_zero]
        rw [← I.cut_singleton u]
        refine hI.cut_bound {u} hSne hzS hScompl fun w hw heq ↦ ?_
        have hwv : w = v := hv0_ok w hw
        have : u = v := by simpa [hwv] using heq
        exact huv this
      · have hcard2 : 2 ≤ S.card := by
          have := Finset.card_pos.mpr hSne
          omega
        have hsl := hslack S hcard2 hzS hScompl
        unfold q at hsl
        have hcj := hcutJ S
        omega
  refine ⟨hmeas, hAdm, fun hExt ↦ ?_⟩
  rcases hExt with ⟨d', hd'_diag, hd'_sum, hd'_rOut, hd'_rIn, hd'_mod⟩
  -- Pullback helper given direction a -> b (either x -> y or y -> x) matching root preorientation
  have hpull : ∀ (a b : V), a ≠ b → a ≠ v → b ≠ v →
      (a = x ∧ b = y ∨ a = y ∧ b = x) → 1 ≤ d' a b →
      (∀ u, dirAdd (dirAdd (dirSub d' a b 1) a v 1) v b 1 I.z u = I.rOut u) →
      (∀ u, dirAdd (dirAdd (dirSub d' a b 1) a v 1) v b 1 u I.z = I.rIn u) →
      I.HasExtension := by
    intro a b hab hav hbv hpair h1 hrO_ok hrI_ok
    let d : V → V → ℕ := dirAdd (dirAdd (dirSub d' a b 1) a v 1) v b 1
    refine ⟨d, ?_, ?_, hrO_ok, hrI_ok, ?_⟩
    · intro u
      unfold d dirAdd dirSub
      have hne1 : ¬ (u = a ∧ u = b) := fun ⟨h1', h2'⟩ ↦ hab (h1'.symm.trans h2')
      have hne2 : ¬ (u = a ∧ u = v) := fun ⟨h1', h2'⟩ ↦ hav (h1'.symm.trans h2')
      have hne3 : ¬ (u = v ∧ u = b) := fun ⟨h1', h2'⟩ ↦ hbv (h2'.symm.trans h1')
      simp [hne1, hne2, hne3, hd'_diag]
    · intro u w
      have hsum_fn : (fun s t ↦ d' s t + d' t s) =
          symmAdd (symmSub (symmSub I.a v x) v y) x y 1 := by
        funext s t; exact hd'_sum s t
      have hsub_fn : (fun s t ↦ dirSub d' a b 1 s t + dirSub d' a b 1 t s) =
          symmSub (fun s t ↦ d' s t + d' t s) a b := by
        funext s t; exact dirSub_symm_sum d' hab h1 s t
      have hadd1_fn : (fun s t ↦ dirAdd (dirSub d' a b 1) a v 1 s t +
          dirAdd (dirSub d' a b 1) a v 1 t s) =
          symmAdd (fun s t ↦ dirSub d' a b 1 s t + dirSub d' a b 1 t s) a v 1 := by
        funext s t; exact dirAdd_symm_sum _ a v 1 s t
      unfold d
      rw [dirAdd_symm_sum, hadd1_fn, hsub_fn, hsum_fn]
      have hcancel1 : symmSub (symmAdd (symmSub (symmSub I.a v x) v y) x y 1) x y =
          symmSub (symmSub I.a v x) v y := by
        funext s t; exact symmSub_symmAdd_cancel _ hxy s t
      have hcancel2 : symmSub (symmAdd (symmSub (symmSub I.a v x) v y) x y 1) y x =
          symmSub (symmSub I.a v x) v y := by
        funext s t
        rw [symmSub_comm_edges _ y x]
        exact symmSub_symmAdd_cancel _ hxy s t
      have hadd_vy : symmAdd (symmSub (symmSub I.a v x) v y) v y 1 = symmSub I.a v x := by
        funext s t; exact symmAdd_symmSub_cancel _ hyv.symm hvy' hyv' s t
      have hadd_vx : symmAdd (symmSub I.a v x) v x 1 = I.a := by
        funext s t; exact symmAdd_symmSub_cancel _ hxv.symm hvx (I.a_symm v x ▸ hvx) s t
      have hcomm : ∀ (f : V → V → ℕ) (p q : V), symmAdd f p q 1 = symmAdd f q p 1 :=
        fun f p q ↦ funext fun s ↦ funext fun t ↦ symmAdd_comm_edges f p q 1 s t
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcancel1, hcomm _ a v]
        have hswap : symmAdd (symmAdd (symmSub (symmSub I.a v a) v b) v a 1) v b 1 u w =
            symmAdd (symmAdd (symmSub (symmSub I.a v a) v b) v b 1) v a 1 u w := by
          unfold symmAdd; omega
        rw [hswap, hadd_vy, hadd_vx]
      · rw [hcancel2, hcomm _ a v, hadd_vy, hadd_vx]
    · intro u
      have hsum : ∑ w : V, d u w = (∑ w : V, d' u w) + if u = v then 1 else 0 := by
        unfold d
        rw [sum_dirAdd, sum_dirAdd, sum_dirSub d' a b 1 h1]
        have hle : (if u = a then 1 else 0) ≤ ∑ w : V, d' u w := by
          by_cases hua : u = a
          · subst hua
            have : d' u b ≤ ∑ w : V, d' u w :=
              Finset.single_le_sum (f := d' u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
            simp only [↓reduceIte]; omega
          · simp [hua]
        omega
      have hcast : ∑ w : V, (d u w : ℤ) =
          (∑ w : V, (d' u w : ℤ)) + if u = v then (1 : ℤ) else 0 := by
        have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum
        simpa [Nat.cast_sum] using this
      rw [hcast]
      have hmod := hd'_mod u
      dsimp only [J, liftZeroVertex] at hmod
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte] at hmod ⊢
        simpa [sub_add_cancel] using hmod.add_right 1
      · simp only [huv, ↓reduceIte, add_zero] at hmod ⊢
        exact hmod
  by_cases hxz : x = I.z
  · have hazv : 1 ≤ I.a I.z v := by rw [← hxz, I.a_symm]; exact hvx
    have hrv := I.r_sum v
    by_cases hou : 1 ≤ I.rOut v
    · have h1 : 1 ≤ d' x y := by
        have := hd'_rOut y
        dsimp only [J, liftZeroVertex] at this
        simp only [hxz, true_and, hou, ↓reduceIte] at this
        rw [hxz]
        omega
      refine hpull x y hxy hxv hyv (Or.inl ⟨rfl, rfl⟩) h1 (fun u ↦ ?_) (fun u ↦ ?_)
      · have hrO := hd'_rOut u
        dsimp only [J, liftZeroVertex] at hrO
        simp only [hxz, true_and, hou, ↓reduceIte] at hrO
        unfold dirAdd dirSub
        rw [hrO, hxz]
        by_cases huv : u = v
        · subst huv; simp only [hyv.symm, hvz.symm, ↓reduceIte, and_false, and_true]; omega
        · by_cases huy : u = y
          · subst huy; simp only [huv, hvz.symm, ↓reduceIte, and_true, and_false]; omega
          · simp [huv, huy, hvz.symm]
      · have hrI := hd'_rIn u
        dsimp only [J, liftZeroVertex] at hrI
        have hno : ¬ I.rOut v = 0 := by omega
        simp only [hxz, true_and, hno, ↓reduceIte] at hrI
        unfold dirAdd dirSub
        rw [hrI, hxz]
        simp [hyz.symm, hvz.symm]
    · have hou0 : I.rOut v = 0 := by omega
      have hno : ¬ 1 ≤ I.rOut v := by omega
      have hin : 1 ≤ I.rIn v := by omega
      have h1 : 1 ≤ d' y x := by
        have := hd'_rIn y
        dsimp only [J, liftZeroVertex] at this
        simp only [hxz, true_and, hou0, ↓reduceIte] at this
        rw [hxz]
        omega
      refine hpull y x hxy.symm hyv hxv (Or.inr ⟨rfl, rfl⟩) h1 (fun u ↦ ?_) (fun u ↦ ?_)
      · have hrO := hd'_rOut u
        dsimp only [J, liftZeroVertex] at hrO
        simp only [hxz, true_and, hno, ↓reduceIte] at hrO
        unfold dirAdd dirSub
        rw [hrO, hxz]
        simp [hyz.symm, hvz.symm]
      · have hrI := hd'_rIn u
        dsimp only [J, liftZeroVertex] at hrI
        simp only [hxz, true_and, hou0, ↓reduceIte] at hrI
        unfold dirAdd dirSub
        rw [hrI, hxz]
        by_cases huv : u = v
        · subst huv; simp only [hyv.symm, ↓reduceIte, and_true, false_and]; omega
        · by_cases huy : u = y
          · subst huy; simp only [huv, hvz.symm, ↓reduceIte, and_true, and_false]; omega
          · simp [huv, huy, hvz.symm]
  · have hsum_xy : d' x y + d' y x = I.a x y + 1 := by
      have hs := hd'_sum x y
      change d' x y + d' y x = symmAdd (symmSub (symmSub I.a v x) v y) x y 1 x y at hs
      unfold symmAdd symmSub at hs
      simp only [hxv, hyv, hxy, hxy.symm, false_and, and_false, and_self, ↓reduceIte,
        Nat.sub_zero, add_zero] at hs
      exact hs
    by_cases h1 : 1 ≤ d' x y
    · refine hpull x y hxy hxv hyv (Or.inl ⟨rfl, rfl⟩) h1 (fun u ↦ ?_) (fun u ↦ ?_)
      · have hrO := hd'_rOut u
        dsimp only [J, liftZeroVertex] at hrO
        simp only [hxz, false_and, ↓reduceIte] at hrO
        unfold dirAdd dirSub
        rw [hrO]
        simp [Ne.symm hxz, hvz.symm]
      · have hrI := hd'_rIn u
        dsimp only [J, liftZeroVertex] at hrI
        simp only [hxz, false_and, ↓reduceIte] at hrI
        unfold dirAdd dirSub
        rw [hrI]
        simp [Ne.symm hyz, hvz.symm]
    · have h2 : 1 ≤ d' y x := by omega
      refine hpull y x hxy.symm hyv hxv (Or.inr ⟨rfl, rfl⟩) h2 (fun u ↦ ?_) (fun u ↦ ?_)
      · have hrO := hd'_rOut u
        dsimp only [J, liftZeroVertex] at hrO
        simp only [hxz, false_and, ↓reduceIte] at hrO
        unfold dirAdd dirSub
        rw [hrO]
        simp [Ne.symm hyz, hvz.symm]
      · have hrI := hd'_rIn u
        dsimp only [J, liftZeroVertex] at hrI
        simp only [hxz, false_and, ↓reduceIte] at hrI
        unfold dirAdd dirSub
        rw [hrI]
        simp [Ne.symm hxz, hvz.symm]

end RootInst

end PaperLib.SimpleGraph.ModuloOrientation
