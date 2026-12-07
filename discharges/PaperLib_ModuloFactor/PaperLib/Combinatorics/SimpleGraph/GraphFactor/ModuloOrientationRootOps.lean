/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphFactor.ModuloOrientationOps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Root-Incident and Edge-Deletion Operations for Modulo-`m` Multigraph Orientations

This module implements Operations C–F for the inductive modulo-`m` orientation proof:
subdividing an internal edge through the root, deleting an opposite-sign internal edge, deleting an
incoming root edge, and the final sign-changing root-edge replacement.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph.ModuloOrientation

namespace RootInst

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-! ### 1. Operations C, D, E, F -/

/-! #### Operation C: Subdividing an internal edge `xy` through the root `x → z → y` -/

/-- Subdivide an internal edge `x y` through the root as `x → z → y`, increasing `p z` by `1`. -/
def subdivideToRoot (I : RootInst m V) (x y : V)
    (hxz : x ≠ I.z) (hyz : y ≠ I.z) : RootInst m V where
  a := symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1
  a_symm u w := symmAdd_symm (symmAdd_symm (symmSub_symm I.a_symm x y) I.z x 1) I.z y 1 u w
  a_diag u := symmAdd_diag (symmAdd_diag (symmSub_diag I.a_diag x y) hxz.symm 1) hyz.symm 1 u
  p u := if u = I.z then I.p I.z + 1 else I.p u
  z := I.z
  rOut u := I.rOut u + if u = y then 1 else 0
  rIn u := I.rIn u + if u = x then 1 else 0
  rOut_z := by simp [hyz.symm, I.rOut_z]
  rIn_z := by simp [hxz.symm, I.rIn_z]
  r_sum u := by
    unfold symmAdd symmSub
    have hr := I.r_sum u
    by_cases hux : u = x
    · subst hux
      simp only [hxz.symm, hyz.symm, false_and, and_self, ↓reduceIte, Nat.sub_zero, add_zero]
      by_cases hxy : u = y
      · subst hxy; simp only [and_self, ↓reduceIte]; omega
      · simp only [hxy, ↓reduceIte, and_false, add_zero]; omega
    · by_cases huy : u = y
      · subst huy
        simp only [hux, hxz.symm, hyz.symm, false_and, and_false, and_self, ↓reduceIte,
          Nat.sub_zero, add_zero]
        omega
      · simp only [hux, huy, hxz.symm, hyz.symm, false_and, and_false, ↓reduceIte,
          Nat.sub_zero, add_zero]
        exact hr
  v0 := none
  v0_spec _ h := by simp at h

lemma subdivideToRoot_props (I : RootInst m V) (hm : 3 ≤ m) (hI : I.Admissible)
    (x y : V) (hxy : x ≠ y) (hxz : x ≠ I.z) (hyz : y ≠ I.z)
    (haxy : 1 ≤ I.a x y) (hdz : I.deg I.z ≤ m - 1) (hv0_none : I.v0 = none) :
    let J := I.subdivideToRoot x y hxz hyz
    J.measure < I.measure ∧ J.Admissible ∧ (J.HasExtension → I.HasExtension) := by
  intro J
  have hdegJ : ∀ u : V, J.deg u = I.deg u + if u = I.z then 2 else 0 := by
    intro u
    have h1 := sum_symmSub I.a x y hxy haxy (I.a_symm x y ▸ haxy) u
    have h2 := sum_symmAdd (symmSub I.a x y) I.z x 1 u
    have h3 := sum_symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 u
    change ∑ w : V, symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 u w = _
    by_cases huz : u = I.z
    · subst huz
      simp only [hxz.symm, hyz.symm, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
      unfold deg; omega
    · by_cases hux : u = x
      · subst hux
        simp only [huz, hxy, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
        unfold deg; omega
      · by_cases huy : u = y
        · subst huy
          simp only [huz, hux, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
          unfold deg; omega
        · simp only [huz, hux, huy, ↓reduceIte, add_zero] at h1 h2 h3 ⊢
          unfold deg; omega
  have htotJ : J.totalEdges = I.totalEdges + 1 := by
    have h1 : 2 * J.totalEdges = ∑ u : V, J.deg u := J.two_mul_internalEdges Finset.univ
    have h2 : 2 * I.totalEdges = ∑ u : V, I.deg u := I.two_mul_internalEdges Finset.univ
    have hsum : ∑ u : V, J.deg u = (∑ u : V, I.deg u) + 2 := by
      have : ∑ u : V, J.deg u = ∑ u : V, (I.deg u + if u = I.z then 2 else 0) :=
        Finset.sum_congr rfl fun u _ ↦ hdegJ u
      rw [this, Finset.sum_add_distrib]
      simp
    omega
  have hdzJ : J.deg I.z = I.deg I.z + 2 := by simpa using hdegJ I.z
  have hmeas : J.measure < I.measure := by
    unfold measure
    have hnr1 := J.totalEdges_eq_nonRootEdges_add_deg_root
    have hnr2 := I.totalEdges_eq_nonRootEdges_add_deg_root
    change J.totalEdges = J.nonRootEdges + J.deg I.z at hnr1
    omega
  have hbalJ : ∀ S : Finset V, J.bal S = I.bal S := by
    intro S
    unfold bal
    have hp : ∑ u ∈ S, J.p u = (∑ u ∈ S, I.p u) + if I.z ∈ S then 1 else 0 := by
      have h1 : ∑ u ∈ S, J.p u = ∑ u ∈ S, (I.p u + if u = I.z then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [J, subdivideToRoot]
        split_ifs with h <;> [subst h; skip] <;> ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      by_cases hzS : I.z ∈ S
      · simp only [hzS, ↓reduceIte]
        rw [Finset.sum_eq_single I.z]
        · simp
        · intro u _ huz; simp [huz]
        · intro h; exact (h hzS).elim
      · simp only [hzS, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ I.z from fun h ↦ hzS (h ▸ hu)]
    have hd : ∑ u ∈ S, (J.deg u : ℤ) = (∑ u ∈ S, (I.deg u : ℤ)) + if I.z ∈ S then 2 else 0 := by
      have h1 : ∑ u ∈ S, (J.deg u : ℤ) =
          ∑ u ∈ S, ((I.deg u : ℤ) + if u = I.z then (2 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdu := hdegJ u
        by_cases huz : u = I.z
        · simp only [huz, ↓reduceIte] at hdu ⊢; omega
        · simp only [huz, ↓reduceIte, add_zero] at hdu ⊢; omega
      rw [h1, Finset.sum_add_distrib]
      congr 1
      by_cases hzS : I.z ∈ S
      · simp only [hzS, ↓reduceIte]
        rw [Finset.sum_eq_single I.z]
        · simp
        · intro u _ huz; simp [huz]
        · intro h; exact (h hzS).elim
      · simp only [hzS, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ I.z from fun h ↦ hzS (h ▸ hu)]
    rw [hp, hd]
    split_ifs <;> ring
  have hcutJ : ∀ S : Finset V, I.z ∉ S → I.cut S ≤ J.cut S := by
    intro S hzS
    have h1 := cut_symmSub I.a x y hxy haxy (I.a_symm x y ▸ haxy) S
    have h2 := cut_symmAdd (symmSub I.a x y) I.z x 1 S
    have h3 := cut_symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 S
    change ∑ u ∈ S, ∑ w ∈ Sᶜ, I.a u w ≤
      ∑ u ∈ S, ∑ w ∈ Sᶜ, symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 u w
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp only [hzS, hx, hy, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ↓reduceIte] at h1 h2 h3 <;> omega
  have hAdm : J.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : ∑ u : V, J.p u = (∑ u : V, I.p u) + 1 := by
        have h1 : ∑ u : V, J.p u = ∑ u : V, (I.p u + if u = I.z then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, subdivideToRoot]
          split_ifs with h <;> [subst h; skip] <;> ring
        rw [h1, Finset.sum_add_distrib]
        simp
      rw [hsp, show (J.totalEdges : ℤ) = (I.totalEdges : ℤ) + 1 by omega]
      exact hI.sum_mod.add_right 1
    · have hsr : ∑ u : V, (J.rOut u : ℤ) = (∑ u : V, (I.rOut u : ℤ)) + 1 := by
        have h1 : ∑ u : V, (J.rOut u : ℤ) =
            ∑ u : V, ((I.rOut u : ℤ) + if u = y then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, subdivideToRoot]
          split_ifs <;> push_cast <;> ring
        rw [h1, Finset.sum_add_distrib]
        simp
      change ∑ u : V, (J.rOut u : ℤ) ≡ (if I.z = I.z then I.p I.z + 1 else I.p I.z) [ZMOD m]
      rw [hsr]
      simp only [↓reduceIte]
      exact hI.root_mod.add_right 1
    · change J.deg I.z ≤ 2 * m - 2 + J.q {I.z}
      omega
    · intro S hSne hzS hScompl _
      change 2 * m - 2 + defect m (J.bal S) ≤ J.cut S
      rw [hbalJ S]
      have hcut := hcutJ S hzS
      have hbound := hI.cut_bound S hSne hzS hScompl (fun w hw ↦ by simp [hv0_none] at hw)
      unfold q at hbound
      omega
  refine ⟨hmeas, hAdm, fun hExt ↦ ?_⟩
  rcases hExt with ⟨d', hd'_diag, hd'_sum, hd'_rOut, hd'_rIn, hd'_mod⟩
  have h1_xz : 1 ≤ d' x I.z := by
    have := hd'_rIn x
    dsimp only [J, subdivideToRoot] at this
    simp only [↓reduceIte] at this
    omega
  have h1_zy : 1 ≤ d' I.z y := by
    have := hd'_rOut y
    dsimp only [J, subdivideToRoot] at this
    simp only [↓reduceIte] at this
    omega
  have h1_zy' : 1 ≤ dirSub d' x I.z 1 I.z y := by
    unfold dirSub
    simp only [hxz.symm, false_and, ↓reduceIte, Nat.sub_zero]
    exact h1_zy
  let d : V → V → ℕ := dirAdd (dirSub (dirSub d' x I.z 1) I.z y 1) x y 1
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold d dirAdd dirSub
    have hne : ¬ (u = x ∧ u = y) := fun ⟨a, b⟩ ↦ hxy (a.symm.trans b)
    simp [hne, hd'_diag]
  · intro u w
    have hsum_fn : (fun s t ↦ d' s t + d' t s) =
        symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 := by
      funext s t; exact hd'_sum s t
    have hsub1 : (fun s t ↦ dirSub d' x I.z 1 s t + dirSub d' x I.z 1 t s) =
        symmSub (fun s t ↦ d' s t + d' t s) x I.z := by
      funext s t; exact dirSub_symm_sum d' hxz h1_xz s t
    have hsub2 : (fun s t ↦ dirSub (dirSub d' x I.z 1) I.z y 1 s t +
        dirSub (dirSub d' x I.z 1) I.z y 1 t s) =
        symmSub (fun s t ↦ dirSub d' x I.z 1 s t + dirSub d' x I.z 1 t s) I.z y := by
      funext s t; exact dirSub_symm_sum _ hyz.symm h1_zy' s t
    have hc1 : symmSub (symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1) x I.z =
        symmAdd (symmSub I.a x y) I.z y 1 := by
      funext s t
      have hswap : symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 s t =
          symmAdd (symmAdd (symmSub I.a x y) I.z y 1) x I.z 1 s t := by
        unfold symmAdd; omega
      have hswap_fn : symmAdd (symmAdd (symmSub I.a x y) I.z x 1) I.z y 1 =
          symmAdd (symmAdd (symmSub I.a x y) I.z y 1) x I.z 1 := by
        funext a b; unfold symmAdd; omega
      rw [hswap_fn]
      exact symmSub_symmAdd_cancel _ hxz s t
    have hc2 : symmSub (symmAdd (symmSub I.a x y) I.z y 1) I.z y = symmSub I.a x y := by
      funext s t; exact symmSub_symmAdd_cancel _ hyz.symm s t
    unfold d
    rw [dirAdd_symm_sum, hsub2, hsub1, hsum_fn, hc1, hc2]
    exact symmAdd_symmSub_cancel I.a hxy haxy (I.a_symm x y ▸ haxy) u w
  · intro u
    have hrO := hd'_rOut u
    dsimp only [J, subdivideToRoot] at hrO
    unfold d dirAdd dirSub
    rw [hrO]
    by_cases huy : u = y
    · subst huy; simp [hxz.symm]
    · simp [huy, hxz.symm]
  · intro u
    have hrI := hd'_rIn u
    dsimp only [J, subdivideToRoot] at hrI
    unfold d dirAdd dirSub
    rw [hrI]
    by_cases hux : u = x
    · subst hux; simp [hyz.symm]
    · simp [hux, hyz.symm]
  · intro u
    have hsum : (∑ w : V, d u w) + (if u = I.z then 1 else 0) = ∑ w : V, d' u w := by
      unfold d
      rw [sum_dirAdd, sum_dirSub _ I.z y 1 h1_zy', sum_dirSub d' x I.z 1 h1_xz]
      have hle_x : (if u = x then 1 else 0) ≤ ∑ w : V, d' u w := by
        by_cases hux : u = x
        · subst hux
          have := Finset.single_le_sum (f := d' u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ I.z)
          simp only [↓reduceIte]; omega
        · simp [hux]
      have hle_z : (if u = I.z then 1 else 0) ≤ (∑ w : V, d' u w) - (if u = x then 1 else 0) := by
        by_cases huz : u = I.z
        · subst huz
          have := Finset.single_le_sum (f := d' I.z) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)
          simp only [↓reduceIte, hxz.symm, Nat.sub_zero]; omega
        · simp [huz]
      by_cases hux : u = x <;> by_cases huz : u = I.z <;> simp_all
    have hcast : (∑ w : V, (d u w : ℤ)) =
        (∑ w : V, (d' u w : ℤ)) - if u = I.z then (1 : ℤ) else 0 := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum
      simp only [Nat.cast_add, Nat.cast_sum] at this
      split_ifs at this ⊢ <;> push_cast at this <;> linarith
    rw [hcast]
    have hmod := hd'_mod u
    dsimp only [J, subdivideToRoot] at hmod
    by_cases huz : u = I.z
    · simp only [huz, ↓reduceIte] at hmod ⊢
      simpa [add_sub_cancel_right] using hmod.sub_right 1
    · simp only [huz, ↓reduceIte, sub_zero] at hmod ⊢
      exact hmod

/-! #### Operation D: Deleting a non-root edge `xy` with opposite-sign endpoints -/

/-- Delete one internal edge `x y` (both non-root) and decrease `p x` by `1`. -/
def deleteOppositeEdge (I : RootInst m V) (x y : V)
    (hxz : x ≠ I.z) (hyz : y ≠ I.z) : RootInst m V where
  a := symmSub I.a x y
  a_symm u w := symmSub_symm I.a_symm x y u w
  a_diag u := symmSub_diag I.a_diag x y u
  p u := if u = x then I.p x - 1 else I.p u
  z := I.z
  rOut := I.rOut
  rIn := I.rIn
  rOut_z := I.rOut_z
  rIn_z := I.rIn_z
  r_sum u := by
    unfold symmSub
    simp only [hxz.symm, hyz.symm, false_and, ↓reduceIte, Nat.sub_zero]
    exact I.r_sum u
  v0 := none
  v0_spec _ h := by simp at h

lemma deleteOppositeEdge_props (I : RootInst m V) (hm : 1 ≤ m) (hI : I.Admissible)
    (x y : V) (hxy : x ≠ y) (hxz : x ≠ I.z) (hyz : y ≠ I.z)
    (haxy : 1 ≤ I.a x y)
    (htx : 0 < I.t {x}) (hty : I.t {y} < 0 ∨ I.t {y} = m)
    (hv0_none : I.v0 = none)
    (hslack : ∀ S : Finset V, 2 ≤ S.card → I.z ∉ S → S ≠ {I.z}ᶜ →
      2 * m - 2 + I.q S + 2 ≤ I.cut S) :
    let J := I.deleteOppositeEdge x y hxz hyz
    J.measure < I.measure ∧ J.Admissible ∧ (J.HasExtension → I.HasExtension) := by
  intro J
  have hdegJ : ∀ u : V, J.deg u + (if u = x then 1 else 0) + (if u = y then 1 else 0) = I.deg u :=
    fun u ↦ sum_symmSub I.a x y hxy haxy (I.a_symm x y ▸ haxy) u
  have htotJ : J.totalEdges + 1 = I.totalEdges := by
    have h1 : 2 * J.totalEdges = ∑ u : V, J.deg u := J.two_mul_internalEdges Finset.univ
    have h2 : 2 * I.totalEdges = ∑ u : V, I.deg u := I.two_mul_internalEdges Finset.univ
    have hsum : (∑ u : V, J.deg u) + 2 = ∑ u : V, I.deg u := by
      have hterm : (∑ u : V, J.deg u) + (∑ u : V, if u = x then 1 else 0) +
          (∑ u : V, if u = y then 1 else 0) = ∑ u : V, I.deg u := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ hdegJ u
      simpa using hterm
    omega
  have hdzJ : J.deg I.z = I.deg I.z := by
    have := hdegJ I.z
    simp only [hxz.symm, hyz.symm, ↓reduceIte, add_zero] at this
    exact this
  have hmeas : J.measure < I.measure := by
    unfold measure
    have hnr1 := J.totalEdges_eq_nonRootEdges_add_deg_root
    have hnr2 := I.totalEdges_eq_nonRootEdges_add_deg_root
    change J.totalEdges = J.nonRootEdges + J.deg I.z at hnr1
    omega
  have hbalJ : ∀ S : Finset V,
      J.bal S = I.bal S - (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
    intro S
    unfold bal
    have hp : ∑ u ∈ S, J.p u = (∑ u ∈ S, I.p u) - (if x ∈ S then 1 else 0) := by
      have h1 : ∑ u ∈ S, J.p u = ∑ u ∈ S, (I.p u - if u = x then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [J, deleteOppositeEdge]
        split_ifs with h <;> [subst h; skip] <;> ring
      rw [h1, Finset.sum_sub_distrib]
      congr 1
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp
        · intro u _ hux; simp [hux]
        · intro h; exact (h hxS).elim
      · simp only [hxS, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ x from fun h ↦ hxS (h ▸ hu)]
    have hd : ∑ u ∈ S, (J.deg u : ℤ) =
        (∑ u ∈ S, (I.deg u : ℤ)) - (if x ∈ S then 1 else 0) - (if y ∈ S then 1 else 0) := by
      have h1 : ∑ u ∈ S, (J.deg u : ℤ) =
          ∑ u ∈ S, ((I.deg u : ℤ) - (if u = x then (1 : ℤ) else 0) -
            (if u = y then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdu := hdegJ u
        by_cases hux : u = x
        · subst hux
          simp only [hxy, ↓reduceIte, add_zero, sub_zero] at hdu ⊢; omega
        · by_cases huy : u = y
          · subst huy
            simp only [hux, ↓reduceIte, add_zero, sub_zero] at hdu ⊢; omega
          · simp only [hux, huy, ↓reduceIte, add_zero, sub_zero] at hdu ⊢; omega
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h hxS).elim
        · simp only [hxS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ x from fun h ↦ hxS (h ▸ hu)]
      · by_cases hyS : y ∈ S
        · simp only [hyS, ↓reduceIte]
          rw [Finset.sum_eq_single y]
          · simp
          · intro u _ huy; simp [huy]
          · intro h; exact (h hyS).elim
        · simp only [hyS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ y from fun h ↦ hyS (h ▸ hu)]
    rw [hp, hd]
    split_ifs <;> ring
  have hcutJ : ∀ S : Finset V,
      J.cut S + (if x ∈ S ∧ y ∉ S then 1 else 0) + (if y ∈ S ∧ x ∉ S then 1 else 0) = I.cut S :=
    fun S ↦ cut_symmSub I.a x y hxy haxy (I.a_symm x y ▸ haxy) S
  have hAdm : J.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : ∑ u : V, J.p u = (∑ u : V, I.p u) - 1 := by
        have h1 : ∑ u : V, J.p u = ∑ u : V, (I.p u - if u = x then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, deleteOppositeEdge]
          split_ifs with h <;> [subst h; skip] <;> ring
        rw [h1, Finset.sum_sub_distrib]
        simp
      rw [hsp, show (J.totalEdges : ℤ) = (I.totalEdges : ℤ) - 1 by omega]
      exact hI.sum_mod.sub_right 1
    · change ∑ u : V, (I.rOut u : ℤ) ≡ (if I.z = x then I.p x - 1 else I.p I.z) [ZMOD m]
      simp only [hxz.symm, ↓reduceIte]
      exact hI.root_mod
    · change J.deg I.z ≤ 2 * m - 2 + defect m (J.bal {I.z})
      rw [hdzJ, hbalJ {I.z}]
      simp only [Finset.mem_singleton, hxz, hyz, ↓reduceIte, sub_zero, add_zero]
      exact hI.root_deg
    · intro S hSne hzS hScompl _
      change 2 * m - 2 + defect m (J.bal S) ≤ J.cut S
      rw [hbalJ S]
      by_cases hcard1 : S.card = 1
      · rcases Finset.card_eq_one.mp hcard1 with ⟨u, rfl⟩
        have hbound := hI.cut_bound {u} hSne hzS hScompl (fun w hw ↦ by simp [hv0_none] at hw)
        unfold q at hbound
        have hcutu := hcutJ {u}
        by_cases hux : u = x
        · subst hux
          simp only [Finset.mem_singleton, hxy.symm, ↓reduceIte, add_zero,
            not_false_eq_true, and_self, false_and] at hcutu ⊢
          have hdec : defect m (I.bal {u} - 1) + 1 = defect m (I.bal {u}) :=
            defect_sub_one_of_pos hm htx
          omega
        · by_cases huy : u = y
          · subst huy
            simp only [Finset.mem_singleton, hxy, ↓reduceIte, sub_zero, add_zero,
              not_false_eq_true, and_self, false_and] at hcutu ⊢
            have hdec : defect m (I.bal {u} + 1) + 1 = defect m (I.bal {u}) := by
              rcases hty with hneg | htop
              · exact defect_add_one_of_neg hm hneg
              · exact defect_add_one_of_eq_m hm htop
            omega
          · simp only [Finset.mem_singleton, Ne.symm hux, Ne.symm huy, ↓reduceIte, sub_zero,
              add_zero, false_and] at hcutu ⊢
            omega
      · have hcard2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
        have hsl := hslack S hcard2 hzS hScompl
        unfold q at hsl
        have hcutS := hcutJ S
        by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
        · simp only [hxS, hyS, not_true_eq_false, and_false, ↓reduceIte, add_zero] at hcutS ⊢
          have : I.bal S - 1 + 1 = I.bal S := by ring
          rw [this]; omega
        · simp only [hxS, hyS, not_false_eq_true, and_self, false_and, ↓reduceIte,
            add_zero] at hcutS ⊢
          have hle := defect_sub_one_le hm (I.bal S)
          omega
        · simp only [hxS, hyS, not_false_eq_true, and_self, false_and, ↓reduceIte,
            sub_zero, add_zero] at hcutS ⊢
          have hle := defect_add_one_le hm (I.bal S)
          omega
        · simp only [hxS, hyS, false_and, ↓reduceIte, sub_zero, add_zero] at hcutS ⊢
          omega
  refine ⟨hmeas, hAdm, fun hExt ↦ ?_⟩
  rcases hExt with ⟨d', hd'_diag, hd'_sum, hd'_rOut, hd'_rIn, hd'_mod⟩
  let d : V → V → ℕ := dirAdd d' x y 1
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold d dirAdd
    have hne : ¬ (u = x ∧ u = y) := fun ⟨a, b⟩ ↦ hxy (a.symm.trans b)
    simp [hne, hd'_diag]
  · intro u w
    have hsum_fn : (fun s t ↦ d' s t + d' t s) = symmSub I.a x y := by
      funext s t; exact hd'_sum s t
    unfold d
    rw [dirAdd_symm_sum, hsum_fn]
    exact symmAdd_symmSub_cancel I.a hxy haxy (I.a_symm x y ▸ haxy) u w
  · intro u
    unfold d dirAdd
    simp only [hxz.symm, false_and, ↓reduceIte, add_zero]
    exact hd'_rOut u
  · intro u
    unfold d dirAdd
    simp only [hyz.symm, and_false, ↓reduceIte, add_zero]
    exact hd'_rIn u
  · intro u
    have hsum := sum_dirAdd d' x y 1 u
    have hcast : ∑ w : V, (d u w : ℤ) =
        (∑ w : V, (d' u w : ℤ)) + if u = x then (1 : ℤ) else 0 := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum
      simpa [d, Nat.cast_sum] using this
    rw [hcast]
    have hmod := hd'_mod u
    dsimp only [J, deleteOppositeEdge] at hmod
    by_cases hux : u = x
    · simp only [hux, ↓reduceIte] at hmod ⊢
      simpa [sub_add_cancel] using hmod.add_right 1
    · simp only [hux, ↓reduceIte, add_zero] at hmod ⊢
      exact hmod

/-! #### Operation E: Deleting an incoming root edge `x → z` (secondary minimality) -/

/-- Delete one preoriented incoming root edge `x → z` and decrease `p x` by `1`. -/
def deleteRootInEdge (I : RootInst m V) (x : V) (hxz : x ≠ I.z)
    (hrIn : 1 ≤ I.rIn x) : RootInst m V where
  a := symmSub I.a I.z x
  a_symm u w := symmSub_symm I.a_symm I.z x u w
  a_diag u := symmSub_diag I.a_diag I.z x u
  p u := if u = x then I.p x - 1 else I.p u
  z := I.z
  rOut := I.rOut
  rIn u := I.rIn u - if u = x then 1 else 0
  rOut_z := I.rOut_z
  rIn_z := by simp [hxz.symm, I.rIn_z]
  r_sum u := by
    unfold symmSub
    have hr := I.r_sum u
    by_cases hux : u = x
    · subst hux
      simp only [hxz.symm, and_self, false_and, ↓reduceIte, Nat.sub_zero]
      omega
    · simp only [hux, hxz.symm, and_false, false_and, ↓reduceIte, Nat.sub_zero]
      exact hr
  v0 := none
  v0_spec _ h := by simp at h

lemma deleteRootInEdge_props (I : RootInst m V) (hm : 1 ≤ m) (hI : I.Admissible)
    (x : V) (hxz : x ≠ I.z) (hrIn : 1 ≤ I.rIn x) (htx : 0 < I.t {x})
    (hv0_none : I.v0 = none)
    (hslack : ∀ S : Finset V, 2 ≤ S.card → I.z ∉ S → S ≠ {I.z}ᶜ →
      2 * m - 2 + I.q S + 2 ≤ I.cut S) :
    let J := I.deleteRootInEdge x hxz hrIn
    J.measure = I.measure ∧ J.totalEdges < I.totalEdges ∧
      J.Admissible ∧ (J.HasExtension → I.HasExtension) := by
  intro J
  have hazx : 1 ≤ I.a I.z x := by have := I.r_sum x; omega
  have hdegJ : ∀ u : V, J.deg u + (if u = I.z then 1 else 0) + (if u = x then 1 else 0) = I.deg u :=
    fun u ↦ sum_symmSub I.a I.z x hxz.symm hazx (I.a_symm I.z x ▸ hazx) u
  have htotJ : J.totalEdges + 1 = I.totalEdges := by
    have h1 : 2 * J.totalEdges = ∑ u : V, J.deg u := J.two_mul_internalEdges Finset.univ
    have h2 : 2 * I.totalEdges = ∑ u : V, I.deg u := I.two_mul_internalEdges Finset.univ
    have hsum : (∑ u : V, J.deg u) + 2 = ∑ u : V, I.deg u := by
      have hterm : (∑ u : V, J.deg u) + (∑ u : V, if u = I.z then 1 else 0) +
          (∑ u : V, if u = x then 1 else 0) = ∑ u : V, I.deg u := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ hdegJ u
      simpa using hterm
    omega
  have hdzJ : J.deg I.z + 1 = I.deg I.z := by
    have := hdegJ I.z
    simp only [hxz.symm, ↓reduceIte, add_zero] at this
    exact this
  have hmeas : J.measure = I.measure := by
    unfold measure
    have hnr1 := J.totalEdges_eq_nonRootEdges_add_deg_root
    have hnr2 := I.totalEdges_eq_nonRootEdges_add_deg_root
    change J.totalEdges = J.nonRootEdges + J.deg I.z at hnr1
    omega
  have hbalJ : ∀ S : Finset V,
      J.bal S = I.bal S + (if I.z ∈ S then 1 else 0) - (if x ∈ S then 1 else 0) := by
    intro S
    unfold bal
    have hp : ∑ u ∈ S, J.p u = (∑ u ∈ S, I.p u) - (if x ∈ S then 1 else 0) := by
      have h1 : ∑ u ∈ S, J.p u = ∑ u ∈ S, (I.p u - if u = x then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [J, deleteRootInEdge]
        split_ifs with h <;> [subst h; skip] <;> ring
      rw [h1, Finset.sum_sub_distrib]
      congr 1
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp
        · intro u _ hux; simp [hux]
        · intro h; exact (h hxS).elim
      · simp only [hxS, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ x from fun h ↦ hxS (h ▸ hu)]
    have hd : ∑ u ∈ S, (J.deg u : ℤ) =
        (∑ u ∈ S, (I.deg u : ℤ)) - (if I.z ∈ S then 1 else 0) - (if x ∈ S then 1 else 0) := by
      have h1 : ∑ u ∈ S, (J.deg u : ℤ) =
          ∑ u ∈ S, ((I.deg u : ℤ) - (if u = I.z then (1 : ℤ) else 0) -
            (if u = x then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdu := hdegJ u
        by_cases huz : u = I.z
        · subst huz
          simp only [hxz.symm, ↓reduceIte, add_zero, sub_zero] at hdu ⊢; omega
        · by_cases hux : u = x
          · subst hux
            simp only [huz, ↓reduceIte, add_zero, sub_zero] at hdu ⊢; omega
          · simp only [huz, hux, ↓reduceIte, add_zero, sub_zero] at hdu ⊢; omega
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        by_cases hzS : I.z ∈ S
        · simp only [hzS, ↓reduceIte]
          rw [Finset.sum_eq_single I.z]
          · simp
          · intro u _ huz; simp [huz]
          · intro h; exact (h hzS).elim
        · simp only [hzS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ I.z from fun h ↦ hzS (h ▸ hu)]
      · by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h hxS).elim
        · simp only [hxS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ x from fun h ↦ hxS (h ▸ hu)]
    rw [hp, hd]
    split_ifs <;> ring
  have hcutJ : ∀ S : Finset V,
      J.cut S + (if I.z ∈ S ∧ x ∉ S then 1 else 0) + (if x ∈ S ∧ I.z ∉ S then 1 else 0) =
        I.cut S :=
    fun S ↦ cut_symmSub I.a I.z x hxz.symm hazx (I.a_symm I.z x ▸ hazx) S
  have hAdm : J.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : ∑ u : V, J.p u = (∑ u : V, I.p u) - 1 := by
        have h1 : ∑ u : V, J.p u = ∑ u : V, (I.p u - if u = x then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, deleteRootInEdge]
          split_ifs with h <;> [subst h; skip] <;> ring
        rw [h1, Finset.sum_sub_distrib]
        simp
      rw [hsp, show (J.totalEdges : ℤ) = (I.totalEdges : ℤ) - 1 by omega]
      exact hI.sum_mod.sub_right 1
    · change ∑ u : V, (I.rOut u : ℤ) ≡ (if I.z = x then I.p x - 1 else I.p I.z) [ZMOD m]
      simp only [hxz.symm, ↓reduceIte]
      exact hI.root_mod
    · change J.deg I.z ≤ 2 * m - 2 + defect m (J.bal {I.z})
      rw [hbalJ {I.z}]
      simp only [Finset.mem_singleton, hxz, ↓reduceIte, sub_zero]
      have htri : defect m (I.bal {I.z}) ≤ defect m (I.bal {I.z} + 1) + 1 := by
        have := defect_sub_one_le hm (I.bal {I.z} + 1)
        simpa [add_sub_cancel_right] using this
      have hrd := hI.root_deg
      unfold q at hrd
      omega
    · intro S hSne hzS hScompl _
      change I.z ∉ S at hzS
      change 2 * m - 2 + defect m (J.bal S) ≤ J.cut S
      rw [hbalJ S]
      simp only [hzS, ↓reduceIte, add_zero]
      have hcutS := hcutJ S
      simp only [hzS, false_and, not_false_eq_true, and_true, ↓reduceIte, add_zero] at hcutS
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte] at hcutS ⊢
        by_cases hcard1 : S.card = 1
        · rcases Finset.card_eq_one.mp hcard1 with ⟨u, rfl⟩
          have hux : x = u := Finset.mem_singleton.mp hxS
          subst hux
          have hbound := hI.cut_bound {x} hSne hzS hScompl (fun w hw ↦ by simp [hv0_none] at hw)
          unfold q at hbound
          have hdec : defect m (I.bal {x} - 1) + 1 = defect m (I.bal {x}) :=
            defect_sub_one_of_pos hm htx
          omega
        · have hcard2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
          have hsl := hslack S hcard2 hzS hScompl
          unfold q at hsl
          have hle := defect_sub_one_le hm (I.bal S)
          omega
      · simp only [hxS, ↓reduceIte, sub_zero, add_zero] at hcutS ⊢
        have hbound := hI.cut_bound S hSne hzS hScompl (fun w hw ↦ by simp [hv0_none] at hw)
        unfold q at hbound
        omega
  refine ⟨hmeas, by omega, hAdm, fun hExt ↦ ?_⟩
  rcases hExt with ⟨d', hd'_diag, hd'_sum, hd'_rOut, hd'_rIn, hd'_mod⟩
  let d : V → V → ℕ := dirAdd d' x I.z 1
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold d dirAdd
    have hne : ¬ (u = x ∧ u = I.z) := fun ⟨a, b⟩ ↦ hxz (a.symm.trans b)
    simp [hne, hd'_diag]
  · intro u w
    have hsum_fn : (fun s t ↦ d' s t + d' t s) = symmSub I.a I.z x := by
      funext s t; exact hd'_sum s t
    unfold d
    rw [dirAdd_symm_sum, hsum_fn, symmAdd_comm_edges _ x I.z]
    exact symmAdd_symmSub_cancel I.a hxz.symm hazx (I.a_symm I.z x ▸ hazx) u w
  · intro u
    unfold d dirAdd
    simp only [hxz.symm, false_and, ↓reduceIte, add_zero]
    exact hd'_rOut u
  · intro u
    have hrI := hd'_rIn u
    dsimp only [J, deleteRootInEdge] at hrI
    unfold d dirAdd
    rw [hrI]
    by_cases hux : u = x
    · subst hux; simp only [and_self, ↓reduceIte]; omega
    · simp [hux]
  · intro u
    have hsum := sum_dirAdd d' x I.z 1 u
    have hcast : ∑ w : V, (d u w : ℤ) =
        (∑ w : V, (d' u w : ℤ)) + if u = x then (1 : ℤ) else 0 := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum
      simpa [d, Nat.cast_sum] using this
    rw [hcast]
    have hmod := hd'_mod u
    dsimp only [J, deleteRootInEdge] at hmod
    by_cases hux : u = x
    · simp only [hux, ↓reduceIte] at hmod ⊢
      simpa [sub_add_cancel] using hmod.add_right 1
    · simp only [hux, ↓reduceIte, add_zero] at hmod ⊢
      exact hmod

/-! #### Operation F: Final sign-changing replacement (`z → x` ↦ `(m - 1)` copies of `x → z`) -/

/-- Replace one outgoing root edge `z → x` by `m - 1` incoming edges `x → z`, decreasing both
`p z` and `p x` by `1`. -/
@[expose] def flipRootOutEdge (I : RootInst m V) (hm : 3 ≤ m) (x : V) (hxz : x ≠ I.z)
    (hrOut : 1 ≤ I.rOut x) : RootInst m V where
  a := symmAdd I.a I.z x (m - 2)
  a_symm u w := symmAdd_symm I.a_symm I.z x (m - 2) u w
  a_diag u := symmAdd_diag I.a_diag hxz.symm (m - 2) u
  p u := if u = I.z then I.p I.z - 1 else if u = x then I.p x - 1 else I.p u
  z := I.z
  rOut u := I.rOut u - if u = x then 1 else 0
  rIn u := I.rIn u + if u = x then m - 1 else 0
  rOut_z := by simp [hxz.symm, I.rOut_z]
  rIn_z := by simp [hxz.symm, I.rIn_z]
  r_sum u := by
    unfold symmAdd
    have hr := I.r_sum u
    by_cases hux : u = x
    · subst hux
      simp only [hxz.symm, and_self, false_and, ↓reduceIte, add_zero]
      omega
    · simp only [hux, hxz.symm, and_false, false_and, ↓reduceIte, Nat.sub_zero, add_zero]
      exact hr
  v0 := none
  v0_spec _ h := by simp at h

lemma flipRootOutEdge_props (I : RootInst m V) (hm : 3 ≤ m) (hI : I.Admissible)
    (x : V) (hxz : x ≠ I.z) (hrOut : 1 ≤ I.rOut x)
    (hrIn0 : ∀ u, I.rIn u = 0)
    (r : ℕ) (hr_lt : r < m) (hr_mod : I.p I.z ≡ (r : ℤ) [ZMOD m]) (hdz_eq : I.deg I.z = m + r)
    (htx_pos : 0 < I.t {x}) (htx_lt : I.t {x} < m)
    (hv0_none : I.v0 = none)
    (hslack : ∀ S : Finset V, 2 ≤ S.card → I.z ∉ S → S ≠ {I.z}ᶜ →
      2 * m - 2 + I.q S + 2 ≤ I.cut S) :
    let J := I.flipRootOutEdge hm x hxz hrOut
    J.measure = I.measure ∧ J.Admissible ∧ J.t {x} < 0 ∧
      (∀ y : V, y ≠ I.z → y ≠ x → J.t {y} = I.t {y}) ∧
      (J.HasExtension → I.HasExtension) := by
  intro J
  have hdegJ : ∀ u : V, J.deg u =
      I.deg u + (if u = I.z then m - 2 else 0) + (if u = x then m - 2 else 0) :=
    fun u ↦ sum_symmAdd I.a I.z x (m - 2) u
  have htotJ : J.totalEdges = I.totalEdges + (m - 2) := by
    have h1 : 2 * J.totalEdges = ∑ u : V, J.deg u := J.two_mul_internalEdges Finset.univ
    have h2 : 2 * I.totalEdges = ∑ u : V, I.deg u := I.two_mul_internalEdges Finset.univ
    have hsum : ∑ u : V, J.deg u = (∑ u : V, I.deg u) + 2 * (m - 2) := by
      have hterm : ∑ u : V, J.deg u =
          (∑ u : V, I.deg u) + (∑ u : V, if u = I.z then m - 2 else 0) +
            (∑ u : V, if u = x then m - 2 else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ hdegJ u
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hterm
      omega
    omega
  have hdzJ : J.deg I.z = 2 * m + r - 2 := by
    have := hdegJ I.z
    simp only [hxz.symm, ↓reduceIte, add_zero] at this
    omega
  have hmeas : J.measure = I.measure := by
    unfold measure
    have hnr1 := J.totalEdges_eq_nonRootEdges_add_deg_root
    have hnr2 := I.totalEdges_eq_nonRootEdges_add_deg_root
    change J.totalEdges = J.nonRootEdges + J.deg I.z at hnr1
    omega
  have hbalJ : ∀ S : Finset V,
      J.bal S = I.bal S - (if I.z ∈ S then (m : ℤ) else 0) - (if x ∈ S then (m : ℤ) else 0) := by
    intro S
    unfold bal
    have hp : ∑ u ∈ S, J.p u =
        (∑ u ∈ S, I.p u) - (if I.z ∈ S then 1 else 0) - (if x ∈ S then 1 else 0) := by
      have h1 : ∑ u ∈ S, J.p u =
          ∑ u ∈ S, (I.p u - (if u = I.z then (1 : ℤ) else 0) - (if u = x then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [J, flipRootOutEdge]
        by_cases huz : u = I.z
        · subst huz; simp [hxz.symm]
        · by_cases hux : u = x
          · subst hux; simp [huz]
          · simp [huz, hux]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        by_cases hzS : I.z ∈ S
        · simp only [hzS, ↓reduceIte]
          rw [Finset.sum_eq_single I.z]
          · simp
          · intro u _ huz; simp [huz]
          · intro h; exact (h hzS).elim
        · simp only [hzS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ I.z from fun h ↦ hzS (h ▸ hu)]
      · by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h hxS).elim
        · simp only [hxS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ x from fun h ↦ hxS (h ▸ hu)]
    have hd : ∑ u ∈ S, (J.deg u : ℤ) =
        (∑ u ∈ S, (I.deg u : ℤ)) + (if I.z ∈ S then ((m - 2 : ℕ) : ℤ) else 0) +
          (if x ∈ S then ((m - 2 : ℕ) : ℤ) else 0) := by
      have h1 : ∑ u ∈ S, (J.deg u : ℤ) =
          ∑ u ∈ S, ((I.deg u : ℤ) + (if u = I.z then ((m - 2 : ℕ) : ℤ) else 0) +
            (if u = x then ((m - 2 : ℕ) : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdu := hdegJ u
        by_cases huz : u = I.z
        · subst huz
          simp only [hxz.symm, ↓reduceIte, add_zero] at hdu ⊢; omega
        · by_cases hux : u = x
          · subst hux
            simp only [huz, ↓reduceIte, add_zero] at hdu ⊢; omega
          · simp only [huz, hux, ↓reduceIte, add_zero] at hdu ⊢; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        by_cases hzS : I.z ∈ S
        · simp only [hzS, ↓reduceIte]
          rw [Finset.sum_eq_single I.z]
          · simp
          · intro u _ huz; simp [huz]
          · intro h; exact (h hzS).elim
        · simp only [hzS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ I.z from fun h ↦ hzS (h ▸ hu)]
      · by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h hxS).elim
        · simp only [hxS, ↓reduceIte]
          exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ x from fun h ↦ hxS (h ▸ hu)]
    rw [hp, hd]
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm2]
    split_ifs <;> ring
  have hcutJ : ∀ S : Finset V,
      J.cut S = I.cut S + (if I.z ∈ S ∧ x ∉ S then m - 2 else 0) +
        (if x ∈ S ∧ I.z ∉ S then m - 2 else 0) :=
    fun S ↦ cut_symmAdd I.a I.z x (m - 2) S
  have hqzJ : J.q {I.z} = r := by
    have hbalz : J.bal {I.z} = 2 * (I.p I.z - 1) - (J.deg I.z : ℤ) := by
      unfold bal
      simp only [Finset.sum_singleton]
      dsimp only [J, flipRootOutEdge]
      simp only [↓reduceIte]
    have hmod : (r : ℤ) ≡ J.bal {I.z} [ZMOD (2 * (m : ℤ))] := by
      rw [hbalz, hdzJ]
      rw [Int.modEq_iff_dvd] at hr_mod ⊢
      rcases hr_mod with ⟨k, hk⟩
      refine ⟨-k - 1, ?_⟩
      have hcast : ((2 * m + r - 2 : ℕ) : ℤ) = 2 * (m : ℤ) + (r : ℤ) - 2 := by omega
      rw [hcast]
      linarith
    unfold q
    have hd := defect_eq_of_abs_le (by omega : 1 ≤ m) (by omega : -(m : ℤ) ≤ (r : ℤ))
      (by omega : (r : ℤ) ≤ (m : ℤ)) hmod
    simpa using hd
  have htxJ : J.t {x} < 0 := by
    unfold t
    rw [hbalJ {x}]
    simp only [Finset.mem_singleton, hxz.symm, ↓reduceIte, sub_zero]
    have hsr := signedRep_sub_m_of_pos (by omega : 1 ≤ m) htx_pos htx_lt
    unfold t at htx_pos htx_lt
    rw [hsr]
    omega
  have htyJ : ∀ y : V, y ≠ I.z → y ≠ x → J.t {y} = I.t {y} := by
    intro y hyz hyx
    unfold t
    rw [hbalJ {y}]
    simp only [Finset.mem_singleton, hyz.symm, hyx.symm, ↓reduceIte, sub_zero]
  have hAdm : J.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : ∑ u : V, J.p u = (∑ u : V, I.p u) - 2 := by
        have h1 : ∑ u : V, J.p u =
            ∑ u : V, (I.p u - (if u = I.z then (1 : ℤ) else 0) -
              (if u = x then (1 : ℤ) else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, flipRootOutEdge]
          by_cases huz : u = I.z
          · subst huz; simp [hxz.symm]
          · by_cases hux : u = x
            · subst hux; simp [huz]
            · simp [huz, hux]
        rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsp, show (J.totalEdges : ℤ) = (I.totalEdges : ℤ) + (m : ℤ) - 2 by omega]
      have h1 := hI.sum_mod.sub_right 2
      have h2 : (I.totalEdges : ℤ) - 2 ≡ (I.totalEdges : ℤ) + (m : ℤ) - 2 [ZMOD m] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩
      exact h1.trans h2
    · have hsr : (∑ u : V, J.rOut u) + 1 = ∑ u : V, I.rOut u := by
        have hterm : (∑ u : V, J.rOut u) + (∑ u : V, if u = x then 1 else 0) =
            ∑ u : V, I.rOut u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [J, flipRootOutEdge]
          by_cases hux : u = x
          · subst hux; simp only [↓reduceIte]; omega
          · simp [hux]
        simpa using hterm
      have hcast : ∑ u : V, (J.rOut u : ℤ) = (∑ u : V, (I.rOut u : ℤ)) - 1 := by
        have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsr
        simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at this
        linarith
      change ∑ u : V, (J.rOut u : ℤ) ≡
        (if I.z = I.z then I.p I.z - 1 else if I.z = x then I.p x - 1 else I.p I.z) [ZMOD m]
      rw [hcast]
      simp only [↓reduceIte]
      exact hI.root_mod.sub_right 1
    · change J.deg I.z ≤ 2 * m - 2 + J.q {I.z}
      rw [hdzJ, hqzJ]
      omega
    · intro S hSne hzS hScompl _
      change I.z ∉ S at hzS
      change 2 * m - 2 + defect m (J.bal S) ≤ J.cut S
      rw [hbalJ S, hcutJ S]
      simp only [hzS, false_and, not_false_eq_true, and_true, ↓reduceIte, sub_zero, add_zero]
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte]
        by_cases hcard1 : S.card = 1
        · rcases Finset.card_eq_one.mp hcard1 with ⟨u, rfl⟩
          have hux : x = u := Finset.mem_singleton.mp hxS
          subst hux
          have hbound := hI.cut_bound {x} hSne hzS hScompl (fun w hw ↦ by simp [hv0_none] at hw)
          have hqdec : defect m (I.bal {x} - m) = m - defect m (I.bal {x}) :=
            defect_sub_m_of_pos (by omega) htx_pos htx_lt
          have hqx_pos : 1 ≤ I.q {x} := by
            unfold q defect
            unfold t at htx_pos
            omega
          unfold q at hbound hqx_pos
          omega
        · have hcard2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
          have hsl := hslack S hcard2 hzS hScompl
          have hqle : defect m (I.bal S - m) ≤ m := defect_le (by omega) _
          omega
      · simp only [hxS, ↓reduceIte, sub_zero, add_zero]
        have hbound := hI.cut_bound S hSne hzS hScompl (fun w hw ↦ by simp [hv0_none] at hw)
        unfold q at hbound
        exact hbound
  refine ⟨hmeas, hAdm, htxJ, htyJ, fun hExt ↦ ?_⟩
  rcases hExt with ⟨d', hd'_diag, hd'_sum, hd'_rOut, hd'_rIn, hd'_mod⟩
  have hm1_le : m - 1 ≤ d' x I.z := by
    have := hd'_rIn x
    dsimp only [J, flipRootOutEdge] at this
    simp only [↓reduceIte] at this
    omega
  let d : V → V → ℕ := dirAdd (dirSub d' x I.z (m - 1)) I.z x 1
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold d dirAdd dirSub
    have hne : ¬ (u = I.z ∧ u = x) := fun ⟨a, b⟩ ↦ hxz (b.symm.trans a)
    simp [hne, hd'_diag]
  · intro u w
    have hs := hd'_sum u w
    change d' u w + d' w u = symmAdd I.a I.z x (m - 2) u w at hs
    unfold d dirAdd dirSub
    unfold symmAdd at hs
    by_cases h1 : u = I.z ∧ w = x
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hxz, hxz.symm, Nat.sub_zero, add_zero] at hs ⊢
      omega
    · by_cases h2 : u = x ∧ w = I.z
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, hxz, hxz.symm, Nat.sub_zero, add_zero] at hs ⊢
        omega
      · have h3 : ¬ (w = x ∧ u = I.z) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
        have h4 : ¬ (w = I.z ∧ u = x) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
        simp only [h1, h2, h3, h4, ↓reduceIte, Nat.sub_zero, add_zero] at hs ⊢
        exact hs
  · intro u
    have hrO := hd'_rOut u
    dsimp only [J, flipRootOutEdge] at hrO
    unfold d dirAdd dirSub
    rw [hrO]
    by_cases hux : u = x
    · subst hux; simp only [hxz.symm, false_and, and_self, ↓reduceIte, Nat.sub_zero]; omega
    · simp [hux, hxz.symm]
  · intro u
    have hrI := hd'_rIn u
    dsimp only [J, flipRootOutEdge] at hrI
    unfold d dirAdd dirSub
    rw [hrI]
    by_cases hux : u = x
    · subst hux; simp only [hxz, false_and, and_self, ↓reduceIte, add_zero, hrIn0]; omega
    · simp [hux, hxz.symm, hrIn0]
  · intro u
    have hsum : (∑ w : V, d u w) + (if u = x then m - 1 else 0) =
        (∑ w : V, d' u w) + (if u = I.z then 1 else 0) := by
      unfold d
      rw [sum_dirAdd, sum_dirSub d' x I.z (m - 1) hm1_le]
      have hle : (if u = x then m - 1 else 0) ≤ ∑ w : V, d' u w := by
        by_cases hux : u = x
        · subst hux
          have := Finset.single_le_sum (f := d' u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ I.z)
          simp only [↓reduceIte]; omega
        · simp [hux]
      omega
    have hcast : ∑ w : V, (d u w : ℤ) =
        (∑ w : V, (d' u w : ℤ)) + (if u = I.z then (1 : ℤ) else 0) -
          (if u = x then ((m - 1 : ℕ) : ℤ) else 0) := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum
      simp only [Nat.cast_add, Nat.cast_sum] at this
      split_ifs at this ⊢ <;> push_cast at this <;> linarith
    rw [hcast]
    have hmod := hd'_mod u
    dsimp only [J, flipRootOutEdge] at hmod
    by_cases huz : u = I.z
    · subst huz
      simp only [hxz.symm, ↓reduceIte, sub_zero] at hmod ⊢
      simpa [sub_add_cancel] using hmod.add_right 1
    · by_cases hux : u = x
      · subst hux
        simp only [huz, ↓reduceIte, add_zero] at hmod ⊢
        have hsub := hmod.sub_right ((m - 1 : ℕ) : ℤ)
        have hmodm : I.p u - 1 - ((m - 1 : ℕ) : ℤ) ≡ I.p u [ZMOD m] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          rw [hm1]; ring
        exact hsub.trans hmodm
      · simp only [huz, hux, ↓reduceIte, add_zero, sub_zero] at hmod ⊢
        exact hmod


end RootInst

end PaperLib.SimpleGraph.ModuloOrientation
