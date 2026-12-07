/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribed-Outdegree Modulo-`m` Orientations of `(3m - 3)`-Edge-Connected Multigraphs

This module defines the signed residue, modular defect, and rooted preoriented finite multigraph
instances (`RootInst`) used in the all-parity prescribed-outdegree modulo-`m` orientation theorem
(`m ≥ 3`), following Lovász–Thomassen–Wu–Zhang (2013) and Hasanvand (2023/2024):

- Every finite loopless multigraph `a : V → V → ℕ` with `m ≥ 3`, integer prescriptions `p : V → ℤ`
  satisfying `2 * ∑ v, p v ≡ ∑ u, ∑ v, a u v [ZMOD 2 * m]`, and cut lower bound
  `3 * m - 3 ≤ cut a S` for every nontrivial cut `S`, admits an orientation `d : V → V → ℕ` with
  `d u v + d v u = a u v` and `∑ w, d v w ≡ p v [ZMOD m]` for all `v : V`.

The development works directly with symmetric edge-multiplicity matrices `a : V → V → ℕ` and
directed multiplicity matrices `d : V → V → ℕ`, avoiding edge-quotient boilerplate while remaining
completely self-contained under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.ModuloOrientation.signedRep`
- `PaperLib.SimpleGraph.ModuloOrientation.defect`
- `PaperLib.SimpleGraph.ModuloOrientation.RootInst`
- `PaperLib.SimpleGraph.ModuloOrientation.RootInst.Admissible`
- `PaperLib.SimpleGraph.ModuloOrientation.RootInst.HasExtension`
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph.ModuloOrientation

universe u v

/-! ### 1. Signed Residue and Modular Defect -/

section Defect

/-- Canonical signed representative of `x : ℤ` modulo `2 * m` (lying in `(-m, m]` for `m > 0`). -/
@[expose] def signedRep (m : ℕ) (x : ℤ) : ℤ :=
  let r := x % (2 * (m : ℤ))
  if r ≤ m then r else r - 2 * m

/-- Distance from `x : ℤ` to the nearest multiple of `2 * m` (lying in `[0, m]` for `m > 0`). -/
@[expose] def defect (m : ℕ) (x : ℤ) : ℕ :=
  (signedRep m x).natAbs

lemma signedRep_modEq {m : ℕ} (x : ℤ) : signedRep m x ≡ x [ZMOD (2 * (m : ℤ))] := by
  unfold signedRep
  dsimp only
  split_ifs
  · exact Int.mod_modEq x (2 * (m : ℤ))
  · have h1 : x % (2 * (m : ℤ)) ≡ x [ZMOD (2 * (m : ℤ))] := Int.mod_modEq x (2 * (m : ℤ))
    have h2 : (2 * (m : ℤ)) ≡ 0 [ZMOD (2 * (m : ℤ))] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
    simpa using h1.sub h2

lemma signedRep_gt_neg {m : ℕ} (hm : 1 ≤ m) (x : ℤ) : -(m : ℤ) < signedRep m x := by
  unfold signedRep
  dsimp only
  have hm0 : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hr0 : 0 ≤ x % (2 * (m : ℤ)) := Int.emod_nonneg x hm0.ne'
  split_ifs with h <;> omega

lemma signedRep_le {m : ℕ} (hm : 1 ≤ m) (x : ℤ) : signedRep m x ≤ (m : ℤ) := by
  unfold signedRep
  dsimp only
  have hm0 : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hlt : x % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos x hm0
  split_ifs with h <;> omega

lemma defect_le {m : ℕ} (hm : 1 ≤ m) (x : ℤ) : defect m x ≤ m := by
  unfold defect
  have h1 := signedRep_gt_neg hm x
  have h2 := signedRep_le hm x
  omega

lemma defect_congr {m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (2 * (m : ℤ))]) :
    defect m x = defect m y := by
  unfold defect signedRep
  rw [h]

lemma signedRep_congr {m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (2 * (m : ℤ))]) :
    signedRep m x = signedRep m y := by
  unfold signedRep
  rw [h]

lemma signedRep_eq_of_bounds {m : ℕ} (hm : 1 ≤ m) {x y : ℤ}
    (hlo : -(m : ℤ) < y) (hhi : y ≤ m) (hmod : y ≡ x [ZMOD (2 * (m : ℤ))]) :
    signedRep m x = y := by
  rw [← signedRep_congr hmod]
  unfold signedRep
  dsimp only
  by_cases hy0 : 0 ≤ y
  · have hrem : y % (2 * (m : ℤ)) = y := Int.emod_eq_of_lt hy0 (by omega)
    rw [hrem]
    simp [hhi]
  · have hy_add : y + 2 * (m : ℤ) ≥ 0 := by omega
    have hy_lt : y + 2 * (m : ℤ) < 2 * (m : ℤ) := by omega
    have hrem : y % (2 * (m : ℤ)) = y + 2 * (m : ℤ) := by
      rw [← Int.add_emod_right y (2 * (m : ℤ))]
      exact Int.emod_eq_of_lt hy_add hy_lt
    rw [hrem]
    have hnot : ¬ y + 2 * (m : ℤ) ≤ (m : ℤ) := by omega
    simp [hnot]

lemma defect_eq_of_abs_le {m : ℕ} (hm : 1 ≤ m) {x y : ℤ}
    (hlo : -(m : ℤ) ≤ y) (hhi : y ≤ m) (hmod : y ≡ x [ZMOD (2 * (m : ℤ))]) :
    defect m x = y.natAbs := by
  by_cases hneg : y = -(m : ℤ)
  · have hmod' : (m : ℤ) ≡ x [ZMOD (2 * (m : ℤ))] := by
      have hm2 : (m : ℤ) ≡ -(m : ℤ) [ZMOD (2 * (m : ℤ))] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      exact hm2.trans (hneg ▸ hmod)
    have hsr : signedRep m x = (m : ℤ) :=
      signedRep_eq_of_bounds hm (by omega) le_rfl hmod'
    simp [defect, hsr, hneg]
  · have hsr : signedRep m x = y := signedRep_eq_of_bounds hm (by omega) hhi hmod
    simp [defect, hsr]

lemma defect_zero_iff {m : ℕ} (hm : 1 ≤ m) (x : ℤ) :
    defect m x = 0 ↔ x ≡ 0 [ZMOD (2 * (m : ℤ))] := by
  constructor
  · intro h
    have hsr : signedRep m x = 0 := by
      unfold defect at h
      exact Int.natAbs_eq_zero.mp h
    exact (signedRep_modEq x).symm.trans (by rw [hsr])
  · intro h
    have hsr : signedRep m x = 0 :=
      signedRep_eq_of_bounds hm (by omega) (by omega) h.symm
    simp [defect, hsr]

lemma defect_neg {m : ℕ} (hm : 1 ≤ m) (x : ℤ) : defect m (-x) = defect m x := by
  have hsr : signedRep m x ≡ x [ZMOD (2 * (m : ℤ))] := signedRep_modEq x
  have hneg : -signedRep m x ≡ -x [ZMOD (2 * (m : ℤ))] := hsr.neg
  have h1 := signedRep_gt_neg hm x
  have h2 := signedRep_le hm x
  have hd := defect_eq_of_abs_le hm (by omega : -(m : ℤ) ≤ -signedRep m x) (by omega) hneg
  simpa [defect] using hd

lemma signedRep_neg_of_lt {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (h : signedRep m x < m) :
    signedRep m (-x) = -signedRep m x := by
  have h1 := signedRep_gt_neg hm x
  exact signedRep_eq_of_bounds hm (by omega) (by omega) (signedRep_modEq x).neg

lemma defect_parity {m : ℕ} (x : ℤ) : (defect m x : ℤ) ≡ x [ZMOD 2] := by
  have h1 : signedRep m x ≡ x [ZMOD 2] :=
    (signedRep_modEq x).of_dvd ⟨(m : ℤ), by ring⟩
  have h2 : ((signedRep m x).natAbs : ℤ) ≡ signedRep m x [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    rcases le_or_gt 0 (signedRep m x) with h0 | h0
    · rw [Int.natAbs_of_nonneg h0]; simp
    · have habs : ((signedRep m x).natAbs : ℤ) = -signedRep m x := by omega
      rw [habs]
      exact ⟨signedRep m x, by ring⟩
  exact h2.trans h1

lemma defect_add_one_le {m : ℕ} (hm : 1 ≤ m) (x : ℤ) : defect m (x + 1) ≤ defect m x + 1 := by
  have h1 := signedRep_gt_neg hm x
  have h2 := signedRep_le hm x
  have hmod : signedRep m x + 1 ≡ x + 1 [ZMOD (2 * (m : ℤ))] :=
    (signedRep_modEq x).add_right 1
  by_cases htop : signedRep m x = m
  · have hmod' : -(m : ℤ) + 1 ≡ x + 1 [ZMOD (2 * (m : ℤ))] := by
      have hm2 : -(m : ℤ) + 1 ≡ (m : ℤ) + 1 [ZMOD (2 * (m : ℤ))] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩
      exact hm2.trans (htop ▸ hmod)
    have hd := defect_eq_of_abs_le hm (by omega) (by omega) hmod'
    rw [hd]; unfold defect; rw [htop]; omega
  · have hd := defect_eq_of_abs_le hm (by omega) (by omega) hmod
    rw [hd]; unfold defect; omega

lemma defect_sub_one_le {m : ℕ} (hm : 1 ≤ m) (x : ℤ) : defect m (x - 1) ≤ defect m x + 1 := by
  have h := defect_add_one_le hm (-x)
  have h1 : defect m (-(x - 1)) = defect m (x - 1) := defect_neg hm (x - 1)
  have h2 : -(x - 1) = -x + 1 := by ring
  rw [← h1, h2, defect_neg hm x] at *
  exact h

lemma defect_sub_one_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hpos : 0 < signedRep m x) :
    defect m (x - 1) + 1 = defect m x := by
  have h2 := signedRep_le hm x
  have hmod : signedRep m x - 1 ≡ x - 1 [ZMOD (2 * (m : ℤ))] :=
    (signedRep_modEq x).sub_right 1
  have hd := defect_eq_of_abs_le hm (by omega) (by omega) hmod
  rw [hd]; unfold defect; omega

lemma defect_add_one_of_neg {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hneg : signedRep m x < 0) :
    defect m (x + 1) + 1 = defect m x := by
  have h1 := signedRep_gt_neg hm x
  have hmod : signedRep m x + 1 ≡ x + 1 [ZMOD (2 * (m : ℤ))] :=
    (signedRep_modEq x).add_right 1
  have hd := defect_eq_of_abs_le hm (by omega) (by omega) hmod
  rw [hd]; unfold defect; omega

lemma defect_add_one_of_eq_m {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (htop : signedRep m x = m) :
    defect m (x + 1) + 1 = defect m x := by
  have hsr : (m : ℤ) + 1 ≡ x + 1 [ZMOD (2 * (m : ℤ))] := by
    have h := (signedRep_modEq (m := m) x).add_right 1
    rwa [htop] at h
  have hmod : -(m : ℤ) + 1 ≡ x + 1 [ZMOD (2 * (m : ℤ))] := by
    have hm2 : -(m : ℤ) + 1 ≡ (m : ℤ) + 1 [ZMOD (2 * (m : ℤ))] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    exact hm2.trans hsr
  have hd := defect_eq_of_abs_le hm (by omega) (by omega) hmod
  rw [hd]; unfold defect; rw [htop]; omega

lemma signedRep_sub_m_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℤ}
    (hpos : 0 < signedRep m x) (hlt : signedRep m x < m) :
    signedRep m (x - m) = signedRep m x - m := by
  have hmod : signedRep m x - m ≡ x - m [ZMOD (2 * (m : ℤ))] :=
    (signedRep_modEq x).sub_right m
  exact signedRep_eq_of_bounds hm (by omega) (by omega) hmod

lemma defect_sub_m_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℤ}
    (hpos : 0 < signedRep m x) (hlt : signedRep m x < m) :
    defect m (x - m) = m - defect m x := by
  have hsr := signedRep_sub_m_of_pos hm hpos hlt
  unfold defect
  rw [hsr]
  omega

lemma cut_ge_of_three_mul_sub_three {m d : ℕ} {b : ℤ} (hm : 3 ≤ m)
    (hd : 3 * m - 3 ≤ d) (hpar : (d : ℤ) ≡ b [ZMOD 2]) :
    2 * m - 2 + defect m b ≤ d := by
  have hq : defect m b ≤ m := defect_le (by omega) b
  have hqp : (defect m b : ℤ) ≡ (d : ℤ) [ZMOD 2] := (defect_parity b).trans hpar.symm
  by_cases hlt : defect m b < m
  · omega
  · have hqm : defect m b = m := by omega
    have hd_ne : d ≠ 3 * m - 3 := by
      intro heq
      rw [heq, hqm] at hqp
      rw [Int.modEq_iff_dvd] at hqp
      rcases hqp with ⟨k, hk⟩
      have hcast : ((3 * m - 3 : ℕ) : ℤ) = 3 * (m : ℤ) - 3 := by omega
      rw [hcast] at hk
      omega
    omega

end Defect

/-! ### 2. Finite Multigraph Root Instances and Cut/Balance Identities -/

section RootInstances

/-- A finite loopless multigraph on `V` represented by symmetric edge multiplicities `a`,
equipped with integer out-degree prescriptions `p`, a distinguished root vertex `z` whose incident
edges are preoriented (`rOut` leaving `z`, `rIn` entering `z`), and an optional exceptional
zero-defect non-root vertex `v0`. -/
structure RootInst (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] where
  /-- Symmetric edge-multiplicity matrix (`a u v` edges between `u` and `v`). -/
  a : V → V → ℕ
  a_symm : ∀ u v, a u v = a v u
  a_diag : ∀ v, a v v = 0
  /-- Target out-degree residue prescription modulo `m`. -/
  p : V → ℤ
  /-- Distinguished root vertex with preoriented incident edges. -/
  z : V
  /-- Number of preoriented edges directed out of `z` to each vertex. -/
  rOut : V → ℕ
  /-- Number of preoriented edges directed from each vertex into `z`. -/
  rIn : V → ℕ
  rOut_z : rOut z = 0
  rIn_z : rIn z = 0
  r_sum : ∀ v, rOut v + rIn v = a z v
  /-- Optional designated exceptional zero-defect non-root vertex exempt from its singleton cut
  bound. -/
  v0 : Option V
  v0_spec : ∀ v, v0 = some v → v ≠ z ∧ defect m (2 * p v - (∑ w, a v w : ℤ)) = 0

variable {m : ℕ} {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

namespace RootInst

/-- Degree of vertex `v` in the multigraph `I`. -/
@[expose] def deg (I : RootInst m V) (v : V) : ℕ :=
  ∑ w : V, I.a v w

/-- Number of edges crossing the cut `(S, Sᶜ)`. -/
@[expose] def cut (I : RootInst m V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, I.a u v

/-- Twice the number of edges with both endpoints in `S`. -/
@[expose] def internalEdges2 (I : RootInst m V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, I.a u v

lemma even_internalEdges2 (I : RootInst m V) (S : Finset V) : Even (I.internalEdges2 S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [internalEdges2]
  | @insert x s hxs ih =>
    have hexp : I.internalEdges2 (insert x s) =
        I.internalEdges2 s + 2 * (∑ v ∈ s, I.a x v) := by
      unfold internalEdges2
      rw [Finset.sum_insert hxs]
      simp_rw [Finset.sum_insert hxs]
      rw [I.a_diag x, zero_add, Finset.sum_add_distrib]
      have hsym : ∑ u ∈ s, I.a u x = ∑ v ∈ s, I.a x v :=
        Finset.sum_congr rfl fun u _ ↦ I.a_symm u x
      rw [hsym]
      ring
    rw [hexp]
    exact ih.add (even_two_mul _)

/-- Number of edges with both endpoints in `S`. -/
@[expose] def internalEdges (I : RootInst m V) (S : Finset V) : ℕ :=
  I.internalEdges2 S / 2

lemma two_mul_internalEdges (I : RootInst m V) (S : Finset V) :
    2 * I.internalEdges S = I.internalEdges2 S := by
  obtain ⟨k, hk⟩ := I.even_internalEdges2 S
  unfold internalEdges
  omega

/-- Total number of edges of `I`. -/
@[expose] def totalEdges (I : RootInst m V) : ℕ :=
  I.internalEdges Finset.univ

/-- Number of edges of `I` not incident to the root `I.z`. -/
@[expose] def nonRootEdges (I : RootInst m V) : ℕ :=
  I.internalEdges ({I.z}ᶜ)

/-- Primary induction measure `μ(G, z) = |V| + |E(G - z)|`. -/
@[expose] def measure (I : RootInst m V) : ℕ :=
  Fintype.card V + I.nonRootEdges

/-- Signed balance `b(S) = 2 ∑_{v ∈ S} p(v) - ∑_{v ∈ S} deg(v)`. -/
@[expose] def bal (I : RootInst m V) (S : Finset V) : ℤ :=
  2 * (∑ v ∈ S, I.p v) - (∑ v ∈ S, (I.deg v : ℤ))

/-- Modular defect `q(S)` (lying in `[0, m]` for `m > 0`). -/
@[expose] def q (I : RootInst m V) (S : Finset V) : ℕ :=
  defect m (I.bal S)

/-- Signed representative `t(S)` (lying in `(-m, m]` for `m > 0`). -/
@[expose] def t (I : RootInst m V) (S : Finset V) : ℤ :=
  signedRep m (I.bal S)

lemma cut_compl (I : RootInst m V) (S : Finset V) : I.cut Sᶜ = I.cut S := by
  unfold cut
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ I.a_symm v u

lemma cut_singleton (I : RootInst m V) (v : V) : I.cut {v} = I.deg v := by
  unfold cut deg
  rw [Finset.sum_singleton]
  have hcompl : I.a v v + ∑ w ∈ ({v} : Finset V)ᶜ, I.a v w = ∑ w : V, I.a v w := by
    rw [← Finset.sum_insert (show v ∉ ({v} : Finset V)ᶜ by simp)]
    congr 1
    ext w
    by_cases hw : w = v <;> simp [hw]
  rw [I.a_diag v, zero_add] at hcompl
  exact hcompl

lemma sum_deg_eq_two_mul_internalEdges_add_cut (I : RootInst m V) (S : Finset V) :
    ∑ v ∈ S, I.deg v = 2 * I.internalEdges S + I.cut S := by
  rw [I.two_mul_internalEdges S]
  unfold deg internalEdges2 cut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_add_sum_compl]

lemma totalEdges_eq_add_add_cut (I : RootInst m V) (S : Finset V) :
    I.totalEdges = I.internalEdges S + I.internalEdges Sᶜ + I.cut S := by
  have h1 : 2 * I.totalEdges = ∑ v : V, I.deg v := I.two_mul_internalEdges Finset.univ
  have h2 : ∑ v : V, I.deg v = (∑ v ∈ S, I.deg v) + (∑ v ∈ Sᶜ, I.deg v) :=
    (Finset.sum_add_sum_compl S I.deg).symm
  rw [I.sum_deg_eq_two_mul_internalEdges_add_cut S,
      I.sum_deg_eq_two_mul_internalEdges_add_cut Sᶜ, I.cut_compl S] at h2
  omega

lemma totalEdges_eq_nonRootEdges_add_deg_root (I : RootInst m V) :
    I.totalEdges = I.nonRootEdges + I.deg I.z := by
  have h := I.totalEdges_eq_add_add_cut {I.z}
  have h0 : I.internalEdges ({I.z} : Finset V) = 0 := by
    have h2 := I.two_mul_internalEdges ({I.z} : Finset V)
    have hz : I.internalEdges2 ({I.z} : Finset V) = 0 := by
      simp [internalEdges2, I.a_diag]
    omega
  rw [h0, zero_add, I.cut_singleton I.z] at h
  exact h

lemma internalEdges_mono (I : RootInst m V) {S T : Finset V} (hST : S ⊆ T) :
    I.internalEdges S ≤ I.internalEdges T := by
  have h1 := I.two_mul_internalEdges S
  have h2 := I.two_mul_internalEdges T
  have hle : I.internalEdges2 S ≤ I.internalEdges2 T := by
    unfold internalEdges2
    refine (Finset.sum_le_sum_of_subset hST).trans ?_
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset hST
  omega

lemma bal_union_disjoint (I : RootInst m V) {S T : Finset V} (hdisj : Disjoint S T) :
    I.bal (S ∪ T) = I.bal S + I.bal T := by
  unfold bal
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj]
  ring

lemma bal_add_bal_compl (I : RootInst m V) (S : Finset V) :
    I.bal S + I.bal Sᶜ = 2 * (∑ v : V, I.p v - (I.totalEdges : ℤ)) := by
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  rw [← I.bal_union_disjoint hdisj, Finset.union_compl]
  unfold bal
  have hdeg : (∑ v : V, (I.deg v : ℤ)) = 2 * (I.totalEdges : ℤ) := by
    have h2 : 2 * I.totalEdges = ∑ v : V, I.deg v := I.two_mul_internalEdges Finset.univ
    exact_mod_cast h2.symm
  rw [hdeg]
  ring

lemma q_compl (I : RootInst m V) (hm : 1 ≤ m)
    (hsum : ∑ v : V, I.p v ≡ (I.totalEdges : ℤ) [ZMOD m]) (S : Finset V) :
    I.q Sᶜ = I.q S := by
  have hadd := I.bal_add_bal_compl S
  have hmod2 : 2 * (∑ v : V, I.p v - (I.totalEdges : ℤ)) ≡ 0 [ZMOD (2 * (m : ℤ))] := by
    rw [Int.modEq_iff_dvd] at hsum ⊢
    rcases hsum with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linarith
  have hneg : I.bal Sᶜ ≡ -I.bal S [ZMOD (2 * (m : ℤ))] := by
    have hsub := hmod2.sub_right (I.bal S)
    have hlhs : 2 * (∑ v : V, I.p v - (I.totalEdges : ℤ)) - I.bal S = I.bal Sᶜ := by linarith
    have hrhs : 0 - I.bal S = -I.bal S := by ring
    rwa [hlhs, hrhs] at hsub
  unfold q
  rw [defect_congr hneg, defect_neg hm]

lemma cut_parity (I : RootInst m V) (S : Finset V) :
    (I.cut S : ℤ) ≡ I.bal S [ZMOD 2] := by
  unfold bal
  have hdeg := I.sum_deg_eq_two_mul_internalEdges_add_cut S
  have hcast : (∑ v ∈ S, (I.deg v : ℤ)) = 2 * (I.internalEdges S : ℤ) + (I.cut S : ℤ) := by
    exact_mod_cast hdeg
  rw [hcast, Int.modEq_iff_dvd]
  exact ⟨(∑ v ∈ S, I.p v) - (I.internalEdges S : ℤ) - (I.cut S : ℤ), by ring⟩

lemma q_parity (I : RootInst m V) (S : Finset V) :
    (I.q S : ℤ) ≡ (I.cut S : ℤ) [ZMOD 2] :=
  (defect_parity (I.bal S)).trans (I.cut_parity S).symm

/-- Admissibility of a rooted preoriented multigraph instance. -/
structure Admissible (I : RootInst m V) : Prop where
  sum_mod : ∑ v : V, I.p v ≡ (I.totalEdges : ℤ) [ZMOD m]
  root_mod : (∑ v : V, I.rOut v : ℤ) ≡ I.p I.z [ZMOD m]
  root_deg : I.deg I.z ≤ 2 * m - 2 + I.q {I.z}
  cut_bound : ∀ S : Finset V, S.Nonempty → I.z ∉ S → S ≠ {I.z}ᶜ →
    (∀ v : V, I.v0 = some v → S ≠ {v}) → 2 * m - 2 + I.q S ≤ I.cut S

/-- An orientation of `I` extending the preorientation at `I.z` and achieving all out-degree
prescriptions modulo `m`. -/
@[expose] def HasExtension (I : RootInst m V) : Prop :=
  ∃ d : V → V → ℕ,
    (∀ v, d v v = 0) ∧
    (∀ u v, d u v + d v u = I.a u v) ∧
    (∀ v, d I.z v = I.rOut v) ∧
    (∀ v, d v I.z = I.rIn v) ∧
    (∀ v, (∑ w : V, d v w : ℤ) ≡ I.p v [ZMOD m])

/-! #### Reindexing along an equivalence -/

/-- Reindex a `RootInst` along an equivalence `e : V ≃ W`. -/
@[expose] def reindex (I : RootInst m V) (e : V ≃ W) : RootInst m W where
  a u v := I.a (e.symm u) (e.symm v)
  a_symm u v := I.a_symm _ _
  a_diag v := I.a_diag _
  p v := I.p (e.symm v)
  z := e I.z
  rOut v := I.rOut (e.symm v)
  rIn v := I.rIn (e.symm v)
  rOut_z := by simp [I.rOut_z]
  rIn_z := by simp [I.rIn_z]
  r_sum v := by simp [I.r_sum]
  v0 := I.v0.map e
  v0_spec w hw := by
    rcases Option.map_eq_some_iff.mp hw with ⟨v, hv, rfl⟩
    obtain ⟨hne, hdef⟩ := I.v0_spec v hv
    refine ⟨fun heq ↦ hne (e.injective heq), ?_⟩
    have hsum : (∑ w' : W, (I.a v (e.symm w') : ℤ)) = ∑ u : V, (I.a v u : ℤ) :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    simpa [hsum] using hdef

lemma reindex_deg (I : RootInst m V) (e : V ≃ W) (w : W) :
    (I.reindex e).deg w = I.deg (e.symm w) :=
  Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

lemma reindex_cut (I : RootInst m V) (e : V ≃ W) (S : Finset W) :
    (I.reindex e).cut S = I.cut (S.map e.symm.toEmbedding) := by
  unfold cut
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmap : Sᶜ.map e.symm.toEmbedding = (S.map e.symm.toEmbedding)ᶜ := by
    ext x
    simp
  rw [← hmap, Finset.sum_map]
  rfl

lemma reindex_internalEdges2 (I : RootInst m V) (e : V ≃ W) (S : Finset W) :
    (I.reindex e).internalEdges2 S = I.internalEdges2 (S.map e.symm.toEmbedding) := by
  unfold internalEdges2
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_map]
  rfl

lemma reindex_internalEdges (I : RootInst m V) (e : V ≃ W) (S : Finset W) :
    (I.reindex e).internalEdges S = I.internalEdges (S.map e.symm.toEmbedding) := by
  unfold internalEdges
  rw [I.reindex_internalEdges2 e S]

lemma reindex_totalEdges (I : RootInst m V) (e : V ≃ W) :
    (I.reindex e).totalEdges = I.totalEdges := by
  unfold totalEdges
  rw [I.reindex_internalEdges e Finset.univ]
  congr 1
  ext x
  simp

lemma reindex_nonRootEdges (I : RootInst m V) (e : V ≃ W) :
    (I.reindex e).nonRootEdges = I.nonRootEdges := by
  unfold nonRootEdges
  rw [I.reindex_internalEdges e ({(I.reindex e).z}ᶜ)]
  congr 1
  ext x
  simp [reindex]

lemma reindex_measure (I : RootInst m V) (e : V ≃ W) :
    (I.reindex e).measure = I.measure := by
  unfold measure
  rw [Fintype.card_congr e, I.reindex_nonRootEdges e]

lemma reindex_bal (I : RootInst m V) (e : V ≃ W) (S : Finset W) :
    (I.reindex e).bal S = I.bal (S.map e.symm.toEmbedding) := by
  unfold bal
  have hp : ∑ v ∈ S, (I.reindex e).p v = ∑ u ∈ S.map e.symm.toEmbedding, I.p u := by
    rw [Finset.sum_map]; rfl
  have hd : ∑ v ∈ S, ((I.reindex e).deg v : ℤ) =
      ∑ u ∈ S.map e.symm.toEmbedding, (I.deg u : ℤ) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [I.reindex_deg e v]
  rw [hp, hd]

lemma reindex_q (I : RootInst m V) (e : V ≃ W) (S : Finset W) :
    (I.reindex e).q S = I.q (S.map e.symm.toEmbedding) := by
  unfold q; rw [I.reindex_bal e S]

lemma reindex_admissible (I : RootInst m V) (e : V ≃ W) (hI : I.Admissible) :
    (I.reindex e).Admissible where
  sum_mod := by
    rw [I.reindex_totalEdges e]
    have hp : ∑ w : W, (I.reindex e).p w = ∑ v : V, I.p v :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [hp]
    exact hI.sum_mod
  root_mod := by
    have hr : (∑ w : W, ((I.reindex e).rOut w : ℤ)) = ∑ v : V, (I.rOut v : ℤ) :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    change (∑ w : W, ((I.reindex e).rOut w : ℤ)) ≡ I.p (e.symm (e I.z)) [ZMOD m]
    rw [hr, e.symm_apply_apply]
    exact hI.root_mod
  root_deg := by
    rw [I.reindex_deg e, I.reindex_q e]
    simpa [reindex] using hI.root_deg
  cut_bound S hSne hzS hScompl hv0 := by
    rw [I.reindex_q e S, I.reindex_cut e S]
    refine hI.cut_bound (S.map e.symm.toEmbedding) (hSne.map) ?_ ?_ ?_
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
      intro w hw heq
      apply hzS
      have hw' : w = e I.z := e.symm_apply_eq.mp heq
      change e I.z ∈ S
      exact hw' ▸ hw
    · intro heq
      apply hScompl
      ext w
      have hmem := Finset.ext_iff.mp heq (e.symm w)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_compl,
        Finset.mem_singleton] at hmem
      have hiff : w ∈ S ↔ e.symm w ≠ I.z := by
        constructor
        · intro hw; exact hmem.mp ⟨w, hw, rfl⟩
        · intro hne
          rcases hmem.mpr hne with ⟨w', hw', heqw⟩
          exact (e.symm.injective heqw) ▸ hw'
      simpa [reindex, e.symm_apply_eq] using hiff
    · intro v hv heq
      apply hv0 (e v) (by simp [reindex, hv])
      ext w
      have hmem := Finset.ext_iff.mp heq (e.symm w)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_singleton] at hmem
      constructor
      · intro hw
        have : e.symm w = v := hmem.mp ⟨w, hw, rfl⟩
        exact Finset.mem_singleton.mpr (e.symm_apply_eq.mp this)
      · intro hw
        have heqw : w = e v := Finset.mem_singleton.mp hw
        rcases hmem.mpr (by simp [heqw]) with ⟨w', hw', hww'⟩
        exact (e.symm.injective hww') ▸ hw'

lemma hasExtension_of_reindex (I : RootInst m V) (e : V ≃ W)
    (h : (I.reindex e).HasExtension) : I.HasExtension := by
  rcases h with ⟨d, hdiag, hsum, hrout, hrin, hmod⟩
  refine ⟨fun u v ↦ d (e u) (e v), fun v ↦ hdiag (e v), fun u v ↦ ?_, fun v ↦ ?_,
    fun v ↦ ?_, fun v ↦ ?_⟩
  · simpa [reindex] using hsum (e u) (e v)
  · simpa [reindex] using hrout (e v)
  · simpa [reindex] using hrin (e v)
  · have hs : (∑ w : V, (d (e v) (e w) : ℤ)) = ∑ w' : W, (d (e v) w' : ℤ) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    simpa [reindex, hs] using hmod (e v)

/-! #### Base cases `|V| ≤ 2` -/

lemma hasExtension_of_card_le_two (I : RootInst m V) (hI : I.Admissible)
    (hcard : Fintype.card V ≤ 2) : I.HasExtension := by
  classical
  refine ⟨fun u v ↦ if u = I.z then I.rOut v else if v = I.z then I.rIn u else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = I.z
    · subst hv; simp [I.rOut_z]
    · simp [hv]
  · intro u v
    by_cases hu : u = I.z
    · subst hu
      by_cases hv : v = I.z
      · subst hv; simp [I.rOut_z, I.a_diag]
      · simp [hv, I.r_sum v]
    · by_cases hv : v = I.z
      · subst hv
        have := I.r_sum u
        rw [I.a_symm u I.z]
        simp [hu]; omega
      · have huv : u = v := by
          by_contra hne
          have h3 : 3 ≤ Fintype.card V := by
            have hsub : ({I.z, u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
            have hc := Finset.card_le_card hsub
            have hcard3 : ({I.z, u, v} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [hne]
              · simp [Ne.symm hu, Ne.symm hv]
            simpa [hcard3] using hc
          omega
        subst huv
        simp [hu, I.a_diag]
  · intro v; simp
  · intro v
    by_cases hv : v = I.z
    · subst hv; simp [I.rOut_z, I.rIn_z]
    · simp [hv]
  · intro v
    by_cases hv : v = I.z
    · subst hv; simpa using hI.root_mod
    · have huniq : ∀ w : V, w = I.z ∨ w = v := by
        intro w
        by_contra h
        push Not at h
        have hsub : ({I.z, v, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        have hcard3 : ({I.z, v, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp [Ne.symm h.2]
          · simp [Ne.symm hv, Ne.symm h.1]
        have : 3 ≤ Fintype.card V := by simpa [hcard3] using hc
        omega
      have hpair : (Finset.univ : Finset V) = {I.z, v} := by
        ext w; simp [huniq w]
      have htot : I.totalEdges = I.a I.z v := by
        have h1 := I.totalEdges_eq_nonRootEdges_add_deg_root
        have hnr : I.nonRootEdges = 0 := by
          have h2 : 2 * I.nonRootEdges = I.internalEdges2 ({I.z}ᶜ) :=
            I.two_mul_internalEdges ({I.z}ᶜ)
          have hcpl : ({I.z}ᶜ : Finset V) = {v} := by
            ext w
            rcases huniq w with rfl | rfl <;> simp [hv, Ne.symm hv]
          rw [hcpl] at h2
          have h0 : I.internalEdges2 ({v} : Finset V) = 0 := by
            simp [internalEdges2, I.a_diag]
          omega
        have hdz : I.deg I.z = I.a I.z v := by
          unfold deg
          rw [hpair, Finset.sum_pair (Ne.symm hv), I.a_diag, zero_add]
        omega
      have hsum_p : ∑ w : V, I.p w = I.p I.z + I.p v := by
        rw [hpair, Finset.sum_pair (Ne.symm hv)]
      have hsum_rOut : (∑ w : V, (I.rOut w : ℤ)) = (I.rOut v : ℤ) := by
        rw [hpair, Finset.sum_pair (Ne.symm hv), I.rOut_z]
        simp
      have hsum_d : (∑ w : V,
          ((if v = I.z then I.rOut w else if w = I.z then I.rIn v else 0 : ℕ) : ℤ)) =
          (I.rIn v : ℤ) := by
        rw [hpair, Finset.sum_pair (Ne.symm hv)]
        simp [hv]
      dsimp only
      rw [hsum_d]
      have hsm := hI.sum_mod
      have hrm := hI.root_mod
      rw [hsum_p, htot] at hsm
      rw [hsum_rOut] at hrm
      have hrsum : (I.rOut v : ℤ) + (I.rIn v : ℤ) = (I.a I.z v : ℤ) := by
        exact_mod_cast I.r_sum v
      have h1 : (I.p I.z + I.p v : ℤ) - I.p I.z ≡ (I.a I.z v : ℤ) - I.rOut v [ZMOD m] :=
        hsm.sub hrm.symm
      have h2 : (I.a I.z v : ℤ) - I.rOut v = I.rIn v := by linarith
      have h3 : (I.p I.z + I.p v : ℤ) - I.p I.z = I.p v := by ring
      rw [h2, h3] at h1
      exact h1.symm

/-! #### Orientation reversal symmetry -/

/-- Reverse all edge prescriptions (`p' v = deg v - p v`) and swap `rOut` with `rIn`. -/
@[expose] def reverse (I : RootInst m V) : RootInst m V where
  a := I.a
  a_symm := I.a_symm
  a_diag := I.a_diag
  p v := (I.deg v : ℤ) - I.p v
  z := I.z
  rOut := I.rIn
  rIn := I.rOut
  rOut_z := I.rIn_z
  rIn_z := I.rOut_z
  r_sum v := by rw [add_comm]; exact I.r_sum v
  v0 := I.v0
  v0_spec v hv := by
    obtain ⟨hne, hdef⟩ := I.v0_spec v hv
    refine ⟨hne, ?_⟩
    have hcast : (∑ w : V, (I.a v w : ℤ)) = (I.deg v : ℤ) := by
      unfold deg; push_cast; rfl
    have hneg : 2 * ((I.deg v : ℤ) - I.p v) - (I.deg v : ℤ) =
        -(2 * I.p v - (I.deg v : ℤ)) := by ring
    rw [hcast] at hdef ⊢
    rw [hneg]
    by_cases hm0 : m = 0
    · subst hm0; unfold defect signedRep at hdef ⊢; simp_all
    · rw [defect_neg (by omega)]; exact hdef

lemma reverse_bal (I : RootInst m V) (S : Finset V) :
    I.reverse.bal S = -I.bal S := by
  unfold bal reverse deg
  simp only [Finset.sum_sub_distrib]
  ring

lemma reverse_q (I : RootInst m V) (hm : 1 ≤ m) (S : Finset V) :
    I.reverse.q S = I.q S := by
  unfold q
  rw [I.reverse_bal S, defect_neg hm]

lemma reverse_admissible (I : RootInst m V) (hm : 1 ≤ m) (hI : I.Admissible) :
    I.reverse.Admissible where
  sum_mod := by
    change ∑ v : V, ((I.deg v : ℤ) - I.p v) ≡ (I.totalEdges : ℤ) [ZMOD m]
    rw [Finset.sum_sub_distrib]
    have h2 : (∑ v : V, (I.deg v : ℤ)) = 2 * (I.totalEdges : ℤ) := by
      have := I.two_mul_internalEdges Finset.univ
      exact_mod_cast this.symm
    rw [h2]
    have hsub := (Int.ModEq.refl (2 * (I.totalEdges : ℤ))).sub hI.sum_mod
    have hr : 2 * (I.totalEdges : ℤ) - (I.totalEdges : ℤ) = (I.totalEdges : ℤ) := by ring
    rwa [hr] at hsub
  root_mod := by
    change (∑ v : V, I.rIn v : ℤ) ≡ (I.deg I.z : ℤ) - I.p I.z [ZMOD m]
    have hsum : (∑ v : V, I.rOut v) + (∑ v : V, I.rIn v) = I.deg I.z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ I.r_sum v
    have hcast : (∑ v : V, (I.rIn v : ℤ)) = (I.deg I.z : ℤ) - (∑ v : V, (I.rOut v : ℤ)) := by
      have : (∑ v : V, (I.rOut v : ℤ)) + (∑ v : V, (I.rIn v : ℤ)) = (I.deg I.z : ℤ) := by
        exact_mod_cast hsum
      linarith
    have hsub := (Int.ModEq.refl (I.deg I.z : ℤ)).sub hI.root_mod
    simpa [hcast] using hsub
  root_deg := by
    change I.deg I.z ≤ 2 * m - 2 + I.reverse.q {I.z}
    rw [I.reverse_q hm]
    exact hI.root_deg
  cut_bound S hSne hzS hScompl hv0 := by
    change 2 * m - 2 + I.reverse.q S ≤ I.cut S
    rw [I.reverse_q hm]
    exact hI.cut_bound S hSne hzS hScompl hv0

lemma hasExtension_of_reverse (I : RootInst m V) (h : I.reverse.HasExtension) :
    I.HasExtension := by
  rcases h with ⟨d, hdiag, hsum, hrout, hrin, hmod⟩
  refine ⟨fun u v ↦ d v u, hdiag, fun u v ↦ (hsum v u).trans (I.a_symm v u),
    hrin, hrout, fun v ↦ ?_⟩
  have hdeg : (∑ w : V, d v w) + (∑ w : V, d w v) = I.deg v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ hsum v w
  have hcast : (∑ w : V, (d w v : ℤ)) = (I.deg v : ℤ) - (∑ w : V, (d v w : ℤ)) := by
    have : (∑ w : V, (d v w : ℤ)) + (∑ w : V, (d w v : ℤ)) = (I.deg v : ℤ) := by
      exact_mod_cast hdeg
    linarith
  have hsub : (I.deg v : ℤ) - (∑ w : V, (d v w : ℤ)) ≡
      (I.deg v : ℤ) - ((I.deg v : ℤ) - I.p v) [ZMOD m] :=
    (Int.ModEq.refl (I.deg v : ℤ)).sub (hmod v)
  have hr : (I.deg v : ℤ) - ((I.deg v : ℤ) - I.p v) = I.p v := by ring
  rw [hr] at hsub
  simpa [hcast] using hsub

/-! #### Greedy splitting and cut contraction (`G / S` and `G / Sᶜ`) -/

/-- Any natural number `k ≤ ∑ u ∈ S, f u` can be partitioned into `b u ≤ f u` with
`∑ u ∈ S, b u = k`. -/
lemma exists_split_le {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hk : k ≤ ∑ u ∈ S, f u) :
    ∃ b : α → ℕ, (∀ u ∈ S, b u ≤ f u) ∧ ∑ u ∈ S, b u = k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    exact ⟨fun _ ↦ 0, by simp, by simp [hk]⟩
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs] at hk
    let bx := min k (f x)
    have hk' : k - bx ≤ ∑ u ∈ s, f u := by omega
    obtain ⟨b, hb_le, hb_sum⟩ := ih (k - bx) hk'
    refine ⟨Function.update b x bx, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · simp [bx]
      · have hne : u ≠ x := fun h ↦ hxs (h ▸ hus)
        simp [hne, hb_le u hus]
    · rw [Finset.sum_insert hxs, Function.update_self]
      have hcongr : ∑ u ∈ s, Function.update b x bx u = ∑ u ∈ s, b u :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hne : u ≠ x := fun h ↦ hxs (h ▸ hu)
          simp [hne]
      rw [hcongr, hb_sum]
      omega


end RootInst

end RootInstances

end PaperLib.SimpleGraph.ModuloOrientation
