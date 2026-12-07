/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphFactor.ModuloOrientationRootOps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribed-Outdegree Modulo-`m` Orientations of `(3m - 3)`-Edge-Connected Multigraphs

This module proves the all-parity prescribed-outdegree modulo-`m` orientation theorem (`m ≥ 3`)
for finite loopless multigraphs via strong induction on `μ(G, z) = |V| + |E(G - z)|` and secondary
minimization of `|E(G)|`, following Lovász–Thomassen–Wu–Zhang (2013) (who established `3m - 3` for
odd `m` and `3m - 2` for even `m`) and Hasanvand (2023/2024) (who sharpened the even-modulus bound
to `3m - 3` for all `m ≥ 3`).

## Main declarations

- `PaperLib.SimpleGraph.ModuloOrientation.RootInst.hasExtension_of_admissible`
- `PaperLib.SimpleGraph.ModuloOrientation.exists_orientation_modEq_of_cut_ge`
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.SimpleGraph.ModuloOrientation

universe u

namespace RootInst

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-! ### 2. Main Strong-Induction Theorem (Lovász–Thomassen–Wu–Zhang / Hasanvand) -/

/-- Primary induction hypothesis at measure `μ`: every admissible rooted multigraph instance on
`Fin n` with measure `< μ` admits an extending orientation. -/
private def PrimaryIH (m μ : ℕ) : Prop :=
  ∀ (n : ℕ) (J : RootInst m (Fin n)), J.measure < μ → J.Admissible → J.HasExtension

private lemma primaryIH_any {μ : ℕ} (hIH : PrimaryIH m μ)
    {W : Type u} [Fintype W] [DecidableEq W] (J : RootInst m W)
    (hmeas : J.measure < μ) (hAdm : J.Admissible) : J.HasExtension := by
  let e := Fintype.equivFin W
  refine J.hasExtension_of_reindex e (hIH (Fintype.card W) (J.reindex e) ?_ ?_)
  · rwa [J.reindex_measure e]
  · exact J.reindex_admissible e hAdm

/-- Structural properties (Claims 0–4) shared by every primary-minimal counterexample at measure
`μ`. -/
private lemma primary_min_structure {μ : ℕ} (hm : 3 ≤ m) (hIH : PrimaryIH m μ)
    (I : RootInst m V) (hmeas : I.measure = μ) (hI : I.Admissible) (hno : ¬ I.HasExtension) :
    3 ≤ Fintype.card V ∧
    (∀ S : Finset V, 2 ≤ S.card → I.z ∉ S → S ≠ {I.z}ᶜ → 2 * m - 2 + I.q S + 2 ≤ I.cut S) ∧
    (∀ v : V, v ≠ I.z → 0 < I.q {v}) ∧
    I.v0 = none ∧
    m ≤ I.deg I.z ∧
    ((∀ v : V, v ≠ I.z → 0 < I.t {v} ∧ I.t {v} < m) ∨
     (∀ v : V, v ≠ I.z → I.t {v} < 0)) := by
  have hcard3 : 3 ≤ Fintype.card V := by
    by_contra hlt
    exact hno (I.hasExtension_of_card_le_two hI (by omega))
  have hslack : ∀ S : Finset V, 2 ≤ S.card → I.z ∉ S → S ≠ {I.z}ᶜ →
      2 * m - 2 + I.q S + 2 ≤ I.cut S := by
    intro S hS2 hzS hScompl
    by_contra hlt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hge : 2 * m - 2 + I.q S ≤ I.cut S :=
      hI.cut_bound S hSne hzS hScompl fun v _ heq ↦ by
        have : S.card = 1 := by simp [heq]
        omega
    have hpar := I.q_parity S
    have htight : I.cut S ≤ 2 * m - 2 + I.q S := by
      have hdiff : ((I.cut S : ℤ) - (I.q S : ℤ)) ≡ 0 [ZMOD 2] := by
        simpa using hpar.symm.sub_right (I.q S : ℤ)
      rw [Int.modEq_zero_iff_dvd] at hdiff
      rcases hdiff with ⟨k, hk⟩
      omega
    have hExtOut : (I.contractOut S hzS).HasExtension :=
      primaryIH_any hIH _ (hmeas ▸ I.contractOut_measure_lt S hzS hS2)
        (I.contractOut_admissible hI S hS2 hzS)
    have hExtIn : ∀ (b : V → ℕ) (hb : ∀ u ∈ S, b u ≤ ∑ y ∈ Sᶜ, I.a u y),
        (I.contractIn S b hb).Admissible → (I.contractIn S b hb).HasExtension := fun b hb hAdm ↦
      primaryIH_any hIH _ (hmeas ▸ I.contractIn_measure_lt S hzS hScompl b hb) hAdm
    exact hno (I.hasExtension_of_tight_cut (by omega) hI S hzS htight hExtOut hExtIn)
  have hq_pos : ∀ v : V, v ≠ I.z → 0 < I.q {v} := by
    by_contra hall
    push Not at hall
    have hex : ∃ v : V, v ≠ I.z ∧ I.q {v} = 0 ∧ (∀ w, I.v0 = some w → w = v) := by
      cases hvo : I.v0 with
      | some w =>
        obtain ⟨hwz, hdef⟩ := I.v0_spec w hvo
        refine ⟨w, hwz, ?_, fun _ hw ↦ by simp at hw; exact hw.symm⟩
        unfold q bal deg
        simpa [Finset.sum_singleton] using hdef
      | none =>
        rcases hall with ⟨v, hvz, hvq⟩
        exact ⟨v, hvz, by omega, fun _ hw ↦ by simp at hw⟩
    rcases hex with ⟨v, hvz, hqv, hv0_ok⟩
    by_cases htwo : ∃ x y : V, x ≠ y ∧ 1 ≤ I.a v x ∧ 1 ≤ I.a v y
    · rcases htwo with ⟨x, y, hxy, hvx, hvy⟩
      have hxv : x ≠ v := fun h ↦ by subst h; rw [I.a_diag] at hvx; omega
      have hyv : y ≠ v := fun h ↦ by subst h; rw [I.a_diag] at hvy; omega
      by_cases hyz : y = I.z
      · have hxz : x ≠ I.z := fun h ↦ hxy (h.trans hyz.symm)
        obtain ⟨hmlt, hAdm, hpull⟩ :=
          I.liftZeroVertex_props hI v y x hvz hxy.symm hyv hxv hxz hvy hvx hqv hv0_ok hslack
        exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
      · obtain ⟨hmlt, hAdm, hpull⟩ :=
          I.liftZeroVertex_props hI v x y hvz hxy hxv hyv hyz hvx hvy hqv hv0_ok hslack
        exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
    · push Not at htwo
      by_cases hnbr : ∃ x : V, x ≠ I.z ∧ 1 ≤ I.a v x
      · rcases hnbr with ⟨x, hxz, hvx⟩
        have hxv : x ≠ v := fun h ↦ by subst h; rw [I.a_diag] at hvx; omega
        have honly : ∀ w : V, w ≠ x → I.a v w = 0 := by
          intro w hwx
          have := htwo x w (Ne.symm hwx) hvx
          omega
        obtain ⟨hmlt, hAdm, hpull⟩ :=
          I.deleteZeroSingle_props (by omega) hI v x hvz hxz hxv hqv hv0_ok honly
        exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
      · push Not at hnbr
        by_cases hdzv : 1 ≤ I.a v I.z
        · have honlyz : ∀ w : V, w ≠ I.z → I.a v w = 0 := fun w hwz ↦ by
            have := hnbr w hwz; omega
          let W : Finset V := ({I.z, v} : Finset V)ᶜ
          have hW_card : W.card = Fintype.card V - 2 := by
            unfold W
            rw [Finset.card_compl, Finset.card_pair hvz.symm]
          have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
          have hzW : I.z ∉ W := by simp [W]
          have hvW : v ∉ W := by simp [W]
          have hWcompl : W ≠ {I.z}ᶜ := fun heq ↦ hvW (heq.symm ▸ by simp [hvz])
          have hW_bound : 2 * m - 2 + I.q W ≤ I.cut W :=
            hI.cut_bound W hWne hzW hWcompl fun w hw heq ↦ by
              have hwv : w = v := hv0_ok w hw
              exact hvW (heq.symm ▸ by simp [hwv])
          have hWc : Wᶜ = {I.z, v} := compl_compl _
          have hbalW : I.bal Wᶜ ≡ I.bal {I.z} [ZMOD (2 * (m : ℤ))] := by
            have hun : ({I.z, v} : Finset V) = {I.z} ∪ {v} := by ext u; simp
            rw [hWc, hun, I.bal_union_disjoint (Finset.disjoint_singleton.mpr hvz.symm)]
            have hbv : I.bal {v} ≡ 0 [ZMOD (2 * (m : ℤ))] := (defect_zero_iff (by omega) _).mp hqv
            simpa using hbv.add_left (I.bal {I.z})
          have hqW : I.q W = I.q {I.z} := by
            rw [← I.q_compl (by omega) hI.sum_mod W]
            exact defect_congr hbalW
          have hcutW_eq : I.cut W + I.a I.z v = I.deg I.z := by
            rw [← I.cut_compl W, hWc]
            unfold cut
            rw [Finset.sum_pair hvz.symm]
            have hv0cut : ∑ w ∈ ({I.z, v} : Finset V)ᶜ, I.a v w = 0 := by
              refine Finset.sum_eq_zero fun w hw ↦ honlyz w ?_
              intro h; exact (Finset.mem_compl.mp hw) (by simp [h])
            rw [hv0cut, add_zero]
            have hsplit : I.deg I.z =
                (∑ w ∈ ({I.z, v} : Finset V)ᶜ, I.a I.z w) +
                  (∑ w ∈ ({I.z, v} : Finset V), I.a I.z w) := by
              unfold deg
              rw [add_comm, Finset.sum_add_sum_compl]
            rw [Finset.sum_pair hvz.symm, I.a_diag, zero_add] at hsplit
            omega
          have hrd := hI.root_deg
          rw [I.a_symm v I.z] at hdzv
          omega
        · have hall0 : ∀ w : V, I.a v w = 0 := by
            intro w
            by_cases hwz : w = I.z
            · subst hwz; omega
            · have := hnbr w hwz; omega
          have hWne : (({I.z, v} : Finset V)ᶜ).Nonempty := by
            refine Finset.card_pos.mp ?_
            rw [Finset.card_compl, Finset.card_pair hvz.symm]
            omega
          rcases hWne with ⟨x, hx⟩
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          obtain ⟨hmlt, hAdm, hpull⟩ :=
            I.deleteZeroSingle_props (by omega) hI v x hvz hx.1 hx.2 hqv hv0_ok
              (fun w _ ↦ hall0 w)
          exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
  have hv0_none : I.v0 = none := by
    cases hvo : I.v0 with
    | none => rfl
    | some v =>
      obtain ⟨hvz, hdef⟩ := I.v0_spec v hvo
      have hqv : I.q {v} = 0 := by unfold q bal deg; simpa [Finset.sum_singleton] using hdef
      have := hq_pos v hvz
      omega
  have hconn : ∀ C : Finset V, C.Nonempty → I.z ∉ C → C ≠ {I.z}ᶜ →
      ∃ u ∈ C, ∃ w ∈ ({I.z}ᶜ : Finset V) \ C, 1 ≤ I.a u w := by
    intro C hCne hzC hCcompl
    by_contra hnone
    push Not at hnone
    let D : Finset V := ({I.z}ᶜ : Finset V) \ C
    have hDne : D.Nonempty := by
      have hsub : C ⊆ ({I.z}ᶜ : Finset V) := fun u hu ↦
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun h ↦ hzC (h ▸ hu))
      exact Finset.sdiff_nonempty.mpr (fun h ↦ hCcompl (Finset.Subset.antisymm hsub h))
    have hzD : I.z ∉ D := by simp [D]
    have hDcompl : D ≠ {I.z}ᶜ := by
      intro heq
      rcases hCne with ⟨u, hu⟩
      have huD : u ∈ D := heq.symm ▸ Finset.mem_compl.mpr
        (Finset.notMem_singleton.mpr fun h ↦ hzC (h ▸ hu))
      exact (Finset.mem_sdiff.mp huD).2 hu
    have hcutC : 2 * m - 2 ≤ I.cut C := by
      have := hI.cut_bound C hCne hzC hCcompl (fun _ h ↦ by simp [hv0_none] at h)
      omega
    have hcutD : 2 * m - 2 ≤ I.cut D := by
      have := hI.cut_bound D hDne hzD hDcompl (fun _ h ↦ by simp [hv0_none] at h)
      omega
    have hCeq : I.cut C = ∑ u ∈ C, I.a u I.z := by
      unfold cut
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_eq_single I.z]
      · intro w hw hwz
        have hwD : w ∈ D := Finset.mem_sdiff.mpr
          ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hwz), Finset.mem_compl.mp hw⟩
        have := hnone u hu w hwD
        omega
      · intro hz; exact (hz (Finset.mem_compl.mpr hzC)).elim
    have hDeq : I.cut D = ∑ w ∈ D, I.a w I.z := by
      unfold cut
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.sum_eq_single I.z]
      · intro u hu huz
        have huC : u ∈ C := by
          have hu1 := Finset.mem_compl.mp hu
          by_contra huC
          exact hu1 (Finset.mem_sdiff.mpr
            ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huz), huC⟩)
        have := hnone u huC w hw
        rw [I.a_symm]
        omega
      · intro hz; exact (hz (Finset.mem_compl.mpr hzD)).elim
    have hdisj : Disjoint C D := Finset.disjoint_sdiff
    have hun : C ∪ D = ({I.z}ᶜ : Finset V) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton, D]
      by_cases huC : u ∈ C
      · simp [huC, show u ≠ I.z from fun h ↦ hzC (h ▸ huC)]
      · simp [huC]
    have hdz_eq : I.deg I.z = I.cut C + I.cut D := by
      rw [hCeq, hDeq, ← Finset.sum_union hdisj, hun]
      rw [← I.cut_singleton I.z]
      unfold cut
      rw [Finset.sum_singleton]
      exact Finset.sum_congr rfl fun u _ ↦ I.a_symm I.z u
    have hqz_le : I.q {I.z} ≤ m := defect_le (by omega) _
    have hrd := hI.root_deg
    omega
  have hdz_ge : m ≤ I.deg I.z := by
    by_contra hlt
    have hex_u : ({I.z}ᶜ : Finset V).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_compl, Finset.card_singleton]
      omega
    rcases hex_u with ⟨x, hx⟩
    have hxz : x ≠ I.z := Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)
    have hxcompl : ({x} : Finset V) ≠ {I.z}ᶜ := by
      intro heq
      have h1 : ({x} : Finset V).card = 1 := Finset.card_singleton x
      have h2 : ({I.z}ᶜ : Finset V).card = Fintype.card V - 1 := by
        rw [Finset.card_compl, Finset.card_singleton]
      rw [heq] at h1
      omega
    obtain ⟨u, hu, y, hy, haxy⟩ := hconn {x} (Finset.singleton_nonempty x)
      (by simp [hxz.symm]) hxcompl
    rcases Finset.mem_singleton.mp hu with rfl
    rcases Finset.mem_sdiff.mp hy with ⟨hy1, hy2⟩
    have hyz : y ≠ I.z := Finset.notMem_singleton.mp (Finset.mem_compl.mp hy1)
    have hxy : u ≠ y := fun h ↦ hy2 (by simp [h])
    obtain ⟨hmlt, hAdm, hpull⟩ :=
      I.subdivideToRoot_props hm hI u y hxy hxz hyz haxy (by omega) hv0_none
    exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
  have hsign : (∀ v : V, v ≠ I.z → 0 < I.t {v} ∧ I.t {v} < m) ∨
      (∀ v : V, v ≠ I.z → I.t {v} < 0) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨a, haz, ha_bad⟩, ⟨b, hbz, hb_nonneg⟩⟩
    have htb_pos : 0 < I.t {b} := by
      have hqb := hq_pos b hbz
      unfold q defect at hqb
      unfold t at hb_nonneg ⊢
      omega
    let P : Finset V := ({I.z}ᶜ : Finset V).filter fun v ↦
      0 < I.t {v} ∧ ¬ (I.t {v} = m ∧ v = a)
    have hPne : P.Nonempty := by
      by_cases hba : b = a
      · subst hba
        have hex_c : (({I.z, b} : Finset V)ᶜ).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_compl, Finset.card_pair hbz.symm]
          omega
        rcases hex_c with ⟨c, hc⟩
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        by_cases htc : 0 < I.t {c}
        · exact ⟨c, Finset.mem_filter.mpr
            ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hc.1), htc,
              fun ⟨_, hcb⟩ ↦ hc.2 hcb⟩⟩
        · exfalso
          let P' : Finset V := ({I.z}ᶜ : Finset V).filter fun v ↦ 0 < I.t {v}
          have hP'ne : P'.Nonempty :=
            ⟨b, Finset.mem_filter.mpr
              ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hbz), htb_pos⟩⟩
          have hzP' : I.z ∉ P' := by simp [P']
          have hP'compl : P' ≠ {I.z}ᶜ := fun heq ↦ by
            have hcP' : c ∈ P' := heq.symm ▸ Finset.mem_compl.mpr
              (Finset.notMem_singleton.mpr hc.1)
            exact htc (Finset.mem_filter.mp hcP').2
          obtain ⟨x, hxP', y, hyN', haxy⟩ := hconn P' hP'ne hzP' hP'compl
          have hx_mem := Finset.mem_filter.mp hxP'
          have hxz : x ≠ I.z := Finset.notMem_singleton.mp (Finset.mem_compl.mp hx_mem.1)
          have hy_sdiff := Finset.mem_sdiff.mp hyN'
          have hyz : y ≠ I.z := Finset.notMem_singleton.mp (Finset.mem_compl.mp hy_sdiff.1)
          have hxy : x ≠ y := fun h ↦ hy_sdiff.2 (h ▸ hxP')
          have hty_neg : I.t {y} < 0 := by
            have hnotpos : ¬ 0 < I.t {y} := fun hp ↦
              hy_sdiff.2 (Finset.mem_filter.mpr ⟨hy_sdiff.1, hp⟩)
            have hqy := hq_pos y hyz
            unfold q defect at hqy
            unfold t at hnotpos ⊢
            omega
          obtain ⟨hmlt, hAdm, hpull⟩ := I.deleteOppositeEdge_props (by omega) hI x y hxy hxz hyz
            haxy hx_mem.2 (Or.inl hty_neg) hv0_none hslack
          exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
      · exact ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hbz), htb_pos,
            fun ⟨_, h⟩ ↦ hba h⟩⟩
    have hzP : I.z ∉ P := by simp [P]
    have hPcompl : P ≠ {I.z}ᶜ := by
      intro heq
      have haP : a ∈ P := heq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr haz)
      have ha_filt := Finset.mem_filter.mp haP
      have hta_le : I.t {a} ≤ m := signedRep_le (by omega) _
      have hta_ge : m ≤ I.t {a} := ha_bad ha_filt.2.1
      exact ha_filt.2.2 ⟨by omega, rfl⟩
    obtain ⟨x, hxP, y, hyN, haxy⟩ := hconn P hPne hzP hPcompl
    have hx_filt := Finset.mem_filter.mp hxP
    have hxz : x ≠ I.z := Finset.notMem_singleton.mp (Finset.mem_compl.mp hx_filt.1)
    have hy_sdiff := Finset.mem_sdiff.mp hyN
    have hyz : y ≠ I.z := Finset.notMem_singleton.mp (Finset.mem_compl.mp hy_sdiff.1)
    have hxy : x ≠ y := fun h ↦ hy_sdiff.2 (h ▸ hxP)
    have hty : I.t {y} < 0 ∨ I.t {y} = m := by
      by_cases hpos : 0 < I.t {y}
      · right
        by_contra hne
        exact hy_sdiff.2 (Finset.mem_filter.mpr ⟨hy_sdiff.1, hpos, fun ⟨hm', _⟩ ↦ hne hm'⟩)
      · left
        have hqy := hq_pos y hyz
        unfold q defect at hqy
        unfold t at hpos ⊢
        omega
    obtain ⟨hmlt, hAdm, hpull⟩ := I.deleteOppositeEdge_props (by omega) hI x y hxy hxz hyz
      haxy hx_filt.2.1 hty hv0_none hslack
    exact hno (hpull (primaryIH_any hIH _ (hmeas ▸ hmlt) hAdm))
  exact ⟨hcard3, hslack, hq_pos, hv0_none, hdz_ge, hsign⟩

/-- **Strengthened Rooted Modulo-`m` Orientation Extension Theorem** (`m ≥ 3`, all parities):
every admissible preoriented rooted multigraph instance `I` extends to an orientation achieving all
prescribed out-degrees modulo `m`. -/
theorem hasExtension_of_admissible (hm : 3 ≤ m) (I : RootInst m V) (hI : I.Admissible) :
    I.HasExtension := by
  suffices hmain : ∀ μ : ℕ, ¬ ∃ (n : ℕ) (J : RootInst m (Fin n)),
      J.measure = μ ∧ J.Admissible ∧ ¬ J.HasExtension by
    by_contra hno
    let e := Fintype.equivFin V
    exact hmain I.measure ⟨Fintype.card V, I.reindex e, I.reindex_measure e,
      I.reindex_admissible e hI, fun h ↦ hno (I.hasExtension_of_reindex e h)⟩
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    intro hex
    have hIH : PrimaryIH m μ := fun n J hmlt hAdm ↦ by
      by_contra hno
      exact ih J.measure hmlt ⟨n, J, rfl, hAdm, hno⟩
    have hex_e : ∃ e : ℕ, ∃ (n : ℕ) (J : RootInst m (Fin n)),
        J.measure = μ ∧ J.totalEdges = e ∧ J.Admissible ∧ ¬ J.HasExtension := by
      rcases hex with ⟨n, J, hmeas, hAdm, hno⟩
      exact ⟨J.totalEdges, n, J, hmeas, rfl, hAdm, hno⟩
    classical
    let e₀ : ℕ := Nat.find hex_e
    have he₀_spec := Nat.find_spec hex_e
    have he₀_min : ∀ e' < e₀, ¬ ∃ (n : ℕ) (J : RootInst m (Fin n)),
        J.measure = μ ∧ J.totalEdges = e' ∧ J.Admissible ∧ ¬ J.HasExtension :=
      fun e' hlt ↦ Nat.find_min hex_e hlt
    rcases he₀_spec with ⟨n, J₀, hmeas₀, htot₀, hAdm₀, hno₀⟩
    obtain ⟨_, _, _, _, _, hsign₀⟩ := primary_min_structure hm hIH J₀ hmeas₀ hAdm₀ hno₀
    have hpos_ce : ∃ J : RootInst m (Fin n),
        J.measure = μ ∧ J.totalEdges = e₀ ∧ J.Admissible ∧ ¬ J.HasExtension ∧
        ∀ v : Fin n, v ≠ J.z → 0 < J.t {v} ∧ J.t {v} < m := by
      rcases hsign₀ with hpos | hneg
      · exact ⟨J₀, hmeas₀, htot₀, hAdm₀, hno₀, hpos⟩
      · refine ⟨J₀.reverse, hmeas₀, htot₀, J₀.reverse_admissible (by omega) hAdm₀,
          fun h ↦ hno₀ (J₀.hasExtension_of_reverse h), fun v hvz ↦ ?_⟩
        have hlt : J₀.t {v} < 0 := hneg v hvz
        have hgt : -(m : ℤ) < J₀.t {v} := signedRep_gt_neg (by omega) _
        have hsr : J₀.reverse.t {v} = -J₀.t {v} := by
          unfold t at hlt ⊢
          rw [J₀.reverse_bal {v}]
          exact signedRep_neg_of_lt (by omega) (by omega)
        rw [hsr]
        omega
    rcases hpos_ce with ⟨J, hmeas, htot, hAdm, hno, hpos⟩
    obtain ⟨hcard3, hslack, _, hv0_none, hdz_ge, _⟩ := primary_min_structure hm hIH J hmeas hAdm hno
    have hrIn0 : ∀ x : Fin n, J.rIn x = 0 := by
      intro x
      by_contra hne
      have hxz : x ≠ J.z := fun h ↦ hne (h ▸ J.rIn_z)
      have h1 : 1 ≤ J.rIn x := by omega
      obtain ⟨hm_eq, ht_lt, hAdm', hpull⟩ :=
        J.deleteRootInEdge_props (by omega) hAdm x hxz h1 (hpos x hxz).1 hv0_none hslack
      have hExt' : (J.deleteRootInEdge x hxz h1).HasExtension := by
        by_contra hno'
        exact he₀_min _ (htot ▸ ht_lt) ⟨n, _, hmeas ▸ hm_eq, rfl, hAdm', hno'⟩
      exact hno (hpull hExt')
    let r : ℕ := (J.p J.z % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have h1 : 0 ≤ J.p J.z % (m : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : J.p J.z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      dsimp [r]; omega
    have hr_mod : J.p J.z ≡ (r : ℤ) [ZMOD m] := by
      have h1 : 0 ≤ J.p J.z % (m : ℤ) := Int.emod_nonneg _ (by omega)
      have hcast : (r : ℤ) = J.p J.z % (m : ℤ) := Int.toNat_of_nonneg h1
      rw [hcast]
      exact (Int.mod_modEq (J.p J.z) (m : ℤ)).symm
    have hdz_eq_rOut : J.deg J.z = ∑ u : Fin n, J.rOut u := by
      unfold deg
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have := J.r_sum u
      have := hrIn0 u
      omega
    have hdz_mod : (J.deg J.z : ℤ) ≡ (r : ℤ) [ZMOD m] := by
      have hcast : (J.deg J.z : ℤ) = ∑ u : Fin n, (J.rOut u : ℤ) := by
        rw [← Nat.cast_sum, hdz_eq_rOut]
      rw [hcast]
      exact hAdm.root_mod.trans hr_mod
    have hdz_le : J.deg J.z ≤ 3 * m - 2 := by
      have := hAdm.root_deg
      have := defect_le (by omega : 1 ≤ m) (J.bal {J.z})
      unfold q at ‹J.deg J.z ≤ 2 * m - 2 + J.q {J.z}›
      omega
    have hdz_eq : J.deg J.z = m + r := by
      rw [Int.modEq_iff_dvd] at hdz_mod
      rcases hdz_mod with ⟨k, hk⟩
      have h1 : (m : ℤ) ≤ (J.deg J.z : ℤ) := by omega
      have h2 : (J.deg J.z : ℤ) ≤ 3 * (m : ℤ) - 2 := by omega
      have h3 : (r : ℤ) < (m : ℤ) := by omega
      have h4 : (3 : ℤ) ≤ (m : ℤ) := by omega
      have hk_gt : -3 < k := by nlinarith
      have hk_lt : k < 0 := by nlinarith
      have hk_cases : k = -1 ∨ k = -2 := by omega
      rcases hk_cases with rfl | rfl
      · omega
      · have h2mr : J.deg J.z = 2 * m + r := by omega
        have hqz_r : J.q {J.z} = r := by
          have hmod2 : (r : ℤ) ≡ J.bal {J.z} [ZMOD (2 * (m : ℤ))] := by
            unfold bal
            simp only [Finset.sum_singleton, h2mr]
            rw [Int.modEq_iff_dvd] at hr_mod ⊢
            rcases hr_mod with ⟨j, hj⟩
            refine ⟨-j - 1, ?_⟩
            have hcast : ((2 * m + r : ℕ) : ℤ) = 2 * (m : ℤ) + (r : ℤ) := by omega
            rw [hcast]
            linarith
          unfold q
          have hd := defect_eq_of_abs_le (by omega : 1 ≤ m) (by omega : -(m : ℤ) ≤ (r : ℤ))
            (by omega : (r : ℤ) ≤ (m : ℤ)) hmod2
          simpa using hd
        have := hAdm.root_deg
        omega
    have hex_x : ∃ x : Fin n, 1 ≤ J.rOut x := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ u : Fin n, J.rOut u = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by have := h0 u; omega
      omega
    rcases hex_x with ⟨x, hrOut_x⟩
    have hxz : x ≠ J.z := fun h ↦ by rw [h, J.rOut_z] at hrOut_x; omega
    obtain ⟨hm_eq, hAdm', htx_neg, hty_eq, hpull⟩ :=
      J.flipRootOutEdge_props hm hAdm x hxz hrOut_x hrIn0 r hr_lt hr_mod hdz_eq
        (hpos x hxz).1 (hpos x hxz).2 hv0_none hslack
    have hExt' : (J.flipRootOutEdge hm x hxz hrOut_x).HasExtension := by
      by_contra hno'
      obtain ⟨_, _, _, _, _, hsign'⟩ :=
        primary_min_structure hm hIH (J.flipRootOutEdge hm x hxz hrOut_x) (hmeas ▸ hm_eq) hAdm' hno'
      have hex_y : (({J.z, x} : Finset (Fin n))ᶜ).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_compl, Finset.card_pair hxz.symm]
        omega
      rcases hex_y with ⟨y, hy⟩
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      have hty_pos : 0 < (J.flipRootOutEdge hm x hxz hrOut_x).t {y} := by
        rw [hty_eq y hy.1 hy.2]
        exact (hpos y hy.1).1
      rcases hsign' with hall_pos | hall_neg
      · have := (hall_pos x hxz).1
        omega
      · have := hall_neg y hy.1
        omega
    exact hno (hpull hExt')

end RootInst

/-! ### 3. Unrooted `(3m - 3)`-Edge-Connected Multigraph Orientation Theorem -/

/-- **All-parity `(3m - 3)`-edge-connected modulo-`m` orientation theorem** (`m ≥ 3`):
given a finite loopless multigraph `a : V → V → ℕ` (`a u v = a v u`, `a v v = 0`) and integer
out-degree prescriptions `p : V → ℤ` with `∑ v, p v ≡ |E(a)| [ZMOD m]`, if every nontrivial cut
`S ⊆ V` has size at least `3 * m - 3`, then there exists an orientation `d : V → V → ℕ` with
`d u v + d v u = a u v` and `∑ w, d v w ≡ p v [ZMOD m]` for every `v : V`. -/
theorem exists_orientation_modEq_of_cut_ge {V : Type u} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 3 ≤ m)
    (a : V → V → ℕ) (ha_symm : ∀ u v, a u v = a v u) (ha_diag : ∀ v, a v v = 0)
    (p : V → ℤ)
    (hsum : 2 * (∑ v : V, p v) ≡ (∑ u : V, ∑ v : V, (a u v : ℤ)) [ZMOD (2 * (m : ℤ))])
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 3 * m - 3 ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, a u v) :
    ∃ d : V → V → ℕ,
      (∀ v, d v v = 0) ∧
      (∀ u v, d u v + d v u = a u v) ∧
      (∀ v, (∑ w : V, (d v w : ℤ)) ≡ p v [ZMOD m]) := by
  classical
  let I : RootInst m (Option V) :=
    { a := fun u v ↦ match u, v with
        | none, _ => 0
        | _, none => 0
        | some x, some y => a x y
      a_symm := fun u v ↦ by cases u <;> cases v <;> simp [ha_symm]
      a_diag := fun u ↦ by cases u <;> simp [ha_diag]
      p := fun u ↦ match u with
        | none => 0
        | some x => p x
      z := none
      rOut := fun _ ↦ 0
      rIn := fun _ ↦ 0
      rOut_z := rfl
      rIn_z := rfl
      r_sum := fun u ↦ by cases u <;> rfl
      v0 := none
      v0_spec := fun _ h ↦ by simp at h }
  have htot : 2 * (I.totalEdges : ℤ) = ∑ u : V, ∑ v : V, (a u v : ℤ) := by
    have h2 : 2 * I.totalEdges = ∑ u : Option V, ∑ v : Option V, I.a u v :=
      I.two_mul_internalEdges Finset.univ
    have hopt : ∑ u : Option V, ∑ v : Option V, I.a u v = ∑ u : V, ∑ v : V, a u v := by
      rw [Fintype.sum_option]
      simp only [I, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Fintype.sum_option]
      simp
    rw [hopt] at h2
    have := congrArg (fun n : ℕ ↦ (n : ℤ)) h2
    simpa [Nat.cast_sum] using this
  have hAdm : I.Admissible := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : ∑ u : Option V, I.p u = ∑ v : V, p v := by
        rw [Fintype.sum_option]; simp [I]
      rw [hsp]
      rw [← htot] at hsum
      rw [Int.modEq_iff_dvd] at hsum ⊢
      rcases hsum with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · simp [I]
    · have hdz : I.deg I.z = 0 := by
        unfold RootInst.deg; simp [I]
      rw [hdz]; omega
    · intro S hSne hnoneS hScompl _
      let S0 : Finset V := Finset.univ.filter fun x : V ↦ some x ∈ S
      have hS0_ne : S0.Nonempty := by
        rcases hSne with ⟨u, hu⟩
        cases u with
        | none => exact (hnoneS hu).elim
        | some x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hu⟩⟩
      have hS0c_ne : S0ᶜ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hScompl
        ext u
        simp only [Finset.mem_compl, Finset.mem_singleton]
        cases u with
        | none => simp [I, hnoneS]
        | some x =>
          have hxS0 : x ∈ S0 := by
            by_contra hnot
            have : x ∈ S0ᶜ := Finset.mem_compl.mpr hnot
            rw [hempty] at this
            exact Finset.notMem_empty x this
          simp [I, (Finset.mem_filter.mp hxS0).2]
      have hnone : none ∉ S := hnoneS
      have hcut_eq : I.cut S = ∑ u ∈ S0, ∑ v ∈ S0ᶜ, a u v := by
        unfold RootInst.cut
        have hS_eq : S = S0.map ⟨some, Option.some_injective V⟩ := by
          ext u
          cases u with
          | none => simp [hnone]
          | some x => simp [S0]
        have hSc_eq : Sᶜ = insert none (S0ᶜ.map ⟨some, Option.some_injective V⟩) := by
          ext v
          cases v with
          | none => simp [hnone]
          | some y => simp [S0]
        rw [hSc_eq, hS_eq, Finset.sum_map]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_insert (by simp), Finset.sum_map]
        simp [I]
      have hge := hcut S0 hS0_ne hS0c_ne
      rw [← hcut_eq] at hge
      exact cut_ge_of_three_mul_sub_three hm hge (I.cut_parity S)
  obtain ⟨d', hd'_diag, hd'_sum, _, _, hd'_mod⟩ := I.hasExtension_of_admissible hm hAdm
  refine ⟨fun u v ↦ d' (some u) (some v), fun v ↦ hd'_diag (some v),
    fun u v ↦ hd'_sum (some u) (some v), fun v ↦ ?_⟩
  have hmod := hd'_mod (some v)
  rw [Fintype.sum_option] at hmod
  have hd0 : d' (some v) none = 0 := by
    have := hd'_sum (some v) none
    change d' (some v) none + d' none (some v) = 0 at this
    omega
  simpa [hd0, I] using hmod

/-! ### 4. Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate joint-hypothesis witness for `RootInst.Admissible` and
`RootInst.hasExtension_of_admissible` (`m = 3`, three vertices, nonempty `rOut` and `rIn`,
`v0 = none`, nontrivial cuts `{1}` and `{2}`). -/
private example :
    ∃ I : RootInst 3 (Fin 3), I.Admissible ∧ I.HasExtension := by
  let a : Fin 3 → Fin 3 → ℕ
    | 0, 1 | 1, 0 => 1
    | 0, 2 | 2, 0 => 1
    | 1, 2 | 2, 1 => 5
    | _, _ => 0
  let p : Fin 3 → ℤ
    | 0 => 1
    | _ => 3
  let rOut : Fin 3 → ℕ
    | 1 => 1
    | _ => 0
  let rIn : Fin 3 → ℕ
    | 2 => 1
    | _ => 0
  let I : RootInst 3 (Fin 3) :=
    { a := a
      a_symm := by decide
      a_diag := by decide
      p := p
      z := 0
      rOut := rOut
      rIn := rIn
      rOut_z := rfl
      rIn_z := rfl
      r_sum := by decide
      v0 := none
      v0_spec := fun _ h ↦ by simp at h }
  have hAdm : I.Admissible := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro S hSne h0 hcompl _
    have h0' : (0 : Fin 3) ∉ S := h0
    have hS : S = {1} ∨ S = {2} := by
      have hsub : S ⊆ {1, 2} := by
        intro x hx
        fin_cases x
        · exact (h0' hx).elim
        · simp
        · simp
      rcases hSne with ⟨x, hx⟩
      have hx12 := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
      rcases hx12 with rfl | rfl
      · by_cases h2 : (2 : Fin 3) ∈ S
        · exfalso
          apply hcompl
          ext y
          fin_cases y <;> simp [I, h0', hx, h2]
        · left
          ext y
          fin_cases y <;> simp [h0', hx, h2]
      · by_cases h1 : (1 : Fin 3) ∈ S
        · exfalso
          apply hcompl
          ext y
          fin_cases y <;> simp [I, h0', hx, h1]
        · right
          ext y
          fin_cases y <;> simp [h0', hx, h1]
    rcases hS with rfl | rfl <;> decide
  exact ⟨I, hAdm, I.hasExtension_of_admissible (by omega) hAdm⟩

/-- Non-degenerate joint-hypothesis witness for `exists_orientation_modEq_of_cut_ge` at the sharp
boundary `3 * m - 3 = 6` (`m = 3`, three vertices, uniform multiplicity `3` between distinct
vertices). -/
private example :
    ∃ d : Fin 3 → Fin 3 → ℕ,
      (∀ v, d v v = 0) ∧
      (∀ u v, d u v + d v u = if u = v then 0 else 3) ∧
      (∀ v, (∑ w : Fin 3, (d v w : ℤ)) ≡ (1 : ℤ) [ZMOD 3]) := by
  refine exists_orientation_modEq_of_cut_ge (m := 3) le_rfl
    (fun u v ↦ if u = v then 0 else 3)
    (fun u v ↦ by by_cases h : u = v <;> simp [h, eq_comm])
    (fun v ↦ by simp) (fun _ ↦ 1) (by decide) ?_
  intro S hSne hScne
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have h2 : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hScne
  have hsum : S.card + Sᶜ.card = 3 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hcut : ∑ u ∈ S, ∑ v ∈ Sᶜ, (if u = v then 0 else 3) = 3 * (S.card * Sᶜ.card) := by
    calc ∑ u ∈ S, ∑ v ∈ Sᶜ, (if u = v then 0 else 3)
        = ∑ u ∈ S, ∑ v ∈ Sᶜ, 3 := by
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
          have hne : u ≠ v := fun heq ↦ (Finset.mem_compl.mp hv) (heq ▸ hu)
          simp [hne]
      _ = 3 * (S.card * Sᶜ.card) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          ring
  rw [hcut]
  have hcases : (S.card = 1 ∧ Sᶜ.card = 2) ∨ (S.card = 2 ∧ Sᶜ.card = 1) := by omega
  rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> rw [hc1, hc2]

end PaperLib.SimpleGraph.ModuloOrientation
