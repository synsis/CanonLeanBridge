import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability

/-!
# Erdős–Fajtlowicz–Staton (1991), Theorem 1

Bridge proving `SimpleGraph.theorem1` from
`FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` using Mantel's theorem
(`SimpleGraph.mantel_card_edgeFinset_le`) and the non-bipartite triangle-free edge bound
(`SimpleGraph.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three`) from
`PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability`.
-/

namespace DegreeSequencesTriangleFree

/-- A sequence of natural numbers is **compact** on a set `S` if consecutive terms at distance
`2` differ by `1` for all `k ∈ S`. -/
def IsCompactSequenceOn (d : ℕ → ℕ) (S : Set ℕ) : Prop :=
  ∀ k ∈ S, d (k + 2) = d k + 1

end DegreeSequencesTriangleFree

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/--
The maximum number of occurrences of any term of the degree sequence of `G`.
-/
noncomputable def degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI degs := degreeSequence G
  (List.max? (degs.map (fun d => degs.count d))).getD 0

/-- The degree sequence of `G` is **compact** if it satisfies
`IsCompactSequenceOn` for all valid indices `k` such that `k + 2 < Fintype.card α`. -/
def HasCompactdegreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  DegreeSequencesTriangleFree.IsCompactSequenceOn (fun k => (degreeSequence G).getD k 0) {k | k + 2 < Fintype.card α}

section ProofHelpers

private lemma list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

omit [DecidableEq α] in
private lemma degreeSequence_length (G : SimpleGraph α) [DecidableRel G.Adj] :
    (degreeSequence G).length = Fintype.card α := by
  simp [degreeSequence]

omit [DecidableEq α] in
private lemma degreeSequence_pairwise (G : SimpleGraph α) [DecidableRel G.Adj] :
    (degreeSequence G).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

omit [DecidableEq α] in
/-- Order the vertices of `G` so that `G.degree (e i) = (degreeSequence G).getD i 0`. -/
private lemma exists_vertex_equiv_degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ e : Fin (Fintype.card α) ≃ α,
      ∀ i : Fin (Fintype.card α), G.degree (e i) = (degreeSequence G).getD i.1 0 := by
  classical
  let L : List α := Finset.univ.toList.mergeSort (fun u v => decide (G.degree u ≤ G.degree v))
  have hpermL : L.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnodupL : L.Nodup := hpermL.nodup_iff.mpr (Finset.nodup_toList _)
  have hlenL : L.length = Fintype.card α := by
    rw [hpermL.length_eq, Finset.length_toList, Finset.card_univ]
  have hpairL : L.Pairwise (fun u v => G.degree u ≤ G.degree v) := by
    have hp := List.pairwise_mergeSort (le := fun u v => decide (G.degree u ≤ G.degree v))
      (l := Finset.univ.toList)
      (by
        intro a b c hab hbc
        exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by
        intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _)
    exact hp.imp (fun h => of_decide_eq_true h)
  have hmap_sorted : (L.map (fun v => G.degree v)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr hpairL
  have hmap_perm : (L.map (fun v => G.degree v)).Perm (degreeSequence G) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((L.map (fun v => G.degree v) : List ℕ) : Multiset ℕ) =
        Finset.univ.val.map (fun v => G.degree v) := by
      have hLcoe : (L : Multiset α) = Finset.univ.val := by
        rw [Multiset.coe_eq_coe.mpr hpermL]
        exact Finset.coe_toList _
      rw [← Multiset.map_coe, hLcoe]
    rw [h1, degreeSequence, Multiset.sort_eq]
  have hmap_eq : L.map (fun v => G.degree v) = degreeSequence G :=
    hmap_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      hmap_sorted (degreeSequence_pairwise G)
  let f : Fin (Fintype.card α) → α := fun i => L[i.1]'(by rw [hlenL]; exact i.2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hnodupL).mp hij
    exact Fin.ext this
  let e : Fin (Fintype.card α) ≃ α := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨e, fun i => ?_⟩
  rw [← hmap_eq, list_getD_eq_getElem (by rw [List.length_map, hlenL]; exact i.2)]
  simp [e, f]

omit [DecidableEq α] in
private lemma count_le_two_of_multiplicity_eq_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h₂ : degreeSequenceMultiplicity G = 2) (d : ℕ) :
    (degreeSequence G).count d ≤ 2 := by
  by_cases hd : d ∈ degreeSequence G
  · have hmem : (degreeSequence G).count d ∈
        (degreeSequence G).map (fun x => (degreeSequence G).count x) :=
      List.mem_map_of_mem hd
    have hne : (degreeSequence G).map (fun x => (degreeSequence G).count x) ≠ [] :=
      List.ne_nil_of_mem hmem
    cases hmax : ((degreeSequence G).map (fun x => (degreeSequence G).count x)).max? with
    | none => exact absurd (List.max?_eq_none_iff.mp hmax) hne
    | some m =>
      have hm : m = 2 := by
        unfold degreeSequenceMultiplicity at h₂
        simpa [hmax] using h₂
      have hle : (degreeSequence G).count d ≤ m :=
        (List.max?_eq_some_iff.mp hmax).2 _ hmem
      omega
  · rw [List.count_eq_zero.mpr hd]
    omega

omit [DecidableEq α] in
private lemma degreeSequence_step_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h₂ : degreeSequenceMultiplicity G = 2) {i : ℕ} (hi : i + 2 < Fintype.card α) :
    (degreeSequence G).getD i 0 + 1 ≤ (degreeSequence G).getD (i + 2) 0 := by
  set ds := degreeSequence G
  have hlen : ds.length = Fintype.card α := degreeSequence_length G
  have hpair : ds.Pairwise (· ≤ ·) := degreeSequence_pairwise G
  have hi0 : i < ds.length := by omega
  have hi1 : i + 1 < ds.length := by omega
  have hi2 : i + 2 < ds.length := by omega
  have h01 : ds[i] ≤ ds[i + 1] := List.pairwise_iff_getElem.mp hpair i (i + 1) hi0 hi1 (by omega)
  have h12 : ds[i + 1] ≤ ds[i + 2] := List.pairwise_iff_getElem.mp hpair (i + 1) (i + 2) hi1 hi2 (by omega)
  rw [list_getD_eq_getElem hi0, list_getD_eq_getElem hi2]
  by_contra hlt
  have heq : ds[i] = ds[i + 2] := by omega
  have heq1 : ds[i + 1] = ds[i] := by omega
  set d := ds[i]
  have h3 : 3 ≤ ds.count d := by
    have hsub : ({⟨i, hi0⟩, ⟨i + 1, hi1⟩, ⟨i + 2, hi2⟩} : Finset (Fin ds.length)) ⊆
        Finset.univ.filter (fun j : Fin ds.length => ds[j.1] = d) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact heq1
      · exact heq.symm
    have hcard3 : ({⟨i, hi0⟩, ⟨i + 1, hi1⟩, ⟨i + 2, hi2⟩} : Finset (Fin ds.length)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
    have hcount : ds.count d = (Finset.univ.filter (fun j : Fin ds.length => ds[j.1] = d)).card := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have hfin : (Finset.univ.filter (fun j : Fin ds.length => ds[j.1] = d)).card =
          ((List.finRange ds.length).filter (fun j => decide (ds[j.1] = d))).length := by
        rw [← Finset.length_toList]
        have hperm : (Finset.univ.filter (fun j : Fin ds.length => ds[j.1] = d)).toList.Perm
            ((List.finRange ds.length).filter (fun j => decide (ds[j.1] = d))) := by
          refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
            ((List.nodup_finRange _).filter _)).mpr ?_
          intro x
          simp
        exact hperm.length_eq
      rw [hfin]
      have hmap : (List.finRange ds.length).map (fun j : Fin ds.length => ds[j.1]) = ds :=
        List.map_getElem_finRange ds
      conv_lhs => rw [← hmap]
      rw [List.filter_map, List.length_map]
      rfl
    rw [hcount]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hle2 : ds.count d ≤ 2 := count_le_two_of_multiplicity_eq_two G h₂ d
  omega

omit [DecidableEq α] in
private lemma degreeSequence_step_two_mul (G : SimpleGraph α) [DecidableRel G.Adj]
    (h₂ : degreeSequenceMultiplicity G = 2) (i r : ℕ) (hir : i + 2 * r < Fintype.card α) :
    (degreeSequence G).getD i 0 + r ≤ (degreeSequence G).getD (i + 2 * r) 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := degreeSequence_step_two G h₂ (i := i + 2 * r) (by omega)
    have hrw : i + 2 * (r + 1) = (i + 2 * r) + 2 := by omega
    rw [hrw]
    omega

omit [DecidableEq α] in
/-- If a `2 * r` step achieves the minimum increment `r`, then every intermediate 2-step has increment `1`. -/
private lemma degreeSequence_eq_step_of_eq_mul (G : SimpleGraph α) [DecidableRel G.Adj]
    (h₂ : degreeSequenceMultiplicity G = 2) {i r t : ℕ}
    (hir : i + 2 * r < Fintype.card α) (ht : t < r)
    (heq : (degreeSequence G).getD (i + 2 * r) 0 = (degreeSequence G).getD i 0 + r) :
    (degreeSequence G).getD (i + 2 * t + 2) 0 = (degreeSequence G).getD (i + 2 * t) 0 + 1 := by
  have h1 := degreeSequence_step_two_mul G h₂ i t (by omega)
  have h2 := degreeSequence_step_two G h₂ (i := i + 2 * t) (by omega)
  have h3 := degreeSequence_step_two_mul G h₂ (i + 2 * t + 2) (r - 1 - t) (by omega)
  have hrw : i + 2 * t + 2 + 2 * (r - 1 - t) = i + 2 * r := by omega
  rw [hrw] at h3
  omega

omit [DecidableEq α] in
private lemma degreeSequence_mono (G : SimpleGraph α) [DecidableRel G.Adj]
    {i j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card α) :
    (degreeSequence G).getD i 0 ≤ (degreeSequence G).getD j 0 := by
  have hlen : (degreeSequence G).length = Fintype.card α := degreeSequence_length G
  rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega)]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (degreeSequence_pairwise G) i j (by omega) (by omega) hlt

omit [DecidableEq α] in
private lemma card_ge_two_of_conn_mult_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_conn : G.Connected) (h₂ : degreeSequenceMultiplicity G = 2) :
    2 ≤ Fintype.card α := by
  have hne : Nonempty α := h_conn.nonempty
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  by_contra hlt
  have h1 : Fintype.card α = 1 := by omega
  have hlen : (degreeSequence G).length = 1 := by rw [degreeSequence_length, h1]
  cases hds : degreeSequence G with
  | nil => simp [hds] at hlen
  | cons a l =>
    rw [hds] at hlen
    have hl : l = [] := by simpa using hlen
    subst hl
    unfold degreeSequenceMultiplicity at h₂
    simp [hds] at h₂

omit [DecidableEq α] in
private lemma degree_pos_of_conn_card_ge_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_conn : G.Connected) (hcard : 2 ≤ Fintype.card α) (v : α) :
    1 ≤ G.degree v := by
  have hne : ∃ w : α, w ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton α := ⟨fun x y => by rw [hall x, hall y]⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p⟩ := h_conn v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hmem⟩

/-- Partition degree-difference identity: for complementary `A` and `B`,
`∑_{v ∈ B} deg_G(v) + 2 |E(G[A])| = ∑_{v ∈ A} deg_G(v) + 2 |E(G[B])|`. -/
private lemma sum_degree_partition_identity (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    ∑ v ∈ B, G.degree v + 2 * (G.induce (A : Set α)).edgeFinset.card =
      ∑ v ∈ A, G.degree v + 2 * (G.induce (B : Set α)).edgeFinset.card := by
  classical
  have hsplit : ∀ v : α, G.degree v =
      (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ B).card := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj),
      ← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
  have hind : ∀ S : Finset α,
      ∑ v ∈ S, (G.neighborFinset v ∩ S).card = 2 * (G.induce (S : Set α)).edgeFinset.card := by
    intro S
    have hsum := (G.induce (S : Set α)).sum_degrees_eq_twice_card_edges
    rw [← hsum]
    rw [← Finset.sum_coe_sort S (fun v => (G.neighborFinset v ∩ S).card)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ => (w : α)) ?_ ?_ ?_
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw, w.2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwS⟩
      exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset _ _).mp hadj), rfl⟩
  have hcross : ∑ v ∈ B, (G.neighborFinset v ∩ A).card =
      ∑ v ∈ A, (G.neighborFinset v ∩ B).card := by
    have h1 : ∀ S T : Finset α, ∑ v ∈ S, (G.neighborFinset v ∩ T).card =
        ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0 := by
      intro S T
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [h1 B A, h1 A B, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  have hB : ∑ v ∈ B, G.degree v =
      ∑ v ∈ B, (G.neighborFinset v ∩ A).card + 2 * (G.induce (B : Set α)).edgeFinset.card := by
    conv_lhs => arg 2; ext v; rw [hsplit v]
    rw [Finset.sum_add_distrib, hind B]
  have hA : ∑ v ∈ A, G.degree v =
      2 * (G.induce (A : Set α)).edgeFinset.card + ∑ v ∈ A, (G.neighborFinset v ∩ B).card := by
    conv_lhs => arg 2; ext v; rw [hsplit v]
    rw [Finset.sum_add_distrib, hind A]
  omega

/-- Equality case of Mantel's theorem, powered by `PaperLib`'s
`SimpleGraph.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three`:
a triangle-free graph on `m` vertices with `m^2 / 4` edges is complete bipartite with parts of
sizes at most `(m + 1) / 2`. -/
private lemma complete_bipartite_of_mantel_eq {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (h_tri : H.CliqueFree 3)
    (h_edges : H.edgeFinset.card = Fintype.card β ^ 2 / 4) :
    ∃ c : β → Bool,
      (∀ x y, H.Adj x y ↔ c x ≠ c y) ∧
      (Finset.univ.filter fun x => c x = false).card ≤ (Fintype.card β + 1) / 2 ∧
      (Finset.univ.filter fun x => c x = true).card ≤ (Fintype.card β + 1) / 2 := by
  classical
  set m := Fintype.card β
  have hbip : H.IsBipartite := by
    by_contra hnb
    by_cases hm4 : 4 ≤ m
    · have hbd := SimpleGraph.card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three H hnb h_tri
      rw [h_edges] at hbd
      have hnat : 4 * (m ^ 2 / 4) ≥ m ^ 2 - 1 := by
        have hmod : m ^ 2 % 4 ≤ 1 := by
          have : m % 2 = 0 ∨ m % 2 = 1 := by omega
          rcases this with h | h
          · have : m = 2 * (m / 2) := by omega
            rw [this]; ring_nf; omega
          · have : m = 2 * (m / 2) + 1 := by omega
            rw [this]; ring_nf; omega
        omega
      have hreal : ((m ^ 2 / 4 : ℕ) : ℝ) > ((m : ℝ) - 1) ^ 2 / 4 + 1 := by
        have h1 : (4 : ℝ) * ((m ^ 2 / 4 : ℕ) : ℝ) ≥ (m : ℝ) ^ 2 - 1 := by
          have h1' : (m ^ 2 - 1 : ℕ) ≤ 4 * (m ^ 2 / 4) := hnat
          have h1'' : ((m ^ 2 - 1 : ℕ) : ℝ) ≤ ((4 * (m ^ 2 / 4) : ℕ) : ℝ) := by exact_mod_cast h1'
          have hm1 : 1 ≤ m ^ 2 := by nlinarith
          rw [Nat.cast_sub hm1] at h1''
          push_cast at h1''
          linarith
        have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        nlinarith
      linarith
    · -- m ≤ 3: every triangle-free graph on ≤ 3 vertices is bipartite
      apply hnb
      by_cases hm2 : m ≤ 2
      · let e : β ≃ Fin m := Fintype.equivFin β
        let emb : β ↪ Fin 2 := e.toEmbedding.trans (Fin.castLEEmb hm2)
        exact ⟨SimpleGraph.Coloring.mk emb (fun h => emb.injective.ne h.ne)⟩
      · have hm3 : m = 3 := by omega
        let e : β ≃ Fin 3 := Fintype.equivFinOfCardEq hm3
        let v0 := e.symm 0; let v1 := e.symm 1; let v2 := e.symm 2
        have h01 : v0 ≠ v1 := e.symm.injective.ne (by decide)
        have h02 : v0 ≠ v2 := e.symm.injective.ne (by decide)
        have h12 : v1 ≠ v2 := e.symm.injective.ne (by decide)
        have hnotall : ¬(H.Adj v0 v1 ∧ H.Adj v0 v2 ∧ H.Adj v1 v2) := by
          rintro ⟨a01, a02, a12⟩
          apply h_tri {v0, v1, v2}
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first
              | exact (hxy rfl).elim | exact a01 | exact a01.symm
              | exact a02 | exact a02.symm | exact a12 | exact a12.symm
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h12]
            · simp [h01, h02]
        have hex_nonedge : ∃ a b : β, a ≠ b ∧ ¬H.Adj a b := by
          by_cases a01 : H.Adj v0 v1
          · by_cases a02 : H.Adj v0 v2
            · exact ⟨v1, v2, h12, fun a12 => hnotall ⟨a01, a02, a12⟩⟩
            · exact ⟨v0, v2, h02, a02⟩
          · exact ⟨v0, v1, h01, a01⟩
        obtain ⟨a, b, hab, hnab⟩ := hex_nonedge
        refine ⟨SimpleGraph.Coloring.mk (fun x => if x = a ∨ x = b then (0 : Fin 2) else 1) ?_⟩
        intro x y hxy
        by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b
        · exfalso
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact H.ne_of_adj hxy rfl
          · exact hnab hxy
          · exact hnab hxy.symm
          · exact H.ne_of_adj hxy rfl
        · simp [hx, hy]
        · simp [hx, hy]
        · exfalso
          have hxy_eq : x = y := by
            have hcard : ({a, b, x} : Finset β).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Ne.symm (not_or.mp hx).2]
              · simp [hab, Ne.symm (not_or.mp hx).1]
            have huniv : ({a, b, x} : Finset β) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [hcard]; exact hm3.symm)
            have hy_mem : y ∈ ({a, b, x} : Finset β) := huniv ▸ Finset.mem_univ y
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact absurd (Or.inl rfl) hy
            · exact absurd (Or.inr rfl) hy
            · rfl
          exact H.ne_of_adj hxy hxy_eq
  obtain ⟨col⟩ := hbip
  let c : β → Bool := fun x => decide (col x = 1)
  have hcol_adj : ∀ x y, H.Adj x y → c x ≠ c y := by
    intro x y hxy
    have hne : col x ≠ col y := col.valid hxy
    have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by
      rcases (by omega : z.1 = 0 ∨ z.1 = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hfin2 (col x) with hx | hx <;> rcases hfin2 (col y) with hy | hy <;> simp [c, hx, hy] at hne ⊢
  let S0 := Finset.univ.filter fun x : β => c x = false
  let S1 := Finset.univ.filter fun x : β => c x = true
  have hS01 : S0.card + S1.card = m := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset β))
      (p := fun x => c x = false) (f := fun _ => (1 : ℕ))
    have hneg : (Finset.univ.filter fun x : β => ¬(c x = false)) = S1 := by
      ext x; simp [S1]
    rw [hneg] at h
    simpa [S0, S1, m] using h
  have hdeg0 : ∀ x ∈ S0, H.degree x ≤ S1.card := by
    intro x hx
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun y hy => ?_
    have hxy := (H.mem_neighborFinset x y).mp hy
    have hcx : c x = false := (Finset.mem_filter.mp hx).2
    have hne := hcol_adj x y hxy
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hcy : c y <;> simp_all
  have hdeg1 : ∀ x ∈ S1, H.degree x ≤ S0.card := by
    intro x hx
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun y hy => ?_
    have hxy := (H.mem_neighborFinset x y).mp hy
    have hcx : c x = true := (Finset.mem_filter.mp hx).2
    have hne := hcol_adj x y hxy
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hcy : c y <;> simp_all
  have hsum_split : ∑ x : β, H.degree x = ∑ x ∈ S0, H.degree x + ∑ x ∈ S1, H.degree x := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset β))
      (p := fun x => c x = false) (f := fun x => H.degree x)
    have hneg : (Finset.univ.filter fun x : β => ¬(c x = false)) = S1 := by
      ext x; simp [S1]
    rw [hneg] at h
    exact h.symm
  have hsum0_le : ∑ x ∈ S0, H.degree x ≤ S0.card * S1.card := by
    calc ∑ x ∈ S0, H.degree x ≤ ∑ _x ∈ S0, S1.card := Finset.sum_le_sum hdeg0
      _ = S0.card * S1.card := by simp
  have hsum1_le : ∑ x ∈ S1, H.degree x ≤ S1.card * S0.card := by
    calc ∑ x ∈ S1, H.degree x ≤ ∑ _x ∈ S1, S0.card := Finset.sum_le_sum hdeg1
      _ = S1.card * S0.card := by simp
  have hmul_le : S0.card * S1.card ≤ m ^ 2 / 4 := by
    have h4 : 4 * (S0.card * S1.card) ≤ m ^ 2 := by
      have hS01z : (S0.card : ℤ) + S1.card = m := by exact_mod_cast hS01
      have : 4 * ((S0.card : ℤ) * S1.card) ≤ (m : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((S0.card : ℤ) - S1.card)]
      exact_mod_cast this
    omega
  have h2E := H.sum_degrees_eq_twice_card_edges
  rw [h_edges, hsum_split] at h2E
  have hprod_eq : S0.card * S1.card = m ^ 2 / 4 := by
    have hcomm : S1.card * S0.card = S0.card * S1.card := mul_comm _ _
    omega
  have hsum0_eq : ∑ x ∈ S0, H.degree x = S0.card * S1.card := by
    have hcomm : S1.card * S0.card = S0.card * S1.card := mul_comm _ _
    omega
  have hdeg0_eq : ∀ x ∈ S0, H.degree x = S1.card := by
    intro x hx
    by_contra hne
    have hlt : H.degree x < S1.card := Nat.lt_of_le_of_ne (hdeg0 x hx) hne
    have hstrict : ∑ y ∈ S0, H.degree y < ∑ _y ∈ S0, S1.card :=
      Finset.sum_lt_sum hdeg0 ⟨x, hx, hlt⟩
    simp at hstrict
    omega
  have hmod : m ^ 2 - 1 ≤ 4 * (m ^ 2 / 4) := by
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h | h
    · have : m = 2 * (m / 2) := by omega
      rw [this]; ring_nf; omega
    · have : m = 2 * (m / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  have h4eq : m ^ 2 - 1 ≤ 4 * (S0.card * S1.card) := by omega
  have hdiff_sq : ((S0.card : ℤ) - (S1.card : ℤ)) ^ 2 ≤ 1 := by
    have hS01z : (S0.card : ℤ) + S1.card = m := by exact_mod_cast hS01
    have h4z : (m : ℤ) ^ 2 - 1 ≤ 4 * ((S0.card : ℤ) * S1.card) := by
      by_cases hm0 : m = 0
      · simp [hm0]
        omega
      · have hm1 : 1 ≤ m := by omega
        have hm1sq : 1 ≤ m ^ 2 := by nlinarith
        have hcast : ((m ^ 2 - 1 : ℕ) : ℤ) ≤ ((4 * (S0.card * S1.card) : ℕ) : ℤ) := by
          exact_mod_cast h4eq
        rw [Nat.cast_sub hm1sq] at hcast
        push_cast at hcast
        linarith
    nlinarith
  have hbal0 : S0.card ≤ (m + 1) / 2 := by
    have hle1 : (S0.card : ℤ) - (S1.card : ℤ) ≤ 1 := by nlinarith
    omega
  have hbal1 : S1.card ≤ (m + 1) / 2 := by
    have hle1 : (S1.card : ℤ) - (S0.card : ℤ) ≤ 1 := by nlinarith
    omega
  refine ⟨c, ?_, hbal0, hbal1⟩
  intro x y
  constructor
  · exact hcol_adj x y
  · intro hne
    have hfull : ∀ u ∈ S0, ∀ v ∈ S1, H.Adj u v := by
      intro u hu v hv
      have hsub : H.neighborFinset u ⊆ S1 := fun w hw => by
        have huw := (H.mem_neighborFinset u w).mp hw
        have hcu : c u = false := (Finset.mem_filter.mp hu).2
        have hne' := hcol_adj u w huw
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hcw : c w <;> simp_all
      have heq_set : H.neighborFinset u = S1 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, hdeg0_eq u hu])
      exact (H.mem_neighborFinset u v).mp (heq_set ▸ hv)
    cases hcx : c x <;> cases hcy : c y
    · exact absurd (by simp [hcx, hcy]) hne
    · exact hfull x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩)
        y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩)
    · exact (hfull y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩)
        x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩)).symm
    · exact absurd (by simp [hcx, hcy]) hne

end ProofHelpers

/-- **Theorem 1.** If a triangle-free graph has `f = 2`,
then it is bipartite, has minimum degree `1`, and
its degree sequence is compact. -/
theorem theorem1 (G : SimpleGraph α) (h_conn: G.Connected) [DecidableRel G.Adj]
    (h₁ : G.CliqueFree 3) (h₂ : degreeSequenceMultiplicity G = 2) :
    G.IsBipartite ∧ G.minDegree = 1 ∧ HasCompactdegreeSequence G := by
  classical
  set p := Fintype.card α
  have hp2 : 2 ≤ p := card_ge_two_of_conn_mult_two G h_conn h₂
  obtain ⟨e, he⟩ := exists_vertex_equiv_degreeSequence G
  let d : ℕ → ℕ := fun i => (degreeSequence G).getD i 0
  have hd_pos : ∀ i, i < p → 1 ≤ d i := fun i hi => by
    have hdeg := he ⟨i, hi⟩
    have hpos := degree_pos_of_conn_card_ge_two G h_conn hp2 (e ⟨i, hi⟩)
    dsimp only [d]
    simpa [hdeg] using hpos
  set a := p / 2
  set b := p - a
  let A_idx : Finset (Fin p) := Finset.univ.filter fun i => i.1 < a
  let B_idx : Finset (Fin p) := Finset.univ.filter fun i => a ≤ i.1
  let A : Finset α := A_idx.image e
  let B : Finset α := B_idx.image e
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_image.mp hvA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨j, hj, hij⟩
    have := e.injective hij
    subst this
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega
  have hunion_AB : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h : (e.symm v).1 < a
    · exact Or.inl (Finset.mem_image.mpr ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, e.apply_symm_apply v⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, e.apply_symm_apply v⟩)
  have hcardA : A.card = a := by
    rw [Finset.card_image_of_injective _ e.injective]
    have hbij : A_idx.card = (Finset.range a).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ h; exact Fin.ext h
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcardB : B.card = b := by
    have := Finset.card_union_of_disjoint hdisj_AB
    rw [hunion_AB, Finset.card_univ, hcardA] at this
    omega
  have hsumA : ∑ v ∈ A, G.degree v = ∑ i ∈ Finset.range a, d i := by
    rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
    · intro i _; exact he i
  have hsumB : ∑ v ∈ B, G.degree v = ∑ i ∈ Finset.Ico a p, d i := by
    rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
    · intro i _ j _ h; exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hka, hkp⟩
      exact ⟨⟨k, hkp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
    · intro i _; exact he i
  have hid := sum_degree_partition_identity G A B hdisj_AB hunion_AB
  rw [hsumA, hsumB] at hid
  -- Mantel bound on G[B] via PaperLib
  have htriB : (G.induce (B : Set α)).CliqueFree 3 := by
    intro s hs
    apply h₁ (s.image Subtype.val)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
      exact hs.1 hx' hy' (fun h => hxy (congrArg Subtype.val h))
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]
  have hmantelB : (G.induce (B : Set α)).edgeFinset.card ≤ b ^ 2 / 4 := by
    have hm := SimpleGraph.mantel_card_edgeFinset_le (G.induce (B : Set α)) htriB
    simpa [Fintype.card_coe, hcardB] using hm
  -- Main mod-4 case analysis
  have hcore : p % 4 ≠ 1 ∧
      (G.induce (A : Set α)).edgeFinset.card = 0 ∧
      (G.induce (B : Set α)).edgeFinset.card = b ^ 2 / 4 ∧
      HasCompactdegreeSequence G := by
    set n := p / 4
    have hmod : p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 := by omega
    rcases hmod with hp | hp | hp | hp
    · -- Case p = 4n (n ≥ 1)
      have ha : a = 2 * n := by omega
      have hb : b = 2 * n := by omega
      have hb2 : b ^ 2 / 4 = n ^ 2 := by
        rw [hb, show (2 * n) ^ 2 = 4 * n ^ 2 by ring, Nat.mul_div_right _ (by omega)]
      have hreidx : ∑ i ∈ Finset.Ico a p, d i = ∑ i ∈ Finset.range (2 * n), d (i + 2 * n) := by
        rw [ha, hp]
        refine Finset.sum_bij (fun i _ => i - 2 * n) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
        · intro i hi j hj h; simp only [Finset.mem_Ico] at hi hj; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 2 * n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi; congr 1; omega
      have hpt : ∀ i ∈ Finset.range (2 * n), d i + n ≤ d (i + 2 * n) := fun i hi => by
        have hi' := Finset.mem_range.mp hi
        exact degreeSequence_step_two_mul G h₂ i n (by omega)
      have hsum_lo : ∑ i ∈ Finset.range (2 * n), d i + 2 * n ^ 2 ≤
          ∑ i ∈ Finset.range (2 * n), d (i + 2 * n) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n), n = 2 * n ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        rw [← hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      rw [hreidx, ha] at hid
      have hEA : (G.induce (A : Set α)).edgeFinset.card = 0 := by omega
      have hEB : (G.induce (B : Set α)).edgeFinset.card = b ^ 2 / 4 := by omega
      have hsum_eq : ∑ i ∈ Finset.range (2 * n), d (i + 2 * n) =
          ∑ i ∈ Finset.range (2 * n), (d i + n) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n), n = 2 * n ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        rw [Finset.sum_add_distrib, hconst]; omega
      have hpt_eq : ∀ i ∈ Finset.range (2 * n), d (i + 2 * n) = d i + n := by
        intro i hi
        by_contra hne
        have hlt : d i + n < d (i + 2 * n) := Nat.lt_of_le_of_ne (hpt i hi) (Ne.symm hne)
        have := Finset.sum_lt_sum hpt ⟨i, hi, hlt⟩
        omega
      refine ⟨by omega, hEA, hEB, fun k hk => ?_⟩
      change k + 2 < p at hk
      by_cases hk2n : k < 2 * n
      · have hstep := degreeSequence_eq_step_of_eq_mul G h₂ (i := k) (r := n) (t := 0)
          (by omega) (by omega) (hpt_eq k (Finset.mem_range.mpr hk2n))
        simpa using hstep
      · set i := k + 2 - 2 * n
        have hi2n : i < 2 * n := by omega
        have hstep := degreeSequence_eq_step_of_eq_mul G h₂ (i := i) (r := n) (t := n - 1)
          (by omega) (by omega) (hpt_eq i (Finset.mem_range.mpr hi2n))
        have heq1 : i + 2 * (n - 1) = k := by omega
        have heq2 : i + 2 * (n - 1) + 2 = k + 2 := by omega
        simpa [heq1, heq2] using hstep
    · -- Case p = 4n + 1: impossible
      exfalso
      have ha : a = 2 * n := by omega
      have hb : b = 2 * n + 1 := by omega
      have hb2 : b ^ 2 / 4 = n ^ 2 + n := by
        rw [hb, show (2 * n + 1) ^ 2 = 4 * (n ^ 2 + n) + 1 by ring]
        omega
      have hsplitB : ∑ i ∈ Finset.Ico a p, d i =
          (∑ i ∈ Finset.range (2 * n), d (i + 2 * n)) + d (4 * n) := by
        have hIco : Finset.Ico a p = insert (4 * n) (Finset.Ico (2 * n) (4 * n)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), add_comm]
        congr 1
        refine Finset.sum_bij (fun i _ => i - 2 * n) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
        · intro i hi j hj h; simp only [Finset.mem_Ico] at hi hj; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 2 * n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi; congr 1; omega
      have hpt : ∀ i ∈ Finset.range (2 * n), d i + n ≤ d (i + 2 * n) := fun i hi => by
        have hi' := Finset.mem_range.mp hi
        exact degreeSequence_step_two_mul G h₂ i n (by omega)
      have hsum_lo : ∑ i ∈ Finset.range (2 * n), d i + 2 * n ^ 2 ≤
          ∑ i ∈ Finset.range (2 * n), d (i + 2 * n) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n), n = 2 * n ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        rw [← hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      have hlast : 2 * n + 1 ≤ d (4 * n) := by
        have h0 := hd_pos 0 (by omega)
        have hstep := degreeSequence_step_two_mul G h₂ 0 (2 * n) (by omega)
        have hrw : 0 + 2 * (2 * n) = 4 * n := by omega
        rw [hrw] at hstep
        dsimp [d] at h0 ⊢
        omega
      rw [hsplitB, ha] at hid
      omega
    · -- Case p = 4n + 2 (n ≥ 0)
      have ha : a = 2 * n + 1 := by omega
      have hb : b = 2 * n + 1 := by omega
      have hb2 : b ^ 2 / 4 = n ^ 2 + n := by
        rw [hb, show (2 * n + 1) ^ 2 = 4 * (n ^ 2 + n) + 1 by ring]
        omega
      have hsplitA : ∑ i ∈ Finset.range a, d i =
          (∑ i ∈ Finset.range (2 * n), d i) + d (2 * n) := by
        rw [ha, Finset.sum_range_succ]
      have hsplitB : ∑ i ∈ Finset.Ico a p, d i =
          d (2 * n + 1) + ∑ i ∈ Finset.range (2 * n), d (i + (2 * n + 2)) := by
        have hIco : Finset.Ico a p = insert (2 * n + 1) (Finset.Ico (2 * n + 2) (4 * n + 2)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun i _ => i - (2 * n + 2)) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
        · intro i hi j hj h; simp only [Finset.mem_Ico] at hi hj; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + (2 * n + 2), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi; congr 1; omega
      have hmid : d (2 * n) ≤ d (2 * n + 1) := degreeSequence_mono G (by omega) (by omega)
      have hpt : ∀ i ∈ Finset.range (2 * n), d i + (n + 1) ≤ d (i + (2 * n + 2)) := fun i hi => by
        have hi' := Finset.mem_range.mp hi
        have hstep := degreeSequence_step_two_mul G h₂ i (n + 1) (by omega)
        have hrw : i + 2 * (n + 1) = i + (2 * n + 2) := by omega
        rw [hrw] at hstep; exact hstep
      have hsum_lo : ∑ i ∈ Finset.range (2 * n), d i + (2 * n ^ 2 + 2 * n) ≤
          ∑ i ∈ Finset.range (2 * n), d (i + (2 * n + 2)) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n), (n + 1) = 2 * n ^ 2 + 2 * n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        rw [← hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      rw [hsplitA, hsplitB] at hid
      have hEA : (G.induce (A : Set α)).edgeFinset.card = 0 := by omega
      have hEB : (G.induce (B : Set α)).edgeFinset.card = b ^ 2 / 4 := by omega
      have hsum_eq : ∑ i ∈ Finset.range (2 * n), d (i + (2 * n + 2)) =
          ∑ i ∈ Finset.range (2 * n), (d i + (n + 1)) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n), (n + 1) = 2 * n ^ 2 + 2 * n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        rw [Finset.sum_add_distrib, hconst]; omega
      have hpt_eq : ∀ i ∈ Finset.range (2 * n), d (i + (2 * n + 2)) = d i + (n + 1) := by
        intro i hi
        by_contra hne
        have hlt : d i + (n + 1) < d (i + (2 * n + 2)) := Nat.lt_of_le_of_ne (hpt i hi) (Ne.symm hne)
        have := Finset.sum_lt_sum hpt ⟨i, hi, hlt⟩
        omega
      refine ⟨by omega, hEA, hEB, fun k hk => ?_⟩
      change k + 2 < p at hk
      by_cases hk2n : k < 2 * n
      · have hstep := degreeSequence_eq_step_of_eq_mul G h₂ (i := k) (r := n + 1) (t := 0)
          (by omega) (by omega) (by
            have hrw : k + 2 * (n + 1) = k + (2 * n + 2) := by omega
            rw [hrw]; exact hpt_eq k (Finset.mem_range.mpr hk2n))
        simpa using hstep
      · set i := k - 2 * n
        have hi2n : i < 2 * n := by omega
        have hstep := degreeSequence_eq_step_of_eq_mul G h₂ (i := i) (r := n + 1) (t := n)
          (by omega) (by omega) (by
            have hrw : i + 2 * (n + 1) = i + (2 * n + 2) := by omega
            rw [hrw]; exact hpt_eq i (Finset.mem_range.mpr hi2n))
        have heq1 : i + 2 * n = k := by omega
        have heq2 : i + 2 * n + 2 = k + 2 := by omega
        simpa [heq1, heq2] using hstep
    · -- Case p = 4n + 3 (n ≥ 0)
      have ha : a = 2 * n + 1 := by omega
      have hb : b = 2 * n + 2 := by omega
      have hb2 : b ^ 2 / 4 = (n + 1) ^ 2 := by
        rw [hb, show (2 * n + 2) ^ 2 = 4 * (n + 1) ^ 2 by ring, Nat.mul_div_right _ (by omega)]
      have hsplitB : ∑ i ∈ Finset.Ico a p, d i =
          d (2 * n + 1) + ∑ i ∈ Finset.range (2 * n + 1), d (i + (2 * n + 2)) := by
        have hIco : Finset.Ico a p = insert (2 * n + 1) (Finset.Ico (2 * n + 2) (4 * n + 3)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun i _ => i - (2 * n + 2)) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
        · intro i hi j hj h; simp only [Finset.mem_Ico] at hi hj; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + (2 * n + 2), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi; congr 1; omega
      have hmid : n + 1 ≤ d (2 * n + 1) := by
        have h1pos := hd_pos 1 (by omega)
        have hstep := degreeSequence_step_two_mul G h₂ 1 n (by omega)
        have hrw : 1 + 2 * n = 2 * n + 1 := by omega
        rw [hrw] at hstep
        dsimp [d] at h1pos ⊢; omega
      have hpt : ∀ i ∈ Finset.range (2 * n + 1), d i + (n + 1) ≤ d (i + (2 * n + 2)) := fun i hi => by
        have hi' := Finset.mem_range.mp hi
        have hstep := degreeSequence_step_two_mul G h₂ i (n + 1) (by omega)
        have hrw : i + 2 * (n + 1) = i + (2 * n + 2) := by omega
        rw [hrw] at hstep; exact hstep
      have hsum_lo : ∑ i ∈ Finset.range (2 * n + 1), d i + (2 * n + 1) * (n + 1) ≤
          ∑ i ∈ Finset.range (2 * n + 1), d (i + (2 * n + 2)) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n + 1), (n + 1) = (2 * n + 1) * (n + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [← hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      have harith : (n + 1) + (2 * n + 1) * (n + 1) = 2 * (n + 1) ^ 2 := by ring
      rw [hsplitB, ha] at hid
      have hEA : (G.induce (A : Set α)).edgeFinset.card = 0 := by omega
      have hEB : (G.induce (B : Set α)).edgeFinset.card = b ^ 2 / 4 := by omega
      have hsum_eq : ∑ i ∈ Finset.range (2 * n + 1), d (i + (2 * n + 2)) =
          ∑ i ∈ Finset.range (2 * n + 1), (d i + (n + 1)) := by
        have hconst : ∑ _i ∈ Finset.range (2 * n + 1), (n + 1) = (2 * n + 1) * (n + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [Finset.sum_add_distrib, hconst]; omega
      have hpt_eq : ∀ i ∈ Finset.range (2 * n + 1), d (i + (2 * n + 2)) = d i + (n + 1) := by
        intro i hi
        by_contra hne
        have hlt : d i + (n + 1) < d (i + (2 * n + 2)) := Nat.lt_of_le_of_ne (hpt i hi) (Ne.symm hne)
        have := Finset.sum_lt_sum hpt ⟨i, hi, hlt⟩
        omega
      refine ⟨by omega, hEA, hEB, fun k hk => ?_⟩
      change k + 2 < p at hk
      by_cases hk2n : k < 2 * n + 1
      · have hstep := degreeSequence_eq_step_of_eq_mul G h₂ (i := k) (r := n + 1) (t := 0)
          (by omega) (by omega) (by
            have hrw : k + 2 * (n + 1) = k + (2 * n + 2) := by omega
            rw [hrw]; exact hpt_eq k (Finset.mem_range.mpr hk2n))
        simpa using hstep
      · set i := k - 2 * n
        have hi2n : i < 2 * n + 1 := by omega
        have hstep := degreeSequence_eq_step_of_eq_mul G h₂ (i := i) (r := n + 1) (t := n)
          (by omega) (by omega) (by
            have hrw : i + 2 * (n + 1) = i + (2 * n + 2) := by omega
            rw [hrw]; exact hpt_eq i (Finset.mem_range.mpr hi2n))
        have heq1 : i + 2 * n = k := by omega
        have heq2 : i + 2 * n + 2 = k + 2 := by omega
        simpa [heq1, heq2] using hstep
  rcases hcore with ⟨hp_mod4, hEA, hEB, hcompact⟩
  -- A is independent
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v := by
    intro u hu v hv huv
    have hmem : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (G.induce (A : Set α)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact huv
    have hpos : 0 < (G.induce (A : Set α)).edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  -- G[B] is complete bipartite with balanced parts
  have hEB' : (G.induce (B : Set α)).edgeFinset.card = Fintype.card (B : Set α) ^ 2 / 4 := by
    simpa [Fintype.card_coe, hcardB] using hEB
  obtain ⟨cB, hcB_iff, hcB0, hcB1⟩ := complete_bipartite_of_mantel_eq (G.induce (B : Set α)) htriB hEB'
  have hcB0' : (Finset.univ.filter fun x : (B : Set α) => cB x = false).card ≤ (b + 1) / 2 := by
    simpa [Fintype.card_coe, hcardB] using hcB0
  have hcB1' : (Finset.univ.filter fun x : (B : Set α) => cB x = true).card ≤ (b + 1) / 2 := by
    simpa [Fintype.card_coe, hcardB] using hcB1
  -- No vertex in A has neighbors in both parts of B
  have hA_one_side : ∀ u ∈ A,
      ¬((∃ x : (B : Set α), cB x = false ∧ G.Adj u x.1) ∧
        (∃ y : (B : Set α), cB y = true ∧ G.Adj u y.1)) := by
    rintro u hu ⟨⟨x, hcx, hux⟩, ⟨y, hcy, huy⟩⟩
    have hxy : G.Adj x.1 y.1 := (hcB_iff x y).mpr (by rw [hcx, hcy]; decide)
    apply h₁ {u, x.1, y.1}
    refine ⟨?_, ?_⟩
    · intro r hr s hs hrs
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hr hs
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
      all_goals first
        | exact (hrs rfl).elim | exact hux | exact hux.symm
        | exact huy | exact huy.symm | exact hxy | exact hxy.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy.ne]
      · simp [hux.ne, huy.ne]
  -- Extend coloring to all of G
  let col : α → Fin 2 := fun v =>
    if hv : v ∈ B then
      if cB ⟨v, hv⟩ then 1 else 0
    else
      if ∃ x : (B : Set α), cB x = false ∧ G.Adj v x.1 then 1 else 0
  have hbipG : G.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv
    have huAB : u ∈ A ∨ u ∈ B := by
      have := Finset.mem_union.mp (hunion_AB ▸ Finset.mem_univ u); exact this
    have hvAB : v ∈ A ∨ v ∈ B := by
      have := Finset.mem_union.mp (hunion_AB ▸ Finset.mem_univ v); exact this
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
    · have hne : cB ⟨u, huB⟩ ≠ cB ⟨v, hvB⟩ := (hcB_iff ⟨u, huB⟩ ⟨v, hvB⟩).mp huv
      simp only [col, huB, hvB, ↓reduceDIte]
      cases h1 : cB ⟨u, huB⟩ <;> cases h2 : cB ⟨v, hvB⟩ <;> simp_all
    · have hvA : v ∈ A := hvAB.resolve_right hvB
      dsimp only [col]
      rw [dite_eq_left huB, dite_eq_right hvB]
      cases hcu : cB ⟨u, huB⟩
      · have hex : ∃ x : (B : Set α), cB x = false ∧ G.Adj v x.1 := ⟨⟨u, huB⟩, hcu, huv.symm⟩
        rw [ite_eq_right (by decide), ite_eq_left hex]; decide
      · have hnex : ¬∃ x : (B : Set α), cB x = false ∧ G.Adj v x.1 := fun hex =>
          hA_one_side v hvA ⟨hex, ⟨⟨u, huB⟩, hcu, huv.symm⟩⟩
        rw [ite_eq_left rfl, ite_eq_right hnex]; decide
    · have huA : u ∈ A := huAB.resolve_right huB
      dsimp only [col]
      rw [dite_eq_right huB, dite_eq_left hvB]
      cases hcv : cB ⟨v, hvB⟩
      · have hex : ∃ x : (B : Set α), cB x = false ∧ G.Adj u x.1 := ⟨⟨v, hvB⟩, hcv, huv⟩
        rw [ite_eq_left hex, ite_eq_right (by decide)]; decide
      · have hnex : ¬∃ x : (B : Set α), cB x = false ∧ G.Adj u x.1 := fun hex =>
          hA_one_side u huA ⟨hex, ⟨⟨v, hvB⟩, hcv, huv⟩⟩
        rw [ite_eq_right hnex, ite_eq_left rfl]; decide
    · exact absurd huv (hA_indep u (huAB.resolve_right huB) v (hvAB.resolve_right hvB))
  -- Every vertex in A has degree ≤ (b + 1) / 2
  have hdegA_le : ∀ u ∈ A, G.degree u ≤ (b + 1) / 2 := by
    intro u hu
    rw [← G.card_neighborFinset_eq_degree]
    by_cases hex : ∃ x : (B : Set α), cB x = false ∧ G.Adj u x.1
    · have hsub : G.neighborFinset u ⊆
          (Finset.univ.filter fun x : (B : Set α) => cB x = false).image Subtype.val := by
        intro w hw
        have huw := (G.mem_neighborFinset u w).mp hw
        have hwB : w ∈ B := by
          rcases Finset.mem_union.mp (hunion_AB ▸ Finset.mem_univ w) with hwA | hwB
          · exact absurd huw (hA_indep u hu w hwA)
          · exact hwB
        have hcw : cB ⟨w, hwB⟩ = false := by
          cases h : cB ⟨w, hwB⟩
          · rfl
          · exact absurd ⟨hex, ⟨⟨w, hwB⟩, h, huw⟩⟩ (hA_one_side u hu)
        exact Finset.mem_image.mpr ⟨⟨w, hwB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, rfl⟩
      calc (G.neighborFinset u).card
          ≤ ((Finset.univ.filter fun x : (B : Set α) => cB x = false).image Subtype.val).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun x : (B : Set α) => cB x = false).card := Finset.card_image_le
        _ ≤ (b + 1) / 2 := hcB0'
    · have hsub : G.neighborFinset u ⊆
          (Finset.univ.filter fun x : (B : Set α) => cB x = true).image Subtype.val := by
        intro w hw
        have huw := (G.mem_neighborFinset u w).mp hw
        have hwB : w ∈ B := by
          rcases Finset.mem_union.mp (hunion_AB ▸ Finset.mem_univ w) with hwA | hwB
          · exact absurd huw (hA_indep u hu w hwA)
          · exact hwB
        have hcw : cB ⟨w, hwB⟩ = true := by
          cases h : cB ⟨w, hwB⟩
          · exact absurd ⟨⟨w, hwB⟩, h, huw⟩ hex
          · rfl
        exact Finset.mem_image.mpr ⟨⟨w, hwB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, rfl⟩
      calc (G.neighborFinset u).card
          ≤ ((Finset.univ.filter fun x : (B : Set α) => cB x = true).image Subtype.val).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun x : (B : Set α) => cB x = true).card := Finset.card_image_le
        _ ≤ (b + 1) / 2 := hcB1'
  -- Deduce G.minDegree = 1
  have hmin1 : G.minDegree = 1 := by
    have hne : Nonempty α := h_conn.nonempty
    obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
    have hge1 : 1 ≤ G.minDegree := by
      rw [hvmin]; exact degree_pos_of_conn_card_ge_two G h_conn hp2 vmin
    have hd0_ge : G.minDegree ≤ d 0 := by
      have h0 : G.degree (e ⟨0, by omega⟩) = d 0 := he ⟨0, by omega⟩
      have hle := G.minDegree_le_degree (e ⟨0, by omega⟩)
      omega
    have ha1_pos : 1 ≤ a := by omega
    have ha1_lt : a - 1 < a := by omega
    have ha1_mem : e ⟨a - 1, by omega⟩ ∈ A :=
      Finset.mem_image.mpr ⟨⟨a - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1_lt⟩, rfl⟩
    have hda_le : d (a - 1) ≤ (b + 1) / 2 := by
      have hdeg := hdegA_le _ ha1_mem
      have he_a := he ⟨a - 1, by omega⟩
      dsimp only [d]
      simpa [he_a] using hdeg
    have hd0_le1 : d 0 ≤ 1 := by
      by_cases ha_even : Even a
      · rcases ha_even with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by omega
        have hstep := degreeSequence_step_two_mul G h₂ 1 (k - 1) (by omega)
        have h01 := degreeSequence_mono G (i := 0) (j := 1) (by omega) (by omega)
        have hrw : 1 + 2 * (k - 1) = a - 1 := by omega
        rw [hrw] at hstep
        -- Since p % 4 ≠ 1 and a = p / 2 = 2k, we must have p = 4k, hence b = 2k and (b + 1) / 2 = k
        have hbk : (b + 1) / 2 ≤ k := by omega
        dsimp only [d] at hda_le ⊢
        omega
      · have hodd : a % 2 = 1 := by
          rw [Nat.even_iff] at ha_even; omega
        set k := a / 2
        have hstep := degreeSequence_step_two_mul G h₂ 0 k (by omega)
        have hrw : 0 + 2 * k = a - 1 := by omega
        rw [hrw] at hstep
        have hbk : (b + 1) / 2 ≤ k + 1 := by omega
        dsimp only [d] at hda_le ⊢
        omega
    omega
  exact ⟨hbipG, hmin1, hcompact⟩

end SimpleGraph

#print axioms SimpleGraph.theorem1
