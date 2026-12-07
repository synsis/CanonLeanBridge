import Mathlib

namespace SimpleGraph

section VerbatimDefs

section Domination
variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end Domination

section Temperature
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def temp_v (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℝ :=
  let n := Fintype.card α
  let deg := G.degree v
  if n = deg then 0 else (deg : ℝ) / ((n : ℝ) - (deg : ℝ))

noncomputable def MaxTemp (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℝ :=
  let temps := Finset.univ.image (temp_v G)
  temps.max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

end Temperature

section SpanningTree
variable {α : Type*} [Fintype α] [DecidableEq α]

open Finset List

noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

end SpanningTree

end VerbatimDefs

end SimpleGraph

universe u

namespace WrittenOnTheWallII.GraphConjecture3

open SimpleGraph

variable {α : Type u} [Fintype α] [DecidableEq α]

private lemma indepDominationNumber_le_card_sub_degree
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    G.indepDominationNumber ≤ Fintype.card α - G.degree v := by
  classical
  let S : Finset (Finset α) :=
    Finset.univ.powerset.filter (fun D => v ∈ D ∧ G.IsIndepSet (D : Set α))
  have hv_mem : ({v} : Finset α) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton, true_and]
    intro x hx y hy hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hne (hx.trans hy.symm)).elim
  obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image S Finset.card ⟨{v}, hv_mem⟩
  have hDv : v ∈ D := (Finset.mem_filter.mp hD_mem).2.1
  have hD_indep : G.IsIndepSet (D : Set α) := (Finset.mem_filter.mp hD_mem).2.2
  have hD_dom : G.IsDominating (D : Set α) := by
    intro w
    by_cases hw : w ∈ D
    · exact Or.inl hw
    · right
      by_contra hno
      push Not at hno
      have hins_indep : G.IsIndepSet ((insert w D : Finset α) : Set α) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact hno y hy
        · exact fun hadj => hno x hx hadj.symm
        · exact hD_indep hx hy hxy
      have hins_mem : insert w D ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        exact ⟨Finset.mem_insert_of_mem hDv, hins_indep⟩
      have hle := hD_max (insert w D) hins_mem
      rw [Finset.card_insert_of_notMem hw] at hle
      omega
  have hi_le : G.indepDominationNumber ≤ D.card :=
    Nat.sInf_le ⟨D, ⟨hD_indep, hD_dom, rfl⟩⟩
  have hdisj : Disjoint D (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro u hu hnu
    rw [mem_neighborFinset] at hnu
    exact hD_indep hDv hu (G.ne_of_adj hnu) hnu
  have hcard_le : D.card + (G.neighborFinset v).card ≤ Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  rw [card_neighborFinset_eq_degree] at hcard_le
  omega

private def starSubgraph (G : SimpleGraph α) (v : α) : Subgraph G where
  verts := {u | u = v ∨ G.Adj v u}
  Adj x y := (x = v ∧ G.Adj v y) ∨ (y = v ∧ G.Adj v x)
  adj_sub := by
    rintro x y (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h
    · exact h.symm
  edge_vert := by
    rintro x y (⟨rfl, _⟩ | ⟨rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  symm := ⟨fun _ _ h => by rcases h with h | h; exact Or.inr h; exact Or.inl h⟩

omit [Fintype α] [DecidableEq α] in
private lemma starSubgraph_isTree (G : SimpleGraph α) (v : α) :
    (starSubgraph G v).coe.IsTree := by
  have : Nonempty (starSubgraph G v).verts := ⟨⟨v, Or.inl rfl⟩⟩
  have hconn : (starSubgraph G v).coe.Connected := by
    refine Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    have to_v : ∀ (u : α) (hu : u ∈ (starSubgraph G v).verts),
        (starSubgraph G v).coe.Reachable ⟨u, hu⟩ ⟨v, Or.inl rfl⟩ := by
      intro u hu
      rcases hu with rfl | hadj
      · exact Reachable.refl _
      · exact Adj.reachable (Or.inr ⟨rfl, hadj⟩)
    exact (to_v x hx).trans (to_v y hy).symm
  have hacyc : (starSubgraph G v).coe.IsAcyclic := by
    intro ⟨u, hu⟩ p hp
    have hlen := hp.three_le_length
    cases p with
    | nil => simp at hlen
    | cons h1 p1 =>
      cases p1 with
      | nil => simp at hlen
      | cons h2 p2 =>
        cases p2 with
        | nil => simp at hlen
        | cons h3 p3 =>
          rename_i x1 x2 x3
          have h1' : (starSubgraph G v).Adj u x1.1 := h1
          have h2' : (starSubgraph G v).Adj x1.1 x2.1 := h2
          have h3' : (starSubgraph G v).Adj x2.1 x3.1 := h3
          rcases h1' with ⟨huv, hv1⟩ | ⟨hx1, _⟩
          · have hx1_ne : x1.1 ≠ v := (G.ne_of_adj hv1).symm
            rcases h2' with ⟨h, _⟩ | ⟨hx2, _⟩
            · exact hx1_ne h
            · have htr := hp.isTrail.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at htr
              apply htr.1
              left
              have hx2u : x2 = ⟨u, hu⟩ := Subtype.ext (hx2.trans huv.symm)
              rw [hx2u]
              exact Sym2.eq_swap
          · have hx2_ne : x2.1 ≠ v := by
              rcases h2' with ⟨_, h⟩ | ⟨hx2, _⟩
              · exact (G.ne_of_adj h).symm
              · exact absurd (hx1.trans hx2.symm) (G.ne_of_adj ((starSubgraph G v).adj_sub h2))
            rcases h3' with ⟨h, _⟩ | ⟨hx3, _⟩
            · exact hx2_ne h
            · have htr := hp.isTrail.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at htr
              apply htr.2.1
              left
              have hx13 : x3 = x1 := Subtype.ext (hx3.trans hx1.symm)
              rw [hx13]
              exact Sym2.eq_swap
  exact ⟨hconn, hacyc⟩

omit [DecidableEq α] in
private lemma starSubgraph_leaves_ge (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    open scoped Classical in
    G.degree v ≤ ((starSubgraph G v).verts.toFinset.filter (fun u => (starSubgraph G v).degree u = 1)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card ?_
  intro w hw
  rw [mem_neighborFinset] at hw
  simp only [Finset.mem_filter, Set.mem_toFinset]
  refine ⟨Or.inr hw, ?_⟩
  have hnb : (starSubgraph G v).neighborSet w = {v} := by
    ext z
    simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff, starSubgraph]
    constructor
    · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
      · exact absurd h1 (G.ne_of_adj hw).symm
      · rfl
    · rintro rfl
      exact Or.inr ⟨rfl, hw⟩
  simp [Subgraph.degree, hnb]

private def addLeafSubgraph {G : SimpleGraph α} (T : Subgraph G) (x y : α)
    (hx : x ∈ T.verts) (hy : y ∉ T.verts) (hxy : G.Adj x y) : Subgraph G where
  verts := insert y T.verts
  Adj a b := T.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  adj_sub := by
    rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact T.adj_sub h
    · exact hxy
    · exact hxy.symm
  edge_vert := by
    rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Set.mem_insert_of_mem _ (T.edge_vert h)
    · exact Set.mem_insert_of_mem _ hx
    · exact Set.mem_insert _ _
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (T.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private def addLeafHom {G : SimpleGraph α} (T : Subgraph G) (x y : α)
    (hx : x ∈ T.verts) (hy : y ∉ T.verts) (hxy : G.Adj x y) :
    T.coe →g (addLeafSubgraph T x y hx hy hxy).coe where
  toFun z := ⟨z.1, Set.mem_insert_of_mem _ z.2⟩
  map_rel' h := Or.inl h

private def liftWalk {G : SimpleGraph α} (T : Subgraph G) (x y : α)
    (hx : x ∈ T.verts) (hy : y ∉ T.verts) (hxy : G.Adj x y) :
    ∀ {a b : (addLeafSubgraph T x y hx hy hxy).verts}
      (w : (addLeafSubgraph T x y hx hy hxy).coe.Walk a b)
      (ha : a.1 ∈ T.verts) (hb : b.1 ∈ T.verts)
      (_hw : ∀ z ∈ w.support, z.1 ∈ T.verts),
      T.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | a, _, .cons (v := c) h w', ha, hb, hw =>
      have hc : c.1 ∈ T.verts := hw c (by simp)
      have hT : T.coe.Adj ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
        rcases h with h1 | ⟨_, hcy⟩ | ⟨hay, _⟩
        · exact h1
        · exact absurd (hcy ▸ hc) hy
        · exact absurd (hay ▸ ha) hy
      .cons hT (liftWalk T x y hx hy hxy w' hc hb fun z hz => hw z (by simp [hz]))

omit [Fintype α] [DecidableEq α] in
private lemma liftWalk_map_eq {G : SimpleGraph α} (T : Subgraph G) (x y : α)
    (hx : x ∈ T.verts) (hy : y ∉ T.verts) (hxy : G.Adj x y) :
    ∀ {a b : (addLeafSubgraph T x y hx hy hxy).verts}
      (w : (addLeafSubgraph T x y hx hy hxy).coe.Walk a b)
      (ha : a.1 ∈ T.verts) (hb : b.1 ∈ T.verts)
      (hw : ∀ z ∈ w.support, z.1 ∈ T.verts),
      (liftWalk T x y hx hy hxy w ha hb hw).map (addLeafHom T x y hx hy hxy) = w
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ w', _, _, _ => by
      simp only [liftWalk, Walk.map_cons]
      rw [liftWalk_map_eq]
      rfl

omit [Fintype α] [DecidableEq α] in
private lemma addLeafSubgraph_isTree {G : SimpleGraph α} (T : Subgraph G)
    (hT : T.coe.IsTree) (x y : α) (hx : x ∈ T.verts) (hy : y ∉ T.verts) (hxy : G.Adj x y) :
    (addLeafSubgraph T x y hx hy hxy).coe.IsTree := by
  classical
  have : Nonempty (addLeafSubgraph T x y hx hy hxy).verts := ⟨⟨y, Set.mem_insert _ _⟩⟩
  have hconn : (addLeafSubgraph T x y hx hy hxy).coe.Connected := by
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
    have to_x : ∀ (u : α) (hu : u ∈ (addLeafSubgraph T x y hx hy hxy).verts),
        (addLeafSubgraph T x y hx hy hxy).coe.Reachable ⟨u, hu⟩ ⟨x, Set.mem_insert_of_mem _ hx⟩ := by
      intro u hu
      rcases hu with rfl | huT
      · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · obtain ⟨p⟩ := hT.1 ⟨u, huT⟩ ⟨x, hx⟩
        exact ⟨p.map (addLeafHom T x y hx hy hxy)⟩
    exact (to_x a ha).trans (to_x b hb).symm
  have hacyc : (addLeafSubgraph T x y hx hy hxy).coe.IsAcyclic := by
    intro u p hp
    have hno_y : (⟨y, Set.mem_insert _ _⟩ : (addLeafSubgraph T x y hx hy hxy).verts) ∉ p.support := by
      intro hmem
      let y' : (addLeafSubgraph T x y hx hy hxy).verts := ⟨y, Set.mem_insert _ _⟩
      let q := p.rotate y' hmem
      have hq : q.IsCycle := hp.rotate hmem
      have hlen := hq.three_le_length
      cases hq_eq : q with
      | nil => rw [hq_eq] at hlen; simp at hlen
      | cons h1 q1 =>
        cases q1 with
        | nil => rw [hq_eq] at hlen; simp at hlen
        | cons h2 q2 =>
          rename_i w1 w2
          have only_x : ∀ (z : (addLeafSubgraph T x y hx hy hxy).verts),
              (addLeafSubgraph T x y hx hy hxy).coe.Adj y' z →
              z = ⟨x, Set.mem_insert_of_mem _ hx⟩ := by
            intro z hz
            rcases hz with h | ⟨hyx, _⟩ | ⟨_, hzx⟩
            · exact absurd (T.edge_vert h) hy
            · change y = x at hyx
              exact absurd (hyx.symm ▸ hx) hy
            · exact Subtype.ext hzx
          have hw1 : w1 = ⟨x, Set.mem_insert_of_mem _ hx⟩ := only_x w1 h1
          have hqrev : q.reverse.IsCycle := hq.reverse
          cases hrev_eq : q.reverse with
          | nil =>
            have := congrArg Walk.length hrev_eq
            simp [hq_eq] at this
          | cons hr1 qr1 =>
            rename_i wr1
            have hwr1 : wr1 = ⟨x, Set.mem_insert_of_mem _ hx⟩ := only_x wr1 hr1
            have hqrev_edges := hqrev.isTrail.edges_nodup
            rw [hrev_eq] at hqrev_edges
            have hfirst_in_tail : s(y', wr1) ∈ qr1.edges := by
              have he : q.reverse.edges = q.edges.reverse := Walk.edges_reverse q
              rw [hrev_eq, hq_eq] at he
              simp only [Walk.edges_cons, List.reverse_cons] at he
              have hne : q2.edges.reverse ++ [s(w1, w2)] ≠ [] := by simp
              have htail := congrArg List.tail he
              simp only [List.tail_cons, List.tail_append_of_ne_nil hne] at htail
              rw [htail, hwr1, ← hw1]
              simp
            rw [Walk.edges_cons, List.nodup_cons] at hqrev_edges
            exact hqrev_edges.1 hfirst_in_tail
    have hverts : ∀ z ∈ p.support, z.1 ∈ T.verts := by
      intro z hz
      rcases z.2 with hzy | hzT
      · have hzeq : z = ⟨y, Set.mem_insert _ _⟩ := Subtype.ext hzy
        exact absurd (hzeq ▸ hz) hno_y
      · exact hzT
    have huT : u.1 ∈ T.verts := hverts u (Walk.start_mem_support p)
    let pT := liftWalk T x y hx hy hxy p huT huT hverts
    let f := addLeafHom T x y hx hy hxy
    have hmap : pT.map f = p := liftWalk_map_eq T x y hx hy hxy p huT huT hverts
    have hpT_cyc : pT.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hnd : (pT.map f).edges.Nodup := by
          rw [hmap]; exact hp.isTrail.edges_nodup
        rw [Walk.edges_map] at hnd
        exact hnd.of_map _
      · intro hnil
        rw [hnil] at hmap
        simp only [Walk.map_nil] at hmap
        exact hp.ne_nil hmap.symm
      · have hnd : (pT.map f).support.tail.Nodup := by
          rw [hmap]; exact hp.support_nodup
        rw [Walk.support_map, ← List.map_tail] at hnd
        exact hnd.of_map _
    exact hT.2 pT hpT_cyc
  exact ⟨hconn, hacyc⟩

private lemma addLeafSubgraph_leaves_ge {G : SimpleGraph α} (T : Subgraph G)
    (x y : α) (hx : x ∈ T.verts) (hy : y ∉ T.verts) (hxy : G.Adj x y) :
    open scoped Classical in
    (T.verts.toFinset.filter (fun u => T.degree u = 1)).card ≤
      ((addLeafSubgraph T x y hx hy hxy).verts.toFinset.filter
        (fun u => (addLeafSubgraph T x y hx hy hxy).degree u = 1)).card := by
  classical
  let T' := addLeafSubgraph T x y hx hy hxy
  let L := T.verts.toFinset.filter (fun u => T.degree u = 1)
  let L' := T'.verts.toFinset.filter (fun u => T'.degree u = 1)
  have hsub : insert y (L.erase x) ⊆ L' := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_erase, L, L', Finset.mem_filter, Set.mem_toFinset] at hu ⊢
    rcases hu with huy | ⟨hux, huT, hdeg⟩
    · subst huy
      refine ⟨Set.mem_insert _ _, ?_⟩
      have hnb : T'.neighborSet u = {x} := by
        ext z
        simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff, T', addLeafSubgraph]
        constructor
        · rintro (h | ⟨hyx, _⟩ | ⟨_, rfl⟩)
          · exact absurd (T.edge_vert h) hy
          · exact absurd (hyx.symm ▸ hx) hy
          · rfl
        · rintro rfl
          simp
      simp [Subgraph.degree, hnb]
    · refine ⟨Set.mem_insert_of_mem _ huT, ?_⟩
      have huy : u ≠ y := fun h => hy (h ▸ huT)
      have hnb : T'.neighborSet u = T.neighborSet u := by
        ext z
        simp only [Subgraph.mem_neighborSet, T', addLeafSubgraph]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h1 hux
          · exact absurd h1 huy
        · exact Or.inl
      simp [Subgraph.degree, hnb] at *
      exact hdeg
  have hy_not_mem : y ∉ L.erase x := by
    intro h
    have hL := (Finset.mem_erase.mp h).2
    exact hy (Set.mem_toFinset.mp (Finset.mem_filter.mp hL).1)
  calc L.card ≤ (L.erase x).card + 1 := by
        by_cases h : x ∈ L
        · rw [Finset.card_erase_of_mem h]; omega
        · rw [Finset.erase_eq_of_notMem h]; omega
    _ = (insert y (L.erase x)).card := (Finset.card_insert_of_notMem hy_not_mem).symm
    _ ≤ L'.card := Finset.card_le_card hsub

private lemma degree_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_conn : G.Connected) (v : α) :
    (G.degree v : ℝ) ≤ Ls G := by
  classical
  let P (T : Subgraph G) : Prop :=
    T.coe.IsTree ∧ G.degree v ≤ (T.verts.toFinset.filter (fun u => T.degree u = 1)).card
  have hS_ne : {k : ℕ | ∃ T : Subgraph G, P T ∧ T.verts.toFinset.card = k}.Nonempty :=
    ⟨(starSubgraph G v).verts.toFinset.card, starSubgraph G v,
      ⟨starSubgraph_isTree G v, starSubgraph_leaves_ge G v⟩, rfl⟩
  have hS_bdd : BddAbove {k : ℕ | ∃ T : Subgraph G, P T ∧ T.verts.toFinset.card = k} :=
    ⟨Fintype.card α, fun _ ⟨T, _, hk⟩ => hk ▸ Finset.card_le_univ _⟩
  let kmax := sSup {k : ℕ | ∃ T : Subgraph G, P T ∧ T.verts.toFinset.card = k}
  obtain ⟨T, ⟨hT_tree, hT_leaves⟩, hT_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hT_span : T.IsSpanning := by
    intro w
    by_contra hw
    obtain ⟨u0, hu0⟩ : T.verts.Nonempty := by
      obtain ⟨⟨u0, hu0⟩⟩ := hT_tree.1.nonempty
      exact ⟨u0, hu0⟩
    obtain ⟨p⟩ := h_conn u0 w
    have hcross : ∀ {a b : α} (q : G.Walk a b), a ∈ T.verts → b ∉ T.verts →
        ∃ x y, x ∈ T.verts ∧ y ∉ T.verts ∧ G.Adj x y := by
      intro a b q
      induction q with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a c b hac q' ih =>
        intro ha hnb
        by_cases hc : c ∈ T.verts
        · exact ih hc hnb
        · exact ⟨a, c, ha, hc, hac⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hcross p hu0 hw
    let T' := addLeafSubgraph T x y hx hy hxy
    have hP' : P T' :=
      ⟨addLeafSubgraph_isTree T hT_tree x y hx hy hxy,
        le_trans hT_leaves (addLeafSubgraph_leaves_ge T x y hx hy hxy)⟩
    have hverts' : T'.verts.toFinset = insert y T.verts.toFinset := by
      ext z
      simp [T', addLeafSubgraph]
    have hcard' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      rw [hverts', Finset.card_insert_of_notMem (by simpa using hy)]
    have hle : T'.verts.toFinset.card ≤ kmax := le_csSup hS_bdd ⟨T', hP', rfl⟩
    omega
  have hLs_bdd : BddAbove (Set.image (fun T : Subgraph G =>
      ((T.verts.toFinset.filter (fun u => T.degree u = 1)).card : ℝ))
      { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }) := by
    refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T₁, _, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hle_Ls : ((T.verts.toFinset.filter (fun u => T.degree u = 1)).card : ℝ) ≤ Ls G := by
    unfold Ls
    exact le_csSup hLs_bdd ⟨T, ⟨hT_span, hT_tree⟩, rfl⟩
  exact le_trans (Nat.cast_le.mpr hT_leaves) hle_Ls

/--
WOWII [Conjecture 3](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a connected simple graph `G`, the number of leaves in a maximum spanning
tree satisfies `Ls(G) ≥ G.indepDominationNumber * MaxTemp(G)`, where `G.indepDominationNumber` is the independent
domination number and `MaxTemp(G)` is `max_v deg(v)/(n(G) - deg(v))`.
-/
theorem conjecture3 {G : SimpleGraph α} [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) :
    G.indepDominationNumber * MaxTemp G ≤ Ls G := by
  have hmax_mem : MaxTemp G ∈ Finset.univ.image (temp_v G) :=
    Finset.max'_mem _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmax_mem
  rw [← hv]
  have hdeg_lt : G.degree v < Fintype.card α := G.degree_lt_card_verts v
  have hne : Fintype.card α ≠ G.degree v := Nat.ne_of_gt hdeg_lt
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) - (G.degree v : ℝ) := by
    have : (G.degree v : ℝ) < (Fintype.card α : ℝ) := Nat.cast_lt.mpr hdeg_lt
    linarith
  have hi_le : (G.indepDominationNumber : ℝ) ≤ (Fintype.card α : ℝ) - (G.degree v : ℝ) := by
    have hnat := indepDominationNumber_le_card_sub_degree G v
    have hle' : G.indepDominationNumber + G.degree v ≤ Fintype.card α := by omega
    have hreal : (G.indepDominationNumber : ℝ) + (G.degree v : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast hle'
    linarith
  have htemp : temp_v G v = (G.degree v : ℝ) / ((Fintype.card α : ℝ) - (G.degree v : ℝ)) := by
    unfold temp_v
    simp [hne]
  rw [htemp]
  have hmul : (G.indepDominationNumber : ℝ) *
      ((G.degree v : ℝ) / ((Fintype.card α : ℝ) - (G.degree v : ℝ))) ≤ (G.degree v : ℝ) := by
    have hdiv_nonneg : (0 : ℝ) ≤ (G.degree v : ℝ) / ((Fintype.card α : ℝ) - (G.degree v : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) hpos.le
    calc (G.indepDominationNumber : ℝ) *
          ((G.degree v : ℝ) / ((Fintype.card α : ℝ) - (G.degree v : ℝ)))
        ≤ ((Fintype.card α : ℝ) - (G.degree v : ℝ)) *
          ((G.degree v : ℝ) / ((Fintype.card α : ℝ) - (G.degree v : ℝ))) :=
            mul_le_mul_of_nonneg_right hi_le hdiv_nonneg
      _ = (G.degree v : ℝ) := mul_div_cancel₀ _ hpos.ne'
  exact le_trans hmul (degree_le_Ls G h_conn v)

end WrittenOnTheWallII.GraphConjecture3

#print axioms WrittenOnTheWallII.GraphConjecture3.conjecture3
