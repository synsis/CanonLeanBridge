import Mathlib

/-!
# Certified Proof of `WrittenOnTheWallII.GraphConjecture6.conjecture6`

Target statement (verbatim from `google-deepmind/formal-conjectures`, `origin/main`,
`FormalConjectures/WrittenOnTheWallII/GraphConjecture6.lean`):

  `theorem conjecture6 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :`
  `    1 + (Fintype.card α : ℝ) - matchingNumber G - α(G) ≤ Ls G`

Proof outline (self-contained, elementary):
1. Starting from a single root vertex `root`, iteratively build a rooted bipartite tree `T` on
   vertex set `D` with bipartition `(I, D \ I)` where `I` is an independent set of `G` and every
   `u ∈ D \ I` is paired with a child `child u ∈ I` (so `|D \ I| = |D| - |I|` edges form a matching
   inside `T`):
   - Rule 1: if some `u ∈ N(D) \ D` has no neighbor in `I`, attach `u` to a neighbor in `D \ I`
     and add `u` to `I`.
   - Rule 2: otherwise, if `D` is not yet dominating, take a vertex `w ∉ D` at distance 2 from `D`
     via `u ∈ N(D) \ D`; by failure of Rule 1, `u` has a neighbor `y ∈ I`; attach `u` to `y` and
     `w` to `u`, adding `w` to `I` and setting `child u = w`.
2. When `D` becomes dominating:
   - If `D.card = 1`, `root` dominates `G` (`n ≥ 2`), so `matchingNumber G ≥ 1`, `α(G) ≥ 1`,
     and the star at `root` gives `Ls G ≥ n - 1`, yielding `1 + n - m - α ≤ n - 1 ≤ Ls G`.
   - If `D.card ≥ 2`, let `z ∈ D` have maximum depth in `T`. Then `z ∈ I`, `z ≠ root`, and
     `T.degree z = 1`.
     - Case A (no private neighbor of `z` in `V \ D`): every `x ∉ D` has a neighbor in `D \ {z}`,
       so attaching all `x ∉ D` to `D \ {z}` yields a spanning tree with at least `(n - |D|) + 1`
       leaves (all of `V \ D` plus `z`), while `matchingNumber G ≥ |D \ I|` and `α(G) ≥ |I|`.
     - Case B (some `x_z ∉ D` has `G.Adj z x_z`): attaching all `x ∉ D` to `D` yields a spanning
       tree with at least `n - |D|` leaves, while strong induction on depth along the ancestor
       chain of `z` produces a matching inside `D` of size `|D \ I|` leaving `z` unmatched;
       adding `s(z, x_z)` gives `matchingNumber G ≥ |D \ I| + 1`.
   In all cases `1 + n ≤ matchingNumber G + α(G) + Ls G`.
-/

namespace SimpleGraph

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

@[inherit_doc] scoped notation "α(" G ")" => indepNum G

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

end Definitions

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture6

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

-- Helper 1: Adding a pendant vertex to a tree subgraph preserves `IsTree`
private def addPendant (G : SimpleGraph α) (T : Subgraph G) {u w : α}
    (hu : u ∈ T.verts) (hadj : G.Adj u w) : Subgraph G where
  verts := insert w T.verts
  Adj x y := T.Adj x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)
  adj_sub := by
    rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact T.adj_sub h
    · exact hadj
    · exact hadj.symm
  edge_vert := by
    rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Set.mem_insert_of_mem _ (T.edge_vert h)
    · exact Set.mem_insert_of_mem _ hu
    · exact Set.mem_insert _ _
  symm := ⟨by
    rintro x y (h | h | h)
    · exact Or.inl (T.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩

omit [DecidableEq α] in
private lemma addPendant_isTree {G : SimpleGraph α} (T : Subgraph G) (hT : IsTree T.coe)
    {u w : α} (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) :
    IsTree (addPendant G T hu hadj).coe := by
  classical
  let T' := addPendant G T hu hadj
  have : Nonempty T'.verts := ⟨⟨w, Set.mem_insert _ _⟩⟩
  have hT_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  have hT_conn := (SimpleGraph.isTree_iff_connected_and_card.mp hT).1
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · refine Connected.mk ?_
    have lift : ∀ {a b : T.verts}, T.coe.Reachable a b →
        T'.coe.Reachable ⟨a.1, Set.mem_insert_of_mem _ a.2⟩ ⟨b.1, Set.mem_insert_of_mem _ b.2⟩ := by
      intro a b hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact Reachable.refl _
      | cons hab _ ih => exact (Adj.reachable (Or.inl hab)).trans ih
    have hreach_u : ∀ x : T'.verts, T'.coe.Reachable x ⟨u, Set.mem_insert_of_mem _ hu⟩ := by
      rintro ⟨x, hx⟩
      rcases hx with hxw | hx
      · have hxe : (⟨x, Or.inl hxw⟩ : T'.verts) = ⟨w, Set.mem_insert _ _⟩ := Subtype.ext hxw
        rw [hxe]
        exact Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact lift (hT_conn ⟨x, hx⟩ ⟨u, hu⟩)
    intro x y
    exact (hreach_u x).trans (hreach_u y).symm
  · have hverts : Nat.card T'.verts = Nat.card T.verts + 1 := by
      change (insert w T.verts).ncard = T.verts.ncard + 1
      exact Set.ncard_insert_of_notMem hw
    let f : T.verts → T'.verts := fun x => ⟨x.1, Set.mem_insert_of_mem _ x.2⟩
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h =>
      Subtype.ext (by simpa [f] using congrArg Subtype.val h)
    let u' : T'.verts := ⟨u, Set.mem_insert_of_mem _ hu⟩
    let w' : T'.verts := ⟨w, Set.mem_insert _ _⟩
    let e_new : Sym2 T'.verts := s(u', w')
    have hset : T'.coe.edgeSet = insert e_new (Sym2.map f '' T.coe.edgeSet) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      constructor
      · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
        · refine Set.mem_insert_of_mem _ ?_
          have haT : a.1 ∈ T.verts := T.edge_vert h
          have hbT : b.1 ∈ T.verts := T.edge_vert (T.symm.symm _ _ h)
          exact ⟨s(⟨a.1, haT⟩, ⟨b.1, hbT⟩), h, rfl⟩
        · refine Set.mem_insert_iff.mpr (Or.inl ?_)
          have ha' : a = u' := Subtype.ext ha
          have hb' : b = w' := Subtype.ext hb
          rw [ha', hb']
        · refine Set.mem_insert_iff.mpr (Or.inl ?_)
          have ha' : a = w' := Subtype.ext ha
          have hb' : b = u' := Subtype.ext hb
          rw [ha', hb', Sym2.eq_swap]
      · rintro (heq | ⟨e0, he0, hmap⟩)
        · rw [heq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · induction e0 using Sym2.ind with | _ x y =>
          change s(f x, f y) = s(a, b) at hmap
          have hxy : (a = f x ∧ b = f y) ∨ (a = f y ∧ b = f x) := Sym2.eq_iff.mp hmap.symm
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl he0
          · exact Or.inl (T.symm.symm _ _ he0)
    have hnot_mem : e_new ∉ Sym2.map f '' T.coe.edgeSet := by
      rintro ⟨e0, _, hmap⟩
      induction e0 using Sym2.ind with | _ x y =>
      change s(f x, f y) = e_new at hmap
      have hw_mem : w' ∈ s(f x, f y) := by
        rw [hmap]; exact Sym2.mem_mk_right _ _
      simp only [Sym2.mem_iff] at hw_mem
      rcases hw_mem with h | h
      · have hval : w = x.1 := congrArg Subtype.val h
        exact hw (hval ▸ x.2)
      · have hval : w = y.1 := congrArg Subtype.val h
        exact hw (hval ▸ y.2)
    have hedges : Nat.card T'.coe.edgeSet = Nat.card T.coe.edgeSet + 1 := by
      change T'.coe.edgeSet.ncard = T.coe.edgeSet.ncard + 1
      rw [hset, Set.ncard_insert_of_notMem hnot_mem,
        Set.ncard_image_of_injective _ (Sym2.map.injective hf_inj)]
    rw [hedges, hverts]
    omega

-- Helper 2: Converting a disjoint edge Finset into a Subgraph.IsMatching and bounding `matchingNumber`
private def IsDisjointEdgeSet (G : SimpleGraph α) (E : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ E, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

private lemma card_le_matchingNumber {G : SimpleGraph α} [DecidableRel G.Adj]
    {E : Finset (Sym2 α)} (hE : IsDisjointEdgeSet G E) :
    (E.card : ℝ) ≤ matchingNumber G := by
  classical
  let M : Subgraph G := {
    verts := { v : α | ∃ e ∈ E, v ∈ e }
    Adj := fun u v => s(u, v) ∈ E
    adj_sub := fun {u v} h => hE.1 s(u, v) h
    edge_vert := fun {u v} h => ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
    symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  }
  have hM_match : M.IsMatching := by
    intro v hv
    obtain ⟨e, heE, hve⟩ := hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, heE, ?_⟩
    intro w' hvw'
    by_cases heq : s(v, w') = s(v, w)
    · have := Sym2.eq_iff.mp heq
      rcases this with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · exact h2.trans h1
    · exact absurd ⟨Sym2.mem_mk_left v w', Sym2.mem_mk_left v w⟩
        (hE.2 s(v, w') hvw' s(v, w) heE heq v)
  have hM_edges : M.edgeSet.toFinset = E := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [M]
  unfold matchingNumber
  have hbdd : BddAbove (Set.image (fun N : Subgraph G => (N.edgeSet.toFinset.card : ℝ))
      { N : Subgraph G | N.IsMatching }) := by
    refine ⟨(Fintype.card (Sym2 α) : ℝ), ?_⟩
    rintro _ ⟨N, _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ _)
  have hmem : (E.card : ℝ) ∈ Set.image (fun N : Subgraph G => (N.edgeSet.toFinset.card : ℝ))
      { N : Subgraph G | N.IsMatching } :=
    ⟨M, hM_match, by dsimp only; rw [hM_edges]⟩
  exact le_csSup hbdd hmem

-- Helper 3: Bounding `α(G)` by any independent Finset
omit [DecidableEq α] in
private lemma card_le_indepNum {G : SimpleGraph α} {I : Finset α}
    (hI : G.IsIndepSet (I : Set α)) : I.card ≤ α(G) := by
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  · exact ⟨I, ⟨hI, rfl⟩⟩

-- Helper 4: Subgraph degree as ncard
omit [Fintype α] [DecidableEq α] in
private lemma subgraph_degree_eq_ncard {G : SimpleGraph α} (T : Subgraph G) (v : α)
    [Fintype (T.neighborSet v)] : T.degree v = (T.neighborSet v).ncard := by
  rw [Subgraph.degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

-- Helper 5: Attaching all vertices outside `T.verts` directly to neighbors in a target set `S ⊆ T.verts`
open scoped Classical in
private lemma extend_tree_by_pendants {G : SimpleGraph α} [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (S : Finset α) (hST : (S : Set α) ⊆ T.verts)
    (hdom : ∀ x : α, x ∉ T.verts → ∃ u ∈ S, G.Adj u x) :
    ∃ T_full : Subgraph G, T_full.IsSpanning ∧ IsTree T_full.coe ∧
      (∀ x : α, x ∉ T.verts → T_full.degree x = 1) ∧
      (∀ v : α, v ∈ T.verts → v ∉ S → T_full.degree v = T.degree v) := by
  classical
  suffices ∀ k, ∀ U : Subgraph G, IsTree U.coe → T.verts ⊆ U.verts →
      (∀ x : α, x ∈ U.verts → x ∉ T.verts → U.degree x = 1) →
      (∀ v : α, v ∈ T.verts → v ∉ S → U.neighborSet v = T.neighborSet v) →
      Fintype.card α - U.verts.toFinset.card = k →
      ∃ T_full : Subgraph G, T_full.IsSpanning ∧ IsTree T_full.coe ∧
        (∀ x : α, x ∉ T.verts → T_full.degree x = 1) ∧
        (∀ v : α, v ∈ T.verts → v ∉ S → T_full.degree v = T.degree v) by
    exact this (Fintype.card α - T.verts.toFinset.card) T hT Set.Subset.rfl
      (fun _ hx hnx => absurd hx hnx) (fun _ _ _ => rfl) rfl
  intro k
  induction k with
  | zero =>
    intro U hU hTU hdeg_out hns_in hk
    have hcard : U.verts.toFinset.card = Fintype.card α := by
      have := Finset.card_le_univ U.verts.toFinset; omega
    have huniv : U.verts.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    have hspan : U.IsSpanning := fun v => Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
    refine ⟨U, hspan, hU, fun x hx => hdeg_out x (hspan x) hx, fun v hv hvnS => ?_⟩
    rw [subgraph_degree_eq_ncard, hns_in v hv hvnS, ← subgraph_degree_eq_ncard]
  | succ k ih =>
    intro U hU hTU hdeg_out hns_in hk
    have hne_univ : U.verts.toFinset ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hk; omega
    obtain ⟨w, hwU⟩ : ∃ w, w ∉ U.verts := by
      by_contra hall; push Not at hall
      apply hne_univ; ext x; simp [hall x]
    have hwT : w ∉ T.verts := fun h => hwU (hTU h)
    obtain ⟨u, huS, hadj⟩ := hdom w hwT
    have huT : u ∈ T.verts := hST huS
    have huU : u ∈ U.verts := hTU huT
    let U' := addPendant G U huU hadj
    have hU' : IsTree U'.coe := addPendant_isTree U hU huU hwU hadj
    have hcard' : U'.verts.toFinset.card = U.verts.toFinset.card + 1 := by
      have htf : U'.verts.toFinset = insert w U.verts.toFinset := by
        ext x; simp [U', addPendant]
      rw [htf, Finset.card_insert_of_notMem (by simpa using hwU)]
    have hle_univ : U.verts.toFinset.card ≤ Fintype.card α := Finset.card_le_univ _
    refine ih U' hU' (hTU.trans (Set.subset_insert w U.verts)) ?_ ?_ (by omega)
    · intro x hxU' hxT
      rcases hxU' with rfl | hxU
      · have hns : U'.neighborSet x = {u} := by
          ext y
          simp only [Subgraph.neighborSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, U', addPendant]
          constructor
          · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact absurd (U.edge_vert h) hwU
            · exact absurd (h1 ▸ huU) hwU
            · exact h2
          · rintro rfl; simp
        rw [subgraph_degree_eq_ncard, hns, Set.ncard_singleton]
      · have hxu : x ≠ u := fun h => hxT (h ▸ huT)
        have hxw : x ≠ w := fun h => hwU (h ▸ hxU)
        have hns : U'.neighborSet x = U.neighborSet x := by
          ext y
          simp only [Subgraph.neighborSet, Set.mem_ofPred_eq, U', addPendant]
          constructor
          · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact h
            · exact absurd h1 hxu
            · exact absurd h1 hxw
          · exact Or.inl
        rw [subgraph_degree_eq_ncard, hns, ← subgraph_degree_eq_ncard]
        exact hdeg_out x hxU hxT
    · intro v hvT hvnS
      have hvu : v ≠ u := fun h => hvnS (h ▸ huS)
      have hvw : v ≠ w := fun h => hwT (h ▸ hvT)
      have hns : U'.neighborSet v = U.neighborSet v := by
        ext y
        simp only [Subgraph.neighborSet, Set.mem_ofPred_eq, U', addPendant]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h1 hvu
          · exact absurd h1 hvw
        · exact Or.inl
      rw [hns, hns_in v hvT hvnS]

-- Helper 6: Bound `Ls G` from any spanning tree `T_full`
omit [DecidableEq α] in
open scoped Classical in
private lemma card_leaves_le_Ls {G : SimpleGraph α} [DecidableRel G.Adj]
    (T_full : Subgraph G) (hspan : T_full.IsSpanning) (htree : IsTree T_full.coe)
    (L : Finset α) (hL : ∀ v ∈ L, T_full.degree v = 1) :
    (L.card : ℝ) ≤ Ls G := by
  classical
  unfold Ls
  have hbdd : BddAbove (Set.image (fun T : Subgraph G =>
      (((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℕ) : ℝ))
      { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }) := by
    refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T, _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ _)
  have hsub : L ⊆ T_full.verts.toFinset.filter (fun v => T_full.degree v = 1) := by
    intro v hv
    simp only [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨hspan v, hL v hv⟩
  have hcard : L.card ≤ (T_full.verts.toFinset.filter (fun v => T_full.degree v = 1)).card :=
    Finset.card_le_card hsub
  have hmem : (((T_full.verts.toFinset.filter (fun v => T_full.degree v = 1)).card : ℕ) : ℝ) ∈
      Set.image (fun T : Subgraph G =>
        (((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℕ) : ℝ))
      { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe } :=
    ⟨T_full, ⟨hspan, htree⟩, rfl⟩
  exact le_trans (by exact_mod_cast hcard) (le_csSup hbdd hmem)

-- Helper 7: The inductive rooted bipartite tree + matching state
private structure BuildState (G : SimpleGraph α) where
  T : Subgraph G
  hTree : IsTree T.coe
  D : Finset α
  hDT : (D : Set α) = T.verts
  I : Finset α
  hID : I ⊆ D
  hI_indep : G.IsIndepSet (I : Set α)
  root : α
  hroot : root ∈ I
  depth : α → ℕ
  hdepth_root : depth root = 0
  hdepth_pos : ∀ v ∈ D, v ≠ root → 0 < depth v
  parent : α → α
  hparent_mem : ∀ v ∈ D, v ≠ root → parent v ∈ D
  hparent_adj : ∀ v ∈ D, v ≠ root → T.Adj v (parent v)
  hparent_lt : ∀ v ∈ D, v ≠ root → depth (parent v) < depth v
  hparent_I : ∀ v ∈ D, v ≠ root → v ∈ I → parent v ∉ I
  hparent_notI : ∀ v ∈ D, v ∉ I → parent v ∈ I
  hT_adj_iff : ∀ x y, T.Adj x y ↔
    (x ∈ D ∧ x ≠ root ∧ y = parent x) ∨ (y ∈ D ∧ y ≠ root ∧ x = parent y)
  child : α → α
  hchild_mem : ∀ u ∈ D \ I, child u ∈ I
  hchild_ne_root : ∀ u ∈ D \ I, child u ≠ root
  hchild_parent : ∀ u ∈ D \ I, parent (child u) = u

-- Matching augmentation lemma: for every w ∈ s.I, there is a matching of size |D \ I| inside D avoiding w
omit [Fintype α] in
private lemma exists_matching_avoiding {G : SimpleGraph α} (s : BuildState G) :
    ∀ k, ∀ w ∈ s.I, s.depth w = k →
      ∃ E : Finset (Sym2 α), IsDisjointEdgeSet G E ∧ E.card = (s.D \ s.I).card ∧
        (∀ e ∈ E, ∀ v ∈ e, v ∈ s.D ∧ v ≠ w) ∧
        (∀ u ∈ s.D \ s.I, s.depth w ≤ s.depth u → s(u, s.child u) ∈ E) := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w hwI hkw
    by_cases hmatch : ∃ u ∈ s.D \ s.I, s.child u = w
    · obtain ⟨u, huDI, huw⟩ := hmatch
      have huD : u ∈ s.D := (Finset.mem_sdiff.mp huDI).1
      have hunI : u ∉ s.I := (Finset.mem_sdiff.mp huDI).2
      have hu_ne_root : u ≠ s.root := fun h => hunI (h ▸ s.hroot)
      let w' := s.parent u
      have hw'I : w' ∈ s.I := s.hparent_notI u huD hunI
      have hpu_lt : s.depth w' < s.depth u := s.hparent_lt u huD hu_ne_root
      have hu_lt_w : s.depth u < s.depth w := by
        have h1 := s.hparent_lt (s.child u) (s.hID (s.hchild_mem u huDI)) (s.hchild_ne_root u huDI)
        rwa [s.hchild_parent u huDI, huw] at h1
      have hw'_lt : s.depth w' < k := by omega
      obtain ⟨E', hE'_m, hE'_card, hE'_cov, hE'_keep⟩ := ih (s.depth w') hw'_lt w' hw'I rfl
      have h_suw_mem : s(u, w) ∈ E' := by
        rw [← huw]
        exact hE'_keep u huDI (by omega)
      let e_new : Sym2 α := s(u, w')
      have he_new_edge : e_new ∈ G.edgeSet := s.T.adj_sub (s.hparent_adj u huD hu_ne_root)
      have he_new_not_in : e_new ∉ E'.erase s(u, w) := by
        intro hmem
        have h1 := Finset.mem_of_mem_erase hmem
        exact (hE'_cov e_new h1 w' (Sym2.mem_mk_right u w')).2 rfl
      let E := insert e_new (E'.erase s(u, w))
      refine ⟨E, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact he_new_edge
          · exact hE'_m.1 e (Finset.mem_of_mem_erase he')
        · intro e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩
          rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact hne rfl
          · have he₂E' := Finset.mem_of_mem_erase he₂'
            have hne2 : e₂ ≠ s(u, w) := Finset.ne_of_mem_erase he₂'
            rcases Sym2.mem_iff.mp hv1 with hvu | hvw'
            · exact hE'_m.2 e₂ he₂E' s(u, w) h_suw_mem hne2 u ⟨hvu ▸ hv2, Sym2.mem_mk_left u w⟩
            · exact (hE'_cov e₂ he₂E' w' (hvw' ▸ hv2)).2 rfl
          · have he₁E' := Finset.mem_of_mem_erase he₁'
            have hne1 : e₁ ≠ s(u, w) := Finset.ne_of_mem_erase he₁'
            rcases Sym2.mem_iff.mp hv2 with hvu | hvw'
            · exact hE'_m.2 e₁ he₁E' s(u, w) h_suw_mem hne1 u ⟨hvu ▸ hv1, Sym2.mem_mk_left u w⟩
            · exact (hE'_cov e₁ he₁E' w' (hvw' ▸ hv1)).2 rfl
          · exact hE'_m.2 e₁ (Finset.mem_of_mem_erase he₁') e₂ (Finset.mem_of_mem_erase he₂') hne v ⟨hv1, hv2⟩
      · rw [Finset.card_insert_of_notMem he_new_not_in, Finset.card_erase_of_mem h_suw_mem, hE'_card]
        have hpos : 0 < (s.D \ s.I).card := Finset.card_pos.mpr ⟨u, huDI⟩
        omega
      · intro e he v hv
        rcases Finset.mem_insert.mp he with rfl | he'
        · rcases Sym2.mem_iff.mp hv with hvu | hvw'
          · exact ⟨hvu ▸ huD, fun h => by have heq : u = w := hvu.symm.trans h; rw [heq] at hu_lt_w; omega⟩
          · exact ⟨hvw' ▸ s.hID hw'I, fun h => by have heq : w' = w := hvw'.symm.trans h; rw [heq] at hpu_lt; omega⟩
        · have heE' := Finset.mem_of_mem_erase he'
          have hne : e ≠ s(u, w) := Finset.ne_of_mem_erase he'
          refine ⟨(hE'_cov e heE' v hv).1, ?_⟩
          intro hvw
          exact hE'_m.2 e heE' s(u, w) h_suw_mem hne w ⟨hvw ▸ hv, Sym2.mem_mk_right u w⟩
      · intro u' hu'DI hdepth_le
        apply Finset.mem_insert_of_mem
        apply Finset.mem_erase.mpr
        refine ⟨?_, hE'_keep u' hu'DI (by omega)⟩
        intro heq
        have hu'D : u' ∈ s.D := (Finset.mem_sdiff.mp hu'DI).1
        have hu'nI : u' ∉ s.I := (Finset.mem_sdiff.mp hu'DI).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
        · omega
        · exact hu'nI (h1 ▸ hwI)
    · -- Base case: w is not `child u` for any `u ∈ D \ I`; use the canonical matching `E₀`
      push Not at hmatch
      let E₀ : Finset (Sym2 α) := (s.D \ s.I).image (fun u => s(u, s.child u))
      have hinj : Set.InjOn (fun u => s(u, s.child u)) ((s.D \ s.I : Finset α) : Set α) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁DI : u₁ ∈ s.D \ s.I := Finset.mem_coe.mp hu₁
        have hu₂DI : u₂ ∈ s.D \ s.I := Finset.mem_coe.mp hu₂
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd (h ▸ s.hchild_mem u₂ hu₂DI) (Finset.mem_sdiff.mp hu₁DI).2
      refine ⟨E₀, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro e he
          obtain ⟨u, huDI, rfl⟩ := Finset.mem_image.mp he
          have hcI := s.hchild_mem u huDI
          have hc_adj := s.hparent_adj (s.child u) (s.hID hcI) (s.hchild_ne_root u huDI)
          rw [s.hchild_parent u huDI] at hc_adj
          exact s.T.adj_sub (s.T.symm.symm _ _ hc_adj)
        · intro e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp he₂
          have hu₁nI : u₁ ∉ s.I := (Finset.mem_sdiff.mp hu₁).2
          have hu₂nI : u₂ ∉ s.I := (Finset.mem_sdiff.mp hu₂).2
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv2 with h | h
          · exact hne (by rw [h])
          · exact hu₁nI (h ▸ s.hchild_mem u₂ hu₂)
          · exact hu₂nI (h ▸ s.hchild_mem u₁ hu₁)
          · have hp : u₁ = u₂ := by
              rw [← s.hchild_parent u₁ hu₁, ← s.hchild_parent u₂ hu₂, h]
            exact hne (by rw [hp])
      · exact Finset.card_image_of_injOn hinj
      · intro e he v hv
        obtain ⟨u, huDI, rfl⟩ := Finset.mem_image.mp he
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨(Finset.mem_sdiff.mp huDI).1, fun h => (Finset.mem_sdiff.mp huDI).2 (h ▸ hwI)⟩
        · exact ⟨s.hID (s.hchild_mem u huDI), hmatch u huDI⟩
      · intro u huDI _
        exact Finset.mem_image_of_mem _ huDI

-- Rule 1 step: add `u ∉ D` adjacent to `d ∈ D \ I` with no neighbor in `I`
private def stepRule1 {G : SimpleGraph α} (s : BuildState G)
    {u d : α} (huD : u ∉ s.D) (hdD : d ∈ s.D) (hdnI : d ∉ s.I)
    (hadj : G.Adj d u) (hnoI : ∀ y ∈ s.I, ¬ G.Adj u y) : BuildState G where
  T := addPendant G s.T (s.hDT ▸ hdD) hadj
  hTree := addPendant_isTree s.T s.hTree (s.hDT ▸ hdD) (s.hDT ▸ huD) hadj
  D := insert u s.D
  hDT := by simp [addPendant, s.hDT]
  I := insert u s.I
  hID := Finset.insert_subset_insert u s.hID
  hI_indep := by
    intro x hx y hy hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hne
    · exact hnoI y hy
    · exact fun h => hnoI x hx h.symm
    · exact s.hI_indep hx hy hne
  root := s.root
  hroot := Finset.mem_insert_of_mem s.hroot
  depth := Function.update s.depth u (s.depth d + 1)
  hdepth_root := by
    have hur : u ≠ s.root := fun h => huD (h ▸ s.hID s.hroot)
    simp [Function.update, hur.symm, s.hdepth_root]
  hdepth_pos := by
    intro v hv hvr
    by_cases hvu : v = u
    · subst hvu; simp [Function.update]
    · simp only [Function.update, hvu, ↓reduceDIte]
      exact s.hdepth_pos v ((Finset.mem_insert.mp hv).resolve_left hvu) hvr
  parent := Function.update s.parent u d
  hparent_mem := by
    intro v hv hvr
    by_cases hvu : v = u
    · subst hvu; simp [Function.update, hdD]
    · simp only [Function.update, hvu, ↓reduceDIte]
      exact Finset.mem_insert_of_mem (s.hparent_mem v ((Finset.mem_insert.mp hv).resolve_left hvu) hvr)
  hparent_adj := by
    intro v hv hvr
    by_cases hvu : v = u
    · subst hvu; simp [Function.update, addPendant]
    · simp only [Function.update, hvu, ↓reduceDIte]
      exact Or.inl (s.hparent_adj v ((Finset.mem_insert.mp hv).resolve_left hvu) hvr)
  hparent_lt := by
    intro v hv hvr
    have hdu : d ≠ u := fun h => huD (h ▸ hdD)
    by_cases hvu : v = u
    · subst hvu; simp [Function.update, hdu]
    · have hvD := (Finset.mem_insert.mp hv).resolve_left hvu
      have hpu : s.parent v ≠ u := fun h => huD (h ▸ s.hparent_mem v hvD hvr)
      simp only [Function.update, hvu, hpu, ↓reduceDIte]
      exact s.hparent_lt v hvD hvr
  hparent_I := by
    intro v hv hvr hvI
    by_cases hvu : v = u
    · subst hvu
      simp only [Function.update, ↓reduceDIte, Finset.mem_insert, not_or]
      exact ⟨fun h => huD (h ▸ hdD), hdnI⟩
    · have hvD := (Finset.mem_insert.mp hv).resolve_left hvu
      have hvI' := (Finset.mem_insert.mp hvI).resolve_left hvu
      simp only [Function.update, hvu, ↓reduceDIte, Finset.mem_insert, not_or]
      exact ⟨fun h => huD (h ▸ s.hparent_mem v hvD hvr), s.hparent_I v hvD hvr hvI'⟩
  hparent_notI := by
    intro v hv hvnI
    have hvu : v ≠ u := fun h => hvnI (h ▸ Finset.mem_insert_self u s.I)
    have hvD := (Finset.mem_insert.mp hv).resolve_left hvu
    have hvnI' : v ∉ s.I := fun h => hvnI (Finset.mem_insert_of_mem h)
    simp only [Function.update, hvu, ↓reduceDIte]
    exact Finset.mem_insert_of_mem (s.hparent_notI v hvD hvnI')
  hT_adj_iff := by
    intro x y
    have hur : u ≠ s.root := fun h => huD (h ▸ s.hID s.hroot)
    change s.T.Adj x y ∨ (x = d ∧ y = u) ∨ (x = u ∧ y = d) ↔ _
    rw [s.hT_adj_iff]
    constructor
    · rintro ((⟨hxD, hxr, rfl⟩ | ⟨hyD, hyr, rfl⟩) | ⟨hxd, hyu⟩ | ⟨hxu, hyd⟩)
      · have hxu : x ≠ u := fun h => huD (h ▸ hxD)
        exact Or.inl ⟨Finset.mem_insert_of_mem hxD, hxr, by simp [Function.update, hxu]⟩
      · have hyu : y ≠ u := fun h => huD (h ▸ hyD)
        exact Or.inr ⟨Finset.mem_insert_of_mem hyD, hyr, by simp [Function.update, hyu]⟩
      · exact Or.inr ⟨hyu ▸ Finset.mem_insert_self u s.D, hyu ▸ hur, by rw [hxd, hyu]; simp [Function.update]⟩
      · exact Or.inl ⟨hxu ▸ Finset.mem_insert_self u s.D, hxu ▸ hur, by rw [hxu, hyd]; simp [Function.update]⟩
    · rintro (⟨hx, hxr, hy⟩ | ⟨hy, hyr, hx⟩)
      · by_cases hxu : x = u
        · subst hxu; simp only [Function.update, ↓reduceDIte] at hy; exact Or.inr (Or.inr ⟨rfl, hy⟩)
        · simp only [Function.update, hxu, ↓reduceDIte] at hy
          exact Or.inl (Or.inl ⟨(Finset.mem_insert.mp hx).resolve_left hxu, hxr, hy⟩)
      · by_cases hyu : y = u
        · subst hyu; simp only [Function.update, ↓reduceDIte] at hx; exact Or.inr (Or.inl ⟨hx, rfl⟩)
        · simp only [Function.update, hyu, ↓reduceDIte] at hx
          exact Or.inl (Or.inr ⟨(Finset.mem_insert.mp hy).resolve_left hyu, hyr, hx⟩)
  child := s.child
  hchild_mem := by
    intro v hv
    have hvu : v ≠ u := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self u s.I)
    have hv' : v ∈ s.D \ s.I := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_left hvu,
       fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩
    exact Finset.mem_insert_of_mem (s.hchild_mem v hv')
  hchild_ne_root := by
    intro v hv
    have hvu : v ≠ u := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self u s.I)
    have hv' : v ∈ s.D \ s.I := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_left hvu,
       fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩
    exact s.hchild_ne_root v hv'
  hchild_parent := by
    intro v hv
    have hvu : v ≠ u := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self u s.I)
    have hv' : v ∈ s.D \ s.I := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_left hvu,
       fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩
    have hcu : s.child v ≠ u := fun h => huD (h ▸ s.hID (s.hchild_mem v hv'))
    simp only [Function.update, hcu, ↓reduceDIte]
    exact s.hchild_parent v hv'

-- Rule 2 step: attach `u ∉ D` to `y ∈ I`, and `w ∉ D` (no neighbor in `D`) to `u`, setting `child u = w`
private def stepRule2 {G : SimpleGraph α} (s : BuildState G)
    {y u w : α} (hyI : y ∈ s.I) (huD : u ∉ s.D) (hwD : w ∉ s.D)
    (hadj_yu : G.Adj y u) (hadj_uw : G.Adj u w) (hnoD : ∀ d ∈ s.D, ¬ G.Adj w d) :
    BuildState G :=
  let hyT : y ∈ s.T.verts := s.hDT ▸ s.hID hyI
  let T1 := addPendant G s.T hyT hadj_yu
  have hT1 : IsTree T1.coe := addPendant_isTree s.T s.hTree hyT (s.hDT ▸ huD) hadj_yu
  have huw : u ≠ w := hadj_uw.ne
  have hwT1 : w ∉ T1.verts := by
    simp only [T1, addPendant, Set.mem_insert_iff, not_or]
    exact ⟨huw.symm, s.hDT ▸ hwD⟩
  have huT1 : u ∈ T1.verts := Set.mem_insert u s.T.verts
  let T2 := addPendant G T1 huT1 hadj_uw
  have hT2 : IsTree T2.coe := addPendant_isTree T1 hT1 huT1 hwT1 hadj_uw
  have hur : u ≠ s.root := fun h => huD (h ▸ s.hID s.hroot)
  have hwr : w ≠ s.root := fun h => hwD (h ▸ s.hID s.hroot)
  have hyu : y ≠ u := hadj_yu.ne
  have hyw : y ≠ w := fun h => hwD (h ▸ s.hID hyI)
  { T := T2
    hTree := hT2
    D := insert w (insert u s.D)
    hDT := by simp [T2, T1, addPendant, s.hDT]
    I := insert w s.I
    hID := fun x hx => by
      rcases Finset.mem_insert.mp hx with hxw | hx
      · rw [hxw]; exact Finset.mem_insert_self w _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (s.hID hx))
    hI_indep := by
      intro a ha b hb hne
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with haw | ha <;> rcases hb with hbw | hb
      · exact absurd (haw.trans hbw.symm) hne
      · exact haw ▸ hnoD b (s.hID hb)
      · exact fun h => hnoD a (s.hID ha) (hbw ▸ h.symm)
      · exact s.hI_indep ha hb hne
    root := s.root
    hroot := Finset.mem_insert_of_mem s.hroot
    depth := Function.update (Function.update s.depth u (s.depth y + 1)) w (s.depth y + 2)
    hdepth_root := by
      simp [Function.update, hwr.symm, hur.symm, s.hdepth_root]
    hdepth_pos := by
      intro v hv hvr
      by_cases hvw : v = w
      · subst hvw; simp [Function.update]
      · by_cases hvu : v = u
        · subst hvu; simp [Function.update, hvw]
        · simp only [Function.update, hvw, hvu, ↓reduceDIte]
          have hvD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hv).resolve_left hvw)).resolve_left hvu
          exact s.hdepth_pos v hvD hvr
    parent := Function.update (Function.update s.parent u y) w u
    hparent_mem := by
      intro v hv hvr
      by_cases hvw : v = w
      · subst hvw; simp [Function.update]
      · by_cases hvu : v = u
        · subst hvu
          simp only [Function.update, hvw, ↓reduceDIte]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (s.hID hyI))
        · simp only [Function.update, hvw, hvu, ↓reduceDIte]
          have hvD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hv).resolve_left hvw)).resolve_left hvu
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (s.hparent_mem v hvD hvr))
    hparent_adj := by
      intro v hv hvr
      by_cases hvw : v = w
      · subst hvw; simp [Function.update, T2, addPendant]
      · by_cases hvu : v = u
        · subst hvu; simp [Function.update, hvw, T2, T1, addPendant]
        · simp only [Function.update, hvw, hvu, ↓reduceDIte]
          have hvD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hv).resolve_left hvw)).resolve_left hvu
          exact Or.inl (Or.inl (s.hparent_adj v hvD hvr))
    hparent_lt := by
      intro v hv hvr
      by_cases hvw : v = w
      · rw [hvw, Function.update_self, Function.update_self, Function.update_of_ne huw,
          Function.update_self]; omega
      · by_cases hvu : v = u
        · rw [hvu, Function.update_of_ne huw, Function.update_self,
            Function.update_of_ne hyw, Function.update_of_ne hyu,
            Function.update_of_ne huw, Function.update_self]; omega
        · have hvD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hv).resolve_left hvw)).resolve_left hvu
          have hpw : s.parent v ≠ w := fun h => hwD (h ▸ s.hparent_mem v hvD hvr)
          have hpu : s.parent v ≠ u := fun h => huD (h ▸ s.hparent_mem v hvD hvr)
          simp only [Function.update, hvw, hvu, hpw, hpu, ↓reduceDIte]
          exact s.hparent_lt v hvD hvr
    hparent_I := by
      intro v hv hvr hvI
      by_cases hvw : v = w
      · subst hvw
        simp only [Function.update, ↓reduceDIte, Finset.mem_insert, not_or]
        exact ⟨huw, fun h => huD (s.hID h)⟩
      · have hvI' := (Finset.mem_insert.mp hvI).resolve_left hvw
        have hvu : v ≠ u := fun h => huD (h ▸ s.hID hvI')
        have hvD := s.hID hvI'
        simp only [Function.update, hvw, hvu, ↓reduceDIte, Finset.mem_insert, not_or]
        exact ⟨fun h => hwD (h ▸ s.hparent_mem v hvD hvr), s.hparent_I v hvD hvr hvI'⟩
    hparent_notI := by
      intro v hv hvnI
      have hvw : v ≠ w := fun h => hvnI (h ▸ Finset.mem_insert_self w s.I)
      by_cases hvu : v = u
      · subst hvu
        simp only [Function.update, hvw, ↓reduceDIte]
        exact Finset.mem_insert_of_mem hyI
      · have hvD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hv).resolve_left hvw)).resolve_left hvu
        have hvnI' : v ∉ s.I := fun h => hvnI (Finset.mem_insert_of_mem h)
        simp only [Function.update, hvw, hvu, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (s.hparent_notI v hvD hvnI')
    hT_adj_iff := by
      intro x y'
      change (s.T.Adj x y' ∨ (x = y ∧ y' = u) ∨ (x = u ∧ y' = y)) ∨
        (x = u ∧ y' = w) ∨ (x = w ∧ y' = u) ↔ _
      rw [s.hT_adj_iff]
      constructor
      · rintro (((⟨hxD, hxr, rfl⟩ | ⟨hyD, hyr, rfl⟩) | ⟨hxy, hyu'⟩ | ⟨hxu, hyy'⟩) | ⟨hxu, hyw'⟩ | ⟨hxw, hyu'⟩)
        · have hxw : x ≠ w := fun h => hwD (h ▸ hxD)
          have hxu : x ≠ u := fun h => huD (h ▸ hxD)
          exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxD), hxr,
            by simp [Function.update, hxw, hxu]⟩
        · have hyw' : y' ≠ w := fun h => hwD (h ▸ hyD)
          have hyu' : y' ≠ u := fun h => huD (h ▸ hyD)
          exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyD), hyr,
            by simp [Function.update, hyw', hyu']⟩
        · exact Or.inr ⟨by rw [hyu']; simp, by rw [hyu']; exact hur,
            by rw [hxy, hyu', Function.update_of_ne huw, Function.update_self]⟩
        · exact Or.inl ⟨by rw [hxu]; simp, by rw [hxu]; exact hur,
            by rw [hxu, hyy', Function.update_of_ne huw, Function.update_self]⟩
        · exact Or.inr ⟨by rw [hyw']; simp, by rw [hyw']; exact hwr,
            by rw [hxu, hyw', Function.update_self]⟩
        · exact Or.inl ⟨by rw [hxw]; simp, by rw [hxw]; exact hwr,
            by rw [hxw, hyu', Function.update_self]⟩
      · rintro (⟨hx, hxr, hy'⟩ | ⟨hy', hyr, hx⟩)
        · by_cases hxw : x = w
          · subst hxw; simp only [Function.update, ↓reduceDIte] at hy'
            exact Or.inr (Or.inr ⟨rfl, hy'⟩)
          · by_cases hxu : x = u
            · subst hxu; simp only [Function.update, hxw, ↓reduceDIte] at hy'
              exact Or.inl (Or.inr (Or.inr ⟨rfl, hy'⟩))
            · simp only [Function.update, hxw, hxu, ↓reduceDIte] at hy'
              have hxD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hx).resolve_left hxw)).resolve_left hxu
              exact Or.inl (Or.inl (Or.inl ⟨hxD, hxr, hy'⟩))
        · by_cases hyw' : y' = w
          · subst hyw'; simp only [Function.update, ↓reduceDIte] at hx
            exact Or.inr (Or.inl ⟨hx, rfl⟩)
          · by_cases hyu' : y' = u
            · subst hyu'; simp only [Function.update, hyw', ↓reduceDIte] at hx
              exact Or.inl (Or.inr (Or.inl ⟨hx, rfl⟩))
            · simp only [Function.update, hyw', hyu', ↓reduceDIte] at hx
              have hyD := (Finset.mem_insert.mp ((Finset.mem_insert.mp hy').resolve_left hyw')).resolve_left hyu'
              exact Or.inl (Or.inl (Or.inr ⟨hyD, hyr, hx⟩))
    child := Function.update s.child u w
    hchild_mem := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu; simp [Function.update]
      · simp only [Function.update, hvu, ↓reduceDIte]
        have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self w s.I)
        have hv' : v ∈ s.D \ s.I := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_insert.mp ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_left hvw)).resolve_left hvu,
           fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩
        exact Finset.mem_insert_of_mem (s.hchild_mem v hv')
    hchild_ne_root := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu; simp [Function.update, hwr]
      · simp only [Function.update, hvu, ↓reduceDIte]
        have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self w s.I)
        have hv' : v ∈ s.D \ s.I := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_insert.mp ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_left hvw)).resolve_left hvu,
           fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩
        exact s.hchild_ne_root v hv'
    hchild_parent := by
      intro v hv
      by_cases hvu : v = u
      · rw [hvu, Function.update_self, Function.update_self]
      · have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self w s.I)
        have hv' : v ∈ s.D \ s.I := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_insert.mp ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_left hvw)).resolve_left hvu,
           fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩
        have hcw : s.child v ≠ w := fun h => hwD (h ▸ s.hID (s.hchild_mem v hv'))
        have hcu : s.child v ≠ u := fun h => huD (h ▸ s.hID (s.hchild_mem v hv'))
        simp only [Function.update, hvu, hcw, hcu, ↓reduceDIte]
        exact s.hchild_parent v hv' }

-- Helper 8: Build a dominating `BuildState G` for any connected graph on `[Nonempty α]`
private lemma exists_dominating_buildState {G : SimpleGraph α} [Nonempty α]
    (h_conn : G.Connected) :
    ∃ s : BuildState G, ∀ v : α, v ∈ s.D ∨ ∃ d ∈ s.D, G.Adj v d := by
  classical
  -- Base state: single root vertex
  obtain ⟨r⟩ := ‹Nonempty α›
  let T₀ : Subgraph G := {
    verts := {r}
    Adj := fun _ _ => False
    adj_sub := False.elim
    edge_vert := False.elim
    symm := ⟨fun _ _ h => h⟩
  }
  have hT₀ : IsTree T₀.coe := by
    have : Nonempty T₀.verts := ⟨⟨r, rfl⟩⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, ?_⟩
    · have : (⟨a, ha⟩ : T₀.verts) = ⟨b, hb⟩ := Subtype.ext (ha.trans hb.symm)
      rw [this]
    · have he : T₀.coe.edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ a b => simp [T₀]
      have hv : Nat.card T₀.verts = 1 := by
        change ({r} : Set α).ncard = 1; exact Set.ncard_singleton r
      rw [he, hv]; simp
  let s₀ : BuildState G := {
    T := T₀
    hTree := hT₀
    D := {r}
    hDT := by simp [T₀]
    I := {r}
    hID := Finset.Subset.rfl
    hI_indep := by
      intro x hx y hy hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hne
    root := r
    hroot := Finset.mem_singleton_self r
    depth := fun _ => 0
    hdepth_root := rfl
    hdepth_pos := fun v hv hvr => absurd (Finset.mem_singleton.mp hv) hvr
    parent := fun _ => r
    hparent_mem := fun v hv hvr => absurd (Finset.mem_singleton.mp hv) hvr
    hparent_adj := fun v hv hvr => absurd (Finset.mem_singleton.mp hv) hvr
    hparent_lt := fun v hv hvr => absurd (Finset.mem_singleton.mp hv) hvr
    hparent_I := fun v hv hvr => absurd (Finset.mem_singleton.mp hv) hvr
    hparent_notI := fun v hv hvnI => absurd hv hvnI
    hT_adj_iff := by
      intro x y
      simp only [T₀, Finset.mem_singleton, false_iff, not_or, not_and]
      exact ⟨fun h1 h2 => absurd h1 h2, fun h1 h2 => absurd h1 h2⟩
    child := fun _ => r
    hchild_mem := fun u hu => by simp at hu
    hchild_ne_root := fun u hu => by simp at hu
    hchild_parent := fun u hu => by simp at hu
  }
  -- Strong induction on `Fintype.card α - s.D.card`
  suffices ∀ k, ∀ s : BuildState G, Fintype.card α - s.D.card = k →
      ∃ s' : BuildState G, ∀ v : α, v ∈ s'.D ∨ ∃ d ∈ s'.D, G.Adj v d by
    exact this (Fintype.card α - s₀.D.card) s₀ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hk
    by_cases hdom : ∀ v : α, v ∈ s.D ∨ ∃ d ∈ s.D, G.Adj v d
    · exact ⟨s, hdom⟩
    · push Not at hdom
      obtain ⟨v₀, hv₀D, hv₀_no⟩ := hdom
      -- Check if Rule 1 applies
      by_cases hR1 : ∃ u, u ∉ s.D ∧ (∃ d ∈ s.D, G.Adj u d) ∧ (∀ y ∈ s.I, ¬ G.Adj u y)
      · obtain ⟨u, huD, ⟨d, hdD, hadj_ud⟩, hnoI⟩ := hR1
        have hdnI : d ∉ s.I := fun h => hnoI d h hadj_ud
        let s' := stepRule1 s huD hdD hdnI hadj_ud.symm hnoI
        have hcard' : s'.D.card = s.D.card + 1 := Finset.card_insert_of_notMem huD
        have hle : s.D.card + 1 ≤ Fintype.card α := by
          rw [← hcard']; exact Finset.card_le_univ _
        exact ih (Fintype.card α - s'.D.card) (by omega) s' rfl
      · -- Rule 2: find `u ∉ s.D` adjacent to `s.D`, and `w ∉ s.D` adjacent to `u` with no neighbor in `s.D`
        push Not at hR1
        obtain ⟨p⟩ := h_conn s.root v₀
        have hfind : ∀ {a b : α} (q : G.Walk a b),
            (a ∈ s.D ∨ ∃ d ∈ s.D, G.Adj a d) →
            (b ∉ s.D ∧ ∀ d ∈ s.D, ¬ G.Adj b d) →
            ∃ u w, u ∉ s.D ∧ (∃ d ∈ s.D, G.Adj u d) ∧ w ∉ s.D ∧ (∀ d ∈ s.D, ¬ G.Adj w d) ∧
              G.Adj u w := by
          intro a b q ha hb
          induction q with
          | nil =>
            rcases ha with haD | ⟨d, hdD, hadj⟩
            · exact absurd haD hb.1
            · exact absurd hadj (hb.2 d hdD)
          | @cons x y _ hadj _ ihq =>
            by_cases hy : y ∈ s.D ∨ ∃ d ∈ s.D, G.Adj y d
            · exact ihq hy hb
            · push Not at hy
              have hxD : x ∉ s.D := fun h => hy.2 x h hadj.symm
              have hxnbr : ∃ d ∈ s.D, G.Adj x d := ha.resolve_left hxD
              exact ⟨x, y, hxD, hxnbr, hy.1, hy.2, hadj⟩
        obtain ⟨u, w, huD, hunbr, hwD, hw_no, hadj_uw⟩ :=
          hfind p (Or.inl (s.hID s.hroot)) ⟨hv₀D, hv₀_no⟩
        obtain ⟨y, hyI, hadj_uy⟩ := hR1 u huD hunbr
        let s' := stepRule2 s hyI huD hwD hadj_uy.symm hadj_uw hw_no
        have huw : u ≠ w := hadj_uw.ne
        have hcard' : s'.D.card = s.D.card + 2 := by
          change (insert w (insert u s.D)).card = s.D.card + 2
          rw [Finset.card_insert_of_notMem (by simp [huw.symm, hwD]),
            Finset.card_insert_of_notMem huD]
        have hle : s.D.card + 2 ≤ Fintype.card α := by
          rw [← hcard']; exact Finset.card_le_univ _
        exact ih (Fintype.card α - s'.D.card) (by omega) s' rfl

/--
WOWII [Conjecture 6](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a connected graph `G` we have
`Ls(G) ≥ 1 + n(G) - m(G) - a(G)` where `a(G)` is defined via independent sets.
-/
theorem conjecture6 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :
    1 + (Fintype.card α : ℝ) - matchingNumber G - α(G) ≤ Ls G := by
  classical
  obtain ⟨s, hdom⟩ := exists_dominating_buildState h_conn
  have hI_le : (s.I.card : ℝ) ≤ (α(G) : ℝ) := by exact_mod_cast card_le_indepNum s.hI_indep
  have hcard_sdiff : (s.D \ s.I).card + s.I.card = s.D.card := Finset.card_sdiff_add_card_eq_card s.hID
  have hD_le_n : s.D.card ≤ Fintype.card α := Finset.card_le_univ _
  by_cases hD1 : s.D.card = 1
  · -- Single dominating vertex `s.root`: star spanning tree!
    have hD_eq : s.D = {s.root} := by
      have hsub : {s.root} ⊆ s.D := Finset.singleton_subset_iff.mpr (s.hID s.hroot)
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [hD1])).symm
    -- Pick any other vertex `v₁ ≠ s.root` (exists by Nontrivial α)
    obtain ⟨v₁, hv₁_ne⟩ := exists_ne s.root
    have hv₁_notD : v₁ ∉ s.D := by simp [hD_eq, hv₁_ne]
    have hadj_rv₁ : G.Adj s.root v₁ := by
      rcases hdom v₁ with h | ⟨d, hd, hadj⟩
      · exact absurd h hv₁_notD
      · rw [hD_eq, Finset.mem_singleton] at hd
        exact hd ▸ hadj.symm
    -- Matching of size 1: `{s(s.root, v₁)}`
    have hm1 : (1 : ℝ) ≤ matchingNumber G := by
      have hE : IsDisjointEdgeSet G {s(s.root, v₁)} := by
        refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
        · rw [Finset.mem_singleton.mp he]; exact hadj_rv₁
        · rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
          exact absurd rfl hne
      simpa using card_le_matchingNumber hE
    -- Independent set of size 1: `{s.root}`
    have ha1 : (1 : ℝ) ≤ (α(G) : ℝ) := by
      have : 1 ≤ s.I.card := Finset.card_pos.mpr ⟨s.root, s.hroot⟩
      exact le_trans (by exact_mod_cast this) hI_le
    -- Extend `s.T` by attaching all `x ∉ s.D` directly to `s.root` -> at least `n - 1` leaves!
    obtain ⟨T_full, hspan, htree, hdeg_out, _⟩ :=
      extend_tree_by_pendants s.T s.hTree s.D (s.hDT ▸ Set.Subset.rfl) (fun x hx => by
        have hxD : x ∉ s.D := fun h => hx (s.hDT ▸ h)
        rcases hdom x with h | ⟨d, hd, hadj⟩
        · exact absurd h hxD
        · exact ⟨d, hd, hadj.symm⟩)
    have hLs : ((Finset.univ \ s.D).card : ℝ) ≤ Ls G :=
      card_leaves_le_Ls T_full hspan htree (Finset.univ \ s.D) (fun v hv => by
        have hvD : v ∉ s.D := (Finset.mem_sdiff.mp hv).2
        exact hdeg_out v (fun h => hvD (Finset.mem_coe.mp (s.hDT.symm ▸ h))))
    have hcompl : (Finset.univ \ s.D).card = Fintype.card α - 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hD1]
    have hLs' : (Fintype.card α : ℝ) - 1 ≤ Ls G := by
      rw [hcompl] at hLs
      have h1le : 1 ≤ Fintype.card α := by omega
      rwa [Nat.cast_sub h1le, Nat.cast_one] at hLs
    linarith
  · -- Case `s.D.card ≥ 2`: pick vertex `z ∈ s.D` of maximum depth!
    have hD_ge2 : 2 ≤ s.D.card := by
      have h1 : 1 ≤ s.D.card := Finset.card_pos.mpr ⟨s.root, s.hID s.hroot⟩
      omega
    obtain ⟨z, hzD, hz_max⟩ := Finset.exists_max_image s.D s.depth ⟨s.root, s.hID s.hroot⟩
    -- `z ≠ s.root` (since `D` has another vertex with positive depth > 0 = depth root)
    have hz_ne_root : z ≠ s.root := by
      intro hzr
      have hother : ∃ v ∈ s.D, v ≠ s.root := by
        by_contra hall; push Not at hall
        have hsub : s.D ⊆ {s.root} := fun v hv => Finset.mem_singleton.mpr (hall v hv)
        have := Finset.card_le_card hsub
        simp at this; omega
      obtain ⟨v, hvD, hvr⟩ := hother
      have hpos := s.hdepth_pos v hvD hvr
      have hle := hz_max v hvD
      rw [hzr, s.hdepth_root] at hle
      omega
    -- `z ∈ s.I` (otherwise `child z ∈ D` would have strictly greater depth!)
    have hzI : z ∈ s.I := by
      by_contra hznI
      have hzDI : z ∈ s.D \ s.I := Finset.mem_sdiff.mpr ⟨hzD, hznI⟩
      have hcz_mem : s.child z ∈ s.D := s.hID (s.hchild_mem z hzDI)
      have hlt := s.hparent_lt (s.child z) hcz_mem (s.hchild_ne_root z hzDI)
      rw [s.hchild_parent z hzDI] at hlt
      have hle := hz_max (s.child z) hcz_mem
      omega
    -- `z` is a leaf of `s.T`: its only neighbor in `s.T` is `s.parent z`
    have hz_ns : s.T.neighborSet z = {s.parent z} := by
      ext y
      simp only [Subgraph.neighborSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [s.hT_adj_iff]
      constructor
      · rintro (⟨_, _, rfl⟩ | ⟨hyD, hyr, hpy⟩)
        · rfl
        · have hlt := s.hparent_lt y hyD hyr
          rw [← hpy] at hlt
          have hle := hz_max y hyD
          omega
      · rintro rfl
        exact Or.inl ⟨hzD, hz_ne_root, rfl⟩
    have hz_deg : s.T.degree z = 1 := by
      rw [subgraph_degree_eq_ncard, hz_ns, Set.ncard_singleton]
    -- Split into Case A (no private neighbor of z outside D) vs Case B (private neighbor x_z ∉ D)
    by_cases hpriv : ∃ x, x ∉ s.D ∧ ∀ d ∈ s.D.erase z, ¬ G.Adj x d
    · -- Case B: private neighbor `x ∉ D` adjacent to `z`; augment matching via `exists_matching_avoiding`!
      obtain ⟨x, hxD, hx_priv⟩ := hpriv
      have hadj_zx : G.Adj z x := by
        rcases hdom x with h | ⟨d, hdD, hadj⟩
        · exact absurd h hxD
        · by_cases hdz : d = z
          · exact hdz ▸ hadj.symm
          · exact absurd hadj (hx_priv d (Finset.mem_erase.mpr ⟨hdz, hdD⟩))
      obtain ⟨E, hE_m, hE_card, hE_cov, _⟩ := exists_matching_avoiding s (s.depth z) z hzI rfl
      have h_new_not_in : s(z, x) ∉ E := fun hmem =>
        (hE_cov s(z, x) hmem z (Sym2.mem_mk_left z x)).2 rfl
      have hE'_m : IsDisjointEdgeSet G (insert s(z, x) E) := by
        refine ⟨?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact hadj_zx
          · exact hE_m.1 e he'
        · intro e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩
          rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact hne rfl
          · rcases Sym2.mem_iff.mp hv1 with hvz | hvx
            · exact (hE_cov e₂ he₂' z (hvz ▸ hv2)).2 rfl
            · exact hxD (hE_cov e₂ he₂' x (hvx ▸ hv2)).1
          · rcases Sym2.mem_iff.mp hv2 with hvz | hvx
            · exact (hE_cov e₁ he₁' z (hvz ▸ hv1)).2 rfl
            · exact hxD (hE_cov e₁ he₁' x (hvx ▸ hv1)).1
          · exact hE_m.2 e₁ he₁' e₂ he₂' hne v ⟨hv1, hv2⟩
      have hm_le : ((s.D \ s.I).card + 1 : ℝ) ≤ matchingNumber G := by
        have h := card_le_matchingNumber hE'_m
        rw [Finset.card_insert_of_notMem h_new_not_in, hE_card] at h
        exact_mod_cast h
      -- Extend `s.T` to a spanning tree with all of `V \ D` as leaves!
      obtain ⟨T_full, hspan, htree, hdeg_out, _⟩ :=
        extend_tree_by_pendants s.T s.hTree s.D (s.hDT ▸ Set.Subset.rfl) (fun y hy => by
          have hyD : y ∉ s.D := fun h => hy (s.hDT ▸ h)
          rcases hdom y with h | ⟨d, hd, hadj⟩
          · exact absurd h hyD
          · exact ⟨d, hd, hadj.symm⟩)
      have hLs : ((Finset.univ \ s.D).card : ℝ) ≤ Ls G :=
        card_leaves_le_Ls T_full hspan htree (Finset.univ \ s.D) (fun v hv => by
          have hvD : v ∉ s.D := (Finset.mem_sdiff.mp hv).2
          exact hdeg_out v (fun h => hvD (Finset.mem_coe.mp (s.hDT.symm ▸ h))))
      have hcompl : ((Finset.univ \ s.D).card : ℝ) = (Fintype.card α : ℝ) - (s.D.card : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Nat.cast_sub hD_le_n]
      have hsumD : ((s.D \ s.I).card : ℝ) + (s.I.card : ℝ) = (s.D.card : ℝ) := by
        exact_mod_cast hcard_sdiff
      linarith
    · -- Case A: every `x ∉ D` has a neighbor in `D.erase z`; attach all `V \ D` to `D.erase z` so `z` stays a leaf!
      push Not at hpriv
      obtain ⟨E, hE_m, hE_card, _, _⟩ := exists_matching_avoiding s (s.depth z) z hzI rfl
      have hm_le : ((s.D \ s.I).card : ℝ) ≤ matchingNumber G := by
        have h := card_le_matchingNumber hE_m
        rwa [hE_card] at h
      obtain ⟨T_full, hspan, htree, hdeg_out, hdeg_keep⟩ :=
        extend_tree_by_pendants s.T s.hTree (s.D.erase z)
          (fun v hv => s.hDT ▸ Finset.mem_of_mem_erase hv)
          (fun x hx => by
            have hxD : x ∉ s.D := fun h => hx (s.hDT ▸ h)
            obtain ⟨d, hd, hadj⟩ := hpriv x hxD
            exact ⟨d, hd, hadj.symm⟩)
      have hz_leaf : T_full.degree z = 1 := by
        rw [hdeg_keep z (s.hDT ▸ hzD) (Finset.notMem_erase z s.D), hz_deg]
      have hLs : ((insert z (Finset.univ \ s.D)).card : ℝ) ≤ Ls G :=
        card_leaves_le_Ls T_full hspan htree (insert z (Finset.univ \ s.D)) (fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hz_leaf
          · have hvD : v ∉ s.D := (Finset.mem_sdiff.mp hv').2
            exact hdeg_out v (fun h => hvD (Finset.mem_coe.mp (s.hDT.symm ▸ h))))
      have hz_not_compl : z ∉ Finset.univ \ s.D := by simp [hzD]
      have hcompl : ((insert z (Finset.univ \ s.D)).card : ℝ) =
          (Fintype.card α : ℝ) - (s.D.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hz_not_compl,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub hD_le_n]
      have hsumD : ((s.D \ s.I).card : ℝ) + (s.I.card : ℝ) = (s.D.card : ℝ) := by
        exact_mod_cast hcard_sdiff
      linarith

end WrittenOnTheWallII.GraphConjecture6

#print axioms WrittenOnTheWallII.GraphConjecture6.conjecture6
