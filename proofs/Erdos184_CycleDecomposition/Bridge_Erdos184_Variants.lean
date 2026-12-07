import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import OAI.Combinatorics.CycleDecomposition.Main

/-!
# Certified Cross-Repo Bridge: Erdős–Gallai Cycle Decomposition Variants (`Erdos184`)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/184.lean`):
  - `Erdos184.erdos_184.variants.n_log_n` (`@[category research solved, AMS 5]`, unlinked `sorry`)
  - `Erdos184.erdos_184.variants.bucic_montgomery` (`@[category research solved, AMS 5]`, unlinked `sorry`)
  - `Erdos184.erdos_184.variants.conlon_fox_sudakov` (`@[category research solved, AMS 5]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/CycleDecomposition/Main.lean`):
  - `OAI.ErdosGallai.erdos_gallai : OAI.ErdosGallai.MainStatement`
-/

namespace LeanHarvest.Erdos184VariantsBridge

open Filter SimpleGraph
open scoped Classical

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean`. -/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

/-- Verbatim from `FormalConjecturesForMathlib/Analysis/SpecialFunctions/Log/Basic.lean`. -/
noncomputable def iteratedLog (x : ℝ) : ℕ :=
  sInf { (n : ℕ) | Real.log^[n] x ≤ 1 }

/-- Verbatim from `FormalConjectures/ErdosProblems/184.lean`. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

section GraphTransport

variable {V : Type*}

/-- Construct the single-edge subgraph of `G` from an edge `e ∈ G.edgeSet`. -/
noncomputable def singleEdgeSubgraph (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    G.Subgraph where
  verts := {v | v ∈ e}
  Adj u w := s(u, w) = e
  adj_sub {u w} h := by
    rw [← SimpleGraph.mem_edgeSet, h]
    exact he
  edge_vert {u w} h := by
    change u ∈ e
    rw [← h]
    exact Sym2.mem_mk_left u w
  symm := ⟨fun _ _ h => by
    rw [Sym2.eq_swap]
    exact h⟩

lemma singleEdgeSubgraph_edgeSet (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (singleEdgeSubgraph G e he).edgeSet = {e} := by
  ext x
  induction x using Sym2.ind with | _ u w =>
    simp [singleEdgeSubgraph, SimpleGraph.Subgraph.mem_edgeSet]

lemma singleEdgeSubgraph_isCycleOrEdge [Fintype V] (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    IsCycleOrEdge (singleEdgeSubgraph G e he).coe := by
  right
  induction e using Sym2.ind with | _ u w =>
    have huv : G.Adj u w := he
    let u' : (singleEdgeSubgraph G s(u, w) he).verts := ⟨u, by simp [singleEdgeSubgraph]⟩
    let w' : (singleEdgeSubgraph G s(u, w) he).verts := ⟨w, by simp [singleEdgeSubgraph]⟩
    have hedge : (singleEdgeSubgraph G s(u, w) he).coe.edgeFinset = {s(u', w')} := by
      ext x
      induction x using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton]
        constructor
        · intro hab
          change s(a.1, b.1) = s(u, w) at hab
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have ha' : a = u' := Subtype.ext ha
            have hb' : b = w' := Subtype.ext hb
            subst ha'; subst hb'; rfl
          · have ha' : a = w' := Subtype.ext ha
            have hb' : b = u' := Subtype.ext hb
            subst ha'; subst hb'; exact Sym2.eq_swap
        · intro hx
          rw [Sym2.eq_iff] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
    convert Finset.card_singleton s(u', w') using 1
    exact congrArg Finset.card (by convert hedge)

/-- Subgraph associated to a cycle walk `p : G.Walk v v`. -/
def cycleSubgraph (G : SimpleGraph V) {v : V} (p : G.Walk v v) : G.Subgraph where
  verts := {u | u ∈ p.support}
  Adj u w := s(u, w) ∈ p.edgeSet
  adj_sub {u w} h := p.edges_subset_edgeSet h
  edge_vert {u w} h := by
    exact p.fst_mem_support_of_mem_edges h
  symm := ⟨fun _ _ h => by
    simpa [Sym2.eq_swap] using h⟩

lemma cycleSubgraph_edgeSet (G : SimpleGraph V) {v : V} (p : G.Walk v v) :
    (cycleSubgraph G p).edgeSet = p.edgeSet := by
  ext x
  induction x using Sym2.ind with | _ u w =>
    simp [cycleSubgraph, SimpleGraph.Subgraph.mem_edgeSet]

/-- Auxiliary lemma: every vertex in a walk's support is reachable in `cycleSubgraph` from `v`. -/
lemma walk_reachable_in_cycleSubgraph {G : SimpleGraph V} {v : V} (p : G.Walk v v) :
    ∀ u : (cycleSubgraph G p).verts,
      (cycleSubgraph G p).coe.Reachable ⟨v, p.start_mem_support⟩ u := by
  have hgen : ∀ {a b : V} (q : G.Walk a b)
      (hsub : ∀ e ∈ q.edges, e ∈ p.edgeSet)
      (hverts : ∀ x ∈ q.support, x ∈ p.support),
      ∀ u, (hu : u ∈ q.support) →
        (cycleSubgraph G p).coe.Reachable
          ⟨a, hverts a q.start_mem_support⟩ ⟨u, hverts u hu⟩ := by
    intro a b q
    induction q with
    | nil =>
      intro _ hverts u hu
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
      subst hu
      exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy rest ih =>
      intro hsub hverts u hu
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · exact SimpleGraph.Reachable.refl _
      · have hadj : (cycleSubgraph G p).coe.Adj
            ⟨x, hverts x (by simp)⟩ ⟨y, hverts y (by simp)⟩ :=
          hsub s(x, y) (by simp)
        have hreach := ih
          (fun e he => hsub e (by simp [he]))
          (fun w hw => hverts w (by simp [hw]))
          u hrest
        exact hadj.reachable.trans hreach
  intro ⟨u, hu⟩
  exact hgen p (fun e he => he) (fun x hx => hx) u hu

/-- In a cycle walk `p : G.Walk v v`, the subgraph `cycleSubgraph G p` is connected and 2-regular. -/
lemma cycleSubgraph_isCycleOrEdge [Fintype V] {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) :
    IsCycleOrEdge (cycleSubgraph G p).coe := by
  left
  refine ⟨?_, ?_⟩
  · have : Nonempty (cycleSubgraph G p).verts := ⟨⟨v, p.start_mem_support⟩⟩
    exact SimpleGraph.Connected.mk fun x y =>
      (walk_reachable_in_cycleSubgraph p x).symm.trans (walk_reachable_in_cycleSubgraph p y)
  · -- Every vertex in `p.support` has degree 2 in `cycleSubgraph G p`.
    intro ⟨u, hu⟩
    -- Rotate the cycle `p` to start at `u`.
    let q := p.rotate u hu
    have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_rotate hu).mpr hp
    have hq_edges : q.edgeSet = p.edgeSet := by
      ext e
      simp only [SimpleGraph.Walk.mem_edgeSet]
      exact (SimpleGraph.Walk.rotate_edges p u hu).mem_iff
    -- Since `q : G.Walk u u` is a cycle, `q` has length ≥ 3, so `q = cons h1 (cons h2 rest)`
    -- and its unique two neighbors in `q.edgeSet` are the second vertex and the penultimate vertex.
    cases hq_def : q with
    | nil =>
      rw [hq_def] at hq
      exact (hq.ne_nil rfl).elim
    | @cons _ w _ huw q1 =>
      -- Let `z` be `q.reverse`'s second vertex.
      have hq_rev : q.reverse.IsCycle := hq.reverse
      cases hqr_def : q.reverse with
      | nil =>
        rw [hqr_def] at hq_rev
        exact (hq_rev.ne_nil rfl).elim
      | @cons _ z _ huz q2 =>
        have hw_mem : w ∈ p.support := by
          have : w ∈ q.support := by rw [hq_def]; simp
          exact (SimpleGraph.Walk.mem_support_rotate_iff p u hu).mp this
        have hz_mem : z ∈ p.support := by
          have : z ∈ q.reverse.support := by rw [hqr_def]; simp
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact (SimpleGraph.Walk.mem_support_rotate_iff p u hu).mp this
        let w' : (cycleSubgraph G p).verts := ⟨w, hw_mem⟩
        let z' : (cycleSubgraph G p).verts := ⟨z, hz_mem⟩
        -- Show `w' ≠ z'` because `q.length ≥ 3` and `q.edges.Nodup`.
        have hwz : w' ≠ z' := by
          intro hEq
          have hwz_val : w = z := congrArg Subtype.val hEq
          subst hwz_val
          -- `s(u, w)` appears at the start of `q` and at the end of `q` (start of `q.reverse`).
          have hnodup : q.edges.Nodup := hq.edges_nodup
          have hlen : 3 ≤ q.length := hq.three_le_length
          rw [hq_def] at hnodup hlen
          have hrev_eq : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
          rw [hqr_def] at hrev_eq
          rw [hq_def] at hrev_eq
          simp only [SimpleGraph.Walk.edges_cons, List.reverse_cons] at hrev_eq
          -- `q1.edges` is nonempty since `q.length ≥ 3` implies `q1.length ≥ 2`.
          have hq1_edges_len : 2 ≤ q1.edges.length := by
            rw [SimpleGraph.Walk.length_edges]
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          -- `s(u, w) :: q2.edges = q1.edges.reverse ++ [s(u, w)]`, so `s(u, w) ∈ q1.edges.reverse`,
          -- hence `s(u, w) ∈ q1.edges`, contradicting `hnodup : (s(u, w) :: q1.edges).Nodup`.
          have hmem_rev : s(u, w) ∈ q1.edges.reverse := by
            cases hrev : q1.edges.reverse with
            | nil =>
              have := congrArg List.length hrev
              rw [List.length_reverse, List.length_nil] at this
              omega
            | cons a as =>
              rw [hrev] at hrev_eq
              simp only [List.cons_append, List.cons.injEq] at hrev_eq
              rw [← hrev_eq.1]
              exact List.mem_cons_self
          have hmem_q1 : s(u, w) ∈ q1.edges := List.mem_reverse.mp hmem_rev
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          exact hnodup.1 hmem_q1
        -- Show the neighbor finset of `⟨u, hu⟩` in `(cycleSubgraph G p).coe` is `{w', z'}`.
        have hnbr : (cycleSubgraph G p).coe.neighborFinset ⟨u, hu⟩ = {w', z'} := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hadj
            change s(u, y.1) ∈ p.edgeSet at hadj
            rw [← hq_edges] at hadj
            -- `s(u, y.1) ∈ q.edges`, and `u` appears in `q.support` ONLY at the start and end
            -- (since `q.support.tail.Nodup` and `q.support = u :: q1.support` with `u` only at the end of `q1.support`).
            have hmem : s(u, y.1) ∈ q.edges := hadj
            -- Write `q.edges` as `s(u, w) :: q1.edges`.
            rw [hq_def, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem1
            · left
              apply Subtype.ext
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨huy, _⟩
              · rfl
              · exact (huw.ne huy).elim
            · right
              -- `s(u, y.1) ∈ q1.edges`, so `s(u, y.1) ∈ q1.reverse.edges`, and `q.reverse = cons huz q2`
              -- where `q.edges.reverse = s(u, z) :: q2.edges`.
              -- Even better: `q.support.tail = q1.support` is `Nodup`, and `u` is the LAST element of `q1.support`!
              -- If `s(u, y.1) ∈ q1.edges`, look at `q1.reverse : G.Walk u w`.
              -- Since `q1.reverse.support = q1.support.reverse` is `Nodup` and starts with `u`,
              -- the ONLY edge of `q1.reverse` incident to `u` is its FIRST edge!
              have hq1_nodup : q1.support.Nodup := by
                have := hq.support_nodup
                rw [hq_def, SimpleGraph.Walk.support_cons, List.tail_cons] at this
                exact this
              have hq1r_nodup : q1.reverse.support.Nodup := by
                rw [SimpleGraph.Walk.support_reverse]
                exact List.nodup_reverse.mpr hq1_nodup
              have hmem1r : s(u, y.1) ∈ q1.reverse.edges := by
                rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
                exact hmem1
              -- Note `q.reverse = q1.reverse.append (Walk.cons huw.symm Walk.nil)`?
              -- Let's directly destruct `q1.reverse : G.Walk u w`!
              cases hq1r : q1.reverse with
              | nil =>
                rw [hq1r] at hmem1r
                simp at hmem1r
              | @cons _ z0 _ huz0 q1r_tail =>
                -- Show `z0 = z` by comparing `q.reverse` and `q1.reverse`!
                have hz0 : z0 = z := by
                  have hqr_eq : q.reverse = (q1.reverse).append (SimpleGraph.Walk.cons huw.symm SimpleGraph.Walk.nil) := by
                    rw [hq_def, SimpleGraph.Walk.reverse_cons]
                  rw [hq1r, SimpleGraph.Walk.cons_append] at hqr_eq
                  rw [hqr_def] at hqr_eq
                  cases hqr_eq
                  rfl
                subst hz0
                rw [hq1r, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem1r
                rcases hmem1r with heq2 | hmem_tail
                · apply Subtype.ext
                  rw [Sym2.eq_iff] at heq2
                  rcases heq2 with ⟨_, rfl⟩ | ⟨huy, _⟩
                  · rfl
                  · exact (huz0.ne huy).elim
                · exfalso
                  have hu_tail : u ∈ q1r_tail.support :=
                    q1r_tail.fst_mem_support_of_mem_edges hmem_tail
                  rw [hq1r, SimpleGraph.Walk.support_cons, List.nodup_cons] at hq1r_nodup
                  exact hq1r_nodup.1 hu_tail
          · rintro (rfl | rfl)
            · change s(u, w) ∈ p.edgeSet
              rw [← hq_edges, hq_def]
              simp
            · change s(u, z) ∈ p.edgeSet
              rw [← hq_edges, ← SimpleGraph.Walk.edgeSet_reverse, hqr_def]
              simp
        rw [SimpleGraph.degree]
        convert Finset.card_pair hwz using 1
        exact congrArg Finset.card (by convert hnbr)

/-- Transport `OAI.ErdosGallai.erdos_gallai` to any finite type `V : Type*` in the exact
`FormalConjectures` `SimpleGraph.Subgraph` decomposition interface. -/
theorem erdos_184_linear :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨C, hCpos, hEG⟩ := OAI.ErdosGallai.erdos_gallai
  refine ⟨C, hCpos, ?_⟩
  intro V _ _ G
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G' ≃g G :=
    { toEquiv := e.symm
      map_rel_iff' := by intro a b; rfl }
  obtain ⟨k, ⟨parts, hparts, hdisj, hcover⟩, hk⟩ := hEG n G'
  -- Map each part `parts i` to a `G.Subgraph` whose `edgeSet` equals `Sym2.map iso '' parts i`.
  have hbuild : ∀ i : Fin k, ∃ H : G.Subgraph,
      IsCycleOrEdge H.coe ∧ H.edgeSet = Sym2.map iso '' parts i := by
    intro i
    rcases hparts i with ⟨v, p, hp, hpeq⟩ | ⟨ed, hed, hedeq⟩
    · refine ⟨cycleSubgraph G (p.map iso.toHom),
        cycleSubgraph_isCycleOrEdge (p.map iso.toHom) (hp.map iso.injective), ?_⟩
      rw [cycleSubgraph_edgeSet, SimpleGraph.Walk.edgeSet_map, hpeq]
      rfl
    · have hed' : Sym2.map iso ed ∈ G.edgeSet := by
        induction ed using Sym2.ind with | _ a b =>
          exact iso.toHom.map_adj hed
      refine ⟨singleEdgeSubgraph G (Sym2.map iso ed) hed',
        singleEdgeSubgraph_isCycleOrEdge G (Sym2.map iso ed) hed', ?_⟩
      rw [singleEdgeSubgraph_edgeSet, hedeq, Set.image_singleton]
  choose H hH_type hH_edges using hbuild
  let D : Finset G.Subgraph := Finset.univ.image H
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact hH_type i
  · intro X hX Y hY hXY
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
    have hij : i ≠ j := fun h => hXY (by rw [h])
    change Disjoint (H i).edgeSet (H j).edgeSet
    rw [hH_edges i, hH_edges j]
    exact Set.disjoint_image_of_injective (Sym2.map.injective iso.injective) (hdisj hij)
  · ext ed
    simp only [Set.mem_iUnion, D, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, ⟨i, rfl⟩, hed⟩
      rw [hH_edges i] at hed
      obtain ⟨ed', hed', rfl⟩ := hed
      have hed'_mem : ed' ∈ G'.edgeSet := by
        rw [← hcover]
        exact Set.mem_iUnion.mpr ⟨i, hed'⟩
      induction ed' using Sym2.ind with | _ a b =>
        exact iso.toHom.map_adj hed'_mem
    · intro hed
      let ed' : Sym2 (Fin n) := Sym2.map iso.symm ed
      have hed'_mem : ed' ∈ G'.edgeSet := by
        induction ed using Sym2.ind with | _ a b =>
          exact iso.symm.toHom.map_adj hed
      rw [← hcover] at hed'_mem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hed'_mem
      refine ⟨H i, ⟨i, rfl⟩, ?_⟩
      rw [hH_edges i]
      refine ⟨ed', hi, ?_⟩
      change Sym2.map iso (Sym2.map iso.symm ed) = ed
      rw [Sym2.map_map]
      simp
  · calc
      (D.card : ℝ) ≤ ((Finset.univ : Finset (Fin k)).card : ℝ) :=
        Nat.cast_le.mpr Finset.card_image_le
      _ = (k : ℝ) := by simp
      _ ≤ C * (n : ℝ) := hk

end GraphTransport

lemma one_le_iteratedLog_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ iteratedLog (n : ℝ) := by
  have hex : ∃ m : ℕ, Real.log^[m] (n : ℝ) ≤ 1 := by
    have hstep : ∀ m : ℕ, (∀ j < m, 1 < Real.log^[j] (n : ℝ)) →
        Real.log^[m] (n : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hall
        have hm := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        have hpos : 0 < Real.log^[m] (n : ℝ) := by
          linarith [hall m (Nat.lt_succ_self m)]
        rw [Function.iterate_succ_apply']
        have hlog : Real.log (Real.log^[m] (n : ℝ)) ≤ Real.log^[m] (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hpos
        push_cast
        linarith
    by_contra hno
    push Not at hno
    have hle := hstep n (fun j _ => hno j)
    have hgt := hno n
    linarith
  have hmem : iteratedLog (n : ℝ) ∈ { m : ℕ | Real.log^[m] (n : ℝ) ≤ 1 } :=
    Nat.sInf_mem hex
  by_contra hlt
  have hzero : iteratedLog (n : ℝ) = 0 := by omega
  rw [hzero] at hmem
  simp only [Set.mem_ofPred_eq, Function.iterate_zero_apply] at hmem
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Certified proof of `Erdos184.erdos_184.variants.n_log_n`. -/
theorem erdos_184_variants_n_log_n :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hCpos, hlin⟩ := erdos_184_linear
  refine ⟨fun n => C * (n : ℝ), ?_, fun G => hlin G⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hn0 : (0 : ℝ) ≤ n := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg hCpos.le hn0),
      Real.norm_of_nonneg (mul_nonneg hn0 (by linarith))]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hn0 hlog) hCpos.le

/-- Certified proof of `Erdos184.erdos_184.variants.bucic_montgomery`. -/
theorem erdos_184_variants_bucic_montgomery :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ) * (iteratedLog (n : ℝ) : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hCpos, hlin⟩ := erdos_184_linear
  refine ⟨fun n => C * (n : ℝ), ?_, fun G => hlin G⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hit : (1 : ℝ) ≤ (iteratedLog (n : ℝ) : ℝ) := by
    exact_mod_cast one_le_iteratedLog_of_two_le hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.norm_of_nonneg (mul_nonneg hCpos.le hn0),
      Real.norm_of_nonneg (mul_nonneg hn0 (by linarith))]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hn0 hit) hCpos.le

/-- Certified proof of `Erdos184.erdos_184.variants.conlon_fox_sudakov`. -/
theorem erdos_184_variants_conlon_fox_sudakov :
    ∀ ε > 0, ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (G.minDegree : ℝ) ≥ ε * (Fintype.card V : ℝ) →
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  intro _ _
  obtain ⟨C, hCpos, hlin⟩ := erdos_184_linear
  refine ⟨fun n => C * (n : ℝ), ?_, fun G _ => hlin G⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards with n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.norm_of_nonneg (mul_nonneg hCpos.le hn0), Real.norm_of_nonneg hn0]

end LeanHarvest.Erdos184VariantsBridge

#print axioms LeanHarvest.Erdos184VariantsBridge.erdos_184_linear
#print axioms LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_n_log_n
#print axioms LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_bucic_montgomery
#print axioms LeanHarvest.Erdos184VariantsBridge.erdos_184_variants_conlon_fox_sudakov
