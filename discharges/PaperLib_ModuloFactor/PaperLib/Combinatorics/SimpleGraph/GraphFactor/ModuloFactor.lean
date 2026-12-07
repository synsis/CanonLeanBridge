module

public import PaperLib.Combinatorics.SimpleGraph.ConnectivityDensity
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.GraphFactor.ModuloOrientation
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Modulo-`2k` Graph Factors, `k`-Divisible Subgraphs, and Thomassen's Theorem

This module develops $k$-divisible subgraphs, parity spanning subgraphs ($k = 1$) via spanning
trees, hypothesis-sharpness counterexamples, and Thomassen's modulo-$2k$ graph factor theorem:

1. **`k`-divisible subgraphs (`PaperLib.SimpleGraph.IsKDivisible`,
   `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`)**:
   - `IsKDivisible G k` asserts that every vertex has finite neighborhood divisible by `k`, with
     finite-degree equivalence, isomorphism invariance, and `Subgraph` characterization.
   - `HasNonemptyKDivisibleSubgraph G k` asserts existence of a nonempty (`H ≠ ⊥`, i.e., having at
     least one edge) `k`-divisible spanning subgraph `H ≤ G`, with monotonicity, embedding
     pushforward, isomorphism invariance, and equivalence with `G.Subgraph` witnesses having
     nonempty edge set.
2. **Unmarked base case (`k = 1`) and sharpness witnesses (under standard Lean axioms)**:
   - `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_connected`: every finite connected
     simple graph of even order has a spanning subgraph in which every vertex has odd degree
     (keeping precisely those spanning-tree edges whose fundamental cut splits `V` into two odd
     sets).
   - `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_isEdgeConnected`: handles the
     `k = 1` case of Thomassen's theorem unconditionally (`5`-edge-connected even-order graphs, also
     `V = ∅`).
   - Sharpness counterexamples: `⊤ : SimpleGraph (Fin 7)` (`6`-edge-connected, odd order) admits no
     all-odd-degree spanning subgraph; `starGraph ⟨0, _⟩ : SimpleGraph (Fin (2 * k))` (even order,
     connected) admits no `k mod 2k` spanning subgraph for `k ≥ 2`;
     `completeBipartiteGraph (Fin k) (Fin k)` has a nonempty `k`-divisible subgraph for `k ≥ 1`;
     `starGraph ⟨0, _⟩ : SimpleGraph (Fin k)` has none for `k ≥ 2`.
3. **Thomassen's modulo-factor theorem and Botler–Colucci–Kohayakawa edge bound (proved
   unconditionally under standard Lean axioms)**:
   - `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected`:
     Thomassen (2014), Theorem 3 — for `k ≥ 1`, every `(12k - 7)`-edge-connected finite graph of
     even order has a spanning subgraph in which every vertex has degree congruent to `k (mod 2k)`,
     proved via max-cut bipartite halving (`ConnectivityDensity`) and the all-parity
     `(3m - 3)`-edge-connected modulo-`m` orientation theorem (`ModuloOrientation`).
   - `PaperLib.SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph`:
     combining Mader's density theorem (`ConnectivityDensity`) with Thomassen's theorem proves that
     any nonempty finite graph with no nonempty `k`-divisible subgraph has strictly fewer than
     `2 * (12 * k - 6) * Fintype.card V` edges.

## Main declarations

- `PaperLib.SimpleGraph.IsKDivisible`, `PaperLib.SimpleGraph.isKDivisible_iff_degree`
- `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`,
  `PaperLib.SimpleGraph.hasNonemptyKDivisibleSubgraph_iff_exists_subgraph`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_connected`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_isEdgeConnected`
- `PaperLib.SimpleGraph.not_exists_subgraph_degree_modEq_top_fin_seven`
- `PaperLib.SimpleGraph.not_exists_subgraph_degree_modEq_starGraph_two_mul`
- `PaperLib.SimpleGraph.hasNonemptyKDivisibleSubgraph_completeBipartiteGraph_self`
- `PaperLib.SimpleGraph.not_hasNonemptyKDivisibleSubgraph_starGraph`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected_fintype`
- `PaperLib.SimpleGraph.exists_nonempty_kDivisible_subgraph_of_two_mul_le`
- `PaperLib.SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph`
-/

public section

open Finset

universe u

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section KDivisible

variable {V W : Type*}

/-- A simple graph `G` is *`k`-divisible* if every vertex `v : V` has finite neighborhood of
cardinality divisible by `k`. -/
@[expose] def IsKDivisible (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.IsKDivisible`. -/
lemma isKDivisible_def (G : SimpleGraph V) (k : ℕ) :
    IsKDivisible G k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsKDivisible`. -/
@[grind =]
theorem isKDivisible_iff {G : SimpleGraph V} {k : ℕ} :
    IsKDivisible G k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  Iff.rfl

/-- On a finite simple graph with decidable adjacency, `IsKDivisible G k` holds iff `k` divides
`G.degree v` for every vertex `v : V`. -/
theorem isKDivisible_iff_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    IsKDivisible G k ↔ ∀ v : V, k ∣ G.degree v := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ⟨Set.toFinite _, ?_⟩⟩
  · have hd := (h v).2
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hd
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact h v

/-- The edgeless graph `⊥` is `k`-divisible for every `k : ℕ`. -/
theorem isKDivisible_bot (k : ℕ) : IsKDivisible (⊥ : SimpleGraph V) k := fun _ ↦
  ⟨Set.finite_empty, by simp⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsKDivisible`. -/
theorem Iso.isKDivisible_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    IsKDivisible G k ↔ IsKDivisible H k := by
  have hncard : ∀ v : V, (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard ∧
      ((H.neighborSet (φ v)).Finite ↔ (G.neighborSet v).Finite) := fun v ↦ by
    have himg : φ '' G.neighborSet v = H.neighborSet (φ v) := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact φ.map_rel_iff.mpr hu
      · intro hw
        refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
        exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hw)
    rw [← himg, Set.ncard_image_of_injective _ φ.injective,
      Set.finite_image_iff φ.injective.injOn]
    exact ⟨rfl, Iff.rfl⟩
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    obtain ⟨hfin, hdvd⟩ := h v
    exact ⟨(hncard v).2.mpr hfin, (hncard v).1 ▸ hdvd⟩
  · obtain ⟨hfin, hdvd⟩ := h (φ v)
    exact ⟨(hncard v).2.mp hfin, (hncard v).1 ▸ hdvd⟩

/-- A simple graph `G` *contains a nonempty `k`-divisible subgraph* if there exists a spanning
subgraph `H ≤ G` with at least one edge (`H ≠ ⊥`) such that `IsKDivisible H k`. -/
@[expose] def HasNonemptyKDivisibleSubgraph (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H ≠ ⊥ ∧ IsKDivisible H k

/-- Definitional expansion of `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
lemma hasNonemptyKDivisibleSubgraph_def (G : SimpleGraph V) (k : ℕ) :
    HasNonemptyKDivisibleSubgraph G k ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H ≠ ⊥ ∧ IsKDivisible H k :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
@[grind =]
theorem hasNonemptyKDivisibleSubgraph_iff {G : SimpleGraph V} {k : ℕ} :
    HasNonemptyKDivisibleSubgraph G k ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H ≠ ⊥ ∧ IsKDivisible H k :=
  Iff.rfl

/-- The edgeless graph `⊥` contains no nonempty `k`-divisible subgraph. -/
theorem not_hasNonemptyKDivisibleSubgraph_bot (k : ℕ) :
    ¬ HasNonemptyKDivisibleSubgraph (⊥ : SimpleGraph V) k := by
  rintro ⟨H, hle, hne, -⟩
  exact hne (le_antisymm hle bot_le)

/-- Monotonicity of `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph` under supergraphs. -/
theorem HasNonemptyKDivisibleSubgraph.mono {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (h : HasNonemptyKDivisibleSubgraph G₁ k) (h12 : G₁ ≤ G₂) :
    HasNonemptyKDivisibleSubgraph G₂ k :=
  let ⟨H, hle, hne, hdiv⟩ := h
  ⟨H, hle.trans h12, hne, hdiv⟩

/-- Graph embeddings preserve `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
theorem HasNonemptyKDivisibleSubgraph.of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {k : ℕ} (h : HasNonemptyKDivisibleSubgraph H k) :
    HasNonemptyKDivisibleSubgraph G k := by
  obtain ⟨K, hKH, hKne, hKdiv⟩ := h
  let K' : SimpleGraph V := K.map f.toEmbedding
  have hK'G : K' ≤ G := fun x y hxy ↦ by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (K.map_adj f.toEmbedding x y).mp hxy
    exact f.map_rel_iff.mpr (hKH huv)
  have hK'ne : K' ≠ ⊥ := by
    intro hbot
    apply hKne
    ext u v
    have : K'.Adj (f u) (f v) ↔ False := by simp [hbot]
    refine ⟨fun huv ↦ this.mp ((K.map_adj f.toEmbedding (f u) (f v)).mpr ⟨u, v, huv, rfl, rfl⟩),
      False.elim⟩
  refine ⟨K', hK'G, hK'ne, fun v ↦ ?_⟩
  by_cases hv : ∃ w : W, f w = v
  · obtain ⟨w, rfl⟩ := hv
    have himg : K'.neighborSet (f w) = f '' K.neighborSet w := by
      ext y
      simp only [mem_neighborSet, K', map_adj, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, hab, haw, rfl⟩
        exact ⟨b, (f.injective haw) ▸ hab, rfl⟩
      · rintro ⟨b, hwb, rfl⟩
        exact ⟨w, b, hwb, rfl, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ f.injective]
    exact ⟨(hKdiv w).1.image f, (hKdiv w).2⟩
  · have hempty : K'.neighborSet v = ∅ := by
      ext y
      simp only [mem_neighborSet, K', map_adj, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro a b _ hav _
      exact hv ⟨a, hav⟩
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
theorem Iso.hasNonemptyKDivisibleSubgraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {k : ℕ} :
    HasNonemptyKDivisibleSubgraph G k ↔ HasNonemptyKDivisibleSubgraph H k :=
  ⟨fun h ↦ h.of_embedding φ.toEmbedding, fun h ↦ h.of_embedding φ.symm.toEmbedding⟩

/-- Equivalence between `HasNonemptyKDivisibleSubgraph G k` and the existence of a `G.Subgraph`
with at least one edge whose vertex degrees inside the subgraph are all finite and divisible by
`k`. -/
theorem hasNonemptyKDivisibleSubgraph_iff_exists_subgraph {G : SimpleGraph V} {k : ℕ} :
    HasNonemptyKDivisibleSubgraph G k ↔
      ∃ J : G.Subgraph, J.verts.Nonempty ∧ J.coe.edgeSet.Nonempty ∧
        ∀ v ∈ J.verts, (J.neighborSet v).Finite ∧ k ∣ (J.neighborSet v).ncard := by
  constructor
  · rintro ⟨H, hHG, hHne, hHdiv⟩
    have hex : ∃ u v : V, H.Adj u v := by
      by_contra! hno
      apply hHne
      ext u v
      exact ⟨fun h ↦ (hno u v h).elim, False.elim⟩
    obtain ⟨u₀, v₀, huv₀⟩ := hex
    let J : G.Subgraph :=
      { verts := Set.univ
        Adj := H.Adj
        adj_sub := fun h ↦ hHG h
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := H.symm }
    refine ⟨J, ⟨u₀, Set.mem_univ u₀⟩, ⟨s(⟨u₀, Set.mem_univ u₀⟩, ⟨v₀, Set.mem_univ v₀⟩), huv₀⟩,
      fun v _ ↦ ?_⟩
    have hns : J.neighborSet v = H.neighborSet v := rfl
    rw [hns]
    exact hHdiv v
  · rintro ⟨J, -, ⟨e, he⟩, hJdiv⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      let H : SimpleGraph V :=
        { Adj := J.Adj
          symm := J.symm
          loopless := ⟨fun x hx ↦ G.loopless.irrefl x (J.adj_sub hx)⟩ }
      have hHG : H ≤ G := fun _ _ h ↦ J.adj_sub h
      have hHne : H ≠ ⊥ := fun hbot ↦ by
        have hadj : H.Adj u.1 v.1 := he
        simp [hbot] at hadj
      refine ⟨H, hHG, hHne, fun x ↦ ?_⟩
      by_cases hx : x ∈ J.verts
      · have hns : H.neighborSet x = J.neighborSet x := rfl
        rw [hns]
        exact hJdiv x hx
      · have hempty : H.neighborSet x = ∅ := by
          ext y
          exact ⟨fun h ↦ hx (J.edge_vert h), False.elim⟩
        rw [hempty]
        exact ⟨Set.finite_empty, by simp⟩

end KDivisible

section ParityBaseAndSharpness

variable {V : Type*}

private lemma odd_sum_iff_odd_card_filter {α : Type*} (s : Finset α) (f : α → ℕ) :
    Odd (∑ a ∈ s, f a) ↔ Odd #(s.filter fun a ↦ Odd (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hfa
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.odd_iff, Nat.odd_iff]
      rw [Nat.odd_iff, Nat.odd_iff] at ih
      have hfa' : f a % 2 = 1 := Nat.odd_iff.mp hfa
      have hsum : (f a + ∑ x ∈ s, f x) % 2 = (f a % 2 + (∑ a ∈ s, f a) % 2) % 2 :=
        Nat.add_mod _ _ _
      have hcard : (#(s.filter fun a ↦ Odd (f a)) + 1) % 2 =
          (#(s.filter fun a ↦ Odd (f a)) % 2 + 1) % 2 := Nat.add_mod _ _ _
      omega
    · rw [Nat.odd_iff, Nat.odd_iff]
      rw [Nat.odd_iff, Nat.odd_iff] at ih
      have hfa' : f a % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hfa)
      have hsum : (f a + ∑ x ∈ s, f x) % 2 = (f a % 2 + (∑ a ∈ s, f a) % 2) % 2 :=
        Nat.add_mod _ _ _
      omega

private lemma odd_edgeSide_comm [Fintype V] {T : SimpleGraph V}
    (hTtree : T.IsTree) (heven : Even (Fintype.card V)) {u v : V} (hadj : T.Adj u v) :
    Odd (T.edgeSide u v).card ↔ Odd (T.edgeSide v u).card := by
  classical
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hTtree.isAcyclic
  have hcompl : (T.edgeSide u v)ᶜ = T.edgeSide v u :=
    (hbr hadj).compl_edgeSide hTtree.connected.preconnected
  have hsum : (T.edgeSide u v).card + (T.edgeSide v u).card = Fintype.card V := by
    have := Finset.card_add_card_compl (T.edgeSide u v)
    rwa [hcompl] at this
  rcases heven with ⟨n, hn⟩
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-- **Spanning-tree parity-subgraph base case (`k = 1`)**: every finite connected simple graph of
even order admits a spanning subgraph `H ≤ G` in which every vertex has odd degree (`≡ 1 [MOD 2]`).
-/
theorem exists_subgraph_degree_modEq_one_of_connected [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (heven : Even (Fintype.card V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ 1 [MOD 2] := by
  classical
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hTtree.isAcyclic
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ T.Adj u v ∧ Odd (T.edgeSide u v).card
      symm := ⟨fun _ _ ⟨hadj, hodd⟩ ↦
        ⟨hadj.symm, (odd_edgeSide_comm hTtree heven hadj).mp hodd⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ ↦ T.loopless.irrefl u hadj⟩ }
  refine ⟨H, fun u v h ↦ hTG h.1, fun v ↦ ?_⟩
  have hpart : Finset.univ.erase v = (T.neighborFinset v).biUnion fun y ↦ T.edgeSide y v := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      mem_neighborFinset]
    refine ⟨fun hzv ↦ (hTtree.connected v z).exists_adj_mem_edgeSide hzv, ?_⟩
    rintro ⟨y, hvy, hzy⟩ rfl
    exact (hbr hvy.symm).notMem_edgeSide hzy
  have hdisj : ((T.neighborFinset v : Finset V) : Set V).PairwiseDisjoint
      (fun y ↦ T.edgeSide y v) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.mem_coe, mem_neighborFinset] at hy₁ hy₂
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨p₂⟩ := mem_edgeSide.mp hz₂
    have hy₂_mem : y₂ ∈ T.edgeSide y₁ v := by
      suffices key : ∀ {a b : V} (q : (T.deleteEdges {s(y₂, v)}).Walk a b),
          a ∈ T.edgeSide y₂ v → (b ∈ T.edgeSide y₁ v → a ∈ T.edgeSide y₁ v) from
        key p₂ (self_mem_edgeSide T y₂ v) hz₁
      intro a b q
      induction q with
      | nil => exact fun _ ↦ id
      | @cons a c b hadj q ih =>
        intro ha hb
        have hac_T : T.Adj a c := (deleteEdges_adj.mp hadj).1
        have hc : c ∈ T.edgeSide y₂ v :=
          mem_edgeSide.mpr ((mem_edgeSide.mp ha).trans hadj.reachable)
        have ha_ne : a ≠ v := fun h ↦ (hbr hy₂.symm).notMem_edgeSide (h ▸ ha)
        have hc_ne : c ≠ v := fun h ↦ (hbr hy₂.symm).notMem_edgeSide (h ▸ hc)
        exact (hac_T.mem_edgeSide_iff_of_ne ha_ne hc_ne).mpr (ih hc hb)
    exact (hbr hy₁.symm).notMem_edgeSide_of_adj hy₂ hne.symm hy₂_mem
  have hcard_sum : Fintype.card V - 1 = ∑ y ∈ T.neighborFinset v, (T.edgeSide y v).card := by
    have hcard_eq : (Finset.univ.erase v).card =
        ((T.neighborFinset v).biUnion fun y ↦ T.edgeSide y v).card :=
      congrArg Finset.card hpart
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Finset.card_biUnion hdisj] at hcard_eq
    exact hcard_eq
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hodd_sub : Odd (Fintype.card V - 1) := by
    rcases heven with ⟨n, hn⟩
    exact ⟨n - 1, by omega⟩
  have hodd_sum : Odd (∑ y ∈ T.neighborFinset v, (T.edgeSide y v).card) := by
    rwa [← hcard_sum]
  have hodd_filt : Odd #((T.neighborFinset v).filter fun y ↦ Odd (T.edgeSide y v).card) :=
    (odd_sum_iff_odd_card_filter (T.neighborFinset v) fun y ↦ (T.edgeSide y v).card).mp hodd_sum
  have hfilt_eq : (T.neighborFinset v).filter (fun y ↦ Odd (T.edgeSide y v).card) =
      H.neighborFinset v := by
    ext y
    simp only [Finset.mem_filter, mem_neighborFinset, H]
    exact ⟨fun ⟨hvy, hodd⟩ ↦ ⟨hvy, (odd_edgeSide_comm hTtree heven hvy).symm.mp hodd⟩,
      fun ⟨hvy, hodd⟩ ↦ ⟨hvy, (odd_edgeSide_comm hTtree heven hvy).mp hodd⟩⟩
  rw [hfilt_eq, card_neighborFinset_eq_degree] at hodd_filt
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, Nat.ModEq,
    Nat.odd_iff.mp hodd_filt]

/-- Unconditional `k = 1` case of Thomassen's modulo-factor theorem under standard Lean axioms:
any `5`-edge-connected finite graph of even order admits an all-odd-degree spanning subgraph. -/
theorem exists_subgraph_degree_modEq_one_of_isEdgeConnected [Finite V] (G : SimpleGraph V)
    (heven : Even (Nat.card V)) (hconn : G.IsEdgeConnected 5) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ 1 [MOD 2] := by
  cases isEmpty_or_nonempty V
  · exact ⟨⊥, bot_le, fun v ↦ isEmptyElim v⟩
  · have := Fintype.ofFinite V
    have hGconn : G.Connected := hconn.connected (by decide)
    rw [Nat.card_eq_fintype_card] at heven
    exact exists_subgraph_degree_modEq_one_of_connected G hGconn heven

/-- **Sharpness counterexample (necessity of even order)**: `⊤ : SimpleGraph (Fin 7)` is
`6`-edge-connected (hence `(12 * 1 - 7)`-edge-connected), yet has no spanning subgraph in which
every vertex has degree congruent to `1 [MOD 2]`. -/
theorem not_exists_subgraph_degree_modEq_top_fin_seven :
    (⊤ : SimpleGraph (Fin 7)).IsEdgeConnected 5 ∧
      ¬ ∃ H : SimpleGraph (Fin 7), H ≤ (⊤ : SimpleGraph (Fin 7)) ∧
        ∀ v : Fin 7, (H.neighborSet v).ncard ≡ 1 [MOD 2] := by
  classical
  refine ⟨?_, ?_⟩
  · refine isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr fun S hS hSc ↦ ?_
    have hle : S.card * Sᶜ.card ≤ ((⊤ : SimpleGraph (Fin 7)).edgeBoundaryFinset S).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxy)
        have hne : x ≠ y := fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx)
        rw [Finset.mem_coe, sym2_mem_edgeBoundaryFinset_iff]
        exact ⟨hne, Or.inl ⟨hx, Finset.mem_compl.mp hy⟩⟩
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact ((Finset.mem_compl.mp hy₁) hx₂).elim
    have hsum : S.card + Sᶜ.card = 7 := by simp
    have hpos₁ : 1 ≤ S.card := hS.card_pos
    have hpos₂ : 1 ≤ Sᶜ.card := hSc.card_pos
    have hmul : 5 ≤ S.card * Sᶜ.card := by nlinarith
    exact hmul.trans hle
  · rintro ⟨H, -, hmod⟩
    have hodd : ∀ v : Fin 7, H.degree v % 2 = 1 := fun v ↦ by
      have hm := hmod v
      rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
        Nat.ModEq] at hm
    have hsum_mod : (∑ v : Fin 7, H.degree v) % 2 = 1 := by
      have hodd_sum : Odd (∑ v : Fin 7, H.degree v) := by
        rw [odd_sum_iff_odd_card_filter]
        have hcard : #(Finset.univ.filter fun v : Fin 7 ↦ Odd (H.degree v)) = 7 := by
          rw [Finset.filter_true_of_mem fun v _ ↦ by
            have hm := hmod v
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
              Nat.ModEq] at hm
            exact Nat.odd_iff.mpr (by omega), Finset.card_univ, Fintype.card_fin]
        convert (by decide : Odd (7 : ℕ))
      exact Nat.odd_iff.mp hodd_sum
    have hhand := H.sum_degrees_eq_twice_card_edges
    omega

/-- **Sharpness counterexample (necessity of high edge-connectivity for `k ≥ 2`)**: for every
`k ≥ 2`, `starGraph ⟨0, _⟩ : SimpleGraph (Fin (2 * k))` is a connected even-order graph, yet has no
spanning subgraph in which every vertex has degree congruent to `k [MOD 2 * k]`. -/
theorem not_exists_subgraph_degree_modEq_starGraph_two_mul {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (⟨0, by omega⟩ : Fin (2 * k))).Connected ∧ Even (Fintype.card (Fin (2 * k))) ∧
      ¬ ∃ H : SimpleGraph (Fin (2 * k)), H ≤ starGraph (⟨0, by omega⟩ : Fin (2 * k)) ∧
        ∀ v : Fin (2 * k), (H.neighborSet v).ncard ≡ k [MOD 2 * k] := by
  classical
  let root : Fin (2 * k) := ⟨0, by omega⟩
  let G := starGraph root
  refine ⟨?_, ?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨root, fun w ↦ ?_⟩
    by_cases hw : w = root
    · exact hw ▸ Reachable.rfl
    · exact (starGraph_adj.mpr ⟨Ne.symm hw, Or.inl rfl⟩).reachable
  · rw [Fintype.card_fin]
    exact ⟨k, two_mul k⟩
  · rintro ⟨H, hHG, hmod⟩
    let leaf : Fin (2 * k) := ⟨1, by omega⟩
    have hleaf_ne : leaf ≠ root := fun h ↦ by
      have := congrArg Fin.val h
      simp [leaf, root] at this
    have hdeg_le : H.degree leaf ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (t := G.neighborFinset leaf) fun w hw ↦ ?_).trans ?_
      · exact (mem_neighborFinset G leaf w).mpr (hHG ((mem_neighborFinset H leaf w).mp hw))
      · rw [card_neighborFinset_eq_degree, degree_starGraph_of_ne_center hleaf_ne]
    have hm := hmod leaf
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : H.degree leaf < 2 * k),
      Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hm
    omega

/-- Positive `IsKDivisible` witness: for `k ≥ 1`, `completeBipartiteGraph (Fin k) (Fin k)`
contains a nonempty `k`-divisible subgraph (itself). -/
theorem hasNonemptyKDivisibleSubgraph_completeBipartiteGraph_self {k : ℕ} (hk : 1 ≤ k) :
    HasNonemptyKDivisibleSubgraph (completeBipartiteGraph (Fin k) (Fin k)) k := by
  classical
  let G := completeBipartiteGraph (Fin k) (Fin k)
  let z : Fin k := ⟨0, hk⟩
  have hne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (Sum.inl z) (Sum.inr z) := by simp [G]
    simp [hbot] at hadj
  refine ⟨G, le_rfl, hne, isKDivisible_iff_degree.mpr fun v ↦ ?_⟩
  have hdeg : G.degree v = k := by
    rw [← card_neighborFinset_eq_degree]
    cases v with
    | inl i =>
      have hbij : G.neighborFinset (Sum.inl i) =
          (Finset.univ : Finset (Fin k)).map Function.Embedding.inr := by
        ext x; cases x <;> simp [G]
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    | inr j =>
      have hbij : G.neighborFinset (Sum.inr j) =
          (Finset.univ : Finset (Fin k)).map Function.Embedding.inl := by
        ext x; cases x <;> simp [G]
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hdeg]

/-- Negative `IsKDivisible` witness: for `k ≥ 2`, the star `starGraph ⟨0, _⟩ : SimpleGraph (Fin k)`
contains no nonempty `k`-divisible subgraph (every nonempty subgraph has a leaf of degree `1`). -/
theorem not_hasNonemptyKDivisibleSubgraph_starGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasNonemptyKDivisibleSubgraph (starGraph (⟨0, by omega⟩ : Fin k)) k := by
  classical
  let root : Fin k := ⟨0, by omega⟩
  let G := starGraph root
  rintro ⟨H, hHG, hHne, hHdiv⟩
  have hex : ∃ u v : Fin k, H.Adj u v := by
    by_contra! hno
    apply hHne
    ext u v
    exact ⟨fun h ↦ (hno u v h).elim, False.elim⟩
  obtain ⟨u, v, huv⟩ := hex
  have huvG : G.Adj u v := hHG huv
  obtain ⟨huv_ne, rfl | rfl⟩ := starGraph_adj.mp huvG
  · have hdeg_ge : 1 ≤ H.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨root, (mem_neighborFinset H v root).mpr huv.symm⟩
    have hdeg_le : H.degree v ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card fun w hw ↦
        (mem_neighborFinset G v w).mpr (hHG ((mem_neighborFinset H v w).mp hw))).trans ?_
      rw [card_neighborFinset_eq_degree, degree_starGraph_of_ne_center huv_ne.symm]
    have hdvd : k ∣ H.degree v := (isKDivisible_iff_degree.mp hHdiv) v
    have h1 : k ∣ 1 := (show H.degree v = 1 by omega) ▸ hdvd
    have hle := Nat.le_of_dvd (by decide) h1
    omega
  · have hdeg_ge : 1 ≤ H.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨root, (mem_neighborFinset H u root).mpr huv⟩
    have hdeg_le : H.degree u ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card fun w hw ↦
        (mem_neighborFinset G u w).mpr (hHG ((mem_neighborFinset H u w).mp hw))).trans ?_
      rw [card_neighborFinset_eq_degree, degree_starGraph_of_ne_center huv_ne]
    have hdvd : k ∣ H.degree u := (isKDivisible_iff_degree.mp hHdiv) u
    have h1 : k ∣ 1 := (show H.degree u = 1 by omega) ▸ hdvd
    have hle := Nat.le_of_dvd (by decide) h1
    omega

end ParityBaseAndSharpness

section ThomassenModuloFactor

private lemma sum_adj_cut_eq_card_edgeBoundaryFinset {V : Type u} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, if B.Adj u v then 1 else 0) = (B.edgeBoundaryFinset S).card := by
  classical
  have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ, if B.Adj u v then 1 else 0) =
      ((S ×ˢ Sᶜ).filter fun p : V × V ↦ B.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
  rw [h1]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    exact (B.sym2_mem_edgeBoundaryFinset_iff).mpr ⟨hadj, Or.inl ⟨hp1, Finset.mem_compl.mp hp2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨h2a, h2b⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact ((Finset.mem_compl.mp h1b) (h2 ▸ h2a)).elim
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases (B.sym2_mem_edgeBoundaryFinset_iff).mp he with ⟨hadj, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · exact ⟨(x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, hadj⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_compl.mpr hx⟩, hadj.symm⟩, Sym2.eq_swap⟩

/-- **Thomassen's Modulo-`2k` Factor Theorem** (Thomassen 2014, *J. Combin. Theory Ser. B* 106,
174–177, Theorem 3): if `k ≥ 1` and `G` is a `(12 * k - 7)`-edge-connected finite simple graph on
an even number of vertices, then `G` has a spanning subgraph `H ≤ G` in which every vertex has
degree congruent to `k` modulo `2 * k`. -/
theorem exists_subgraph_degree_modEq_of_isEdgeConnected
    {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (Nat.card V))
    (hconn : G.IsEdgeConnected ((12 * k - 7 : ℕ) : ℕ∞)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ k [MOD 2 * k] := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    exact exists_subgraph_degree_modEq_one_of_isEdgeConnected G heven (by simpa using hconn)
  have hk2 : 2 ≤ k := by omega
  have hm3 : 3 ≤ 2 * k := by omega
  obtain ⟨B, hBG, hBip, hBconn⟩ := hconn.exists_isBipartite_subgraph_isEdgeConnected
  have hBconn' : B.IsEdgeConnected ((3 * (2 * k) - 3 : ℕ) : ℕ∞) := by
    have hdiv : (12 * k - 7 + 1) / 2 = 3 * (2 * k) - 3 := by omega
    rwa [hdiv] at hBconn
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rcases hBip with ⟨c⟩
  let a : Fin (Fintype.card V) → Fin (Fintype.card V) → ℕ :=
    fun i j ↦ if B.Adj (e.symm i) (e.symm j) then 1 else 0
  let p : Fin (Fintype.card V) → ℤ :=
    fun i ↦ if c (e.symm i) = 0 then (k : ℤ) else (B.degree (e.symm i) : ℤ) - (k : ℤ)
  have ha_symm : ∀ i j, a i j = a j i := fun i j ↦ by simp [a, B.adj_comm]
  have ha_diag : ∀ i, a i i = 0 := fun i ↦ by simp [a]
  let A : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ c (e.symm i) = 0
  have hC_color : ∀ i ∈ Aᶜ, c (e.symm i) = 1 := by
    intro i hi
    have hne : c (e.symm i) ≠ 0 := by simpa [A] using hi
    have := (c (e.symm i)).isLt
    omega
  have hdeg_eq : ∀ i : Fin (Fintype.card V), ∑ j, a i j = B.degree (e.symm i) := by
    intro i
    have h1 : ∑ j, a i j = ∑ v : V, if B.Adj (e.symm i) v then 1 else 0 :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [h1, ← B.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp [mem_neighborFinset]
  have hbip_sum : ∑ i ∈ A, B.degree (e.symm i) = ∑ i ∈ Aᶜ, B.degree (e.symm i) := by
    have hL : ∑ i ∈ A, B.degree (e.symm i) = ∑ i ∈ A, ∑ j ∈ Aᶜ, a i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hdeg_eq i, ← Finset.sum_add_sum_compl A (a i)]
      have h0 : ∑ j ∈ A, a i j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hci : c (e.symm i) = 0 := (Finset.mem_filter.mp hi).2
        have hcj : c (e.symm j) = 0 := (Finset.mem_filter.mp hj).2
        have hna : ¬ B.Adj (e.symm i) (e.symm j) := fun hadj ↦ c.valid hadj (hci.trans hcj.symm)
        simp [a, hna]
      omega
    have hR : ∑ i ∈ Aᶜ, B.degree (e.symm i) = ∑ i ∈ Aᶜ, ∑ j ∈ A, a i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hdeg_eq i, ← Finset.sum_add_sum_compl A (a i)]
      have h0 : ∑ j ∈ Aᶜ, a i j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hci : c (e.symm i) = 1 := hC_color i hi
        have hcj : c (e.symm j) = 1 := hC_color j hj
        have hna : ¬ B.Adj (e.symm i) (e.symm j) := fun hadj ↦ c.valid hadj (hci.trans hcj.symm)
        simp [a, hna]
      omega
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ha_symm j i
  have hsum_mod : 2 * (∑ i, p i) ≡ ∑ i, ∑ j, (a i j : ℤ) [ZMOD (2 * ((2 * k : ℕ) : ℤ))] := by
    have hsp : ∑ i, p i = (A.card : ℤ) * (k : ℤ) +
        (∑ i ∈ Aᶜ, (B.degree (e.symm i) : ℤ)) - (Aᶜ.card : ℤ) * (k : ℤ) := by
      rw [← Finset.sum_add_sum_compl A p]
      have hA : ∑ i ∈ A, p i = (A.card : ℤ) * (k : ℤ) := by
        have : ∑ i ∈ A, p i = ∑ _ ∈ A, (k : ℤ) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [p, (Finset.mem_filter.mp hi).2]
        rw [this, Finset.sum_const, nsmul_eq_mul]
      have hC : ∑ i ∈ Aᶜ, p i =
          (∑ i ∈ Aᶜ, (B.degree (e.symm i) : ℤ)) - (Aᶜ.card : ℤ) * (k : ℤ) := by
        have : ∑ i ∈ Aᶜ, p i = ∑ i ∈ Aᶜ, ((B.degree (e.symm i) : ℤ) - (k : ℤ)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : c (e.symm i) ≠ 0 := by simpa [A] using hi
            simp [p, hne]
        rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hA, hC]; ring
    have htot : ∑ i, ∑ j, (a i j : ℤ) = 2 * ∑ i ∈ Aᶜ, (B.degree (e.symm i) : ℤ) := by
      have hnat : ∑ i, ∑ j, a i j = 2 * ∑ i ∈ Aᶜ, B.degree (e.symm i) := by
        calc ∑ i, ∑ j, a i j = ∑ i, B.degree (e.symm i) :=
              Finset.sum_congr rfl fun i _ ↦ hdeg_eq i
          _ = (∑ i ∈ A, B.degree (e.symm i)) + ∑ i ∈ Aᶜ, B.degree (e.symm i) :=
              (Finset.sum_add_sum_compl A _).symm
          _ = 2 * ∑ i ∈ Aᶜ, B.degree (e.symm i) := by rw [hbip_sum]; ring
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hnat
      simpa [Nat.cast_sum] using this
    rw [hsp, htot, Int.modEq_iff_dvd]
    have hcard_sum : A.card + Aᶜ.card = Nat.card V := by
      rw [Finset.card_add_card_compl, Fintype.card_fin, Nat.card_eq_fintype_card]
    rcases heven with ⟨t, ht⟩
    refine ⟨(t : ℤ) - (A.card : ℤ), ?_⟩
    have hAc : (Aᶜ.card : ℤ) = 2 * (t : ℤ) - (A.card : ℤ) := by omega
    rw [hAc]
    push_cast
    ring
  have hcut : ∀ S : Finset (Fin (Fintype.card V)), S.Nonempty → Sᶜ.Nonempty →
      3 * (2 * k) - 3 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, a i j := by
    intro S hSne hScne
    let S' : Finset V := S.map e.symm.toEmbedding
    have hS'ne : S'.Nonempty := hSne.map
    have hS'c_eq : S'ᶜ = Sᶜ.map e.symm.toEmbedding := by
      ext v; simp [S']
    have hS'cne : S'ᶜ.Nonempty := hS'c_eq ▸ hScne.map
    have hcut_eq : ∑ i ∈ S, ∑ j ∈ Sᶜ, a i j = (B.edgeBoundaryFinset S').card := by
      rw [← sum_adj_cut_eq_card_edgeBoundaryFinset B S', hS'c_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    rw [hcut_eq]
    exact hBconn'.le_card_edgeBoundaryFinset hS'ne hS'cne
  obtain ⟨d, _, hd_sum, hd_mod⟩ :=
    ModuloOrientation.exists_orientation_modEq_of_cut_ge hm3 a ha_symm ha_diag p hsum_mod hcut
  let H : SimpleGraph V :=
    { Adj := fun u v ↦
        (c u = 0 ∧ c v = 1 ∧ d (e u) (e v) = 1) ∨ (c u = 1 ∧ c v = 0 ∧ d (e v) (e u) = 1)
      symm := ⟨fun _ _ h ↦
        h.elim (fun ⟨h0, h1, hd⟩ ↦ Or.inr ⟨h1, h0, hd⟩)
          (fun ⟨h1, h0, hd⟩ ↦ Or.inl ⟨h0, h1, hd⟩)⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ <;> simp_all⟩ }
  have hHB : H ≤ B := by
    intro u v huv
    rcases huv with ⟨_, _, hd1⟩ | ⟨_, _, hd1⟩
    · have ha1 : 1 ≤ a (e u) (e v) := by have := hd_sum (e u) (e v); omega
      by_contra hna
      simp [a, hna] at ha1
    · have ha1 : 1 ≤ a (e v) (e u) := by have := hd_sum (e v) (e u); omega
      by_contra hna
      have hna' : ¬ B.Adj v u := fun h ↦ hna h.symm
      simp [a, hna'] at ha1
  refine ⟨H, hHB.trans hBG, fun u ↦ ?_⟩
  have hncard : (H.neighborSet u).ncard = H.degree u := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  rw [hncard]
  have hd_le1 : ∀ i j, d i j ≤ 1 := fun i j ↦ by
    have := hd_sum i j
    have ha_le : a i j ≤ 1 := by unfold a; split_ifs <;> omega
    omega
  by_cases hcu : c u = 0
  · have hdegH : H.degree u = ∑ j, d (e u) j := by
      rw [← H.card_neighborFinset_eq_degree]
      have h1 : (H.neighborFinset u).card = ∑ v : V, if H.Adj u v then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1; ext v; simp [mem_neighborFinset]
      rw [h1, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hle := hd_le1 (e u) (e v)
      by_cases hd1 : d (e u) (e v) = 1
      · have hadjB : B.Adj u v := by
          have ha1 : 1 ≤ a (e u) (e v) := by have := hd_sum (e u) (e v); omega
          by_contra hna; simp [a, hna] at ha1
        have hcv : c v = 1 := by
          have hne : c v ≠ 0 := fun h0 ↦ c.valid hadjB (hcu.trans h0.symm)
          have := (c v).isLt; omega
        have hadjH : H.Adj u v := Or.inl ⟨hcu, hcv, hd1⟩
        simp [hadjH, hd1]
      · have hd0 : d (e u) (e v) = 0 := by omega
        have hnaH : ¬ H.Adj u v := by
          rintro (⟨_, _, h⟩ | ⟨h1, _, _⟩)
          · exact hd1 h
          · rw [hcu] at h1; simp at h1
        simp [hnaH, hd0]
    have hmod := hd_mod (e u)
    dsimp only [p] at hmod
    simp only [Equiv.symm_apply_apply, hcu, ↓reduceIte] at hmod
    rw [← Nat.cast_sum, ← hdegH] at hmod
    exact Int.natCast_modEq_iff.mp hmod
  · have hcu1 : c u = 1 := by have := (c u).isLt; omega
    have hdegH : H.degree u = ∑ j, d j (e u) := by
      rw [← H.card_neighborFinset_eq_degree]
      have h1 : (H.neighborFinset u).card = ∑ v : V, if H.Adj u v then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1; ext v; simp [mem_neighborFinset]
      rw [h1, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hle := hd_le1 (e v) (e u)
      by_cases hd1 : d (e v) (e u) = 1
      · have hadjB : B.Adj u v := by
          have ha1 : 1 ≤ a (e v) (e u) := by have := hd_sum (e v) (e u); omega
          by_contra hna
          have hna' : ¬ B.Adj v u := fun h ↦ hna h.symm
          simp [a, hna'] at ha1
        have hcv : c v = 0 := by
          have hne : c v ≠ 1 := fun h1 ↦ c.valid hadjB (hcu1.trans h1.symm)
          have := (c v).isLt; omega
        have hadjH : H.Adj u v := Or.inr ⟨hcu1, hcv, hd1⟩
        simp [hadjH, hd1]
      · have hd0 : d (e v) (e u) = 0 := by omega
        have hnaH : ¬ H.Adj u v := by
          rintro (⟨h0, _, _⟩ | ⟨_, _, h⟩)
          · rw [hcu1] at h0; simp at h0
          · exact hd1 h
        simp [hnaH, hd0]
    have hsum_deg : (∑ j, d (e u) j) + H.degree u = B.degree u := by
      rw [hdegH, ← Finset.sum_add_distrib]
      have h1 : ∑ j, (d (e u) j + d j (e u)) = ∑ j, a (e u) j :=
        Finset.sum_congr rfl fun j _ ↦ hd_sum (e u) j
      rw [h1, hdeg_eq (e u), Equiv.symm_apply_apply]
    have hmod := hd_mod (e u)
    dsimp only [p] at hmod
    simp only [Equiv.symm_apply_apply, hcu, ↓reduceIte] at hmod
    rw [Equiv.symm_apply_apply] at hmod
    have hcast : (H.degree u : ℤ) = (B.degree u : ℤ) - (∑ j, (d (e u) j : ℤ)) := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum_deg
      simp only [Nat.cast_add, Nat.cast_sum] at this
      linarith
    have hmodH : (H.degree u : ℤ) ≡ (k : ℤ) [ZMOD ((2 * k : ℕ) : ℤ)] := by
      rw [hcast]
      have hsub := (Int.ModEq.refl (B.degree u : ℤ)).sub hmod
      have hr : (B.degree u : ℤ) - ((B.degree u : ℤ) - (k : ℤ)) = (k : ℤ) := by ring
      rwa [hr] at hsub
    exact Int.natCast_modEq_iff.mp hmodH

/-- `[Fintype V]` / `SimpleGraph.degree` interface for Thomassen's modulo-`2k` factor theorem. -/
theorem exists_subgraph_degree_modEq_of_isEdgeConnected_fintype
    {V : Type u} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (Fintype.card V))
    (hconn : G.IsEdgeConnected ((12 * k - 7 : ℕ) : ℕ∞)) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ ∀ v : V, H.degree v ≡ k [MOD 2 * k] := by
  classical
  have hev' : Even (Nat.card V) := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨H, hHG, hmod⟩ := exists_subgraph_degree_modEq_of_isEdgeConnected G hk hev' hconn
  refine ⟨H, Classical.decRel H.Adj, hHG, fun v ↦ ?_⟩
  have hv := hmod v
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hv

/-- **Dense graphs contain nonempty `k`-divisible subgraphs**: for `k ≥ 1`, any finite simple
graph on a nonempty vertex type satisfying `#G.edgeFinset ≥ 2 * (12 * k - 6) * Fintype.card V`
contains a nonempty `k`-divisible subgraph. -/
theorem exists_nonempty_kDivisible_subgraph_of_two_mul_le {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (he : 2 * (12 * k - 6) * Fintype.card V ≤ #G.edgeFinset) :
    HasNonemptyKDivisibleSubgraph G k := by
  classical
  have hm : 2 ≤ 12 * k - 6 := by omega
  obtain ⟨U, hUne, hUeven, hUconn⟩ :=
    exists_even_card_induce_isEdgeConnected_of_two_mul_le G hm he
  have hsub : (12 * k - 6) - 1 = 12 * k - 7 := by omega
  rw [hsub] at hUconn
  have hevU : Even (Nat.card (U : Set V)) := by
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  obtain ⟨H₀, hH₀le, hH₀mod⟩ :=
    exists_subgraph_degree_modEq_of_isEdgeConnected (G.induce (U : Set V)) hk hevU hUconn
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ hx : x ∈ U, ∃ hy : y ∈ U, H₀.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hx, _, hadj⟩ ↦ H₀.loopless.irrefl ⟨_, hx⟩ hadj⟩ }
  have hHG : H ≤ G := fun _ _ ⟨hx, hy, hadj⟩ ↦ hH₀le hadj
  obtain ⟨u₀, hu₀⟩ := hUne
  have hpos₀ : 0 < (H₀.neighborSet ⟨u₀, hu₀⟩).ncard := by
    by_contra h0
    have hz : (H₀.neighborSet ⟨u₀, hu₀⟩).ncard = 0 := by omega
    have hm₀ := hH₀mod ⟨u₀, hu₀⟩
    rw [hz, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hm₀
    omega
  obtain ⟨u₁, hu₁⟩ := Set.ncard_pos (Set.toFinite _) |>.mp hpos₀
  have hHne : H ≠ ⊥ := fun hbot ↦ by
    have hadj : H.Adj u₀ u₁.1 := ⟨hu₀, u₁.2, hu₁⟩
    simp [hbot] at hadj
  refine ⟨H, hHG, hHne, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
  by_cases hv : v ∈ U
  · have himg : Subtype.val '' H₀.neighborSet ⟨v, hv⟩ = H.neighborSet v := by
      ext w
      simp only [Set.mem_image, mem_neighborSet, H]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hv, y.2, hy⟩
      · rintro ⟨_, hw, hadj⟩
        exact ⟨⟨w, hw⟩, hadj, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hm := hH₀mod ⟨v, hv⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hm
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [← Nat.mod_mod_of_dvd (H₀.neighborSet ⟨v, hv⟩).ncard ⟨2, Nat.mul_comm 2 k⟩, hm,
      Nat.mod_self]
  · have hempty : H.neighborSet v = ∅ := by
      ext w
      simp only [mem_neighborSet, H, Set.mem_empty_iff_false, iff_false, not_exists]
      intro hv' _ _
      exact hv hv'
    rw [hempty, Set.ncard_empty]
    exact dvd_zero k

/-- **Botler–Colucci–Kohayakawa edge-density bound**: if `k ≥ 1` and a finite simple graph `G`
on a nonempty vertex type contains no nonempty `k`-divisible subgraph, then
`#G.edgeFinset < 2 * (12 * k - 6) * Fintype.card V`. -/
theorem card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph {V : Type u} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hno : ¬ HasNonemptyKDivisibleSubgraph G k) :
    #G.edgeFinset < 2 * (12 * k - 6) * Fintype.card V := by
  by_contra! hle
  exact hno (exists_nonempty_kDivisible_subgraph_of_two_mul_le G hk hle)

end ThomassenModuloFactor

end PaperLib.SimpleGraph
