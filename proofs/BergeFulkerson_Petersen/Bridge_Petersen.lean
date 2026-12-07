import Mathlib

/-!
# Standalone Lean 4 Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen`

Target: `FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean#L106-L110`
(`BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen`,
`@[category research solved, AMS 5]`).

Proof: Petersen's (1891) theorem via Mathlib's Tutte's theorem (`SimpleGraph.tutte`).
For any set `U : Set V` and any odd connected component `C` of `G - U`, the handshaking lemma on
`G[C]` shows the cut size `e(C, U)` has the same parity as `3 * |C|`, hence is odd. Since `G` is
bridgeless, `e(C, U) ≠ 1` (a single cut edge would separate `C` from `Cᶜ` and be a bridge). Thus
`e(C, U) ≥ 3` for every odd component `C`. Summing over all odd components gives
`3 * oddComponents(G - U) ≤ ∑_{w ∈ U} deg(w) = 3 * |U|`, so `G` has no Tutte violator.
-/

open SimpleGraph Finset

namespace SimpleGraph
/-- Verbatim definition from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Cycle.lean`. -/
def IsBridgeless {V : Type*} (G : SimpleGraph V) : Prop := ∀ e ∈ G.edgeSet, ¬ G.IsBridge e
end SimpleGraph

namespace BergeFulkersonConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Verbatim definition from `FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean`. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 3

/-- If `a ∈ K` and `b ∉ K` are connected by a walk in `G`, then some edge `(x, y)` of the walk
crosses from `x ∈ K` to `y ∉ K`. -/
private lemma exists_crossing_edge {V : Type*} {G : SimpleGraph V} {K : Set V}
    {a b : V} (W : G.Walk a b) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ x ∈ K, ∃ y ∉ K, G.Adj x y := by
  induction W with
  | nil => exact absurd ha hb
  | @cons u v w huv W' ih =>
    by_cases hv : v ∈ K
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, huv⟩

theorem berge_fulkerson_conjecture.variants.petersen
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : IsCubic G) (hbridgeless : G.IsBridgeless) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro U hviol
  unfold SimpleGraph.IsTutteViolator at hviol
  let H := ((⊤ : G.Subgraph).deleteVerts U).coe
  -- Vertex finset of a connected component `C` of `H = G - U`.
  let K : H.ConnectedComponent → Finset V := fun C =>
    Finset.univ.filter fun v =>
      ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts U).verts, H.connectedComponentMk ⟨v, hv⟩ = C
  -- `K C` is disjoint from `U`.
  have hK_notMem_U : ∀ C v, v ∈ K C → v ∉ U := by
    intro C v hv
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hv_mem, -⟩ := hv
    simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hv_mem
  -- Every neighbor of `v ∈ K C` outside `U` lies back in `K C`.
  have hK_closed : ∀ C v w, v ∈ K C → G.Adj v w → w ∉ U → w ∈ K C := by
    intro C v w hv hadj hwU
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨hv_mem, hvC⟩ := hv
    have hw_mem : w ∈ ((⊤ : G.Subgraph).deleteVerts U).verts := by
      simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hwU
    refine ⟨hw_mem, ?_⟩
    have hadjH : H.Adj ⟨v, hv_mem⟩ ⟨w, hw_mem⟩ := by
      refine ⟨hv_mem, hw_mem, ?_⟩
      simpa using hadj
    exact (ConnectedComponent.sound hadjH.reachable).symm.trans hvC
  -- `K C` has the same cardinality as `C.supp.ncard`.
  have hK_card : ∀ C, (K C).card = C.supp.ncard := by
    intro C
    have hbij : (K C).card = (Finset.univ.filter fun x : ((⊤ : G.Subgraph).deleteVerts U).verts =>
        H.connectedComponentMk x = C).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.choose⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hv).2.choose_spec
      · intro v₁ _ v₂ _ heq
        exact congrArg Subtype.val heq
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.1, ?_, Subtype.ext rfl⟩
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.2, hx⟩
    rw [hbij]
    have hset : C.supp = ↑(Finset.univ.filter fun x : ((⊤ : G.Subgraph).deleteVerts U).verts =>
        H.connectedComponentMk x = C) := by
      ext x
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [hset, Set.ncard_coe_finset]
  -- Pairwise disjointness of `K C`.
  have hK_disj : ∀ C₁ C₂, C₁ ≠ C₂ → Disjoint (K C₁) (K C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨h1, hc1⟩ := hv₁
    obtain ⟨h2, hc2⟩ := hv₂
    exact hne (hc1.symm.trans hc2)
  -- Cut edges from `K C` to `U`.
  let cut : H.ConnectedComponent → Finset (V × V) := fun C =>
    (K C ×ˢ U.toFinset).filter fun p => G.Adj p.1 p.2
  -- Key claim: for every odd component `C`, `3 ≤ (cut C).card`.
  have hcut_ge_three : ∀ C ∈ H.oddComponents, 3 ≤ (cut C).card := by
    intro C hC_odd
    have hK_odd : Odd (K C).card := by
      rw [hK_card C]
      exact hC_odd
    -- Step 1: `(cut C).card` is odd via handshaking on `G[K C]`.
    have hdeg_split : ∀ v ∈ K C,
        G.degree v = (G.neighborFinset v ∩ K C).card + (G.neighborFinset v ∩ U.toFinset).card := by
      intro v hv
      have hdisj_v : Disjoint (G.neighborFinset v ∩ K C) (G.neighborFinset v ∩ U.toFinset) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact hK_notMem_U C w (Finset.mem_inter.mp hw1).2
          (Set.mem_toFinset.mp (Finset.mem_inter.mp hw2).2)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj_v]
      congr 1
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Set.mem_toFinset]
      constructor
      · intro hadj
        by_cases hwU : w ∈ U
        · exact Or.inr ⟨hadj, hwU⟩
        · exact Or.inl ⟨hadj, hK_closed C v w hv hadj hwU⟩
      · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
    have hsum_deg : ∑ v ∈ K C, G.degree v = 3 * (K C).card := by
      have hdeg3 : ∀ v ∈ K C, G.degree v = 3 := fun v _ => by
        convert hcubic v
      rw [Finset.sum_congr rfl hdeg3, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_split : ∑ v ∈ K C, G.degree v =
        (∑ v ∈ K C, (G.neighborFinset v ∩ K C).card) +
        (∑ v ∈ K C, (G.neighborFinset v ∩ U.toFinset).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => hdeg_split v hv
    have hcut_eq_sum : (cut C).card = ∑ v ∈ K C, (G.neighborFinset v ∩ U.toFinset).card := by
      rw [Finset.card_eq_sum_ones]
      have hfib : ∑ p ∈ cut C, 1 = ∑ v ∈ K C, ∑ w ∈ U.toFinset, if G.Adj v w then 1 else 0 := by
        simp only [cut, Finset.sum_filter, Finset.sum_product]
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hinternal_even : Even (∑ v ∈ K C, (G.neighborFinset v ∩ K C).card) := by
      -- Equal to `∑ x : K C, (G.induce (K C : Set V)).degree x = 2 * edgeFinset.card`.
      have hdeg_ind : ∑ v ∈ K C, (G.neighborFinset v ∩ K C).card =
          ∑ x : K C, (G.induce (K C : Set V)).degree x := by
        rw [← Finset.sum_coe_sort (K C)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hbij : (G.neighborFinset x.1 ∩ K C).card =
            ((G.induce (K C : Set V)).neighborFinset x).card := by
          refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
          · intro w hw
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
            exact (SimpleGraph.mem_neighborFinset G x.1 w).mp (Finset.mem_inter.mp hw).1
          · intro w₁ _ w₂ _ heq
            exact congrArg Subtype.val heq
          · intro y hy
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hy
            exact ⟨y.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hy, y.2⟩,
              Subtype.ext rfl⟩
        exact hbij
      rw [hdeg_ind, SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    have hcut_odd : Odd (cut C).card := by
      have h3odd : Odd (3 * (K C).card) := (by decide : Odd 3).mul hK_odd
      rw [← hsum_deg, hsum_split, ← hcut_eq_sum] at h3odd
      rcases hinternal_even with ⟨a, ha⟩
      rcases h3odd with ⟨b, hb⟩
      refine ⟨b - a, ?_⟩
      omega
    -- Step 2: `(cut C).card ≠ 1`, otherwise the unique cut edge is a bridge of `G`.
    have hcut_ne_one : (cut C).card ≠ 1 := by
      intro hcard1
      obtain ⟨⟨u₀, w₀⟩, hcut_eq⟩ := Finset.card_eq_one.mp hcard1
      have hmem : (u₀, w₀) ∈ cut C := by rw [hcut_eq]; exact Finset.mem_singleton_self _
      simp only [cut, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hmem
      rcases hmem with ⟨⟨hu₀K, hw₀U⟩, hadj₀⟩
      have hbridge : G.IsBridge s(u₀, w₀) := by
        rw [SimpleGraph.isBridge_iff]
        rintro ⟨W⟩
        obtain ⟨x, hxK, y, hyK, hxy⟩ :=
          exists_crossing_edge (K := (K C : Set V)) W hu₀K (fun hwK => hK_notMem_U C w₀ hwK hw₀U)
        have hxyG : G.Adj x y ∧ s(x, y) ≠ s(u₀, w₀) := by
          simpa [SimpleGraph.deleteEdges_adj] using hxy
        have hyU : y ∈ U := by
          by_contra hy_nU
          exact hyK (hK_closed C x y hxK hxyG.1 hy_nU)
        have hxy_cut : (x, y) ∈ cut C := by
          simp only [cut, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset]
          exact ⟨⟨hxK, hyU⟩, hxyG.1⟩
        rw [hcut_eq, Finset.mem_singleton] at hxy_cut
        have hx_eq : x = u₀ := congrArg Prod.fst hxy_cut
        have hy_eq : y = w₀ := congrArg Prod.snd hxy_cut
        exact hxyG.2 (by rw [hx_eq, hy_eq])
      exact hbridgeless s(u₀, w₀) hadj₀ hbridge
    rcases hcut_odd with ⟨m, hm⟩
    omega
  -- Step 3: Double-count cut edges between odd components and `U`.
  let oddF : Finset H.ConnectedComponent := H.oddComponents.toFinset
  have hdisj_cut : Set.PairwiseDisjoint (oddF : Set H.ConnectedComponent) cut := by
    intro C₁ _ C₂ _ hne
    show Disjoint (cut C₁) (cut C₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [cut, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hK_disj C₁ C₂ hne) hp₁.1.1 hp₂.1.1
  let allU : Finset (V × V) := (Finset.univ ×ˢ U.toFinset).filter fun p => G.Adj p.1 p.2
  have hsub_allU : oddF.biUnion cut ⊆ allU := by
    intro p hp
    simp only [Finset.mem_biUnion, cut, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨C, _, ⟨_, hpU⟩, hadj⟩ := hp
    simp only [allU, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hpU, hadj⟩
  have hallU_card : allU.card = 3 * U.toFinset.card := by
    rw [Finset.card_eq_sum_ones]
    have h1 : ∑ p ∈ allU, 1 = ∑ w ∈ U.toFinset, ∑ v : V, if G.Adj v w then 1 else 0 := by
      simp only [allU, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ w ∈ U.toFinset, (∑ v : V, if G.Adj v w then 1 else 0) = 3 := by
      intro w _
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : Finset.univ.filter (fun v => G.Adj v w) = G.neighborFinset w := by
        ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hcubic w]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have h3le : 3 * oddF.card ≤ 3 * U.toFinset.card := by
    calc 3 * oddF.card
        = ∑ _C ∈ oddF, 3 := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddF, (cut C).card :=
          Finset.sum_le_sum fun C hC => hcut_ge_three C (Set.mem_toFinset.mp hC)
      _ = (oddF.biUnion cut).card := (Finset.card_biUnion hdisj_cut).symm
      _ ≤ allU.card := Finset.card_le_card hsub_allU
      _ = 3 * U.toFinset.card := hallU_card
  have hle_card : oddF.card ≤ U.toFinset.card := by omega
  have hodd_eq : oddF.card = H.oddComponents.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hU_eq : U.toFinset.card = U.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  dsimp only [H] at hodd_eq
  omega

end BergeFulkersonConjecture

#print axioms BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen
