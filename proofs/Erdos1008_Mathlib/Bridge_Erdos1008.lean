import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1008.lean`

Closes BOTH unlinked `research solved` variants with zero open-PR overlap:
1. `Erdos1008.erdos_1008.variants.three_quarters` (Folkman's disproof of Bollobás–Erdős's $m^{3/4}$
   conjecture via $K_{n, n^2}$: any $C_4$-free subgraph of $K_{n, n^2}$ has at most
   $n^2 + \binom{n}{2}$ edges, whereas $K_{n, n^2}$ has $n^3$ edges and $(n^3)^{3/4} = n^{9/4}$).
2. `Erdos1008.erdos_1008.variants.lower_bound` (Erdős 1971: every finite graph with $m$ edges
   contains a $C_4$-free subgraph with $\ge \frac{1}{2} m^{1/2}$ edges, proved via a maximal
   acyclic spanning forest $H \le G$).
-/

open SimpleGraph Finset

namespace BridgeErdos1008

/-! ### Part 1: Folkman's $K_{n, n^2}$ upper bound and disproof of $m^{3/4}$ -/

private lemma card_edgeFinset_completeBipartiteGraph (n m : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin m)).edgeSet.ncard = n * m := by
  classical
  have heq : (completeBipartiteGraph (Fin n) (Fin m)).edgeSet.ncard =
      (completeBipartiteGraph (Fin n) (Fin m)).edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [heq]
  have hbij : (completeBipartiteGraph (Fin n) (Fin m)).edgeFinset.card =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m))).card := by
    refine Eq.symm (Finset.card_bij
      (fun (p : Fin n × Fin m) _ => s(Sum.inl p.1, Sum.inr p.2))
      ?_ ?_ ?_)
    · intro p _
      rw [SimpleGraph.mem_edgeFinset]
      exact Or.inl ⟨rfl, rfl⟩
    · intro p₁ _ p₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        cases u with
        | inl a =>
          cases v with
          | inl a' => simp [completeBipartiteGraph] at he
          | inr b => exact ⟨(a, b), by simp, rfl⟩
        | inr b =>
          cases v with
          | inl a => exact ⟨(a, b), by simp, Sym2.eq_swap⟩
          | inr b' => simp [completeBipartiteGraph] at he
  rw [hbij, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

private lemma c4_free_bipartite_edge_bound {n m : ℕ}
    (H : SimpleGraph (Fin n ⊕ Fin m))
    (hH_le : H ≤ completeBipartiteGraph (Fin n) (Fin m))
    (hc4 : (cycleGraph 4).Free H) :
    H.edgeSet.ncard ≤ m + n.choose 2 := by
  classical
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hncard]
  let N : Fin m → Finset (Fin n) := fun b => Finset.univ.filter fun a => H.Adj (Sum.inl a) (Sum.inr b)
  -- Bijection between H.edgeFinset and Sigma b, N b
  have hE_eq : H.edgeFinset.card = ∑ b : Fin m, (N b).card := by
    rw [← Finset.card_sigma]
    refine Eq.symm (Finset.card_bij
      (fun (p : Σ _ : Fin m, Fin n) _ => s(Sum.inl p.2, Sum.inr p.1))
      ?_ ?_ ?_)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, N, Finset.mem_filter] at hp
      simp [SimpleGraph.mem_edgeFinset, hp]
    · intro p₁ _ p₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases p₁; cases p₂
        have h1' := Sum.inl.inj h1
        have h2' := Sum.inr.inj h2
        subst h1'; subst h2'; rfl
      · exact (Sum.inl_ne_inr h1).elim
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hle := hH_le he
        cases u with
        | inl a =>
          cases v with
          | inl a' => simp [completeBipartiteGraph] at hle
          | inr b => exact ⟨⟨b, a⟩, by simp [N, he], rfl⟩
        | inr b =>
          cases v with
          | inl a => exact ⟨⟨b, a⟩, by simp [N, he.symm], Sym2.eq_swap⟩
          | inr b' => simp [completeBipartiteGraph] at hle
  -- For any distinct b₁ ≠ b₂, N b₁ and N b₂ share at most 1 element (otherwise C₄ exists).
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun b => (N b).powersetCard 2) := by
    intro b₁ _ b₂ _ hbne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    obtain ⟨a₁, a₂, hane, rfl⟩ := Finset.card_eq_two.mp hS₁.2
    have ha₁b₁ : H.Adj (Sum.inl a₁) (Sum.inr b₁) := by
      have := hS₁.1 (by simp : a₁ ∈ ({a₁, a₂} : Finset (Fin n)))
      simpa [N] using this
    have ha₂b₁ : H.Adj (Sum.inl a₂) (Sum.inr b₁) := by
      have := hS₁.1 (by simp : a₂ ∈ ({a₁, a₂} : Finset (Fin n)))
      simpa [N] using this
    have ha₁b₂ : H.Adj (Sum.inl a₁) (Sum.inr b₂) := by
      have := hS₂.1 (by simp : a₁ ∈ ({a₁, a₂} : Finset (Fin n)))
      simpa [N] using this
    have ha₂b₂ : H.Adj (Sum.inl a₂) (Sum.inr b₂) := by
      have := hS₂.1 (by simp : a₂ ∈ ({a₁, a₂} : Finset (Fin n)))
      simpa [N] using this
    let f : Fin 4 → Fin n ⊕ Fin m := ![Sum.inl a₁, Sum.inr b₁, Sum.inl a₂, Sum.inr b₂]
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact (hane hij).elim
      · exact (hbne hij).elim
      · exact (hane hij.symm).elim
      · exact (hbne hij.symm).elim
    have hf_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → H.Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact ha₁b₁
        | exact ha₁b₂
        | exact ha₁b₁.symm
        | exact ha₂b₁.symm
        | exact ha₂b₁
        | exact ha₂b₂
        | exact ha₁b₂.symm
        | exact ha₂b₂.symm
    exact hc4 ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩
  have hsum_choose : ∑ b : Fin m, (N b).card.choose 2 ≤ n.choose 2 := by
    calc ∑ b : Fin m, (N b).card.choose 2
        = ∑ b : Fin m, ((N b).powersetCard 2).card := by
            simp only [Finset.card_powersetCard]
      _ = (Finset.univ.biUnion fun b : Fin m => (N b).powersetCard 2).card :=
            (Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne => hdisj hb₁ hb₂ hne)).symm
      _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
            apply Finset.card_le_card
            intro S hS
            rw [Finset.mem_biUnion] at hS
            obtain ⟨b, _, hSb⟩ := hS
            rw [Finset.mem_powersetCard] at hSb ⊢
            exact ⟨Finset.subset_univ _, hSb.2⟩
      _ = n.choose 2 := by simp [Finset.card_powersetCard, Fintype.card_fin]
  have hle_per : ∀ d : ℕ, d ≤ 1 + d.choose 2 := by
    intro d
    cases d with
    | zero => simp
    | succ k =>
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have : k ≤ (k + 1) * k / 2 := by
        cases k with
        | zero => simp
        | succ r =>
          have h1 : 2 * (r + 1) ≤ (r + 1 + 1) * (r + 1) := by nlinarith
          omega
      omega
  rw [hE_eq]
  calc ∑ b : Fin m, (N b).card
      ≤ ∑ b : Fin m, (1 + (N b).card.choose 2) :=
          Finset.sum_le_sum fun b _ => hle_per (N b).card
    _ = m + ∑ b : Fin m, (N b).card.choose 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
    _ ≤ m + n.choose 2 := Nat.add_le_add_left hsum_choose m

/-! ### Part 2: Maximal acyclic spanning forest lower bound ($m^{1/2}$) -/

private lemma free_cycleGraph_four_of_isAcyclic {V : Type*} {H : SimpleGraph V}
    (hacyc : H.IsAcyclic) : (cycleGraph 4).Free H := by
  intro hcont
  obtain ⟨u, c, hc_cyc, _⟩ := (cycleGraph_isContained_iff (by norm_num : 3 ≤ 4)).mp hcont
  exact hacyc c hc_cyc

private lemma card_edgeFinset_le_sq_support {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ (Finset.univ.filter fun v : V => v ∈ G.support).card ^ 2 := by
  classical
  let S : Finset V := Finset.univ.filter fun v : V => v ∈ G.support
  have hsub : G.edgeFinset.card ≤ S.card.choose 2 := by
    have hmap : G.edgeFinset.card ≤ (S.powersetCard 2).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => Sym2.toFinset e) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := G.ne_of_adj he
          simp only [Finset.mem_coe, Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
          refine ⟨?_, by simp [hne]⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [S, SimpleGraph.mem_support]; exact ⟨v, he⟩
          · simp [S, SimpleGraph.mem_support]; exact ⟨u, he.symm⟩
      · intro e₁ he₁ e₂ he₂ hEq
        simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have h1 : u₁ ≠ v₁ := G.ne_of_adj he₁
            simp only [Sym2.toFinset_mk_eq] at hEq
            have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ by simp
            have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
            rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
            · exact (h1 rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (h1 rfl).elim
    simpa [Finset.card_powersetCard] using hmap
  have h2c : 2 * S.card.choose 2 ≤ S.card ^ 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_div_le (S.card * (S.card - 1)) 2
    nlinarith [Nat.sub_le S.card 1]
  change 2 * G.edgeFinset.card ≤ S.card ^ 2
  omega

private lemma support_le_two_mul_edges_of_isAcyclic {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hacyc : H.IsAcyclic) :
    (Finset.univ.filter fun v : V => v ∈ H.support).card ≤ 2 * H.edgeFinset.card := by
  classical
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let S : Finset V := Finset.univ.filter fun v : V => v ∈ H.support
  have hcomp_edges : ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = H.edgeFinset.card := by
    have hcard_c : ∀ c : H.ConnectedComponent,
        c.toSimpleGraph.edgeSet.ncard =
          (H.edgeFinset.filter fun e => ∃ v ∈ e, H.connectedComponentMk v = c).card := by
      intro c
      have hfin : c.toSimpleGraph.edgeSet.ncard = c.toSimpleGraph.edgeFinset.card := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
      rw [hfin]
      refine Finset.card_bij
        (fun e _ => e.map Subtype.val)
        ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk]
          exact ⟨he, u.1, Sym2.mem_mk_left _ _, u.2⟩
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.val_injective hEq
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨huv, x, hx, hxc⟩
          have hu : H.connectedComponentMk u = c := by
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hxc
            · rw [← hxc]; exact ConnectedComponent.eq.mpr huv.reachable
          have hv : H.connectedComponentMk v = c := by
            rw [← hu]
            exact (ConnectedComponent.eq.mpr huv.reachable).symm
          refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
          rw [SimpleGraph.mem_edgeFinset]
          exact huv
    simp_rw [hcard_c]
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      induction e using Sym2.ind with
      | _ u v =>
        constructor
        · rintro ⟨_, he, _⟩; exact he
        · intro he; exact ⟨H.connectedComponentMk u, he, u, Sym2.mem_mk_left _ _, rfl⟩
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
      induction e using Sym2.ind with
      | _ u v =>
        rcases he₁ with ⟨huv, x₁, hx₁, hc₁⟩
        rcases he₂ with ⟨_, x₂, hx₂, hc₂⟩
        have hcomp_eq : H.connectedComponentMk x₁ = H.connectedComponentMk x₂ := by
          rw [Sym2.mem_iff] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
          · rfl
          · exact ConnectedComponent.eq.mpr huv.reachable
          · exact ConnectedComponent.eq.mpr huv.symm.reachable
          · rfl
        exact hne (hc₁.symm.trans (hcomp_eq.trans hc₂))
  have hS_le : S.card ≤ ∑ c : H.ConnectedComponent,
      if 2 ≤ (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card then
        (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card
      else 0 := by
    have hS_eq : S.card = ∑ c : H.ConnectedComponent,
        (S.filter fun v => H.connectedComponentMk v = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [Finset.mem_filter] at hv₁ hv₂
        exact hne (hv₁.2.symm.trans hv₂.2)
    rw [hS_eq]
    apply Finset.sum_le_sum
    intro c _
    by_cases hne : (S.filter fun v => H.connectedComponentMk v = c).Nonempty
    · obtain ⟨v, hv⟩ := hne
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, SimpleGraph.mem_support] at hv
      obtain ⟨⟨w, hvw⟩, hvc⟩ := hv
      have hwc : H.connectedComponentMk w = c := by
        rw [← hvc]
        exact (ConnectedComponent.eq.mpr hvw.reachable).symm
      have h2 : 2 ≤ (Finset.univ.filter fun x : V => H.connectedComponentMk x = c).card := by
        have hsub : ({v, w} : Finset V) ⊆ Finset.univ.filter fun x : V => H.connectedComponentMk x = c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hvc, hwc]
        have hvw_ne : v ≠ w := H.ne_of_adj hvw
        calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hvw_ne).symm
          _ ≤ _ := Finset.card_le_card hsub
      simp only [h2, ↓reduceIte]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have htree_bound : ∀ c : H.ConnectedComponent,
      (if 2 ≤ (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card then
        (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card
      else 0) ≤ 2 * c.toSimpleGraph.edgeSet.ncard := by
    intro c
    have htree : c.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent c
    have hcard_tree : c.toSimpleGraph.edgeSet.ncard + 1 = Nat.card c.supp :=
      htree.ncard_edgeSet_add_one
    have hsupp_eq : Nat.card c.supp =
        (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (Finset.univ.filter fun v : V => H.connectedComponentMk v = c)
        (fun x => by simp [ConnectedComponent.mem_supp_iff])]
    split_ifs with h2
    · omega
    · exact Nat.zero_le _
  calc S.card
      ≤ ∑ c : H.ConnectedComponent,
          if 2 ≤ (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card then
            (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card
          else 0 := hS_le
    _ ≤ ∑ c : H.ConnectedComponent, 2 * c.toSimpleGraph.edgeSet.ncard :=
          Finset.sum_le_sum fun c _ => htree_bound c
    _ = 2 * ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard :=
          (Finset.mul_sum _ _ _).symm
    _ = 2 * H.edgeFinset.card := by rw [hcomp_edges]

/-! ### Verbatim target theorems from `FormalConjectures/ErdosProblems/1008.lean` -/

namespace Erdos1008

theorem erdos_1008.variants.three_quarters :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  rintro ⟨c, hc_pos, hfor⟩
  -- Pick n ≥ 2 large enough that 2 < c * n^(1/4), i.e., (2 / c)^4 < n.
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 ((2 / c) ^ 4))
  have hn2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnc : (2 / c) ^ 4 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hG_edges : (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3 := by
    rw [card_edgeFinset_completeBipartiteGraph]; ring
  obtain ⟨H, hH_le, hH_c4, hH_bound⟩ :=
    hfor (Fin n ⊕ Fin (n ^ 2)) (completeBipartiteGraph (Fin n) (Fin (n ^ 2)))
  have hH_upper : H.edgeSet.ncard ≤ n ^ 2 + n.choose 2 :=
    c4_free_bipartite_edge_bound H hH_le hH_c4
  have hchoose_le : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have : n * n = n ^ 2 := (sq n).symm
    omega
  have hH_upper_real : (H.edgeSet.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have : H.edgeSet.ncard ≤ 2 * n ^ 2 := by omega
    exact_mod_cast this
  rw [hG_edges] at hH_bound
  have hrpow : ((n ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  rw [hrpow] at hH_bound
  have h2_lt : (2 : ℝ) < c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hdiv : 2 / c < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((2 / c) ^ 4) ^ (1 / 4 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hnc (by norm_num)
      have h2 : ((2 / c) ^ 4) ^ (1 / 4 : ℝ) = 2 / c := by
        rw [← Real.rpow_natCast (2 / c) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have := (div_lt_iff₀ hc_pos).mp hdiv
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hstrict : 2 * (n : ℝ) ^ 2 < c * ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have : 2 * (n : ℝ) ^ 2 < (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right h2_lt hn2_pos
    linarith
  linarith

theorem erdos_1008.variants.lower_bound :
    ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro V _ G
  classical
  obtain ⟨H, _, hH_max⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (bot_le : (⊥ : SimpleGraph V) ≤ G) isAcyclic_bot
  obtain ⟨hHG, hH_acyc⟩ := hH_max.prop
  refine ⟨H, hHG, free_cycleGraph_four_of_isAcyclic hH_acyc, ?_⟩
  -- Every edge of G connects vertices reachable in H (by maximality of H).
  have hsupp_sub : (Finset.univ.filter fun v : V => v ∈ G.support) ⊆
      (Finset.univ.filter fun v : V => v ∈ H.support) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_support] at hv ⊢
    obtain ⟨w, hvw⟩ := hv
    have hreach : H.Reachable v w := by
      by_contra hnreach
      have hsup_le : H ⊔ SimpleGraph.edge v w ≤ G := by
        refine sup_le hHG ?_
        intro x y hxy
        rw [SimpleGraph.edge_adj] at hxy
        rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hvw
        · exact hvw.symm
      have hsup_acyc : (H ⊔ SimpleGraph.edge v w).IsAcyclic :=
        hH_acyc.sup_edge_of_not_reachable hnreach
      have hle_H : H ⊔ SimpleGraph.edge v w ≤ H := hH_max.le_of_ge ⟨hsup_le, hsup_acyc⟩ le_sup_left
      have hvw_H : H.Adj v w := hle_H (Or.inr (by simp [SimpleGraph.edge_adj, hvw.ne]))
      exact hnreach hvw_H.reachable
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact (G.ne_of_adj hvw rfl).elim
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  have hG_ncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hH_ncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hG_ncard, hH_ncard]
  have h1 : 2 * G.edgeFinset.card ≤ (Finset.univ.filter fun v : V => v ∈ G.support).card ^ 2 :=
    card_edgeFinset_le_sq_support G
  have h2 : (Finset.univ.filter fun v : V => v ∈ G.support).card ≤
      (Finset.univ.filter fun v : V => v ∈ H.support).card := Finset.card_le_card hsupp_sub
  have h3 : (Finset.univ.filter fun v : V => v ∈ H.support).card ≤ 2 * H.edgeFinset.card :=
    support_le_two_mul_edges_of_isAcyclic H hH_acyc
  have hnat : G.edgeFinset.card ≤ 4 * H.edgeFinset.card ^ 2 := by
    have hsq : (Finset.univ.filter fun v : V => v ∈ G.support).card ^ 2 ≤
        (2 * H.edgeFinset.card) ^ 2 := Nat.pow_le_pow_left (h2.trans h3) 2
    nlinarith
  have hreal : (G.edgeFinset.card : ℝ) ≤ (2 * (H.edgeFinset.card : ℝ)) ^ 2 := by
    have : (G.edgeFinset.card : ℝ) ≤ 4 * (H.edgeFinset.card : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hsqrt := Real.sqrt_le_sqrt hreal
  rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hsqrt
  linarith

end Erdos1008

end BridgeErdos1008

#print axioms BridgeErdos1008.Erdos1008.erdos_1008.variants.three_quarters
#print axioms BridgeErdos1008.Erdos1008.erdos_1008.variants.lower_bound
