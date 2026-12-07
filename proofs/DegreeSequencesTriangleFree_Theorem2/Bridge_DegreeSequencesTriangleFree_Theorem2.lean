import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort

/-!
# Erdős–Fajtlowicz–Staton (1991), Theorem 2

Standalone pure-Mathlib proof of `SimpleGraph.theorem2` from
`FormalConjectures/Paper/DegreeSequencesTriangleFree.lean`:
every connected triangle-free finite graph embeds as an induced subgraph of a triangle-free
finite graph with degree sequence multiplicity `3`.
-/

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

section ProofHelpers

omit [DecidableEq α] in
private lemma count_degreeSequence_eq_card (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) :
    (degreeSequence G).count d = (Finset.univ.filter fun v : α => G.degree v = d).card := by
  have hcoe : ((degreeSequence G : List ℕ) : Multiset ℕ) = Finset.univ.val.map (fun v => G.degree v) :=
    Multiset.sort_eq _ _
  rw [← Multiset.coe_count, hcoe]
  rw [Finset.card_filter]
  have h1 : ∀ s : Multiset α, Multiset.count d (s.map (fun v => G.degree v)) =
      (s.map (fun v => if G.degree v = d then 1 else 0)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.count_cons, Multiset.sum_cons, ih]
      by_cases h : G.degree a = d
      · simp [h, add_comm]
      · simp [h, Ne.symm h]
  exact h1 Finset.univ.val

omit [DecidableEq α] in
private lemma degreeSequenceMultiplicity_eq_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_le : ∀ d : ℕ, (Finset.univ.filter fun v : α => G.degree v = d).card ≤ 3)
    (h_ex : ∃ d : ℕ, (Finset.univ.filter fun v : α => G.degree v = d).card = 3) :
    degreeSequenceMultiplicity G = 3 := by
  set degs := degreeSequence G
  have hcnt_le : ∀ d : ℕ, degs.count d ≤ 3 := fun d => by
    rw [count_degreeSequence_eq_card]; exact h_le d
  obtain ⟨d₀, hd₀⟩ := h_ex
  have hcnt_d0 : degs.count d₀ = 3 := by
    rw [count_degreeSequence_eq_card]; exact hd₀
  have hd0_mem : d₀ ∈ degs := List.count_pos_iff.mp (by omega)
  have h3_mem : 3 ∈ degs.map (fun d => degs.count d) := by
    rw [← hcnt_d0]; exact List.mem_map_of_mem hd0_mem
  have hne : degs.map (fun d => degs.count d) ≠ [] := List.ne_nil_of_mem h3_mem
  unfold degreeSequenceMultiplicity
  change (List.max? (degs.map (fun d => degs.count d))).getD 0 = 3
  cases hmax : (degs.map (fun d => degs.count d)).max? with
  | none => exact absurd (List.max?_eq_none_iff.mp hmax) hne
  | some m =>
    have hm_mem : m ∈ degs.map (fun d => degs.count d) := (List.max?_eq_some_iff.mp hmax).1
    have hm_ge : 3 ≤ m := (List.max?_eq_some_iff.mp hmax).2 3 h3_mem
    rcases List.mem_map.mp hm_mem with ⟨d, _, rfl⟩
    have hm_le : degs.count d ≤ 3 := hcnt_le d
    simp only [Option.getD_some]
    omega

/-- Prefix sums of a function `r : Fin n → ℕ`. -/
private def prefSum {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r j

private lemma prefSum_zero {n : ℕ} (r : Fin n → ℕ) : prefSum r 0 = 0 := by
  simp [prefSum]

private lemma prefSum_succ {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    prefSum r (i.1 + 1) = prefSum r i.1 + r i := by
  unfold prefSum
  have hset : Finset.univ.filter (fun j : Fin n => j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma prefSum_mono {n : ℕ} (r : Fin n → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefSum r a ≤ prefSum r b := by
  unfold prefSum
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega

private lemma prefSum_top {n : ℕ} (r : Fin n → ℕ) : prefSum r n = ∑ j : Fin n, r j := by
  unfold prefSum
  have : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
    ext j; simp
  rw [this]

/-- Assign each `a < ∑ r` to the unique block index `i : Fin n` with `prefSum r i ≤ a < prefSum r (i + 1)`. -/
private def blockOwner {n T : ℕ} (r : Fin n → ℕ) (a : Fin T) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (prefSum r i.1 ≤ a.1 ∧ a.1 < prefSum r (i.1 + 1))

private lemma blockOwner_eq_some_iff {n T : ℕ} (r : Fin n → ℕ) (a : Fin T) (i : Fin n) :
    blockOwner r a = some i ↔ prefSum r i.1 ≤ a.1 ∧ a.1 < prefSum r (i.1 + 1) := by
  unfold blockOwner
  have huniq : ∀ j₁ j₂ : Fin n,
      (prefSum r j₁.1 ≤ a.1 ∧ a.1 < prefSum r (j₁.1 + 1)) →
      (prefSum r j₂.1 ≤ a.1 ∧ a.1 < prefSum r (j₂.1 + 1)) → j₁ = j₂ := by
    intro j₁ j₂ h1 h2
    by_contra hne
    have hlt : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := by
      have : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
      omega
    rcases hlt with h | h
    · have := prefSum_mono r (show j₁.1 + 1 ≤ j₂.1 by omega); omega
    · have := prefSum_mono r (show j₂.1 + 1 ≤ j₁.1 by omega); omega
  constructor
  · intro h
    have hp := List.find?_some h
    simpa only [decide_eq_true_eq] using hp
  · intro hi
    cases hfind : (List.finRange n).find?
        (fun j => decide (prefSum r j.1 ≤ a.1 ∧ a.1 < prefSum r (j.1 + 1))) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp [hi] at hnone
    | some j =>
      have hj : prefSum r j.1 ≤ a.1 ∧ a.1 < prefSum r (j.1 + 1) := by
        simpa only [decide_eq_true_eq] using List.find?_some hfind
      rw [huniq j i hj hi]

private lemma blockOwner_eq_none_iff {n T : ℕ} (r : Fin n → ℕ) (a : Fin T) :
    blockOwner r a = none ↔ prefSum r n ≤ a.1 := by
  constructor
  · intro hnone
    by_contra hlt
    have ha : a.1 < prefSum r n := Nat.lt_of_not_ge hlt
    have hex : ∃ k : ℕ, k ≤ n ∧ a.1 < prefSum r k := ⟨n, le_rfl, ha⟩
    classical
    let k := Nat.find hex
    have hk_spec : k ≤ n ∧ a.1 < prefSum r k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have := hk_spec.2
      rw [hk0, prefSum_zero] at this; omega
    let i : Fin n := ⟨k - 1, by omega⟩
    have hi_le : prefSum r i.1 ≤ a.1 := by
      by_contra hlt'
      exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, Nat.lt_of_not_ge hlt'⟩
    have hi_lt : a.1 < prefSum r (i.1 + 1) := by
      have hrw : i.1 + 1 = k := by dsimp [i]; omega
      rw [hrw]; exact hk_spec.2
    have hsome := (blockOwner_eq_some_iff r a i).mpr ⟨hi_le, hi_lt⟩
    rw [hnone] at hsome
    cases hsome
  · intro hge
    cases h : blockOwner r a with
    | none => rfl
    | some i =>
      have hi := (blockOwner_eq_some_iff r a i).mp h
      have hle := prefSum_mono r (show i.1 + 1 ≤ n by omega)
      omega

private lemma card_blockOwner_eq_some {n T : ℕ} (r : Fin n → ℕ) (hST : prefSum r n ≤ T) (i : Fin n) :
    (Finset.univ.filter fun a : Fin T => blockOwner r a = some i).card = r i := by
  have hIco : (Finset.univ.filter fun a : Fin T => blockOwner r a = some i).card =
      (Finset.Ico (prefSum r i.1) (prefSum r (i.1 + 1))).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      have h := (blockOwner_eq_some_iff r a i).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_Ico.mpr h
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      have hle := prefSum_mono r (show i.1 + 1 ≤ n by omega)
      refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (blockOwner_eq_some_iff r ⟨k, by omega⟩ i).mpr ⟨h1, h2⟩
  rw [hIco, Nat.card_Ico, prefSum_succ]
  omega

/-- Auxiliary base-type graph on `Fin n ⊕ Fin T ⊕ Fin T` extending `G₀ : SimpleGraph (Fin n)`. -/
private def extAdj {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) (r : Fin n → ℕ) :
    (Fin n ⊕ Fin T ⊕ Fin T) → (Fin n ⊕ Fin T ⊕ Fin T) → Prop
  | Sum.inl u, Sum.inl v => G₀.Adj u v
  | Sum.inl u, Sum.inr (Sum.inl a) => blockOwner r a = some u
  | Sum.inr (Sum.inl a), Sum.inl u => blockOwner r a = some u
  | Sum.inr (Sum.inl a), Sum.inr (Sum.inr b) => a.1 ≤ b.1
  | Sum.inr (Sum.inr b), Sum.inr (Sum.inl a) => a.1 ≤ b.1
  | _, _ => False

private def extGraph {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) (r : Fin n → ℕ) :
    SimpleGraph (Fin n ⊕ Fin T ⊕ Fin T) where
  Adj := extAdj T G₀ r
  symm := ⟨by
    rintro (u | a | b) (v | c | d) h <;> simp only [extAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | a | b) h <;> simp only [extAdj] at h
    exact G₀.ne_of_adj h rfl⟩

private instance {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj] (r : Fin n → ℕ) :
    DecidableRel (extGraph T G₀ r).Adj := by
  intro x y
  rcases x with u | a | b <;> rcases y with v | c | d <;>
    dsimp [extGraph, extAdj] <;> infer_instance

private lemma extGraph_cliqueFree_three {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) (r : Fin n → ℕ)
    (hG₀ : G₀.CliqueFree 3) : (extGraph T G₀ r).CliqueFree 3 := by
  intro s hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have axy : (extGraph T G₀ r).Adj x y := hs.1 (by simp) (by simp) hxy
  have axz : (extGraph T G₀ r).Adj x z := hs.1 (by simp) (by simp) hxz
  have ayz : (extGraph T G₀ r).Adj y z := hs.1 (by simp) (by simp) hyz
  rcases x with u | a | b <;> rcases y with v | c | d <;> rcases z with w | p | q <;>
    simp only [extGraph, extAdj] at axy axz ayz
  · -- all three in Fin n
    apply hG₀ {u, v, w}
    refine ⟨?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs₁ hs₂
      rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl
      all_goals first
        | exact (hne rfl).elim | exact axy | exact axy.symm
        | exact axz | exact axz.symm | exact ayz | exact ayz.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ayz.ne]
      · simp [axy.ne, axz.ne]
  · -- u, v in Fin n; p in L: blockOwner r p = some u and some v forces u = v
    rw [axz] at ayz
    exact axy.ne (Option.some.inj ayz)
  · -- u, w in Fin n; c in L
    rw [axy] at ayz
    exact axz.ne (Option.some.inj ayz)
  · -- v, w in Fin n; a in L
    rw [axy] at axz
    exact ayz.ne (Option.some.inj axz)

private lemma extGraph_degree_inl {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (r : Fin n → ℕ) (hST : prefSum r n ≤ T) (u : Fin n) :
    (extGraph T G₀ r).degree (Sum.inl u) = G₀.degree u + r u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← G₀.card_neighborFinset_eq_degree,
    ← card_blockOwner_eq_some r hST u]
  let S1 : Finset (Fin n ⊕ Fin T ⊕ Fin T) := (G₀.neighborFinset u).image Sum.inl
  let S2 : Finset (Fin n ⊕ Fin T ⊕ Fin T) :=
    (Finset.univ.filter fun a : Fin T => blockOwner r a = some u).image (fun a => Sum.inr (Sum.inl a))
  have hEq : (extGraph T G₀ r).neighborFinset (Sum.inl u) = S1 ∪ S2 := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases x with v | a | b
    · simp [extGraph, extAdj]
    · simp [extGraph, extAdj]
    · simp [extGraph, extAdj]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a, _, h⟩
    cases h
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]

private lemma extGraph_degree_L {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (r : Fin n → ℕ) (a : Fin T) :
    (extGraph T G₀ r).degree (Sum.inr (Sum.inl a)) =
      (if a.1 < prefSum r n then 1 else 0) + (T - a.1) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 : Finset (Fin n ⊕ Fin T ⊕ Fin T) :=
    (Finset.univ.filter fun u : Fin n => blockOwner r a = some u).image Sum.inl
  let S2 : Finset (Fin n ⊕ Fin T ⊕ Fin T) :=
    (Finset.univ.filter fun b : Fin T => a.1 ≤ b.1).image (fun b => Sum.inr (Sum.inr b))
  have hEq : (extGraph T G₀ r).neighborFinset (Sum.inr (Sum.inl a)) = S1 ∪ S2 := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases x with u | c | b
    · simp [extGraph, extAdj]
    · simp [extGraph, extAdj]
    · simp [extGraph, extAdj]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
    cases h
  have hS1 : S1.card = if a.1 < prefSum r n then 1 else 0 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    by_cases ha : a.1 < prefSum r n
    · rw [ite_eq_left ha]
      cases h : blockOwner r a with
      | none =>
        have := (blockOwner_eq_none_iff r a).mp h; omega
      | some u =>
        have hf : (Finset.univ.filter fun v : Fin n => some u = some v) = {u} := by
          ext v; simp [eq_comm]
        rw [hf, Finset.card_singleton]
    · rw [ite_eq_right ha]
      have hnone : blockOwner r a = none := (blockOwner_eq_none_iff r a).mpr (by omega)
      have hf : (Finset.univ.filter fun v : Fin n => blockOwner r a = some v) = ∅ := by
        ext v; simp [hnone]
      rw [hf, Finset.card_empty]
  have hS2 : S2.card = T - a.1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]
    have hbij : (Finset.univ.filter fun b : Fin T => a.1 ≤ b.1).card = (Finset.Ico a.1 T).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.2⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hEq, Finset.card_union_of_disjoint hdisj, hS1, hS2]

private lemma extGraph_degree_R {n : ℕ} (T : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (r : Fin n → ℕ) (b : Fin T) :
    (extGraph T G₀ r).degree (Sum.inr (Sum.inr b)) = b.1 + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset (Fin n ⊕ Fin T ⊕ Fin T) :=
    (Finset.univ.filter fun a : Fin T => a.1 ≤ b.1).image (fun a => Sum.inr (Sum.inl a))
  have hEq : (extGraph T G₀ r).neighborFinset (Sum.inr (Sum.inr b)) = S := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, S, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases x with u | a | c
    · simp [extGraph, extAdj]
    · simp [extGraph, extAdj]
    · simp [extGraph, extAdj]
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]
  have hbij : (Finset.univ.filter fun a : Fin T => a.1 ≤ b.1).card = (Finset.range (b.1 + 1)).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ b.1 by omega⟩, rfl⟩
  rw [hbij, Finset.card_range]

end ProofHelpers

set_option linter.unusedVariables false in
omit [DecidableEq α] in
/-- **Theorem 2.** Every triangle-free graph is an induced subgraph of one
with `f = 3`. -/
theorem theorem2 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn: G.Connected)
    (h : G.CliqueFree 3) :
    ∃ (β : Type*) (_ : Fintype β) (H : SimpleGraph β) (_ : DecidableRel H.Adj) (i : G ↪g H),
      H.CliqueFree 3 ∧ degreeSequenceMultiplicity H = 3 := by
  classical
  set n := Fintype.card α
  have hn_pos : 0 < n := by
    have : Nonempty α := h_conn.nonempty
    exact Fintype.card_pos
  let e : α ≃ Fin n := Fintype.equivFin α
  let G₀ : SimpleGraph (Fin n) := G.comap e.symm
  have hG₀_adj : ∀ u v : Fin n, G₀.Adj u v ↔ G.Adj (e.symm u) (e.symm v) := fun _ _ => Iff.rfl
  have hG₀_tri : G₀.CliqueFree 3 := by
    intro s hs
    apply h (s.image e.symm)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
      exact (hG₀_adj u v).mp (hs.1 hu hv (fun huv => hxy (congrArg e.symm huv)))
    · rw [Finset.card_image_of_injective _ e.symm.injective, hs.2]
  let r : Fin n → ℕ := fun u => (n + 1 + u.1) - G₀.degree u
  set S := prefSum r n
  set T := S + 2 * n + 1
  have hST : S ≤ T := by omega
  let H₀ : SimpleGraph (Fin n ⊕ Fin T ⊕ Fin T) := extGraph T G₀ r
  -- Lift to arbitrary target universe via ULift
  let β := ULift (Fin n ⊕ Fin T ⊕ Fin T)
  let H : SimpleGraph β := H₀.comap ULift.down
  let emb : G ↪g H :=
    { toFun := fun x => ULift.up (Sum.inl (e x))
      inj' := fun x y hxy => e.injective (Sum.inl.inj (congrArg ULift.down hxy))
      map_rel_iff' := fun {x y} => by
        change H₀.Adj (Sum.inl (e x)) (Sum.inl (e y)) ↔ G.Adj x y
        change G₀.Adj (e x) (e y) ↔ G.Adj x y
        rw [hG₀_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  have hH_tri : H.CliqueFree 3 := by
    have hH₀_tri := extGraph_cliqueFree_three T G₀ r hG₀_tri
    intro s hs
    apply hH₀_tri (s.image ULift.down)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
      exact hs.1 hx' hy' (fun h' => hxy (congrArg ULift.down h'))
    · rw [Finset.card_image_of_injective _ ULift.down_injective, hs.2]
  have hdeg_lift : ∀ x : β, H.degree x = H₀.degree x.down := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.down) ?_ ?_ ?_
    · intro y hy; exact (H₀.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)
    · intro y₁ _ y₂ _ hy; exact ULift.down_injective hy
    · intro z hz; exact ⟨ULift.up z, (H.mem_neighborFinset _ _).mpr ((H₀.mem_neighborFinset _ _).mp hz), rfl⟩
  have hdeg_G₀_lt : ∀ u : Fin n, G₀.degree u < n := by
    intro u
    have := G₀.degree_lt_card_verts u
    simpa using this
  have hdeg_inl : ∀ u : Fin n, H₀.degree (Sum.inl u) = n + 1 + u.1 := by
    intro u
    rw [extGraph_degree_inl T G₀ r hST u]
    have := hdeg_G₀_lt u
    dsimp [r]; omega
  have hdeg_L : ∀ a : Fin T, H₀.degree (Sum.inr (Sum.inl a)) =
      (if a.1 < S then 1 else 0) + (T - a.1) := fun a => extGraph_degree_L T G₀ r a
  have hdeg_R : ∀ b : Fin T, H₀.degree (Sum.inr (Sum.inr b)) = b.1 + 1 := fun b =>
    extGraph_degree_R T G₀ r b
  have h_le3 : ∀ d : ℕ, (Finset.univ.filter fun x : β => H.degree x = d).card ≤ 3 := by
    intro d
    let sG : Finset β := (Finset.univ.filter fun u : Fin n => H₀.degree (Sum.inl u) = d).image
      (fun u => ULift.up (Sum.inl u))
    let sL : Finset β := (Finset.univ.filter fun a : Fin T => H₀.degree (Sum.inr (Sum.inl a)) = d).image
      (fun a => ULift.up (Sum.inr (Sum.inl a)))
    let sR : Finset β := (Finset.univ.filter fun b : Fin T => H₀.degree (Sum.inr (Sum.inr b)) = d).image
      (fun b => ULift.up (Sum.inr (Sum.inr b)))
    have hsub : Finset.univ.filter (fun x : β => H.degree x = d) ⊆ sG ∪ (sL ∪ sR) := by
      intro x hx
      have hd : H₀.degree x.down = d := by rw [← hdeg_lift x]; exact (Finset.mem_filter.mp hx).2
      rcases x with ⟨u | a | b⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩))
    have hG1 : sG.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hv).2
      rw [hdeg_inl u] at h1; rw [hdeg_inl v] at h2
      have : u = v := Fin.ext (by omega)
      rw [this]
    have hL1 : sL.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hc).2
      rw [hdeg_L a] at h1; rw [hdeg_L c] at h2
      have ha_lt := a.2; have hc_lt := c.2
      have : a = c := by
        apply Fin.ext
        by_cases h1' : a.1 < S <;> by_cases h2' : c.1 < S
        · simp only [h1', h2', ↓reduceIte] at h1 h2; omega
        · simp only [h1', h2', ↓reduceIte] at h1 h2; omega
        · simp only [h1', h2', ↓reduceIte] at h1 h2; omega
        · simp only [h1', h2', ↓reduceIte] at h1 h2; omega
      rw [this]
    have hR1 : sR.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := (Finset.mem_filter.mp hc).2
      rw [hdeg_R b] at h1; rw [hdeg_R c] at h2
      have : b = c := Fin.ext (by omega)
      rw [this]
    calc (Finset.univ.filter fun x : β => H.degree x = d).card
        ≤ (sG ∪ (sL ∪ sR)).card := Finset.card_le_card hsub
      _ ≤ sG.card + (sL ∪ sR).card := Finset.card_union_le _ _
      _ ≤ sG.card + (sL.card + sR.card) := by have := Finset.card_union_le sL sR; omega
      _ ≤ 3 := by omega
  have h_ex3 : ∃ d : ℕ, (Finset.univ.filter fun x : β => H.degree x = d).card = 3 := by
    refine ⟨n + 1, ?_⟩
    let x₁ : β := ULift.up (Sum.inl ⟨0, hn_pos⟩)
    let x₂ : β := ULift.up (Sum.inr (Sum.inl ⟨T - (n + 1), by omega⟩))
    let x₃ : β := ULift.up (Sum.inr (Sum.inr ⟨n, by omega⟩))
    have h12 : x₁ ≠ x₂ := by intro h; cases congrArg ULift.down h
    have h13 : x₁ ≠ x₃ := by intro h; cases congrArg ULift.down h
    have h23 : x₂ ≠ x₃ := by intro h; cases Sum.inr.inj (congrArg ULift.down h)
    have hmem1 : x₁ ∈ Finset.univ.filter (fun x : β => H.degree x = n + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_lift, x₁]
      rw [hdeg_inl]; simp
    have hmem2 : x₂ ∈ Finset.univ.filter (fun x : β => H.degree x = n + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_lift, x₂]
      rw [hdeg_L]
      have hgeS : ¬(T - (n + 1) < S) := by omega
      simp only [hgeS, ↓reduceIte]; omega
    have hmem3 : x₃ ∈ Finset.univ.filter (fun x : β => H.degree x = n + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_lift, x₃]
      rw [hdeg_R]
    have hsub3 : ({x₁, x₂, x₃} : Finset β) ⊆ Finset.univ.filter (fun x : β => H.degree x = n + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem1
      · exact hmem2
      · exact hmem3
    have hcard3 : ({x₁, x₂, x₃} : Finset β).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hge3 : 3 ≤ (Finset.univ.filter fun x : β => H.degree x = n + 1).card :=
      hcard3 ▸ Finset.card_le_card hsub3
    have hle3 := h_le3 (n + 1)
    omega
  exact ⟨β, inferInstance, H, inferInstance, emb, hH_tri,
    degreeSequenceMultiplicity_eq_three H h_le3 h_ex3⟩

end SimpleGraph

#print axioms SimpleGraph.theorem2
