import Mathlib

/-!
# Standalone Lean 4 Proofs for `Erdos934` (`upper` + `ccjk_conjecture_false`)

Target file: `FormalConjectures/ErdosProblems/934.lean`
Targets (2 × 100% unlinked `@[category research solved]` `sorry`, live-verified 0 conflicting open PRs):
1. `Erdos934.erdos_934.variants.upper` (`#L128-L130`):
   Cambie–Cames van Batenburg–de Joannis de Verclos–Kang [CCJK22, Theorem 6]:
   `∀ t d : ℕ, 1 ≤ t → 2 * h t d ≤ 3 * d ^ t + 2`.
2. `Erdos934.erdos_934.variants.ccjk_conjecture_false` (`#L159-L161`):
   Kumar–Mohar–Pragada [KMP26, Conjecture 1.9 & Lemma 3.1]:
   `¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2`, proved via the odd graph `KG(7, 3)` on 35 vertices.
-/

open Filter SimpleGraph
open scoped Classical

namespace Erdos934

/-! ### Verbatim Definitions from `FormalConjectures/ErdosProblems/934.lean` -/

def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

private theorem h_le {t d m : ℕ}
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t) :
    h t d ≤ m := by
  unfold h
  exact Nat.sInf_le hm

/-! ### Part 1: Basic `SimpleGraph` Distance and Edge-Counting Helpers -/

private lemma mem_nf {V : Type*} [Fintype V] (G : SimpleGraph V) {v w : V} :
    w ∈ G.neighborFinset v ↔ G.Adj v w :=
  G.mem_neighborFinset v w

private lemma edist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.edist u v ≤ 1 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)

private lemma edist_eq_one_iff_adj {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.edist u v = 1 ↔ G.Adj u v := by
  constructor
  · intro h1
    have hne : G.edist u v ≠ ⊤ := by rw [h1]; exact ENat.natCast_ne_top 1
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    have hlen : p.length = 1 := Nat.cast_injective (hp.trans h1)
    cases p with
    | nil => simp at hlen
    | @cons _ w _ huw q =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      cases q with
      | nil => exact huw
      | cons _ _ => simp at hlen
  · intro huv
    have hle : G.edist u v ≤ 1 := edist_le_one_of_adj huv
    have hne0 : G.edist u v ≠ 0 := fun h0 =>
      G.ne_of_adj huv (SimpleGraph.edist_eq_zero_iff.mp h0)
    cases hd : G.edist u v with
    | top => rw [hd] at hle; exact absurd hle (by decide)
    | coe k =>
      rw [hd] at hle hne0
      have hk1 : k ≤ 1 := by exact_mod_cast hle
      have hk0 : k ≠ 0 := fun h0 => hne0 (by simp [h0])
      have : k = 1 := by omega
      simp [this]

private lemma edist_eq_succ_exists_adj {V : Type*} {G : SimpleGraph V} {u x : V} {m : ℕ}
    (hdist : G.edist u x = ((m + 1 : ℕ) : ℕ∞)) :
    ∃ y : V, G.Adj y x ∧ G.edist u y = (m : ℕ∞) := by
  have hne : G.edist u x ≠ ⊤ := by rw [hdist]; exact ENat.natCast_ne_top _
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
  have hlen : p.reverse.length = m + 1 := by
    rw [SimpleGraph.Walk.length_reverse]
    have hcast : (p.length : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := hp.trans hdist
    exact Nat.cast_injective hcast
  cases hr : p.reverse with
  | nil =>
    rw [hr] at hlen
    simp at hlen
  | @cons _ y _ hxy q =>
    refine ⟨y, hxy.symm, ?_⟩
    rw [hr, SimpleGraph.Walk.length_cons] at hlen
    have hqlen : q.length = m := by omega
    have hle : G.edist u y ≤ (m : ℕ∞) := by
      have h1 := G.edist_le q.reverse
      rw [SimpleGraph.Walk.length_reverse, hqlen] at h1
      exact h1
    have hge : (m : ℕ∞) ≤ G.edist u y := by
      have htri : G.edist u x ≤ G.edist u y + G.edist y x := G.edist_triangle
      have h1 : G.edist y x ≤ 1 := edist_le_one_of_adj hxy.symm
      rw [hdist] at htri
      have hsum : ((m + 1 : ℕ) : ℕ∞) ≤ G.edist u y + 1 := le_trans htri (add_le_add le_rfl h1)
      cases hdy : G.edist u y with
      | top => exact le_top
      | coe k =>
        rw [hdy] at hsum
        have hk : m + 1 ≤ k + 1 := by exact_mod_cast hsum
        exact_mod_cast (show m ≤ k by omega)
    exact le_antisymm hle hge

private lemma neighborSet_ncard_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard = (G.neighborFinset v).card := by
  have hcoe : ((G.neighborFinset v : Finset V) : Set V) = G.neighborSet v := by
    ext w; simp
  have h1 := congrArg Set.ncard hcoe
  rw [Set.ncard_coe_finset] at h1
  exact h1.symm

private lemma edgeSet_ncard_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  have hcoe : ((G.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) = G.edgeSet := by
    ext e; simp
  have h1 := congrArg Set.ncard hcoe
  rw [Set.ncard_coe_finset] at h1
  exact h1.symm

private noncomputable def edgesWithin {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

private noncomputable def edgesBetween {V : Type*} [Fintype V] (G : SimpleGraph V) (S T : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∃ a ∈ S, a ∈ e) ∧ (∃ b ∈ T, b ∈ e))

private noncomputable def edgesTouching {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ a ∈ S, a ∈ e)

private lemma mem_edgesWithin {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ edgesWithin G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S :=
  Finset.mem_filter

private lemma mem_edgesBetween {V : Type*} [Fintype V] {G : SimpleGraph V} {S T : Finset V} {e : Sym2 V} :
    e ∈ edgesBetween G S T ↔ e ∈ G.edgeFinset ∧ (∃ a ∈ S, a ∈ e) ∧ (∃ b ∈ T, b ∈ e) :=
  Finset.mem_filter

private lemma mem_edgesTouching {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ edgesTouching G S ↔ e ∈ G.edgeFinset ∧ ∃ a ∈ S, a ∈ e :=
  Finset.mem_filter

/-- Weighted double counting for edges inside a vertex subset `S`. -/
private lemma sum_edges_within {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (f : V → ℝ) :
    ∑ e ∈ edgesWithin G S,
        e.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩ =
      ∑ x ∈ S, ((S ∩ G.neighborFinset x).card : ℝ) * f x := by
  let E := edgesWithin G S
  let P : Finset (Σ _x : V, V) := S.sigma (fun x => S ∩ G.neighborFinset x)
  have hP_sum : ∑ p ∈ P, f p.1 = ∑ x ∈ S, ((S ∩ G.neighborFinset x).card : ℝ) * f x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hP_sum]
  symm
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := by
    intro ⟨a, b⟩ hp
    simp only [P, Finset.mem_sigma, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2.2, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hp.1
    · exact hp.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he => ?_
  have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  have heS : ∀ v ∈ e, v ∈ S := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := heG
    have hne : a ≠ b := G.ne_of_adj hab
    have haS : a ∈ S := heS a (by simp)
    have hbS : b ∈ S := heS b (by simp)
    have hfib : P.filter (fun p => s(p.1, p.2) = s(a, b)) =
        ({⟨a, b⟩, ⟨b, a⟩} : Finset (Σ _x : V, V)) := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_sigma, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        Sigma.mk.inj_iff, heq_eq_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨haS, hbS, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hbS, haS, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro hEq; exact hne (congrArg Sigma.fst hEq))]
    rfl

private lemma two_mul_card_edges_within {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    2 * (edgesWithin G S).card =
      ∑ x ∈ S, (S ∩ G.neighborFinset x).card := by
  have hR := sum_edges_within G S (fun _ => (1 : ℝ))
  have hL : ∑ e ∈ edgesWithin G S,
      e.lift ⟨fun _ _ => (1 : ℝ) + 1, fun _ _ => add_comm _ _⟩ =
      2 * ((edgesWithin G S).card : ℝ) := by
    have hconst : ∀ e ∈ edgesWithin G S,
        e.lift ⟨fun _ _ => (1 : ℝ) + 1, fun _ _ => add_comm _ _⟩ = 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => change (1 : ℝ) + 1 = 2; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hL] at hR
  simp only [mul_one] at hR
  exact_mod_cast hR

/-- Counting edges between two disjoint vertex subsets `S` and `T`. -/
private lemma card_edges_between {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S T : Finset V} (hdisj : Disjoint S T) :
    (edgesBetween G S T).card =
      ∑ x ∈ T, (S ∩ G.neighborFinset x).card := by
  dsimp only [edgesBetween]
  let P : Finset (Σ _x : V, V) := T.sigma (fun x => S ∩ G.neighborFinset x)
  have hPcard : P.card = ∑ x ∈ T, (S ∩ G.neighborFinset x).card := Finset.card_sigma _ _
  rw [← hPcard]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [P, Finset.mem_sigma, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2.2, ?_, ?_⟩
    · exact ⟨y, hp.2.1, by simp⟩
    · exact ⟨x, hp.1, by simp⟩
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
    simp only [P, Finset.mem_sigma, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    rw [Sym2.eq, Sym2.rel_iff'] at hEq
    rcases hEq with h | h
    · simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.1 (by simp [h.2])
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      exfalso
      exact Finset.disjoint_left.mp hdisj hp₁.2.1 (h.2 ▸ hp₂.1)
  · intro e he
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    obtain ⟨⟨a, haS, hae⟩, ⟨b, hbT, hbe⟩⟩ := (Finset.mem_filter.mp he).2
    have hab_ne : a ≠ b := fun hEq => Finset.disjoint_left.mp hdisj haS (hEq ▸ hbT)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := heG
      rcases Sym2.mem_iff.mp hae with h1 | h1 <;> rcases Sym2.mem_iff.mp hbe with h2 | h2
      · exact absurd (h1.trans h2.symm) hab_ne
      · refine ⟨⟨v, u⟩, ?_, Sym2.eq_swap⟩
        simp only [P, Finset.mem_sigma, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨h2 ▸ hbT, h1 ▸ haS, huv.symm⟩
      · refine ⟨⟨u, v⟩, ?_, rfl⟩
        simp only [P, Finset.mem_sigma, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨h2 ▸ hbT, h1 ▸ haS, huv⟩
      · exact absurd (h1.trans h2.symm) hab_ne

/-! ### Part 2: BFS Layers, Weight Function, and CCJK22 Theorem 6 (`erdos_934.variants.upper`) -/

private noncomputable def bfsLayer {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (m : ℕ) :
    Finset V :=
  Finset.univ.filter (fun x => G.edist v x = (m : ℕ∞))

private noncomputable def layerWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ℕ → V → ℕ
  | 0, _ => 0
  | 1, x => if x ∈ bfsLayer G v 1 then 1 else 0
  | m + 2, x =>
      if x ∈ bfsLayer G v (m + 2) then
        ∑ y ∈ bfsLayer G v (m + 1) ∩ G.neighborFinset x, layerWeight G v (m + 1) y
      else 0

private lemma bfsLayer_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    bfsLayer G v 0 = {v} := by
  ext x
  simp only [bfsLayer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
  exact eq_comm

private lemma bfsLayer_one {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    bfsLayer G v 1 = G.neighborFinset v := by
  ext x
  simp only [bfsLayer, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one,
    edist_eq_one_iff_adj, SimpleGraph.mem_neighborFinset]

private lemma bfsLayer_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {a b : ℕ} (hab : a ≠ b) : Disjoint (bfsLayer G v a) (bfsLayer G v b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  have h1 : G.edist v x = (a : ℕ∞) := (Finset.mem_filter.mp ha).2
  have h2 : G.edist v x = (b : ℕ∞) := (Finset.mem_filter.mp hb).2
  exact hab (Nat.cast_injective (h1.symm.trans h2))

private lemma layerWeight_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ∀ m : ℕ, 1 ≤ m → ∀ x ∈ bfsLayer G v m, 1 ≤ layerWeight G v m x := by
  intro m hm
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction m' with
  | zero =>
    intro x hx
    simp [layerWeight, hx]
  | succ k ih =>
    intro x hx
    have hdist : G.edist v x = ((k + 1 + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hx).2
    obtain ⟨y, hyx, hydist⟩ := edist_eq_succ_exists_adj hdist
    have hyN : y ∈ bfsLayer G v (k + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hydist⟩
    have hyMem : y ∈ bfsLayer G v (k + 1) ∩ G.neighborFinset x :=
      Finset.mem_inter.mpr ⟨hyN, (mem_nf G).mpr hyx.symm⟩
    have hpos_y : 1 ≤ layerWeight G v (k + 1) y := ih (by omega) y hyN
    have hle : layerWeight G v (k + 1) y ≤
        ∑ z ∈ bfsLayer G v (k + 1) ∩ G.neighborFinset x, layerWeight G v (k + 1) z :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hyMem
    change 1 ≤ if x ∈ bfsLayer G v (k + 2) then
      ∑ z ∈ bfsLayer G v (k + 1) ∩ G.neighborFinset x, layerWeight G v (k + 1) z else 0
    simp only [hx, ↓reduceIte]
    exact le_trans hpos_y hle

private lemma card_prev_le_layerWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (hm : 1 ≤ m) {x : V} (hx : x ∈ bfsLayer G v (m + 1)) :
    (bfsLayer G v m ∩ G.neighborFinset x).card ≤ layerWeight G v (m + 1) x := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change (bfsLayer G v (m' + 1) ∩ G.neighborFinset x).card ≤
    if x ∈ bfsLayer G v (m' + 2) then
      ∑ y ∈ bfsLayer G v (m' + 1) ∩ G.neighborFinset x, layerWeight G v (m' + 1) y else 0
  simp only [hx, ↓reduceIte]
  calc (bfsLayer G v (m' + 1) ∩ G.neighborFinset x).card
      = ∑ _y ∈ bfsLayer G v (m' + 1) ∩ G.neighborFinset x, 1 := by simp
    _ ≤ ∑ y ∈ bfsLayer G v (m' + 1) ∩ G.neighborFinset x, layerWeight G v (m' + 1) y :=
        Finset.sum_le_sum fun y hy => layerWeight_pos G v (m' + 1) (by omega) y (Finset.mem_inter.mp hy).1

private lemma card_reach_le_layerWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ∀ m : ℕ, 1 ≤ m → ∀ x ∈ bfsLayer G v m,
      ((bfsLayer G v 1).filter (fun u => G.edist u x ≤ ((m - 1 : ℕ) : ℕ∞))).card ≤
        layerWeight G v m x := by
  intro m hm
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction m' with
  | zero =>
    intro x hx
    have hsub : (bfsLayer G v 1).filter (fun u => G.edist u x ≤ ((0 : ℕ) : ℕ∞)) ⊆ {x} := by
      intro u hu
      have h0 : G.edist u x = 0 := le_antisymm (Finset.mem_filter.mp hu).2 bot_le
      exact Finset.mem_singleton.mpr (SimpleGraph.edist_eq_zero_iff.mp h0)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    simpa [layerWeight, hx] using hle
  | succ k ih =>
    intro x hx
    have hxdist : G.edist v x = ((k + 2 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hx).2
    let S : Finset V := (bfsLayer G v 1).filter (fun u => G.edist u x ≤ ((k + 1 : ℕ) : ℕ∞))
    have hsub : S ⊆ (bfsLayer G v (k + 1) ∩ G.neighborFinset x).biUnion
        (fun y => (bfsLayer G v 1).filter (fun u => G.edist u y ≤ ((k : ℕ) : ℕ∞))) := by
      intro u hu
      have hu1 : u ∈ bfsLayer G v 1 := (Finset.mem_filter.mp hu).1
      have huv : G.Adj v u := (mem_nf G).mp (bfsLayer_one G v ▸ hu1)
      have hux_le : G.edist u x ≤ ((k + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hu).2
      have hux_ge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist u x := by
        have htri : G.edist v x ≤ G.edist v u + G.edist u x := G.edist_triangle
        have h1 : G.edist v u ≤ 1 := edist_le_one_of_adj huv
        rw [hxdist] at htri
        have hsum : ((k + 2 : ℕ) : ℕ∞) ≤ 1 + G.edist u x := le_trans htri (add_le_add h1 le_rfl)
        cases hdu : G.edist u x with
        | top => exact le_top
        | coe r =>
          rw [hdu] at hsum
          have hr : k + 2 ≤ 1 + r := by exact_mod_cast hsum
          exact_mod_cast (show k + 1 ≤ r by omega)
      have hux_eq : G.edist u x = ((k + 1 : ℕ) : ℕ∞) := le_antisymm hux_le hux_ge
      obtain ⟨y, hyx, huy⟩ := edist_eq_succ_exists_adj hux_eq
      have hvy_le : G.edist v y ≤ ((k + 1 : ℕ) : ℕ∞) := by
        calc G.edist v y ≤ G.edist v u + G.edist u y := G.edist_triangle
          _ ≤ 1 + (k : ℕ∞) := add_le_add (edist_le_one_of_adj huv) (le_of_eq huy)
          _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast; omega
      have hvy_ge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist v y := by
        have htri : G.edist v x ≤ G.edist v y + G.edist y x := G.edist_triangle
        rw [hxdist] at htri
        have hsum : ((k + 2 : ℕ) : ℕ∞) ≤ G.edist v y + 1 :=
          le_trans htri (add_le_add le_rfl (edist_le_one_of_adj hyx))
        cases hdy : G.edist v y with
        | top => exact le_top
        | coe r =>
          rw [hdy] at hsum
          have hr : k + 2 ≤ r + 1 := by exact_mod_cast hsum
          exact_mod_cast (show k + 1 ≤ r by omega)
      have hyN : y ∈ bfsLayer G v (k + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_antisymm hvy_le hvy_ge⟩
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_inter.mpr ⟨hyN, (mem_nf G).mpr hyx.symm⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hu1, le_of_eq huy⟩
    change S.card ≤ if x ∈ bfsLayer G v (k + 2) then
      ∑ y ∈ bfsLayer G v (k + 1) ∩ G.neighborFinset x, layerWeight G v (k + 1) y else 0
    simp only [hx, ↓reduceIte]
    calc S.card
        ≤ ((bfsLayer G v (k + 1) ∩ G.neighborFinset x).biUnion
            (fun y => (bfsLayer G v 1).filter (fun u => G.edist u y ≤ ((k : ℕ) : ℕ∞)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ bfsLayer G v (k + 1) ∩ G.neighborFinset x,
            ((bfsLayer G v 1).filter (fun u => G.edist u y ≤ ((k : ℕ) : ℕ∞))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y ∈ bfsLayer G v (k + 1) ∩ G.neighborFinset x, layerWeight G v (k + 1) y :=
          Finset.sum_le_sum fun y hy => ih (by omega) y (Finset.mem_inter.mp hy).1

/-- Recurrence with horizontal edges inside `bfsLayer G v m`:
`W(m+1) + 2 * H(m) ≤ (j - 1) * W(m)`. -/
private lemma layerWeight_sum_step {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {j m : ℕ} (hm : 1 ≤ m) (hdeg : ∀ x : V, (G.neighborFinset x).card ≤ j) :
    (∑ x ∈ bfsLayer G v (m + 1), layerWeight G v (m + 1) x) +
      2 * (edgesWithin G (bfsLayer G v m)).card ≤
      (j - 1) * (∑ y ∈ bfsLayer G v m, layerWeight G v m y) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hW_next : ∑ x ∈ bfsLayer G v (m' + 2), layerWeight G v (m' + 2) x =
      ∑ y ∈ bfsLayer G v (m' + 1),
        (bfsLayer G v (m' + 2) ∩ G.neighborFinset y).card * layerWeight G v (m' + 1) y := by
    have h1 : ∑ x ∈ bfsLayer G v (m' + 2), layerWeight G v (m' + 2) x =
        ∑ x ∈ bfsLayer G v (m' + 2),
          ∑ y ∈ bfsLayer G v (m' + 1),
            if G.Adj y x then layerWeight G v (m' + 1) y else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      change (if x ∈ bfsLayer G v (m' + 2) then
        ∑ y ∈ bfsLayer G v (m' + 1) ∩ G.neighborFinset x, layerWeight G v (m' + 1) y else 0) = _
      simp only [hx, ↓reduceIte]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, hxy.symm⟩, fun ⟨hy, hyx⟩ => ⟨hy, hyx.symm⟩⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  have hH_le : 2 * (edgesWithin G (bfsLayer G v (m' + 1))).card ≤
      ∑ y ∈ bfsLayer G v (m' + 1),
        (bfsLayer G v (m' + 1) ∩ G.neighborFinset y).card * layerWeight G v (m' + 1) y := by
    rw [two_mul_card_edges_within]
    refine Finset.sum_le_sum fun y hy => ?_
    have hpos := layerWeight_pos G v (m' + 1) (by omega) y hy
    exact Nat.le_mul_of_pos_right _ hpos
  rw [hW_next, Finset.mul_sum]
  calc (∑ y ∈ bfsLayer G v (m' + 1),
          (bfsLayer G v (m' + 2) ∩ G.neighborFinset y).card * layerWeight G v (m' + 1) y) +
        2 * (edgesWithin G (bfsLayer G v (m' + 1))).card
      ≤ (∑ y ∈ bfsLayer G v (m' + 1),
          (bfsLayer G v (m' + 2) ∩ G.neighborFinset y).card * layerWeight G v (m' + 1) y) +
        (∑ y ∈ bfsLayer G v (m' + 1),
          (bfsLayer G v (m' + 1) ∩ G.neighborFinset y).card * layerWeight G v (m' + 1) y) :=
        Nat.add_le_add_left hH_le _
    _ = ∑ y ∈ bfsLayer G v (m' + 1),
          ((bfsLayer G v (m' + 2) ∩ G.neighborFinset y).card +
            (bfsLayer G v (m' + 1) ∩ G.neighborFinset y).card) * layerWeight G v (m' + 1) y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ y ∈ bfsLayer G v (m' + 1), (j - 1) * layerWeight G v (m' + 1) y := by
        refine Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ ?_
        have hydist : G.edist v y = ((m' + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hy).2
        obtain ⟨z, hzy, hzdist⟩ := edist_eq_succ_exists_adj hydist
        have hz_prev : z ∈ bfsLayer G v m' ∩ G.neighborFinset y :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzdist⟩,
            (mem_nf G).mpr hzy.symm⟩
        have hd1 : Disjoint (bfsLayer G v (m' + 2) ∩ G.neighborFinset y)
            (bfsLayer G v (m' + 1) ∩ G.neighborFinset y) :=
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
            (bfsLayer_disjoint G v (by omega))
        have hd2 : Disjoint ((bfsLayer G v (m' + 2) ∩ G.neighborFinset y) ∪
            (bfsLayer G v (m' + 1) ∩ G.neighborFinset y))
            (bfsLayer G v m' ∩ G.neighborFinset y) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (bfsLayer_disjoint G v (by omega)),
            Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (bfsLayer_disjoint G v (by omega))⟩
        have hsub : ((bfsLayer G v (m' + 2) ∩ G.neighborFinset y) ∪
            (bfsLayer G v (m' + 1) ∩ G.neighborFinset y)) ∪
            (bfsLayer G v m' ∩ G.neighborFinset y) ⊆ G.neighborFinset y := by
          intro a ha
          simp only [Finset.mem_union, Finset.mem_inter] at ha
          rcases ha with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hcard
        have hz_pos : 1 ≤ (bfsLayer G v m' ∩ G.neighborFinset y).card :=
          Finset.card_pos.mpr ⟨z, hz_prev⟩
        have hdj := hdeg y
        omega

/-- Technical rational inequality [CCJK22, Claim 2]:
for `0 ≤ m ≤ x < j`, `0 ≤ n ≤ y < j`, `x + y ≥ j`,
`((3/2)*x - m)/(j - m) + ((3/2)*y - n)/(j - n) ≥ 1`. -/
private lemma ccjk_claim_two {j x y m n : ℝ}
    (hm0 : 0 ≤ m) (hmx : m ≤ x) (hxj : x < j)
    (hn0 : 0 ≤ n) (hny : n ≤ y) (hyj : y < j)
    (hxy : j ≤ x + y) :
    1 ≤ ((3 / 2 : ℝ) * x - m) / (j - m) + ((3 / 2 : ℝ) * y - n) / (j - n) := by
  have hjm : 0 < j - m := by linarith
  have hjn : 0 < j - n := by linarith
  have hdenom : 0 < 2 * (j - m) * (j - n) := by positivity
  have hnum : 2 * j ^ 2 ≤ 3 * (x + y) * j - 3 * x * n - 3 * y * m + 2 * m * n := by
    have h1 : 0 ≤ (2 * j - (x + y)) * (x + y - j) + (x - y) ^ 2 := by nlinarith
    have h2 : 0 ≤ (3 * y - 2 * n) * (x - m) + x * (y - n) := by nlinarith
    linarith
  have hmul : 2 * (j - m) * (j - n) *
      (((3 / 2 : ℝ) * x - m) / (j - m) + ((3 / 2 : ℝ) * y - n) / (j - n)) =
      (3 * (x + y) * j - 3 * x * n - 3 * y * m + 2 * m * n) + 2 * (j - m) * (j - n) - 2 * j ^ 2 := by
    field_simp [ne_of_gt hjm, ne_of_gt hjn]
    ring
  have hge : 2 * (j - m) * (j - n) ≤
      2 * (j - m) * (j - n) *
        (((3 / 2 : ℝ) * x - m) / (j - m) + ((3 / 2 : ℝ) * y - n) / (j - n)) := by
    linarith
  nlinarith

/-- Top-layer edge bound [CCJK22, Proposition 7]: all edges of `G` incident to `bfsLayer G v t`
total at most `(3/2) * ∑ a ∈ bfsLayer G v t, layerWeight G v t a`. -/
private lemma two_mul_card_top_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {t j : ℕ} (ht : 2 ≤ t) (hj : (G.neighborFinset v).card = j)
    (hdeg : ∀ x : V, (G.neighborFinset x).card ≤ j) (hno : ¬ HasFarEdges G t) :
    2 * (edgesTouching G (bfsLayer G v t)).card ≤
      3 * ∑ a ∈ bfsLayer G v t, layerWeight G v t a := by
  let Nt := bfsLayer G v t
  let A_star : Finset V := Nt.filter (fun a => j ≤ layerWeight G v t a)
  let A_prime : Finset V := Nt.filter (fun a => layerWeight G v t a < j)
  have hN_split : A_star ∪ A_prime = Nt := by
    ext a
    simp only [A_star, A_prime, Finset.mem_union, Finset.mem_filter]
    by_cases hle : j ≤ layerWeight G v t a
    · simp [hle]
    · simp [hle, Nat.lt_of_not_ge hle]
  have hN_disj : Disjoint A_star A_prime := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hWt_split : ∑ a ∈ Nt, layerWeight G v t a =
      (∑ a ∈ A_star, layerWeight G v t a) + (∑ a ∈ A_prime, layerWeight G v t a) := by
    rw [← Finset.sum_union hN_disj, hN_split]
  let E_top := edgesTouching G Nt
  let E_star := E_top.filter (fun e => ∃ a ∈ A_star, a ∈ e)
  let E_prime := E_top.filter (fun e => ¬ ∃ a ∈ A_star, a ∈ e)
  have hEtop_split : E_top.card = E_star.card + E_prime.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [E_star, E_prime, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ a ∈ A_star, a ∈ e <;> simp [h]
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Bound `E_star.card ≤ ∑ a ∈ A_star, layerWeight G v t a`.
  have hEstar_le : E_star.card ≤ ∑ a ∈ A_star, layerWeight G v t a := by
    have hsub : E_star ⊆ A_star.biUnion (fun a => (G.neighborFinset a).image (fun b => s(a, b))) := by
      intro e he
      have heG : e ∈ G.edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      obtain ⟨a, haS, hae⟩ := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := heG
        rcases Sym2.mem_iff.mp hae with h1 | h1
        · exact Finset.mem_biUnion.mpr
            ⟨x, h1 ▸ haS, Finset.mem_image.mpr ⟨y, (mem_nf G).mpr hxy, rfl⟩⟩
        · exact Finset.mem_biUnion.mpr
            ⟨y, h1 ▸ haS, Finset.mem_image.mpr ⟨x, (mem_nf G).mpr hxy.symm, Sym2.eq_swap⟩⟩
    calc E_star.card
        ≤ (A_star.biUnion (fun a => (G.neighborFinset a).image (fun b => s(a, b)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A_star, ((G.neighborFinset a).image (fun b => s(a, b))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ A_star, (G.neighborFinset a).card :=
          Finset.sum_le_sum fun a _ => Finset.card_image_le
      _ ≤ ∑ a ∈ A_star, layerWeight G v t a :=
          Finset.sum_le_sum fun a ha => le_trans (hdeg a) (Finset.mem_filter.mp ha).2
  -- No vertex `a ∈ A_prime` is adjacent to any vertex at distance `> t` from `v`.
  have hno_up : ∀ a ∈ A_prime, ∀ b : V, G.Adj a b → G.edist v b ≤ (t : ℕ∞) := by
    intro a ha b hab
    have haNt : a ∈ Nt := (Finset.mem_filter.mp ha).1
    have hadist : G.edist v a = (t : ℕ∞) := (Finset.mem_filter.mp haNt).2
    have haw_lt : layerWeight G v t a < j := (Finset.mem_filter.mp ha).2
    by_contra hgt
    push Not at hgt
    have hvb_ge : ((t + 1 : ℕ) : ℕ∞) ≤ G.edist v b := by
      cases hdb : G.edist v b with
      | top => exact le_top
      | coe r =>
        rw [hdb] at hgt
        have hr : t < r := by exact_mod_cast hgt
        exact_mod_cast (show t + 1 ≤ r by omega)
    have hall_reach : bfsLayer G v 1 ⊆
        (bfsLayer G v 1).filter (fun u => G.edist u a ≤ ((t - 1 : ℕ) : ℕ∞)) := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      have hvu : G.Adj v u := (mem_nf G).mp (bfsLayer_one G v ▸ hu)
      have hnot : ¬ ∀ p ∈ ({v, u} : Set V), ∀ q ∈ ({a, b} : Set V),
          (t : ℕ∞) ≤ G.edist p q := fun hall => hno ⟨v, u, a, b, hvu, hab, hall⟩
      push Not at hnot
      obtain ⟨p, hp, q, hq, hlt⟩ := hnot
      have hle : G.edist p q ≤ ((t - 1 : ℕ) : ℕ∞) := by
        cases hd : G.edist p q with
        | top => rw [hd] at hlt; exact absurd hlt (not_lt.mpr le_top)
        | coe r =>
          rw [hd] at hlt
          have hr : r < t := by exact_mod_cast hlt
          exact_mod_cast (show r ≤ t - 1 by omega)
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · rw [hp, hq, hadist] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [hp, hq] at hlt
        exact absurd hlt (not_lt.mpr (le_trans (by exact_mod_cast (show t ≤ t + 1 by omega)) hvb_ge))
      · rwa [hp, hq] at hle
      · exfalso
        rw [hp, hq] at hle
        have htri : G.edist v b ≤ G.edist v u + G.edist u b := G.edist_triangle
        have hle_t : G.edist v b ≤ (t : ℕ∞) :=
          calc G.edist v b ≤ 1 + ((t - 1 : ℕ) : ℕ∞) :=
                le_trans htri (add_le_add (edist_le_one_of_adj hvu) hle)
            _ = (t : ℕ∞) := by norm_cast; omega
        exact absurd (le_trans hvb_ge hle_t) (by norm_cast; omega)
    have hcard_le := Finset.card_le_card hall_reach
    have hw_ge := card_reach_le_layerWeight G v t (by omega) a haNt
    have hN1_card : (bfsLayer G v 1).card = j := by rw [bfsLayer_one, hj]
    omega
  -- Every edge in `E_prime` is either in `E_down` (between `bfsLayer G v (t - 1)` and `A_prime`)
  -- or in `E_in` (both endpoints in `A_prime`).
  let E_down := edgesBetween G (bfsLayer G v (t - 1)) A_prime
  let E_in := edgesWithin G A_prime
  have hEprime_sub : E_prime ⊆ E_down ∪ E_in := by
    intro e he
    have heTop : e ∈ E_top := (Finset.mem_filter.mp he).1
    have hnoStar : ¬ ∃ a ∈ A_star, a ∈ e := (Finset.mem_filter.mp he).2
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heTop).1
    obtain ⟨a, haNt, hae⟩ := (Finset.mem_filter.mp heTop).2
    have haP : a ∈ A_prime := by
      have hnotS : a ∉ A_star := fun h => hnoStar ⟨a, h, hae⟩
      exact (Finset.mem_union.mp (hN_split.symm ▸ haNt)).resolve_left hnotS
    have hother : ∀ u z : V, u ∈ A_prime → G.Adj u z → z ∉ A_star →
        (z ∈ bfsLayer G v (t - 1) ∨ z ∈ A_prime) := by
      intro u z huP huz hzNotS
      have huNt : u ∈ Nt := (Finset.mem_filter.mp huP).1
      have hudist : G.edist v u = (t : ℕ∞) := (Finset.mem_filter.mp huNt).2
      have hz_le : G.edist v z ≤ (t : ℕ∞) := hno_up u huP z huz
      have hz_ge : ((t - 1 : ℕ) : ℕ∞) ≤ G.edist v z := by
        have htri : G.edist v u ≤ G.edist v z + G.edist z u := G.edist_triangle
        rw [hudist] at htri
        have hsum : (t : ℕ∞) ≤ G.edist v z + 1 :=
          le_trans htri (add_le_add le_rfl (edist_le_one_of_adj huz.symm))
        cases hdz : G.edist v z with
        | top => exact le_top
        | coe r =>
          rw [hdz] at hsum
          have hr : t ≤ r + 1 := by exact_mod_cast hsum
          exact_mod_cast (show t - 1 ≤ r by omega)
      cases hdz : G.edist v z with
      | top => rw [hdz] at hz_le; exact absurd hz_le (not_le.mpr (ENat.natCast_lt_top t))
      | coe r =>
        rw [hdz] at hz_le hz_ge
        have hr_le : r ≤ t := by exact_mod_cast hz_le
        have hr_ge : t - 1 ≤ r := by exact_mod_cast hz_ge
        by_cases hrt : r = t
        · right
          have hzNt : z ∈ Nt := Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [hdz, hrt]⟩
          exact (Finset.mem_union.mp (hN_split.symm ▸ hzNt)).resolve_left hzNotS
        · left
          have : r = t - 1 := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [hdz, this]⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := heG
      have heFin : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
      rcases Sym2.mem_iff.mp hae with h1 | h1
      · have hxP : x ∈ A_prime := h1 ▸ haP
        have hyNotS : y ∉ A_star := fun h => hnoStar ⟨y, h, by simp⟩
        rcases hother x y hxP hxy hyNotS with hyN | hyP
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨heFin, ⟨y, hyN, by simp⟩, ⟨x, hxP, by simp⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heFin, fun z hz => ?_⟩)
          rcases Sym2.mem_iff.mp hz with h2 | h2
          · exact h2 ▸ hxP
          · exact h2 ▸ hyP
      · have hyP : y ∈ A_prime := h1 ▸ haP
        have hxNotS : x ∉ A_star := fun h => hnoStar ⟨x, h, by simp⟩
        rcases hother y x hyP hxy.symm hxNotS with hxN | hxP
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨heFin, ⟨x, hxN, by simp⟩, ⟨y, hyP, by simp⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heFin, fun z hz => ?_⟩)
          rcases Sym2.mem_iff.mp hz with h2 | h2
          · exact h2 ▸ hxP
          · exact h2 ▸ hyP
  -- Apply [CCJK22, Claim 2] to `E_in` and sum with `E_down`.
  let m_cnt (a : V) : ℕ := (bfsLayer G v (t - 1) ∩ G.neighborFinset a).card
  let q_cnt (a : V) : ℕ := (A_prime ∩ G.neighborFinset a).card
  let f_val (a : V) : ℝ :=
    ((3 / 2 : ℝ) * (layerWeight G v t a : ℝ) - (m_cnt a : ℝ)) / ((j : ℝ) - (m_cnt a : ℝ))
  have hdisj_down : Disjoint (bfsLayer G v (t - 1)) A_prime :=
    Disjoint.mono_right (Finset.filter_subset _ _) (bfsLayer_disjoint G v (by omega))
  have hEdown_card : E_down.card = ∑ a ∈ A_prime, m_cnt a :=
    card_edges_between G hdisj_down
  have hmq_le : ∀ a ∈ A_prime, m_cnt a + q_cnt a ≤ j := by
    intro a _
    have hd : Disjoint (bfsLayer G v (t - 1) ∩ G.neighborFinset a) (A_prime ∩ G.neighborFinset a) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_down
    have hsub : (bfsLayer G v (t - 1) ∩ G.neighborFinset a) ∪ (A_prime ∩ G.neighborFinset a) ⊆
        G.neighborFinset a := by
      intro z hz; rcases Finset.mem_union.mp hz with h1 | h2
      · exact (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_inter.mp h2).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hcard
    exact le_trans hcard (hdeg a)
  have hm_le_w : ∀ a ∈ A_prime, m_cnt a ≤ layerWeight G v t a := by
    intro a ha
    have haNt : a ∈ bfsLayer G v t := (Finset.mem_filter.mp ha).1
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have h1 := card_prev_le_layerWeight G v (show 1 ≤ t' by omega) (ht' ▸ haNt)
    simpa [m_cnt, ht'] using h1
  have hEin_real : (E_in.card : ℝ) ≤
      ∑ a ∈ A_prime, ((3 / 2 : ℝ) * (layerWeight G v t a : ℝ) - (m_cnt a : ℝ)) := by
    have h1 : (E_in.card : ℝ) ≤
        ∑ e ∈ E_in, e.lift ⟨fun a b => f_val a + f_val b, fun _ _ => add_comm _ _⟩ := by
      calc (E_in.card : ℝ) = ∑ _e ∈ E_in, (1 : ℝ) := by simp
        _ ≤ ∑ e ∈ E_in, e.lift ⟨fun a b => f_val a + f_val b, fun _ _ => add_comm _ _⟩ := by
            refine Finset.sum_le_sum fun e he => ?_
            have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
            have heP : ∀ a ∈ e, a ∈ A_prime := (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with
            | _ a₁ a₂ =>
              change (1 : ℝ) ≤ f_val a₁ + f_val a₂
              have ha₁P : a₁ ∈ A_prime := heP a₁ (by simp)
              have ha₂P : a₂ ∈ A_prime := heP a₂ (by simp)
              have ha₁Nt : a₁ ∈ Nt := (Finset.mem_filter.mp ha₁P).1
              have ha₂Nt : a₂ ∈ Nt := (Finset.mem_filter.mp ha₂P).1
              have ha₁w : layerWeight G v t a₁ < j := (Finset.mem_filter.mp ha₁P).2
              have ha₂w : layerWeight G v t a₂ < j := (Finset.mem_filter.mp ha₂P).2
              have hsum_w : j ≤ layerWeight G v t a₁ + layerWeight G v t a₂ := by
                let S₁ := (bfsLayer G v 1).filter (fun u => G.edist u a₁ ≤ ((t - 1 : ℕ) : ℕ∞))
                let S₂ := (bfsLayer G v 1).filter (fun u => G.edist u a₂ ≤ ((t - 1 : ℕ) : ℕ∞))
                have hsub_u : bfsLayer G v 1 ⊆ S₁ ∪ S₂ := by
                  intro u hu
                  have hvu : G.Adj v u := (mem_nf G).mp (bfsLayer_one G v ▸ hu)
                  have hnot : ¬ ∀ p ∈ ({v, u} : Set V), ∀ q ∈ ({a₁, a₂} : Set V),
                      (t : ℕ∞) ≤ G.edist p q := fun hall => hno ⟨v, u, a₁, a₂, hvu, heG, hall⟩
                  push Not at hnot
                  obtain ⟨p, hp, q, hq, hlt⟩ := hnot
                  have hle : G.edist p q ≤ ((t - 1 : ℕ) : ℕ∞) := by
                    cases hd : G.edist p q with
                    | top => rw [hd] at hlt; exact absurd hlt (not_lt.mpr le_top)
                    | coe r =>
                      rw [hd] at hlt
                      have hr : r < t := by exact_mod_cast hlt
                      exact_mod_cast (show r ≤ t - 1 by omega)
                  have ha₁d : G.edist v a₁ = (t : ℕ∞) := (Finset.mem_filter.mp ha₁Nt).2
                  have ha₂d : G.edist v a₂ = (t : ℕ∞) := (Finset.mem_filter.mp ha₂Nt).2
                  rcases hp with hp | hp <;> rcases hq with hq | hq
                  · rw [hp, hq, ha₁d] at hlt; exact absurd hlt (lt_irrefl _)
                  · rw [hp, hq, ha₂d] at hlt; exact absurd hlt (lt_irrefl _)
                  · rw [hp, hq] at hle; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hle⟩)
                  · rw [hp, hq] at hle; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hle⟩)
                have hcard_u : j ≤ S₁.card + S₂.card :=
                  calc j = (bfsLayer G v 1).card := by rw [bfsLayer_one, hj]
                    _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub_u
                    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
                have hw₁ : S₁.card ≤ layerWeight G v t a₁ :=
                  card_reach_le_layerWeight G v t (by omega) a₁ ha₁Nt
                have hw₂ : S₂.card ≤ layerWeight G v t a₂ :=
                  card_reach_le_layerWeight G v t (by omega) a₂ ha₂Nt
                omega
              exact ccjk_claim_two
                (Nat.cast_nonneg _) (by exact_mod_cast hm_le_w a₁ ha₁P) (by exact_mod_cast ha₁w)
                (Nat.cast_nonneg _) (by exact_mod_cast hm_le_w a₂ ha₂P) (by exact_mod_cast ha₂w)
                (by exact_mod_cast hsum_w)
    have h2 := sum_edges_within G A_prime f_val
    have h3 : ∑ a ∈ A_prime, (q_cnt a : ℝ) * f_val a ≤
        ∑ a ∈ A_prime, ((3 / 2 : ℝ) * (layerWeight G v t a : ℝ) - (m_cnt a : ℝ)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hmw : (m_cnt a : ℝ) ≤ (layerWeight G v t a : ℝ) := by exact_mod_cast hm_le_w a ha
      have hwj : (layerWeight G v t a : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ha).2
      have hjm_pos : (0 : ℝ) < (j : ℝ) - (m_cnt a : ℝ) := by linarith
      have hf_nn : 0 ≤ f_val a := by
        dsimp [f_val]
        exact div_nonneg (by linarith [show (0 : ℝ) ≤ (layerWeight G v t a : ℝ) from Nat.cast_nonneg _])
          (le_of_lt hjm_pos)
      have hq_le : (q_cnt a : ℝ) ≤ (j : ℝ) - (m_cnt a : ℝ) := by
        have hcast : (m_cnt a : ℝ) + (q_cnt a : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmq_le a ha
        linarith
      calc (q_cnt a : ℝ) * f_val a
          ≤ ((j : ℝ) - (m_cnt a : ℝ)) * f_val a := mul_le_mul_of_nonneg_right hq_le hf_nn
        _ = (3 / 2 : ℝ) * (layerWeight G v t a : ℝ) - (m_cnt a : ℝ) := by
            dsimp [f_val]; field_simp [ne_of_gt hjm_pos]
    exact le_trans h1 (h2 ▸ h3)
  have hEprime_real : (2 : ℝ) * (E_prime.card : ℝ) ≤ 3 * (∑ a ∈ A_prime, (layerWeight G v t a : ℝ)) := by
    have hsub_c : (E_prime.card : ℝ) ≤ (E_down.card : ℝ) + (E_in.card : ℝ) := by
      have hnat : E_prime.card ≤ E_down.card + E_in.card :=
        le_trans (Finset.card_le_card hEprime_sub) (Finset.card_union_le E_down E_in)
      exact_mod_cast hnat
    have hdown_r : (E_down.card : ℝ) = ∑ a ∈ A_prime, (m_cnt a : ℝ) := by
      rw [hEdown_card]; push_cast; rfl
    have hsum_combine : (∑ a ∈ A_prime, (m_cnt a : ℝ)) +
        (∑ a ∈ A_prime, ((3 / 2 : ℝ) * (layerWeight G v t a : ℝ) - (m_cnt a : ℝ))) =
        (3 / 2 : ℝ) * (∑ a ∈ A_prime, (layerWeight G v t a : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hEprime_nat : 2 * E_prime.card ≤ 3 * ∑ a ∈ A_prime, layerWeight G v t a := by
    have hcast : ((2 * E_prime.card : ℕ) : ℝ) ≤ ((3 * ∑ a ∈ A_prime, layerWeight G v t a : ℕ) : ℝ) := by
      push_cast; exact hEprime_real
    exact_mod_cast hcast
  change 2 * E_top.card ≤ 3 * ∑ a ∈ Nt, layerWeight G v t a
  omega

/-- Core algebraic induction: for `j ≥ 2` and `t ≥ 1`,
`2 * (∑_{m=1}^{t-1} j * (j - 1)^(m - 1)) + 3 * j * (j - 1)^(t - 1) ≤ 3 * j ^ t`. -/
private lemma ccjk_geom_bound {j t : ℕ} (hj : 2 ≤ j) (ht : 1 ≤ t) :
    2 * (∑ m ∈ Finset.Ico 1 t, j * (j - 1) ^ (m - 1)) + 3 * j * (j - 1) ^ (t - 1) ≤ 3 * j ^ t := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  induction t' with
  | zero =>
    simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep : 2 * (∑ m ∈ Finset.Ico 1 (k + 2), j * (j - 1) ^ (m - 1)) +
        3 * j * (j - 1) ^ (k + 1) =
        2 * j + (j - 1) * (2 * (∑ m ∈ Finset.Ico 1 (k + 1), j * (j - 1) ^ (m - 1)) +
          3 * j * (j - 1) ^ k) := by
      have hsplit : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : (1 : ℕ) ∉ Finset.Ico 2 (k + 2) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hshift : ∑ m ∈ Finset.Ico 2 (k + 2), j * (j - 1) ^ (m - 1) =
          (j - 1) * ∑ m ∈ Finset.Ico 1 (k + 1), j * (j - 1) ^ (m - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ hEq; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
        · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hm ⊢; omega
        · intro m hm
          simp only [Finset.mem_Ico] at hm
          have heq : m - 1 = (m - 1 - 1) + 1 := by omega
          conv_lhs => rw [heq, pow_succ]
          ring
      rw [hshift]
      simp only [Nat.sub_self, pow_zero, mul_one, pow_succ]
      ring
    change 2 * (∑ m ∈ Finset.Ico 1 (k + 2), j * (j - 1) ^ (m - 1)) + 3 * j * (j - 1) ^ (k + 1) ≤
      3 * j ^ (k + 2)
    rw [hstep]
    have hmul : (j - 1) * (2 * (∑ m ∈ Finset.Ico 1 (k + 1), j * (j - 1) ^ (m - 1)) +
        3 * j * (j - 1) ^ k) ≤ (j - 1) * (3 * j ^ (k + 1)) :=
      Nat.mul_le_mul_left (j - 1) ih'
    have hpow_ge : j ≤ j ^ (k + 1) := by
      calc j = j ^ 1 := (pow_one j).symm
        _ ≤ j ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : (j - 1) * (3 * j ^ (k + 1)) + 3 * j ^ (k + 1) = 3 * j ^ (k + 2) := by
      have h1 : j = (j - 1) + 1 := by omega
      calc (j - 1) * (3 * j ^ (k + 1)) + 3 * j ^ (k + 1)
          = ((j - 1) + 1) * (3 * j ^ (k + 1)) := by ring
        _ = j * (3 * j ^ (k + 1)) := by rw [← h1]
        _ = 3 * j ^ (k + 2) := by rw [pow_succ]; ring
    omega

/-- Main edge bound for [CCJK22, Theorem 6]: if `G` on `Fin n` has maximum degree `≤ d` and
`¬ HasFarEdges G t` (`t ≥ 1`), then `2 * G.edgeFinset.card ≤ 3 * d ^ t`. -/
private lemma two_mul_edges_le_three_mul_pow {n t d : ℕ} (ht : 1 ≤ t)
    (G : SimpleGraph (Fin n)) (hdeg : ∀ v, (G.neighborFinset v).card ≤ d)
    (hno : ¬ HasFarEdges G t) :
    2 * G.edgeFinset.card ≤ 3 * d ^ t := by
  by_cases hempty : G.edgeFinset.card = 0
  · rw [hempty]; omega
  -- Pick a vertex `v` of maximum degree `j ≥ 1` in `G`.
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    induction e using Sym2.ind with
    | _ a _ => exact ⟨a, Finset.mem_univ a⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun x => (G.neighborFinset x).card) hnonempty
  let j : ℕ := (G.neighborFinset v).card
  have hj_le_d : j ≤ d := hdeg v
  have hdeg_j : ∀ x : Fin n, (G.neighborFinset x).card ≤ j := fun x => hvmax x (Finset.mem_univ x)
  have hj_pos : 1 ≤ j := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := heG
      have h1 : 1 ≤ (G.neighborFinset a).card :=
        Finset.card_pos.mpr ⟨b, (mem_nf G).mpr hab⟩
      exact le_trans h1 (hdeg_j a)
  suffices hmain : 2 * G.edgeFinset.card ≤ 3 * j ^ t by
    exact le_trans hmain (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hj_le_d t))
  -- Case `j = 1`: max degree 1 forces at most 1 edge!
  by_cases hj1 : j = 1
  · have hedge_le1 : G.edgeFinset.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
      have he₁G : e₁ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he₁
      have he₂G : e₂ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he₂
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d' =>
          have hab : G.Adj a b := he₁G
          have hcd : G.Adj c d' := he₂G
          have hcomp : ∀ u w : Fin n, u ∈ ({a, b} : Set (Fin n)) → G.Reachable u w →
              w ∈ ({a, b} : Set (Fin n)) := by
            intro u w hu ⟨p⟩
            induction p with
            | nil => exact hu
            | @cons x y z hxy q ih =>
              apply ih
              rcases hu with rfl | rfl
              · have hy : y = b := by
                  have hsub : ({y, b} : Finset (Fin n)) ⊆ G.neighborFinset x := by
                    intro z' hz'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                    rcases hz' with rfl | rfl
                    · exact (mem_nf G).mpr hxy
                    · exact (mem_nf G).mpr hab
                  have hc := Finset.card_le_card hsub
                  have hle1 : (G.neighborFinset x).card ≤ 1 := by rw [← hj1]; exact hdeg_j x
                  by_contra hne'
                  rw [Finset.card_pair hne'] at hc; omega
                exact Or.inr hy
              · have hy : y = a := by
                  have hsub : ({y, a} : Finset (Fin n)) ⊆ G.neighborFinset x := by
                    intro z' hz'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                    rcases hz' with rfl | rfl
                    · exact (mem_nf G).mpr hxy
                    · exact (mem_nf G).mpr hab.symm
                  have hc := Finset.card_le_card hsub
                  have hle1 : (G.neighborFinset x).card ≤ 1 := by rw [← hj1]; exact hdeg_j x
                  by_contra hne'
                  rw [Finset.card_pair hne'] at hc; omega
                exact Or.inl hy
          have hdisj : ∀ z ∈ ({c, d'} : Set (Fin n)), z ∉ ({a, b} : Set (Fin n)) := by
            intro z hz hzab
            have hpair : ∀ x y : Fin n, G.Adj x y → x ∈ ({a, b} : Set (Fin n)) → s(x, y) = s(a, b) := by
              intro x y hxy hxab
              have hyab : y ∈ ({a, b} : Set (Fin n)) := hcomp x y hxab ⟨SimpleGraph.Walk.cons hxy .nil⟩
              rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
              · exact absurd rfl (G.ne_of_adj hxy)
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl (G.ne_of_adj hxy)
            rcases hz with h1 | h1
            · exact hne (hpair c d' hcd (h1 ▸ hzab)).symm
            · exact hne ((hpair d' c hcd.symm (h1 ▸ hzab)).symm.trans Sym2.eq_swap)
          apply hno
          refine ⟨a, b, c, d', hab, hcd, fun p hp q hq => ?_⟩
          have hnr : ¬ G.Reachable p q := fun hr => hdisj q hq (hcomp p q hp hr)
          have htop : G.edist p q = ⊤ := by
            by_contra hne_top
            obtain ⟨w, _⟩ := G.exists_walk_of_edist_ne_top hne_top
            exact hnr ⟨w⟩
          rw [htop]
          exact le_top
    rw [hj1, one_pow]
    omega
  have hj2 : 2 ≤ j := by omega
  -- Case `t = 1`: at most `j` edges incident to `v` plus at most 1 edge avoiding `v`.
  by_cases ht1 : t = 1
  · subst ht1
    let E_v := G.edgeFinset.filter (fun e => v ∈ e)
    let E_other := G.edgeFinset.filter (fun e => v ∉ e)
    have hsplit : G.edgeFinset.card = E_v.card + E_other.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [E_v, E_other, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hEv : E_v.card = j := by
      dsimp [j]
      symm
      refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((mem_nf G).mp hu), by simp⟩
      · intro u₁ _ u₂ hu₂ hEq
        have hv2 : v ≠ u₂ := G.ne_of_adj ((mem_nf G).mp hu₂)
        rw [Sym2.eq, Sym2.rel_iff'] at hEq
        rcases hEq with h | h
        · exact (Prod.mk.inj h).2
        · exfalso; exact hv2 (Prod.mk.inj h).1
      · intro e he
        have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
        have hve : v ∈ e := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := heG
          rcases Sym2.mem_iff.mp hve with h1 | h1
          · exact ⟨b, (mem_nf G).mpr (h1 ▸ hab), h1 ▸ rfl⟩
          · exact ⟨a, (mem_nf G).mpr (h1 ▸ hab.symm), h1 ▸ Sym2.eq_swap⟩
    have hEother : E_other.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
      have htoFinset : ∀ e ∈ E_other, e.toFinset = G.neighborFinset v := by
        intro e he
        have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
        have hvnot : v ∉ e := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := heG
          have hsub : G.neighborFinset v ⊆ ({x, y} : Finset (Fin n)) := by
            intro u hu
            have hvu : G.Adj v u := (mem_nf G).mp hu
            have hnot_far : ¬ ∀ a ∈ ({v, u} : Set (Fin n)), ∀ b ∈ ({x, y} : Set (Fin n)),
                ((1 : ℕ) : ℕ∞) ≤ G.edist a b := fun hall => hno ⟨v, u, x, y, hvu, hxy, hall⟩
            push Not at hnot_far
            obtain ⟨a, ha, b, hb, hlt⟩ := hnot_far
            have hab_eq : a = b := by
              have h0 : G.edist a b = 0 := by
                cases hd : G.edist a b with
                | top => rw [hd] at hlt; exact absurd hlt (not_lt.mpr le_top)
                | coe r =>
                  rw [hd] at hlt
                  have hr : r < 1 := by exact_mod_cast hlt
                  have : r = 0 := by omega
                  simp [this]
              exact SimpleGraph.edist_eq_zero_iff.mp h0
            have hvx : v ≠ x := fun h => hvnot (by simp [h])
            have hvy : v ≠ y := fun h => hvnot (by simp [h])
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact absurd (ha.symm.trans (hab_eq.trans hb)) hvx
            · exact absurd (ha.symm.trans (hab_eq.trans hb)) hvy
            · rw [ha.symm.trans (hab_eq.trans hb)]; simp
            · rw [ha.symm.trans (hab_eq.trans hb)]; simp
          rw [Sym2.toFinset_mk_eq]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (G.ne_of_adj hxy)]; exact hj2)).symm
      have hEq := (htoFinset e₁ he₁).trans (htoFinset e₂ he₂).symm
      have h1G : e₁ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d' =>
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have ha : a ∈ ({c, d'} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({c, d'} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl (G.ne_of_adj h1G)
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl (G.ne_of_adj h1G)
    rw [pow_one]
    omega
  -- General case: `2 ≤ t` and `2 ≤ j`.
  have ht2 : 2 ≤ t := by omega
  let W (m : ℕ) : ℕ := ∑ x ∈ bfsLayer G v m, layerWeight G v m x
  let H (m : ℕ) : ℕ := (edgesWithin G (bfsLayer G v m)).card
  have hW1 : W 1 = j := by
    dsimp [W]
    have : ∀ x ∈ bfsLayer G v 1, layerWeight G v 1 x = 1 := fun x hx => by simp [layerWeight, hx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one, bfsLayer_one]
  -- Inductive bound combining `W m` and horizontal edges `H r` (`1 ≤ r < m`).
  have hWH_bound : ∀ m : ℕ, 1 ≤ m →
      W m + 2 * (∑ r ∈ Finset.Ico 1 m, (j - 1) ^ (m - 1 - r) * H r) ≤ j * (j - 1) ^ (m - 1) := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    induction m' with
    | zero =>
      simp [hW1]
    | succ k ih =>
      have ih' := ih (by omega)
      have hstep : W (k + 2) + 2 * H (k + 1) ≤ (j - 1) * W (k + 1) :=
        layerWeight_sum_step G v (m := k + 1) (by omega) hdeg_j
      have hsum_split : ∑ r ∈ Finset.Ico 1 (k + 2), (j - 1) ^ (k + 1 - r) * H r =
          H (k + 1) + (j - 1) * ∑ r ∈ Finset.Ico 1 (k + 1), (j - 1) ^ (k - r) * H r := by
        have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_Ico] at hr
        have heq : k + 1 - r = (k - r) + 1 := by omega
        rw [heq, pow_succ]
        ring
      change W (k + 2) + 2 * (∑ r ∈ Finset.Ico 1 (k + 2), (j - 1) ^ (k + 1 - r) * H r) ≤
        j * (j - 1) ^ (k + 1)
      rw [hsum_split]
      have hmul := Nat.mul_le_mul_left (j - 1) ih'
      calc W (k + 2) + 2 * (H (k + 1) + (j - 1) * ∑ r ∈ Finset.Ico 1 (k + 1), (j - 1) ^ (k - r) * H r)
          = (W (k + 2) + 2 * H (k + 1)) +
              (j - 1) * (2 * ∑ r ∈ Finset.Ico 1 (k + 1), (j - 1) ^ (k - r) * H r) := by ring
        _ ≤ (j - 1) * W (k + 1) +
              (j - 1) * (2 * ∑ r ∈ Finset.Ico 1 (k + 1), (j - 1) ^ (k - r) * H r) :=
            Nat.add_le_add_right hstep _
        _ = (j - 1) * (W (k + 1) + 2 * ∑ r ∈ Finset.Ico 1 (k + 1), (j - 1) ^ (k - r) * H r) := by ring
        _ ≤ (j - 1) * (j * (j - 1) ^ k) := hmul
        _ = j * (j - 1) ^ (k + 1) := by rw [pow_succ]; ring
  -- Every edge has at least one endpoint at distance `≤ t` from `v`.
  have hedge_close : ∀ a b : Fin n, G.Adj a b →
      G.edist v a ≤ (t : ℕ∞) ∨ G.edist v b ≤ (t : ℕ∞) := by
    intro a b hab
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by omega)
    have hvu : G.Adj v u := (mem_nf G).mp hu
    have hnot : ¬ ∀ p ∈ ({v, u} : Set (Fin n)), ∀ q ∈ ({a, b} : Set (Fin n)),
        (t : ℕ∞) ≤ G.edist p q := fun hall => hno ⟨v, u, a, b, hvu, hab, hall⟩
    push Not at hnot
    obtain ⟨p, hp, q, hq, hlt⟩ := hnot
    have hle_tm1 : G.edist p q ≤ ((t - 1 : ℕ) : ℕ∞) := by
      cases hd : G.edist p q with
      | top => rw [hd] at hlt; exact absurd hlt (not_lt.mpr le_top)
      | coe r =>
        rw [hd] at hlt
        have hr : r < t := by exact_mod_cast hlt
        exact_mod_cast (show r ≤ t - 1 by omega)
    have hvq : G.edist v q ≤ (t : ℕ∞) := by
      rcases hp with hp | hp
      · rw [hp] at hle_tm1
        exact le_trans hle_tm1 (by exact_mod_cast (show t - 1 ≤ t by omega))
      · rw [hp] at hle_tm1
        calc G.edist v q ≤ G.edist v u + G.edist u q := G.edist_triangle
          _ ≤ 1 + ((t - 1 : ℕ) : ℕ∞) := add_le_add (edist_le_one_of_adj hvu) hle_tm1
          _ = (t : ℕ∞) := by norm_cast; omega
    rcases hq with hq | hq
    · exact Or.inl (hq ▸ hvq)
    · exact Or.inr (hq ▸ hvq)
  -- Cover `G.edgeFinset` by `E_up m` (`1 ≤ m < t`), `E_hor m` (`1 ≤ m < t`), and `E_top`.
  let E_up (m : ℕ) : Finset (Sym2 (Fin n)) :=
    edgesBetween G (bfsLayer G v (m - 1)) (bfsLayer G v m)
  let E_hor (m : ℕ) : Finset (Sym2 (Fin n)) :=
    edgesWithin G (bfsLayer G v m)
  let E_top : Finset (Sym2 (Fin n)) :=
    edgesTouching G (bfsLayer G v t)
  have hcover : G.edgeFinset ⊆
      ((Finset.Ico 1 t).biUnion E_up ∪ (Finset.Ico 1 t).biUnion E_hor) ∪ E_top := by
    intro e he
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := heG
      have hclose := hedge_close a b hab
      have hfin_a : G.edist v a ≠ ⊤ := by
        rcases hclose with ha | hb
        · exact ne_top_of_le_ne_top (ENat.natCast_ne_top t) ha
        · exact ne_top_of_le_ne_top (ENat.natCast_ne_top (t + 1))
            (calc G.edist v a ≤ G.edist v b + G.edist b a := G.edist_triangle
              _ ≤ (t : ℕ∞) + 1 := add_le_add hb (edist_le_one_of_adj hab.symm)
              _ = ((t + 1 : ℕ) : ℕ∞) := by norm_cast)
      have hfin_b : G.edist v b ≠ ⊤ := by
        rcases hclose with ha | hb
        · exact ne_top_of_le_ne_top (ENat.natCast_ne_top (t + 1))
            (calc G.edist v b ≤ G.edist v a + G.edist a b := G.edist_triangle
              _ ≤ (t : ℕ∞) + 1 := add_le_add ha (edist_le_one_of_adj hab)
              _ = ((t + 1 : ℕ) : ℕ∞) := by norm_cast)
        · exact ne_top_of_le_ne_top (ENat.natCast_ne_top t) hb
      obtain ⟨da, hda⟩ : ∃ da : ℕ, G.edist v a = (da : ℕ∞) :=
        ⟨(G.edist v a).toNat, (ENat.natCast_toNat hfin_a).symm⟩
      obtain ⟨db, hdb⟩ : ∃ db : ℕ, G.edist v b = (db : ℕ∞) :=
        ⟨(G.edist v b).toNat, (ENat.natCast_toNat hfin_b).symm⟩
      have hda_le : da ≤ db + 1 := by
        have h1 : G.edist v a ≤ G.edist v b + 1 :=
          le_trans G.edist_triangle (add_le_add le_rfl (edist_le_one_of_adj hab.symm))
        rw [hda, hdb] at h1; exact_mod_cast h1
      have hdb_le : db ≤ da + 1 := by
        have h1 : G.edist v b ≤ G.edist v a + 1 :=
          le_trans G.edist_triangle (add_le_add le_rfl (edist_le_one_of_adj hab))
        rw [hda, hdb] at h1; exact_mod_cast h1
      have hmin_le : da ≤ t ∨ db ≤ t := by
        rcases hclose with ha | hb
        · rw [hda] at ha; left; exact_mod_cast ha
        · rw [hdb] at hb; right; exact_mod_cast hb
      have haN : a ∈ bfsLayer G v da := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hda⟩
      have hbN : b ∈ bfsLayer G v db := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdb⟩
      by_cases htop : da = t ∨ db = t
      · refine Finset.mem_union_right _ (mem_edgesTouching.mpr ⟨he, ?_⟩)
        rcases htop with rfl | rfl
        · exact ⟨a, haN, by simp⟩
        · exact ⟨b, hbN, by simp⟩
      · push Not at htop
        have hda_lt : da < t := by omega
        have hdb_lt : db < t := by omega
        refine Finset.mem_union_left _ ?_
        by_cases heq : da = db
        · have hda_pos : 1 ≤ da := by
            by_contra h0
            have hda0 : da = 0 := by omega
            have hdb0 : db = 0 := by omega
            have ha0 : v = a := G.edist_eq_zero_iff.mp (by rw [hda, hda0]; rfl)
            have hb0 : v = b := G.edist_eq_zero_iff.mp (by rw [hdb, hdb0]; rfl)
            exact G.ne_of_adj hab (ha0.symm.trans hb0)
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨da, Finset.mem_Ico.mpr ⟨hda_pos, hda_lt⟩, ?_⟩)
          refine mem_edgesWithin.mpr ⟨he, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with h1 | h1
          · exact h1 ▸ haN
          · exact h1 ▸ (heq ▸ hbN)
        · refine Finset.mem_union_left _ ?_
          by_cases hlt : da < db
          · have hdb_eq : db - 1 = da := by omega
            refine Finset.mem_biUnion.mpr ⟨db, Finset.mem_Ico.mpr ⟨by omega, hdb_lt⟩, ?_⟩
            exact mem_edgesBetween.mpr ⟨he, ⟨a, hdb_eq.symm ▸ haN, by simp⟩, ⟨b, hbN, by simp⟩⟩
          · have hda_eq : da - 1 = db := by omega
            refine Finset.mem_biUnion.mpr ⟨da, Finset.mem_Ico.mpr ⟨by omega, hda_lt⟩, ?_⟩
            exact mem_edgesBetween.mpr ⟨he, ⟨b, hda_eq.symm ▸ hbN, by simp⟩, ⟨a, haN, by simp⟩⟩
  have hEup_le : ∀ m ∈ Finset.Ico 1 t, (E_up m).card ≤ W m := by
    intro m hm
    simp only [Finset.mem_Ico] at hm
    have hdisj : Disjoint (bfsLayer G v (m - 1)) (bfsLayer G v m) := bfsLayer_disjoint G v (by omega)
    dsimp only [E_up]
    rw [card_edges_between G hdisj]
    by_cases hm1 : m = 1
    · subst hm1
      have hsum : ∑ x ∈ bfsLayer G v 1, (bfsLayer G v 0 ∩ G.neighborFinset x).card =
          (bfsLayer G v 1).card := by
        calc ∑ x ∈ bfsLayer G v 1, (bfsLayer G v 0 ∩ G.neighborFinset x).card
            = ∑ _x ∈ bfsLayer G v 1, 1 := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hvx : G.Adj v x := (mem_nf G).mp (bfsLayer_one G v ▸ hx)
              have heq : bfsLayer G v 0 ∩ G.neighborFinset x = {v} := by
                ext z
                simp only [bfsLayer_zero, Finset.mem_inter, Finset.mem_singleton,
                  SimpleGraph.mem_neighborFinset]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hvx.symm⟩⟩
              rw [heq, Finset.card_singleton]
          _ = (bfsLayer G v 1).card := by simp
      have hW1' : (bfsLayer G v 1).card = W 1 := by rw [bfsLayer_one, hW1]
      convert le_of_eq (hsum.trans hW1')
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hm'_pos : 1 ≤ m' := by omega
      refine Finset.sum_le_sum fun x hx => ?_
      simpa [Nat.succ_sub_one] using card_prev_le_layerWeight G v hm'_pos hx
  have hEtop_le : 2 * E_top.card ≤ 3 * W t :=
    two_mul_card_top_edges_le G v ht2 rfl hdeg_j hno
  have hcard_cover : G.edgeFinset.card ≤
      (∑ m ∈ Finset.Ico 1 t, (E_up m).card) + (∑ m ∈ Finset.Ico 1 t, H m) + E_top.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le
      ((Finset.Ico 1 t).biUnion E_up ∪ (Finset.Ico 1 t).biUnion E_hor) E_top
    have h3 := Finset.card_union_le
      ((Finset.Ico 1 t).biUnion E_up) ((Finset.Ico 1 t).biUnion E_hor)
    have h4 : ((Finset.Ico 1 t).biUnion E_up).card ≤ ∑ m ∈ Finset.Ico 1 t, (E_up m).card :=
      Finset.card_biUnion_le
    have h5 : ((Finset.Ico 1 t).biUnion E_hor).card ≤ ∑ m ∈ Finset.Ico 1 t, H m :=
      Finset.card_biUnion_le
    omega
  have hsum_up : ∑ m ∈ Finset.Ico 1 t, (E_up m).card ≤ ∑ m ∈ Finset.Ico 1 t, j * (j - 1) ^ (m - 1) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have h1 := hEup_le m hm
    have h2 := hWH_bound m (Finset.mem_Ico.mp hm).1
    omega
  have hWt_H : W t + 2 * (∑ r ∈ Finset.Ico 1 t, H r) ≤ j * (j - 1) ^ (t - 1) := by
    have h1 := hWH_bound t ht
    have h2 : ∑ r ∈ Finset.Ico 1 t, H r ≤ ∑ r ∈ Finset.Ico 1 t, (j - 1) ^ (t - 1 - r) * H r := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hpow_pos : 1 ≤ (j - 1) ^ (t - 1 - r) := Nat.one_le_pow _ _ (by omega)
      exact Nat.le_mul_of_pos_left _ hpow_pos
    omega
  have hgeom := ccjk_geom_bound hj2 ht
  have hassoc : 3 * (j * (j - 1) ^ (t - 1)) = 3 * j * (j - 1) ^ (t - 1) := by ring
  omega

/-- Cambie–Cames van Batenburg–de Joannis de Verclos–Kang [CCJK22, Theorem 6]:
for all `t ≥ 1` and `d`, `2 * h t d ≤ 3 * d ^ t + 2`. -/
theorem erdos_934.variants.upper :
    ∀ t d : ℕ, 1 ≤ t → 2 * h t d ≤ 3 * d ^ t + 2 := by
  intro t d ht
  have hm_mem : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) →
      (3 * d ^ t) / 2 + 1 ≤ G.edgeSet.ncard → HasFarEdges G t := by
    intro n G hdeg hedges
    by_contra hno
    have hdeg' : ∀ v, (G.neighborFinset v).card ≤ d := fun v => by
      simpa [neighborSet_ncard_eq_card] using hdeg v
    have hle := two_mul_edges_le_three_mul_pow ht G hdeg' hno
    rw [edgeSet_ncard_eq_card] at hedges
    omega
  have hle_m : h t d ≤ (3 * d ^ t) / 2 + 1 := h_le hm_mem
  omega

/-! ### Part 3: Odd Graph `KG(7, 3)` Refutation (`erdos_934.variants.ccjk_conjecture_false`) -/

private abbrev Odd73Vert := {s : Finset (Fin 7) // s.card = 3}

private def oddGraph73 : SimpleGraph Odd73Vert where
  Adj u v := Disjoint u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have h0 : u.1 = ∅ := disjoint_self.mp h
    have hc := u.2
    rw [h0, Finset.card_empty] at hc
    omega⟩

private lemma card_odd73Vert : Fintype.card Odd73Vert = 35 := by
  have h1 : Fintype.card Odd73Vert =
      ((Finset.univ : Finset (Fin 7)).powersetCard 3).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (u : Odd73Vert) _ => u.1) ?_ ?_ ?_
    · intro u _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.2⟩
    · intro u₁ _ u₂ _ hEq; exact Subtype.ext hEq
    · intro s hs
      exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private lemma oddGraph73_degree (u : Odd73Vert) : (oddGraph73.neighborFinset u).card = 4 := by
  have hbij : (oddGraph73.neighborFinset u).card = ((Finset.univ \ u.1).powersetCard 3).card := by
    refine Finset.card_bij (fun (v : Odd73Vert) _ => v.1) ?_ ?_ ?_
    · intro v hv
      have hdisj : Disjoint u.1 v.1 := (mem_nf oddGraph73).mp hv
      refine Finset.mem_powersetCard.mpr ⟨?_, v.2⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
    · intro v₁ _ v₂ _ hEq; exact Subtype.ext hEq
    · intro s hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨⟨s, hcard⟩, (mem_nf oddGraph73).mpr ?_, rfl⟩
      change Disjoint u.1 s
      rw [Finset.disjoint_right]
      intro x hx
      exact (Finset.mem_sdiff.mp (hsub hx)).2
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, u.2]
  decide

private lemma oddGraph73_edge_card : oddGraph73.edgeFinset.card = 70 := by
  have hhand := oddGraph73.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Odd73Vert, oddGraph73.degree u = 140 := by
    have hdeg : ∀ u : Odd73Vert, oddGraph73.degree u = 4 := fun u => by
      change (oddGraph73.neighborFinset u).card = 4
      exact oddGraph73_degree u
    rw [Finset.sum_congr rfl (fun u _ => hdeg u), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, card_odd73Vert]
  omega

private lemma oddGraph73_not_hasFarEdges : ¬ HasFarEdges oddGraph73 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have hinter_eq_one : ∀ a b : Odd73Vert, ((3 : ℕ) : ℕ∞) ≤ oddGraph73.edist a b →
      (a.1 ∩ b.1).card = 1 := by
    intro a b h3
    have hle3 : (a.1 ∩ b.1).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq a.2)
    have hne0 : (a.1 ∩ b.1).card ≠ 0 := by
      intro h0
      have hdisj : Disjoint a.1 b.1 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      have h1 : oddGraph73.edist a b ≤ 1 := edist_le_one_of_adj hdisj
      have := le_trans h3 h1
      exact absurd this (by decide)
    have hne2 : (a.1 ∩ b.1).card ≠ 2 := by
      intro h2
      have hunion_card : (a.1 ∪ b.1).card = 4 := by
        have := Finset.card_union_add_card_inter a.1 b.1
        rw [a.2, b.2, h2] at this; omega
      let c_set : Finset (Fin 7) := Finset.univ \ (a.1 ∪ b.1)
      have hc_card : c_set.card = 3 := by
        dsimp [c_set]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hunion_card]
      let c : Odd73Vert := ⟨c_set, hc_card⟩
      have hac : oddGraph73.Adj a c := by
        change Disjoint a.1 c.1
        rw [Finset.disjoint_left]; intro z hza hzc
        exact (Finset.mem_sdiff.mp hzc).2 (Finset.mem_union_left _ hza)
      have hcb : oddGraph73.Adj c b := by
        change Disjoint c.1 b.1
        rw [Finset.disjoint_right]; intro z hzb hzc
        exact (Finset.mem_sdiff.mp hzc).2 (Finset.mem_union_right _ hzb)
      have hdist2 : oddGraph73.edist a b ≤ 2 := by
        let hwalk : oddGraph73.Walk a b :=
          SimpleGraph.Walk.cons hac (SimpleGraph.Walk.cons hcb SimpleGraph.Walk.nil)
        have hlen : hwalk.length = 2 := rfl
        simpa [hlen] using oddGraph73.edist_le hwalk
      have := le_trans h3 hdist2
      exact absurd this (by decide)
    have hne3 : (a.1 ∩ b.1).card ≠ 3 := by
      intro h3c
      have hsub_a : a.1 ∩ b.1 = a.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [a.2, h3c])
      have hsub_b : a.1 ∩ b.1 = b.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [b.2, h3c])
      have hab : a = b := Subtype.ext (hsub_a.symm.trans hsub_b)
      rw [hab, oddGraph73.edist_self] at h3
      exact absurd h3 (by decide)
    omega
  have huw : (u.1 ∩ w.1).card = 1 := hinter_eq_one u w (hfar u (by simp) w (by simp))
  have hux : (u.1 ∩ x.1).card = 1 := hinter_eq_one u x (hfar u (by simp) x (by simp))
  have hvw : (v.1 ∩ w.1).card = 1 := hinter_eq_one v w (hfar v (by simp) w (by simp))
  have hvx : (v.1 ∩ x.1).card = 1 := hinter_eq_one v x (hfar v (by simp) x (by simp))
  have hinter_total : ((u.1 ∪ v.1) ∩ (w.1 ∪ x.1)).card = 4 := by
    have hdist1 : (u.1 ∪ v.1) ∩ (w.1 ∪ x.1) = (u.1 ∩ (w.1 ∪ x.1)) ∪ (v.1 ∩ (w.1 ∪ x.1)) :=
      Finset.union_inter_distrib_right u.1 v.1 (w.1 ∪ x.1)
    have hdisj1 : Disjoint (u.1 ∩ (w.1 ∪ x.1)) (v.1 ∩ (w.1 ∪ x.1)) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left huv
    have hdist_u : u.1 ∩ (w.1 ∪ x.1) = (u.1 ∩ w.1) ∪ (u.1 ∩ x.1) :=
      Finset.inter_union_distrib_left u.1 w.1 x.1
    have hdisj_u : Disjoint (u.1 ∩ w.1) (u.1 ∩ x.1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hwx
    have hdist_v : v.1 ∩ (w.1 ∪ x.1) = (v.1 ∩ w.1) ∪ (v.1 ∩ x.1) :=
      Finset.inter_union_distrib_left v.1 w.1 x.1
    have hdisj_v : Disjoint (v.1 ∩ w.1) (v.1 ∩ x.1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hwx
    rw [hdist1, Finset.card_union_of_disjoint hdisj1,
      hdist_u, Finset.card_union_of_disjoint hdisj_u,
      hdist_v, Finset.card_union_of_disjoint hdisj_v, huw, hux, hvw, hvx]
  have huv_card : (u.1 ∪ v.1).card = 6 := by
    rw [Finset.card_union_of_disjoint huv, u.2, v.2]
  have hwx_card : (w.1 ∪ x.1).card = 6 := by
    rw [Finset.card_union_of_disjoint hwx, w.2, x.2]
  have hunion_le : ((u.1 ∪ v.1) ∪ (w.1 ∪ x.1)).card ≤ 7 := by
    calc ((u.1 ∪ v.1) ∪ (w.1 ∪ x.1)).card
        ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ _
      _ = 7 := by simp
  have hinc := Finset.card_union_add_card_inter (u.1 ∪ v.1) (w.1 ∪ x.1)
  omega

/-- Kumar–Mohar–Pragada [KMP26, Conjecture 1.9 & Lemma 3.1]:
the conjectured inequality `h 3 d ≤ d^3 - d^2 + d + 2` fails at `d = 4` since `KG(7, 3)` shows
`71 ≤ h 3 4` while `4^3 - 4^2 + 4 + 2 = 54`. -/
theorem erdos_934.variants.ccjk_conjecture_false :
    ¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2 := by
  intro hall
  have h4 := hall 4
  have hge71 : 71 ≤ h 3 4 := by
    have hnonempty : {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ 4) → m ≤ G.edgeSet.ncard → HasFarEdges G 3}.Nonempty := by
      refine ⟨(3 * 4 ^ 3) / 2 + 1, fun n G hdeg hedges => ?_⟩
      by_contra hno
      have hdeg' : ∀ v, (G.neighborFinset v).card ≤ 4 := fun v => by
        simpa [neighborSet_ncard_eq_card] using hdeg v
      have hle := two_mul_edges_le_three_mul_pow (by omega : 1 ≤ 3) G hdeg' hno
      rw [edgeSet_ncard_eq_card] at hedges
      omega
    unfold h
    refine le_csInf hnonempty fun m hm => ?_
    let e : Fin 35 ≃ Odd73Vert := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_odd73Vert])
    let G : SimpleGraph (Fin 35) := oddGraph73.comap e
    let iso : G ≃g oddGraph73 := ⟨e, fun {_ _} => Iff.rfl⟩
    have hGdeg : ∀ v : Fin 35, (G.neighborSet v).ncard ≤ 4 := by
      intro v
      rw [neighborSet_ncard_eq_card]
      have hcard_eq : (G.neighborFinset v).card = (oddGraph73.neighborFinset (e v)).card := by
        refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
        · intro w hw
          exact (mem_nf oddGraph73).mpr ((mem_nf G).mp hw)
        · intro w₁ _ w₂ _ hEq; exact e.injective hEq
        · intro z hz
          refine ⟨e.symm z, (mem_nf G).mpr ?_, e.apply_symm_apply z⟩
          change oddGraph73.Adj (e v) (e (e.symm z))
          simpa using (mem_nf oddGraph73).mp hz
      convert le_of_eq (hcard_eq.trans (oddGraph73_degree (e v)))
    have hGedges : G.edgeSet.ncard = 70 := by
      rw [edgeSet_ncard_eq_card]
      have hcard_eq : G.edgeFinset.card = oddGraph73.edgeFinset.card := by
        refine Finset.card_bij (fun p _ => Sym2.map e p) ?_ ?_ ?_
        · intro p hp
          have hpG : p ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hp
          induction p using Sym2.ind with
          | _ a b => exact SimpleGraph.mem_edgeFinset.mpr hpG
        · intro p₁ _ p₂ _ hEq
          exact Sym2.map.injective e.injective hEq
        · intro q hq
          have hqG : q ∈ oddGraph73.edgeSet := SimpleGraph.mem_edgeFinset.mp hq
          induction q using Sym2.ind with
          | _ a b =>
            refine ⟨s(e.symm a, e.symm b), ?_, ?_⟩
            · exact SimpleGraph.mem_edgeFinset.mpr (by simpa [G] using hqG)
            · simp
      convert hcard_eq.trans oddGraph73_edge_card
    have hGno : ¬ HasFarEdges G 3 := by
      rintro ⟨u, v, w, x, huv, hwx, hfar⟩
      apply oddGraph73_not_hasFarEdges
      refine ⟨e u, e v, e w, e x, huv, hwx, fun a ha b hb => ?_⟩
      have hedist : ∀ p q : Fin 35, oddGraph73.edist (e p) (e q) = G.edist p q :=
        fun p q => iso.edist_eq p q
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rw [hedist u w]; exact hfar u (by simp) w (by simp)
      · rw [hedist u x]; exact hfar u (by simp) x (by simp)
      · rw [hedist v w]; exact hfar v (by simp) w (by simp)
      · rw [hedist v x]; exact hfar v (by simp) x (by simp)
    by_contra hlt
    push Not at hlt
    have hmle70 : m ≤ G.edgeSet.ncard := by rw [hGedges]; omega
    exact hGno (hm 35 G hGdeg hmle70)
  omega

end Erdos934

#print axioms Erdos934.erdos_934.variants.upper
#print axioms Erdos934.erdos_934.variants.ccjk_conjecture_false
