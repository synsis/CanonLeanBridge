import Mathlib

/-!
# Proper Hat Guessing Number of $K_n - e$

Standalone, self-contained, zero-`sorry` Lean 4 proof resolving Problem 7.4 of
Sam Adriaensen, Peter Bentley, Anurag Bishnoi, Wouter Cames van Batenburg, Michael Kreiger,
Lars van der Kuil, Saptarshi Mandal, Anurag Ramachandran, and James Tuite,
*Hat guessing with proper colorings* (arXiv:2603.04909, March 2026):

For every $n \ge 3$,
$$\mathrm{HG}_P(K_n - e) = 2n - 2.$$

## Proof overview
1. **Upper bound ($\le 2n - 2$)**: Recoloring injection without factorials. For $q \ge 2n - 1$,
   every vertex has at least $n$ available colors outside its neighborhood and vertex $0$ has at
   least $n + 1$, giving $n \sum_v |W_v| < n |P|$.
2. **Lower bound ($\ge 2n - 2$)**: Explicit winning strategy over $q = 2k + 2$ ($k = n - 2 \ge 1$).
   Cyclic parenthesis matching on the $k$-element clique color set $S \subset \mathrm{Fin}\, q$
   leaves a rotation-invariant pair of unmatched closing positions, oriented by a strict cyclic
   tournament `pref` into endpoint guesses $(g_0(S), g_1(S))$. Whenever both endpoints miss, an
   explicit total clique decoder `invElem` recovers a winning clique vertex via Greene–Kleitman
   symmetric chain decomposition on one or two forward arcs together with one-step `BreakPair`
   rerouting.

## Dependencies & axioms
- Imports only `Mathlib`.
- `#print axioms Arxiv.«2603.04909».properHatGuessingNumber_completeGraphMinusEdge`
  and `properHatGuessingNumber_completeGraphMinusEdge_eq` depend only on
  `[propext, Classical.choice, Quot.sound]`.
- `Strategy`, `Strategy.IsWinning`, `properHatGuessingNumber`, `completeGraphMinusEdge`, and the
  main theorem signature match `FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean`
  verbatim.
-/

namespace Arxiv.«2603.04909»

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- The complete graph on `n` vertices minus the edge between vertices $0$ and $1$. Two distinct
vertices are adjacent unless their labels add up to $1$. -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a.val + b.val ≠ 1

/-! ## Section 1: Graph adjacency and neighborhood lemmas -/

lemma adj_completeGraphMinusEdge_iff {n : ℕ} (v w : Fin n) :
    (completeGraphMinusEdge n).Adj v w ↔ v ≠ w ∧ v.val + w.val ≠ 1 := by
  rw [completeGraphMinusEdge, SimpleGraph.fromRel_adj, Nat.add_comm w.val v.val, or_self]

lemma mem_neighborSet_completeGraphMinusEdge_iff {n : ℕ} (v w : Fin n) :
    w ∈ (completeGraphMinusEdge n).neighborSet v ↔ v ≠ w ∧ v.val + w.val ≠ 1 := by
  rw [SimpleGraph.mem_neighborSet, adj_completeGraphMinusEdge_iff]

lemma mem_neighborSet_zero_iff {n : ℕ} (hn : 3 ≤ n) (w : Fin n) :
    w ∈ (completeGraphMinusEdge n).neighborSet ⟨0, by omega⟩ ↔ 2 ≤ w.val := by
  rw [mem_neighborSet_completeGraphMinusEdge_iff]
  simp only [ne_eq, Fin.ext_iff]
  omega

lemma mem_neighborSet_one_iff {n : ℕ} (hn : 3 ≤ n) (w : Fin n) :
    w ∈ (completeGraphMinusEdge n).neighborSet ⟨1, by omega⟩ ↔ 2 ≤ w.val := by
  rw [mem_neighborSet_completeGraphMinusEdge_iff]
  simp only [ne_eq, Fin.ext_iff]
  omega

lemma mem_neighborSet_ge_two_iff {n : ℕ} {v : Fin n} (hv : 2 ≤ v.val) (w : Fin n) :
    w ∈ (completeGraphMinusEdge n).neighborSet v ↔ v ≠ w := by
  rw [mem_neighborSet_completeGraphMinusEdge_iff]
  omega

/-! ## Section 2: Upper bound (`q ≥ 2 * n - 1` has no winning strategy) -/

section UpperBound

private def IsProperColoring {V : Type*} (G : SimpleGraph V) {q : ℕ} (c : V → Fin q) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

private lemma recolor_proper {V : Type*} [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {c : V → Fin q} (hc : IsProperColoring G c) (v : V) (t : Fin q)
    (ht : ∀ u, G.Adj v u → c u ≠ t) :
    IsProperColoring G (Function.update c v t) := by
  intro x y hxy
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := hxy.ne.symm
    simp only [Function.update_self, Function.update_of_ne hy]
    exact (ht y hxy).symm
  · by_cases hy : y = v
    · subst hy
      simp only [Function.update_of_ne hx, Function.update_self]
      exact ht x hxy.symm
    · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
      exact hc x y hxy

/-- Recoloring injection: for any vertex `v`, if every `c` has at least `k` colors absent
from `N(v)`, then `k * |W v| ≤ |P|`. -/
private lemma card_win_mul_le_card_proper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {q : ℕ} (s : Strategy G q)
    (v : V) (k : ℕ)
    (P W : Finset (V → Fin q))
    (hP : ∀ c, c ∈ P ↔ IsProperColoring G c)
    (hW : ∀ c, c ∈ W ↔ c ∈ P ∧ s v (fun u => c u.1) = c v)
    (hk : ∀ c : V → Fin q,
      ∃ A : Finset (Fin q), k ≤ A.card ∧ ∀ t ∈ A, ∀ u, G.Adj v u → c u ≠ t) :
    k * W.card ≤ P.card := by
  classical
  choose avail hcard havail using hk
  let dom : Finset ((V → Fin q) × Fin q) := W.sigma avail |>.map
    ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; cases h; rfl⟩
  have hdom_card : k * W.card ≤ dom.card := by
    rw [Finset.card_map, Finset.card_sigma]
    calc k * W.card = ∑ _c ∈ W, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ W, (avail c).card := Finset.sum_le_sum (fun c _ => hcard c)
  have hmaps : ∀ p ∈ dom, Function.update p.1 v p.2 ∈ P := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨⟨c, t⟩, hct, rfl⟩
    rw [Finset.mem_sigma] at hct
    rcases hct with ⟨hcW, ht⟩
    have hcP : IsProperColoring G c := (hP c).mp ((hW c).mp hcW).1
    exact (hP _).mpr (recolor_proper hcP v t (havail c t ht))
  have hinj : Set.InjOn (fun p : (V → Fin q) × Fin q => Function.update p.1 v p.2) (dom : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_map.mp hp₁ with ⟨⟨c₁, t₁⟩, hct₁, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨⟨c₂, t₂⟩, hct₂, rfl⟩
    dsimp only at heq ⊢
    have hwin₁ : s v (fun u => c₁ u.1) = c₁ v := ((hW c₁).mp (Finset.mem_sigma.mp hct₁).1).2
    have hwin₂ : s v (fun u => c₂ u.1) = c₂ v := ((hW c₂).mp (Finset.mem_sigma.mp hct₂).1).2
    have ht_eq : t₁ = t₂ := by
      have h := congrFun heq v
      simp only [Function.update_self] at h
      exact h
    have hc_ne : ∀ u, u ≠ v → c₁ u = c₂ u := by
      intro u huv
      have h := congrFun heq u
      simp only [Function.update_of_ne huv] at h
      exact h
    have hview : (fun u : G.neighborSet v => c₁ u.1) = (fun u : G.neighborSet v => c₂ u.1) := by
      funext u
      exact hc_ne u.1 (G.ne_of_adj u.2).symm
    have hcv : c₁ v = c₂ v := by
      rw [← hwin₁, ← hwin₂, hview]
    have hc_eq : c₁ = c₂ := by
      funext u
      by_cases huv : u = v
      · subst huv; exact hcv
      · exact hc_ne u huv
    exact Prod.ext hc_eq ht_eq
  calc k * W.card ≤ dom.card := hdom_card
    _ ≤ P.card := Finset.card_le_card_of_injOn _ hmaps hinj

private lemma upper_bound_no_winning {n q : ℕ} (hn : 3 ≤ n) (hq : 2 * n - 1 ≤ q) :
    ¬ ∃ s : Strategy (completeGraphMinusEdge n) q, s.IsWinning := by
  classical
  rintro ⟨s, hs⟩
  let G := completeGraphMinusEdge n
  let P : Finset (Fin n → Fin q) := Finset.univ.filter (fun c => IsProperColoring G c)
  let W (v : Fin n) : Finset (Fin n → Fin q) := P.filter (fun c => s v (fun u => c u.1) = c v)
  have hP_mem : ∀ c, c ∈ P ↔ IsProperColoring G c := fun c => by simp [P]
  have hW_mem : ∀ v c, c ∈ W v ↔ c ∈ P ∧ s v (fun u => c u.1) = c v := fun v c => by simp [W]
  have hP_pos : 0 < P.card := by
    refine Finset.card_pos.mpr ⟨fun i => ⟨i.val, by omega⟩, ?_⟩
    rw [hP_mem]
    intro u v huv hEq
    exact huv.ne (Fin.ext (by simpa using congrArg Fin.val hEq))
  have havail_all : ∀ (v : Fin n) (c : Fin n → Fin q),
      ∃ A : Finset (Fin q), n ≤ A.card ∧ ∀ t ∈ A, ∀ u, G.Adj v u → c u ≠ t := by
    intro v c
    let used : Finset (Fin q) := (Finset.univ.erase v).image c
    refine ⟨Finset.univ \ used, ?_, ?_⟩
    · have hused_le : used.card ≤ n - 1 := by
        calc used.card ≤ (Finset.univ.erase v).card := Finset.card_image_le
          _ = n - 1 := by simp [Finset.card_erase_of_mem]
      have hcard : (Finset.univ \ used).card = q - used.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    · intro t ht u huv hcu
      rw [Finset.mem_sdiff] at ht
      exact ht.2 (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ _⟩, hcu⟩)
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have havail_zero : ∀ c : Fin n → Fin q,
      ∃ A : Finset (Fin q), n + 1 ≤ A.card ∧ ∀ t ∈ A, ∀ u, G.Adj v0 u → c u ≠ t := by
    intro c
    let nbrs : Finset (Fin n) := (Finset.univ.erase v0).erase v1
    let used : Finset (Fin q) := nbrs.image c
    have hv1_mem : v1 ∈ Finset.univ.erase v0 := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    refine ⟨Finset.univ \ used, ?_, ?_⟩
    · have hused_le : used.card ≤ n - 2 := by
        calc used.card ≤ nbrs.card := Finset.card_image_le
          _ = (Finset.univ.erase v0).card - 1 := Finset.card_erase_of_mem hv1_mem
          _ = n - 2 := by simp [Finset.card_erase_of_mem]; omega
      have hcard : (Finset.univ \ used).card = q - used.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    · intro t ht u huv hcu
      rw [Finset.mem_sdiff] at ht
      have hu2 : 2 ≤ u.val := (mem_neighborSet_zero_iff hn u).mp huv
      have hu0 : u ≠ v0 := by intro h; subst h; simp [v0] at hu2
      have hu1 : u ≠ v1 := by intro h; subst h; simp [v1] at hu2
      exact ht.2 (Finset.mem_image.mpr ⟨u,
        Finset.mem_erase.mpr ⟨hu1, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩⟩, hcu⟩)
  have hle_all : ∀ v : Fin n, n * (W v).card ≤ P.card := fun v =>
    card_win_mul_le_card_proper G s v n P (W v) hP_mem (hW_mem v) (havail_all v)
  have hle_zero : (n + 1) * (W v0).card ≤ P.card :=
    card_win_mul_le_card_proper G s v0 (n + 1) P (W v0) hP_mem (hW_mem v0) havail_zero
  have hlt_zero : n * (W v0).card < P.card := by
    by_cases h0 : (W v0).card = 0
    · simp [h0, hP_pos]
    · have hpos : 0 < (W v0).card := Nat.pos_of_ne_zero h0
      nlinarith
  have hsum_lt : n * ∑ v : Fin n, (W v).card < n * P.card := by
    rw [Finset.mul_sum]
    have hsplit : ∑ v : Fin n, n * (W v).card =
        n * (W v0).card + ∑ v ∈ Finset.univ.erase v0, n * (W v).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v0)).symm
    have hrest : ∑ v ∈ Finset.univ.erase v0, n * (W v).card ≤ (n - 1) * P.card := by
      calc ∑ v ∈ Finset.univ.erase v0, n * (W v).card
          ≤ ∑ _v ∈ Finset.univ.erase v0, P.card := Finset.sum_le_sum (fun v _ => hle_all v)
        _ = (n - 1) * P.card := by simp [Finset.card_erase_of_mem]
    have hn1 : P.card + (n - 1) * P.card = n * P.card := by
      calc P.card + (n - 1) * P.card = (1 + (n - 1)) * P.card := by ring
        _ = n * P.card := by congr 1; omega
    omega
  have hcover : P.card ≤ ∑ v : Fin n, (W v).card := by
    have hsub : P ⊆ Finset.univ.biUnion W := by
      intro c hc
      have hprop : IsProperColoring G c := (hP_mem c).mp hc
      obtain ⟨v, hv⟩ := hs c hprop
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, (hW_mem v c).mpr ⟨hc, hv⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmul_le : n * P.card ≤ n * ∑ v : Fin n, (W v).card := Nat.mul_le_mul_left n hcover
  omega

end UpperBound

/-! ## Section 3: Linear Parenthesis Matching Engine -/

section ParenMatching

variable {α : Type*}

/-- Cancel the top of stack `o1` (LIFO) against the front of closes `c2` (FIFO). -/
def pcancel : List α → List α → List α × List α
  | [], c2 => (c2, [])
  | o1, [] => ([], o1)
  | _ :: o1, _ :: c2 => pcancel o1 c2

/-- Associative merge of two parenthesis matching states. -/
def pmerge (p1 p2 : List α × List α) : List α × List α :=
  let res := pcancel p1.2 p2.1
  (p1.1 ++ res.1, p2.2 ++ res.2)

lemma pcancel_nil_left (c2 : List α) : pcancel [] c2 = (c2, []) := rfl

lemma pcancel_nil_right (o1 : List α) : pcancel o1 [] = ([], o1) := by
  cases o1 <;> rfl

lemma pcancel_eq_drop (o1 c2 : List α) :
    pcancel o1 c2 = (c2.drop o1.length, o1.drop c2.length) := by
  induction o1 generalizing c2 with
  | nil => simp [pcancel]
  | cons x xs ih =>
    cases c2 with
    | nil => simp [pcancel]
    | cons y ys =>
      simp only [pcancel, List.length_cons, List.drop_succ_cons]
      exact ih ys

lemma pmerge_eq_drop (p1 p2 : List α × List α) :
    pmerge p1 p2 = (p1.1 ++ p2.1.drop p1.2.length, p2.2 ++ p1.2.drop p2.1.length) := by
  simp [pmerge, pcancel_eq_drop]

lemma pmerge_nil_left (p : List α × List α) : pmerge ([], []) p = p := by
  rcases p with ⟨c, o⟩; simp [pmerge, pcancel_nil_left]

lemma pmerge_nil_right (p : List α × List α) : pmerge p ([], []) = p := by
  rcases p with ⟨c, o⟩; simp [pmerge, pcancel_nil_right]

lemma pmerge_assoc (p1 p2 p3 : List α × List α) :
    pmerge (pmerge p1 p2) p3 = pmerge p1 (pmerge p2 p3) := by
  rcases p1 with ⟨c1, o1⟩
  rcases p2 with ⟨c2, o2⟩
  rcases p3 with ⟨c3, o3⟩
  simp only [pmerge_eq_drop, List.append_assoc, List.length_append, List.length_drop,
    List.drop_append, List.drop_drop]

variable [DecidableEq α]

/-- Single left-to-right parenthesis matching step.
`st.1` holds unmatched closes `)` in left-to-right order.
`st.2` holds unmatched opens `(` as a LIFO stack (top / newest open at `head`, oldest at `getLast`). -/
def pstep (S : Finset α) (st : List α × List α) (x : α) : List α × List α :=
  if x ∈ S then (st.1, x :: st.2)
  else match st.2 with
    | [] => (st.1 ++ [x], [])
    | _ :: rest => (st.1, rest)

/-- Linear parenthesis matching on a list `L`. -/
def pmatch (S : Finset α) (L : List α) : List α × List α :=
  L.foldl (pstep S) ([], [])

lemma pstep_eq_pmerge (S : Finset α) (st : List α × List α) (x : α) :
    pstep S st x = pmerge st (pstep S ([], []) x) := by
  rcases st with ⟨c1, o1⟩
  by_cases hx : x ∈ S
  · simp [pstep, hx, pmerge, pcancel_nil_right]
  · cases o1 with
    | nil => simp [pstep, hx, pmerge, pcancel_nil_left]
    | cons y ys => simp [pstep, hx, pmerge, pcancel, pcancel_nil_right]

lemma pmatch_nil (S : Finset α) : pmatch S [] = ([], []) := rfl

lemma pmatch_singleton (S : Finset α) (x : α) :
    pmatch S [x] = if x ∈ S then ([], [x]) else ([x], []) := by
  by_cases hx : x ∈ S <;> simp [pmatch, pstep, hx]

lemma foldl_pstep_eq_pmerge (S : Finset α) (init : List α × List α) (L : List α) :
    L.foldl (pstep S) init = pmerge init (pmatch S L) := by
  induction L generalizing init with
  | nil => simp [pmatch, pmerge_nil_right]
  | cons x xs ih =>
    simp only [pmatch, List.foldl_cons] at ih ⊢
    rw [ih (pstep S init x), ih (pstep S ([], []) x), pstep_eq_pmerge S init x, pmerge_assoc]

lemma pmatch_append (S : Finset α) (L₁ L₂ : List α) :
    pmatch S (L₁ ++ L₂) = pmerge (pmatch S L₁) (pmatch S L₂) := by
  simp only [pmatch, List.foldl_append]
  exact foldl_pstep_eq_pmerge S (L₁.foldl (pstep S) ([], [])) L₂

lemma pmatch_cons (S : Finset α) (x : α) (L : List α) :
    pmatch S (x :: L) = pmerge (pmatch S [x]) (pmatch S L) :=
  pmatch_append S [x] L

lemma pmatch_concat (S : Finset α) (L : List α) (x : α) :
    pmatch S (L ++ [x]) = pstep S (pmatch S L) x := by
  unfold pmatch
  rw [List.foldl_append]
  rfl

/-- Balance identity: `2 * (# opens in L) + |C(L)| = |L| + |O(L)|`. -/
lemma pmatch_balance (S : Finset α) (L : List α) :
    2 * (L.filter (fun x => decide (x ∈ S))).length + (pmatch S L).1.length =
      L.length + (pmatch S L).2.length := by
  induction L using List.reverseRecOn with
  | nil => simp [pmatch]
  | append_singleton L x ih =>
    rw [pmatch_concat, List.filter_append, List.length_append, List.length_append]
    by_cases hx : x ∈ S
    · simp only [pstep, hx, ↓reduceIte, List.filter_cons, decide_true, List.filter_nil,
        List.length_cons, List.length_nil] at ih ⊢
      omega
    · simp only [pstep, hx, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true,
        List.filter_nil, List.length_nil, List.length_singleton] at ih ⊢
      cases h : (pmatch S L).2 with
      | nil =>
        simp only [h, List.length_nil, List.length_append, List.length_singleton] at ih ⊢
        omega
      | cons y ys =>
        simp only [h, List.length_cons] at ih ⊢
        omega

/-- Erasing an element not in `L` leaves `pmatch S L` unchanged. -/
lemma pmatch_erase_of_not_mem (S : Finset α) {x : α} {L : List α} (hx : x ∉ L) :
    pmatch (S.erase x) L = pmatch S L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L y ih =>
    have hy : y ≠ x := fun h => hx (by simp [h])
    have hxL : x ∉ L := fun h => hx (by simp [h])
    rw [pmatch_concat, pmatch_concat, ih hxL]
    simp [pstep, Finset.mem_erase, hy]

/-- Every element in `(pmatch S L).1` is in `L` and not in `S`; every element in `(pmatch S L).2`
is in `L` and in `S`. -/
lemma pmatch_mem (S : Finset α) (L : List α) :
    (∀ z ∈ (pmatch S L).1, z ∈ L ∧ z ∉ S) ∧
    (∀ z ∈ (pmatch S L).2, z ∈ L ∧ z ∈ S) := by
  induction L using List.reverseRecOn with
  | nil => simp [pmatch]
  | append_singleton L x ih =>
    rw [pmatch_concat]
    by_cases hx : x ∈ S
    · simp only [pstep, hx, ↓reduceIte]
      refine ⟨fun z hz => ⟨List.mem_append_left _ (ih.1 z hz).1, (ih.1 z hz).2⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨by simp, hx⟩
      · exact ⟨List.mem_append_left _ (ih.2 z hz').1, (ih.2 z hz').2⟩
    · simp only [pstep, hx, ↓reduceIte]
      cases h : (pmatch S L).2 with
      | nil =>
        refine ⟨?_, by simp⟩
        intro z hz
        rcases List.mem_append.mp hz with hz' | hz'
        · exact ⟨List.mem_append_left _ (ih.1 z hz').1, (ih.1 z hz').2⟩
        · simp only [List.mem_singleton] at hz'; subst hz'; exact ⟨by simp, hx⟩
      | cons y ys =>
        refine ⟨fun z hz => ⟨List.mem_append_left _ (ih.1 z hz).1, (ih.1 z hz).2⟩, ?_⟩
        intro z hz
        have hz' : z ∈ (pmatch S L).2 := by rw [h]; exact List.mem_cons_of_mem y hz
        exact ⟨List.mem_append_left _ (ih.2 z hz').1, (ih.2 z hz').2⟩

/-- Splitting lemma for Greene–Kleitman: if `O(S, L)` is nonempty with bottom (oldest/first)
element `x`, then `L = P ++ x :: Q` with `O(S, P) = []` and `C(S, Q) = []`. -/
lemma gk_split (S : Finset α) (L : List α) (ho : (pmatch S L).2 ≠ []) :
    ∃ P Q : List α, L = P ++ (pmatch S L).2.getLast ho :: Q ∧
      (pmatch S P).2 = [] ∧ (pmatch S Q).1 = [] ∧ (pmatch S L).2.getLast ho ∈ S := by
  induction L using List.reverseRecOn with
  | nil => exact absurd rfl ho
  | append_singleton L z ih =>
    have hstep : pmatch S (L ++ [z]) = pstep S (pmatch S L) z := pmatch_concat S L z
    by_cases hz : z ∈ S
    · have hO : (pmatch S (L ++ [z])).2 = z :: (pmatch S L).2 := by
        rw [hstep]; simp [pstep, hz]
      cases hL : (pmatch S L).2 with
      | nil =>
        have hlast : (pmatch S (L ++ [z])).2.getLast ho = z := by
          have h1 : (pmatch S (L ++ [z])).2 = [z] := by rw [hO, hL]
          exact (List.getLast_congr ho (by simp) h1).trans (List.getLast_singleton _)
        refine ⟨L, [], by simp [hlast], hL, rfl, by rw [hlast]; exact hz⟩
      | cons y ys =>
        have hoL : (pmatch S L).2 ≠ [] := by rw [hL]; simp
        obtain ⟨P, Q, hLPQ, hPo, hQc, hxS⟩ := ih hoL
        have hlast : (pmatch S (L ++ [z])).2.getLast ho = (pmatch S L).2.getLast hoL := by
          have hne' : z :: (pmatch S L).2 ≠ [] := by simp
          calc (pmatch S (L ++ [z])).2.getLast ho
              = (z :: (pmatch S L).2).getLast hne' := List.getLast_congr ho hne' hO
            _ = (pmatch S L).2.getLast hoL := List.getLast_cons hoL
        rw [hlast]
        refine ⟨P, Q ++ [z], by conv_lhs => rw [hLPQ]; simp, hPo, ?_, hxS⟩
        rw [pmatch_concat]; simp [pstep, hz, hQc]
    · cases hL : (pmatch S L).2 with
      | nil =>
        exfalso; apply ho; rw [hstep]; simp [pstep, hz, hL]
      | cons y ys =>
        have hO : (pmatch S (L ++ [z])).2 = ys := by rw [hstep]; simp [pstep, hz, hL]
        have hys : ys ≠ [] := by rwa [← hO]
        have hoL : (pmatch S L).2 ≠ [] := by rw [hL]; simp
        obtain ⟨P, Q, hLPQ, hPo, hQc, hxS⟩ := ih hoL
        have hlast : (pmatch S (L ++ [z])).2.getLast ho = (pmatch S L).2.getLast hoL := by
          calc (pmatch S (L ++ [z])).2.getLast ho
              = ys.getLast hys := List.getLast_congr ho hys hO
            _ = (y :: ys).getLast (by simp) := (List.getLast_cons hys).symm
            _ = (pmatch S L).2.getLast hoL := List.getLast_congr (by simp) hoL hL.symm
        rw [hlast]
        set x0 := (pmatch S L).2.getLast hoL
        have hQo_ne : (pmatch S Q).2 ≠ [] := by
          intro hQnil
          have hcalc : pmatch S L = ((pmatch S P).1, [x0]) := by
            conv_lhs => rw [hLPQ]
            rw [pmatch_append, pmatch_cons, pmatch_singleton,
              ite_eq_left_iff.mpr (fun h => absurd hxS h)]
            simp [pmerge, pcancel_nil_right, hPo, hQc, hQnil]
          have hlen : (pmatch S L).2.length = 1 := by rw [hcalc]; rfl
          rw [hL] at hlen
          cases ys with
          | nil => exact hys rfl
          | cons _ _ => simp at hlen
        refine ⟨P, Q ++ [z], by rw [hLPQ]; simp, hPo, ?_, hxS⟩
        rw [pmatch_concat]
        cases hQ2 : (pmatch S Q).2 with
        | nil => exact absurd hQ2 hQo_ne
        | cons _ _ => simp [pstep, hz, hQ2, hQc]

/-- **Greene–Kleitman Lemma**: for a `Nodup` list `L` with `O(S, L) ≠ []`, letting `x` be the
bottom/first unmatched open `(pmatch S L).2.getLast ho`, we have `x ∈ S`, and erasing `x` from `S`
appends `x` to `C` and drops `x` from the bottom of `O`. -/
lemma gk_erase (S : Finset α) {L : List α} (hnd : L.Nodup) (ho : (pmatch S L).2 ≠ []) :
    let x := (pmatch S L).2.getLast ho
    x ∈ S ∧
    pmatch (S.erase x) L = ((pmatch S L).1 ++ [x], (pmatch S L).2.dropLast) := by
  intro x
  obtain ⟨P, Q, hLPQ, hPo, hQc, hxS⟩ := gk_split S L ho
  change L = P ++ x :: Q at hLPQ
  change x ∈ S at hxS
  refine ⟨hxS, ?_⟩
  have hnd' : (P ++ x :: Q).Nodup := hLPQ ▸ hnd
  have hxP : x ∉ P := by
    intro h
    exact (List.nodup_append.mp hnd').2.2 x h x (List.mem_cons_self ..) rfl
  have hxQ : x ∉ Q := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  have hS_calc : pmatch S L = ((pmatch S P).1, (pmatch S Q).2 ++ [x]) := by
    rw [hLPQ, pmatch_append, pmatch_cons, pmatch_singleton,
      ite_eq_left_iff.mpr (fun h => absurd hxS h)]
    simp [pmerge, pcancel_nil_right, hPo, hQc]
  have hT_calc : pmatch (S.erase x) L = ((pmatch S P).1 ++ [x], (pmatch S Q).2) := by
    rw [hLPQ, pmatch_append, pmatch_cons, pmatch_singleton,
      ite_eq_right_iff.mpr (fun h => absurd h (Finset.notMem_erase x S))]
    rw [pmatch_erase_of_not_mem S hxP, pmatch_erase_of_not_mem S hxQ]
    simp [pmerge, pcancel_nil_left, pcancel_nil_right, hPo, hQc]
  rw [hT_calc, hS_calc]
  simp

/-- **BreakPair Lemma** (Codex 5-line simplification):
Suppose `L.Nodup`, `O(S, P) = []`, and `L = P ++ x :: R` with `pmatch S (x :: R) = ([], [])`.
Then `x ∈ S`, and there exists `y` such that
`pmatch (S.erase x) L = ((pmatch S L).1 ++ [x, y], [])`. -/
lemma breakPair_erase (S : Finset α) {L P R : List α} {x : α}
    (hnd : L.Nodup) (hL : L = P ++ x :: R)
    (hPo : (pmatch S P).2 = []) (hbal : pmatch S (x :: R) = ([], [])) :
    x ∈ S ∧ ∃ y : α, pmatch (S.erase x) L = ((pmatch S L).1 ++ [x, y], []) := by
  have hnd' : (P ++ x :: R).Nodup := hL ▸ hnd
  have hxP : x ∉ P := by
    intro h
    exact (List.nodup_append.mp hnd').2.2 x h x (List.mem_cons_self ..) rfl
  have hxR : x ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  have hxS : x ∈ S := by
    by_contra hxn
    rw [pmatch_cons, pmatch_singleton, ite_eq_right_iff.mpr (fun h => absurd h hxn)] at hbal
    simp [pmerge, pcancel_nil_left] at hbal
  refine ⟨hxS, ?_⟩
  have hbal1 : pmerge ([], [x]) (pmatch S R) = ([], []) := by
    rwa [pmatch_cons, pmatch_singleton, ite_eq_left_iff.mpr (fun h => absurd hxS h)] at hbal
  have hR_cases : ∃ y, pmatch S R = ([y], []) := by
    rcases hR : pmatch S R with ⟨cR, oR⟩
    rw [hR] at hbal1
    cases cR with
    | nil => simp [pmerge, pcancel_nil_right] at hbal1
    | cons y ys =>
      simp only [pmerge, pcancel, List.nil_append, List.append_nil, Prod.mk.injEq] at hbal1
      rcases hbal1 with ⟨hys, hoR⟩
      subst hys; subst hoR
      exact ⟨y, rfl⟩
  obtain ⟨y, hRy⟩ := hR_cases
  refine ⟨y, ?_⟩
  have hS_L : (pmatch S L).1 = (pmatch S P).1 := by
    rw [hL, pmatch_append, hbal, pmerge_nil_right]
  rw [hS_L, hL, pmatch_append, pmatch_cons, pmatch_singleton,
    ite_eq_right_iff.mpr (fun h => absurd h (Finset.notMem_erase x S))]
  rw [pmatch_erase_of_not_mem S hxP, pmatch_erase_of_not_mem S hxR, hRy]
  simp [pmerge, pcancel_nil_left, hPo]

/-- Decomposition of any list `L` with `O(S, L) = []` into `P ++ R` where `O(S, P) = []`,
`pmatch S R = ([], [])`, `P` is empty if `C(S, L) = []`, and otherwise `P` ends with the
last close of `C(S, L)`. -/
lemma split_after_last_close (S : Finset α) :
    ∀ n : ℕ, ∀ L : List α, L.length ≤ n → (pmatch S L).2 = [] →
      ∃ P R : List α, L = P ++ R ∧ (pmatch S P).2 = [] ∧ pmatch S R = ([], []) ∧
        (pmatch S P).1 = (pmatch S L).1 ∧
        ((pmatch S L).1 = [] → P = []) ∧
        (∀ hne : (pmatch S L).1 ≠ [], ∃ P0, P = P0 ++ [(pmatch S L).1.getLast hne]) := by
  intro n
  induction n with
  | zero =>
    intro L hlen _
    cases L with
    | nil =>
      refine ⟨[], [], rfl, rfl, rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen ho
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨[], [], rfl, rfl, rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
    | append_singleton L z _ =>
      by_cases hcond : (pmatch S L).2 = [] ∧ z ∉ S
      · refine ⟨L ++ [z], [], by simp, ?_, rfl, rfl, ?_, ?_⟩
        · rw [pmatch_concat]; simp [pstep, hcond.1, hcond.2]
        · intro hnil
          rw [pmatch_concat] at hnil
          simp [pstep, hcond.1, hcond.2] at hnil
        · intro hne
          refine ⟨L, ?_⟩
          have hlast : (pmatch S (L ++ [z])).1.getLast hne = z := by
            have h1 : (pmatch S (L ++ [z])).1 = (pmatch S L).1 ++ [z] := by
              rw [pmatch_concat]; simp [pstep, hcond.1, hcond.2]
            simp [h1]
          rw [hlast]
      · have hzn : z ∉ S := by
          intro hzS
          rw [pmatch_concat] at ho
          simp [pstep, hzS] at ho
        have hoL_ne : (pmatch S L).2 ≠ [] := fun h => hcond ⟨h, hzn⟩
        obtain ⟨P0, Q0, hLPQ, hP0o, hQ0c, hwS⟩ := gk_split S L hoL_ne
        set w := (pmatch S L).2.getLast hoL_ne
        have hQ0o : (pmatch S Q0).2 = [] := by
          have hOL : (pmatch S L).2 = (pmatch S Q0).2 ++ [w] := by
            rw [hLPQ, pmatch_append, pmatch_cons, pmatch_singleton,
              ite_eq_left_iff.mpr (fun h => absurd hwS h)]
            simp [pmerge, pcancel_nil_right, hP0o, hQ0c]
          rw [pmatch_concat] at ho
          simp only [pstep, hzn, ↓reduceIte] at ho
          cases h2 : (pmatch S L).2 with
          | nil => exact absurd h2 hoL_ne
          | cons a as =>
            simp only [h2] at ho
            subst ho
            rw [h2] at hOL
            have hlenQ := congrArg List.length hOL
            simp at hlenQ
            exact hlenQ
        have hbal_wQ0z : pmatch S (w :: (Q0 ++ [z])) = ([], []) := by
          rw [pmatch_cons, pmatch_singleton, ite_eq_left_iff.mpr (fun h => absurd hwS h),
            pmatch_concat]
          simp [pstep, hzn, hQ0c, hQ0o, pmerge, pcancel]
        have hL_eq : L ++ [z] = P0 ++ (w :: (Q0 ++ [z])) := by simp [hLPQ]
        have hP0_len : P0.length ≤ n := by
          have := congrArg List.length hL_eq
          simp at this hlen
          omega
        have hP0c_eq : (pmatch S P0).1 = (pmatch S (L ++ [z])).1 := by
          rw [hL_eq, pmatch_append, hbal_wQ0z, pmerge_nil_right]
        obtain ⟨P, R0, hP0eq, hPo, hR0bal, hPc, hPnil, hPlast⟩ := ih P0 hP0_len hP0o
        refine ⟨P, R0 ++ (w :: (Q0 ++ [z])), ?_, hPo, ?_, ?_, ?_, ?_⟩
        · rw [hL_eq, hP0eq, List.append_assoc]
        · rw [pmatch_append, hR0bal, hbal_wQ0z, pmerge_nil_left]
        · rw [hPc, hP0c_eq]
        · intro hnil; exact hPnil (hP0c_eq.trans hnil)
        · intro hne
          have hne0 : (pmatch S P0).1 ≠ [] := by rw [hP0c_eq]; exact hne
          obtain ⟨P1, hP1⟩ := hPlast hne0
          refine ⟨P1, ?_⟩
          rw [hP1, List.getLast_congr hne0 hne hP0c_eq]

end ParenMatching

/-! ## Section 4: Cyclic Geometry, Rotation Invariance, and Decoder Witness Theorem -/

section CyclicDecoder

/-- Forward cyclic distance from `u` to `v` in `Fin q`. -/
def cdist {q : ℕ} (u v : Fin q) : ℕ :=
  (v.val + q - u.val) % q

/-- Strict cyclic preference tournament on `Fin q`. -/
def pref {q : ℕ} (u v : Fin q) : Prop :=
  cdist u v < cdist v u ∨ (cdist u v = cdist v u ∧ u.val < v.val)

instance {q : ℕ} (u v : Fin q) : Decidable (pref u v) := by
  unfold pref; infer_instance

lemma cdist_self {q : ℕ} (u : Fin q) : cdist u u = 0 := by
  simp [cdist]

lemma cdist_of_lt {q : ℕ} {u v : Fin q} (h : u.val < v.val) :
    cdist u v = v.val - u.val := by
  unfold cdist
  have h1 : v.val + q - u.val = (v.val - u.val) + q := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma cdist_of_gt {q : ℕ} {u v : Fin q} (h : v.val < u.val) :
    cdist u v = q + v.val - u.val := by
  unfold cdist
  have h1 : v.val + q - u.val = q + v.val - u.val := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

lemma cdist_pos {q : ℕ} {u v : Fin q} (h : u ≠ v) : 0 < cdist u v := by
  have hne : u.val ≠ v.val := fun heq => h (Fin.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [cdist_of_lt hlt]; omega
  · rw [cdist_of_gt hgt]; omega

lemma cdist_lt {q : ℕ} (hq : 0 < q) (u v : Fin q) : cdist u v < q :=
  Nat.mod_lt _ hq

lemma cdist_add_symm {q : ℕ} {u v : Fin q} (h : u ≠ v) : cdist u v + cdist v u = q := by
  have hne : u.val ≠ v.val := fun heq => h (Fin.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [cdist_of_lt hlt, cdist_of_gt hlt]; omega
  · rw [cdist_of_gt hgt, cdist_of_lt hgt]; omega

lemma pref_irrefl {q : ℕ} (u : Fin q) : ¬ pref u u := by
  simp [pref]

lemma pref_asymm {q : ℕ} {u v : Fin q} (h : u ≠ v) : pref u v ↔ ¬ pref v u := by
  have hne : u.val ≠ v.val := fun heq => h (Fin.ext heq)
  unfold pref
  omega

lemma pref_of_cdist_le_half {k : ℕ} {u v : Fin (2 * k + 2)} (hne : u ≠ v)
    (h : cdist u v ≤ k) : pref u v := by
  have hsum := cdist_add_symm hne
  left; omega

lemma cdist_le_of_pref {k : ℕ} {u v : Fin (2 * k + 2)} (h : pref u v) :
    cdist u v ≤ k + 1 := by
  have hne : u ≠ v := fun heq => by subst heq; exact pref_irrefl u h
  have hsum := cdist_add_symm hne
  unfold pref at h
  omega

/-- Forward cyclic list of length `len` starting at `s` in `Fin q`. -/
def cycList {q : ℕ} (hq : 0 < q) (s : Fin q) (len : ℕ) : List (Fin q) :=
  (List.range len).map fun i => ⟨(s.val + i) % q, Nat.mod_lt _ hq⟩

/-- Next vertex clockwise on `Fin q`. -/
def cnext {q : ℕ} (hq : 0 < q) (s : Fin q) : Fin q :=
  ⟨(s.val + 1) % q, Nat.mod_lt _ hq⟩

/-- Open forward arc from `u` to `v` (strictly between `u` and `v`). -/
def openArc {q : ℕ} (hq : 0 < q) (u v : Fin q) : List (Fin q) :=
  cycList hq (cnext hq u) (cdist u v - 1)

lemma cycList_length {q : ℕ} (hq : 0 < q) (s : Fin q) (len : ℕ) :
    (cycList hq s len).length = len := by
  simp [cycList]

lemma cycList_zero {q : ℕ} (hq : 0 < q) (s : Fin q) :
    cycList hq s 0 = [] := rfl

lemma cycList_one {q : ℕ} (hq : 0 < q) (s : Fin q) :
    cycList hq s 1 = [s] := by
  simp [cycList, Nat.mod_eq_of_lt s.isLt]

lemma cycList_add {q : ℕ} (hq : 0 < q) (s : Fin q) (l₁ l₂ : ℕ) :
    cycList hq s (l₁ + l₂) =
      cycList hq s l₁ ++ cycList hq ⟨(s.val + l₁) % q, Nat.mod_lt _ hq⟩ l₂ := by
  simp only [cycList, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  ext
  simp [Function.comp, Nat.add_assoc]

lemma cycList_succ {q : ℕ} (hq : 0 < q) (s : Fin q) (len : ℕ) :
    cycList hq s (len + 1) = s :: cycList hq (cnext hq s) len := by
  have h := cycList_add hq s 1 len
  rw [Nat.add_comm] at h
  rw [h, cycList_one]
  rfl

lemma cycList_concat {q : ℕ} (hq : 0 < q) (s : Fin q) (len : ℕ) :
    cycList hq s (len + 1) =
      cycList hq s len ++ [⟨(s.val + len) % q, Nat.mod_lt _ hq⟩] := by
  rw [cycList_add, cycList_one]

lemma cycList_nodup {q : ℕ} (hq : 0 < q) (s : Fin q) {len : ℕ} (hlen : len ≤ q) :
    (cycList hq s len).Nodup := by
  unfold cycList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hmod : (s.val + i) % q = (s.val + j) % q := congrArg Fin.val heq
  have hi' : i < q := by omega
  have hj' : j < q := by omega
  have hcancel : ∀ a b : ℕ, a < b → b < q → (s.val + a) % q = (s.val + b) % q → False := by
    intro a b hab hbq h
    have h1 : (s.val + b) % q = ((s.val + a) % q + (b - a)) % q := by
      have h2 : s.val + b = (s.val + a) + (b - a) := by omega
      rw [h2, Nat.mod_add_mod]
    rw [← h] at h1
    set x := (s.val + a) % q
    have hx : x < q := Nat.mod_lt _ hq
    by_cases hlt : x + (b - a) < q
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have h2 : x + (b - a) = (x + (b - a) - q) + q := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcancel i j hlt hj' hmod
  · exact hcancel j i hgt hi' hmod.symm

lemma mem_cycList_full {q : ℕ} (hq : 0 < q) (s x : Fin q) :
    x ∈ cycList hq s q := by
  unfold cycList
  rw [List.mem_map]
  refine ⟨cdist s x, List.mem_range.mpr (cdist_lt hq s x), ?_⟩
  ext
  change (s.val + (x.val + q - s.val) % q) % q = x.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : s.val + (x.val + q - s.val) = x.val + q := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

lemma cycList_full_filter_card {q : ℕ} (hq : 0 < q) (s : Fin q) (S : Finset (Fin q)) :
    ((cycList hq s q).filter (fun x => decide (x ∈ S))).length = S.card := by
  have hnd : ((cycList hq s q).filter (fun x => decide (x ∈ S))).Nodup :=
    (cycList_nodup hq s le_rfl).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [mem_cycList_full hq s x]

/-- Key full-circle splitting around a single element `a`:
`cycList (a + 1) q = cycList (a + 1) (q - 1) ++ [a]`. -/
lemma cycList_split_one {q : ℕ} (hq : 0 < q) (a : Fin q) :
    cycList hq (cnext hq a) q = cycList hq (cnext hq a) (q - 1) ++ [a] := by
  have h1 : cycList hq (cnext hq a) q = cycList hq (cnext hq a) ((q - 1) + 1) := by
    congr 1; omega
  rw [h1, cycList_concat]
  congr 2
  ext
  change ((a.val + 1) % q + (q - 1)) % q = a.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : a.val + 1 + (q - 1) = a.val + q := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Key full-circle splitting around two distinct elements `b, a`:
`cycList (b + 1) q = openArc b a ++ [a] ++ openArc a b ++ [b]`. -/
lemma cycList_split_two {q : ℕ} (hq : 0 < q) {a b : Fin q} (hab : a ≠ b) :
    cycList hq (cnext hq b) q = openArc hq b a ++ [a] ++ openArc hq a b ++ [b] := by
  have hba_pos : 0 < cdist b a := cdist_pos hab.symm
  have hab_pos : 0 < cdist a b := cdist_pos hab
  have hsum : cdist b a + cdist a b = q := cdist_add_symm hab.symm
  have hpt_a : (⟨((cnext hq b).val + (cdist b a - 1)) % q, Nat.mod_lt _ hq⟩ : Fin q) = a := by
    ext
    change ((b.val + 1) % q + (cdist b a - 1)) % q = a.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : b.val + 1 + (cdist b a - 1) = b.val + cdist b a := by omega
    rw [h1]
    unfold cdist
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : b.val + (a.val + q - b.val) = a.val + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hpt_a1 : (⟨((cnext hq b).val + cdist b a) % q, Nat.mod_lt _ hq⟩ : Fin q) = cnext hq a := by
    ext
    change ((b.val + 1) % q + cdist b a) % q = (a.val + 1) % q
    have h1 : ((b.val + 1) % q + cdist b a) % q =
        (((b.val + 1) % q + (cdist b a - 1)) % q + 1) % q := by
      symm
      rw [Nat.mod_add_mod]
      congr 1; omega
    have hpa : ((b.val + 1) % q + (cdist b a - 1)) % q = a.val := congrArg Fin.val hpt_a
    rw [h1, hpa]
  have hpt_b : (⟨((cnext hq a).val + (cdist a b - 1)) % q, Nat.mod_lt _ hq⟩ : Fin q) = b := by
    ext
    change ((a.val + 1) % q + (cdist a b - 1)) % q = b.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : a.val + 1 + (cdist a b - 1) = a.val + cdist a b := by omega
    rw [h1]
    unfold cdist
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : a.val + (b.val + q - a.val) = b.val + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  unfold openArc
  have h0 : cycList hq (cnext hq b) q = cycList hq (cnext hq b) (cdist b a + cdist a b) := by
    congr 1; exact hsum.symm
  rw [h0, cycList_add, hpt_a1]
  have h1 : cycList hq (cnext hq b) (cdist b a) =
      cycList hq (cnext hq b) ((cdist b a - 1) + 1) := by congr 1; omega
  have h2 : cycList hq (cnext hq a) (cdist a b) =
      cycList hq (cnext hq a) ((cdist a b - 1) + 1) := by congr 1; omega
  rw [h1, h2, cycList_concat, cycList_concat, hpt_a, hpt_b]
  simp [List.append_assoc]

/-- Helper: `cdist u ⟨(u.val + d) % q, _⟩ = d` whenever `d < q`. -/
lemma cdist_add_step {q : ℕ} (hq : 0 < q) (u : Fin q) {d : ℕ} (hd : d < q) :
    cdist u ⟨(u.val + d) % q, Nat.mod_lt _ hq⟩ = d := by
  unfold cdist
  dsimp only
  by_cases hle : u.val + d < q
  · rw [Nat.mod_eq_of_lt hle]
    have h1 : u.val + d + q - u.val = d + q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have h2 : u.val + d = (u.val + d - q) + q := by omega
    have hmod : (u.val + d) % q = u.val + d - q := by
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h3 : u.val + d - q + q - u.val = d := by omega
    rw [h3, Nat.mod_eq_of_lt hd]

/-- Cyclic distance of any element in `openArc u v`: `x = (u + 1 + i) % q` has `cdist u x = i + 1`
and `cdist x v = cdist u v - (i + 1)`. -/
lemma cdist_mem_openArc {q : ℕ} (hq : 0 < q) {u v x : Fin q} (hx : x ∈ openArc hq u v) :
    0 < cdist u x ∧ cdist u x < cdist u v ∧ cdist u x + cdist x v = cdist u v := by
  unfold openArc cycList at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  have huv_lt : cdist u v < q := cdist_lt hq u v
  have hpt : (⟨((cnext hq u).val + i) % q, Nat.mod_lt _ hq⟩ : Fin q) =
      ⟨(u.val + (i + 1)) % q, Nat.mod_lt _ hq⟩ := by
    ext; unfold cnext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  rw [hpt]
  have hux : cdist u ⟨(u.val + (i + 1)) % q, Nat.mod_lt _ hq⟩ = i + 1 :=
    cdist_add_step hq u (by omega)
  have hxv : cdist ⟨(u.val + (i + 1)) % q, Nat.mod_lt _ hq⟩ v = cdist u v - (i + 1) := by
    set w : Fin q := ⟨(u.val + (i + 1)) % q, Nat.mod_lt _ hq⟩
    have hv_eq : v = ⟨(w.val + (cdist u v - (i + 1))) % q, Nat.mod_lt _ hq⟩ := by
      ext; dsimp only [w]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : u.val + (i + 1) + (cdist u v - (i + 1)) = u.val + cdist u v := by omega
      rw [h1]
      unfold cdist
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : u.val + (v.val + q - u.val) = v.val + q := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    conv_lhs => rw [hv_eq]
    exact cdist_add_step hq w (by omega)
  rw [hux, hxv]
  omega

/-- If `x` appears at or before `y` in `openArc a b` (specifically `openArc a b = P ++ y :: R`
with `x ∈ P ++ [y]`), then `cdist a x ≤ cdist a y`. -/
lemma cdist_le_of_prefix_openArc {q : ℕ} (hq : 0 < q) {a b x y : Fin q}
    {P R : List (Fin q)} (hsplit : openArc hq a b = P ++ y :: R) (hx : x ∈ P ++ [y]) :
    cdist a x ≤ cdist a y := by
  have hx_idx : ∃ i, i ≤ P.length ∧ i < (openArc hq a b).length ∧ (openArc hq a b)[i]? = some x := by
    rcases List.mem_append.mp hx with hxP | hxy
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP
      refine ⟨i, by omega, by rw [hsplit]; simp; omega, ?_⟩
      rw [hsplit, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    · simp only [List.mem_singleton] at hxy; subst hxy
      refine ⟨P.length, le_rfl, by rw [hsplit]; simp, ?_⟩
      rw [hsplit, List.getElem?_append_right le_rfl]; simp
  have hy_idx : (openArc hq a b)[P.length]? = some y := by
    rw [hsplit, List.getElem?_append_right le_rfl]; simp
  obtain ⟨i, hile, hilt, hxi⟩ := hx_idx
  have hP_lt : P.length < (openArc hq a b).length := by rw [hsplit]; simp
  have hval : ∀ j (hj : j < (openArc hq a b).length),
      ∀ z, (openArc hq a b)[j]? = some z → cdist a z = j + 1 := by
    intro j hj z hz
    unfold openArc cycList at hj hz
    simp only [List.length_map, List.length_range] at hj
    rw [List.getElem?_map, List.getElem?_range hj] at hz
    simp only [Option.map_some, Option.some.injEq] at hz
    subst hz
    have hab_lt : cdist a b < q := cdist_lt hq a b
    have hpt : (⟨((cnext hq a).val + j) % q, Nat.mod_lt _ hq⟩ : Fin q) =
        ⟨(a.val + (j + 1)) % q, Nat.mod_lt _ hq⟩ := by
      ext; unfold cnext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hpt]
    exact cdist_add_step hq a (by omega)
  rw [hval i hilt x hxi, hval P.length hP_lt y hy_idx]
  omega

/-- If `u ∈ openArc a b` and `b ≠ a`, then `cdist b u = cdist b a + cdist a u`. -/
lemma cdist_add_openArc {q : ℕ} (hq : 0 < q) {a b u : Fin q} (hab : a ≠ b)
    (hu : u ∈ openArc hq a b) : cdist b u = cdist b a + cdist a u := by
  obtain ⟨hau_pos, hau_lt, _⟩ := cdist_mem_openArc hq hu
  have hsum : cdist b a + cdist a b = q := cdist_add_symm hab.symm
  have hlt : cdist b a + cdist a u < q := by omega
  have hu_eq : u = ⟨(b.val + (cdist b a + cdist a u)) % q, Nat.mod_lt _ hq⟩ := by
    ext; dsimp only
    rw [← Nat.add_assoc, Nat.add_mod]
    have hba_eq : (b.val + cdist b a) % q = a.val := by
      unfold cdist
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h : b.val + (a.val + q - b.val) = a.val + q := by omega
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    rw [hba_eq]
    unfold cdist
    have h : a.val + (u.val + q - a.val) = u.val + q := by omega
    calc u.val = (u.val + q) % q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      _ = (a.val + (u.val + q - a.val)) % q := by rw [h]
      _ = (a.val % q + (u.val + q - a.val) % q) % q := Nat.add_mod _ _ _
      _ = (a.val + (u.val + q - a.val) % q) % q := by rw [Nat.mod_eq_of_lt a.isLt]
      _ = (a.val + (u.val + q - a.val) % q % q) % q := by rw [Nat.mod_mod]
  conv_lhs => rw [hu_eq]
  exact cdist_add_step hq b hlt

/-! ### Cyclic Rotation Invariance of the Last Two Unmatched Closes -/

/-- The unordered set of the last two elements of a list. -/
def lastTwo {α : Type*} [DecidableEq α] (L : List α) : Finset α :=
  (L.drop (L.length - 2)).toFinset

lemma lastTwo_cons_of_two_le {α : Type*} [DecidableEq α] (z : α) {L : List α} (h : 2 ≤ L.length) :
    lastTwo (z :: L) = lastTwo L := by
  unfold lastTwo
  simp only [List.length_cons]
  have h1 : L.length + 1 - 2 = (L.length - 2) + 1 := by omega
  rw [h1, List.drop_succ_cons]

lemma lastTwo_pair {α : Type*} [DecidableEq α] (u v : α) :
    lastTwo [u, v] = {u, v} := by
  simp [lastTwo]

/-- One-step cyclic rotation invariance: if `|C(z :: R)| = |O(z :: R)| + 2`, then
`lastTwo (C(z :: R)) = lastTwo (C(R ++ [z]))`. -/
lemma lastTwo_rotate_one {α : Type*} [DecidableEq α] (S : Finset α) (z : α) (R : List α)
    (hbal : (pmatch S (z :: R)).1.length = (pmatch S (z :: R)).2.length + 2) :
    lastTwo (pmatch S (z :: R)).1 = lastTwo (pmatch S (R ++ [z])).1 := by
  rcases hR : pmatch S R with ⟨cR, oR⟩
  have hcons : pmatch S (z :: R) = pmerge (pmatch S [z]) (cR, oR) := by
    rw [pmatch_cons, hR]
  have hcat : pmatch S (R ++ [z]) = pstep S (cR, oR) z := by
    rw [pmatch_concat, hR]
  rw [hcons] at hbal ⊢
  rw [hcat]
  by_cases hz : z ∈ S
  · -- z is '(' : prepending z drops the first of cR (since |cR| = |oR| + 3 ≥ 3); appending z leaves cR!
    rw [pmatch_singleton, ite_eq_left_iff.mpr (fun h => absurd hz h)] at hbal ⊢
    cases cR with
    | nil =>
      simp [pmerge, pcancel_nil_right] at hbal
    | cons c0 cs =>
      simp only [pmerge, pcancel, List.nil_append, List.append_nil] at hbal ⊢
      simp only [pstep, hz, ↓reduceIte]
      have hcs_ge : 2 ≤ cs.length := by omega
      exact (lastTwo_cons_of_two_le c0 hcs_ge).symm
  · -- z is ')' : prepending z gives z :: cR; appending z pops oR (if nonempty) or appends z (if oR = [])!
    rw [pmatch_singleton, ite_eq_right_iff.mpr (fun h => absurd h hz)] at hbal ⊢
    simp only [pmerge, pcancel_nil_left, List.singleton_append, List.append_nil] at hbal ⊢
    cases oR with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hbal
      cases cR with
      | nil => simp at hbal
      | cons c0 cs =>
        cases cs with
        | nil =>
          simp only [pstep, hz, ↓reduceIte, List.singleton_append]
          rw [lastTwo_pair, lastTwo_pair, Finset.pair_comm]
        | cons _ _ => simp at hbal
    | cons o0 os =>
      simp only [pstep, hz, ↓reduceIte]
      have hcR_ge : 2 ≤ cR.length := by simp at hbal; omega
      exact lastTwo_cons_of_two_le z hcR_ge

/-- Balance on any full cyclic traversal of `Fin (2 * k + 2)` when `S.card = k`:
`|C| = |O| + 2`. -/
lemma cycList_full_balance {k : ℕ} (S : Finset (Fin (2 * k + 2))) (hS : S.card = k)
    (s : Fin (2 * k + 2)) :
    (pmatch S (cycList (by omega) s (2 * k + 2))).1.length =
      (pmatch S (cycList (by omega) s (2 * k + 2))).2.length + 2 := by
  have hbal := pmatch_balance S (cycList (by omega) s (2 * k + 2))
  rw [cycList_full_filter_card, cycList_length, hS] at hbal
  omega

/-- Full cyclic rotation invariance: for `S.card = k` in `Fin (2 * k + 2)`, `lastTwo` of
unmatched closes is independent of the starting vertex `s`. -/
lemma lastTwo_cycList_eq {k : ℕ} (S : Finset (Fin (2 * k + 2))) (hS : S.card = k)
    (s₁ s₂ : Fin (2 * k + 2)) :
    lastTwo (pmatch S (cycList (by omega) s₁ (2 * k + 2))).1 =
    lastTwo (pmatch S (cycList (by omega) s₂ (2 * k + 2))).1 := by
  have hq : 0 < 2 * k + 2 := by omega
  have hstep_rot : ∀ s : Fin (2 * k + 2),
      lastTwo (pmatch S (cycList hq s (2 * k + 2))).1 =
      lastTwo (pmatch S (cycList hq (cnext hq s) (2 * k + 2))).1 := by
    intro s
    have h1 : cycList hq s (2 * k + 2) = s :: cycList hq (cnext hq s) (2 * k + 1) :=
      cycList_succ hq s (2 * k + 1)
    have h2 : cycList hq (cnext hq s) (2 * k + 2) =
        cycList hq (cnext hq s) (2 * k + 1) ++ [s] :=
      cycList_split_one hq s
    have hbal := cycList_full_balance S hS s
    rw [h1] at hbal ⊢
    rw [h2]
    exact lastTwo_rotate_one S s (cycList hq (cnext hq s) (2 * k + 1)) hbal
  have hiter : ∀ t : ℕ, ∀ s : Fin (2 * k + 2),
      lastTwo (pmatch S (cycList hq s (2 * k + 2))).1 =
      lastTwo (pmatch S (cycList hq ⟨(s.val + t) % (2 * k + 2), Nat.mod_lt _ hq⟩ (2 * k + 2))).1 := by
    intro t
    induction t with
    | zero =>
      intro s
      have hs : (⟨(s.val + 0) % (2 * k + 2), Nat.mod_lt _ hq⟩ : Fin (2 * k + 2)) = s := by
        ext; simp [Nat.mod_eq_of_lt s.isLt]
      rw [hs]
    | succ t ih =>
      intro s
      rw [ih s, hstep_rot]
      have hnext : cnext hq ⟨(s.val + t) % (2 * k + 2), Nat.mod_lt _ hq⟩ =
          ⟨(s.val + (t + 1)) % (2 * k + 2), Nat.mod_lt _ hq⟩ := by
        ext; unfold cnext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hnext]
  have hgoal := hiter (cdist s₁ s₂) s₁
  have hs2 : (⟨(s₁.val + cdist s₁ s₂) % (2 * k + 2), Nat.mod_lt _ hq⟩ : Fin (2 * k + 2)) = s₂ := by
    ext; dsimp only
    unfold cdist
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h : s₁.val + (s₂.val + (2 * k + 2) - s₁.val) = s₂.val + (2 * k + 2) := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt s₂.isLt]
  rw [hs2] at hgoal
  exact hgoal

/-- Elements in `(pmatch S L).1` are duplicate-free when `L.Nodup`. -/
lemma pmatch_fst_nodup {α : Type*} [DecidableEq α] (S : Finset α) {L : List α} (hnd : L.Nodup) :
    (pmatch S L).1.Nodup := by
  induction L using List.reverseRecOn with
  | nil => simp [pmatch]
  | append_singleton L x ih =>
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hxL : x ∉ L := fun h => (List.nodup_append.mp hnd).2.2 x h x (List.mem_singleton_self x) rfl
    rw [pmatch_concat]
    by_cases hx : x ∈ S
    · simp [pstep, hx, ih hndL]
    · simp only [pstep, hx, ↓reduceIte]
      cases h : (pmatch S L).2 with
      | nil =>
        rw [List.nodup_append]
        refine ⟨ih hndL, List.nodup_singleton x, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        exact hxL (pmatch_mem S L |>.1 a ha).1
      | cons y ys => exact ih hndL

/-- Endpoint guesses `g0` and `g1` on `Fin (2 * k + 2)`, oriented by `pref`. -/
def g0 {k : ℕ} (S : Finset (Fin (2 * k + 2))) : Fin (2 * k + 2) :=
  let c := (pmatch S (cycList (by omega) ⟨0, by omega⟩ (2 * k + 2))).1
  match c.drop (c.length - 2) with
  | [u, v] => if pref u v then u else v
  | _ => ⟨0, by omega⟩

def g1 {k : ℕ} (S : Finset (Fin (2 * k + 2))) : Fin (2 * k + 2) :=
  let c := (pmatch S (cycList (by omega) ⟨0, by omega⟩ (2 * k + 2))).1
  match c.drop (c.length - 2) with
  | [u, v] => if pref u v then v else u
  | _ => ⟨0, by omega⟩

/-- Key interface lemma: if from ANY start `s`, `lastTwo (pmatch S (cycList s q)).1 = {u, v}`
with `u ≠ v`, then `g0 S` and `g1 S` are `{u, v}` oriented by `pref`. -/
lemma g0_g1_of_lastTwo {k : ℕ} {S : Finset (Fin (2 * k + 2))} (hS : S.card = k)
    (s : Fin (2 * k + 2)) {u v : Fin (2 * k + 2)} (huv : u ≠ v)
    (heq : lastTwo (pmatch S (cycList (by omega) s (2 * k + 2))).1 = {u, v}) :
    g0 S = (if pref u v then u else v) ∧ g1 S = (if pref u v then v else u) := by
  have h0 : lastTwo (pmatch S (cycList (by omega) ⟨0, by omega⟩ (2 * k + 2))).1 = {u, v} := by
    rw [lastTwo_cycList_eq S hS ⟨0, by omega⟩ s, heq]
  set c := (pmatch S (cycList (by omega) ⟨0, by omega⟩ (2 * k + 2))).1 with hc_def
  have hclen : 2 ≤ c.length := by
    have hbal := cycList_full_balance S hS ⟨0, by omega⟩
    rw [← hc_def] at hbal
    omega
  have hdlen : (c.drop (c.length - 2)).length = 2 := by simp; omega
  have hnd : (c.drop (c.length - 2)).Nodup := by
    rw [hc_def]
    exact (pmatch_fst_nodup S (cycList_nodup (by omega) _ le_rfl)).drop
  cases hdrop : c.drop (c.length - 2) with
  | nil => simp [hdrop] at hdlen
  | cons a rest =>
    cases rest with
    | nil => simp [hdrop] at hdlen
    | cons b tail =>
      cases tail with
      | cons _ _ => simp [hdrop] at hdlen
      | nil =>
        have hab : a ≠ b := by
          rw [hdrop] at hnd; simp [List.nodup_cons] at hnd; exact hnd
        have hpair : ({a, b} : Finset (Fin (2 * k + 2))) = {u, v} := by
          simpa [lastTwo, hdrop] using h0
        have hcases : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          have ha : a ∈ ({u, v} : Finset _) := by rw [← hpair]; simp
          have hb : b ∈ ({u, v} : Finset _) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        have hg0 : g0 S = if pref a b then a else b := by
          unfold g0; dsimp only; rw [← hc_def, hdrop]
        have hg1 : g1 S = if pref a b then b else a := by
          unfold g1; dsimp only; rw [← hc_def, hdrop]
        rw [hg0, hg1]
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · by_cases hp : pref b a
          · have hnp : ¬ pref a b := (pref_asymm hab.symm).mp hp
            simp [hp, hnp]
          · have hp' : pref a b := not_not.mp (fun h => hp ((pref_asymm hab.symm).mpr h))
            simp [hp, hp']

/-! ### Total Clique Decoder `invElem` -/

/-- Penultimate element of a list (second from last), or default `d` if length < 2. -/
def penultimate {α : Type*} (L : List α) (d : α) : α :=
  L.getD (L.length - 2) d

lemma penultimate_append_two {α : Type*} (L : List α) (x y d : α) :
    penultimate (L ++ [x, y]) d = x := by
  unfold penultimate
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 : L.length + 2 - 2 = L.length := by omega
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

/-- Last element of a list, or default `d` if empty. -/
def lastOr {α : Type*} (L : List α) (d : α) : α :=
  L.getLastD d

lemma lastOr_append_singleton {α : Type*} (L : List α) (x d : α) :
    lastOr (L ++ [x]) d = x := by
  simp [lastOr]

/-- First unmatched element of `(c, o)` in traversal order (`c ++ o.reverse`). -/
def firstUnm {α : Type*} (st : List α × List α) (d : α) : α :=
  (st.1 ++ st.2.reverse).headD d

lemma firstUnm_eq_head {α : Type*} {c o : List α} {x : α} (d : α) :
    firstUnm (x :: c, o) d = x := rfl

/-- Total clique decoder `invElem a b T` for `q = 2 * k + 2`.
Uses ONLY `(a, b, T)` — matching the information visible to every clique vertex! -/
def invElem {k : ℕ} (a b : Fin (2 * k + 2)) (T : Finset (Fin (2 * k + 2))) : Fin (2 * k + 2) :=
  let hq : 0 < 2 * k + 2 := by omega
  let d0 : Fin (2 * k + 2) := ⟨0, hq⟩
  if a = b then
    lastOr (pmatch T (cycList hq (cnext hq a) (2 * k + 1))).1 d0
  else if pref a b then
    lastOr (pmatch T (openArc hq b a ++ openArc hq a b)).1 d0
  else
    let A := openArc hq b a
    let B := openArc hq a b
    let stA := pmatch T A
    let stB := pmatch T B
    let rA := stA.1.length + stA.2.length
    let rB := stB.1.length + stB.2.length
    if rB < rA then
      lastOr stA.1 d0
    else if rB = rA + 2 ∧ pref a (firstUnm stB d0) then
      if stA.1 ≠ [] then lastOr stA.1 d0 else penultimate stB.1 d0
    else
      lastOr stB.1 d0

lemma invElem_of_rev {k : ℕ} {a b : Fin (2 * k + 2)} (hab : a ≠ b) (hpab : ¬ pref a b)
    (T : Finset (Fin (2 * k + 2))) :
    let hq : 0 < 2 * k + 2 := by omega
    let d0 : Fin (2 * k + 2) := ⟨0, hq⟩
    let stA := pmatch T (openArc hq b a)
    let stB := pmatch T (openArc hq a b)
    invElem a b T =
      if stB.1.length + stB.2.length < stA.1.length + stA.2.length then
        lastOr stA.1 d0
      else if stB.1.length + stB.2.length = stA.1.length + stA.2.length + 2 ∧
          pref a (firstUnm stB d0) then
        if stA.1 ≠ [] then lastOr stA.1 d0 else penultimate stB.1 d0
      else
        lastOr stB.1 d0 := by
  unfold invElem
  simp [hab, hpab]

/-- Helper: `gk_erase` preserves `r = |C| + |O|` and `firstUnm`. -/
lemma gk_erase_invariants {α : Type*} [DecidableEq α] (S : Finset α) {L : List α}
    (hnd : L.Nodup) (ho : (pmatch S L).2 ≠ []) (d0 : α) :
    let x := (pmatch S L).2.getLast ho
    (pmatch (S.erase x) L).1.length + (pmatch (S.erase x) L).2.length =
      (pmatch S L).1.length + (pmatch S L).2.length ∧
    firstUnm (pmatch (S.erase x) L) d0 = firstUnm (pmatch S L) d0 := by
  intro x
  have hgk := (gk_erase S hnd ho).2
  change pmatch (S.erase x) L = ((pmatch S L).1 ++ [x], (pmatch S L).2.dropLast) at hgk
  constructor
  · rw [hgk]
    simp only [List.length_append, List.length_singleton, List.length_dropLast]
    have hpos : 1 ≤ (pmatch S L).2.length := List.length_pos_of_ne_nil ho
    omega
  · unfold firstUnm
    rw [hgk]
    dsimp only
    have hrev : [x] ++ (pmatch S L).2.dropLast.reverse = (pmatch S L).2.reverse := by
      have h1 : (pmatch S L).2.dropLast ++ [x] = (pmatch S L).2 := List.dropLast_append_getLast ho
      conv_rhs => rw [← h1]
      simp [List.reverse_append]
    rw [List.append_assoc, hrev]

/-- Helper: length of suffix `R` when `openArc a b = P ++ u :: R` equals `cdist u b - 1`. -/
lemma length_suffix_openArc {q : ℕ} (hq : 0 < q) {a b u : Fin q} {P R : List (Fin q)}
    (hsplit : openArc hq a b = P ++ u :: R) :
    R.length = cdist u b - 1 := by
  have hP_lt : P.length < (openArc hq a b).length := by rw [hsplit]; simp
  have hu_get : (openArc hq a b)[P.length]? = some u := by
    rw [hsplit, List.getElem?_append_right le_rfl]; simp
  have hlen : (openArc hq a b).length = P.length + 1 + R.length := by
    rw [hsplit]; simp; omega
  have hlen_arc : (openArc hq a b).length = cdist a b - 1 := by
    unfold openArc; exact cycList_length hq _ _
  have hu_mem : u ∈ openArc hq a b := by rw [hsplit]; simp
  obtain ⟨_, _, hsum⟩ := cdist_mem_openArc hq hu_mem
  have hau : cdist a u = P.length + 1 := by
    unfold openArc cycList at hP_lt hu_get
    simp only [List.length_map, List.length_range] at hP_lt
    rw [List.getElem?_map, List.getElem?_range hP_lt] at hu_get
    simp only [Option.map_some, Option.some.injEq] at hu_get
    subst hu_get
    have hab_lt : cdist a b < q := cdist_lt hq a b
    have hpt : (⟨((cnext hq a).val + P.length) % q, Nat.mod_lt _ hq⟩ : Fin q) =
        ⟨(a.val + (P.length + 1)) % q, Nat.mod_lt _ hq⟩ := by
      ext; unfold cnext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hpt]
    exact cdist_add_step hq a (by omega)
  omega

/-- **Main Combinatorial Witness Theorem**:
For `k ≥ 1`, `q = 2 * k + 2`, any `S : Finset (Fin q)` of cardinality `k`, and any `a, b ∉ S`
with `a ≠ g0 S` and `b ≠ g1 S`, there exists `x ∈ S` such that `invElem a b (S.erase x) = x`. -/
lemma exists_decoder_witness {k : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2)}
    {S : Finset (Fin (2 * k + 2))} (hS : S.card = k) (haS : a ∉ S) (hbS : b ∉ S)
    (h0 : a ≠ g0 S) (h1 : b ≠ g1 S) :
    ∃ x ∈ S, invElem a b (S.erase x) = x := by
  have hq : 0 < 2 * k + 2 := by omega
  set d0 : Fin (2 * k + 2) := ⟨0, hq⟩
  -- Case 0: a = b
  by_cases hab : a = b
  · subst hab
    set X := cycList hq (cnext hq a) (2 * k + 1)
    have hXnd : X.Nodup := cycList_nodup hq _ (by omega)
    have hfull : cycList hq (cnext hq a) (2 * k + 2) = X ++ [a] := cycList_split_one hq a
    have hoX : (pmatch S X).2 ≠ [] := by
      intro hnil
      have hbal := cycList_full_balance S hS (cnext hq a)
      rw [hfull, pmatch_concat] at hbal
      simp only [pstep, haS, ↓reduceIte, hnil, List.length_append, List.length_singleton,
        List.length_nil] at hbal
      cases hcX : (pmatch S X).1 with
      | nil => simp [hcX] at hbal
      | cons w ws =>
        cases ws with
        | cons _ _ => simp [hcX] at hbal
        | nil =>
          have hwa : w ≠ a := by
            intro h
            have hmem : a ∈ X := h ▸ (pmatch_mem S X).1 w (by rw [hcX]; simp) |>.1
            have hnd_full : (X ++ [a]).Nodup := hfull ▸ cycList_nodup hq _ le_rfl
            exact (List.nodup_append.mp hnd_full).2.2 a hmem a (List.mem_singleton_self a) rfl
          have hlt2 : lastTwo (pmatch S (cycList hq (cnext hq a) (2 * k + 2))).1 = {w, a} := by
            rw [hfull, pmatch_concat]
            simp only [pstep, haS, ↓reduceIte, hnil, hcX, List.singleton_append]
            exact lastTwo_pair w a
          obtain ⟨hg0, hg1⟩ := g0_g1_of_lastTwo hS (cnext hq a) hwa hlt2
          by_cases hp : pref w a
          · exact h1 (by simp [hg1, hp])
          · exact h0 (by simp [hg0, hp])
    set x := (pmatch S X).2.getLast hoX
    obtain ⟨hxS, hgk⟩ := gk_erase S hXnd hoX
    refine ⟨x, hxS, ?_⟩
    unfold invElem
    simp only [↓reduceIte]
    change lastOr (pmatch (S.erase x) X).1 d0 = x
    rw [hgk]
    exact lastOr_append_singleton _ x d0
  -- From here: a ≠ b
  set A := openArc hq b a
  set B := openArc hq a b
  have hsplit_b : cycList hq (cnext hq b) (2 * k + 2) = A ++ [a] ++ B ++ [b] :=
    cycList_split_two hq hab
  have hsplit_a : cycList hq (cnext hq a) (2 * k + 2) = B ++ [b] ++ A ++ [a] :=
    cycList_split_two hq (Ne.symm hab)
  have hnd_full_b : (A ++ [a] ++ B ++ [b]).Nodup := hsplit_b ▸ cycList_nodup hq _ le_rfl
  have hAnd : A.Nodup := by
    have := (List.nodup_append.mp hnd_full_b).1
    have := (List.nodup_append.mp this).1
    exact (List.nodup_append.mp this).1
  have hBnd : B.Nodup := by
    have := (List.nodup_append.mp hnd_full_b).1
    exact (List.nodup_append.mp this).2.1
  have hAB_disj : ∀ z ∈ A, z ∉ B := by
    intro z hzA hzB
    have h1 := (List.nodup_append.mp hnd_full_b).1
    exact (List.nodup_append.mp h1).2.2 z (List.mem_append_left _ hzA) z hzB rfl
  have hBA_disj : ∀ z ∈ B, z ∉ A := fun z hzB hzA => hAB_disj z hzA hzB
  have hAB_nd : (A ++ B).Nodup :=
    List.nodup_append.mpr ⟨hAnd, hBnd, fun x hx y hy heq => hAB_disj x hx (heq ▸ hy)⟩
  have hAB_len : (A ++ B).length = 2 * k := by
    have h1 := congrArg List.length hsplit_b
    rw [cycList_length] at h1
    simp only [List.length_append, List.length_singleton] at h1 ⊢
    omega
  have hAB_filter : ((A ++ B).filter (fun x => decide (x ∈ S))).length = k := by
    have hfull_f := cycList_full_filter_card hq (cnext hq b) S
    rw [hsplit_b, hS] at hfull_f
    simp only [List.filter_append, List.filter_cons, List.filter_nil, haS, hbS,
      decide_false, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil] at hfull_f ⊢
    omega
  -- Case 1: pref a b
  by_cases hpab : pref a b
  · have hoAB : (pmatch S (A ++ B)).2 ≠ [] := by
      intro hnil
      have hbalAB := pmatch_balance S (A ++ B)
      rw [hAB_filter, hAB_len, hnil, List.length_nil] at hbalAB
      have hcAB : (pmatch S (A ++ B)).1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      -- Deduce cA = [], oB = [], cB.length = oA.length from pmerge (pmatch S A) (pmatch S B) = ([], [])
      have hmerge : pmerge (pmatch S A) (pmatch S B) = ([], []) := by
        rw [← pmatch_append]; exact Prod.ext hcAB hnil
      rw [pmerge_eq_drop] at hmerge
      have hcA : (pmatch S A).1 = [] := by
        have h1 := congrArg Prod.fst hmerge; simp at h1; exact h1.1
      have hoB : (pmatch S B).2 = [] := by
        have h2 := congrArg Prod.snd hmerge; simp at h2; exact h2.1
      have hlen_eq : (pmatch S B).1.length = (pmatch S A).2.length := by
        have h1 := congrArg Prod.fst hmerge
        have h2 := congrArg Prod.snd hmerge
        simp at h1 h2
        omega
      -- Now evaluate pmatch S (A ++ [a] ++ B ++ [b])
      cases hoA_cases : (pmatch S A).2 with
      | nil =>
        have hcB_nil : (pmatch S B).1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hlen_eq, hoA_cases]; rfl)
        have hlt2 : lastTwo (pmatch S (cycList hq (cnext hq b) (2 * k + 2))).1 = {a, b} := by
          rw [hsplit_b, pmatch_concat, pmatch_append, pmatch_concat]
          simp [pstep, haS, hbS, hcA, hoA_cases, hcB_nil, hoB, pmerge, pcancel_nil_left,
            lastTwo_pair]
        obtain ⟨_, hg1⟩ := g0_g1_of_lastTwo hS (cnext hq b) hab hlt2
        exact h1 (by simp [hg1, hpab])
      | cons o0 os =>
        have hcB_ne : (pmatch S B).1 ≠ [] := by
          intro h; rw [h, hoA_cases] at hlen_eq; simp at hlen_eq
        set w := (pmatch S B).1.getLast hcB_ne
        have hdrop_w : (pmatch S B).1.drop os.length = [w] := by
          have h1 : (pmatch S B).1 = (pmatch S B).1.dropLast ++ [w] :=
            (List.dropLast_append_getLast hcB_ne).symm
          have h2 : (pmatch S B).1.dropLast.length = os.length := by
            rw [List.length_dropLast, hlen_eq, hoA_cases]; simp
          conv_lhs => rw [h1, ← h2]
          simp
        have hwB : w ∈ B := (pmatch_mem S B).1 w (List.getLast_mem hcB_ne) |>.1
        have hwb_ne : w ≠ b := by
          intro heq
          have hbB : b ∈ B := heq ▸ hwB
          exact (List.nodup_append.mp hnd_full_b).2.2 b
            (List.mem_append_right _ hbB) b (List.mem_singleton_self b) rfl
        have hlt2 : lastTwo (pmatch S (cycList hq (cnext hq b) (2 * k + 2))).1 = {w, b} := by
          rw [hsplit_b, pmatch_concat, pmatch_append, pmatch_concat]
          simp only [pstep, haS, hbS, ↓reduceIte, hcA, hoA_cases, pmerge_eq_drop, hoB,
            List.nil_append, hdrop_w]
          have hdrop_os : os.drop (pmatch S B).1.length = [] :=
            List.drop_eq_nil_of_le (by rw [hlen_eq, hoA_cases]; simp)
          simp [hdrop_os, lastTwo_pair]
        obtain ⟨_, hg1⟩ := g0_g1_of_lastTwo hS (cnext hq b) hwb_ne hlt2
        -- Since w ∈ openArc a b and pref a b, cdist w b < cdist a b ≤ k + 1, so pref w b!
        obtain ⟨haw_pos, _, hsum_w⟩ := cdist_mem_openArc hq hwB
        have hdab : cdist a b ≤ k + 1 := cdist_le_of_pref hpab
        have hpw : pref w b := pref_of_cdist_le_half hwb_ne (by omega)
        exact h1 (by simp [hg1, hpw])
    set x := (pmatch S (A ++ B)).2.getLast hoAB
    obtain ⟨hxS, hgk⟩ := gk_erase S hAB_nd hoAB
    refine ⟨x, hxS, ?_⟩
    unfold invElem
    simp only [hab, ↓reduceIte, hpab]
    change lastOr (pmatch (S.erase x) (A ++ B)).1 d0 = x
    rw [hgk]
    exact lastOr_append_singleton _ x d0
  -- Case 2: a ≠ b ∧ ¬ pref a b (so pref b a)
  have hpba : pref b a := not_not.mp (fun h => hpab ((pref_asymm hab).mpr h))
  -- Global balance on A and B: pA + pB = oA + oB!
  have hbal_AB : (pmatch S A).1.length + (pmatch S B).1.length =
      (pmatch S A).2.length + (pmatch S B).2.length := by
    have hA := pmatch_balance S A
    have hB := pmatch_balance S B
    have hfilt : (A.filter (fun x => decide (x ∈ S))).length +
        (B.filter (fun x => decide (x ∈ S))).length = k := by
      simpa [List.filter_append, List.length_append] using hAB_filter
    have hlen : A.length + B.length = 2 * k := by
      simpa [List.length_append] using hAB_len
    omega
  set rA := (pmatch S A).1.length + (pmatch S A).2.length
  set rB := (pmatch S B).1.length + (pmatch S B).2.length
  -- Subcase 2.1: rB < rA
  by_cases hr1 : rB < rA
  · have hoA : (pmatch S A).2 ≠ [] := by
      intro h
      dsimp only [rA, rB] at hr1
      rw [h, List.length_nil] at hbal_AB hr1
      omega
    set x := (pmatch S A).2.getLast hoA
    obtain ⟨hxS, hgk⟩ := gk_erase S hAnd hoA
    change pmatch (S.erase x) A = ((pmatch S A).1 ++ [x], (pmatch S A).2.dropLast) at hgk
    obtain ⟨hrA_eq, _⟩ := gk_erase_invariants S hAnd hoA d0
    have hxB : x ∉ B := hAB_disj x ((pmatch_mem S A).2 x (List.getLast_mem hoA) |>.1)
    have hB_eq : pmatch (S.erase x) B = pmatch S B := pmatch_erase_of_not_mem S hxB
    refine ⟨x, hxS, ?_⟩
    rw [invElem_of_rev hab hpab]
    have hlt' : (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length := by
      rw [hB_eq, hrA_eq]; exact hr1
    change (if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length then
      lastOr (pmatch (S.erase x) A).1 d0 else _) = x
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt' h), hgk]
    exact lastOr_append_singleton _ x d0
  -- Subcase 2.2: rB = rA + 2 ∧ pref a (firstUnm (pmatch S B) d0)
  by_cases hE : rB = rA + 2 ∧ pref a (firstUnm (pmatch S B) d0)
  · have hoA : (pmatch S A).2 ≠ [] := by
      intro hoA_nil
      have hcA_len : (pmatch S A).1.length = rA := by
        simp [rA, hoA_nil]
      have hoB_len : (pmatch S B).2.length = rA + 1 := by
        have hrE : (pmatch S B).1.length + (pmatch S B).2.length = rA + 2 := hE.1
        rw [hoA_nil, List.length_nil] at hbal_AB
        omega
      have hcB_len : (pmatch S B).1.length = 1 := by
        have hrE : (pmatch S B).1.length + (pmatch S B).2.length = rA + 2 := hE.1
        omega
      cases hcB : (pmatch S B).1 with
      | nil => simp [hcB] at hcB_len
      | cons v vs =>
        cases vs with
        | cons _ _ => simp [hcB] at hcB_len
        | nil =>
          have hv_first : firstUnm (pmatch S B) d0 = v := by
            unfold firstUnm; rw [hcB]; rfl
          have hpav : pref a v := hv_first ▸ hE.2
          have hvB : v ∈ B := (pmatch_mem S B).1 v (by rw [hcB]; simp) |>.1
          have hva_ne : v ≠ a := by
            intro heq
            have haB : a ∈ B := heq ▸ hvB
            have h1 := (List.nodup_append.mp hnd_full_b).1
            exact (List.nodup_append.mp h1).2.2 a
              (List.mem_append_right _ (List.mem_singleton_self a)) a haB rfl
          -- Evaluate pmatch S (B ++ [b] ++ A ++ [a])
          cases hoB : (pmatch S B).2 with
          | nil => rw [hoB] at hoB_len; simp at hoB_len
          | cons bo bos =>
            have hbos_len : bos.length = rA := by rw [hoB] at hoB_len; simp at hoB_len; omega
            have hdrop_A : (pmatch S A).1.drop bos.length = [] :=
              List.drop_eq_nil_of_le (by omega)
            have hdrop_bos : bos.drop (pmatch S A).1.length = [] :=
              List.drop_eq_nil_of_le (by omega)
            have hlt2 : lastTwo (pmatch S (cycList hq (cnext hq a) (2 * k + 2))).1 = {v, a} := by
              rw [hsplit_a, pmatch_concat, pmatch_append, pmatch_concat]
              simp only [pstep, haS, hbS, ↓reduceIte, hcB, hoB, pmerge_eq_drop, hoA_nil,
                hdrop_A, hdrop_bos, List.append_nil, List.singleton_append]
              exact lastTwo_pair v a
            obtain ⟨hg0, _⟩ := g0_g1_of_lastTwo hS (cnext hq a) hva_ne hlt2
            have hnpva : ¬ pref v a := (pref_asymm hva_ne.symm).mp hpav
            exact h0 (by simp [hg0, hnpva])
    set x := (pmatch S A).2.getLast hoA
    obtain ⟨hxS, hgk⟩ := gk_erase S hAnd hoA
    change pmatch (S.erase x) A = ((pmatch S A).1 ++ [x], (pmatch S A).2.dropLast) at hgk
    obtain ⟨hrA_eq, _⟩ := gk_erase_invariants S hAnd hoA d0
    have hxB : x ∉ B := hAB_disj x ((pmatch_mem S A).2 x (List.getLast_mem hoA) |>.1)
    have hB_eq : pmatch (S.erase x) B = pmatch S B := pmatch_erase_of_not_mem S hxB
    refine ⟨x, hxS, ?_⟩
    rw [invElem_of_rev hab hpab]
    have hlt' : ¬ ((pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length) := by
      rw [hB_eq, hrA_eq]; exact hr1
    have hE' : (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length =
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length + 2 ∧
        pref a (firstUnm (pmatch (S.erase x) B) d0) := by
      rw [hB_eq, hrA_eq]; exact hE
    change (if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
          (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length then _
        else if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length =
          (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length + 2 ∧
          pref a (firstUnm (pmatch (S.erase x) B) d0) then
          if (pmatch (S.erase x) A).1 ≠ [] then lastOr (pmatch (S.erase x) A).1 d0
          else penultimate (pmatch (S.erase x) B).1 d0
        else _) = x
    rw [ite_eq_right_iff.mpr (fun h => absurd h hlt'),
      ite_eq_left_iff.mpr (fun h => absurd hE' h), hgk]
    simp [lastOr_append_singleton]
  -- Subcase 2.3: rA < rB (with ¬ hE), OR (rA = rB ∧ oB ≠ []) -> delete from B!
  by_cases hoB : (pmatch S B).2 ≠ []
  · set x := (pmatch S B).2.getLast hoB
    obtain ⟨hxS, hgk⟩ := gk_erase S hBnd hoB
    change pmatch (S.erase x) B = ((pmatch S B).1 ++ [x], (pmatch S B).2.dropLast) at hgk
    obtain ⟨hrB_eq, hfirst_eq⟩ := gk_erase_invariants S hBnd hoB d0
    have hxA : x ∉ A := hBA_disj x ((pmatch_mem S B).2 x (List.getLast_mem hoB) |>.1)
    have hA_eq : pmatch (S.erase x) A = pmatch S A := pmatch_erase_of_not_mem S hxA
    refine ⟨x, hxS, ?_⟩
    rw [invElem_of_rev hab hpab]
    have hlt' : ¬ ((pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length) := by
      rw [hA_eq, hrB_eq]; exact hr1
    have hE' : ¬ ((pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length =
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length + 2 ∧
        pref a (firstUnm (pmatch (S.erase x) B) d0)) := by
      rw [hA_eq, hrB_eq, hfirst_eq]; exact hE
    change (if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
          (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length then _
        else if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length =
          (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length + 2 ∧
          pref a (firstUnm (pmatch (S.erase x) B) d0) then _
        else lastOr (pmatch (S.erase x) B).1 d0) = x
    rw [ite_eq_right_iff.mpr (fun h => absurd h hlt'),
      ite_eq_right_iff.mpr (fun h => absurd h hE'), hgk]
    exact lastOr_append_singleton _ x d0
  -- Subcase 2.4: ¬ rB < rA, ¬ hE, and oB = []!
  have hoB : (pmatch S B).2 = [] := not_not.mp hoB
  have hr1_le : (pmatch S A).1.length + (pmatch S A).2.length ≤
      (pmatch S B).1.length + (pmatch S B).2.length := Nat.not_lt.mp hr1
  have hreq : rA = rB := by
    dsimp only [rA, rB]
    rw [hoB, List.length_nil] at hbal_AB hr1_le ⊢
    omega
  have hcA_nil : (pmatch S A).1 = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [hoB, List.length_nil] at hbal_AB hr1_le
    omega
  have hoA_len : (pmatch S A).2.length = rA := by simp [rA, hcA_nil]
  have hcB_len : (pmatch S B).1.length = rA := by simp [rB, hoB] at hreq; omega
  -- Split B = P ++ R after the last unmatched close of B!
  obtain ⟨P, R, hBPR, hPo, hRbal, hPc, hPnil, hPlast⟩ :=
    split_after_last_close S B.length B le_rfl hoB
  -- Show R is nonempty and determine pref a (first close after BreakPair)
  have hR_and_pref : ∃ x R', R = x :: R' ∧
      pref a (((pmatch S B).1 ++ [x]).headD d0) := by
    by_cases hr0 : rA = 0
    · have hcB_nil : (pmatch S B).1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hP_nil : P = [] := hPnil hcB_nil
      have hRB : R = B := by simpa [hP_nil] using hBPR.symm
      have hdba : cdist b a ≤ k + 1 := cdist_le_of_pref hpba
      have hsum := cdist_add_symm hab
      have hB_len : 1 ≤ B.length := by
        unfold B openArc; rw [cycList_length]; omega
      cases hR : R with
      | nil => rw [hR] at hRB; rw [← hRB] at hB_len; simp at hB_len
      | cons x R' =>
        refine ⟨x, R', rfl, ?_⟩
        rw [hcB_nil, List.nil_append]
        change pref a x
        have hx_eq : x = cnext hq a := by
          have hB1 : B = cnext hq a :: cycList hq (cnext hq (cnext hq a)) (cdist a b - 2) := by
            unfold B openArc
            have h1 : cdist a b - 1 = (cdist a b - 2) + 1 := by omega
            rw [h1, cycList_succ]
          rw [← hRB, hR] at hB1
          exact (List.cons.inj hB1).1
        rw [hx_eq]
        have hxa : a ≠ cnext hq a := by
          intro h
          have h1 := cdist_add_step hq a (by omega : 1 < 2 * k + 2)
          have h2 : cnext hq a = ⟨(a.val + 1) % (2 * k + 2), Nat.mod_lt _ hq⟩ := rfl
          rw [← h2, ← h, cdist_self] at h1
          omega
        have hd1 : cdist a (cnext hq a) = 1 :=
          cdist_add_step hq a (by omega : 1 < 2 * k + 2)
        exact pref_of_cdist_le_half hxa (by omega)
    · have hcB_ne : (pmatch S B).1 ≠ [] := by
        intro h; rw [h] at hcB_len; simp at hcB_len; omega
      set ur := (pmatch S B).1.getLast hcB_ne
      obtain ⟨P0, hP0⟩ := hPlast hcB_ne
      -- Prove pref b ur by evaluating pmatch S (A ++ [a] ++ B ++ [b])!
      have hur_B : ur ∈ B := (pmatch_mem S B).1 ur (List.getLast_mem hcB_ne) |>.1
      have hurb_ne : ur ≠ b := by
        intro heq
        have hbB : b ∈ B := heq ▸ hur_B
        exact (List.nodup_append.mp hnd_full_b).2.2 b
          (List.mem_append_right _ hbB) b (List.mem_singleton_self b) rfl
      have hp_b_ur : pref b ur := by
        by_contra hnb
        have hp_ur_b : pref ur b := not_not.mp (fun h => hnb ((pref_asymm hurb_ne.symm).mpr h))
        cases hoA : (pmatch S A).2 with
        | nil => rw [hoA] at hoA_len; simp at hoA_len; omega
        | cons ao aos =>
          have haos_len : aos.length = rA - 1 := by rw [hoA] at hoA_len; simp at hoA_len; omega
          have hdrop_ur : (pmatch S B).1.drop aos.length = [ur] := by
            have h1 : (pmatch S B).1 = (pmatch S B).1.dropLast ++ [ur] :=
              (List.dropLast_append_getLast hcB_ne).symm
            have h2 : (pmatch S B).1.dropLast.length = aos.length := by
              rw [List.length_dropLast, hcB_len]; omega
            conv_lhs => rw [h1, ← h2]
            simp
          have hlt2 : lastTwo (pmatch S (cycList hq (cnext hq b) (2 * k + 2))).1 = {ur, b} := by
            rw [hsplit_b, pmatch_concat, pmatch_append, pmatch_concat]
            simp only [pstep, haS, hbS, ↓reduceIte, hcA_nil, hoA, pmerge_eq_drop, hoB,
              List.nil_append, hdrop_ur]
            have hdrop_aos : aos.drop (pmatch S B).1.length = [] :=
              List.drop_eq_nil_of_le (by rw [hcB_len]; omega)
            simp [hdrop_aos, lastTwo_pair]
          obtain ⟨_, hg1⟩ := g0_g1_of_lastTwo hS (cnext hq b) hurb_ne hlt2
          exact h1 (by simp [hg1, hp_ur_b])
      change P = P0 ++ [ur] at hP0
      have hB_ur : B = P0 ++ ur :: R := by rw [hBPR, hP0]; simp
      have hR_len : R.length = cdist ur b - 1 := length_suffix_openArc hq hB_ur
      have hdb_ur : cdist b ur ≤ k + 1 := cdist_le_of_pref hp_b_ur
      have hsum_ur := cdist_add_symm hurb_ne
      have hR_pos : 1 ≤ R.length := by omega
      cases hR : R with
      | nil => simp [hR] at hR_pos
      | cons x R' =>
        refine ⟨x, R', rfl, ?_⟩
        -- The head of (pmatch S B).1 ++ [x] is u1 = head of (pmatch S B).1!
        cases hcB : (pmatch S B).1 with
        | nil => exact absurd hcB hcB_ne
        | cons u1 us =>
          simp only [List.cons_append, List.headD_cons]
          have hu1_P : u1 ∈ P0 ++ [ur] := by
            rw [← hP0]
            exact (pmatch_mem S P).1 u1 (by rw [hPc, hcB]; simp) |>.1
          have hu1_B : u1 ∈ B := by rw [hBPR, hP0]; exact List.mem_append_left _ hu1_P
          have hu1_ne : a ≠ u1 := by
            intro heq
            have haB : a ∈ B := heq.symm ▸ hu1_B
            have h1 := (List.nodup_append.mp hnd_full_b).1
            exact (List.nodup_append.mp h1).2.2 a
              (List.mem_append_right _ (List.mem_singleton_self a)) a haB rfl
          have hle_au : cdist a u1 ≤ cdist a ur :=
            cdist_le_of_prefix_openArc hq hB_ur hu1_P
          have hadd_ur : cdist b ur = cdist b a + cdist a ur :=
            cdist_add_openArc hq hab hur_B
          have hba_pos : 0 < cdist b a := cdist_pos (Ne.symm hab)
          exact pref_of_cdist_le_half hu1_ne (by omega)
  obtain ⟨x, R', hRcons, hpref_new⟩ := hR_and_pref
  have hB_eq : B = P ++ x :: R' := by rw [hBPR, hRcons]
  have hbal_xR : pmatch S (x :: R') = ([], []) := hRcons ▸ hRbal
  obtain ⟨hxS, y, hbp⟩ := breakPair_erase S hBnd hB_eq hPo hbal_xR
  have hxA : x ∉ A := hBA_disj x (by rw [hB_eq]; simp)
  have hA_eq : pmatch (S.erase x) A = pmatch S A := pmatch_erase_of_not_mem S hxA
  refine ⟨x, hxS, ?_⟩
  rw [invElem_of_rev hab hpab]
  have hrB_new : (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length = rA + 2 := by
    rw [hbp]; simp [hcB_len]
  have hrA_new : (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length = rA := by
    rw [hA_eq]
  have hnot_lt : ¬ ((pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
      (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length) := by
    rw [hrB_new, hrA_new]; omega
  have hfirst_new : firstUnm (pmatch (S.erase x) B) d0 = ((pmatch S B).1 ++ [x]).headD d0 := by
    rw [hbp]; unfold firstUnm; cases (pmatch S B).1 <;> simp
  have hE_new : (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length =
      (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length + 2 ∧
      pref a (firstUnm (pmatch (S.erase x) B) d0) := by
    rw [hrB_new, hrA_new, hfirst_new]; exact ⟨rfl, hpref_new⟩
  change (if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length <
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length then _
      else if (pmatch (S.erase x) B).1.length + (pmatch (S.erase x) B).2.length =
        (pmatch (S.erase x) A).1.length + (pmatch (S.erase x) A).2.length + 2 ∧
        pref a (firstUnm (pmatch (S.erase x) B) d0) then
        if (pmatch (S.erase x) A).1 ≠ [] then lastOr (pmatch (S.erase x) A).1 d0
        else penultimate (pmatch (S.erase x) B).1 d0
      else _) = x
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_lt),
    ite_eq_left_iff.mpr (fun h => absurd hE_new h),
    hA_eq, hcA_nil, hbp]
  simp [penultimate_append_two]

end CyclicDecoder

/-! ## Section 5: Explicit Winning Strategy and Main Theorem -/

section MainTheorem

/-- Explicit winning strategy for `completeGraphMinusEdge n` with `q = 2 * n - 2` colors (`n ≥ 3`). -/
noncomputable def knMinusEStrategy {n : ℕ} (hn : 3 ≤ n) :
    Strategy (completeGraphMinusEdge n) (2 * n - 2) := by
  classical
  have hq_eq : 2 * n - 2 = 2 * (n - 2) + 2 := by omega
  let e : Fin (2 * n - 2) ≃ Fin (2 * (n - 2) + 2) := finCongr hq_eq
  intro v view
  if hv0 : v.val = 0 then
    let S : Finset (Fin (2 * (n - 2) + 2)) :=
      Finset.univ.image (fun u : (completeGraphMinusEdge n).neighborSet v => e (view u))
    exact e.symm (g0 S)
  else if hv1 : v.val = 1 then
    let S : Finset (Fin (2 * (n - 2) + 2)) :=
      Finset.univ.image (fun u : (completeGraphMinusEdge n).neighborSet v => e (view u))
    exact e.symm (g1 S)
  else
    have hv2 : 2 ≤ v.val := by omega
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (completeGraphMinusEdge n).neighborSet v := by
      rw [mem_neighborSet_ge_two_iff hv2]; intro h; have := congrArg Fin.val h; simp at this; omega
    have h1mem : (⟨1, by omega⟩ : Fin n) ∈ (completeGraphMinusEdge n).neighborSet v := by
      rw [mem_neighborSet_ge_two_iff hv2]; intro h; have := congrArg Fin.val h; simp at this; omega
    let a := e (view ⟨⟨0, by omega⟩, h0mem⟩)
    let b := e (view ⟨⟨1, by omega⟩, h1mem⟩)
    let T : Finset (Fin (2 * (n - 2) + 2)) :=
      (Finset.univ.filter (fun u : (completeGraphMinusEdge n).neighborSet v => 2 ≤ u.val.val)).image
        (fun u => e (view u))
    exact e.symm (invElem a b T)

/-- Lower bound: `knMinusEStrategy hn` wins on every proper `(2 * n - 2)`-coloring of `K_n - e`. -/
lemma lower_bound_winning {n : ℕ} (hn : 3 ≤ n) :
    (knMinusEStrategy hn).IsWinning := by
  classical
  intro c hprop
  have hq_eq : 2 * n - 2 = 2 * (n - 2) + 2 := by omega
  let e : Fin (2 * n - 2) ≃ Fin (2 * (n - 2) + 2) := finCongr hq_eq
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let C : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => 2 ≤ w.val)
  let S : Finset (Fin (2 * (n - 2) + 2)) := C.image (fun w => e (c w))
  -- C has cardinality n - 2
  have hC_eq : C = (Finset.univ.erase v0).erase v1 := by
    ext w
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, Fin.ext_iff, and_true]
    change 2 ≤ w.val ↔ ¬ w.val = 1 ∧ ¬ w.val = 0
    omega
  have hC_card : C.card = n - 2 := by
    rw [hC_eq]
    have hv1_mem : v1 ∈ Finset.univ.erase v0 := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    rw [Finset.card_erase_of_mem hv1_mem, Finset.card_erase_of_mem (Finset.mem_univ v0),
      Finset.card_univ, Fintype.card_fin]
    omega
  -- c is injective on C (since C is a clique!)
  have hc_inj : Set.InjOn (fun w => e (c w)) (C : Set (Fin n)) := by
    intro u hu w hw heq
    by_contra hne
    have hu2 : 2 ≤ u.val := (Finset.mem_filter.mp hu).2
    have hadj : (completeGraphMinusEdge n).Adj u w := by
      rw [adj_completeGraphMinusEdge_iff]; exact ⟨hne, by omega⟩
    exact hprop u w hadj (e.injective heq)
  have hS_card : S.card = n - 2 := by
    rw [Finset.card_image_of_injOn hc_inj, hC_card]
  let a := e (c v0)
  let b := e (c v1)
  have haS : a ∉ S := by
    intro ha
    rcases Finset.mem_image.mp ha with ⟨w, hwC, hcw⟩
    have hw2 : 2 ≤ w.val := (Finset.mem_filter.mp hwC).2
    have hadj : (completeGraphMinusEdge n).Adj v0 w := (mem_neighborSet_zero_iff hn w).mpr hw2
    exact hprop v0 w hadj (e.injective hcw).symm
  have hbS : b ∉ S := by
    intro hb
    rcases Finset.mem_image.mp hb with ⟨w, hwC, hcw⟩
    have hw2 : 2 ≤ w.val := (Finset.mem_filter.mp hwC).2
    have hadj : (completeGraphMinusEdge n).Adj v1 w := (mem_neighborSet_one_iff hn w).mpr hw2
    exact hprop v1 w hadj (e.injective hcw).symm
  -- Endpoint views equal S
  have hview0 : Finset.univ.image
      (fun u : (completeGraphMinusEdge n).neighborSet v0 => e (c u.1)) = S := by
    ext z
    simp only [S, C, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      exact ⟨u, (mem_neighborSet_zero_iff hn u).mp hu, rfl⟩
    · rintro ⟨u, hu2, rfl⟩
      exact ⟨⟨u, (mem_neighborSet_zero_iff hn u).mpr hu2⟩, rfl⟩
  have hview1 : Finset.univ.image
      (fun u : (completeGraphMinusEdge n).neighborSet v1 => e (c u.1)) = S := by
    ext z
    simp only [S, C, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      exact ⟨u, (mem_neighborSet_one_iff hn u).mp hu, rfl⟩
    · rintro ⟨u, hu2, rfl⟩
      exact ⟨⟨u, (mem_neighborSet_one_iff hn u).mpr hu2⟩, rfl⟩
  -- If vertex 0 guesses correctly, done!
  by_cases h0 : a = g0 S
  · refine ⟨v0, ?_⟩
    unfold knMinusEStrategy
    simp only [v0, ↓reduceDIte]
    change e.symm (g0 (Finset.univ.image
      (fun u : (completeGraphMinusEdge n).neighborSet v0 => e (c u.1)))) = c v0
    rw [hview0, ← h0]
    exact e.symm_apply_apply (c v0)
  -- If vertex 1 guesses correctly, done!
  by_cases h1 : b = g1 S
  · refine ⟨v1, ?_⟩
    unfold knMinusEStrategy
    simp only [v1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
    change e.symm (g1 (Finset.univ.image
      (fun u : (completeGraphMinusEdge n).neighborSet v1 => e (c u.1)))) = c v1
    rw [hview1, ← h1]
    exact e.symm_apply_apply (c v1)
  -- Otherwise both endpoints miss: apply the combinatorial decoder witness theorem!
  have hk : 1 ≤ n - 2 := by omega
  obtain ⟨x, hxS, hinv⟩ := exists_decoder_witness hk hS_card haS hbS h0 h1
  rcases Finset.mem_image.mp hxS with ⟨j, hjC, hcj⟩
  have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hjC).2
  refine ⟨j, ?_⟩
  have hview_j : (Finset.univ.filter
      (fun u : (completeGraphMinusEdge n).neighborSet j => 2 ≤ u.val.val)).image
      (fun u => e (c u.1)) = S.erase x := by
    ext z
    simp only [S, C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨u, hu⟩, hu2, rfl⟩
      have hju : j ≠ u := (mem_neighborSet_ge_two_iff hj2 u).mp hu
      refine ⟨?_, u, hu2, rfl⟩
      intro heq
      have hucj : e (c u) = e (c j) := heq.trans hcj.symm
      exact hju (hc_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩) hucj.symm)
    · rintro ⟨hzx, u, hu2, rfl⟩
      have hju : j ≠ u := by
        intro heq; subst heq; exact hzx hcj
      exact ⟨⟨u, (mem_neighborSet_ge_two_iff hj2 u).mpr hju⟩, hu2, rfl⟩
  have hj0 : ¬ (j.val = 0) := by omega
  have hj1 : ¬ (j.val = 1) := by omega
  unfold knMinusEStrategy
  simp only [hj0, hj1, ↓reduceDIte]
  change e.symm (invElem (e (c v0)) (e (c v1))
    ((Finset.univ.filter (fun u : (completeGraphMinusEdge n).neighborSet j => 2 ≤ u.val.val)).image
      (fun u => e (c u.1)))) = c j
  rw [hview_j, hinv, ← hcj]
  exact e.symm_apply_apply (c j)

/-- Answer to Problem 7.4 of arXiv:2603.04909. -/
def properHatGuessingNumber_completeGraphMinusEdge.answer : ℕ → ℕ :=
  fun n => 2 * n - 2

/-- **Resolution of Problem 7.4 of Adriaensen et al. (arXiv:2603.04909)**:
For every $n \ge 3$, the proper hat guessing number of $K_n - e$ is $2n - 2$. -/
theorem properHatGuessingNumber_completeGraphMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) =
      properHatGuessingNumber_completeGraphMinusEdge.answer n := by
  unfold properHatGuessingNumber properHatGuessingNumber_completeGraphMinusEdge.answer
  apply IsGreatest.csSup_eq
  refine ⟨⟨knMinusEStrategy hn, lower_bound_winning hn⟩, ?_⟩
  intro q hq
  exact le_of_not_gt fun hgt => upper_bound_no_winning hn (by omega) hq

/-- Explicit closed-form corollary without `.answer` indirection. -/
theorem properHatGuessingNumber_completeGraphMinusEdge_eq {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) = 2 * n - 2 :=
  properHatGuessingNumber_completeGraphMinusEdge hn

end MainTheorem

end Arxiv.«2603.04909»
