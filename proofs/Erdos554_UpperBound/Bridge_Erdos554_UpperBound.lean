import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos554.erdos_554.variants.upper_bound`

Target: `FormalConjectures/ErdosProblems/554.lean#L95-L98`
(`Erdos554.erdos_554.variants.upper_bound`, `@[category research solved, AMS 5]`).

Proof (Bondy–Erdős 1973 / Erdős–Graham 1975):
1. Any finite graph `H` with no simple path on `2n` vertices inside a vertex set `S` is
   `(2n - 2)`-degenerate on `S` (the start of a longest simple path in `S` has all neighbors in
   the remaining `≤ 2n - 2` vertices of the path), hence `∑ u ∈ S, deg_S(u) ≤ 2(2n - 2)|S|`.
2. If vertex `v ∉ S` is adjacent in color `c` to every vertex of `S`, and color `c` contains a
   simple path on `2n` vertices inside `S`, then `v` together with the path forms a monochromatic
   `cycleGraph (2 * n + 1)`.
3. By backwards induction on the number `r = k - |F|` of remaining active colors (using
   `u 0 = 1`, `u (r + 1) = (r + 1) * u r + 1 ≤ 3 * (r + 1)!`), every `k`-coloring of `K_N` with
   `N ≥ 4 * k * n * u k` contains a monochromatic `C_{2n+1}`.
4. Since `4 * k * n * u k ≤ 12 * k * n * k! = 2n · (6k) · k! ≤ 2n · (k + 2)(k + 1) · k! = 2n(k + 2)!`
   for all `k ≥ 1`, we obtain `multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2)!`.
-/

open SimpleGraph

namespace SimpleGraph
/-- Verbatim definition from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}
end SimpleGraph

namespace Erdos554

/-- A simple path on `m` vertices of `H` contained in `S`. -/
private def HasPathIn {V : Type*} (H : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ L : List V, L.length = m ∧ L.Nodup ∧ L.IsChain H.Adj ∧ ∀ x ∈ L, x ∈ S

private lemma hasPathIn_mono {V : Type*} {H : SimpleGraph V} {S T : Finset V} {m : ℕ}
    (hST : S ⊆ T) (h : HasPathIn H S m) : HasPathIn H T m := by
  rcases h with ⟨L, hlen, hnd, hch, hmem⟩
  exact ⟨L, hlen, hnd, hch, fun x hx => hST (hmem x hx)⟩

/-- If `H` has no simple path on `m` vertices in a nonempty `S` (`m ≥ 1`), then `S` contains a
vertex of degree at most `m - 2` inside `S`. -/
private lemma exists_low_deg_of_not_hasPathIn {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (hSne : S.Nonempty)
    {m : ℕ} (hm : 2 ≤ m) (hno : ¬ HasPathIn H S m) :
    ∃ u ∈ S, (S.filter (H.Adj u)).card ≤ m - 2 := by
  classical
  -- Find a simple path in S of maximum length.
  have hex_max : ∃ L : List V, 1 ≤ L.length ∧ L.Nodup ∧ L.IsChain H.Adj ∧ (∀ x ∈ L, x ∈ S) ∧
      ∀ L' : List V, L'.Nodup → L'.IsChain H.Adj → (∀ x ∈ L', x ∈ S) → L'.length ≤ L.length := by
    have hbdd : ∀ L : List V, L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.card := by
      intro L hnd hmem
      have hsub : L.toFinset ⊆ S := fun x hx => hmem x (List.mem_toFinset.mp hx)
      have hcard := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup hnd] at hcard
    let validLen : Finset ℕ := (Finset.range (S.card + 1)).filter fun len =>
      ∃ L : List V, L.length = len ∧ L.Nodup ∧ L.IsChain H.Adj ∧ ∀ x ∈ L, x ∈ S
    obtain ⟨v₀, hv₀⟩ := hSne
    have h1mem : 1 ∈ validLen := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.succ_le_succ (Finset.card_pos.mpr ⟨v₀, hv₀⟩), [v₀], rfl,
        List.nodup_singleton v₀, List.isChain_singleton v₀, ?_⟩
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hv₀
    let maxLen := validLen.max' ⟨1, h1mem⟩
    have hmax_mem : maxLen ∈ validLen := Finset.max'_mem validLen ⟨1, h1mem⟩
    have h1le : 1 ≤ maxLen := Finset.le_max' validLen 1 h1mem
    rcases (Finset.mem_filter.mp hmax_mem).2 with ⟨L, hLlen, hLnd, hLch, hLmem⟩
    refine ⟨L, by omega, hLnd, hLch, hLmem, ?_⟩
    intro L' hnd' hch' hmem'
    have hmem_v : L'.length ∈ validLen := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hbdd L' hnd' hmem'), L', rfl, hnd', hch', hmem'⟩
    have hle := Finset.le_max' validLen L'.length hmem_v
    omega
  rcases hex_max with ⟨L, hLpos, hLnd, hLch, hLmem, hLmax⟩
  cases L with
  | nil => simp at hLpos
  | cons u rest =>
    have hLlt : (u :: rest).length < m := by
      by_contra hge
      push Not at hge
      apply hno
      refine ⟨(u :: rest).take m, List.length_take_of_le hge, hLnd.take, hLch.take m, ?_⟩
      intro x hx
      exact hLmem x (List.mem_of_mem_take hx)
    refine ⟨u, hLmem u List.mem_cons_self, ?_⟩
    have hsub : S.filter (H.Adj u) ⊆ rest.toFinset := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hwu : w ≠ u := fun h => H.loopless.irrefl u (h ▸ hw'.2)
      by_contra hw_not
      have hw_not_rest : w ∉ rest := fun h => hw_not (List.mem_toFinset.mpr h)
      have hw_not_L : w ∉ u :: rest := by
        simp [hwu, hw_not_rest]
      have hnd' : (w :: u :: rest).Nodup := List.nodup_cons.mpr ⟨hw_not_L, hLnd⟩
      have hch' : (w :: u :: rest).IsChain H.Adj :=
        List.isChain_cons_cons.mpr ⟨(H.adj_comm _ _).mp hw'.2, hLch⟩
      have hmem' : ∀ x ∈ w :: u :: rest, x ∈ S := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hw'.1
        · exact hLmem x hx'
      have hle := hLmax (w :: u :: rest) hnd' hch' hmem'
      simp at hle
    have hcard := Finset.card_le_card hsub
    have hrest_le : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
    simp only [List.length_cons] at hLlt
    omega

/-- Degree-sum bound for `P_m`-free graphs: `∑ u ∈ S, deg_S(u) ≤ 2 * (m - 2) * S.card`. -/
private lemma sum_deg_le_of_not_hasPathIn {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {m : ℕ} (hm : 2 ≤ m) :
    ∀ (k : ℕ) (S : Finset V), S.card = k → ¬ HasPathIn H S m →
      ∑ u ∈ S, (S.filter (H.Adj u)).card ≤ 2 * (m - 2) * S.card := by
  intro k
  induction k with
  | zero =>
    intro S hcard _
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    simp [hSe]
  | succ k ih =>
    intro S hcard hno
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huS, hudeg⟩ := exists_low_deg_of_not_hasPathIn H S hSne hm hno
    let S' := S.erase u
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem huS, hcard]
      omega
    have hno' : ¬ HasPathIn H S' m := fun h => hno (hasPathIn_mono (Finset.erase_subset u S) h)
    have hih := ih S' hS'card hno'
    have hsum_split : ∑ v ∈ S, (S.filter (H.Adj v)).card =
        (S.filter (H.Adj u)).card + ∑ v ∈ S', (S.filter (H.Adj v)).card := by
      rw [← Finset.add_sum_erase S (fun v => (S.filter (H.Adj v)).card) huS]
    have hper_v : ∀ v ∈ S', (S.filter (H.Adj v)).card =
        (S'.filter (H.Adj v)).card + if H.Adj v u then 1 else 0 := by
      intro v _
      by_cases hvu : H.Adj v u
      · have hfilt : S.filter (H.Adj v) = insert u (S'.filter (H.Adj v)) := by
          ext w
          simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hwS, hvw⟩
            by_cases hwu : w = u
            · exact Or.inl hwu
            · exact Or.inr ⟨⟨hwu, hwS⟩, hvw⟩
          · rintro (rfl | ⟨⟨_, hwS⟩, hvw⟩)
            · exact ⟨huS, hvu⟩
            · exact ⟨hwS, hvw⟩
        have hu_not : u ∉ S'.filter (H.Adj v) := by
          simp [S']
        rw [hfilt, Finset.card_insert_of_notMem hu_not]
        simp [hvu]
      · have hfilt : S.filter (H.Adj v) = S'.filter (H.Adj v) := by
          ext w
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hwS, hvw⟩
            refine ⟨⟨?_, hwS⟩, hvw⟩
            rintro rfl
            exact hvu hvw
          · rintro ⟨⟨_, hwS⟩, hvw⟩
            exact ⟨hwS, hvw⟩
        rw [hfilt]
        simp [hvu]
    have hsum_ind : ∑ v ∈ S', (if H.Adj v u then (1 : ℕ) else 0) = (S.filter (H.Adj u)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hvS⟩, hvu⟩
        exact ⟨hvS, (H.adj_comm _ _).mp hvu⟩
      · rintro ⟨hvS, huv⟩
        exact ⟨⟨fun h => H.loopless.irrefl u (h ▸ huv), hvS⟩, (H.adj_comm _ _).mp huv⟩
    rw [hsum_split, Finset.sum_congr rfl hper_v, Finset.sum_add_distrib, hsum_ind]
    rw [hS'card] at hih
    rw [hcard]
    have hmul : 2 * (m - 2) * (k + 1) = 2 * (m - 2) * k + 2 * (m - 2) := by ring
    omega

/-- A vertex `v ∉ S` adjacent to all of `S`, together with a `2n`-vertex simple path in `S`,
produces an embedding of `cycleGraph (2 * n + 1)`. -/
private lemma cycleGraph_isContained_of_star_path {V : Type*}
    (H : SimpleGraph V) (S : Finset V) (v : V) (hvS : v ∉ S)
    (hadj_all : ∀ w ∈ S, H.Adj v w) {n : ℕ} (hn : 1 ≤ n) (hpath : HasPathIn H S (2 * n)) :
    (cycleGraph (2 * n + 1)).IsContained H := by
  rcases hpath with ⟨L, hLlen, hLnd, hLch, hLmem⟩
  let φ : Fin (2 * n + 1) → V := fun i =>
    match h : i.1 with
    | 0 => v
    | j + 1 => L[j]'(by have := i.2; omega)
  have hφ_zero : ∀ i : Fin (2 * n + 1), i.1 = 0 → φ i = v := by
    intro i hi; dsimp [φ]; split <;> [rfl; omega]
  have hφ_succ : ∀ (i : Fin (2 * n + 1)) (j : ℕ) (hij : i.1 = j + 1),
      φ i = L[j]'(by have := i.2; omega) := by
    intro i j hij
    dsimp [φ]
    split
    · omega
    · congr 1; omega
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    cases hi : i.1 with
    | zero =>
      cases hj : j.1 with
      | zero => ext; omega
      | succ b =>
        rw [hφ_zero i hi, hφ_succ j b hj] at hij
        exact absurd (hij ▸ hLmem _ (List.getElem_mem _)) hvS
    | succ a =>
      cases hj : j.1 with
      | zero =>
        rw [hφ_succ i a hi, hφ_zero j hj] at hij
        exact absurd (hij.symm ▸ hLmem _ (List.getElem_mem _)) hvS
      | succ b =>
        rw [hφ_succ i a hi, hφ_succ j b hj] at hij
        have hab : a = b := (List.Nodup.getElem_inj_iff hLnd).mp hij
        ext; omega
  have hchain_adj : ∀ idx (h1 : idx + 1 < L.length), H.Adj L[idx] L[idx + 1] := by
    intro idx h1
    exact List.isChain_iff_getElem.mp hLch idx h1
  have hstep : ∀ a : Fin (2 * n + 1), H.Adj (φ a) (φ (a + 1)) := by
    intro a
    cases ha : a.1 with
    | zero =>
      have ha_ne_last : a ≠ Fin.last (2 * n) := by
        intro h
        have hval := congrArg Fin.val h
        simp [Fin.last] at hval
        omega
      have ha1 : (a + 1).1 = 1 := by
        rw [Fin.val_add_one]
        simp [ha_ne_last, ha]
      rw [hφ_zero a ha, hφ_succ (a + 1) 0 ha1]
      exact hadj_all _ (hLmem _ (List.getElem_mem _))
    | succ j =>
      by_cases hjlast : j + 1 = 2 * n
      · have ha_eq_last : a = Fin.last (2 * n) := by
          ext; simp [Fin.last, ha, hjlast]
        have ha1 : (a + 1).1 = 0 := by
          rw [Fin.val_add_one]
          simp [ha_eq_last]
        rw [hφ_succ a j ha, hφ_zero (a + 1) ha1]
        exact (H.adj_comm _ _).mp (hadj_all _ (hLmem _ (List.getElem_mem _)))
      · have ha_ne_last : a ≠ Fin.last (2 * n) := by
          intro h
          have hval := congrArg Fin.val h
          simp [Fin.last] at hval
          omega
        have ha1 : (a + 1).1 = (j + 1) + 1 := by
          rw [Fin.val_add_one]
          simp [ha_ne_last, ha]
        rw [hφ_succ a j ha, hφ_succ (a + 1) (j + 1) ha1]
        exact hchain_adj j (by have := a.2; omega)
  have hmap : ∀ {a b : Fin (2 * n + 1)}, (cycleGraph (2 * n + 1)).Adj a b → H.Adj (φ a) (φ b) := by
    intro a b hab
    have hcycle : a - b = 1 ∨ b - a = 1 := by
      cases n with
      | zero => omega
      | succ m =>
        exact (SimpleGraph.cycleGraph_adj (n := 2 * m + 1) (u := a) (v := b)).mp hab
    rcases hcycle with h1 | h2
    · have ha : a = b + 1 := by
        calc a = a - b + b := (sub_add_cancel a b).symm
          _ = 1 + b := by rw [h1]
          _ = b + 1 := add_comm 1 b
      rw [ha]
      exact (H.adj_comm _ _).mp (hstep b)
    · have hb : b = a + 1 := by
        calc b = b - a + a := (sub_add_cancel b a).symm
          _ = 1 + a := by rw [h2]
          _ = a + 1 := add_comm 1 a
      rw [hb]
      exact hstep a
  exact ⟨⟨⟨φ, hmap⟩, hφ_inj⟩⟩

/-- Auxiliary sequence `u 0 = 1`, `u (r + 1) = (r + 1) * u r + 1`. -/
private def uSeq : ℕ → ℕ
  | 0 => 1
  | r + 1 => (r + 1) * uSeq r + 1

private lemma uSeq_le_three_mul_factorial : ∀ r : ℕ, 1 ≤ r → uSeq r + 1 ≤ 3 * r.factorial := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
    · decide
    · have hih := ih hrpos
      simp only [uSeq, Nat.factorial_succ]
      have hmul : (r + 1) * (uSeq r + 1) ≤ (r + 1) * (3 * r.factorial) :=
        Nat.mul_le_mul_left (r + 1) hih
      nlinarith

/-- Core backwards induction: if `F` is a set of forbidden colors that each avoid `P_{2n}` on `S`,
and `|S| ≥ 4 * k * n * uSeq (k - |F|)`, then some color contains `C_{2n+1}`. -/
private lemma exists_cycle_of_card_ge {N k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (C : TopEdgeLabeling (Fin N) (Fin k)) :
    ∀ (r : ℕ) (F : Finset (Fin k)) (S : Finset (Fin N)),
      F.card + r = k →
      (∀ c ∈ F, ¬ HasPathIn (C.labelGraph c) S (2 * n)) →
      4 * k * n * uSeq r ≤ S.card →
      ∃ c : Fin k, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph c) := by
  classical
  intro r
  induction r with
  | zero =>
    intro F S hFk hno hScard
    have hFuniv : F = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hFk
    -- Total degree sum over all colors in S equals S.card * (S.card - 1).
    have hdeg_total : ∀ u ∈ S,
        ∑ c : Fin k, (S.filter ((C.labelGraph c).Adj u)).card = S.card - 1 := by
      intro u hu
      have hpart : (Finset.univ : Finset (Fin k)).biUnion
          (fun c => S.filter ((C.labelGraph c).Adj u)) = S.erase u := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_erase, EdgeLabeling.labelGraph_adj, top_adj]
        constructor
        · rintro ⟨c, hwS, huw, _⟩
          exact ⟨Ne.symm huw, hwS⟩
        · rintro ⟨hwu, hwS⟩
          refine ⟨C ⟨s(u, w), by simp [Ne.symm hwu]⟩, hwS, Ne.symm hwu, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
          (fun c => S.filter ((C.labelGraph c).Adj u)) := by
        intro c₁ _ c₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        rw [EdgeLabeling.labelGraph_adj] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [← Finset.card_biUnion hdisj, hpart, Finset.card_erase_of_mem hu]
    have hsum_eq : ∑ c ∈ F, ∑ u ∈ S, (S.filter ((C.labelGraph c).Adj u)).card =
        S.card * (S.card - 1) := by
      rw [hFuniv, Finset.sum_comm]
      calc ∑ u ∈ S, ∑ c : Fin k, (S.filter ((C.labelGraph c).Adj u)).card
          = ∑ _u ∈ S, (S.card - 1) := Finset.sum_congr rfl hdeg_total
        _ = S.card * (S.card - 1) := by simp
    have hFc : F.card = k := by omega
    have hsum_ub : ∑ c ∈ F, ∑ u ∈ S, (S.filter ((C.labelGraph c).Adj u)).card ≤
        k * (2 * (2 * n - 2) * S.card) := by
      calc ∑ c ∈ F, ∑ u ∈ S, (S.filter ((C.labelGraph c).Adj u)).card
          ≤ ∑ _c ∈ F, (2 * (2 * n - 2) * S.card) :=
            Finset.sum_le_sum fun c hc =>
              sum_deg_le_of_not_hasPathIn (C.labelGraph c) (by omega) S.card S rfl (hno c hc)
        _ = F.card * (2 * (2 * n - 2) * S.card) := by simp
        _ = k * (2 * (2 * n - 2) * S.card) := by rw [hFc]
    rw [hsum_eq] at hsum_ub
    have hSpos : 0 < S.card := by
      have : 4 * k * n * uSeq 0 ≥ 4 := by simp [uSeq]; nlinarith
      omega
    have hle : S.card - 1 ≤ k * (2 * (2 * n - 2)) := by
      have h1 : S.card * (S.card - 1) ≤ S.card * (k * (2 * (2 * n - 2))) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hsum_ub
      exact Nat.le_of_mul_le_mul_left h1 hSpos
    simp only [uSeq, mul_one] at hScard
    exfalso
    have h2 : k * (2 * (2 * n - 2)) + 4 * k = 4 * k * n := by
      have : 2 * (2 * n - 2) + 4 = 4 * n := by omega
      calc k * (2 * (2 * n - 2)) + 4 * k = k * (2 * (2 * n - 2) + 4) := by ring
        _ = k * (4 * n) := by rw [this]
        _ = 4 * k * n := by ring
    omega
  | succ r ih =>
    intro F S hFk hno hScard
    have hSpos : 0 < S.card := by
      have hu : 1 ≤ uSeq (r + 1) := by simp [uSeq]
      have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
      have : 4 ≤ 4 * (k * n) * uSeq (r + 1) := by nlinarith
      have : 4 * k * n * uSeq (r + 1) = 4 * (k * n) * uSeq (r + 1) := by ring
      omega
    have hSne : S.Nonempty := Finset.card_pos.mp hSpos
    -- Average-degree pigeonhole: pick v ∈ S with low degree in colors F.
    have hsum_F : ∑ u ∈ S, ∑ c ∈ F, (S.filter ((C.labelGraph c).Adj u)).card ≤
        S.card * (F.card * (2 * (2 * n - 2))) := by
      rw [Finset.sum_comm]
      calc ∑ c ∈ F, ∑ u ∈ S, (S.filter ((C.labelGraph c).Adj u)).card
          ≤ ∑ _c ∈ F, (2 * (2 * n - 2) * S.card) :=
            Finset.sum_le_sum fun c hc =>
              sum_deg_le_of_not_hasPathIn (C.labelGraph c) (by omega) S.card S rfl (hno c hc)
        _ = F.card * (2 * (2 * n - 2) * S.card) := by simp
        _ = S.card * (F.card * (2 * (2 * n - 2))) := by ring
    have hex_v : ∃ v ∈ S, ∑ c ∈ F, (S.filter ((C.labelGraph c).Adj v)).card ≤
        F.card * (2 * (2 * n - 2)) := by
      by_contra hall
      push Not at hall
      have hgt : S.card * (F.card * (2 * (2 * n - 2)) + 1) ≤
          ∑ u ∈ S, ∑ c ∈ F, (S.filter ((C.labelGraph c).Adj u)).card := by
        calc S.card * (F.card * (2 * (2 * n - 2)) + 1)
            = ∑ _u ∈ S, (F.card * (2 * (2 * n - 2)) + 1) := by simp
          _ ≤ ∑ u ∈ S, ∑ c ∈ F, (S.filter ((C.labelGraph c).Adj u)).card :=
            Finset.sum_le_sum fun u hu => hall u hu
      nlinarith
    obtain ⟨v, hvS, hvdeg⟩ := hex_v
    -- Partition remaining edges from v across colors in `Finset.univ \ F`.
    let Gcol := (Finset.univ : Finset (Fin k)) \ F
    have hGcard : Gcol.card = r + 1 := by
      have hsub : F ⊆ Finset.univ := Finset.subset_univ F
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      omega
    have hdeg_total_v : ∑ c : Fin k, (S.filter ((C.labelGraph c).Adj v)).card = S.card - 1 := by
      have hpart : (Finset.univ : Finset (Fin k)).biUnion
          (fun c => S.filter ((C.labelGraph c).Adj v)) = S.erase v := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_erase, EdgeLabeling.labelGraph_adj, top_adj]
        constructor
        · rintro ⟨c, hwS, hvw, _⟩
          exact ⟨Ne.symm hvw, hwS⟩
        · rintro ⟨hwv, hwS⟩
          refine ⟨C ⟨s(v, w), by simp [Ne.symm hwv]⟩, hwS, Ne.symm hwv, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
          (fun c => S.filter ((C.labelGraph c).Adj v)) := by
        intro c₁ _ c₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        rw [EdgeLabeling.labelGraph_adj] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [← Finset.card_biUnion hdisj, hpart, Finset.card_erase_of_mem hvS]
    have hsplit_col : ∑ c ∈ Gcol, (S.filter ((C.labelGraph c).Adj v)).card +
        ∑ c ∈ F, (S.filter ((C.labelGraph c).Adj v)).card = S.card - 1 := by
      rw [← Finset.sum_union disjoint_sdiff_self_left]
      have hunion : Gcol ∪ F = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ F)
      rw [hunion]
      exact hdeg_total_v
    have hGsum_ge : (r + 1) * (4 * k * n * uSeq r) ≤
        ∑ c ∈ Gcol, (S.filter ((C.labelGraph c).Adj v)).card := by
      have hFbound : F.card * (2 * (2 * n - 2)) + 1 ≤ 4 * k * n := by
        have hFlt : F.card + 1 ≤ k := by omega
        have h2n : 2 * (2 * n - 2) ≤ 4 * n := by omega
        have h1 : F.card * (2 * (2 * n - 2)) ≤ F.card * (4 * n) :=
          Nat.mul_le_mul_left F.card h2n
        have h2 : (F.card + 1) * (4 * n) ≤ k * (4 * n) :=
          Nat.mul_le_mul_right (4 * n) hFlt
        nlinarith
      have hScard' : (r + 1) * (4 * k * n * uSeq r) + 4 * k * n ≤ S.card := by
        have hrew : 4 * k * n * uSeq (r + 1) = (r + 1) * (4 * k * n * uSeq r) + 4 * k * n := by
          simp only [uSeq]; ring
        omega
      omega
    -- By pigeonhole, some color c₀ ∈ Gcol has neighborhood S' of size ≥ 4 * k * n * uSeq r.
    have hex_c0 : ∃ c₀ ∈ Gcol, 4 * k * n * uSeq r ≤
        (S.filter ((C.labelGraph c₀).Adj v)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ c ∈ Gcol, (S.filter ((C.labelGraph c).Adj v)).card <
          (r + 1) * (4 * k * n * uSeq r) := by
        have hGne : Gcol.Nonempty := Finset.card_pos.mp (by omega)
        calc ∑ c ∈ Gcol, (S.filter ((C.labelGraph c).Adj v)).card
            < ∑ _c ∈ Gcol, (4 * k * n * uSeq r) :=
              Finset.sum_lt_sum_of_nonempty hGne fun c hc => hall c hc
          _ = Gcol.card * (4 * k * n * uSeq r) := by simp
          _ = (r + 1) * (4 * k * n * uSeq r) := by rw [hGcard]
      omega
    obtain ⟨c₀, hc₀G, hS'card⟩ := hex_c0
    have hc₀_notF : c₀ ∉ F := (Finset.mem_sdiff.mp hc₀G).2
    let S' := S.filter ((C.labelGraph c₀).Adj v)
    by_cases hpath : HasPathIn (C.labelGraph c₀) S' (2 * n)
    · refine ⟨c₀, cycleGraph_isContained_of_star_path (C.labelGraph c₀) S' v ?_ ?_ hn hpath⟩
      · simp only [S', Finset.mem_filter, not_and]
        intro _ h
        exact (C.labelGraph c₀).loopless.irrefl v h
      · intro w hw
        exact (Finset.mem_filter.mp hw).2
    · apply ih (insert c₀ F) S'
      · rw [Finset.card_insert_of_notMem hc₀_notF]; omega
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcF
        · exact hpath
        · exact fun h => hno c hcF (hasPathIn_mono (Finset.filter_subset _ S) h)
      · exact hS'card

/--
Erdős and Graham [ErGr75] (see also [BoEr73]) proved the upper bound
$$R_k(C_{2n+1})\leq 2n(k+2)!$$
for all $n, k \geq 1$.
-/
theorem erdos_554.variants.upper_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2).factorial := by
  intro n hn k hk
  refine Nat.sInf_le ?_
  intro C
  have hu : uSeq k ≤ 3 * k.factorial := by
    have := uSeq_le_three_mul_factorial k hk
    omega
  have h6k : 6 * k ≤ (k + 2) * (k + 1) := by
    have : (k : ℤ) ^ 2 - 3 * k + 2 ≥ 0 := by
      have hfac : (k : ℤ) ^ 2 - 3 * k + 2 = ((k : ℤ) - 1) * ((k : ℤ) - 2) := by ring
      rw [hfac]
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num
      · have h1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
        have h2 : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
        exact mul_nonneg h1 h2
    zify
    linarith
  have hNge : 4 * k * n * uSeq k ≤ (Finset.univ : Finset (Fin (2 * n * (k + 2).factorial))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hfac : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfac]
    calc 4 * k * n * uSeq k ≤ 4 * k * n * (3 * k.factorial) := Nat.mul_le_mul_left _ hu
      _ = 2 * n * (6 * k) * k.factorial := by ring
      _ ≤ 2 * n * ((k + 2) * (k + 1)) * k.factorial := by
        gcongr
      _ = 2 * n * ((k + 2) * (k + 1) * k.factorial) := by ring
  exact exists_cycle_of_card_ge hn hk C k ∅ Finset.univ (by simp) (by simp) hNge

end Erdos554

#print axioms Erdos554.erdos_554.variants.upper_bound
