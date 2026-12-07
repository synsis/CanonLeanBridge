import Mathlib

/-!
# Standalone Lean 4 Proofs of All Three Unlinked `Erdos1034` Theorems (`lower_bound`, `upper_bound`, `k4_free`)

Target file: `FormalConjectures/ErdosProblems/1034.lean`
Targets (all 3 unlinked `research solved` `sorry` theorems in `1034.lean`, live 0 open PRs; completes 4/4 of file):
1. `Erdos1034.erdos_1034.variants.upper_bound` (`#L86-L91`):
   Ma–Tang (2025, Theorem 2.1): partition `Fin n = B ∪ S` (`|B| = ⌊(1 - 1/√10) n⌋`), complete
   bipartite between `B` and `S`, disjoint cliques of size `s = ⌈(c₁ + δ) n⌉` inside `B`, giving
   `e(G) > n^2 / 4` and `|Y| ≤ |S| + s ≤ (2 - √(5/2) + ε) n`.
2. `Erdos1034.erdos_1034.variants.k4_free` (`#L101-L106`):
   Symmetric regular circulant butterfly blow-up (`A` + four equal wings `B, C, D, E` of size `q k`,
   complete between `A` and `B ∪ C ∪ D ∪ E`, circulant density `p/q` on `B–C` and `D–E`), which is
   `K_4`-free, has `e(G) > n^2 / 4`, and satisfies `|Y| ≤ |A| + 2 p k ≤ (2√3 - 3 + ε) n`.
3. `Erdos1034.erdos_1034.variants.lower_bound` (`#L72-L77`):
   Edwards (1977) / Khadžiivanov–Nikiforov (1979) $n/6$ book theorem via neighborhood bipartition
   double-counting + Cauchy–Schwarz + monochromatic-edge pigeonhole, giving $|Y| > n/6$.
-/

open Filter SimpleGraph
open scoped Classical

namespace Erdos1034

/-- Verbatim definition from `FormalConjectures/ErdosProblems/1034.lean`. -/
def JoinedToTwo {V : Type*} (G : SimpleGraph V) (T Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v

/-! ### Shared helpers: `edgeSet.ncard = edgeFinset.card` and circulant counting -/

private lemma edgeSet_ncard_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]

private lemma card_filter_Ico {n a b : ℕ} (_hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun v : Fin n => a ≤ v.1 ∧ v.1 < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun v : Fin n => a ≤ v.1 ∧ v.1 < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ hEq
      exact Fin.ext hEq
    · intro x hx
      have hx' := Finset.mem_Ico.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hx'.2 hbn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-! ### Part 1: Ma–Tang (2025) `erdos_1034.variants.upper_bound` (`2 - √(5/2)`) -/

private def mtGraph (n b s : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 < b ∧ b ≤ v.1) ∨ (b ≤ u.1 ∧ v.1 < b) ∨
    (u.1 < b ∧ v.1 < b ∧ u ≠ v ∧ u.1 / s = v.1 / s)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, h4.symm⟩)⟩
  loopless := ⟨fun u hu => by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3, _⟩
    · omega
    · omega
    · exact h3 rfl⟩

private lemma mtGraph_card_B {n b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun v : Fin n => v.1 < b)).card = b := by
  have heq : Finset.univ.filter (fun v : Fin n => v.1 < b) =
      Finset.univ.filter (fun v : Fin n => 0 ≤ v.1 ∧ v.1 < b) := by
    ext v; simp
  rw [heq, card_filter_Ico (Nat.zero_le b) hb]
  omega

private lemma mtGraph_card_S {n b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun v : Fin n => b ≤ v.1)).card = n - b := by
  have heq : Finset.univ.filter (fun v : Fin n => b ≤ v.1) =
      Finset.univ.filter (fun v : Fin n => b ≤ v.1 ∧ v.1 < n) := by
    ext v; simp
  rw [heq, card_filter_Ico hb le_rfl]

private lemma mtGraph_block_card_le {n s : ℕ} (hs : 0 < s) (k : ℕ) :
    (Finset.univ.filter (fun v : Fin n => v.1 / s = k)).card ≤ s := by
  have hmaps : Set.MapsTo (fun v : Fin n => v.1 % s)
      ((Finset.univ.filter (fun v : Fin n => v.1 / s = k) : Finset (Fin n)) : Set (Fin n))
      ((Finset.range s : Finset ℕ) : Set ℕ) := by
    intro v _
    exact Finset.mem_range.mpr (Nat.mod_lt v.1 hs)
  have hinj : Set.InjOn (fun v : Fin n => v.1 % s)
      ((Finset.univ.filter (fun v : Fin n => v.1 / s = k) : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hmod
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    dsimp only at hmod
    have h1 := Nat.div_add_mod u.1 s
    have h2 := Nat.div_add_mod v.1 s
    rw [hu'] at h1; rw [hv'] at h2
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn (fun v : Fin n => v.1 % s) hmaps hinj
  simpa [Finset.card_range] using hle

private lemma mtGraph_block_card_eq {n b s : ℕ} (hb : b ≤ n) (hs : 0 < s) (k : ℕ) :
    (Finset.univ.filter (fun v : Fin n => v.1 < b ∧ v.1 / s = k)).card =
      if k < b / s then s else if k = b / s then b % s else 0 := by
  have hdiv_iff : ∀ x : ℕ, x / s = k ↔ k * s ≤ x ∧ x < k * s + s := by
    intro x
    constructor
    · intro h
      have h1 := Nat.div_add_mod x s
      have h2 := Nat.mod_lt x hs
      rw [h] at h1
      have : s * k = k * s := Nat.mul_comm s k
      omega
    · intro ⟨h1, h2⟩
      have hle : k ≤ x / s := (Nat.le_div_iff_mul_le hs).mpr h1
      have hlt : x / s < k + 1 := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
      omega
  have hb_eq : b = (b / s) * s + b % s := by
    have := Nat.div_add_mod b s
    rw [Nat.mul_comm] at this
    exact this.symm
  have hb_mod : b % s < s := Nat.mod_lt b hs
  split_ifs with hlt heq
  · have hks_le : k * s + s ≤ b := by
      have : (k + 1) * s ≤ (b / s) * s := Nat.mul_le_mul_right s hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hfilt : Finset.univ.filter (fun v : Fin n => v.1 < b ∧ v.1 / s = k) =
        Finset.univ.filter (fun v : Fin n => k * s ≤ v.1 ∧ v.1 < k * s + s) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiv_iff]; omega
    rw [hfilt, card_filter_Ico (by omega) (by omega)]
    omega
  · subst heq
    have hfilt : Finset.univ.filter (fun v : Fin n => v.1 < b ∧ v.1 / s = b / s) =
        Finset.univ.filter (fun v : Fin n => (b / s) * s ≤ v.1 ∧ v.1 < b) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiv_iff]; omega
    rw [hfilt, card_filter_Ico (by omega) hb]
    omega
  · have hgt : b / s + 1 ≤ k := by omega
    have hks_ge : b ≤ k * s := by
      have : (b / s + 1) * s ≤ k * s := Nat.mul_le_mul_right s hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hfilt : Finset.univ.filter (fun v : Fin n => v.1 < b ∧ v.1 / s = k) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, hdiv_iff]; omega
    rw [hfilt, Finset.card_empty]

private lemma mtGraph_sum_degrees {n b s : ℕ} (hb : b ≤ n) (hs : 0 < s) :
    ∑ v : Fin n, (mtGraph n b s).degree v =
      2 * b * (n - b) + (b / s) * s * (s - 1) + (b % s) * (b % s - 1) := by
  let B := Finset.univ.filter (fun v : Fin n => v.1 < b)
  let S := Finset.univ.filter (fun v : Fin n => b ≤ v.1)
  have hBS_disj : Disjoint B S := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hBS_union : B ∪ S = Finset.univ := by
    ext v; simp only [B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hdeg_S : ∀ v ∈ S, (mtGraph n b s).degree v = b := by
    intro v hv
    have hv' : b ≤ v.1 := (Finset.mem_filter.mp hv).2
    rw [SimpleGraph.degree]
    have hnb : (mtGraph n b s).neighborFinset v = B := by
      ext u
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mtGraph, B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hnb, mtGraph_card_B hb]
  have hdeg_B : ∀ v ∈ B, (mtGraph n b s).degree v =
      (n - b) + ((Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = v.1 / s)).card - 1) := by
    intro v hv
    have hv' : v.1 < b := (Finset.mem_filter.mp hv).2
    rw [SimpleGraph.degree]
    let K := (Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = v.1 / s)).erase v
    have hnb : (mtGraph n b s).neighborFinset v = S ∪ K := by
      ext u
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mtGraph, S, K, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2, h3, h4⟩)
        · exact Or.inl h2
        · omega
        · exact Or.inr ⟨h3.symm, h2, h4.symm⟩
      · rintro (h2 | ⟨h3, h2, h4⟩)
        · exact Or.inl ⟨hv', h2⟩
        · exact Or.inr (Or.inr ⟨hv', h2, h3.symm, h4.symm⟩)
    have hdisj : Disjoint S K := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2.1
      omega
    have hvK : v ∈ Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = v.1 / s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv', rfl⟩
    rw [hnb, Finset.card_union_of_disjoint hdisj, mtGraph_card_S hb,
      Finset.card_erase_of_mem hvK]
  rw [← hBS_union, Finset.sum_union hBS_disj]
  have hsum_S : ∑ v ∈ S, (mtGraph n b s).degree v = (n - b) * b := by
    rw [Finset.sum_congr rfl hdeg_S, Finset.sum_const, smul_eq_mul, mtGraph_card_S hb]
  have hsum_B : ∑ v ∈ B, (mtGraph n b s).degree v =
      b * (n - b) + (b / s) * s * (s - 1) + (b % s) * (b % s - 1) := by
    rw [Finset.sum_congr rfl hdeg_B, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mtGraph_card_B hb]
    have hfib : ∑ v ∈ B,
        ((Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = v.1 / s)).card - 1) =
        (b / s) * s * (s - 1) + (b % s) * (b % s - 1) := by
      have hmaps : ∀ v ∈ B, v.1 / s ∈ Finset.range (b / s + 1) := by
        intro v hv
        have hv' : v.1 < b := (Finset.mem_filter.mp hv).2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hv')))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hper_k : ∀ k ∈ Finset.range (b / s + 1),
          ∑ v ∈ B.filter (fun v => v.1 / s = k),
            ((Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = v.1 / s)).card - 1) =
          if k < b / s then s * (s - 1) else (b % s) * (b % s - 1) := by
        intro k hk
        have hklt : k < b / s + 1 := Finset.mem_range.mp hk
        have hBk_eq : B.filter (fun v => v.1 / s = k) =
            Finset.univ.filter (fun v : Fin n => v.1 < b ∧ v.1 / s = k) := by
          ext v; simp [B]
        rw [hBk_eq]
        have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin n => v.1 < b ∧ v.1 / s = k),
            ((Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = v.1 / s)).card - 1) =
            ((Finset.univ.filter (fun u : Fin n => u.1 < b ∧ u.1 / s = k)).card - 1) := by
          intro v hv
          rw [(Finset.mem_filter.mp hv).2.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
          mtGraph_block_card_eq hb hs k]
        split_ifs with h1 h2
        · rfl
        · rfl
        · omega
      rw [Finset.sum_congr rfl hper_k, Finset.sum_range_succ]
      have hfirst : ∑ k ∈ Finset.range (b / s),
          (if k < b / s then s * (s - 1) else (b % s) * (b % s - 1)) = (b / s) * (s * (s - 1)) := by
        have hcongr : ∀ k ∈ Finset.range (b / s),
            (if k < b / s then s * (s - 1) else (b % s) * (b % s - 1)) = s * (s - 1) := by
          intro k hk; simp [Finset.mem_range.mp hk]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hfirst]
      simp [mul_assoc]
    rw [hfib]
    ring
  rw [hsum_S, hsum_B]
  ring

private lemma mtGraph_joinedToTwo_card_le {n b s : ℕ} (hb : b ≤ n) (hs : 0 < s)
    {T Y : Finset (Fin n)} (hT : (mtGraph n b s).IsNClique 3 T)
    (hY : JoinedToTwo (mtGraph n b s) T Y) :
    Y.card ≤ (n - b) + s := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have hadj_uv := hT.1 (by simp) (by simp) huv
  have hadj_uw := hT.1 (by simp) (by simp) huw
  have hadj_vw := hT.1 (by simp) (by simp) hvw
  -- Find the unique block k₀ containing all vertices of T ∩ B.
  have hex_k : ∃ k₀ : ℕ, ∀ x ∈ ({u, v, w} : Finset (Fin n)), x.1 < b → x.1 / s = k₀ := by
    by_cases huB : u.1 < b
    · refine ⟨u.1 / s, fun x hx hxB => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · rcases hadj_uv with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, heq⟩ <;> [omega; omega; exact heq.symm]
      · rcases hadj_uw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, heq⟩ <;> [omega; omega; exact heq.symm]
    · -- u ∈ S, so v and w must both lie in B and be in the same block!
      have hvB : v.1 < b := by
        rcases hadj_uv with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h; omega]
      have hwB : w.1 < b := by
        rcases hadj_uw with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h; omega]
      have hvw_eq : v.1 / s = w.1 / s := by
        rcases hadj_vw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, heq⟩ <;> [omega; omega; exact heq]
      refine ⟨v.1 / s, fun x hx hxB => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · omega
      · rfl
      · exact hvw_eq.symm
  obtain ⟨k₀, hk₀⟩ := hex_k
  -- Every y ∈ Y lies either in S (`b ≤ y.1`) or in block `k₀` (`y.1 / s = k₀`).
  have hsub : Y ⊆ Finset.univ.filter (fun y : Fin n => b ≤ y.1) ∪
      Finset.univ.filter (fun y : Fin n => y.1 / s = k₀) := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hyS : b ≤ y.1
    · exact Or.inl ⟨Finset.mem_univ y, hyS⟩
    · right
      refine ⟨Finset.mem_univ y, ?_⟩
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hadj₁, hadj₂⟩ := hY y hy
      by_cases hx₁B : x₁.1 < b
      · have hdiv : y.1 / s = x₁.1 / s := by
          rcases hadj₁ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, heq⟩ <;> [omega; omega; exact heq]
        exact hdiv.trans (hk₀ x₁ hx₁ hx₁B)
      · -- x₁ ∈ S, so x₂ must lie in B (since S is independent and T is a clique!).
        have hx₂B : x₂.1 < b := by
          have hadj₁₂ := hT.1 hx₁ hx₂ hne
          rcases hadj₁₂ with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h; omega]
        have hdiv : y.1 / s = x₂.1 / s := by
          rcases hadj₂ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, heq⟩ <;> [omega; omega; exact heq]
        exact hdiv.trans (hk₀ x₂ hx₂ hx₂B)
  calc Y.card
      ≤ (Finset.univ.filter (fun y : Fin n => b ≤ y.1) ∪
          Finset.univ.filter (fun y : Fin n => y.1 / s = k₀)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun y : Fin n => b ≤ y.1)).card +
          (Finset.univ.filter (fun y : Fin n => y.1 / s = k₀)).card := Finset.card_union_le _ _
    _ ≤ (n - b) + s := by
          rw [mtGraph_card_S hb]
          exact Nat.add_le_add_left (mtGraph_block_card_le hs k₀) (n - b)

/--
The construction of Ma and Tang [MaTa25] of a graph with $n$ vertices and $>n^2/4$ edges in which
every triangle has at most $(2-(5/2)^{1/2}+o(1))n$ vertices adjacent to at least two of its
vertices.
-/
theorem erdos_1034.variants.upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 - Real.sqrt (5 / 2) + ε) * (n : ℝ) := by
  let r10 : ℝ := Real.sqrt 10
  have hr10_sq : r10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hr10_pos : 0 < r10 := Real.sqrt_pos.mpr (by norm_num)
  have hr10_gt3 : 3 < r10 := by nlinarith
  have hr10_lt4 : r10 < 4 := by nlinarith
  let α : ℝ := 1 - 1 / r10
  let c₁ : ℝ := 2 - 6 / r10
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  let c : ℝ := c₁ + δ
  have hα_bounds : 1 / 2 < α ∧ α < 1 := by
    have h1 : 1 / r10 < 1 / 3 := by rw [div_lt_div_iff₀ hr10_pos (by norm_num)]; linarith
    have h2 : 0 < 1 / r10 := div_pos one_pos hr10_pos
    dsimp [α]; constructor <;> linarith
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have : 6 / r10 < 2 := by rw [div_lt_iff₀ hr10_pos]; linarith
    linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  -- Verify strict edge-density surplus Δ = α(1 - α) + α c / 2 - c^2 / 8 - 1/4 > 0.
  let Δ : ℝ := α * (1 - α) + α * c / 2 - c ^ 2 / 8 - 1 / 4
  have hΔ_pos : 0 < Δ := by
    have h8Δ : 8 * Δ = δ * (8 / r10 - δ) := by
      dsimp [Δ, α, c, c₁]
      field_simp
      nlinarith [hr10_sq]
    have hfactor : 1 < 8 / r10 - δ := by
      have : 2 < 8 / r10 := by rw [lt_div_iff₀ hr10_pos]; linarith
      linarith
    nlinarith
  -- Identity `(1 - α) + c₁ = 2 - √(5/2)`.
  have hsum_target : (1 - α) + c₁ = 2 - Real.sqrt (5 / 2) := by
    have h52 : Real.sqrt (5 / 2) = 5 / r10 := by
      have hsq : (5 / r10) ^ 2 = 5 / 2 := by
        rw [div_pow, hr10_sq]; norm_num
      have hnonneg : 0 ≤ 5 / r10 := by positivity
      rw [← hsq, Real.sqrt_sq hnonneg]
    dsimp [α, c₁]
    rw [h52]
    ring
  -- Choose N₀ large enough so linear error terms are absorbed by Δ n^2 and (ε/2) n.
  let Klin : ℝ := 5 + c
  let N₀ : ℕ := max (Nat.ceil (Klin / Δ) + 1) (max (Nat.ceil (4 / ε) + 1) 10)
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_10 : (10 : ℝ) ≤ (n : ℝ) := by
    have : 10 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact_mod_cast this
  let b : ℕ := Nat.floor (α * (n : ℝ))
  let s : ℕ := Nat.ceil (c * (n : ℝ))
  have hb_le_real : (b : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by nlinarith)
  have hb_gt_real : α * (n : ℝ) - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one (α * (n : ℝ)); linarith
  have hb_le_n : b ≤ n := by
    have : (b : ℝ) ≤ (n : ℝ) := by nlinarith [hα_bounds.2]
    exact_mod_cast this
  have hs_pos : 0 < s := Nat.ceil_pos.mpr (mul_pos hc_pos hn_real)
  have hs_ge_real : c * (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt_real : (s : ℝ) < c * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨mtGraph n b s, ?_, ?_⟩
  · -- Edge count: `n^2 / 4 < (mtGraph n b s).edgeSet.ncard`.
    rw [edgeSet_ncard_eq_card_edgeFinset]
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (mtGraph n b s)
    have hsum := mtGraph_sum_degrees hb_le_n hs_pos
    have h2e : 2 * ((mtGraph n b s).edgeFinset.card : ℝ) =
        2 * (b : ℝ) * ((n : ℝ) - (b : ℝ)) +
        (((b / s : ℕ) * s * (s - 1) + (b % s) * (b % s - 1) : ℕ) : ℝ) := by
      have h1 : 2 * (mtGraph n b s).edgeFinset.card =
          2 * b * (n - b) + (b / s) * s * (s - 1) + (b % s) * (b % s - 1) := by omega
      have hcast : (2 * ((mtGraph n b s).edgeFinset.card : ℝ)) =
          ((2 * b * (n - b) + ((b / s) * s * (s - 1) + (b % s) * (b % s - 1)) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (mtGraph n b s).edgeFinset.card =
          2 * b * (n - b) + ((b / s) * s * (s - 1) + (b % s) * (b % s - 1)))
      rw [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub hb_le_n]
    -- Lower-bound the clique edges in B: `≥ b * (s - 1) - s^2 / 4`.
    have hclq_lb : (b : ℝ) * ((s : ℝ) - 1) - (s : ℝ) ^ 2 / 4 ≤
        (((b / s : ℕ) * s * (s - 1) + (b % s) * (b % s - 1) : ℕ) : ℝ) := by
      have hb_div : (b : ℝ) = ((b / s : ℕ) : ℝ) * (s : ℝ) + ((b % s : ℕ) : ℝ) := by
        have := Nat.div_add_mod b s
        have h1 : b = (b / s) * s + b % s := by rw [Nat.mul_comm] at this; exact this.symm
        exact_mod_cast h1
      have hterm1 : (((b / s : ℕ) * s * (s - 1) : ℕ) : ℝ) =
          ((b / s : ℕ) : ℝ) * (s : ℝ) * ((s : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs_pos, Nat.cast_one]
      have hterm2 : ((b % s : ℕ) : ℝ) * (((b % s : ℕ) : ℝ) - 1) ≤
          (((b % s) * (b % s - 1) : ℕ) : ℝ) := by
        by_cases hr0 : b % s = 0
        · simp [hr0]
        · have hr1 : 1 ≤ b % s := Nat.pos_of_ne_zero hr0
          rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
      have hquad : 0 ≤ (((b % s : ℕ) : ℝ) - (s : ℝ) / 2) ^ 2 := sq_nonneg _
      rw [Nat.cast_add, hterm1]
      nlinarith
    -- Combine with `b(n - b)` bound and `Δ * n > Klin`.
    have hbn_lb : α * (1 - α) * (n : ℝ) ^ 2 - 1 ≤ (b : ℝ) * ((n : ℝ) - (b : ℝ)) := by
      let θ : ℝ := α * (n : ℝ) - (b : ℝ)
      have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
      have hb_eq : (b : ℝ) = α * (n : ℝ) - θ := by dsimp [θ]; ring
      rw [hb_eq]
      have h2α : 0 ≤ 2 * α - 1 := by linarith [hα_bounds.1]
      nlinarith [mul_nonneg h2α (mul_nonneg hθ0 (le_of_lt hn_real))]
    have hKlin : Klin < Δ * (n : ℝ) := by
      have h1 : (Nat.ceil (Klin / Δ) : ℝ) < (n : ℝ) := by
        have : Nat.ceil (Klin / Δ) + 1 ≤ n := le_trans (le_max_left _ _) hn
        have : (Nat.ceil (Klin / Δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have h2 : Klin / Δ < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) h1
      rw [mul_comm]
      exact (div_lt_iff₀ hΔ_pos).mp h2
    have hstep1 : 2 * (α * (1 - α) * (n : ℝ) ^ 2 - 1) +
        (α * (n : ℝ) - 1) * (c * (n : ℝ) - 1) - (c * (n : ℝ) + 1) ^ 2 / 4 ≤
        2 * ((mtGraph n b s).edgeFinset.card : ℝ) := by
      have hcs : (α * (n : ℝ) - 1) * (c * (n : ℝ) - 1) ≤ (b : ℝ) * ((s : ℝ) - 1) := by
        have h1 : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
        have hc_gt : (1 : ℝ) / 10 < c := by
          have h19 : (6 : ℝ) < 19 / 10 * r10 := by nlinarith only [hr10_sq, hr10_pos]
          have h6div : 6 / r10 < 19 / 10 := (div_lt_iff₀ hr10_pos).mpr (by linarith only [h19])
          dsimp only [c, c₁]
          linarith only [h6div, hδ_pos]
        have h2 : 0 ≤ c * (n : ℝ) - 1 := by nlinarith only [hc_gt, hn_ge_10]
        nlinarith only [hb_gt_real, hs_ge_real, h1, h2]
      have hs2 : (s : ℝ) ^ 2 ≤ (c * (n : ℝ) + 1) ^ 2 := by
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith only [hs_lt_real, hs0]
      linarith only [h2e, hclq_lb, hbn_lb, hcs, hs2]
    have hexpand : 2 * (α * (1 - α) * (n : ℝ) ^ 2 - 1) +
        (α * (n : ℝ) - 1) * (c * (n : ℝ) - 1) - (c * (n : ℝ) + 1) ^ 2 / 4 =
        (n : ℝ) ^ 2 / 2 + 2 * Δ * (n : ℝ) ^ 2 - (α + 3 / 2 * c) * (n : ℝ) - 5 / 4 := by
      dsimp [Δ]; ring
    have hrem : (α + 3 / 2 * c) * (n : ℝ) + 5 / 4 < 2 * Δ * (n : ℝ) ^ 2 := by
      have h1 : α + 3 / 2 * c + 5 / 4 < 2 * Klin := by
        dsimp only [Klin]; linarith only [hα_bounds.2, hc_pos]
      nlinarith only [h1, hKlin, hn_ge_10]
    linarith only [hstep1, hexpand, hrem]
  · -- Triangle `JoinedToTwo` bound: `|Y| ≤ (n - b) + s ≤ (2 - √(5/2) + ε) * n`.
    intro T hT Y hY
    have hcard := mtGraph_joinedToTwo_card_le hb_le_n hs_pos hT hY
    have hcard_r : (Y.card : ℝ) ≤ ((n : ℝ) - (b : ℝ)) + (s : ℝ) := by
      have h1 : (Y.card : ℝ) ≤ ((n - b : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast hcard
      rwa [Nat.cast_sub hb_le_n] at h1
    have h4eps : 4 ≤ ε * (n : ℝ) := by
      have h1 : (Nat.ceil (4 / ε) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil (4 / ε) ≤ n :=
          le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
        exact_mod_cast this
      have h2 : 4 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h1
      linarith only [(div_le_iff₀ hε).mp h2]
    have h2le : (2 : ℝ) ≤ (ε / 2) * (n : ℝ) := by linarith only [h4eps]
    have hlin : ((n : ℝ) - (b : ℝ)) + (s : ℝ) ≤ ((1 - α) + c) * (n : ℝ) + 2 := by
      linarith only [hb_gt_real, hs_lt_real]
    have hcomb : ((1 - α) + c) * (n : ℝ) + 2 ≤ (2 - Real.sqrt (5 / 2) + ε) * (n : ℝ) := by
      have hsumc : (1 - α) + c = 2 - Real.sqrt (5 / 2) + δ := by
        dsimp only [c]; linarith only [hsum_target]
      rw [hsumc]
      nlinarith only [hδ_le_eps, h2le, hn_real]
    linarith only [hcard_r, hlin, hcomb]

/-! ### Part 2: Symmetric Circulant Butterfly (`erdos_1034.variants.k4_free`: `2√3 - 3`) -/

private lemma card_circulant_block {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (i : ℕ) :
    ((Finset.range q).filter (fun t => (i + t) % q < p)).card = p := by
  let g : ℕ → ℕ := fun t => (i + t) % q
  let gInv : ℕ → ℕ := fun s => (s + q - i % q) % q
  have hbij : Finset.card ((Finset.range q).filter (fun t => g t < p)) =
      Finset.card (Finset.range p) := by
    refine Finset.card_bij (fun t _ => g t) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · intro t₁ ht₁ t₂ ht₂ hEq
      have h1 : t₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
      have h2 : t₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
      have hmod1 : (i + t₁) % q = (i % q + t₁) % q := by rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
      have hmod2 : (i + t₂) % q = (i % q + t₂) % q := by rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
      have hi : i % q < q := Nat.mod_lt i hq
      dsimp [g] at hEq
      rw [hmod1, hmod2] at hEq
      have hsub : ∀ a b, a < q → b < q → (a + b) % q = if a + b < q then a + b else a + b - q := by
        intro a b ha hb
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have h1' : a + b - q < q := by omega
          have h2' : a + b = (a + b - q) + q := by omega
          rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt h1']; omega
      rw [hsub (i % q) t₁ hi h1, hsub (i % q) t₂ hi h2] at hEq
      split_ifs at hEq <;> omega
    · intro s hs
      have hs_lt : s < p := Finset.mem_range.mp hs
      have hsq : s < q := lt_of_lt_of_le hs_lt hp
      have hi : i % q < q := Nat.mod_lt i hq
      have hcalc : g (gInv s) = s := by
        dsimp [g, gInv]
        have hsum : i % q + (s + q - i % q) = s + q := by omega
        calc (i + (s + q - i % q) % q) % q
            = (i % q + (s + q - i % q) % q % q) % q := Nat.add_mod i _ q
          _ = (i % q + (s + q - i % q) % q) % q := by rw [Nat.mod_mod]
          _ = (i % q % q + (s + q - i % q) % q) % q := by rw [Nat.mod_mod]
          _ = (i % q + (s + q - i % q)) % q := (Nat.add_mod (i % q) _ q).symm
          _ = (s + q) % q := by rw [hsum]
          _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsq]
      refine ⟨gInv s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩, hcalc⟩
      rw [hcalc]; exact hs_lt
  simpa [Finset.card_range] using hbij

private lemma card_circulant_mul {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (i : ℕ) :
    ∀ K : ℕ, ((Finset.range (q * K)).filter (fun j => (i + j) % q < p)).card = p * K := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.range (q * (K + 1)) = Finset.range (q * K) ∪
        Finset.Ico (q * K) (q * K + q) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : q * (K + 1) = q * K + q := by ring
      omega
    have hdisj : Disjoint (Finset.range (q * K)) (Finset.Ico (q * K) (q * K + q)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range] at hj1; simp only [Finset.mem_Ico] at hj2; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih]
    have hshift : ((Finset.Ico (q * K) (q * K + q)).filter (fun j => (i + j) % q < p)).card =
        ((Finset.range q).filter (fun t => (i + t) % q < p)).card := by
      refine Finset.card_bij (fun j _ => j - q * K) ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hI := Finset.mem_Ico.mp hj'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hmod : (i + j) % q = (i + (j - q * K)) % q := by
          rw [show i + j = (i + (j - q * K)) + q * K by omega, Nat.add_mul_mod_self_left]
        rw [← hmod]; exact hj'.2
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1
        omega
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        have htlt := Finset.mem_range.mp ht'.1
        refine ⟨q * K + t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        have hmod : (i + (q * K + t)) % q = (i + t) % q := by
          rw [show i + (q * K + t) = (i + t) + q * K by ring, Nat.add_mul_mod_self_left]
        rw [hmod]; exact ht'.2
    rw [hshift, card_circulant_block hq hp i]; ring

private lemma card_circulant_Ico {n a b q p K : ℕ} (hba : b - a = q * K) (hab : a ≤ b)
    (hbn : b ≤ n) (hq : 0 < q) (hp : p ≤ q) (i : ℕ) :
    (Finset.univ.filter (fun v : Fin n => (a ≤ v.1 ∧ v.1 < b) ∧ (i + (v.1 - a)) % q < p)).card =
      p * K := by
  have hbij : (Finset.univ.filter (fun v : Fin n => (a ≤ v.1 ∧ v.1 < b) ∧ (i + (v.1 - a)) % q < p)).card =
      ((Finset.range (q * K)).filter (fun j => (i + j) % q < p)).card := by
    refine Finset.card_bij (fun v _ => v.1 - a) ?_ ?_ ?_
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv'.2⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      have h1 := (Finset.mem_filter.mp hv₁).2.1
      have h2 := (Finset.mem_filter.mp hv₂).2.1
      exact Fin.ext (by omega)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjlt := Finset.mem_range.mp hj'.1
      refine ⟨⟨a + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, by dsimp; omega⟩
      simpa [Nat.add_sub_cancel_left] using hj'.2
  rw [hbij, card_circulant_mul hq hp i K]

/-- Partition `Fin n` into 4 equal wings `0, 1, 2, 3` of size `w` and center `4` of size `n - 4w`. -/
private def sPart {n : ℕ} (w : ℕ) (v : Fin n) : Fin 5 :=
  if v.1 < w then 0
  else if v.1 < 2 * w then 1
  else if v.1 < 3 * w then 2
  else if v.1 < 4 * w then 3
  else 4

private def sIdx {n : ℕ} (w : ℕ) (v : Fin n) : ℕ :=
  if v.1 < w then v.1
  else if v.1 < 2 * w then v.1 - w
  else if v.1 < 3 * w then v.1 - 2 * w
  else if v.1 < 4 * w then v.1 - 3 * w
  else v.1 - 4 * w

private lemma sPart_eq_0_iff {n w : ℕ} (v : Fin n) : sPart w v = 0 ↔ v.1 < w := by
  unfold sPart
  by_cases h1 : v.1 < w
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 2 * w
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 3 * w
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 4 * w <;> simp [h4]

private lemma sPart_eq_1_iff {n w : ℕ} (v : Fin n) : sPart w v = 1 ↔ w ≤ v.1 ∧ v.1 < 2 * w := by
  unfold sPart
  by_cases h1 : v.1 < w
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 2 * w
    · simp [h2]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 3 * w
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 4 * w <;> simp [h4]

private lemma sPart_eq_2_iff {n w : ℕ} (v : Fin n) : sPart w v = 2 ↔ 2 * w ≤ v.1 ∧ v.1 < 3 * w := by
  unfold sPart
  by_cases h1 : v.1 < w
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 2 * w
    · simp only [h2, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 3 * w
      · simp [h3]; omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 4 * w <;> simp [h4]

private lemma sPart_eq_3_iff {n w : ℕ} (v : Fin n) : sPart w v = 3 ↔ 3 * w ≤ v.1 ∧ v.1 < 4 * w := by
  unfold sPart
  by_cases h1 : v.1 < w
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 2 * w
    · simp only [h2, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 3 * w
      · simp only [h3, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 4 * w
        · simp [h4]; omega
        · simp [h4]

private lemma sPart_eq_4_iff {n w : ℕ} (v : Fin n) : sPart w v = 4 ↔ 4 * w ≤ v.1 := by
  unfold sPart
  by_cases h1 : v.1 < w
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 2 * w
    · simp only [h2, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 3 * w
      · simp only [h3, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 4 * w
        · simp only [h4, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
        · simp [h4]; omega

/-- Symmetric butterfly graph on `Fin n` with wings `0-1`, `2-3` of circulant density `p/q` and
hub `4` joined completely to all 4 wings. -/
private def symBfAdj {n : ℕ} (w q p : ℕ) (u v : Fin n) : Prop :=
  let pu := sPart w u
  let pv := sPart w v
  (pu = 4 ∧ pv ≠ 4) ∨ (pu ≠ 4 ∧ pv = 4) ∨
  (((pu = 0 ∧ pv = 1) ∨ (pu = 1 ∧ pv = 0) ∨ (pu = 2 ∧ pv = 3) ∨ (pu = 3 ∧ pv = 2)) ∧
    (sIdx w u + sIdx w v) % q < p)

private def symBfGraph (n w q p : ℕ) : SimpleGraph (Fin n) where
  Adj := symBfAdj w q p
  symm := ⟨fun u v h => by
    dsimp [symBfAdj] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr (Or.inr ⟨?_, by rwa [Nat.add_comm]⟩)
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inl ⟨b, a⟩)
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr (Or.inr (Or.inr ⟨b, a⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))⟩
  loopless := ⟨fun u hu => by
    dsimp [symBfAdj] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact h2 h1
    · exact h1 h2
    · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a] at b; cases b)⟩

private def symPairAdj (a b : Fin 5) : Bool :=
  (a == 4 && b != 4) || (a != 4 && b == 4) ||
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 2 && b == 3) || (a == 3 && b == 2)

private lemma symPairAdj_k4_free :
    ∀ a b c d : Fin 5,
      symPairAdj a b = true → symPairAdj a c = true → symPairAdj a d = true →
      symPairAdj b c = true → symPairAdj b d = true → symPairAdj c d = true → False := by
  decide

private lemma symBfGraph_pairAdj {n w q p : ℕ} {u v : Fin n} (h : (symBfGraph n w q p).Adj u v) :
    symPairAdj (sPart w u) (sPart w v) = true := by
  dsimp [symBfGraph, symBfAdj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
  · generalize sPart w u = pu at h1; generalize sPart w v = pv at h2
    fin_cases pu <;> fin_cases pv <;> simp_all [symPairAdj]
  · generalize sPart w u = pu at h1; generalize sPart w v = pv at h2
    fin_cases pu <;> fin_cases pv <;> simp_all [symPairAdj]
  · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a, b]; rfl)

private lemma symBfGraph_cliqueFree_four (n w q p : ℕ) : (symBfGraph n w q p).CliqueFree 4 := by
  intro t ht
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp ht.card_eq
  exact symPairAdj_k4_free (sPart w a) (sPart w b) (sPart w c) (sPart w d)
    (symBfGraph_pairAdj (ht.1 (by simp) (by simp) hab))
    (symBfGraph_pairAdj (ht.1 (by simp) (by simp) hac))
    (symBfGraph_pairAdj (ht.1 (by simp) (by simp) had))
    (symBfGraph_pairAdj (ht.1 (by simp) (by simp) hbc))
    (symBfGraph_pairAdj (ht.1 (by simp) (by simp) hbd))
    (symBfGraph_pairAdj (ht.1 (by simp) (by simp) hcd))

private lemma symBf_part_card {n w : ℕ} (h4w : 4 * w ≤ n) (j : Fin 5) :
    (Finset.univ.filter (fun v : Fin n => sPart w v = j)).card =
      if j = 4 then n - 4 * w else w := by
  fin_cases j
  · change (Finset.univ.filter (fun v : Fin n => sPart w v = 0)).card = if (0 : Fin 5) = 4 then n - 4 * w else w
    have h : Finset.univ.filter (fun v : Fin n => sPart w v = 0) =
        Finset.univ.filter (fun v : Fin n => 0 ≤ v.1 ∧ v.1 < w) := by
      ext v; simp [sPart_eq_0_iff]
    rw [h, card_filter_Ico (Nat.zero_le _) (by omega)]; simp
  · change (Finset.univ.filter (fun v : Fin n => sPart w v = 1)).card = if (1 : Fin 5) = 4 then n - 4 * w else w
    have h : Finset.univ.filter (fun v : Fin n => sPart w v = 1) =
        Finset.univ.filter (fun v : Fin n => w ≤ v.1 ∧ v.1 < 2 * w) := by
      ext v; simp [sPart_eq_1_iff]
    rw [h, card_filter_Ico (by omega) (by omega)]; simp; omega
  · change (Finset.univ.filter (fun v : Fin n => sPart w v = 2)).card = if (2 : Fin 5) = 4 then n - 4 * w else w
    have h : Finset.univ.filter (fun v : Fin n => sPart w v = 2) =
        Finset.univ.filter (fun v : Fin n => 2 * w ≤ v.1 ∧ v.1 < 3 * w) := by
      ext v; simp [sPart_eq_2_iff]
    rw [h, card_filter_Ico (by omega) (by omega)]; simp; omega
  · change (Finset.univ.filter (fun v : Fin n => sPart w v = 3)).card = if (3 : Fin 5) = 4 then n - 4 * w else w
    have h : Finset.univ.filter (fun v : Fin n => sPart w v = 3) =
        Finset.univ.filter (fun v : Fin n => 3 * w ≤ v.1 ∧ v.1 < 4 * w) := by
      ext v; simp [sPart_eq_3_iff]
    rw [h, card_filter_Ico (by omega) (by omega)]; simp; omega
  · change (Finset.univ.filter (fun v : Fin n => sPart w v = 4)).card = if (4 : Fin 5) = 4 then n - 4 * w else w
    have h : Finset.univ.filter (fun v : Fin n => sPart w v = 4) =
        Finset.univ.filter (fun v : Fin n => 4 * w ≤ v.1 ∧ v.1 < n) := by
      ext v; simp [sPart_eq_4_iff]
    rw [h, card_filter_Ico h4w le_rfl]; simp

private lemma symBf_circ_card {n q p k : ℕ} (h4w : 4 * (q * k) ≤ n) (hq : 0 < q) (hp : p ≤ q)
    (j : Fin 5) (hj : j ≠ 4) (i : ℕ) :
    (Finset.univ.filter (fun v : Fin n => sPart (q * k) v = j ∧ (i + sIdx (q * k) v) % q < p)).card =
      p * k := by
  let w := q * k
  fin_cases j <;> dsimp only
  · have h : Finset.univ.filter (fun v : Fin n => sPart w v = 0 ∧ (i + sIdx w v) % q < p) =
        Finset.univ.filter (fun v : Fin n => (0 ≤ v.1 ∧ v.1 < w) ∧ (i + (v.1 - 0)) % q < p) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPart_eq_0_iff, Nat.zero_le,
        Nat.sub_zero]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa [sIdx, h1] using h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa [sIdx, h1] using h2⟩
    exact h ▸ card_circulant_Ico (a := 0) (b := w) (K := k) (by simp [w])
      (Nat.zero_le _) (by omega) hq hp i
  · have h : Finset.univ.filter (fun v : Fin n => sPart w v = 1 ∧ (i + sIdx w v) % q < p) =
        Finset.univ.filter (fun v : Fin n => (w ≤ v.1 ∧ v.1 < 2 * w) ∧ (i + (v.1 - w)) % q < p) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPart_eq_1_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, by simpa [sIdx, show ¬ v.1 < w by omega, h2] using h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, by simpa [sIdx, show ¬ v.1 < w by omega, h2] using h3⟩
    exact h ▸ card_circulant_Ico (a := w) (b := 2 * w) (K := k) (by dsimp [w]; omega)
      (by omega) (by omega) hq hp i
  · have h : Finset.univ.filter (fun v : Fin n => sPart w v = 2 ∧ (i + sIdx w v) % q < p) =
        Finset.univ.filter (fun v : Fin n => (2 * w ≤ v.1 ∧ v.1 < 3 * w) ∧ (i + (v.1 - 2 * w)) % q < p) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPart_eq_2_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, by simpa [sIdx, show ¬ v.1 < w by omega, show ¬ v.1 < 2 * w by omega, h2] using h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, by simpa [sIdx, show ¬ v.1 < w by omega, show ¬ v.1 < 2 * w by omega, h2] using h3⟩
    exact h ▸ card_circulant_Ico (a := 2 * w) (b := 3 * w) (K := k) (by dsimp [w]; omega)
      (by omega) (by omega) hq hp i
  · have h : Finset.univ.filter (fun v : Fin n => sPart w v = 3 ∧ (i + sIdx w v) % q < p) =
        Finset.univ.filter (fun v : Fin n => (3 * w ≤ v.1 ∧ v.1 < 4 * w) ∧ (i + (v.1 - 3 * w)) % q < p) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPart_eq_3_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, by simpa [sIdx, show ¬ v.1 < w by omega, show ¬ v.1 < 2 * w by omega,
          show ¬ v.1 < 3 * w by omega, h2] using h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, by simpa [sIdx, show ¬ v.1 < w by omega, show ¬ v.1 < 2 * w by omega,
          show ¬ v.1 < 3 * w by omega, h2] using h3⟩
    exact h ▸ card_circulant_Ico (a := 3 * w) (b := 4 * w) (K := k) (by dsimp [w]; omega)
      (by omega) (by omega) hq hp i
  · exact absurd rfl hj

private lemma symBfGraph_degree {n q p k : ℕ} (h4w : 4 * (q * k) ≤ n) (hq : 0 < q) (hp : p ≤ q)
    (u : Fin n) :
    (symBfGraph n (q * k) q p).degree u =
      if sPart (q * k) u = 4 then 4 * (q * k) else (n - 4 * (q * k)) + p * k := by
  let w := q * k
  rw [SimpleGraph.degree]
  generalize hu : sPart w u = pu
  fin_cases pu
  · -- wing 0: neighbors are hub 4 ∪ circulant in wing 1
    have hnb : (symBfGraph n w q p).neighborFinset u =
        Finset.univ.filter (fun v : Fin n => sPart w v = 4) ∪
        Finset.univ.filter (fun v : Fin n => sPart w v = 1 ∧ (sIdx w u + sIdx w v) % q < p) := by
      ext v; rw [SimpleGraph.mem_neighborFinset]; change symBfAdj w q p u v ↔ _
      simp only [symBfAdj, hu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize sPart w v = pv; fin_cases pv <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => sPart w v = 4))
        (Finset.univ.filter (fun v : Fin n => sPart w v = 1 ∧ (sIdx w u + sIdx w v) % q < p)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact absurd h2' (by decide)
    rw [hnb, Finset.card_union_of_disjoint hdisj, symBf_part_card h4w 4,
      symBf_circ_card h4w hq hp 1 (by decide) (sIdx w u)]
    simp
  · -- wing 1: neighbors are hub 4 ∪ circulant in wing 0
    have hnb : (symBfGraph n w q p).neighborFinset u =
        Finset.univ.filter (fun v : Fin n => sPart w v = 4) ∪
        Finset.univ.filter (fun v : Fin n => sPart w v = 0 ∧ (sIdx w u + sIdx w v) % q < p) := by
      ext v; rw [SimpleGraph.mem_neighborFinset]; change symBfAdj w q p u v ↔ _
      simp only [symBfAdj, hu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize sPart w v = pv; fin_cases pv <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => sPart w v = 4))
        (Finset.univ.filter (fun v : Fin n => sPart w v = 0 ∧ (sIdx w u + sIdx w v) % q < p)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact absurd h2' (by decide)
    rw [hnb, Finset.card_union_of_disjoint hdisj, symBf_part_card h4w 4,
      symBf_circ_card h4w hq hp 0 (by decide) (sIdx w u)]
    simp
  · -- wing 2: neighbors are hub 4 ∪ circulant in wing 3
    have hnb : (symBfGraph n w q p).neighborFinset u =
        Finset.univ.filter (fun v : Fin n => sPart w v = 4) ∪
        Finset.univ.filter (fun v : Fin n => sPart w v = 3 ∧ (sIdx w u + sIdx w v) % q < p) := by
      ext v; rw [SimpleGraph.mem_neighborFinset]; change symBfAdj w q p u v ↔ _
      simp only [symBfAdj, hu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize sPart w v = pv; fin_cases pv <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => sPart w v = 4))
        (Finset.univ.filter (fun v : Fin n => sPart w v = 3 ∧ (sIdx w u + sIdx w v) % q < p)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact absurd h2' (by decide)
    rw [hnb, Finset.card_union_of_disjoint hdisj, symBf_part_card h4w 4,
      symBf_circ_card h4w hq hp 3 (by decide) (sIdx w u)]
    simp
  · -- wing 3: neighbors are hub 4 ∪ circulant in wing 2
    have hnb : (symBfGraph n w q p).neighborFinset u =
        Finset.univ.filter (fun v : Fin n => sPart w v = 4) ∪
        Finset.univ.filter (fun v : Fin n => sPart w v = 2 ∧ (sIdx w u + sIdx w v) % q < p) := by
      ext v; rw [SimpleGraph.mem_neighborFinset]; change symBfAdj w q p u v ↔ _
      simp only [symBfAdj, hu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize sPart w v = pv; fin_cases pv <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => sPart w v = 4))
        (Finset.univ.filter (fun v : Fin n => sPart w v = 2 ∧ (sIdx w u + sIdx w v) % q < p)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact absurd h2' (by decide)
    rw [hnb, Finset.card_union_of_disjoint hdisj, symBf_part_card h4w 4,
      symBf_circ_card h4w hq hp 2 (by decide) (sIdx w u)]
    simp
  · -- hub 4: neighbors are all vertices in wings 0..3 (i.e. v.1 < 4 * w)
    have hnb : (symBfGraph n w q p).neighborFinset u =
        Finset.univ.filter (fun v : Fin n => 0 ≤ v.1 ∧ v.1 < 4 * w) := by
      ext v; rw [SimpleGraph.mem_neighborFinset]; change symBfAdj w q p u v ↔ _
      simp only [symBfAdj, hu, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
      constructor
      · intro h
        have hne : sPart w v ≠ 4 := by
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd rfl h1
          · rcases h1 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ <;> cases a
        have hnot := mt (sPart_eq_4_iff v).mpr hne
        omega
      · intro hlt
        left
        refine ⟨rfl, ?_⟩
        intro h4
        have := (sPart_eq_4_iff v).mp h4
        omega
    rw [hnb, card_filter_Ico (Nat.zero_le _) h4w]
    simp

private lemma symBfGraph_sum_degrees {n q p k : ℕ} (h4w : 4 * (q * k) ≤ n) (hq : 0 < q)
    (hp : p ≤ q) :
    ∑ u : Fin n, (symBfGraph n (q * k) q p).degree u =
      8 * (n - 4 * (q * k)) * (q * k) + 4 * p * q * k ^ 2 := by
  let w := q * k
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) (sPart w), Fin.sum_univ_five]
  have hper : ∀ j : Fin 5,
      ∑ u ∈ Finset.univ.filter (fun v : Fin n => sPart w v = j),
        (symBfGraph n w q p).degree u =
      (if j = 4 then n - 4 * w else w) * (if j = 4 then 4 * w else (n - 4 * w) + p * k) := by
    intro j
    calc ∑ u ∈ Finset.univ.filter (fun v : Fin n => sPart w v = j),
            (symBfGraph n w q p).degree u
        = ∑ _u ∈ Finset.univ.filter (fun v : Fin n => sPart w v = j),
            (if j = 4 then 4 * w else (n - 4 * w) + p * k) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [symBfGraph_degree h4w hq hp u, (Finset.mem_filter.mp hu).2]
      _ = (Finset.univ.filter (fun v : Fin n => sPart w v = j)).card *
            (if j = 4 then 4 * w else (n - 4 * w) + p * k) := by simp
      _ = (if j = 4 then n - 4 * w else w) *
            (if j = 4 then 4 * w else (n - 4 * w) + p * k) := by rw [symBf_part_card h4w j]
  rw [hper 0, hper 1, hper 2, hper 3, hper 4]
  dsimp [w]
  ring

private lemma symBfGraph_joinedToTwo_card_le {n q p k : ℕ} (h4w : 4 * (q * k) ≤ n) (hq : 0 < q)
    (hp : p ≤ q) {T Y : Finset (Fin n)} (hT : (symBfGraph n (q * k) q p).IsNClique 3 T)
    (hY : JoinedToTwo (symBfGraph n (q * k) q p) T Y) :
    Y.card ≤ (n - 4 * (q * k)) + 2 * p * k := by
  let w := q * k
  obtain ⟨u, v, x, huv, hux, hvx, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have puv := symBfGraph_pairAdj (hT.1 (by simp) (by simp) huv)
  have pux := symBfGraph_pairAdj (hT.1 (by simp) (by simp) hux)
  have pvx := symBfGraph_pairAdj (hT.1 (by simp) (by simp) hvx)
  -- The 3 vertices of T have parts `{4, 0, 1}` or `{4, 2, 3}` (up to permutation).
  have hwing : (∃ b c, b ∈ ({u, v, x} : Finset (Fin n)) ∧ c ∈ ({u, v, x} : Finset (Fin n)) ∧
        sPart w b = 0 ∧ sPart w c = 1 ∧
        ∀ z ∈ ({u, v, x} : Finset (Fin n)), sPart w z = 4 ∨ sPart w z = 0 ∨ sPart w z = 1) ∨
      (∃ b c, b ∈ ({u, v, x} : Finset (Fin n)) ∧ c ∈ ({u, v, x} : Finset (Fin n)) ∧
        sPart w b = 2 ∧ sPart w c = 3 ∧
        ∀ z ∈ ({u, v, x} : Finset (Fin n)), sPart w z = 4 ∨ sPart w z = 2 ∨ sPart w z = 3) := by
    have hcases : ∀ a₁ a₂ a₃ : Fin 5,
        symPairAdj a₁ a₂ = true → symPairAdj a₁ a₃ = true → symPairAdj a₂ a₃ = true →
        ((a₁ = 0 ∨ a₂ = 0 ∨ a₃ = 0) ∧ (a₁ = 1 ∨ a₂ = 1 ∨ a₃ = 1) ∧
          (a₁ = 4 ∨ a₁ = 0 ∨ a₁ = 1) ∧ (a₂ = 4 ∨ a₂ = 0 ∨ a₂ = 1) ∧ (a₃ = 4 ∨ a₃ = 0 ∨ a₃ = 1)) ∨
        ((a₁ = 2 ∨ a₂ = 2 ∨ a₃ = 2) ∧ (a₁ = 3 ∨ a₂ = 3 ∨ a₃ = 3) ∧
          (a₁ = 4 ∨ a₁ = 2 ∨ a₁ = 3) ∧ (a₂ = 4 ∨ a₂ = 2 ∨ a₂ = 3) ∧ (a₃ = 4 ∨ a₃ = 2 ∨ a₃ = 3)) := by
      decide
    rcases hcases _ _ _ puv pux pvx with
      ⟨h0, h1, ha1, ha2, ha3⟩ | ⟨h2, h3, ha1, ha2, ha3⟩
    · left
      have hb : ∃ b ∈ ({u, v, x} : Finset (Fin n)), sPart w b = 0 := by
        rcases h0 with h | h | h
        · exact ⟨u, by simp, h⟩
        · exact ⟨v, by simp, h⟩
        · exact ⟨x, by simp, h⟩
      have hc : ∃ c ∈ ({u, v, x} : Finset (Fin n)), sPart w c = 1 := by
        rcases h1 with h | h | h
        · exact ⟨u, by simp, h⟩
        · exact ⟨v, by simp, h⟩
        · exact ⟨x, by simp, h⟩
      obtain ⟨b, hbT, hb0⟩ := hb; obtain ⟨c, hcT, hc1⟩ := hc
      refine ⟨b, c, hbT, hcT, hb0, hc1, fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · right
      have hb : ∃ b ∈ ({u, v, x} : Finset (Fin n)), sPart w b = 2 := by
        rcases h2 with h | h | h
        · exact ⟨u, by simp, h⟩
        · exact ⟨v, by simp, h⟩
        · exact ⟨x, by simp, h⟩
      have hc : ∃ c ∈ ({u, v, x} : Finset (Fin n)), sPart w c = 3 := by
        rcases h3 with h | h | h
        · exact ⟨u, by simp, h⟩
        · exact ⟨v, by simp, h⟩
        · exact ⟨x, by simp, h⟩
      obtain ⟨b, hbT, hb2⟩ := hb; obtain ⟨c, hcT, hc3⟩ := hc
      refine ⟨b, c, hbT, hcT, hb2, hc3, fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
  -- In either wing `{0, 1}` or `{2, 3}`, Y is covered by hub 4 plus circulant neighbors of b and c.
  have hcover : ∀ (j₁ j₂ : Fin 5), (j₁ = 0 ∧ j₂ = 1 ∨ j₁ = 2 ∧ j₂ = 3) →
      ∀ (b c : Fin n), b ∈ ({u, v, x} : Finset (Fin n)) → c ∈ ({u, v, x} : Finset (Fin n)) →
      sPart w b = j₁ → sPart w c = j₂ →
      (∀ z ∈ ({u, v, x} : Finset (Fin n)), sPart w z = 4 ∨ sPart w z = j₁ ∨ sPart w z = j₂) →
      Y.card ≤ (n - 4 * w) + 2 * p * k := by
    intro j₁ j₂ hjpair b c hbT hcT hbj hcj hTparts
    let S4 := Finset.univ.filter (fun y : Fin n => sPart w y = 4)
    let S1 := Finset.univ.filter (fun y : Fin n => sPart w y = j₁ ∧ (sIdx w c + sIdx w y) % q < p)
    let S2 := Finset.univ.filter (fun y : Fin n => sPart w y = j₂ ∧ (sIdx w b + sIdx w y) % q < p)
    have hsub : Y ⊆ S4 ∪ (S1 ∪ S2) := by
      intro y hy
      obtain ⟨z₁, hz₁, z₂, hz₂, hne, hadj₁, hadj₂⟩ := hY y hy
      have hp1 := symBfGraph_pairAdj hadj₁
      have hp2 := symBfGraph_pairAdj hadj₂
      have hz₁p := hTparts z₁ hz₁
      have hz₂p := hTparts z₂ hz₂
      have hne_parts : sPart w z₁ ≠ sPart w z₂ := by
        have hp12 := symBfGraph_pairAdj (hT.1 hz₁ hz₂ hne)
        intro heq; rw [heq] at hp12
        generalize sPart w z₂ = pz at hp12; fin_cases pz <;> simp [symPairAdj] at hp12
      have hy_part : sPart w y = 4 ∨ sPart w y = j₁ ∨ sPart w y = j₂ := by
        have hcheck : ∀ py p1 p2 : Fin 5,
            (j₁ = 0 ∧ j₂ = 1 ∨ j₁ = 2 ∧ j₂ = 3) →
            symPairAdj py p1 = true → symPairAdj py p2 = true → p1 ≠ p2 →
            (p1 = 4 ∨ p1 = j₁ ∨ p1 = j₂) → (p2 = 4 ∨ p2 = j₁ ∨ p2 = j₂) →
            py = 4 ∨ py = j₁ ∨ py = j₂ := by
          rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact hcheck _ _ _ hjpair hp1 hp2 hne_parts hz₁p hz₂p
      simp only [Finset.mem_union, S4, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy_part with hy4 | hy1 | hy2
      · exact Or.inl hy4
      · right; left
        refine ⟨hy1, ?_⟩
        have hzc : ∃ z ∈ ({u, v, x} : Finset (Fin n)), sPart w z = j₂ ∧ (symBfGraph n w q p).Adj y z := by
          by_cases hz₁2 : sPart w z₁ = j₂
          · exact ⟨z₁, hz₁, hz₁2, hadj₁⟩
          · by_cases hz₂2 : sPart w z₂ = j₂
            · exact ⟨z₂, hz₂, hz₂2, hadj₂⟩
            · exfalso
              have hz₁1 : sPart w z₁ ≠ j₁ := by
                intro h; rw [hy1, h] at hp1
                rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symPairAdj] at hp1
              have hz₂1 : sPart w z₂ ≠ j₁ := by
                intro h; rw [hy1, h] at hp2
                rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symPairAdj] at hp2
              have h14 : sPart w z₁ = 4 := by
                rcases hz₁p with h | h | h
                · exact h
                · exact absurd h hz₁1
                · exact absurd h hz₁2
              have h24 : sPart w z₂ = 4 := by
                rcases hz₂p with h | h | h
                · exact h
                · exact absurd h hz₂1
                · exact absurd h hz₂2
              exact hne_parts (h14.trans h24.symm)
        obtain ⟨z, hzT, hzj₂, hadjz⟩ := hzc
        have hz_eq_c : z = c := by
          by_contra hzc_ne
          have hpzc := symBfGraph_pairAdj (hT.1 hzT hcT hzc_ne)
          rw [hzj₂, hcj] at hpzc
          rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symPairAdj] at hpzc
        subst hz_eq_c
        dsimp [symBfGraph, symBfAdj] at hadjz
        rcases hadjz with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, hmod⟩
        · rw [hy1] at h1; rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h1
        · rw [hcj] at h2; rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h2
        · rwa [Nat.add_comm]
      · right; right
        refine ⟨hy2, ?_⟩
        have hzb : ∃ z ∈ ({u, v, x} : Finset (Fin n)), sPart w z = j₁ ∧ (symBfGraph n w q p).Adj y z := by
          by_cases hz₁1 : sPart w z₁ = j₁
          · exact ⟨z₁, hz₁, hz₁1, hadj₁⟩
          · by_cases hz₂1 : sPart w z₂ = j₁
            · exact ⟨z₂, hz₂, hz₂1, hadj₂⟩
            · exfalso
              have hz₁2 : sPart w z₁ ≠ j₂ := by
                intro h; rw [hy2, h] at hp1
                rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symPairAdj] at hp1
              have hz₂2 : sPart w z₂ ≠ j₂ := by
                intro h; rw [hy2, h] at hp2
                rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symPairAdj] at hp2
              have h14 : sPart w z₁ = 4 := by
                rcases hz₁p with h | h | h
                · exact h
                · exact absurd h hz₁1
                · exact absurd h hz₁2
              have h24 : sPart w z₂ = 4 := by
                rcases hz₂p with h | h | h
                · exact h
                · exact absurd h hz₂1
                · exact absurd h hz₂2
              exact hne_parts (h14.trans h24.symm)
        obtain ⟨z, hzT, hzj₁, hadjz⟩ := hzb
        have hz_eq_b : z = b := by
          by_contra hzb_ne
          have hpzb := symBfGraph_pairAdj (hT.1 hzT hbT hzb_ne)
          rw [hzj₁, hbj] at hpzb
          rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symPairAdj] at hpzb
        subst hz_eq_b
        dsimp [symBfGraph, symBfAdj] at hadjz
        rcases hadjz with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, hmod⟩
        · rw [hy2] at h1; rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h1
        · rw [hbj] at h2; rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h2
        · rwa [Nat.add_comm]
    have hj₁_ne4 : j₁ ≠ 4 := by rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hj₂_ne4 : j₂ ≠ 4 := by rcases hjpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    calc Y.card ≤ (S4 ∪ (S1 ∪ S2)).card := Finset.card_le_card hsub
      _ ≤ S4.card + (S1 ∪ S2).card := Finset.card_union_le _ _
      _ ≤ S4.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = (n - 4 * w) + (p * k + p * k) := by
          rw [show S4.card = n - 4 * w by simpa [S4] using symBf_part_card h4w 4,
              symBf_circ_card h4w hq hp j₁ hj₁_ne4 (sIdx w c),
              symBf_circ_card h4w hq hp j₂ hj₂_ne4 (sIdx w b)]
      _ = (n - 4 * w) + 2 * p * k := by ring
  rcases hwing with ⟨b, c, hbT, hcT, hb0, hc1, hTparts⟩ | ⟨b, c, hbT, hcT, hb2, hc3, hTparts⟩
  · exact hcover 0 1 (Or.inl ⟨rfl, rfl⟩) b c hbT hcT hb0 hc1 hTparts
  · exact hcover 2 3 (Or.inr ⟨rfl, rfl⟩) b c hbT hcT hb2 hc3 hTparts

/--
Ma and Tang sketch a proof that the conjecture remains false even if we assume that $G$ contains
no $K_4$, constructing a graph with $n$ vertices, $>n^2/4$ edges, and no $K_4$, in which every
triangle has at most $(2\sqrt{3}-3+o(1))n$ vertices adjacent to at least two of its vertices.
-/
theorem erdos_1034.variants.k4_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) := by
  let r3 : ℝ := Real.sqrt 3
  have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_gt1 : 1 < r3 := by nlinarith
  have hr3_lt2 : r3 < 2 := by nlinarith
  let t : ℝ := 1 / r3
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hr3_pos]; exact hr3_gt1
  let a : ℝ := 1 - t
  let x : ℝ := t / 4
  have hx_pos : 0 < x := by dsimp [x]; positivity
  let p₀ : ℝ := 2 * (1 - 2 * t) ^ 2 / t ^ 2
  have hp₀_nonneg : 0 ≤ p₀ := by dsimp [p₀]; positivity
  have hp₀_lt_fifth : p₀ < 1 / 5 := by
    dsimp [p₀, t]
    have h1 : 2 * (1 - 2 * (1 / r3)) ^ 2 / (1 / r3) ^ 2 = 2 * (r3 - 2) ^ 2 := by
      field_simp
    rw [h1]
    have : 7 / 4 - 1 / 20 < r3 := by nlinarith [hr3_sq]
    nlinarith [hr3_sq]
  let δ : ℝ := min (ε / (2 * t)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ * t ≤ ε / 2 := by
    have h1 : δ * (2 * t) ≤ ε := (le_div_iff₀ (show (0 : ℝ) < 2 * t by positivity)).mp (min_le_left _ _)
    linarith only [h1]
  -- Pick integer denominator `q` and numerator `p` so `p₀ + δ/2 ≤ p/q ≤ p₀ + 3δ/4 < 1`.
  let q : ℕ := max 1 (Nat.ceil (4 / δ))
  have hq_pos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hinv_q : (1 : ℝ) / (q : ℝ) ≤ δ / 4 := by
    have h1 : 4 / δ ≤ (q : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hq_rpos]
    have h2 : 4 ≤ (q : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    linarith only [h2]
  let p : ℕ := Nat.ceil ((p₀ + δ / 2) * (q : ℝ))
  have hp_lb : p₀ + δ / 2 ≤ (p : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hq_rpos]
    exact Nat.le_ceil _
  have hp_ub : (p : ℝ) / (q : ℝ) ≤ p₀ + 3 * δ / 4 := by
    have hlt : (p : ℝ) < (p₀ + δ / 2) * (q : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ hq_rpos]
    have h1 : (1 : ℝ) ≤ (δ / 4) * (q : ℝ) := by
      have := (div_le_iff₀ hq_rpos).mp hinv_q; linarith
    linarith
  have hp_le_q : p ≤ q := by
    have h1 : (p : ℝ) / (q : ℝ) ≤ 1 := by linarith
    have h2 : (p : ℝ) ≤ (q : ℝ) := by simpa using (div_le_iff₀ hq_rpos).mp h1
    exact_mod_cast h2
  -- Key algebraic identities for `t = 1 / √3`.
  have hedge_id : 4 * a * x + 2 * p₀ * x ^ 2 = 1 / 4 := by
    dsimp [a, x, p₀]
    field_simp
    ring
  have hY_id : a + 2 * p₀ * x = 2 * r3 - 3 := by
    dsimp [a, x, p₀, t]
    field_simp
    nlinarith [hr3_sq]
  -- Surplus in edge density: `Δ_e = δ * x^2 > 0`.
  let Δe : ℝ := δ * x ^ 2
  have hΔe_pos : 0 < Δe := by dsimp [Δe]; positivity
  let N₀ : ℕ := max (Nat.ceil ((8 * (q : ℝ)) / Δe) + 1) (Nat.ceil ((16 * (q : ℝ)) / ε) + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn_pos : 0 < n := by
    have : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.ceil ((8 * (q : ℝ)) / Δe) + 1)
      (le_trans (le_max_left _ _) hn)
    omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let k : ℕ := Nat.floor (x * (n : ℝ) / (q : ℝ))
  let w : ℕ := q * k
  have hw_le_real : (w : ℝ) ≤ x * (n : ℝ) := by
    have h1 : (k : ℝ) ≤ x * (n : ℝ) / (q : ℝ) := Nat.floor_le (by positivity)
    have h2 : (k : ℝ) * (q : ℝ) ≤ x * (n : ℝ) := (le_div_iff₀ hq_rpos).mp h1
    dsimp [w]; push_cast; linarith
  have hw_gt_real : x * (n : ℝ) - (q : ℝ) < (w : ℝ) := by
    have h1 : x * (n : ℝ) / (q : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : x * (n : ℝ) < ((k : ℝ) + 1) * (q : ℝ) := (div_lt_iff₀ hq_rpos).mp h1
    dsimp [w]; push_cast; linarith
  have h4w_le_n : 4 * w ≤ n := by
    have h1 : (4 * w : ℝ) ≤ (n : ℝ) := by
      have h4x : 4 * x = t := by dsimp [x]; ring
      nlinarith only [hw_le_real, ht_lt1, hn_real, h4x]
    exact_mod_cast h1
  refine ⟨symBfGraph n w q p, symBfGraph_cliqueFree_four n w q p, ?_, ?_⟩
  · -- Edge count: `e(G) = 4 * (n - 4w) * w + 2 * (p / q) * w^2 > n^2 / 4`.
    rw [edgeSet_ncard_eq_card_edgeFinset]
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (symBfGraph n w q p)
    have hsum := symBfGraph_sum_degrees h4w_le_n hq_pos hp_le_q
    have he_eq : ((symBfGraph n w q p).edgeFinset.card : ℝ) =
        4 * ((n : ℝ) - 4 * (w : ℝ)) * (w : ℝ) + 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) ^ 2 := by
      have hnat : 2 * (symBfGraph n w q p).edgeFinset.card =
          8 * (n - 4 * w) * w + 4 * p * q * k ^ 2 := by
        rw [← hhand]
        exact hsum
      have hcast : (2 : ℝ) * ((symBfGraph n w q p).edgeFinset.card : ℝ) =
          8 * ((n : ℝ) - 4 * (w : ℝ)) * (w : ℝ) + 4 * (p : ℝ) * (q : ℝ) * (k : ℝ) ^ 2 := by
        have h1 : ((2 * (symBfGraph n w q p).edgeFinset.card : ℕ) : ℝ) =
            ((8 * (n - 4 * w) * w + 4 * p * q * k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub h4w_le_n] at h1
        exact h1
      have hw_cast : (w : ℝ) = (q : ℝ) * (k : ℝ) := by dsimp [w]; push_cast; ring
      rw [hw_cast] at hcast ⊢
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_rpos
      field_simp at hcast ⊢
      linarith
    rw [he_eq]
    -- Compare with `(4 a x + 2 (p/q) x^2) * n^2 ≥ (1/4 + Δe) * n^2`.
    have hq_bound : 8 * (q : ℝ) < Δe * (n : ℝ) := by
      have h1 : (Nat.ceil ((8 * (q : ℝ)) / Δe) : ℝ) < (n : ℝ) := by
        have : Nat.ceil ((8 * (q : ℝ)) / Δe) + 1 ≤ n := le_trans (le_max_left _ _) hn
        have : (Nat.ceil ((8 * (q : ℝ)) / Δe) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      linarith only [(div_lt_iff₀ hΔe_pos).mp (lt_of_le_of_lt (Nat.le_ceil _) h1)]
    have hn_gt_q : (q : ℝ) < x * (n : ℝ) := by
      have hx_le : x < 1 := by dsimp [x]; linarith only [ht_lt1]
      have hδx : Δe < x := by dsimp [Δe]; nlinarith only [hδ_le_half, hx_pos, hx_le]
      nlinarith only [hq_bound, hδx, hn_real, hq_rpos]
    have hw_nonneg : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
    let u : ℝ := x * (n : ℝ) - (w : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hw_le_real]
    have huq : u < (q : ℝ) := by dsimp [u]; linarith only [hw_gt_real]
    have hw_eq : (w : ℝ) = x * (n : ℝ) - u := by dsimp [u]; ring
    have h4x_eq : 4 * x = 1 - a := by dsimp [a, x]; ring
    have hlead : 1 / 4 + Δe ≤ 4 * a * x + 2 * ((p : ℝ) / (q : ℝ)) * x ^ 2 := by
      dsimp [Δe]
      nlinarith only [hedge_id, hp_lb, sq_nonneg x]
    have h1 : 4 * ((n : ℝ) - 4 * (w : ℝ)) * (w : ℝ) =
        4 * a * x * (n : ℝ) ^ 2 - 4 * (a - 4 * x) * u * (n : ℝ) - 16 * u ^ 2 := by
      rw [hw_eq]; dsimp [a, x]; ring
    have h2 : 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) ^ 2 ≥
        2 * ((p : ℝ) / (q : ℝ)) * x ^ 2 * (n : ℝ) ^ 2 - 4 * ((p : ℝ) / (q : ℝ)) * x * u * (n : ℝ) := by
      rw [hw_eq]
      have hpq_nonneg : 0 ≤ (p : ℝ) / (q : ℝ) := by positivity
      nlinarith only [sq_nonneg u, hpq_nonneg]
    -- Bound the error `4(a - 4x) u n + 16 u^2 + 4 (p/q) x u n ≤ 8 q n`!
    have herr : 4 * (a - 4 * x) * u * (n : ℝ) + 16 * u ^ 2 +
        4 * ((p : ℝ) / (q : ℝ)) * x * u * (n : ℝ) ≤ 8 * (q : ℝ) * (n : ℝ) := by
      have ha4x : a - 4 * x ≤ 1 := by dsimp [a, x]; linarith only [ht_pos]
      have hpq1 : (p : ℝ) / (q : ℝ) ≤ 1 := by linarith only [hp_ub, hp₀_lt_fifth, hδ_le_half]
      have h16u : 16 * u ≤ 16 * x * (n : ℝ) := by linarith only [huq, hn_gt_q]
      have h16x : 16 * x ≤ 4 := by dsimp [x]; linarith only [ht_lt1]
      have h4pqx : 4 * ((p : ℝ) / (q : ℝ)) * x ≤ 1 := by
        nlinarith only [hpq1, h16x, hx_pos]
      have hun_nonneg : 0 ≤ u * (n : ℝ) := mul_nonneg hu0 (le_of_lt hn_real)
      have hterm1 : 4 * (a - 4 * x) * u * (n : ℝ) ≤ 4 * u * (n : ℝ) := by
        nlinarith only [ha4x, hun_nonneg]
      have hterm2 : 16 * u ^ 2 ≤ 4 * u * (n : ℝ) := by
        have h16un : 16 * u ≤ 4 * (n : ℝ) := by nlinarith only [h16u, h16x, hn_real]
        nlinarith only [h16un, hu0]
      have hterm3 : 4 * ((p : ℝ) / (q : ℝ)) * x * u * (n : ℝ) ≤ u * (n : ℝ) := by
        nlinarith only [h4pqx, hun_nonneg]
      -- Wait: `4 + 4 + 1 = 9`, whereas `a - 4x = 1 - 2t ≤ 1 - 1 = 0`! Indeed `2t = 2/√3 > 1` so `a - 4x < 0`!
      have ha4x_neg : a - 4 * x ≤ 0 := by
        have ht_gt_half : 1 / 2 < t := by dsimp [t]; rw [lt_div_iff₀ hr3_pos]; linarith only [hr3_lt2]
        dsimp [a, x]; linarith only [ht_gt_half]
      have hterm1' : 4 * (a - 4 * x) * u * (n : ℝ) ≤ 0 := by nlinarith only [ha4x_neg, hun_nonneg]
      nlinarith only [hterm1', hterm2, hterm3, huq, hn_real]
    have hmain_lb : (1 / 4 + Δe) * (n : ℝ) ^ 2 - 8 * (q : ℝ) * (n : ℝ) ≤
        4 * ((n : ℝ) - 4 * (w : ℝ)) * (w : ℝ) + 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) ^ 2 := by
      have hlead_n2 : (1 / 4 + Δe) * (n : ℝ) ^ 2 ≤
          4 * a * x * (n : ℝ) ^ 2 + 2 * ((p : ℝ) / (q : ℝ)) * x ^ 2 * (n : ℝ) ^ 2 := by
        nlinarith only [hlead, sq_nonneg (n : ℝ)]
      linarith only [h1, h2, herr, hlead_n2]
    have hsurplus : 8 * (q : ℝ) * (n : ℝ) < Δe * (n : ℝ) ^ 2 := by
      nlinarith only [hq_bound, hn_real]
    linarith only [hmain_lb, hsurplus]
  · -- Triangle `JoinedToTwo` bound: `|Y| ≤ (n - 4w) + 2 p k ≤ (2√3 - 3 + ε) * n`.
    intro T hT Y hY
    have hcard := symBfGraph_joinedToTwo_card_le h4w_le_n hq_pos hp_le_q hT hY
    have hcard_r : (Y.card : ℝ) ≤ ((n : ℝ) - 4 * (w : ℝ)) + 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) := by
      have h1 : (Y.card : ℝ) ≤ ((n - 4 * w : ℕ) : ℝ) + 2 * (p : ℝ) * (k : ℝ) := by
        exact_mod_cast hcard
      rw [Nat.cast_sub h4w_le_n] at h1
      have hw_cast : (w : ℝ) = (q : ℝ) * (k : ℝ) := by dsimp [w]; push_cast; ring
      have h2 : 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) = 2 * (p : ℝ) * (k : ℝ) := by
        rw [hw_cast]; field_simp
      push_cast at h1 ⊢
      linarith
    have h4q_bound : 4 * (q : ℝ) ≤ (ε / 4) * (n : ℝ) := by
      have h1 : (Nat.ceil ((16 * (q : ℝ)) / ε) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil ((16 * (q : ℝ)) / ε) ≤ n :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
        exact_mod_cast this
      have h2 : 16 * (q : ℝ) / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h1
      have h3 : 16 * (q : ℝ) ≤ ε * (n : ℝ) := by linarith only [(div_le_iff₀ hε).mp h2]
      linarith only [h3]
    have hmain : ((n : ℝ) - 4 * (w : ℝ)) + 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) ≤
        (a + 2 * (p₀ + 3 * δ / 4) * x) * (n : ℝ) + 4 * (q : ℝ) := by
      have h1 : (n : ℝ) - 4 * (w : ℝ) ≤ a * (n : ℝ) + 4 * (q : ℝ) := by
        have h4x : 4 * x = 1 - a := by dsimp [a, x]; ring
        nlinarith only [hw_gt_real, h4x]
      have h2 : 2 * ((p : ℝ) / (q : ℝ)) * (w : ℝ) ≤ 2 * (p₀ + 3 * δ / 4) * x * (n : ℝ) := by
        have h3 : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
        have h4 : 0 ≤ p₀ + 3 * δ / 4 := by positivity
        nlinarith only [hp_ub, hw_le_real, h3, h4]
      linarith only [h1, h2]
    have hcoeff : a + 2 * (p₀ + 3 * δ / 4) * x ≤ 2 * r3 - 3 + 3 * ε / 4 := by
      have hsplit : a + 2 * (p₀ + 3 * δ / 4) * x = (a + 2 * p₀ * x) + 3 / 8 * (δ * t) := by
        dsimp only [x]; ring
      linarith only [hsplit, hY_id, hδ_le_eps, hε]
    have hfinal : (a + 2 * (p₀ + 3 * δ / 4) * x) * (n : ℝ) + 4 * (q : ℝ) ≤
        (2 * r3 - 3 + ε) * (n : ℝ) := by
      nlinarith only [hcoeff, h4q_bound, hn_real]
    exact le_trans hcard_r (le_trans hmain hfinal)

/-! ### Part 3: Edwards (1977) / Khadžiivanov–Nikiforov (1979) (`erdos_1034.variants.lower_bound`: `1/6`) -/

private noncomputable def darts {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => G.Adj p.1 p.2)

private noncomputable def dartsIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (darts G).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)

private noncomputable def triples {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)

private noncomputable def commonNb {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Finset (Fin n) :=
  G.neighborFinset u ∩ G.neighborFinset v

private lemma card_darts_eq_sum_degrees {n : ℕ} (G : SimpleGraph (Fin n)) :
    (darts G).card = ∑ u : Fin n, G.degree u := by
  rw [darts]
  have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
      ∑ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
    simp only [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma card_darts_eq_twice_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (darts G).card = 2 * G.edgeFinset.card := by
  rw [card_darts_eq_sum_degrees, SimpleGraph.sum_degrees_eq_twice_card_edges]

private lemma sum_darts_degree_fst {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ p ∈ darts G, G.degree p.1 = ∑ u : Fin n, (G.degree u) ^ 2 := by
  rw [darts, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ∑ v : Fin n, (if G.Adj u v then G.degree u else 0) =
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card * G.degree u := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [h1, sq]
  congr 1
  rw [SimpleGraph.degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma sum_darts_degree_snd {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ p ∈ darts G, G.degree p.2 = ∑ u : Fin n, (G.degree u) ^ 2 := by
  have hbij : ∑ p ∈ darts G, G.degree p.2 = ∑ p ∈ darts G, G.degree p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [darts, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [darts, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro _ _; rfl
  rw [hbij, sum_darts_degree_fst]

private lemma card_triples_eq_sum_commonNb {n : ℕ} (G : SimpleGraph (Fin n)) :
    (triples G).card = ∑ p ∈ darts G, (commonNb G p.1 p.2).card := by
  rw [triples, darts]
  simp only [Finset.card_filter]
  rw [Finset.sum_filter]
  have h1 : ∑ t : Fin n × Fin n × Fin n,
      (if G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2 then 1 else 0) =
      ∑ p : Fin n × Fin n, ∑ w : Fin n,
      (if G.Adj p.1 p.2 ∧ G.Adj p.2 w ∧ G.Adj p.1 w then 1 else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : G.Adj p.1 p.2
  · simp only [hp, true_and, ↓reduceIte]
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, commonNb, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    tauto
  · simp [hp]

private lemma sum_dartsIn_nb {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ x : Fin n, (dartsIn G (G.neighborFinset x)).card = (triples G).card := by
  rw [card_triples_eq_sum_commonNb]
  simp only [dartsIn, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, commonNb, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

private lemma sum_dartsIn_compl_nb {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ x : Fin n, (dartsIn G (G.neighborFinset x)ᶜ).card + 2 * ∑ v : Fin n, (G.degree v) ^ 2 =
      n * (darts G).card + (triples G).card := by
  have h1 : ∑ x : Fin n, (dartsIn G (G.neighborFinset x)ᶜ).card =
      ∑ p ∈ darts G, ((G.neighborFinset p.1 ∪ G.neighborFinset p.2)ᶜ).card := by
    simp only [dartsIn, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_union,
      SimpleGraph.mem_neighborFinset, not_or]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩,
           fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩⟩
  have h2 : 2 * ∑ v : Fin n, (G.degree v) ^ 2 =
      ∑ p ∈ darts G, (G.degree p.1 + G.degree p.2) := by
    rw [Finset.sum_add_distrib, sum_darts_degree_fst, sum_darts_degree_snd, two_mul]
  have h3 : n * (darts G).card + (triples G).card =
      ∑ p ∈ darts G, (n + (commonNb G p.1 p.2).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, card_triples_eq_sum_commonNb]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcompl := Finset.card_compl_add_card (G.neighborFinset p.1 ∪ G.neighborFinset p.2)
  have hunion := Finset.card_union_add_card_inter (G.neighborFinset p.1) (G.neighborFinset p.2)
  simp only [Fintype.card_fin] at hcompl
  change ((G.neighborFinset p.1 ∪ G.neighborFinset p.2)ᶜ).card +
      ((G.neighborFinset p.1).card + (G.neighborFinset p.2).card) =
      n + (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
  omega

/-- Edwards (1977) / Khadžiivanov–Nikiforov (1979): every graph on `n` vertices with `> n^2 / 4`
edges contains an edge with strictly more than `n / 6` common neighbors (`n < 6 * |N(u) ∩ N(v)|`). -/
private lemma edwards_book_gt_sixth {n : ℕ} (G : SimpleGraph (Fin n))
    (hedges : n ^ 2 < 4 * G.edgeFinset.card) :
    ∃ u v : Fin n, G.Adj u v ∧ n < 6 * (commonNb G u v).card := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have he0 : G.edgeFinset.card = 0 := by
      simp [Finset.eq_empty_of_isEmpty]
    omega
  have hdarts_eq : (darts G).card = 2 * G.edgeFinset.card := card_darts_eq_twice_edges G
  have hdarts_pos : 0 < (darts G).card := by omega
  have hcs : ((darts G).card) ^ 2 ≤ n * ∑ v : Fin n, (G.degree v) ^ 2 := by
    rw [card_darts_eq_sum_degrees]
    have hcs_z : ((∑ v : Fin n, (G.degree v : ℤ))) ^ 2 ≤
        (n : ℤ) * ∑ v : Fin n, ((G.degree v : ℤ)) ^ 2 := by
      simpa [Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun v => (G.degree v : ℤ)))
    exact_mod_cast hcs_z
  have htotal :
      ∑ x : Fin n, ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card) +
        2 * ∑ v : Fin n, (G.degree v) ^ 2 =
      n * (darts G).card + 2 * (triples G).card := by
    rw [Finset.sum_add_distrib, sum_dartsIn_nb]
    have hcomp := sum_dartsIn_compl_nb G
    omega
  have hsum_lt :
      ∑ x : Fin n, ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card) <
        2 * (triples G).card := by
    have hmul :
        n * (∑ x : Fin n, ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card)) +
          2 * (n * ∑ v : Fin n, (G.degree v) ^ 2) =
        n ^ 2 * (darts G).card + 2 * n * (triples G).card := by
      have := congrArg (fun z => n * z) htotal
      linarith
    have hstrict : n ^ 2 * (darts G).card < 2 * ((darts G).card) ^ 2 := by
      have h1 : n ^ 2 < 2 * (darts G).card := by omega
      nlinarith
    have hlt_n :
        n * (∑ x : Fin n, ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card)) <
          n * (2 * (triples G).card) := by
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt_n
  -- By pigeonhole over `x : Fin n`, some vertex `x` beats the average.
  have hex_x : ∃ x : Fin n,
      n * ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card) <
        2 * (triples G).card := by
    by_contra hall
    push Not at hall
    have hge : ∑ x : Fin n, (2 * (triples G).card) ≤
        ∑ x : Fin n, (n * ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card)) :=
      Finset.sum_le_sum (fun x _ => hall x)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum] at hge
    have : 2 * (triples G).card ≤
        ∑ x : Fin n, ((dartsIn G (G.neighborFinset x)).card + (dartsIn G (G.neighborFinset x)ᶜ).card) :=
      Nat.le_of_mul_le_mul_left hge hn_pos
    omega
  obtain ⟨x, hx⟩ := hex_x
  -- Suppose for contradiction every edge has `6 * |commonNb| ≤ n`.
  by_contra hno
  push Not at hno
  let A : Finset (Fin n) := G.neighborFinset x
  let B : Finset (Fin n) := Aᶜ
  let mono : Finset (Fin n × Fin n) := dartsIn G A ∪ dartsIn G B
  have hmono_disj : Disjoint (dartsIn G A) (dartsIn G B) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (Finset.mem_filter.mp h1).2.1
    have hb := (Finset.mem_filter.mp h2).2.1
    exact (Finset.mem_compl.mp hb) ha
  have hmono_card : mono.card = (dartsIn G A).card + (dartsIn G B).card :=
    Finset.card_union_of_disjoint hmono_disj
  let K1 : Finset (Fin n × Fin n × Fin n) :=
    (triples G).filter (fun t => (t.1, t.2.1) ∈ mono)
  let K2 : Finset (Fin n × Fin n × Fin n) :=
    (triples G).filter (fun t => (t.2.1, t.2.2) ∈ mono)
  let K3 : Finset (Fin n × Fin n × Fin n) :=
    (triples G).filter (fun t => (t.2.2, t.1) ∈ mono)
  -- Every ordered triangle has at least one monochromatic edge in `(A, B)`.
  have hcover : triples G ⊆ K1 ∪ (K2 ∪ K3) := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    simp only [Finset.mem_union, K1, K2, K3, Finset.mem_filter, ht, true_and, mono, dartsIn, darts,
      Finset.mem_univ, B, Finset.mem_compl]
    by_cases h1 : t.1 ∈ A <;> by_cases h2 : t.2.1 ∈ A <;> by_cases h3 : t.2.2 ∈ A
    · left; left; exact ⟨ht'.1, h1, h2⟩
    · left; left; exact ⟨ht'.1, h1, h2⟩
    · right; right; left; exact ⟨ht'.2.2.symm, h3, h1⟩
    · right; left; right; exact ⟨ht'.2.1, h2, h3⟩
    · right; left; left; exact ⟨ht'.2.1, h2, h3⟩
    · right; right; right; exact ⟨ht'.2.2.symm, h3, h1⟩
    · left; right; exact ⟨ht'.1, h1, h2⟩
    · left; right; exact ⟨ht'.1, h1, h2⟩
  -- By cyclic symmetry of ordered triangles, `K2.card = K1.card` and `K3.card = K1.card`.
  have hK2_eq : K2.card = K1.card := by
    refine Finset.card_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
    · intro t ht
      simp only [K1, K2, triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨⟨ht.1.2.1, ht.1.2.2.symm, ht.1.1.symm⟩, ht.2⟩
    · intro t₁ _ t₂ _ hEq
      have h1 : t₁.2.1 = t₂.2.1 := congrArg (fun z => z.1) hEq
      have h2 : t₁.2.2 = t₂.2.2 := congrArg (fun z => z.2.1) hEq
      have h3 : t₁.1 = t₂.1 := congrArg (fun z => z.2.2) hEq
      exact Prod.ext h3 (Prod.ext h1 h2)
    · intro t ht
      refine ⟨(t.2.2, t.1, t.2.1), ?_, rfl⟩
      simp only [K1, K2, triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨⟨ht.1.2.2.symm, ht.1.1, ht.1.2.1.symm⟩, ht.2⟩
  have hK3_eq : K3.card = K1.card := by
    refine Finset.card_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_
    · intro t ht
      simp only [K1, K3, triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨⟨ht.1.2.2.symm, ht.1.1, ht.1.2.1.symm⟩, ht.2⟩
    · intro t₁ _ t₂ _ hEq
      have h1 : t₁.2.2 = t₂.2.2 := congrArg (fun z => z.1) hEq
      have h2 : t₁.1 = t₂.1 := congrArg (fun z => z.2.1) hEq
      have h3 : t₁.2.1 = t₂.2.1 := congrArg (fun z => z.2.2) hEq
      exact Prod.ext h2 (Prod.ext h3 h1)
    · intro t ht
      refine ⟨(t.2.1, t.2.2, t.1), ?_, rfl⟩
      simp only [K1, K3, triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨⟨ht.1.2.1, ht.1.2.2.symm, ht.1.1.symm⟩, ht.2⟩
  -- Count `K1` by fiber over `(t.1, t.2.1) ∈ mono`.
  have hK1_eq : K1.card = ∑ p ∈ mono, (commonNb G p.1 p.2).card := by
    have hsub : mono ⊆ darts G := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).1
    have hmaps : ∀ t ∈ K1, (t.1, t.2.1) ∈ mono := fun t ht => (Finset.mem_filter.mp ht).2
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp (hsub hp)).2
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_bij (fun t _ => t.2.2) ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have htri := (Finset.mem_filter.mp (Finset.mem_filter.mp ht'.1).1).2
      have hpeq := ht'.2
      have hp1 : t.1 = p.1 := congrArg Prod.fst hpeq
      have hp2 : t.2.1 = p.2 := congrArg Prod.snd hpeq
      rw [hp1, hp2] at htri
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G p.1 t.2.2).mpr htri.2.2,
        (SimpleGraph.mem_neighborFinset G p.2 t.2.2).mpr htri.2.1⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      have hp₁ := (Finset.mem_filter.mp ht₁).2
      have hp₂ := (Finset.mem_filter.mp ht₂).2
      exact Prod.ext ((congrArg Prod.fst hp₁).trans (congrArg Prod.fst hp₂).symm)
        (Prod.ext ((congrArg Prod.snd hp₁).trans (congrArg Prod.snd hp₂).symm) hEq)
    · intro w hw
      have hw' := Finset.mem_inter.mp hw
      refine ⟨(p.1, p.2, w), ?_, rfl⟩
      simp only [Finset.mem_filter, K1, triples, Finset.mem_univ, true_and, hp, and_true]
      exact ⟨hpadj, (SimpleGraph.mem_neighborFinset G p.2 w).mp hw'.2,
        (SimpleGraph.mem_neighborFinset G p.1 w).mp hw'.1⟩
  have h6K1_le : 6 * K1.card ≤ n * mono.card := by
    rw [hK1_eq, Finset.mul_sum]
    calc ∑ p ∈ mono, 6 * (commonNb G p.1 p.2).card
        ≤ ∑ _p ∈ mono, n := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpadj : G.Adj p.1 p.2 := by
            rcases Finset.mem_union.mp hp with h | h <;>
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          exact hno p.1 p.2 hpadj
      _ = n * mono.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have htri_le : (triples G).card ≤ 3 * K1.card := by
    calc (triples G).card
        ≤ (K1 ∪ (K2 ∪ K3)).card := Finset.card_le_card hcover
      _ ≤ K1.card + (K2 ∪ K3).card := Finset.card_union_le _ _
      _ ≤ K1.card + (K2.card + K3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = 3 * K1.card := by rw [hK2_eq, hK3_eq]; ring
  rw [← hmono_card] at hx
  omega

/--
Every graph with `n` vertices and `> n^2 / 4` edges contains a triangle `T` and a set `Y` of at
least `(1 / 6 - ε) * n` vertices each joined to at least two vertices of `T`.
-/
theorem erdos_1034.variants.lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) →
        ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
          JoinedToTwo G T Y ∧ (1 / 6 - ε) * (n : ℝ) ≤ (Y.card : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn G hedge
  rw [edgeSet_ncard_eq_card_edgeFinset] at hedge
  have hnat : n ^ 2 < 4 * G.edgeFinset.card := by
    have h1 : ((n ^ 2 : ℕ) : ℝ) < ((4 * G.edgeFinset.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  obtain ⟨u, v, huv, hbook⟩ := edwards_book_gt_sixth G hnat
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hnb_pos : 0 < (commonNb G u v).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hnb_pos
  have hwu : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
  have hwv : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).2
  have hne_uw : u ≠ w := G.ne_of_adj hwu
  have hne_vw : v ≠ w := G.ne_of_adj hwv
  refine ⟨{u, v, w}, ?_, commonNb G u v, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact hwu
      · exact huv.symm
      · exact absurd rfl hab
      · exact hwv
      · exact hwu.symm
      · exact hwv.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_uw]),
          Finset.card_insert_of_notMem (by simp [hne_vw]),
          Finset.card_singleton]
  · intro y hy
    have hy' := Finset.mem_inter.mp hy
    refine ⟨u, by simp, v, by simp, hne_uv,
      ((SimpleGraph.mem_neighborFinset G u y).mp hy'.1).symm,
      ((SimpleGraph.mem_neighborFinset G v y).mp hy'.2).symm⟩
  · have hbook_r : (n : ℝ) < 6 * ((commonNb G u v).card : ℝ) := by exact_mod_cast hbook
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

end Erdos1034

#print axioms Erdos1034.erdos_1034.variants.upper_bound
#print axioms Erdos1034.erdos_1034.variants.k4_free

#print axioms Erdos1034.erdos_1034.variants.lower_bound
