import Mathlib

/-!
# Verified Bridge: `FormalConjectures/ErdosProblems/629.lean`
(`Erdos629.erdos_629.variants.property_b` and `Erdos629.erdos_629.variants.ert_bounds`)

Proves two unlinked `research solved` theorems of Erdős, Rubin, and Taylor [ERT80, p. 129]:
1. `Erdos629.erdos_629.variants.property_b`: for all `k ≥ 2`,
   `m(k) ≤ n(k) ≤ 2 * m(k)`, where `m(k) = (Hypergraph.minChromaticEdges k 3).toNat` is the
   minimum number of edges in a `k`-uniform 3-chromatic hypergraph (minimum `k`-uniform family
   without Property B) and `n(k)` is the minimum vertex count of a bipartite graph with list
   chromatic number `> k`.
2. `Erdos629.erdos_629.variants.ert_bounds`: for all `k ≥ 1`,
   `2^(k - 1) < n(k) < k^2 * 2^(k + 2)`.

- **Target**: `FormalConjectures/ErdosProblems/629.lean` (`@[category research solved, AMS 5]`,
  UNLINKED; live-verified ZERO open PRs cover `property_b` or `ert_bounds` — PR `#8294` only
  touches `n_two`).
- **Axioms**: strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `native_decide`.
-/

open SimpleGraph Finset

-- ============================================================================
-- Verbatim definitions from FormalConjecturesForMathlib
-- ============================================================================

section VerbatimDefs

namespace SimpleGraph

def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

namespace Finset

variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

end VerbatimDefs

namespace Erdos629

/-- Verbatim definition from `FormalConjectures/ErdosProblems/629.lean`. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

/-- Verbatim API lemma from `FormalConjectures/ErdosProblems/629.lean`. -/
theorem n_le {k m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Colorable 2)
    (hk : k < G.listChromaticNumber) : n k ≤ m :=
  Nat.sInf_le ⟨G, hG, hk⟩

-- ============================================================================
-- Section 1: Basic API for Choosability & Hypergraph Coloring
-- ============================================================================

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma isKChoosable_mono {V : Type*} {G : SimpleGraph V} {j k : ℕ}
    (hjk : j ≤ k) (hj : G.IsKChoosable j) : G.IsKChoosable k := by
  intro L hL
  have hsub : ∀ v, ∃ s ⊆ L v, s.card = j := fun v =>
    Finset.exists_subset_card_eq (by rw [hL v]; exact hjk)
  choose L' hL'sub hL'card using hsub
  obtain ⟨C, hC⟩ := hj L' hL'card
  exact ⟨C, fun v => hL'sub v (hC v)⟩

private lemma isKChoosable_fin_card {m : ℕ} (G : SimpleGraph (Fin m)) : G.IsKChoosable m := by
  intro L hL
  have hrec : ∀ t (ht : t ≤ m), ∃ f : Fin t → ℕ,
      (∀ i : Fin t, f i ∈ L ⟨i.1, lt_of_lt_of_le i.2 ht⟩) ∧ Function.Injective f := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ t ih =>
      intro ht
      obtain ⟨f, hf_mem, hf_inj⟩ := ih (Nat.le_of_succ_le ht)
      let used : Finset ℕ := Finset.univ.image f
      have hcard_used : used.card ≤ t := by
        calc used.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
          _ = t := Fintype.card_fin t
      have hlt : used.card < (L ⟨t, ht⟩).card := by rw [hL]; omega
      obtain ⟨c, hcL, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨fun i => if h : i.1 < t then f ⟨i.1, h⟩ else c, ?_, ?_⟩
      · intro i
        by_cases h : i.1 < t
        · simp only [h, ↓reduceDIte]
          exact hf_mem ⟨i.1, h⟩
        · have hi : i.1 = t := by omega
          simp only [h, ↓reduceDIte]
          have hfin : (⟨i.1, lt_of_lt_of_le i.2 ht⟩ : Fin m) = ⟨t, ht⟩ := Fin.ext hi
          rw [hfin]
          exact hcL
      · intro i j hij
        by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
        · simp only [hi, hj, ↓reduceDIte] at hij
          have heq : (⟨i.1, hi⟩ : Fin t) = ⟨j.1, hj⟩ := hf_inj hij
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hmem : c ∈ used := hij ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨i.1, hi⟩ : Fin t))
          exact (hc_not hmem).elim
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hmem : c ∈ used := hij.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨j.1, hj⟩ : Fin t))
          exact (hc_not hmem).elim
        · exact Fin.ext (by omega)
  obtain ⟨f, hf_mem, hf_inj⟩ := hrec m le_rfl
  exact ⟨Coloring.mk f (fun hab heq => G.ne_of_adj hab (hf_inj heq)), fun v => hf_mem v⟩

private lemma lt_listChromaticNumber_of_not_isKChoosable {m k : ℕ}
    (G : SimpleGraph (Fin m)) (hnot : ¬ G.IsKChoosable k) :
    k < G.listChromaticNumber := by
  have hne : {j : ℕ | G.IsKChoosable j}.Nonempty := ⟨m, isKChoosable_fin_card G⟩
  by_contra hle
  push Not at hle
  have hmem : G.listChromaticNumber ∈ {j : ℕ | G.IsKChoosable j} := Nat.sInf_mem hne
  exact hnot (isKChoosable_mono hle hmem)

private lemma hypergraphColorable_mono {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {j k : ℕ} (hjk : j ≤ k) (hj : H.HypergraphColorable j) :
    H.HypergraphColorable k := by
  obtain ⟨c, hc⟩ := hj
  refine ⟨fun v => Fin.castLE hjk (c v), fun e he => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
  exact ⟨x, hx, y, hy, fun h => hxy (Fin.castLE_injective hjk h)⟩

private lemma hypergraphColorable_empty {V : Type*} [DecidableEq V] (k : ℕ) (hk : 0 < k) :
    (∅ : Finset (Finset V)).HypergraphColorable k :=
  ⟨fun _ => ⟨0, hk⟩, fun _ he => (Finset.notMem_empty _ he).elim⟩

/-- Any non-2-colorable `k`-uniform hypergraph (`k ≥ 2`) contains a 3-chromatic sub-hypergraph. -/
private lemma exists_sub_hasChromaticThree {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {k : ℕ} (hk : 2 ≤ k)
    (hunif : H.IsUniform k) (hnot2 : ¬ H.HypergraphColorable 2) :
    ∃ H' ⊆ H, H'.IsUniform k ∧ H'.HasHypergraphChromaticNumber 3 := by
  classical
  let P : ℕ → Prop := fun s => ∃ H' ⊆ H, H'.card = s ∧ ¬ H'.HypergraphColorable 2
  have hP : ∃ s, P s := ⟨H.card, H, Subset.rfl, rfl, hnot2⟩
  let s₀ := Nat.find hP
  obtain ⟨H', hH'sub, hH'card, hH'not2⟩ := Nat.find_spec hP
  have hH'unif : H'.IsUniform k := fun e he => hunif e (hH'sub he)
  have hH'ne : H'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hH'not2 (hypergraphColorable_empty 2 (by omega))
  obtain ⟨e₀, he₀⟩ := hH'ne
  have h2col : (H'.erase e₀).HypergraphColorable 2 := by
    by_contra hnot
    have hlt : (H'.erase e₀).card < s₀ := by
      rw [Finset.card_erase_of_mem he₀, hH'card]
      have : 0 < H'.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
      omega
    exact Nat.find_min hP hlt ⟨H'.erase e₀, (Finset.erase_subset e₀ H').trans hH'sub, rfl, hnot⟩
  obtain ⟨c, hc⟩ := h2col
  have he₀_card : 2 ≤ e₀.card := by rw [hH'unif e₀ he₀]; exact hk
  obtain ⟨v₀, hv₀, v₁, hv₁, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < e₀.card)
  let c' : V → Fin 3 := fun v => if v = v₀ then ⟨2, by omega⟩ else Fin.castLE (by omega) (c v)
  have h3col : H'.HypergraphColorable 3 := by
    refine ⟨c', fun e he => ?_⟩
    by_cases heq : e = e₀
    · subst heq
      refine ⟨v₀, hv₀, v₁, hv₁, ?_⟩
      simp only [c', ↓reduceIte, hvne.symm]
      intro h
      have hval : (2 : ℕ) = (c v₁).1 := by simpa using congrArg Fin.val h
      have := (c v₁).2
      omega
    · obtain ⟨x, hx, y, hy, hxy⟩ := hc e (Finset.mem_erase.mpr ⟨heq, he⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      dsimp only [c']
      by_cases hx0 : x = v₀ <;> by_cases hy0 : y = v₀
      · subst hx0; subst hy0; exact (hxy rfl).elim
      · simp only [hx0, hy0, ↓reduceIte]
        intro h
        have hval : (2 : ℕ) = (c y).1 := by simpa using congrArg Fin.val h
        have := (c y).2
        omega
      · simp only [hx0, hy0, ↓reduceIte]
        intro h
        have hval : (c x).1 = 2 := by simpa using congrArg Fin.val h
        have := (c x).2
        omega
      · simp only [hx0, hy0, ↓reduceIte]
        intro h
        exact hxy (Fin.castLE_injective (by omega) h)
  refine ⟨H', hH'sub, hH'unif, h3col, fun j hj hjcol => ?_⟩
  exact hH'not2 (hypergraphColorable_mono (by omega : j ≤ 2) hjcol)

/-- Complete `k`-uniform hypergraph on `Fin (2 * k - 1)` is non-2-colorable (for `k ≥ 1`). -/
private lemma complete_not_two_colorable {k : ℕ} (hk : 1 ≤ k) :
    let H : Finset (Finset (Fin (2 * k - 1))) := Finset.univ.powersetCard k
    H.IsUniform k ∧ ¬ H.HypergraphColorable 2 := by
  intro H
  refine ⟨fun e he => (Finset.mem_powersetCard.mp he).2, ?_⟩
  rintro ⟨c, hc⟩
  let A0 := Finset.univ.filter (fun v : Fin (2 * k - 1) => c v = 0)
  let A1 := Finset.univ.filter (fun v : Fin (2 * k - 1) => c v = 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    have hv0 := (Finset.mem_filter.mp h0).2
    have hv1 := (Finset.mem_filter.mp h1).2
    rw [hv0] at hv1
    exact absurd hv1 (by decide)
  have hunion : A0 ∪ A1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A0, A1]
    exact fin2_eq_zero_or_one (c v)
  have hsum : A0.card + A1.card = 2 * k - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hbig : k ≤ A0.card ∨ k ≤ A1.card := by omega
  rcases hbig with h0 | h1
  · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h0
    have heH : e ∈ H := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e heH
    have hx0 := (Finset.mem_filter.mp (hesub hx)).2
    have hy0 := (Finset.mem_filter.mp (hesub hy)).2
    exact hxy (hx0.trans hy0.symm)
  · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h1
    have heH : e ∈ H := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e heH
    have hx1 := (Finset.mem_filter.mp (hesub hx)).2
    have hy1 := (Finset.mem_filter.mp (hesub hy)).2
    exact hxy (hx1.trans hy1.symm)

-- ============================================================================
-- Section 2: Reductions Between Bipartite Choosability and Hypergraph 2-Coloring
-- ============================================================================

/-- Any `k`-uniform non-2-colorable hypergraph with `m` edges yields a bipartite graph on `2 * m`
vertices that is not `k`-choosable. -/
private lemma exists_bipartite_of_not_two_colorable {k v : ℕ}
    {H : Finset (Finset (Fin v))} (hunif : H.IsUniform k) (hnot2 : ¬ H.HypergraphColorable 2) :
    ∃ G : SimpleGraph (Fin (2 * H.card)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  classical
  set m := H.card
  let G : SimpleGraph (Fin (2 * m)) :=
    { Adj := fun a b => (a.1 < m ∧ m ≤ b.1) ∨ (m ≤ a.1 ∧ b.1 < m)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun a h => by omega⟩ }
  have hG2 : G.Colorable 2 :=
    ⟨Coloring.mk (fun a => if a.1 < m then 0 else 1) (fun {a b} hab => by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp [ha, not_lt.mpr hb]
      · simp [not_lt.mpr ha, hb])⟩
  let eqv : Fin m ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let edgeOf : Fin m → Finset (Fin v) := fun i => (eqv i).1
  let L : Fin (2 * m) → Finset ℕ := fun a =>
    let idx : Fin m := if h : a.1 < m then ⟨a.1, h⟩ else ⟨a.1 - m, by omega⟩
    (edgeOf idx).image Fin.val
  have hLcard : ∀ a, (L a).card = k := by
    intro a
    dsimp only [L]
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    exact hunif _ (eqv _).2
  have hnotChoos : ¬ G.IsKChoosable k := by
    intro hch
    obtain ⟨C, hC⟩ := hch L hLcard
    let c : Fin v → Fin 2 := fun x =>
      if ∃ i : Fin m, C ⟨i.1, by omega⟩ = x.1 then 0 else 1
    apply hnot2
    refine ⟨c, fun e he => ?_⟩
    let i₀ : Fin m := eqv.symm ⟨e, he⟩
    have hi₀ : edgeOf i₀ = e := by
      dsimp only [edgeOf, i₀]
      simp
    let u : Fin (2 * m) := ⟨i₀.1, by omega⟩
    have hCu : C u ∈ (edgeOf i₀).image Fin.val := by
      have h1 := hC u
      dsimp only [L, u] at h1
      simp only [i₀.2, ↓reduceDIte] at h1
      exact h1
    rw [hi₀] at hCu
    obtain ⟨x, hx, hCx⟩ := Finset.mem_image.mp hCu
    have hcx : c x = 0 := by
      have hex : ∃ i : Fin m, C ⟨i.1, by omega⟩ = x.1 := ⟨i₀, hCx.symm⟩
      simp only [c, hex, ↓reduceIte]
    let w : Fin (2 * m) := ⟨i₀.1 + m, by omega⟩
    have hCw : C w ∈ (edgeOf i₀).image Fin.val := by
      have h1 := hC w
      dsimp only [L, w] at h1
      have hnotlt : ¬ (i₀.1 + m < m) := by omega
      simp only [hnotlt, ↓reduceDIte] at h1
      have hfin : (⟨i₀.1 + m - m, by omega⟩ : Fin m) = i₀ := by
        apply Fin.ext
        show i₀.1 + m - m = i₀.1
        omega
      rw [hfin] at h1
      exact h1
    rw [hi₀] at hCw
    obtain ⟨y, hy, hCy⟩ := Finset.mem_image.mp hCw
    have hcy : c y = 1 := by
      have hnex : ¬ ∃ i : Fin m, C ⟨i.1, by omega⟩ = y.1 := by
        rintro ⟨j, hj⟩
        have hadj : G.Adj ⟨j.1, by omega⟩ w := Or.inl ⟨j.2, by dsimp [w]; omega⟩
        exact C.valid hadj (hj.trans hCy)
      simp only [c, hnex, ↓reduceIte]
    exact ⟨x, hx, y, hy, by rw [hcx, hcy]; decide⟩
  exact ⟨G, hG2, lt_listChromaticNumber_of_not_isKChoosable G hnotChoos⟩

private lemma n_le_two_mul_of_not_two_colorable {k v : ℕ}
    {H : Finset (Finset (Fin v))} (hunif : H.IsUniform k) (hnot2 : ¬ H.HypergraphColorable 2) :
    n k ≤ 2 * H.card := by
  obtain ⟨G, hG2, hGlt⟩ := exists_bipartite_of_not_two_colorable hunif hnot2
  exact n_le G hG2 hGlt

/-- Nonemptiness of the defining set of `n k` for every `k ≥ 1`. -/
private lemma exists_bipartite_gt_k {k : ℕ} (hk : 1 ≤ k) :
    ∃ m, ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  have ⟨hunif, hnot2⟩ := complete_not_two_colorable hk
  obtain ⟨G, hG2, hGlt⟩ := exists_bipartite_of_not_two_colorable hunif hnot2
  exact ⟨_, G, hG2, hGlt⟩

/-- If every `k`-uniform hypergraph with `≤ m` edges is 2-colorable, then every bipartite graph on
`m` vertices is `k`-choosable. -/
private lemma isKChoosable_of_all_hypergraphs_two_colorable {k m : ℕ}
    (hall : ∀ (v : ℕ) (H : Finset (Finset (Fin v))),
      H.IsUniform k → H.card ≤ m → H.HypergraphColorable 2)
    (G : SimpleGraph (Fin m)) (hG : G.Colorable 2) :
    G.IsKChoosable k := by
  classical
  obtain ⟨col⟩ := hG
  intro L hL
  let U : Finset ℕ := Finset.univ.biUnion L
  let eqv : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let E : Fin m → Finset (Fin U.card) := fun a =>
    Finset.univ.filter (fun x : Fin U.card => (eqv x).1 ∈ L a)
  have hEcard : ∀ a, (E a).card = k := by
    intro a
    have hbij : (E a).image (fun x => (eqv x).1) = L a := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, E]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hy⟩
        refine ⟨eqv.symm ⟨y, hyU⟩, ?_, ?_⟩
        · simpa using hy
        · simp
    have hinj : Function.Injective (fun x : Fin U.card => (eqv x).1) :=
      Subtype.val_injective.comp eqv.injective
    rw [← hL a, ← hbij, Finset.card_image_of_injective _ hinj]
  let H : Finset (Finset (Fin U.card)) := Finset.univ.image E
  have hHunif : H.IsUniform k := by
    intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact hEcard a
  have hHcard : H.card ≤ m := by
    calc H.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Fintype.card_fin m
  obtain ⟨f, hf⟩ := hall U.card H hHunif hHcard
  have hpick : ∀ a : Fin m, ∃ x ∈ E a, f x = col a := by
    intro a
    obtain ⟨x, hx, y, hy, hxy⟩ := hf (E a) (Finset.mem_image_of_mem E (Finset.mem_univ a))
    by_cases hfx : f x = col a
    · exact ⟨x, hx, hfx⟩
    · refine ⟨y, hy, ?_⟩
      rcases fin2_eq_zero_or_one (col a) with hca | hca <;>
        rcases fin2_eq_zero_or_one (f x) with hfx' | hfx' <;>
        rcases fin2_eq_zero_or_one (f y) with hfy' | hfy' <;>
        simp_all
  choose xof hxof_mem hxof_col using hpick
  refine ⟨Coloring.mk (fun a => (eqv (xof a)).1) (fun {a b} hab heq => ?_), fun a => ?_⟩
  · have hxeq : xof a = xof b := eqv.injective (Subtype.ext heq)
    have hcol := (hxof_col a).symm.trans ((congrArg f hxeq).trans (hxof_col b))
    exact col.valid hab hcol
  · exact (Finset.mem_filter.mp (hxof_mem a)).2

-- ============================================================================
-- Section 3: Theorem 1 — `erdos_629.variants.property_b`
-- ============================================================================

private lemma minChromaticEdges_ne_top {k : ℕ} (hk : 2 ≤ k) :
    Hypergraph.minChromaticEdges k 3 ≠ ⊤ := by
  have ⟨hunif, hnot2⟩ := complete_not_two_colorable (by omega : 1 ≤ k)
  obtain ⟨H', _, hH'unif, hH'chr⟩ := exists_sub_hasChromaticThree hk hunif hnot2
  have hle : Hypergraph.minChromaticEdges k 3 ≤ (H'.card : ℕ∞) :=
    iInf_le_of_le (2 * k - 1) (iInf_le_of_le H' (iInf_le_of_le hH'unif (iInf_le_of_le hH'chr le_rfl)))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/--
**Erdős–Rubin–Taylor [ERT80, p. 129]**:
For every $k \ge 2$, $m(k) \le n(k) \le 2 m(k)$, where $m(k)$ is the minimum number of edges of a
$k$-uniform 3-chromatic hypergraph.
-/
theorem erdos_629.variants.property_b (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := by
  have hne_top : Hypergraph.minChromaticEdges k 3 ≠ ⊤ := minChromaticEdges_ne_top hk
  set M : ℕ := (Hypergraph.minChromaticEdges k 3).toNat
  have hM_eq : (M : ℕ∞) = Hypergraph.minChromaticEdges k 3 := ENat.natCast_toNat hne_top
  constructor
  · refine le_csInf (exists_bipartite_gt_k (by omega)) ?_
    rintro m ⟨G, hG2, hGlt⟩
    by_contra hlt
    push Not at hlt
    have hch : G.IsKChoosable k := by
      refine isKChoosable_of_all_hypergraphs_two_colorable (fun v H hunif hcard => ?_) G hG2
      by_contra hnot2
      obtain ⟨H', hH'sub, hH'unif, hH'chr⟩ := exists_sub_hasChromaticThree hk hunif hnot2
      have hle_enat : (M : ℕ∞) ≤ (H'.card : ℕ∞) := by
        rw [hM_eq]
        exact iInf_le_of_le v (iInf_le_of_le H' (iInf_le_of_le hH'unif (iInf_le_of_le hH'chr le_rfl)))
      have hle_nat : M ≤ H'.card := Nat.cast_le.mp hle_enat
      have hcard' : H'.card ≤ m := (Finset.card_le_card hH'sub).trans hcard
      omega
    have hle_chi : G.listChromaticNumber ≤ k := Nat.sInf_le hch
    omega
  · by_contra hgt
    push Not at hgt
    have hall_gt : ∀ (v : ℕ) (H : Finset (Finset (Fin v))),
        H.IsUniform k → H.HasHypergraphChromaticNumber 3 → ((M + 1 : ℕ) : ℕ∞) ≤ (H.card : ℕ∞) := by
      intro v H hunif hchr
      have hnot2 : ¬ H.HypergraphColorable 2 := hchr.2 2 (by omega)
      have hnle : n k ≤ 2 * H.card := n_le_two_mul_of_not_two_colorable hunif hnot2
      exact Nat.cast_le.mpr (by omega)
    have hle_inf : ((M + 1 : ℕ) : ℕ∞) ≤ Hypergraph.minChromaticEdges k 3 := by
      refine le_iInf fun v => le_iInf fun H => le_iInf fun hunif => le_iInf fun hchr => ?_
      exact hall_gt v H hunif hchr
    rw [← hM_eq] at hle_inf
    have : M + 1 ≤ M := Nat.cast_le.mp hle_inf
    omega

-- ============================================================================
-- Section 4: Theorem 2 — `erdos_629.variants.ert_bounds`
-- ============================================================================

/-- Number of 2-colorings of `Fin v` making a given `k`-subset `e` monochromatic is `2 * 2^(v - k)`. -/
private lemma card_monochromatic_colorings {v k : ℕ} (e : Finset (Fin v)) (he : e.card = k)
    (hk : 1 ≤ k) :
    (Finset.univ.filter (fun c : Fin v → Fin 2 =>
      ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card = 2 * 2 ^ (v - k) := by
  classical
  let A0 := Finset.univ.filter (fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = 0)
  let A1 := Finset.univ.filter (fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = 1)
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro c h0 h1
    obtain ⟨x, hx⟩ := hne
    have c0 := (Finset.mem_filter.mp h0).2 x hx
    have c1 := (Finset.mem_filter.mp h1).2 x hx
    rw [c0] at c1
    exact absurd c1 (by decide)
  have hunion : Finset.univ.filter (fun c : Fin v → Fin 2 =>
      ∀ x ∈ e, ∀ y ∈ e, c x = c y) = A0 ∪ A1 := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A0, A1]
    constructor
    · intro h
      obtain ⟨x₀, hx₀⟩ := hne
      rcases fin2_eq_zero_or_one (c x₀) with hc0 | hc0
      · exact Or.inl (fun x hx => (h x hx x₀ hx₀).trans hc0)
      · exact Or.inr (fun x hx => (h x hx x₀ hx₀).trans hc0)
    · rintro (h0 | h1) x hx y hy
      · rw [h0 x hx, h0 y hy]
      · rw [h1 x hx, h1 y hy]
  have hcard_const : ∀ b : Fin 2,
      (Finset.univ.filter (fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = b)).card = 2 ^ (v - k) := by
    intro b
    let S := Finset.univ.filter (fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = b)
    have hcard_compl : Fintype.card {x : Fin v // x ∉ e} = v - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, he]
    let f : ({x : Fin v // x ∉ e} → Fin 2) → (Fin v → Fin 2) :=
      fun g x => if h : x ∈ e then b else g ⟨x, h⟩
    have hf_inj : Function.Injective f := by
      intro g₁ g₂ h
      funext ⟨x, hx⟩
      have hx' := congrFun h x
      simp only [f, hx, ↓reduceDIte] at hx'
      exact hx'
    have hf_im : Finset.univ.image f = S := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
      constructor
      · rintro ⟨g, rfl⟩ x hx
        simp [f, hx]
      · intro hc
        refine ⟨fun x => c x.1, ?_⟩
        funext x
        by_cases hx : x ∈ e
        · simp [f, hx, hc x hx]
        · simp [f, hx]
    change S.card = 2 ^ (v - k)
    rw [← hf_im, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hcard_compl]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_const 0, hcard_const 1, two_mul]

/-- Every `k`-uniform hypergraph (`k ≥ 2`) with `≤ 2^(k - 1)` edges is 2-colorable. -/
private lemma two_colorable_of_card_le_two_pow {v k : ℕ} (hk : 2 ≤ k)
    (H : Finset (Finset (Fin v))) (hunif : H.IsUniform k) (hcard : H.card ≤ 2 ^ (k - 1)) :
    H.HypergraphColorable 2 := by
  classical
  by_cases hH0 : H.card = 0
  · rw [Finset.card_eq_zero.mp hH0]
    exact hypergraphColorable_empty 2 (by omega)
  by_cases hH1 : H.card = 1
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hH1
    have he2 : 1 < e.card := by rw [hunif e (Finset.mem_singleton_self e)]; omega
    obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp he2
    refine ⟨fun x => if x = x₀ then 0 else 1, fun e' he' => ?_⟩
    rw [Finset.mem_singleton.mp he']
    exact ⟨x₀, hx₀, x₁, hx₁, by simp [hne.symm]⟩
  have hH2 : 2 ≤ H.card := by omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hkv : k ≤ v := by
    have := Finset.card_le_univ e₀
    rw [hunif e₀ he₀, Fintype.card_fin] at this
    exact this
  let c0 : Fin v → Fin 2 := fun _ => 0
  let bad : Finset (Fin v) → Finset (Fin v → Fin 2) := fun e =>
    Finset.univ.filter (fun c : Fin v → Fin 2 => ∀ x ∈ e, ∀ y ∈ e, c x = c y)
  let bad' : Finset (Fin v) → Finset (Fin v → Fin 2) := fun e => (bad e).erase c0
  have hc0_mem : ∀ e ∈ H, c0 ∈ bad e := fun e _ => by simp [bad, c0]
  have hbad'_card : ∀ e ∈ H, (bad' e).card = 2 * 2 ^ (v - k) - 1 := by
    intro e he
    dsimp only [bad']
    rw [Finset.card_erase_of_mem (hc0_mem e he),
      card_monochromatic_colorings e (hunif e he) (by omega)]
  let allBad : Finset (Fin v → Fin 2) := H.biUnion bad
  have hall_sub : allBad ⊆ insert c0 (H.biUnion bad') := by
    intro c hc
    obtain ⟨e, he, hce⟩ := Finset.mem_biUnion.mp hc
    by_cases hcc0 : c = c0
    · rw [hcc0]; exact Finset.mem_insert_self c0 _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hcc0, hce⟩⟩)
  have hall_lt : allBad.card < (Finset.univ : Finset (Fin v → Fin 2)).card := by
    have h1 : allBad.card ≤ (H.biUnion bad').card + 1 :=
      (Finset.card_le_card hall_sub).trans (Finset.card_insert_le _ _)
    have h2 : (H.biUnion bad').card ≤ ∑ e ∈ H, (bad' e).card := Finset.card_biUnion_le
    have h3 : ∑ e ∈ H, (bad' e).card = H.card * (2 * 2 ^ (v - k) - 1) := by
      rw [Finset.sum_congr rfl hbad'_card, Finset.sum_const, smul_eq_mul]
    have hpow_pos : 1 ≤ 2 * 2 ^ (v - k) := by
      have : 1 ≤ 2 ^ (v - k) := Nat.one_le_pow _ _ (by omega)
      omega
    have h4 : H.card * (2 * 2 ^ (v - k) - 1) + 1 < H.card * (2 * 2 ^ (v - k)) := by
      have hmul : H.card * (2 * 2 ^ (v - k) - 1) + H.card = H.card * (2 * 2 ^ (v - k)) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow_pos]
      omega
    have h5 : H.card * (2 * 2 ^ (v - k)) ≤ 2 ^ v := by
      calc H.card * (2 * 2 ^ (v - k))
          ≤ 2 ^ (k - 1) * (2 * 2 ^ (v - k)) := Nat.mul_le_mul_right _ hcard
        _ = 2 ^ (k - 1 + 1 + (v - k)) := by rw [pow_add, pow_add, pow_one]; ring
        _ = 2 ^ v := by congr 1; omega
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_lt
  refine ⟨c, fun e he => ?_⟩
  have hnot : c ∉ bad e := fun h => hc_not (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
  have hnot' : ¬ ∀ x ∈ e, ∀ y ∈ e, c x = c y := by
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
  push Not at hnot'
  exact hnot'

/-- Discrete convexity of binomial coefficients: `2 * C(n, k) ≤ C(a, k) + C(b, k)` when `a + b = 2n`. -/
private lemma two_mul_choose_le_choose_add_choose {n a b k : ℕ} (h : a + b = 2 * n) :
    2 * n.choose k ≤ a.choose k + b.choose k := by
  wlog hab : a ≤ b generalizing a b
  · rw [add_comm (a.choose k)]
    exact this (by omega) (by omega)
  have hna : a ≤ n := by omega
  set d := n - a
  have ha_eq : a = n - d := by omega
  have hb_eq : b = n + d := by omega
  rw [ha_eq, hb_eq]
  have hd : d ≤ n := Nat.sub_le n a
  clear ha_eq hb_eq hab h hna
  revert hd
  induction d with
  | zero => intro _; simp [two_mul]
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    rcases k with _ | k
    · simp
    · have h1 : (n + (d + 1)).choose (k + 1) = (n + d).choose (k + 1) + (n + d).choose k := by
        rw [show n + (d + 1) = (n + d) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have h2 : (n - d).choose (k + 1) = (n - (d + 1)).choose (k + 1) + (n - (d + 1)).choose k := by
        have hsub : n - d = (n - (d + 1)) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, add_comm]
      have hmono : (n - (d + 1)).choose k ≤ (n + d).choose k :=
        Nat.choose_le_choose k (by omega)
      omega

/-- Ratio lower bound `C(k^2, k) / C(2 * k^2, k) ≥ (k - 1) / (2 * k - 1) * 2^(-k)` for `k ≥ 2`. -/
private lemma choose_sq_div_choose_two_sq_ge {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℝ) / (2 * k - 1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      ((k ^ 2).choose k : ℝ) / ((2 * k ^ 2).choose k : ℝ) := by
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hratio : ((k ^ 2).choose k : ℝ) / ((2 * k ^ 2).choose k : ℝ) =
      ∏ i ∈ Finset.range k, (((k ^ 2 : ℕ) - i : ℝ) / ((2 * k ^ 2 : ℕ) - i : ℝ)) := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdesc1 : (k.factorial : ℝ) * ((k ^ 2).choose k : ℝ) =
        ∏ i ∈ Finset.range k, ((k ^ 2 : ℕ) - i : ℝ) := by
      have hnat : k.factorial * (k ^ 2).choose k = (k ^ 2).descFactorial k :=
        (Nat.descFactorial_eq_factorial_mul_choose (k ^ 2) k).symm
      rw [← Nat.cast_mul, hnat, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_lt : i < k := Finset.mem_range.mp hi
      exact Nat.cast_sub (by nlinarith : i ≤ k ^ 2)
    have hdesc2 : (k.factorial : ℝ) * ((2 * k ^ 2).choose k : ℝ) =
        ∏ i ∈ Finset.range k, ((2 * k ^ 2 : ℕ) - i : ℝ) := by
      have hnat : k.factorial * (2 * k ^ 2).choose k = (2 * k ^ 2).descFactorial k :=
        (Nat.descFactorial_eq_factorial_mul_choose (2 * k ^ 2) k).symm
      rw [← Nat.cast_mul, hnat, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_lt : i < k := Finset.mem_range.mp hi
      exact Nat.cast_sub (by nlinarith : i ≤ 2 * k ^ 2)
    rw [Finset.prod_div_distrib, ← hdesc1, ← hdesc2, mul_div_mul_left _ _ hfac]
  rw [hratio]
  have hterm : ∀ i ∈ Finset.range k,
      (1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1)) ≤
        ((k ^ 2 : ℕ) - i : ℝ) / ((2 * k ^ 2 : ℕ) - i : ℝ) := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hiR : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi_lt.le
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden_pos : (0 : ℝ) < (2 * k ^ 2 : ℕ) - i := by push_cast; nlinarith
    have hsimp : (1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1)) =
        ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) := by
      field_simp [h2k1_pos.ne']; ring
    rw [hsimp, div_le_div_iff₀ h2k1_pos hden_pos]
    push_cast
    nlinarith
  have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1)) := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / (2 * (k : ℝ) - 1) ≤ 1 := by rw [div_le_one h2k1_pos]; linarith
    linarith
  have hprod_ge : ((1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1))) ^ k ≤
      ∏ i ∈ Finset.range k, (((k ^ 2 : ℕ) - i : ℝ) / ((2 * k ^ 2 : ℕ) - i : ℝ)) := by
    calc ((1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1))) ^ k
        = ∏ _i ∈ Finset.range k, ((1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1))) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (((k ^ 2 : ℕ) - i : ℝ) / ((2 * k ^ 2 : ℕ) - i : ℝ)) := by
          gcongr with i hi
          exact hterm i hi
  have hbern : (k - 1 : ℝ) / (2 * k - 1 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ) - 1)) ^ k := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hge : (-2 : ℝ) ≤ -(1 / (2 * (k : ℝ) - 1)) := by
      have : 1 / (2 * (k : ℝ) - 1) ≤ 1 := by rw [div_le_one h2k1_pos]; linarith
      linarith
    have hb := one_add_mul_le_pow hge k
    have hrew : (1 : ℝ) + (k : ℝ) * -(1 / (2 * (k : ℝ) - 1)) = ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) := by
      have hne : (2 * (k : ℝ) - 1) ≠ 0 := h2k1_pos.ne'
      rw [mul_neg, mul_one_div, ← sub_eq_add_neg, one_sub_div hne]
      congr 1; ring
    have hrew2 : (1 : ℝ) + -(1 / (2 * (k : ℝ) - 1)) = 1 - 1 / (2 * (k : ℝ) - 1) := by ring
    rw [hrew, hrew2] at hb
    exact hb
  have hpow2 : ((1 / 2 : ℝ) ^ k) = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [one_div, inv_pow, zpow_neg, zpow_natCast]
  calc ((k - 1 : ℝ) / (2 * k - 1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))
      ≤ (1 - 1 / (2 * (k : ℝ) - 1)) ^ k * (2 : ℝ) ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_right hbern (by positivity)
    _ = ((1 / 2 : ℝ) * (1 - 1 / (2 * (k : ℝ) - 1))) ^ k := by
        rw [mul_pow, hpow2, mul_comm]
    _ ≤ ∏ i ∈ Finset.range k, (((k ^ 2 : ℕ) - i : ℝ) / ((2 * k ^ 2 : ℕ) - i : ℝ)) := hprod_ge

/-- Erdős's probabilistic upper bound: for `k ≥ 4`, there is a `k`-uniform non-2-colorable
hypergraph on `2 * k^2` vertices with `≤ 2 * k^2 * 2^k - 1` edges. -/
private lemma exists_not_two_colorable_prob {k : ℕ} (hk : 4 ≤ k) :
    ∃ H : Finset (Finset (Fin (2 * k ^ 2))),
      H.IsUniform k ∧ H.card ≤ 2 * k ^ 2 * 2 ^ k - 1 ∧ ¬ H.HypergraphColorable 2 := by
  classical
  set v : ℕ := 2 * k ^ 2
  set m : ℕ := 2 * k ^ 2 * 2 ^ k - 1
  let S : Finset (Finset (Fin v)) := Finset.univ.powersetCard k
  have hScard : S.card = v.choose k := by simp [S]
  have hSpos : 0 < S.card := by
    rw [hScard]; exact Nat.choose_pos (by dsimp [v]; nlinarith)
  let goodEdges : (Fin v → Fin 2) → Finset (Finset (Fin v)) := fun c =>
    S.filter (fun e => ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y)
  let badEdges : (Fin v → Fin 2) → Finset (Finset (Fin v)) := fun c =>
    S.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)
  have hsplit : ∀ c, (goodEdges c).card + (badEdges c).card = S.card := by
    intro c
    have hdisj : Disjoint (goodEdges c) (badEdges c) := by
      rw [Finset.disjoint_left]
      intro e hg hb
      obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hg).2
      exact hxy ((Finset.mem_filter.mp hb).2 x hx y hy)
    have hunion : goodEdges c ∪ badEdges c = S := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, goodEdges, badEdges]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        by_cases h : ∀ x ∈ e, ∀ y ∈ e, c x = c y
        · exact Or.inr ⟨he, h⟩
        · push Not at h; exact Or.inl ⟨he, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbad_ge : ∀ c : Fin v → Fin 2, 2 * (k ^ 2).choose k ≤ (badEdges c).card := by
    intro c
    let A0 := Finset.univ.filter (fun x : Fin v => c x = 0)
    let A1 := Finset.univ.filter (fun x : Fin v => c x = 1)
    have hA_disj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      have := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
      exact absurd this (by decide)
    have hA_union : A0 ∪ A1 = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A0, A1]
      exact fin2_eq_zero_or_one (c x)
    have hA_sum : A0.card + A1.card = 2 * k ^ 2 := by
      rw [← Finset.card_union_of_disjoint hA_disj, hA_union, Finset.card_univ, Fintype.card_fin]
    have hP_disj : Disjoint (A0.powersetCard k) (A1.powersetCard k) := by
      rw [Finset.disjoint_left]
      intro e he0 he1
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp he0).2]; omega)
      obtain ⟨x, hx⟩ := hne
      exact Finset.disjoint_left.mp hA_disj
        ((Finset.mem_powersetCard.mp he0).1 hx) ((Finset.mem_powersetCard.mp he1).1 hx)
    have hP_sub : A0.powersetCard k ∪ A1.powersetCard k ⊆ badEdges c := by
      intro e he
      rcases Finset.mem_union.mp he with he0 | he1
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he0
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
        intro x hx y hy
        rw [(Finset.mem_filter.mp (hsub hx)).2, (Finset.mem_filter.mp (hsub hy)).2]
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he1
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
        intro x hx y hy
        rw [(Finset.mem_filter.mp (hsub hx)).2, (Finset.mem_filter.mp (hsub hy)).2]
    calc 2 * (k ^ 2).choose k
        ≤ A0.card.choose k + A1.card.choose k := two_mul_choose_le_choose_add_choose hA_sum
      _ = (A0.powersetCard k).card + (A1.powersetCard k).card := by simp
      _ = (A0.powersetCard k ∪ A1.powersetCard k).card := (Finset.card_union_of_disjoint hP_disj).symm
      _ ≤ (badEdges c).card := Finset.card_le_card hP_sub
  have hsum_lt : (∑ c : Fin v → Fin 2, ((goodEdges c).card : ℝ) ^ m) < (S.card : ℝ) ^ m := by
    have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
    have hSpow_pos : (0 : ℝ) < (S.card : ℝ) ^ m := pow_pos hSposR m
    have hp_lb : (6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
        (2 * ((k ^ 2).choose k : ℝ)) / (S.card : ℝ) := by
      have hr := choose_sq_div_choose_two_sq_ge (by omega : 2 ≤ k)
      have h37 : (3 / 7 : ℝ) ≤ ((k - 1 : ℝ) / (2 * k - 1 : ℝ)) := by
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      rw [hScard]
      dsimp only [v]
      have h1 : (6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
          2 * (((k - 1 : ℝ) / (2 * k - 1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))) := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        nlinarith
      have h2 : 2 * (((k - 1 : ℝ) / (2 * k - 1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))) ≤
          2 * (((k ^ 2).choose k : ℝ) / ((2 * k ^ 2).choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      have h3 : 2 * (((k ^ 2).choose k : ℝ) / ((2 * k ^ 2).choose k : ℝ)) =
          (2 * ((k ^ 2).choose k : ℝ)) / ((2 * k ^ 2).choose k : ℝ) := by ring
      linarith
    set p0 : ℝ := (6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
    have hterm_le : ∀ c : Fin v → Fin 2,
        ((goodEdges c).card : ℝ) ^ m ≤ (S.card : ℝ) ^ m * Real.exp (-(m : ℝ) * p0) := by
      intro c
      have hgood_le : ((goodEdges c).card : ℝ) / (S.card : ℝ) ≤ 1 - p0 := by
        have hsp : ((goodEdges c).card : ℝ) + ((badEdges c).card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast hsplit c
        have hbg : (2 * ((k ^ 2).choose k : ℝ)) ≤ ((badEdges c).card : ℝ) := by
          exact_mod_cast hbad_ge c
        have h1 : ((goodEdges c).card : ℝ) / (S.card : ℝ) =
            1 - ((badEdges c).card : ℝ) / (S.card : ℝ) := by
          field_simp [hSposR.ne']; linarith
        have h2 : (2 * ((k ^ 2).choose k : ℝ)) / (S.card : ℝ) ≤
            ((badEdges c).card : ℝ) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right hbg hSposR.le
        linarith
      have hle_exp : ((goodEdges c).card : ℝ) / (S.card : ℝ) ≤ Real.exp (-p0) :=
        hgood_le.trans (by linarith [Real.add_one_le_exp (-p0)])
      have hpow_le : (((goodEdges c).card : ℝ) / (S.card : ℝ)) ^ m ≤ Real.exp (-p0) ^ m :=
        pow_le_pow_left₀ (by positivity) hle_exp m
      rw [div_pow, ← Real.exp_nat_mul] at hpow_le
      have hmul := (div_le_iff₀ hSpow_pos).mp hpow_le
      simpa [mul_neg, neg_mul, mul_comm] using hmul
    have hexp_lt : (2 : ℝ) ^ v * Real.exp (-(m : ℝ) * p0) < 1 := by
      have h2v : (2 : ℝ) ^ v = Real.exp ((v : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2v, ← Real.exp_add, Real.exp_lt_one_iff]
      have hm_eq : (m : ℝ) = (2 * (k : ℝ) ^ 2) * (2 : ℝ) ^ k - 1 := by
        have hle1 : 1 ≤ 2 * k ^ 2 * 2 ^ k := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
          nlinarith
        dsimp only [m]
        rw [Nat.cast_sub hle1]
        push_cast
        ring
      have hmp0 : (m : ℝ) * p0 = (12 / 7 : ℝ) * (k : ℝ) ^ 2 - (6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [hm_eq]
        dsimp only [p0]
        have hcancel : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        calc ((2 * (k : ℝ) ^ 2) * (2 : ℝ) ^ k - 1) * ((6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
            = (12 / 7 : ℝ) * (k : ℝ) ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) -
                (6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by ring
          _ = (12 / 7 : ℝ) * (k : ℝ) ^ 2 - (6 / 7 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
              rw [hcancel, mul_one]
      have h2nk_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact inv_le_one_of_one_le₀ this
      have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hvR : (v : ℝ) = 2 * (k : ℝ) ^ 2 := by dsimp [v]; push_cast; ring
      nlinarith
    calc (∑ c : Fin v → Fin 2, ((goodEdges c).card : ℝ) ^ m)
        ≤ ∑ _c : Fin v → Fin 2, ((S.card : ℝ) ^ m * Real.exp (-(m : ℝ) * p0)) :=
          Finset.sum_le_sum fun c _ => hterm_le c
      _ = ((Fintype.card (Fin v → Fin 2) : ℕ) : ℝ) *
            ((S.card : ℝ) ^ m * Real.exp (-(m : ℝ) * p0)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (S.card : ℝ) ^ m * ((2 : ℝ) ^ v * Real.exp (-(m : ℝ) * p0)) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
      _ < (S.card : ℝ) ^ m * 1 := mul_lt_mul_of_pos_left hexp_lt hSpow_pos
      _ = (S.card : ℝ) ^ m := mul_one _
  have hsum_nat : (∑ c : Fin v → Fin 2, (goodEdges c).card ^ m) < S.card ^ m := by
    exact_mod_cast hsum_lt
  let T := Fin m → {e : Finset (Fin v) // e ∈ S}
  let goodTuples : (Fin v → Fin 2) → Finset T := fun c =>
    Finset.univ.filter (fun F : T => ∀ i : Fin m, (F i).1 ∈ goodEdges c)
  have hgoodTuples_card : ∀ c, (goodTuples c).card = (goodEdges c).card ^ m := by
    intro c
    let Gc := {e : Finset (Fin v) // e ∈ goodEdges c}
    let emb : (Fin m → Gc) → T := fun f i => ⟨(f i).1, (Finset.mem_filter.mp (f i).2).1⟩
    have hemb_inj : Function.Injective emb := by
      intro f₁ f₂ h
      funext i
      have hi : emb f₁ i = emb f₂ i := congrFun h i
      have hval : (emb f₁ i).1 = (emb f₂ i).1 := congrArg Subtype.val hi
      exact Subtype.ext hval
    have hemb_im : Finset.univ.image emb = goodTuples c := by
      ext F
      simp only [Finset.mem_image, Finset.mem_univ, true_and, goodTuples, Finset.mem_filter]
      constructor
      · rintro ⟨f, rfl⟩ i
        exact (f i).2
      · intro hF
        exact ⟨fun i => ⟨(F i).1, hF i⟩, by funext i; exact Subtype.ext rfl⟩
    rw [← hemb_im, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hbi_lt : (Finset.univ.biUnion goodTuples).card < (Finset.univ : Finset T).card := by
    calc (Finset.univ.biUnion goodTuples).card
        ≤ ∑ c : Fin v → Fin 2, (goodTuples c).card := Finset.card_biUnion_le
      _ = ∑ c : Fin v → Fin 2, (goodEdges c).card ^ m :=
          Finset.sum_congr rfl fun c _ => hgoodTuples_card c
      _ < S.card ^ m := hsum_nat
      _ = (Finset.univ : Finset T).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨F, _, hF_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbi_lt
  let H : Finset (Finset (Fin v)) := Finset.univ.image (fun i : Fin m => (F i).1)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_powersetCard.mp (F i).2).2
  · calc H.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Fintype.card_fin m
  · rintro ⟨c, hc⟩
    apply hF_not
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ F, ?_⟩⟩
    intro i
    exact Finset.mem_filter.mpr ⟨(F i).2, hc (F i).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/--
**Erdős–Rubin–Taylor [ERT80, p. 129]**:
For every $k \ge 1$, $2^{k - 1} < n(k) < k^2 2^{k + 2}$.
-/
theorem erdos_629.variants.ert_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) < n k ∧ n k < k ^ 2 * 2 ^ (k + 2) := by
  constructor
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, pow_zero]
      have h2le : 2 ≤ n 1 := by
        refine le_csInf (exists_bipartite_gt_k le_rfl) ?_
        rintro m ⟨G, _, hGlt⟩
        by_contra hlt
        have hm1 : m ≤ 1 := by omega
        have hch1 : G.IsKChoosable 1 := isKChoosable_mono hm1 (isKChoosable_fin_card G)
        have : G.listChromaticNumber ≤ 1 := Nat.sInf_le hch1
        omega
      omega
    · have hk2 : 2 ≤ k := by omega
      have hle : 2 ^ (k - 1) + 1 ≤ n k := by
        refine le_csInf (exists_bipartite_gt_k hk) ?_
        rintro m ⟨G, hG2, hGlt⟩
        by_contra hlt
        have hm : m ≤ 2 ^ (k - 1) := by omega
        have hch : G.IsKChoosable k :=
          isKChoosable_of_all_hypergraphs_two_colorable
            (fun v H hunif hcard => two_colorable_of_card_le_two_pow hk2 H hunif (hcard.trans hm))
            G hG2
        have : G.listChromaticNumber ≤ k := Nat.sInf_le hch
        omega
      omega
  · by_cases hk4 : 4 ≤ k
    · obtain ⟨H, hunif, hcard, hnot2⟩ := exists_not_two_colorable_prob hk4
      have hnle : n k ≤ 2 * H.card := n_le_two_mul_of_not_two_colorable hunif hnot2
      have hpos : 1 ≤ 2 * k ^ 2 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hpow : k ^ 2 * 2 ^ (k + 2) = 2 * (2 * k ^ 2 * 2 ^ k) := by
        rw [pow_add]; ring
      rw [hpow]
      omega
    · have ⟨hunif, hnot2⟩ := complete_not_two_colorable hk
      have hnle : n k ≤ 2 * (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * k - 1)))).card :=
        n_le_two_mul_of_not_two_colorable hunif hnot2
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnle
      interval_cases k
      · have h1 : (2 * 1 - 1).choose 1 = 1 := by decide
        omega
      · have h2 : (2 * 2 - 1).choose 2 = 3 := by decide
        omega
      · have h3 : (2 * 3 - 1).choose 3 = 10 := by decide
        omega

end Erdos629

#print axioms Erdos629.erdos_629.variants.property_b
#print axioms Erdos629.erdos_629.variants.ert_bounds
