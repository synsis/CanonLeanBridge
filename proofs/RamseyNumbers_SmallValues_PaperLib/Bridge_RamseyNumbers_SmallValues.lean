import Mathlib
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Bridge: `Wikipedia/RamseyNumbers.lean` (`R(3,3)=6`, `R(3,4)=9`, `R(3,5)=14`, `R(4,4)=18`) via `PaperLib`

Proves four unlinked `research solved` theorems from `FormalConjectures/Wikipedia/RamseyNumbers.lean`:
- `RamseyNumbers.ramsey_number_three_three` ($R(3, 3) = 6$)
- `RamseyNumbers.ramsey_number_three_four` ($R(3, 4) = 9$)
- `RamseyNumbers.ramsey_number_three_five` ($R(3, 5) = 14$)
- `RamseyNumbers.ramsey_number_four_four` ($R(4, 4) = 18$)

via `PaperLib.Combinatorics.Ramsey.DiagonalBounds` (`cliqueRamsey_three_three`,
`cliqueRamsey_three_four`, `cliqueRamsey_le_add`, `lt_cliqueRamsey_of_cliqueFree`) together with
the classical circulant witnesses on `ZMod 13` (`{1, 5, 8, 12}`) and Paley `ZMod 17`
(`{1, 2, 4, 8, 9, 13, 15, 16}`).

Axioms: strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SimpleGraph

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

private lemma edgeLabeling_labelGraph_one_eq_compl {N : ℕ}
    (L : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2)) :
    L.labelGraph 1 = (L.labelGraph 0)ᶜ := by
  ext u v
  rw [EdgeLabeling.labelGraph_adj, SimpleGraph.compl_adj, EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hadj, h1⟩
    have hne : u ≠ v := (⊤ : SimpleGraph (Fin N)).ne_of_adj hadj
    refine ⟨hne, ?_⟩
    rintro ⟨_, h0⟩
    have : (0 : Fin 2) = 1 := h0.symm.trans h1
    exact absurd this (by decide)
  · rintro ⟨hne, hnot0⟩
    have hadj : (⊤ : SimpleGraph (Fin N)).Adj u v := hne
    refine ⟨hadj, ?_⟩
    have hne0 : L ⟨s(u, v), hadj⟩ ≠ 0 := fun h0 ↦ hnot0 ⟨hadj, h0⟩
    rcases Fin.eq_zero_or_eq_succ (L ⟨s(u, v), hadj⟩) with h0 | ⟨j, hj⟩
    · exact absurd h0 hne0
    · fin_cases j
      exact hj

private lemma cliqueRamsey_eq_classicalRamsey (k l : ℕ) :
    SimpleGraph.cliqueRamsey k l = SimpleGraph.classicalRamsey k l := by
  classical
  have hset :
      {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin l))} =
      {n : ℕ | ∀ (C : SimpleGraph (Fin n)),
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ} := by
    ext N
    simp only [Set.mem_ofPred_eq, SimpleGraph.isEdgeRamsey₂_iff]
    constructor
    · intro h C
      let L : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2) :=
        fun e ↦ if e.1 ∈ C.edgeSet then (0 : Fin 2) else 1
      have hL0 : L.labelGraph 0 = C := by
        ext u v
        rw [EdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨_, hval⟩
          by_contra hnot
          have hmem : s(u, v) ∉ C.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnot
          simp [L, hmem] at hval
        · intro huv
          have hne : u ≠ v := C.ne_of_adj huv
          have hmem : s(u, v) ∈ C.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using huv
          exact ⟨hne, by simp [L, hmem]⟩
      have hL1 : L.labelGraph 1 = Cᶜ := by
        rw [edgeLabeling_labelGraph_one_eq_compl L, hL0]
      rcases h L with h0 | h1
      · left; rwa [hL0] at h0
      · right; rwa [hL1] at h1
    · intro h L
      have hL1 : L.labelGraph 1 = (L.labelGraph 0)ᶜ :=
        edgeLabeling_labelGraph_one_eq_compl L
      rcases h (L.labelGraph 0) with h0 | h1
      · left; exact h0
      · right; rwa [hL1]
  rw [SimpleGraph.cliqueRamsey_def, SimpleGraph.edgeRamseyNumber₂_def,
      SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey, hset]

private lemma lt_classicalRamsey_of_cliqueFree {V : Type*} [Fintype V] {k l : ℕ}
    (G : SimpleGraph V) (hk : G.CliqueFree k) (hl : Gᶜ.CliqueFree l) :
    Fintype.card V < SimpleGraph.classicalRamsey k l := by
  classical
  have hnot : ¬ (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin l)) := by
    rw [SimpleGraph.isEdgeRamsey₂_iff]
    push Not
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
    have hHiso : G ≃g H := SimpleGraph.Iso.map e G
    let L : (⊤ : SimpleGraph (Fin (Fintype.card V))).EdgeLabeling (Fin 2) :=
      fun edge ↦ if edge.1 ∈ H.edgeSet then (0 : Fin 2) else 1
    have hL0 : L.labelGraph 0 = H := by
      ext u v
      rw [EdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨_, hval⟩
        by_contra hnot
        have hmem : s(u, v) ∉ H.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnot
        simp [L, hmem] at hval
      · intro huv
        have hne : u ≠ v := H.ne_of_adj huv
        have hmem : s(u, v) ∈ H.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using huv
        exact ⟨hne, by simp [L, hmem]⟩
    have hL1 : L.labelGraph 1 = Hᶜ := by
      rw [edgeLabeling_labelGraph_one_eq_compl L, hL0]
    refine ⟨L, ?_, ?_⟩
    · rw [hL0]
      exact ⟨fun c ↦ (cliqueFree_iff_free_top_fin.mp hk) ⟨hHiso.symm.toCopy.comp c⟩⟩
    · rw [hL1]
      let hHciso : Gᶜ ≃g Hᶜ :=
        ⟨hHiso.toEquiv, fun {u v} ↦ by
          rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
          exact and_congr hHiso.toEquiv.injective.ne_iff (not_congr hHiso.map_rel_iff)⟩
      exact ⟨fun c ↦ (cliqueFree_iff_free_top_fin.mp hl) ⟨hHciso.symm.toCopy.comp c⟩⟩
  rw [← cliqueRamsey_eq_classicalRamsey, SimpleGraph.lt_cliqueRamsey_iff]
  exact hnot

/-! ### Circulant witness for `R(3, 5) > 13` -/

private def s13 : Finset (ZMod 13) := {1, 5, 8, 12}

private lemma circulant13_cliqueFree_three :
    (circulantGraph (s13 : Set (ZMod 13))).CliqueFree 3 := by
  rw [cliqueFree_iff_free_top_fin]
  rintro ⟨f⟩
  have h1 : (circulantGraph (s13 : Set (ZMod 13))).Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (0 : Fin 3) ≠ 1)
  have h2 : (circulantGraph (s13 : Set (ZMod 13))).Adj (f 0) (f 2) :=
    f.toHom.map_adj (by decide : (0 : Fin 3) ≠ 2)
  have h3 : (circulantGraph (s13 : Set (ZMod 13))).Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (1 : Fin 3) ≠ 2)
  have hcheck : ∀ a b : ZMod 13,
      (circulantGraph (s13 : Set (ZMod 13))).Adj 0 a →
      (circulantGraph (s13 : Set (ZMod 13))).Adj 0 b →
      ¬ (circulantGraph (s13 : Set (ZMod 13))).Adj a b := by decide
  have ht : ∀ {u v : ZMod 13},
      (circulantGraph (s13 : Set (ZMod 13))).Adj u v →
      (circulantGraph (s13 : Set (ZMod 13))).Adj (u - f 0) (v - f 0) := by
    intro u v huv
    rw [circulantGraph_adj] at huv ⊢
    rcases huv with ⟨hne, hmem⟩
    refine ⟨fun heq ↦ hne (sub_left_inj.mp heq), ?_⟩
    simpa [sub_sub_sub_cancel_right] using hmem
  have h1' := ht h1; rw [sub_self] at h1'
  have h2' := ht h2; rw [sub_self] at h2'
  have h3' := ht h3
  exact hcheck (f 1 - f 0) (f 2 - f 0) h1' h2' h3'

private lemma circulant13_compl_cliqueFree_five :
    (circulantGraph (s13 : Set (ZMod 13)))ᶜ.CliqueFree 5 := by
  rw [cliqueFree_iff_free_top_fin]
  rintro ⟨f⟩
  let g : Fin 4 → ZMod 13 := fun i ↦ f i.succ - f 0
  have hnot_adj : ∀ {u v : Fin 5}, u ≠ v →
      ¬ (circulantGraph (s13 : Set (ZMod 13))).Adj (f u - f 0) (f v - f 0) :=
    fun {u v} huv hG ↦ by
      apply ((compl_adj _ (f u) (f v)).mp (f.toHom.map_adj huv)).2
      rw [circulantGraph_adj] at hG ⊢
      rcases hG with ⟨hne, hmem⟩
      refine ⟨fun heq ↦ hne (by rw [heq]), ?_⟩
      simpa [sub_sub_sub_cancel_right] using hmem
  have hg_mem : ∀ i : Fin 4, g i ∈ ({2, 3, 4, 6, 7, 9, 10, 11} : Finset (ZMod 13)) := fun i ↦ by
    have hmem : ∀ x : ZMod 13, x ≠ 0 →
        ¬ (circulantGraph (s13 : Set (ZMod 13))).Adj x 0 →
        x ∈ ({2, 3, 4, 6, 7, 9, 10, 11} : Finset (ZMod 13)) := by decide
    have h0 := hnot_adj (Fin.succ_ne_zero i)
    rw [sub_self] at h0
    exact hmem (g i) (sub_ne_zero.mpr (f.injective.ne (Fin.succ_ne_zero i))) h0
  have hne : ∀ {i j : Fin 4}, i ≠ j → g i ≠ g j := fun {i j} hij h ↦
    hij (Fin.succ_injective _ (f.injective (sub_left_inj.mp h)))
  have hnot_pair : ∀ {i j : Fin 4}, i ≠ j →
      ¬ (circulantGraph (s13 : Set (ZMod 13))).Adj (g i) (g j) :=
    fun {i j} hij ↦ hnot_adj ((Fin.succ_injective _).ne hij)
  let T : Finset (ZMod 13) := {2, 3, 4, 6, 7, 9, 10, 11}
  have hno4 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (circulantGraph (s13 : Set (ZMod 13))).Adj a b ∨
      (circulantGraph (s13 : Set (ZMod 13))).Adj a c ∨
      (circulantGraph (s13 : Set (ZMod 13))).Adj a d ∨
      (circulantGraph (s13 : Set (ZMod 13))).Adj b c ∨
      (circulantGraph (s13 : Set (ZMod 13))).Adj b d ∨
      (circulantGraph (s13 : Set (ZMod 13))).Adj c d := by decide
  have hdisj := hno4 (g 0) (hg_mem 0) (g 1) (hg_mem 1) (g 2) (hg_mem 2) (g 3) (hg_mem 3)
    (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) (hne (by decide))
  rcases hdisj with h | h | h | h | h | h
  · exact hnot_pair (by decide : (0 : Fin 4) ≠ 1) h
  · exact hnot_pair (by decide : (0 : Fin 4) ≠ 2) h
  · exact hnot_pair (by decide : (0 : Fin 4) ≠ 3) h
  · exact hnot_pair (by decide : (1 : Fin 4) ≠ 2) h
  · exact hnot_pair (by decide : (1 : Fin 4) ≠ 3) h
  · exact hnot_pair (by decide : (2 : Fin 4) ≠ 3) h

private lemma cliqueRamsey_three_five : cliqueRamsey 3 5 = 14 := by
  apply le_antisymm
  · have h25 : cliqueRamsey 2 5 = 5 := cliqueRamsey_two_left (by decide)
    have h34 : cliqueRamsey 3 4 = 9 := cliqueRamsey_three_four
    have hle : cliqueRamsey 3 5 ≤ cliqueRamsey 2 5 + cliqueRamsey 3 4 :=
      cliqueRamsey_le_add (by decide) (by decide)
    omega
  · have hlt := lt_classicalRamsey_of_cliqueFree (circulantGraph (s13 : Set (ZMod 13)))
      circulant13_cliqueFree_three circulant13_compl_cliqueFree_five
    rw [ZMod.card 13, ← cliqueRamsey_eq_classicalRamsey] at hlt
    omega

/-! ### Paley witness for `R(4, 4) > 17` -/

private def s17 : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}

private lemma paley17_cliqueFree_four :
    (circulantGraph (s17 : Set (ZMod 17))).CliqueFree 4 := by
  rw [cliqueFree_iff_free_top_fin]
  rintro ⟨f⟩
  let g : Fin 3 → ZMod 17 := fun i ↦ f i.succ - f 0
  have hadj : ∀ {u v : Fin 4}, u ≠ v →
      (circulantGraph (s17 : Set (ZMod 17))).Adj (f u - f 0) (f v - f 0) :=
    fun {u v} huv ↦ by
      have hG : (circulantGraph (s17 : Set (ZMod 17))).Adj (f u) (f v) := f.toHom.map_adj huv
      rw [circulantGraph_adj] at hG ⊢
      rcases hG with ⟨hne, hmem⟩
      refine ⟨fun heq ↦ hne (sub_left_inj.mp heq), ?_⟩
      simpa [sub_sub_sub_cancel_right] using hmem
  have hg_mem : ∀ i : Fin 3, g i ∈ s17 := fun i ↦ by
    have h0 := hadj (Fin.succ_ne_zero i)
    have hcheck : ∀ x : ZMod 17,
        (circulantGraph (s17 : Set (ZMod 17))).Adj x 0 → x ∈ s17 := by decide
    rw [sub_self] at h0
    exact hcheck (g i) h0
  have hpair : ∀ {i j : Fin 3}, i ≠ j →
      (circulantGraph (s17 : Set (ZMod 17))).Adj (g i) (g j) :=
    fun {i j} hij ↦ hadj ((Fin.succ_injective _).ne hij)
  have hno3 : ∀ a ∈ s17, ∀ b ∈ s17, ∀ c ∈ s17,
      ¬ ((circulantGraph (s17 : Set (ZMod 17))).Adj a b ∧
         (circulantGraph (s17 : Set (ZMod 17))).Adj a c ∧
         (circulantGraph (s17 : Set (ZMod 17))).Adj b c) := by decide
  exact hno3 (g 0) (hg_mem 0) (g 1) (hg_mem 1) (g 2) (hg_mem 2)
    ⟨hpair (by decide), hpair (by decide), hpair (by decide)⟩

private lemma paley17_compl_cliqueFree_four :
    (circulantGraph (s17 : Set (ZMod 17)))ᶜ.CliqueFree 4 := by
  rw [cliqueFree_iff_free_top_fin]
  rintro ⟨f⟩
  have hmul : ∀ u v : ZMod 17,
      (circulantGraph (s17 : Set (ZMod 17)))ᶜ.Adj u v →
      (circulantGraph (s17 : Set (ZMod 17))).Adj (3 * u) (3 * v) := by decide
  have hinj : Function.Injective (fun i : Fin 4 ↦ 3 * f i) := by
    intro i j hij
    have h3 : ∀ x y : ZMod 17, 3 * x = 3 * y → x = y := by decide
    exact f.injective (h3 _ _ hij)
  let c : Copy (⊤ : SimpleGraph (Fin 4)) (circulantGraph (s17 : Set (ZMod 17))) :=
    ⟨⟨fun i ↦ 3 * f i, fun {i j} hij ↦ hmul _ _ (f.toHom.map_adj hij)⟩, hinj⟩
  exact (cliqueFree_iff_free_top_fin.mp paley17_cliqueFree_four) ⟨c⟩

private lemma cliqueRamsey_four_four : cliqueRamsey 4 4 = 18 := by
  apply le_antisymm
  · have h34 : cliqueRamsey 3 4 = 9 := cliqueRamsey_three_four
    have h43 : cliqueRamsey 4 3 = 9 := cliqueRamsey_four_three
    have hle : cliqueRamsey 4 4 ≤ cliqueRamsey 3 4 + cliqueRamsey 4 3 :=
      cliqueRamsey_le_add (by decide) (by decide)
    omega
  · have hlt := lt_classicalRamsey_of_cliqueFree (circulantGraph (s17 : Set (ZMod 17)))
      paley17_cliqueFree_four paley17_compl_cliqueFree_four
    rw [ZMod.card 17, ← cliqueRamsey_eq_classicalRamsey] at hlt
    omega

end SimpleGraph

namespace RamseyNumbers

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/-- $R(3,3) = 6$. -/
theorem ramsey_number_three_three : R(3, 3) = 6 := by
  rw [← SimpleGraph.cliqueRamsey_eq_classicalRamsey]
  exact SimpleGraph.cliqueRamsey_three_three

/-- $R(3,4) = 9$. -/
theorem ramsey_number_three_four : R(3, 4) = 9 := by
  rw [← SimpleGraph.cliqueRamsey_eq_classicalRamsey]
  exact SimpleGraph.cliqueRamsey_three_four

/-- $R(3,5) = 14$. -/
theorem ramsey_number_three_five : R(3, 5) = 14 := by
  rw [← SimpleGraph.cliqueRamsey_eq_classicalRamsey]
  exact SimpleGraph.cliqueRamsey_three_five

/-- The diagonal Ramsey number $R(4,4) = 18$. -/
theorem ramsey_number_four_four : R(4, 4) = 18 := by
  rw [← SimpleGraph.cliqueRamsey_eq_classicalRamsey]
  exact SimpleGraph.cliqueRamsey_four_four

end RamseyNumbers

#print axioms RamseyNumbers.ramsey_number_three_three
#print axioms RamseyNumbers.ramsey_number_three_four
#print axioms RamseyNumbers.ramsey_number_three_five
#print axioms RamseyNumbers.ramsey_number_four_four
