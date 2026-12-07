import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Interval
import PaperLib.Combinatorics.SimpleGraph.Annihilation
import PaperLib.Combinatorics.SimpleGraph.Residue

/-!
# TxGraffiti Conjecture 1 (Gupta, arXiv:2606.29553) via `PaperLib`

Bridge proving `Arxiv.«2507.17780».tx_graffiti_conjecture_1` from
`FormalConjectures/Arxiv/2507.17780/1.lean` using clean `PaperLib` theorems:
- `PaperLib.Combinatorics.SimpleGraph.Residue :: SimpleGraph.residue_le_indepNum`
- `PaperLib.Combinatorics.SimpleGraph.Annihilation :: SimpleGraph.caroWeiSum_le_indepNum`
- `PaperLib.Combinatorics.SimpleGraph.Annihilation ::
    SimpleGraph.Connected.annihilationNum_eq_indepNum_of_maxDegree_le_two`
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph. This is the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI limit := G.edgeFinset.card
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

end SimpleGraph

namespace Arxiv.«2507.17780»

open SimpleGraph

/-! ### Exact `FormalConjectures` Havel–Hakimi Residue Definition -/

/-- One Havel–Hakimi reduction step on a descending list (verbatim from `FormalConjectures`). -/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  grind [havelHakimiStep, List.length_mergeSort]

/-- Recursive Havel–Hakimi residue (verbatim from `FormalConjectures`). -/
def residueAux : List ℕ → ℕ
  | [] => 0
  | 0 :: s => 1 + s.length
  | d :: rest => residueAux (havelHakimiStep (d :: rest))
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

/-- The Havel–Hakimi residue of `G` (verbatim from `FormalConjectures`). -/
noncomputable def residue {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

section BridgeHelpers

/-! ### 1. Bridging `FormalConjectures` Definitions to `PaperLib` -/

private lemma residueAux_eq_hhResidueList :
    ∀ (n : ℕ) (L : List ℕ), L.length = n → L.Pairwise (· ≥ ·) →
      residueAux L = SimpleGraph.hhResidueList L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hpair
    cases L with
    | nil =>
      simp only [residueAux, SimpleGraph.hhResidueList_nil]
    | cons d rest =>
      have hsort : SimpleGraph.sortDesc (d :: rest) = d :: rest := by
        have hperm := SimpleGraph.sortDesc_perm (d :: rest)
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
          (SimpleGraph.pairwise_ge_sortDesc _) hpair
      cases d with
      | zero =>
        simp only [residueAux]
        rw [SimpleGraph.hhResidueList_of_head_zero hsort, List.length_cons]
        omega
      | succ k =>
        simp only [residueAux]
        rw [SimpleGraph.hhResidueList_of_head_succ hsort]
        have hstep_len : (havelHakimiStep ((k + 1) :: rest)).length = rest.length :=
          havelHakimiStep_length_cons (k + 1) rest
        have hstep_pair : (havelHakimiStep ((k + 1) :: rest)).Pairwise (· ≥ ·) := by
          unfold havelHakimiStep
          have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
            (l := (rest.splitAt (k + 1)).1.map (· - 1) ++ (rest.splitAt (k + 1)).2)
            (by
              intro a b c hab hbc
              exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
            (by
              intro a b
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              exact le_total b a)
          exact hp.imp (fun h => of_decide_eq_true h)
        have hlt : rest.length < n := by simp at hlen; omega
        rw [ih rest.length hlt (havelHakimiStep ((k + 1) :: rest)) hstep_len hstep_pair]
        have hperm : List.Perm (havelHakimiStep ((k + 1) :: rest))
            ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)) := by
          unfold havelHakimiStep
          simpa [List.splitAt_eq] using
            List.mergeSort_perm ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1))
              (fun a b : ℕ => decide (a ≥ b))
        exact SimpleGraph.hhResidueList_eq_of_perm hperm

private lemma fcResidue_eq_paperLib_residue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    residue G = SimpleGraph.residue G := by
  rw [residue, SimpleGraph.residue_eq_seqResidue_degree, SimpleGraph.seqResidue_def]
  have hpair : ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  exact residueAux_eq_hhResidueList _ _ rfl hpair

private lemma exists_subfinset_of_le_map {V : Type*} [DecidableEq V] {f : V → ℕ} :
    ∀ (s : Finset V) (M : Multiset ℕ), M ≤ s.val.map f →
      ∃ t : Finset V, t ⊆ s ∧ t.val.map f = M := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M hM
    have hM0 : M = 0 := le_antisymm (by simpa using hM) (Multiset.zero_le _)
    exact ⟨∅, Finset.Subset.refl _, by simp [hM0]⟩
  | @insert a s ha ih =>
    intro M hM
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at hM
    by_cases hmem : f a ∈ M
    · obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hM' : M' ≤ s.val.map f := (Multiset.cons_le_cons_iff (f a)).mp hM
      obtain ⟨t, hts, htmap⟩ := ih M' hM'
      have hat : a ∉ t := fun h => ha (hts h)
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
      rw [Finset.insert_val_of_notMem hat, Multiset.map_cons, htmap]
    · have hM' : M ≤ s.val.map f := by
        rw [Multiset.le_iff_count] at hM ⊢
        intro x
        have hx := hM x
        rw [Multiset.count_cons] at hx
        split_ifs at hx with h
        · subst h
          have : Multiset.count (f a) M = 0 := Multiset.count_eq_zero.mpr hmem
          omega
        · exact hx
      obtain ⟨t, hts, htmap⟩ := ih M hM'
      exact ⟨t, hts.trans (Finset.subset_insert a s), htmap⟩

private lemma annihilationNumber_eq_annihilationNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.annihilationNumber = G.annihilationNum := by
  apply le_antisymm
  · unfold SimpleGraph.annihilationNumber
    refine Finset.sup_le fun M hM => ?_
    simp only [Finset.mem_filter, Finset.mem_Iic] at hM
    obtain ⟨t, _, htmap⟩ := exists_subfinset_of_le_map Finset.univ M hM.1
    refine (SimpleGraph.le_annihilationNum_iff_exists_finset_card_edgeFinset (G := G)).mpr ?_
    refine ⟨t, ?_, ?_⟩
    · have := congrArg Multiset.card htmap
      simpa using this
    · show (t.val.map fun v => G.degree v).sum ≤ G.edgeFinset.card
      rw [htmap]
      exact hM.2
  · obtain ⟨S, hScard, hSsum⟩ :=
      (SimpleGraph.le_annihilationNum_iff_exists_finset_card_edgeFinset (G := G)).mp le_rfl
    unfold SimpleGraph.annihilationNumber
    let M : Multiset ℕ := S.val.map fun v => G.degree v
    have hM_mem : M ∈ (Finset.Iic (SimpleGraph.degreeMultiset G)).filter
        (fun T => Multiset.sum T ≤ G.edgeFinset.card) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, ?_⟩
      · exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
      · exact hSsum
    have hle : M.card ≤ _ := Finset.le_sup (f := Multiset.card) hM_mem
    simpa [M, hScard] using hle

/-! ### 2. Gupta's Bound `a(G) ≤ (Δ(G) - 1) * W(G)` for `Δ(G) ≥ 3` -/

/-- For a connected graph with `G.maxDegree = 3`, `a(G) ≤ 2 * caroWeiSum G`. -/
private lemma annihilationNum_le_two_mul_caroWeiSum_of_maxDegree_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hΔ : G.maxDegree = 3) :
    (G.annihilationNum : ℝ) ≤ 2 * G.caroWeiSum := by
  have hcard2 : 2 ≤ Fintype.card V := by
    have : Nonempty V := hConn.nonempty
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hlt := G.degree_lt_card_verts v
    omega
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have hne : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton V := ⟨fun x y => by rw [hall x, hall y]⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := hConn v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
  have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v => hΔ ▸ G.degree_le_maxDegree v
  obtain ⟨S, hScard, hSsum⟩ :=
    (SimpleGraph.le_annihilationNum_iff_exists_finset_card_edgeFinset (G := G)).mp le_rfl
  let V1 := Finset.univ.filter fun v : V => G.degree v = 1
  let V2 := Finset.univ.filter fun v : V => G.degree v = 2
  let V3 := Finset.univ.filter fun v : V => G.degree v = 3
  let S1 := S.filter fun v : V => G.degree v = 1
  let S2 := S.filter fun v : V => G.degree v = 2
  let S3 := S.filter fun v : V => G.degree v = 3
  have hs1 : S1.card ≤ V1.card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  have hs2 : S2.card ≤ V2.card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  have hpart : ∀ (T : Finset V) (f : V → ℝ),
      ∑ v ∈ T, f v =
        ∑ v ∈ T.filter (fun v => G.degree v = 1), f v +
        ∑ v ∈ T.filter (fun v => G.degree v = 2), f v +
        ∑ v ∈ T.filter (fun v => G.degree v = 3), f v := by
    intro T f
    have h1 := (Finset.sum_filter_add_sum_filter_not T (fun v => G.degree v = 1) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (T.filter (fun v => ¬G.degree v = 1))
      (fun v => G.degree v = 2) f).symm
    have hf2 : (T.filter (fun v => ¬G.degree v = 1)).filter (fun v => G.degree v = 2) =
        T.filter (fun v => G.degree v = 2) := by
      ext v; simp only [Finset.mem_filter]; constructor <;> intro h <;> simp_all
    have hf3 : (T.filter (fun v => ¬G.degree v = 1)).filter (fun v => ¬G.degree v = 2) =
        T.filter (fun v => G.degree v = 3) := by
      ext v
      simp only [Finset.mem_filter]
      have hpos := hdeg_pos v; have hle := hdeg_le3 v
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [h1, h2, hf2, hf3, add_assoc]
  have hS_card_eq : (S.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have := hpart S (fun _ => (1 : ℝ))
    simpa [S1, S2, S3] using this
  have hS_deg_eq : (∑ v ∈ S, (G.degree v : ℝ)) =
      (S1.card : ℝ) + 2 * (S2.card : ℝ) + 3 * (S3.card : ℝ) := by
    have h := hpart S (fun v => (G.degree v : ℝ))
    have e1 : ∑ v ∈ S1, (G.degree v : ℝ) = S1.card := by
      have : ∑ v ∈ S1, (G.degree v : ℝ) = ∑ _v ∈ S1, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp
    have e2 : ∑ v ∈ S2, (G.degree v : ℝ) = 2 * S2.card := by
      have : ∑ v ∈ S2, (G.degree v : ℝ) = ∑ _v ∈ S2, (2 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    have e3 : ∑ v ∈ S3, (G.degree v : ℝ) = 3 * S3.card := by
      have : ∑ v ∈ S3, (G.degree v : ℝ) = ∑ _v ∈ S3, (3 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    rw [h, e1, e2, e3]
  have hV_deg_eq : (∑ v : V, (G.degree v : ℝ)) =
      (V1.card : ℝ) + 2 * (V2.card : ℝ) + 3 * (V3.card : ℝ) := by
    have h := hpart Finset.univ (fun v => (G.degree v : ℝ))
    have e1 : ∑ v ∈ V1, (G.degree v : ℝ) = V1.card := by
      have : ∑ v ∈ V1, (G.degree v : ℝ) = ∑ _v ∈ V1, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp
    have e2 : ∑ v ∈ V2, (G.degree v : ℝ) = 2 * V2.card := by
      have : ∑ v ∈ V2, (G.degree v : ℝ) = ∑ _v ∈ V2, (2 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    have e3 : ∑ v ∈ V3, (G.degree v : ℝ) = 3 * V3.card := by
      have : ∑ v ∈ V3, (G.degree v : ℝ) = ∑ _v ∈ V3, (3 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    rw [h, e1, e2, e3]
  have hCW_eq : G.caroWeiSum =
      (V1.card : ℝ) / 2 + (V2.card : ℝ) / 3 + (V3.card : ℝ) / 4 := by
    rw [SimpleGraph.caroWeiSum_eq_sum_inv_degree_add_one]
    have h := hpart Finset.univ (fun v => (1 : ℝ) / ((G.degree v : ℝ) + 1))
    have e1 : ∑ v ∈ V1, (1 : ℝ) / ((G.degree v : ℝ) + 1) = (V1.card : ℝ) / 2 := by
      have : ∑ v ∈ V1, (1 : ℝ) / ((G.degree v : ℝ) + 1) = ∑ _v ∈ V1, ((1 : ℝ) / 2) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    have e2 : ∑ v ∈ V2, (1 : ℝ) / ((G.degree v : ℝ) + 1) = (V2.card : ℝ) / 3 := by
      have : ∑ v ∈ V2, (1 : ℝ) / ((G.degree v : ℝ) + 1) = ∑ _v ∈ V2, ((1 : ℝ) / 3) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    have e3 : ∑ v ∈ V3, (1 : ℝ) / ((G.degree v : ℝ) + 1) = (V3.card : ℝ) / 4 := by
      have : ∑ v ∈ V3, (1 : ℝ) / ((G.degree v : ℝ) + 1) = ∑ _v ∈ V3, ((1 : ℝ) / 4) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [this]; simp; ring
    rw [h, e1, e2, e3]
  have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hSsum_r : (∑ v ∈ S, (G.degree v : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hSsum
  have hs1_r : (S1.card : ℝ) ≤ (V1.card : ℝ) := by exact_mod_cast hs1
  have hs2_r : (S2.card : ℝ) ≤ (V2.card : ℝ) := by exact_mod_cast hs2
  have hV1_nn : (0 : ℝ) ≤ V1.card := Nat.cast_nonneg _
  rw [← hScard, hS_card_eq, hCW_eq]
  linarith

/-- For any finite graph with `4 ≤ G.maxDegree`, `a(G) ≤ (Δ(G) - 1) * caroWeiSum G`. -/
private lemma annihilationNum_le_sub_one_mul_caroWeiSum_of_four_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 4 ≤ G.maxDegree) :
    (G.annihilationNum : ℝ) ≤ ((G.maxDegree : ℝ) - 1) * G.caroWeiSum := by
  set n := Fintype.card V
  set m := G.edgeFinset.card
  set a := G.annihilationNum
  set Δ := G.maxDegree
  have ha_le_n : a ≤ n := SimpleGraph.annihilationNum_le_card G
  obtain ⟨S, hScard, hSsum⟩ :=
    (SimpleGraph.le_annihilationNum_iff_exists_finset_card_edgeFinset (G := G)).mp le_rfl
  -- Bound m ≤ (n - a) * Δ via complement Sᶜ
  have hm_le : m ≤ (n - a) * Δ := by
    have hsplit : ∑ v ∈ S, G.degree v + ∑ v ∈ Sᶜ, G.degree v = ∑ v : V, G.degree v :=
      Finset.sum_add_sum_compl S (fun v => G.degree v)
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hcompl_le : ∑ v ∈ Sᶜ, G.degree v ≤ Sᶜ.card * Δ := by
      calc ∑ v ∈ Sᶜ, G.degree v ≤ ∑ _v ∈ Sᶜ, Δ := Finset.sum_le_sum fun v _ => G.degree_le_maxDegree v
        _ = Sᶜ.card * Δ := by simp
    have hcompl_card : Sᶜ.card = n - a := by rw [Finset.card_compl, hScard]
    rw [hcompl_card] at hcompl_le
    omega
  -- Cauchy–Schwarz: n^2 ≤ (2m + n) * W
  have hCS : (n : ℝ) ^ 2 ≤ (2 * (m : ℝ) + (n : ℝ)) * G.caroWeiSum := by
    rw [SimpleGraph.caroWeiSum_eq_sum_inv_degree_add_one]
    have h1 : (∑ v : V, Real.sqrt ((G.degree v : ℝ) + 1) *
        Real.sqrt (((G.degree v : ℝ) + 1)⁻¹)) ^ 2 ≤
        (∑ v : V, Real.sqrt ((G.degree v : ℝ) + 1) ^ 2) *
        (∑ v : V, Real.sqrt (((G.degree v : ℝ) + 1)⁻¹) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hlhs : ∑ v : V, Real.sqrt ((G.degree v : ℝ) + 1) *
        Real.sqrt (((G.degree v : ℝ) + 1)⁻¹) = (n : ℝ) := by
      have hterm : ∀ v : V, Real.sqrt ((G.degree v : ℝ) + 1) *
          Real.sqrt (((G.degree v : ℝ) + 1)⁻¹) = 1 := fun v => by
        have hpos : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
        rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
      simp_rw [hterm]
      simp [n]
    have hrhs1 : ∑ v : V, Real.sqrt ((G.degree v : ℝ) + 1) ^ 2 = 2 * (m : ℝ) + (n : ℝ) := by
      have hterm : ∀ v : V, Real.sqrt ((G.degree v : ℝ) + 1) ^ 2 = (G.degree v : ℝ) + 1 := fun v =>
        Real.sq_sqrt (by positivity)
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (m : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [hhand]
    have hrhs2 : ∑ v : V, Real.sqrt (((G.degree v : ℝ) + 1)⁻¹) ^ 2 =
        ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun v _ => by rw [Real.sq_sqrt (by positivity), one_div]
    rwa [hlhs, hrhs1, hrhs2] at h1
  -- Exact sum-of-squares algebraic bound: a * (2m + n) ≤ (Δ - 1) * n^2
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) + (n : ℝ) := by
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have : Δ = 0 := by
        dsimp [Δ, SimpleGraph.maxDegree]
        simp
      omega
    positivity
  have hΔ4 : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hm_r : (m : ℝ) ≤ ((n : ℝ) - (a : ℝ)) * (Δ : ℝ) := by
    have : ((m : ℕ) : ℝ) ≤ (((n - a) * Δ : ℕ) : ℝ) := by exact_mod_cast hm_le
    rw [Nat.cast_mul, Nat.cast_sub ha_le_n] at this
    exact this
  have hquad : (a : ℝ) * (2 * (m : ℝ) + (n : ℝ)) ≤ ((Δ : ℝ) - 1) * (n : ℝ) ^ 2 := by
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hstep1 : (a : ℝ) * (2 * (m : ℝ) + (n : ℝ)) ≤
        (a : ℝ) * (2 * ((n : ℝ) - (a : ℝ)) * (Δ : ℝ) + (n : ℝ)) := by nlinarith
    have hsos : (0 : ℝ) ≤ (4 * (Δ : ℝ) * (a : ℝ) - (2 * (Δ : ℝ) + 1) * (n : ℝ)) ^ 2 +
        (4 * (Δ : ℝ) ^ 2 - 12 * (Δ : ℝ) - 1) * (n : ℝ) ^ 2 := by
      have hc : (0 : ℝ) ≤ 4 * (Δ : ℝ) ^ 2 - 12 * (Δ : ℝ) - 1 := by nlinarith
      nlinarith [sq_nonneg (4 * (Δ : ℝ) * (a : ℝ) - (2 * (Δ : ℝ) + 1) * (n : ℝ)), sq_nonneg (n : ℝ)]
    have hstep2 : (a : ℝ) * (2 * ((n : ℝ) - (a : ℝ)) * (Δ : ℝ) + (n : ℝ)) ≤
        ((Δ : ℝ) - 1) * (n : ℝ) ^ 2 := by nlinarith
    exact hstep1.trans hstep2
  have hmul : (a : ℝ) * (2 * (m : ℝ) + (n : ℝ)) ≤
      (((Δ : ℝ) - 1) * G.caroWeiSum) * (2 * (m : ℝ) + (n : ℝ)) := by
    calc (a : ℝ) * (2 * (m : ℝ) + (n : ℝ))
        ≤ ((Δ : ℝ) - 1) * (n : ℝ) ^ 2 := hquad
      _ ≤ ((Δ : ℝ) - 1) * ((2 * (m : ℝ) + (n : ℝ)) * G.caroWeiSum) := by nlinarith
      _ = (((Δ : ℝ) - 1) * G.caroWeiSum) * (2 * (m : ℝ) + (n : ℝ)) := by ring
  exact le_of_mul_le_mul_right hmul h2m_pos

end BridgeHelpers

/--
TxGraffiti [Conjecture 1](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$ with $\Delta(G) \ge 2$,
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)}.$$
-/
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hConn : G.Connected)
    (_hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
  have hR_le : (residue G : ℝ) ≤ (G.indepNum : ℝ) := by
    rw [fcResidue_eq_paperLib_residue]
    exact_mod_cast PaperLib.SimpleGraph.residue_le_indepNum G
  have hW_le : G.caroWeiSum ≤ (G.indepNum : ℝ) := SimpleGraph.caroWeiSum_le_indepNum G
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by
    have : 0 < G.maxDegree := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hΔ_pos, annihilationNumber_eq_annihilationNum]
  have ha_le : (G.annihilationNum : ℝ) ≤ ((G.maxDegree : ℝ) - 1) * (G.indepNum : ℝ) := by
    by_cases h2 : G.maxDegree = 2
    · have ha_eq : G.annihilationNum = G.indepNum :=
        _hConn.annihilationNum_eq_indepNum_of_maxDegree_le_two (by omega)
      rw [ha_eq, h2]; norm_num
    · by_cases h3 : G.maxDegree = 3
      · have h1 := annihilationNum_le_two_mul_caroWeiSum_of_maxDegree_three G _hConn h3
        rw [h3]; norm_num; linarith
      · have h4 : 4 ≤ G.maxDegree := by omega
        have h1 := annihilationNum_le_sub_one_mul_caroWeiSum_of_four_le G h4
        have hΔ1 : (0 : ℝ) ≤ (G.maxDegree : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast _hDeg
          linarith
        nlinarith
  linarith

end Arxiv.«2507.17780»

#print axioms Arxiv.«2507.17780».tx_graffiti_conjecture_1
