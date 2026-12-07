import Mathlib

open SimpleGraph

namespace Mathoverflow210811

variable {V : Type*}

/-- The number of connected components of the graph $G - S$ obtained from $G$ by deleting the
vertices in $S$. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph
leaves at most $|S| / t$ components, that is, $t \cdot c(G - S) \leq |S|$ whenever
$c(G - S) > 1$ [KaVa18]. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of $G$ is $t$: the graph is $t$-tough, but not $t'$-tough for any $t' > t$. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph $G$ is minimally $t$-tough if the toughness of $G$ is $t$ and the deletion of any
edge from $G$ decreases the toughness [KSV18]. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

section Counterexample

private def circ10 : SimpleGraph (ZMod 10) where
  Adj u v := v - u = 1 ∨ v - u = 4 ∨ v - u = 6 ∨ v - u = 9
  symm := ⟨fun u v h => by
    have hneg : u - v = -(v - u) := by ring
    rw [hneg]
    rcases h with h | h | h | h <;> rw [h] <;> decide⟩
  loopless := ⟨fun u h => by
    simp only [sub_self] at h
    rcases h with h | h | h | h <;> exact absurd h (by decide)⟩

private instance (u v : ZMod 10) : Decidable (circ10.Adj u v) := by
  unfold circ10; infer_instance

private lemma circ10_adj_iff (u v : ZMod 10) :
    circ10.Adj u v ↔ v - u = 1 ∨ v - u = 4 ∨ v - u = 6 ∨ v - u = 9 := Iff.rfl

private lemma circ10_degree (v : ZMod 10) : circ10.degree v = 4 := by
  have h : ∀ u : ZMod 10, circ10.degree u = 4 := by decide
  exact h v

private lemma circ10_adj_translate (c u v : ZMod 10) :
    circ10.Adj (u + c) (v + c) ↔ circ10.Adj u v := by
  simp [circ10_adj_iff]

private lemma circ10_adj_sub (c u v : ZMod 10) :
    circ10.Adj (u - c) (v - c) ↔ circ10.Adj u v := by
  simp [circ10_adj_iff]

private lemma circ10_adj_zero_sub (a x : ZMod 10) :
    circ10.Adj 0 (x - a) ↔ circ10.Adj a x := by
  rw [← sub_self a, circ10_adj_sub]

private lemma circ10_adj_sub_zero (a x : ZMod 10) :
    circ10.Adj (x - a) 0 ↔ circ10.Adj x a := by
  rw [← sub_self a, circ10_adj_sub]

-- Every 4-vertex independent set in circ10 has every external vertex adjacent to >= 2 of its vertices
private lemma circ10_indep4_external_two_neighbors :
    ∀ (a b c d : ZMod 10),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬circ10.Adj a b → ¬circ10.Adj a c → ¬circ10.Adj a d →
      ¬circ10.Adj b c → ¬circ10.Adj b d → ¬circ10.Adj c d →
      ∀ v : ZMod 10, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        (circ10.Adj v a ∧ circ10.Adj v b) ∨
        (circ10.Adj v a ∧ circ10.Adj v c) ∨
        (circ10.Adj v a ∧ circ10.Adj v d) ∨
        (circ10.Adj v b ∧ circ10.Adj v c) ∨
        (circ10.Adj v b ∧ circ10.Adj v d) ∨
        (circ10.Adj v c ∧ circ10.Adj v d) := by
  suffices h0 : ∀ (b c d : ZMod 10),
      (0 : ZMod 10) ≠ b → (0 : ZMod 10) ≠ c → (0 : ZMod 10) ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬circ10.Adj 0 b → ¬circ10.Adj 0 c → ¬circ10.Adj 0 d →
      ¬circ10.Adj b c → ¬circ10.Adj b d → ¬circ10.Adj c d →
      ∀ v : ZMod 10, v ≠ 0 → v ≠ b → v ≠ c → v ≠ d →
        (circ10.Adj v 0 ∧ circ10.Adj v b) ∨
        (circ10.Adj v 0 ∧ circ10.Adj v c) ∨
        (circ10.Adj v 0 ∧ circ10.Adj v d) ∨
        (circ10.Adj v b ∧ circ10.Adj v c) ∨
        (circ10.Adj v b ∧ circ10.Adj v d) ∨
        (circ10.Adj v c ∧ circ10.Adj v d) by
    intro a b c d hab hac had hbc hbd hcd h1 h2 h3 h4 h5 h6 v hva hvb hvc hvd
    have htr := h0 (b - a) (c - a) (d - a)
      (sub_ne_zero.mpr hab.symm).symm
      (sub_ne_zero.mpr hac.symm).symm
      (sub_ne_zero.mpr had.symm).symm
      (fun h => hbc (sub_left_inj.mp h))
      (fun h => hbd (sub_left_inj.mp h))
      (fun h => hcd (sub_left_inj.mp h))
      ((circ10_adj_zero_sub a b).not.mpr h1)
      ((circ10_adj_zero_sub a c).not.mpr h2)
      ((circ10_adj_zero_sub a d).not.mpr h3)
      ((circ10_adj_sub a b c).not.mpr h4)
      ((circ10_adj_sub a b d).not.mpr h5)
      ((circ10_adj_sub a c d).not.mpr h6)
      (v - a)
      (sub_ne_zero.mpr hva)
      (fun h => hvb (sub_left_inj.mp h))
      (fun h => hvc (sub_left_inj.mp h))
      (fun h => hvd (sub_left_inj.mp h))
    simpa [circ10_adj_sub_zero, circ10_adj_sub] using htr
  decide

private lemma reach_step {S : Set (ZMod 10)} {u v : ZMod 10}
    (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ) (hadj : circ10.Adj u v) :
    (circ10.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Adj.reachable hadj

private lemma reach_path2 {S : Set (ZMod 10)} {a m b : ZMod 10}
    (ha : a ∈ Sᶜ) (hm : m ∈ Sᶜ) (hb : b ∈ Sᶜ)
    (h1 : circ10.Adj a m) (h2 : circ10.Adj m b) :
    (circ10.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  (reach_step ha hm h1).trans (reach_step hm hb h2)

private lemma reach_path3 {S : Set (ZMod 10)} {a m1 m2 b : ZMod 10}
    (ha : a ∈ Sᶜ) (hm1 : m1 ∈ Sᶜ) (hm2 : m2 ∈ Sᶜ) (hb : b ∈ Sᶜ)
    (h1 : circ10.Adj a m1) (h2 : circ10.Adj m1 m2) (h3 : circ10.Adj m2 b) :
    (circ10.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  (reach_step ha hm1 h1).trans ((reach_step hm1 hm2 h2).trans (reach_step hm2 hb h3))

private lemma exists_disjoint_of_card_le_three (T : Set (ZMod 10)) (hT : T.ncard ≤ 3)
    (A B C D : Finset (ZMod 10))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (∀ z ∈ A, z ∉ T) ∨ (∀ z ∈ B, z ∉ T) ∨ (∀ z ∈ C, z ∉ T) ∨ (∀ z ∈ D, z ∉ T) := by
  classical
  have hcard_fin : T.toFinset.card ≤ 3 := by
    rwa [Set.ncard_eq_toFinset_card'] at hT
  by_contra h
  push Not at h
  obtain ⟨⟨a, haA, haT⟩, ⟨b, hbB, hbT⟩, ⟨c, hcC, hcT⟩, ⟨e, heD, heT⟩⟩ := h
  have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hAB haA (heq ▸ hbB)
  have hac : a ≠ c := fun heq => Finset.disjoint_left.mp hAC haA (heq ▸ hcC)
  have hae : a ≠ e := fun heq => Finset.disjoint_left.mp hAD haA (heq ▸ heD)
  have hbc : b ≠ c := fun heq => Finset.disjoint_left.mp hBC hbB (heq ▸ hcC)
  have hbe : b ≠ e := fun heq => Finset.disjoint_left.mp hBD hbB (heq ▸ heD)
  have hce : c ≠ e := fun heq => Finset.disjoint_left.mp hCD hcC (heq ▸ heD)
  have hsub : ({a, b, c, e} : Finset (ZMod 10)) ⊆ T.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Set.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, e} : Finset (ZMod 10)).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hae, hbc, hbe, hce]
  have hle := Finset.card_le_card hsub
  omega

private lemma zmod10_cases (d : ZMod 10) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
  decide +revert

-- 4-connectivity of circ10: if |S| ≤ 3, any two vertices in Sᶜ are reachable in circ10.induce Sᶜ
private lemma circ10_connected_of_card_le_three (S : Set (ZMod 10)) (hS : S.ncard ≤ 3) :
    ∀ x y : ↑Sᶜ, (circ10.induce Sᶜ).Reachable x y := by
  have h0_to_d : ∀ (T : Set (ZMod 10)), T.ncard ≤ 3 →
      ∀ (d : ZMod 10) (h0 : (0 : ZMod 10) ∈ Tᶜ) (hd : d ∈ Tᶜ),
      (circ10.induce Tᶜ).Reachable ⟨0, h0⟩ ⟨d, hd⟩ := by
    intro T hT d h0 hd
    rcases zmod10_cases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.refl _
    · exact reach_step h0 hd (by decide)
    · rcases exists_disjoint_of_card_le_three T hT {1} {4, 8} {6} {9, 3}
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h | h | h | h
      · exact reach_path2 h0 (h 1 (by simp)) hd (by decide) (by decide)
      · exact reach_path3 h0 (h 4 (by simp)) (h 8 (by simp)) hd (by decide) (by decide) (by decide)
      · exact reach_path2 h0 (h 6 (by simp)) hd (by decide) (by decide)
      · exact reach_path3 h0 (h 9 (by simp)) (h 3 (by simp)) hd (by decide) (by decide) (by decide)
    · rcases exists_disjoint_of_card_le_three T hT {1, 2} {4} {6, 7} {9}
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h | h | h | h
      · exact reach_path3 h0 (h 1 (by simp)) (h 2 (by simp)) hd (by decide) (by decide) (by decide)
      · exact reach_path2 h0 (h 4 (by simp)) hd (by decide) (by decide)
      · exact reach_path3 h0 (h 6 (by simp)) (h 7 (by simp)) hd (by decide) (by decide) (by decide)
      · exact reach_path2 h0 (h 9 (by simp)) hd (by decide) (by decide)
    · exact reach_step h0 hd (by decide)
    · rcases exists_disjoint_of_card_le_three T hT {1} {4} {6} {9}
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h | h | h | h
      · exact reach_path2 h0 (h 1 (by simp)) hd (by decide) (by decide)
      · exact reach_path2 h0 (h 4 (by simp)) hd (by decide) (by decide)
      · exact reach_path2 h0 (h 6 (by simp)) hd (by decide) (by decide)
      · exact reach_path2 h0 (h 9 (by simp)) hd (by decide) (by decide)
    · exact reach_step h0 hd (by decide)
    · rcases exists_disjoint_of_card_le_three T hT {9, 8} {6} {4, 3} {1}
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h | h | h | h
      · exact reach_path3 h0 (h 9 (by simp)) (h 8 (by simp)) hd (by decide) (by decide) (by decide)
      · exact reach_path2 h0 (h 6 (by simp)) hd (by decide) (by decide)
      · exact reach_path3 h0 (h 4 (by simp)) (h 3 (by simp)) hd (by decide) (by decide) (by decide)
      · exact reach_path2 h0 (h 1 (by simp)) hd (by decide) (by decide)
    · rcases exists_disjoint_of_card_le_three T hT {9} {6, 2} {4} {1, 7}
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h | h | h | h
      · exact reach_path2 h0 (h 9 (by simp)) hd (by decide) (by decide)
      · exact reach_path3 h0 (h 6 (by simp)) (h 2 (by simp)) hd (by decide) (by decide) (by decide)
      · exact reach_path2 h0 (h 4 (by simp)) hd (by decide) (by decide)
      · exact reach_path3 h0 (h 1 (by simp)) (h 7 (by simp)) hd (by decide) (by decide) (by decide)
    · exact reach_step h0 hd (by decide)
  intro ⟨a, ha⟩ ⟨b, hb⟩
  let T : Set (ZMod 10) := (fun z => z - a) '' S
  have hT_card : T.ncard ≤ 3 := by
    have hinj : Function.Injective (fun z : ZMod 10 => z - a) := fun u v h => by
      simpa using congrArg (· + a) h
    rw [Set.ncard_image_of_injective S hinj]
    exact hS
  have h0T : (0 : ZMod 10) ∈ Tᶜ := by
    rintro ⟨z, hz, hza⟩
    have : z = a := sub_eq_zero.mp hza
    exact ha (this ▸ hz)
  have hbaT : b - a ∈ Tᶜ := by
    rintro ⟨z, hz, hza⟩
    have : z = b := sub_left_inj.mp hza
    exact hb (this ▸ hz)
  obtain ⟨w⟩ := h0_to_d T hT_card (b - a) h0T hbaT
  let f : (circ10.induce Tᶜ) →g (circ10.induce Sᶜ) :=
    { toFun := fun z => ⟨z.1 + a, fun h => z.2 ⟨z.1 + a, h, by ring⟩⟩
      map_rel' := fun h => (circ10_adj_translate a _ _).mpr h }
  have hreach := (w.map f).reachable
  convert hreach using 1
  · apply Subtype.ext; change a = 0 + a; ring
  · apply Subtype.ext; change b = (b - a) + a; ring

private lemma circ10_numComponents_le_one_of_card_le_three (S : Set (ZMod 10)) (hS : S.ncard ≤ 3) :
    numComponents circ10 S ≤ 1 := by
  have hsub : Subsingleton (circ10.induce Sᶜ).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ x =>
    induction d using ConnectedComponent.ind with | _ y =>
    exact ConnectedComponent.sound (circ10_connected_of_card_le_three S hS x y)
  exact Finite.card_le_one_iff_subsingleton.mpr hsub

private lemma circ10_numComponents_le_four (S : Set (ZMod 10)) :
    numComponents circ10 S ≤ 4 := by
  classical
  by_contra hgt
  push Not at hgt
  have hcard : 5 ≤ Fintype.card (circ10.induce Sᶜ).ConnectedComponent := by
    have hge5 : 5 ≤ numComponents circ10 S := hgt
    rwa [numComponents, Nat.card_eq_fintype_card] at hge5
  let e := Fintype.equivFin (circ10.induce Sᶜ).ConnectedComponent
  have h5 : ∀ i : Fin 5, ∃ x : ↑Sᶜ, (circ10.induce Sᶜ).connectedComponentMk x = e.symm ⟨i.1, by omega⟩ :=
    fun i => Quot.exists_rep _
  choose rep hrep using h5
  have hinj : ∀ i j : Fin 5, i ≠ j → ¬ (circ10.induce Sᶜ).Reachable (rep i) (rep j) := by
    intro i j hij hr
    have heq : (circ10.induce Sᶜ).connectedComponentMk (rep i) =
        (circ10.induce Sᶜ).connectedComponentMk (rep j) := ConnectedComponent.sound hr
    rw [hrep i, hrep j] at heq
    have hval := congrArg Fin.val (e.symm.injective heq)
    exact hij (Fin.ext hval)
  have hne : ∀ i j : Fin 5, i ≠ j → (rep i).1 ≠ (rep j).1 := fun i j hij h =>
    hinj i j hij (Subtype.ext h ▸ Reachable.refl _)
  have hnadj : ∀ i j : Fin 5, i ≠ j → ¬circ10.Adj (rep i).1 (rep j).1 := fun i j hij hadj =>
    hinj i j hij (Adj.reachable hadj)
  have htwo := circ10_indep4_external_two_neighbors
    (rep 0).1 (rep 1).1 (rep 2).1 (rep 3).1
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    (hnadj 0 1 (by decide)) (hnadj 0 2 (by decide)) (hnadj 0 3 (by decide))
    (hnadj 1 2 (by decide)) (hnadj 1 3 (by decide)) (hnadj 2 3 (by decide))
    (rep 4).1 (hne 4 0 (by decide)) (hne 4 1 (by decide)) (hne 4 2 (by decide)) (hne 4 3 (by decide))
  rcases htwo with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact hnadj 4 0 (by decide) h
  · exact hnadj 4 0 (by decide) h
  · exact hnadj 4 0 (by decide) h
  · exact hnadj 4 1 (by decide) h
  · exact hnadj 4 1 (by decide) h
  · exact hnadj 4 2 (by decide) h

private lemma circ10_numComponents_le_three_of_card_le_five (S : Set (ZMod 10)) (hS : S.ncard ≤ 5) :
    numComponents circ10 S ≤ 3 := by
  classical
  by_contra hgt
  push Not at hgt
  have hcard : 4 ≤ Fintype.card (circ10.induce Sᶜ).ConnectedComponent := by
    have hge4 : 4 ≤ numComponents circ10 S := hgt
    rwa [numComponents, Nat.card_eq_fintype_card] at hge4
  let e := Fintype.equivFin (circ10.induce Sᶜ).ConnectedComponent
  have h4 : ∀ i : Fin 4, ∃ x : ↑Sᶜ, (circ10.induce Sᶜ).connectedComponentMk x = e.symm ⟨i.1, by omega⟩ :=
    fun i => Quot.exists_rep _
  choose rep hrep using h4
  have hinj : ∀ i j : Fin 4, i ≠ j → ¬ (circ10.induce Sᶜ).Reachable (rep i) (rep j) := by
    intro i j hij hr
    have heq : (circ10.induce Sᶜ).connectedComponentMk (rep i) =
        (circ10.induce Sᶜ).connectedComponentMk (rep j) := ConnectedComponent.sound hr
    rw [hrep i, hrep j] at heq
    have hval := congrArg Fin.val (e.symm.injective heq)
    exact hij (Fin.ext hval)
  have hne : ∀ i j : Fin 4, i ≠ j → (rep i).1 ≠ (rep j).1 := fun i j hij h =>
    hinj i j hij (Subtype.ext h ▸ Reachable.refl _)
  have hnadj : ∀ i j : Fin 4, i ≠ j → ¬circ10.Adj (rep i).1 (rep j).1 := fun i j hij hadj =>
    hinj i j hij (Adj.reachable hadj)
  have hSc_card : 5 ≤ Sᶜ.toFinset.card := by
    have hsum : S.toFinset.card + Sᶜ.toFinset.card = 10 := by
      have hdisj : Disjoint S.toFinset Sᶜ.toFinset := by
        rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2; exact hz2 hz1
      have hunion : S.toFinset ∪ Sᶜ.toFinset = Finset.univ := by
        ext z; simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      rfl
    have hSfin : S.toFinset.card ≤ 5 := by rwa [Set.ncard_eq_toFinset_card'] at hS
    omega
  let R : Finset (ZMod 10) := {(rep 0).1, (rep 1).1, (rep 2).1, (rep 3).1}
  have hR_card : R.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
    simp
  have hdiff_ne : (Sᶜ.toFinset \ R).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Sᶜ.toFinset ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Set.mem_toFinset] at hv
  obtain ⟨hvSc, hvR⟩ := hv
  simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or] at hvR
  obtain ⟨hv0, hv1, hv2, hv3⟩ := hvR
  have htwo := circ10_indep4_external_two_neighbors
    (rep 0).1 (rep 1).1 (rep 2).1 (rep 3).1
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    (hnadj 0 1 (by decide)) (hnadj 0 2 (by decide)) (hnadj 0 3 (by decide))
    (hnadj 1 2 (by decide)) (hnadj 1 3 (by decide)) (hnadj 2 3 (by decide))
    v hv0 hv1 hv2 hv3
  rcases htwo with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact hinj 0 1 (by decide) (reach_path2 (rep 0).2 hvSc (rep 1).2 hA.symm hB)
  · exact hinj 0 2 (by decide) (reach_path2 (rep 0).2 hvSc (rep 2).2 hA.symm hB)
  · exact hinj 0 3 (by decide) (reach_path2 (rep 0).2 hvSc (rep 3).2 hA.symm hB)
  · exact hinj 1 2 (by decide) (reach_path2 (rep 1).2 hvSc (rep 2).2 hA.symm hB)
  · exact hinj 1 3 (by decide) (reach_path2 (rep 1).2 hvSc (rep 3).2 hA.symm hB)
  · exact hinj 2 3 (by decide) (reach_path2 (rep 2).2 hvSc (rep 3).2 hA.symm hB)

private lemma circ10_isTough : IsTough circ10 (4 / 3 : ℝ) := by
  intro S hcomp
  by_cases h3 : S.ncard ≤ 3
  · exfalso
    have := circ10_numComponents_le_one_of_card_le_three S h3
    omega
  · by_cases h5 : S.ncard ≤ 5
    · have hc := circ10_numComponents_le_three_of_card_le_five S h5
      have hcR : (numComponents circ10 S : ℝ) ≤ 3 := by exact_mod_cast hc
      have hSR : (4 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast (show 4 ≤ S.ncard by omega)
      linarith
    · have hc := circ10_numComponents_le_four S
      have hcR : (numComponents circ10 S : ℝ) ≤ 4 := by exact_mod_cast hc
      have hSR : (6 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast (show 6 ≤ S.ncard by omega)
      linarith

private lemma le_numComponents_of_unreachable {W : Type*} [Finite W] {G : SimpleGraph W}
    {S : Set W} {k : ℕ} (pts : Fin k → ↑Sᶜ)
    (hunreach : ∀ i j : Fin k, i ≠ j → ¬ (G.induce Sᶜ).Reachable (pts i) (pts j)) :
    k ≤ numComponents G S := by
  let f : Fin k → (G.induce Sᶜ).ConnectedComponent :=
    fun i => (G.induce Sᶜ).connectedComponentMk (pts i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hunreach i j hne (ConnectedComponent.exact hij)
  have hle := Nat.card_le_card_of_injective f hinj
  simpa [numComponents] using hle

private lemma not_reachable_of_isolated {W : Type*} {H : SimpleGraph W} {u v : W}
    (huv : u ≠ v) (hiso : ∀ w, ¬H.Adj u w) : ¬H.Reachable u v := by
  rintro ⟨w⟩
  cases w with
  | nil => exact huv rfl
  | cons hadj _ => exact hiso _ hadj

private lemma sub_ne_of_val_ne {W : Type*} {P : W → Prop} {a b : Subtype P}
    (h : a.1 ≠ b.1) : a ≠ b := fun heq => h (congrArg Subtype.val heq)

private lemma circ10_not_isTough_gt {t' : ℝ} (ht' : (4 / 3 : ℝ) < t') :
    ¬ IsTough circ10 t' := by
  intro ht
  let S₀ : Set (ZMod 10) := {0, 2, 5, 7}
  have h1 : (1 : ZMod 10) ∈ S₀ᶜ := by simp [S₀]; decide
  have h6 : (6 : ZMod 10) ∈ S₀ᶜ := by simp [S₀]; decide
  have h3 : (3 : ZMod 10) ∈ S₀ᶜ := by simp [S₀]; decide
  have hiso1 : ∀ w : ↑S₀ᶜ, ¬ (circ10.induce S₀ᶜ).Adj ⟨1, h1⟩ w := by
    rintro ⟨w, hw⟩ hadj
    have hnb : ∀ z : ZMod 10, circ10.Adj 1 z → z ∈ ({0, 2, 5, 7} : Finset (ZMod 10)) := by decide
    have hmem := hnb w hadj
    exact hw (by simpa [S₀] using hmem)
  have hiso6 : ∀ w : ↑S₀ᶜ, ¬ (circ10.induce S₀ᶜ).Adj ⟨6, h6⟩ w := by
    rintro ⟨w, hw⟩ hadj
    have hnb : ∀ z : ZMod 10, circ10.Adj 6 z → z ∈ ({0, 2, 5, 7} : Finset (ZMod 10)) := by decide
    have hmem := hnb w hadj
    exact hw (by simpa [S₀] using hmem)
  let pts : Fin 3 → ↑S₀ᶜ := ![⟨1, h1⟩, ⟨6, h6⟩, ⟨3, h3⟩]
  have h3le : 3 ≤ numComponents circ10 S₀ := by
    refine le_numComponents_of_unreachable pts ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso6
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso6
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1 hr.symm
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso6 hr.symm
  have hS0_card : S₀.ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card']
    have : S₀.toFinset = {0, 2, 5, 7} := by ext z; simp [S₀]
    rw [this]; decide
  have hineq := ht S₀ (by omega)
  rw [hS0_card] at hineq
  norm_num at hineq
  have h3R : (3 : ℝ) ≤ (numComponents circ10 S₀ : ℝ) := by exact_mod_cast h3le
  nlinarith

private lemma circ10_del01_not_tough :
    ¬ IsTough (circ10.deleteEdges {s((0 : ZMod 10), 1)}) (4 / 3 : ℝ) := by
  intro ht
  let S₁ : Set (ZMod 10) := {2, 4, 5, 7, 9}
  have h0 : (0 : ZMod 10) ∈ S₁ᶜ := by simp [S₁]; decide
  have h1 : (1 : ZMod 10) ∈ S₁ᶜ := by simp [S₁]; decide
  have h3 : (3 : ZMod 10) ∈ S₁ᶜ := by simp [S₁]; decide
  have h8 : (8 : ZMod 10) ∈ S₁ᶜ := by simp [S₁]; decide
  have hiso1 : ∀ w : ↑S₁ᶜ, ¬ ((circ10.deleteEdges {s((0 : ZMod 10), 1)}).induce S₁ᶜ).Adj ⟨1, h1⟩ w := by
    rintro ⟨w, hw⟩ ⟨hadj, hne⟩
    have hnb : ∀ z : ZMod 10, circ10.Adj 1 z → z ∉ ({2, 4, 5, 7, 9} : Finset (ZMod 10)) → z = 0 := by
      decide
    have hw0 : w = 0 := hnb w hadj (by simpa [S₁] using hw)
    subst hw0
    apply hne
    exact ⟨Sym2.eq_swap, by simp; decide⟩
  have hiso3 : ∀ w : ↑S₁ᶜ, ¬ ((circ10.deleteEdges {s((0 : ZMod 10), 1)}).induce S₁ᶜ).Adj ⟨3, h3⟩ w := by
    rintro ⟨w, hw⟩ ⟨hadj, _⟩
    have hnb : ∀ z : ZMod 10, circ10.Adj 3 z → z ∈ ({2, 4, 5, 7, 9} : Finset (ZMod 10)) := by decide
    exact hw (by simpa [S₁] using hnb w hadj)
  have hiso8 : ∀ w : ↑S₁ᶜ, ¬ ((circ10.deleteEdges {s((0 : ZMod 10), 1)}).induce S₁ᶜ).Adj ⟨8, h8⟩ w := by
    rintro ⟨w, hw⟩ ⟨hadj, _⟩
    have hnb : ∀ z : ZMod 10, circ10.Adj 8 z → z ∈ ({2, 4, 5, 7, 9} : Finset (ZMod 10)) := by decide
    exact hw (by simpa [S₁] using hnb w hadj)
  let pts : Fin 4 → ↑S₁ᶜ := ![⟨0, h0⟩, ⟨1, h1⟩, ⟨3, h3⟩, ⟨8, h8⟩]
  have h4le : 4 ≤ numComponents (circ10.deleteEdges {s((0 : ZMod 10), 1)}) S₁ := by
    refine le_numComponents_of_unreachable pts ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1 hr.symm
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso3 hr.symm
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso8 hr.symm
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso1
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso3
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso3
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso3
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso8
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso8
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso8
  have hS1_card : S₁.ncard = 5 := by
    rw [Set.ncard_eq_toFinset_card']
    have : S₁.toFinset = {2, 4, 5, 7, 9} := by ext z; simp [S₁]
    rw [this]; decide
  have hineq := ht S₁ (by omega)
  rw [hS1_card] at hineq
  norm_num at hineq
  have h4R : (4 : ℝ) ≤ (numComponents (circ10.deleteEdges {s((0 : ZMod 10), 1)}) S₁ : ℝ) := by
    exact_mod_cast h4le
  linarith

private lemma circ10_del04_not_tough :
    ¬ IsTough (circ10.deleteEdges {s((0 : ZMod 10), 4)}) (4 / 3 : ℝ) := by
  intro ht
  let S₄ : Set (ZMod 10) := {1, 3, 5, 6, 8}
  have h0 : (0 : ZMod 10) ∈ S₄ᶜ := by simp [S₄]; decide
  have h2 : (2 : ZMod 10) ∈ S₄ᶜ := by simp [S₄]; decide
  have h4 : (4 : ZMod 10) ∈ S₄ᶜ := by simp [S₄]; decide
  have h7 : (7 : ZMod 10) ∈ S₄ᶜ := by simp [S₄]; decide
  have hiso4 : ∀ w : ↑S₄ᶜ, ¬ ((circ10.deleteEdges {s((0 : ZMod 10), 4)}).induce S₄ᶜ).Adj ⟨4, h4⟩ w := by
    rintro ⟨w, hw⟩ ⟨hadj, hne⟩
    have hnb : ∀ z : ZMod 10, circ10.Adj 4 z → z ∉ ({1, 3, 5, 6, 8} : Finset (ZMod 10)) → z = 0 := by
      decide
    have hw0 : w = 0 := hnb w hadj (by simpa [S₄] using hw)
    subst hw0
    apply hne
    exact ⟨Sym2.eq_swap, by simp; decide⟩
  have hiso2 : ∀ w : ↑S₄ᶜ, ¬ ((circ10.deleteEdges {s((0 : ZMod 10), 4)}).induce S₄ᶜ).Adj ⟨2, h2⟩ w := by
    rintro ⟨w, hw⟩ ⟨hadj, _⟩
    have hnb : ∀ z : ZMod 10, circ10.Adj 2 z → z ∈ ({1, 3, 5, 6, 8} : Finset (ZMod 10)) := by decide
    exact hw (by simpa [S₄] using hnb w hadj)
  have hiso7 : ∀ w : ↑S₄ᶜ, ¬ ((circ10.deleteEdges {s((0 : ZMod 10), 4)}).induce S₄ᶜ).Adj ⟨7, h7⟩ w := by
    rintro ⟨w, hw⟩ ⟨hadj, _⟩
    have hnb : ∀ z : ZMod 10, circ10.Adj 7 z → z ∈ ({1, 3, 5, 6, 8} : Finset (ZMod 10)) := by decide
    exact hw (by simpa [S₄] using hnb w hadj)
  let pts : Fin 4 → ↑S₄ᶜ := ![⟨0, h0⟩, ⟨2, h2⟩, ⟨4, h4⟩, ⟨7, h7⟩]
  have h4le : 4 ≤ numComponents (circ10.deleteEdges {s((0 : ZMod 10), 4)}) S₄ := by
    refine le_numComponents_of_unreachable pts ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso2 hr.symm
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso4 hr.symm
    · intro hr; exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso7 hr.symm
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso2
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso2
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso2
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso4
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso4
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso4
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso7
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso7
    · exact not_reachable_of_isolated (sub_ne_of_val_ne (by simp [pts]; decide)) hiso7
  have hS4_card : S₄.ncard = 5 := by
    rw [Set.ncard_eq_toFinset_card']
    have : S₄.toFinset = {1, 3, 5, 6, 8} := by ext z; simp [S₄]
    rw [this]; decide
  have hineq := ht S₄ (by omega)
  rw [hS4_card] at hineq
  norm_num at hineq
  have h4R : (4 : ℝ) ≤ (numComponents (circ10.deleteEdges {s((0 : ZMod 10), 4)}) S₄ : ℝ) := by
    exact_mod_cast h4le
  linarith

private lemma isTough_iff_of_iso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) (t : ℝ) : IsTough G₁ t ↔ IsTough G₂ t := by
  have hcomp : ∀ S : Set W₁,
      numComponents G₁ S = numComponents G₂ (e '' S) := by
    intro S
    unfold numComponents
    have heq : (G₁.induce Sᶜ) ≃g (G₂.induce (e '' S)ᶜ) :=
      { toFun := fun x => ⟨e x.1, by
          rintro ⟨y, hy, hyx⟩
          exact x.2 ((e.injective hyx) ▸ hy)⟩
        invFun := fun y => ⟨e.symm y.1, fun h => y.2 ⟨e.symm y.1, h, e.apply_symm_apply _⟩⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := fun {a b} => e.map_rel_iff }
    exact Nat.card_congr heq.connectedComponentEquiv
  constructor
  · intro h1 S₂ h2
    let S₁ : Set W₁ := e.symm '' S₂
    have him : e '' S₁ = S₂ := by
      ext y; simp [S₁]
    have hc : numComponents G₁ S₁ = numComponents G₂ S₂ := by
      rw [hcomp S₁, him]
    have hnc : S₁.ncard = S₂.ncard := Set.ncard_image_of_injective S₂ e.symm.injective
    rw [← hc, ← hnc]
    exact h1 S₁ (hc ▸ h2)
  · intro h2 S₁ h1
    have hc : numComponents G₁ S₁ = numComponents G₂ (e '' S₁) := hcomp S₁
    have hnc : (e '' S₁).ncard = S₁.ncard := Set.ncard_image_of_injective S₁ e.injective
    rw [hc, ← hnc]
    exact h2 (e '' S₁) (hc ▸ h1)

private def circ10_del_translate_iso (c a b : ZMod 10) :
    (circ10.deleteEdges {s(a, b)}) ≃g (circ10.deleteEdges {s(a + c, b + c)}) where
  toFun z := z + c
  invFun z := z - c
  left_inv z := by ring
  right_inv z := by ring
  map_rel_iff' := by
    intro u v
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hadj, hne⟩
      refine ⟨(circ10_adj_translate c u v).mp hadj, fun h => hne ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · rintro ⟨hadj, hne⟩
      refine ⟨(circ10_adj_translate c u v).mpr hadj, fun h => hne ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : u = a := by simpa using congrArg (· - c) h1
        have h2' : v = b := by simpa using congrArg (· - c) h2
        rw [h1', h2']
      · have h1' : u = b := by simpa using congrArg (· - c) h1
        have h2' : v = a := by simpa using congrArg (· - c) h2
        rw [h1', h2', Sym2.eq_swap]

private lemma circ10_isMinimallyTough : IsMinimallyTough circ10 (4 / 3 : ℝ) := by
  refine ⟨⟨circ10_isTough, fun t' ht' => circ10_not_isTough_gt ht'⟩, ?_⟩
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at he
  rcases he with h1 | h4 | h6 | h9
  · have hv : v = u + 1 := by linear_combination h1
    subst hv
    have hiso := circ10_del_translate_iso u 0 1
    simpa [zero_add, add_comm] using
      (isTough_iff_of_iso hiso (4 / 3 : ℝ)).not.mp circ10_del01_not_tough
  · have hv : v = u + 4 := by linear_combination h4
    subst hv
    have hiso := circ10_del_translate_iso u 0 4
    simpa [zero_add, add_comm] using
      (isTough_iff_of_iso hiso (4 / 3 : ℝ)).not.mp circ10_del04_not_tough
  · have hu : u = v + 4 := by
      have hneg6 : -(6 : ZMod 10) = 4 := by decide
      have h' : u - v = 4 := by rw [← hneg6, ← h6]; ring
      linear_combination h'
    subst hu
    have hiso := circ10_del_translate_iso v 0 4
    have hsw : s(v + 4, v) = s(0 + v, 4 + v) := by
      rw [zero_add, add_comm 4 v, Sym2.eq_swap]
    rw [hsw]
    exact (isTough_iff_of_iso hiso (4 / 3 : ℝ)).not.mp circ10_del04_not_tough
  · have hu : u = v + 1 := by
      have hneg9 : -(9 : ZMod 10) = 1 := by decide
      have h' : u - v = 1 := by rw [← hneg9, ← h9]; ring
      linear_combination h'
    subst hu
    have hiso := circ10_del_translate_iso v 0 1
    have hsw : s(v + 1, v) = s(0 + v, 1 + v) := by
      rw [zero_add, add_comm 1 v, Sym2.eq_swap]
    rw [hsw]
    exact (isTough_iff_of_iso hiso (4 / 3 : ℝ)).not.mp circ10_del01_not_tough

end Counterexample

/--
The generalised Kriesell conjecture of Katona and Varga [KaVa18] says that every minimally
$t$-tough graph has a vertex of degree $\lceil 2t \rceil$, for every $t > 0$. Zheng and Sun
[ZhSu24] disproved it: for every integer $k \geq 2$ there is a $4$-regular minimally
$\left(1 + \frac{1}{2k - 1}\right)$-tough graph, while $\lceil 2t \rceil = 3$ for
$1 < t \leq 3/2$. See also [Ha25].
-/
theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  intro hall
  obtain ⟨v, hv⟩ := hall (4 / 3 : ℝ) (by norm_num) (ZMod 10) circ10 circ10_isMinimallyTough
  rw [circ10_degree v] at hv
  have hceil : ⌈2 * (4 / 3 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  omega

end Mathoverflow210811

#print axioms Mathoverflow210811.generalized_kriesell_conjecture_false
