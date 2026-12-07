import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Bridge: Total Coloring Conjecture for Complete Graphs (Behzad 1965)

Proves `TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph` from
`FormalConjectures/Wikipedia/TotalColoringConjecture.lean` (verbatim definitions from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/TotalColouring.lean`).

Method (Behzad 1965 / Yap 1996):
- For odd `m`, color vertex `i : Fin m` by `(i + i : ZMod m).val` and edge `s(i, j)` by
  `(i + j : ZMod m).val`, yielding an `m`-total coloring of `K_m`.
- For even `n`, embed `Fin n ↪ Fin (n + 1)` (`n + 1` odd) to obtain an `(n + 1)`-total coloring
  of `K_n`.
- Since `maxDegree (completeGraph (Fin n)) = n - 1` for `n ≥ 1`, we get `χ''(K_n) ≤ Δ(K_n) + 2`
  for every `n : ℕ`.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A function `c` on the vertices and edges of `G` (an element of `V ⊕ G.edgeSet`) is a
**total colouring** if adjacent vertices, incident (distinct) edges, and each vertex together
with its incident edges receive different colours. -/
def IsTotalColoring {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))

/-- `G` is **totally `n`-colourable** if it has a total colouring with `n` colours. -/
def TotalColorable (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, G.IsTotalColoring c

/-- The **total chromatic number** `χ''(G)`: the least number of colours in a total colouring. -/
noncomputable def totalChromaticNumber : ℕ :=
  sInf {n | G.TotalColorable n}

end SimpleGraph

open SimpleGraph

namespace TotalColoringConjecture

private lemma sym2_eq_of_mem_of_mem_of_not_isDiag {α : Type*} {e : Sym2 α} (he : ¬ e.IsDiag)
    {u v : α} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (huv rfl).elim

private lemma zmod_add_self_injective_of_odd {m : ℕ} (hm : Odd m) :
    Function.Injective (fun x : ZMod m ↦ x + x) := by
  have : NeZero m := ⟨by rcases hm with ⟨k, rfl⟩; omega⟩
  intro x y hxy
  have h2 : (2 : ZMod m) * (x - y) = 0 := by
    have hsub : x + x - (y + y) = 0 := sub_eq_zero.mpr hxy
    have : (2 : ZMod m) * (x - y) = x + x - (y + y) := by ring
    rw [this, hsub]
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hu : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
  exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp h2)

private lemma totalColorable_completeGraph_of_odd {m : ℕ} (hm : Odd m) :
    (completeGraph (Fin m)).TotalColorable m := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let edgeVal : Sym2 (Fin m) → ZMod m :=
    Sym2.lift ⟨fun i j ↦ (i.val : ZMod m) + (j.val : ZMod m), fun i j ↦ add_comm _ _⟩
  let c : Fin m ⊕ (completeGraph (Fin m)).edgeSet → Fin m := fun x ↦
    match x with
    | Sum.inl i => ⟨((i.val : ZMod m) + (i.val : ZMod m)).val, ZMod.val_lt _⟩
    | Sum.inr e => ⟨(edgeVal e.1).val, ZMod.val_lt _⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v huv hc
    have hval : ((u.val : ZMod m) + (u.val : ZMod m)).val =
        ((v.val : ZMod m) + (v.val : ZMod m)).val := congrArg Fin.val hc
    have hz : (u.val : ZMod m) + (u.val : ZMod m) = (v.val : ZMod m) + (v.val : ZMod m) :=
      ZMod.val_injective m hval
    have huvz : (u.val : ZMod m) = (v.val : ZMod m) := zmod_add_self_injective_of_odd hm hz
    have huv_val : u.val = v.val := by
      have h1 := congrArg ZMod.val huvz
      rwa [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at h1
    exact huv (Fin.ext huv_val)
  · intro e f hef ⟨v, hve, hvf⟩ hc
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ (e : Sym2 (Fin m)), u ≠ v := by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := he'
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, by simp, hab.symm⟩
        · exact ⟨a, by simp, hab⟩
    obtain ⟨w, hw, hwv⟩ : ∃ w ∈ (f : Sym2 (Fin m)), w ≠ v := by
      rcases f with ⟨f', hf'⟩
      induction f' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := hf'
        simp only [Sym2.mem_iff] at hvf
        rcases hvf with rfl | rfl
        · exact ⟨b, by simp, hab.symm⟩
        · exact ⟨a, by simp, hab⟩
    have he_eq : (e : Sym2 (Fin m)) = s(u, v) :=
      sym2_eq_of_mem_of_mem_of_not_isDiag ((completeGraph (Fin m)).not_isDiag_of_mem_edgeSet e.2)
        hu hve huv
    have hf_eq : (f : Sym2 (Fin m)) = s(w, v) :=
      sym2_eq_of_mem_of_mem_of_not_isDiag ((completeGraph (Fin m)).not_isDiag_of_mem_edgeSet f.2)
        hw hvf hwv
    have hval : (edgeVal e.1).val = (edgeVal f.1).val := congrArg Fin.val hc
    have hz : edgeVal e.1 = edgeVal f.1 := ZMod.val_injective m hval
    rw [he_eq, hf_eq] at hz
    change (u.val : ZMod m) + (v.val : ZMod m) = (w.val : ZMod m) + (v.val : ZMod m) at hz
    have huwz : (u.val : ZMod m) = (w.val : ZMod m) := add_right_cancel hz
    have huw : u = w := Fin.ext <| by
      have h1 := congrArg ZMod.val huwz
      rwa [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt w.isLt] at h1
    exact hef (Subtype.ext (by rw [he_eq, hf_eq, huw]))
  · intro v e hve hc
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ (e : Sym2 (Fin m)), u ≠ v := by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := he'
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, by simp, hab.symm⟩
        · exact ⟨a, by simp, hab⟩
    have he_eq : (e : Sym2 (Fin m)) = s(u, v) :=
      sym2_eq_of_mem_of_mem_of_not_isDiag ((completeGraph (Fin m)).not_isDiag_of_mem_edgeSet e.2)
        hu hve huv
    have hval : ((v.val : ZMod m) + (v.val : ZMod m)).val = (edgeVal e.1).val :=
      congrArg Fin.val hc
    have hz : (v.val : ZMod m) + (v.val : ZMod m) = edgeVal e.1 := ZMod.val_injective m hval
    rw [he_eq] at hz
    change (v.val : ZMod m) + (v.val : ZMod m) = (u.val : ZMod m) + (v.val : ZMod m) at hz
    have hvuz : (v.val : ZMod m) = (u.val : ZMod m) := add_right_cancel hz
    have hvu : v = u := Fin.ext <| by
      have h1 := congrArg ZMod.val hvuz
      rwa [ZMod.val_natCast_of_lt v.isLt, ZMod.val_natCast_of_lt u.isLt] at h1
    exact huv hvu.symm

private lemma totalColorable_completeGraph_succ (n : ℕ) :
    (completeGraph (Fin n)).TotalColorable (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · have hodd' : Odd (k + k + 1) := ⟨k, by omega⟩
    obtain ⟨c, hc1, hc2, hc3⟩ := totalColorable_completeGraph_of_odd hodd'
    let emb : Fin (k + k) ↪ Fin (k + k + 1) := Fin.castSuccEmb
    let mapEdge : (completeGraph (Fin (k + k))).edgeSet →
        (completeGraph (Fin (k + k + 1))).edgeSet := fun e ↦
      ⟨e.1.map emb, by
        rcases e with ⟨e', he'⟩
        induction e' using Sym2.ind with
        | _ a b =>
          change emb a ≠ emb b
          exact fun h ↦ he' (emb.injective h)⟩
    let c' : Fin (k + k) ⊕ (completeGraph (Fin (k + k))).edgeSet → Fin (k + k + 1) :=
      fun x ↦ match x with
        | Sum.inl i => c (Sum.inl (emb i))
        | Sum.inr e => c (Sum.inr (mapEdge e))
    refine ⟨c', ?_, ?_, ?_⟩
    · intro u v huv
      exact hc1 (emb u) (emb v) (fun h ↦ huv (emb.injective h))
    · intro e f hef ⟨v, hve, hvf⟩
      refine hc2 (mapEdge e) (mapEdge f) ?_ ⟨emb v, ?_, ?_⟩
      · intro h
        apply hef
        apply Subtype.ext
        have h1 : e.1.map emb = f.1.map emb := congrArg Subtype.val h
        exact Sym2.map.injective emb.injective h1
      · exact Sym2.mem_map.mpr ⟨v, hve, rfl⟩
      · exact Sym2.mem_map.mpr ⟨v, hvf, rfl⟩
    · intro v e hve
      exact hc3 (emb v) (mapEdge e) (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)
  · obtain ⟨c, hc1, hc2, hc3⟩ := totalColorable_completeGraph_of_odd hodd
    refine ⟨fun x ↦ (c x).castSucc, ?_, ?_, ?_⟩
    · intro u v huv h
      exact hc1 u v huv (Fin.castSucc_injective n h)
    · intro e f hef hinc h
      exact hc2 e f hef hinc (Fin.castSucc_injective n h)
    · intro v e hve h
      exact hc3 v e hve (Fin.castSucc_injective n h)

/--
**Complete graphs.**

The total chromatic number of $K_n$ is $n$ for odd $n$ and $n + 1$ for even $n$ (see [Yap96]),
so in particular the conjecture holds for complete graphs.
-/
theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  rcases n with _ | m
  · have hempty : IsEmpty (completeGraph (Fin 0)).edgeSet := ⟨fun e ↦ by
      rcases e with ⟨e', _⟩
      induction e' using Sym2.ind with
      | _ a _ => exact a.elim0⟩
    have h0 : (completeGraph (Fin 0)).TotalColorable 0 :=
      ⟨fun x ↦ match x with
        | Sum.inl i => i.elim0
        | Sum.inr e => (hempty.false e).elim,
        fun u ↦ u.elim0,
        fun e ↦ (hempty.false e).elim,
        fun v ↦ v.elim0⟩
    have hle : (completeGraph (Fin 0)).totalChromaticNumber ≤ 0 := Nat.sInf_le h0
    omega
  · have hle : (completeGraph (Fin (m + 1))).totalChromaticNumber ≤ m + 2 :=
      Nat.sInf_le (totalColorable_completeGraph_succ (m + 1))
    have hdeg : m ≤ (completeGraph (Fin (m + 1))).maxDegree := by
      have h0 : (completeGraph (Fin (m + 1))).degree 0 = m := by
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        have hfilt : Finset.univ.filter (fun v : Fin (m + 1) ↦ (0 : Fin (m + 1)) ≠ v) =
            Finset.univ.erase 0 := by
          ext v; simp [eq_comm]
        change (Finset.univ.filter (fun v : Fin (m + 1) ↦ (0 : Fin (m + 1)) ≠ v)).card = m
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      have hle' := (completeGraph (Fin (m + 1))).degree_le_maxDegree (0 : Fin (m + 1))
      omega
    omega

end TotalColoringConjecture

#print axioms TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph
