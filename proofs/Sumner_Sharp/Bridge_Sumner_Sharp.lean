import Mathlib

/-!
# Standalone Lean 4 Proof of `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`

Target: `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean#L97-L103`
(`SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`,
`@[category research solved, AMS 5]`).

Proof: For every $n \ge 2$:
- Let $D$ be the out-star on $\mathrm{Fin}\,n$ with arcs $0 \to i$ ($i \ne 0$), which is an
  orientation of the star tree $K_{1, n-1}$.
- Let $G$ be the regular cyclic tournament on $\mathrm{Fin}(2n - 3)$ with arcs
  $u \to v \iff 1 \le (v + (2n - 3) - u) \bmod (2n - 3) \le n - 2$.
Every vertex of $G$ has out-degree $n - 2$, whereas the center $0$ of $D$ has out-degree
$n - 1$, so no injective digraph homomorphism $D \to G$ exists.
-/

open SimpleGraph Digraph

namespace Digraph

-- Verbatim definitions from `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

def IsOrientation {V : Type*} (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

structure Hom {V W : Type*} (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance {V W : Type*} (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

end Digraph

namespace SumnerUniversalTournamentConjecture

-- Verbatim definitions from `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

/-- The undirected star graph on `Fin n` centered at `0`. -/
private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starGraph_isTree {n : ℕ} (hn : 2 ≤ n) : (starGraph n).IsTree := by
  have h0 : 0 < n := by omega
  let root : Fin n := ⟨0, h0⟩
  have : Nonempty (Fin n) := ⟨root⟩
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · have hto : ∀ w : Fin n, (starGraph n).Reachable root w := by
      intro w
      by_cases hw : w.1 = 0
      · have : w = root := Fin.ext hw
        rw [this]
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
    exact (hto u).symm.trans (hto v)
  · intro u c hc
    -- A cycle has length ≥ 3 and visits distinct vertices except start/end.
    -- In `starGraph n`, every edge has one endpoint `root`, so consecutive steps alternate
    -- between `root` and non-`root`. Thus a walk of length ≥ 3 must repeat `root` in the interior!
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ huv c1 =>
      cases c1 with
      | nil => exact (starGraph n).ne_of_adj huv rfl
      | @cons _ w _ hvw c2 =>
        cases c2 with
        | nil =>
          have hne := hc.edges_nodup
          simp at hne
        | @cons _ z _ hwz c3 =>
          have hnodup : (v :: w :: c3.support).Nodup := by
            have h := hc.support_nodup
            simpa [SimpleGraph.Walk.support_cons] using h
          rw [List.nodup_cons, List.nodup_cons] at hnodup
          rcases huv with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
          · have hw0 : w.1 = 0 := by
              rcases hvw with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact absurd h1 hv0
              · exact h2
            have huw : u = w := Fin.ext (hu0.trans hw0.symm)
            exact hnodup.2.1 (huw ▸ Walk.end_mem_support c3)
          · have hw0 : w.1 ≠ 0 := by
              rcases hvw with ⟨_, h2⟩ | ⟨h1, h2⟩
              · exact h2
              · exact absurd hv0 h2
            have hz0 : z.1 = 0 := by
              rcases hwz with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact absurd h1 hw0
              · exact h2
            have hvz : v = z := Fin.ext (hv0.trans hz0.symm)
            exact hnodup.1 (List.mem_cons_of_mem w (hvz ▸ Walk.start_mem_support c3))

/-- The out-star digraph on `Fin n` with arcs `0 → i` for `i ≠ 0`. -/
private def outStar (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.1 = 0 ∧ v.1 ≠ 0

private instance (n : ℕ) : DecidableRel (outStar n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = 0 ∧ v.1 ≠ 0))

/-- The regular cyclic tournament on `Fin (2 * n - 3)` where every vertex has out-degree `n - 2`. -/
private def cyclicTournament (n : ℕ) : Digraph (Fin (2 * n - 3)) where
  Adj u v :=
    let m := 2 * n - 3
    let d := (v.1 + m - u.1) % m
    1 ≤ d ∧ d ≤ n - 2

private instance (n : ℕ) : DecidableRel (cyclicTournament n).Adj :=
  fun u v =>
    inferInstanceAs (Decidable (1 ≤ (v.1 + (2 * n - 3) - u.1) % (2 * n - 3) ∧
      (v.1 + (2 * n - 3) - u.1) % (2 * n - 3) ≤ n - 2))

private lemma cyclicTournament_isTournament {n : ℕ} (hn : 2 ≤ n) :
    (cyclicTournament n).IsTournament := by
  let m := 2 * n - 3
  have hm : 0 < m := by omega
  constructor
  · intro v
    simp only [cyclicTournament, Nat.add_sub_cancel_left, Nat.mod_self]
    omega
  · intro u v huv
    have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    have hdu : (v.1 + m - u.1) % m + (u.1 + m - v.1) % m = m := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (v.1 + m - u.1) % m = v.1 - u.1 := by
          have : v.1 + m - u.1 = (v.1 - u.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u.1 + m - v.1) % m = u.1 + m - v.1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (v.1 + m - u.1) % m = v.1 + m - u.1 :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (u.1 + m - v.1) % m = u.1 - v.1 := by
          have : u.1 + m - v.1 = (u.1 - v.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have h1pos : 1 ≤ (v.1 + m - u.1) % m := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : v.1 + m - u.1 = (v.1 - u.1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have h2pos : 1 ≤ (u.1 + m - v.1) % m := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have : u.1 + m - v.1 = (u.1 - v.1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    change (1 ≤ (v.1 + m - u.1) % m ∧ (v.1 + m - u.1) % m ≤ n - 2) ↔
      ¬ (1 ≤ (u.1 + m - v.1) % m ∧ (u.1 + m - v.1) % m ≤ n - 2)
    omega

private lemma cyclicTournament_outdeg {n : ℕ} (hn : 2 ≤ n) (u : Fin (2 * n - 3)) :
    (Finset.univ.filter fun v : Fin (2 * n - 3) => (cyclicTournament n).Adj u v).card = n - 2 := by
  let m := 2 * n - 3
  have hm : 0 < m := by omega
  have hbij : (Finset.univ.filter fun v : Fin m => (cyclicTournament n).Adj u v).card =
      (Finset.Icc 1 (n - 2)).card := by
    refine Finset.card_bij (fun v _ => (v.1 + m - u.1) % m) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_Icc.mpr hv.2
    · intro v₁ _ v₂ _ heq
      have hv1 := v₁.isLt
      have hv2 := v₂.isLt
      have hu := u.isLt
      apply Fin.ext
      rcases le_or_gt u.1 v₁.1 with h1 | h1 <;> rcases le_or_gt u.1 v₂.1 with h2 | h2
      · have e1 : (v₁.1 + m - u.1) % m = v₁.1 - u.1 := by
          have : v₁.1 + m - u.1 = (v₁.1 - u.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (v₂.1 + m - u.1) % m = v₂.1 - u.1 := by
          have : v₂.1 + m - u.1 = (v₂.1 - u.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have e1 : (v₁.1 + m - u.1) % m = v₁.1 - u.1 := by
          have : v₁.1 + m - u.1 = (v₁.1 - u.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (v₂.1 + m - u.1) % m = v₂.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have e1 : (v₁.1 + m - u.1) % m = v₁.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
        have e2 : (v₂.1 + m - u.1) % m = v₂.1 - u.1 := by
          have : v₂.1 + m - u.1 = (v₂.1 - u.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have e1 : (v₁.1 + m - u.1) % m = v₁.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
        have e2 : (v₂.1 + m - u.1) % m = v₂.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
        omega
    · intro d hd
      rw [Finset.mem_Icc] at hd
      let v : Fin m := ⟨(u.1 + d) % m, Nat.mod_lt _ hm⟩
      have hmod : (v.1 + m - u.1) % m = d := by
        have hv : v.1 = (u.1 + d) % m := rfl
        rw [hv]
        by_cases hlt : u.1 + d < m
        · rw [Nat.mod_eq_of_lt hlt]
          have : u.1 + d + m - u.1 = d + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hge : m ≤ u.1 + d := Nat.le_of_not_lt hlt
          have hsub : (u.1 + d) % m = u.1 + d - m := by
            have h1 : u.1 + d = (u.1 + d - m) + m := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have : u.1 + d - m + m - u.1 = d := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      refine ⟨v, ?_, hmod⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change 1 ≤ (v.1 + m - u.1) % m ∧ (v.1 + m - u.1) % m ≤ n - 2
      rw [hmod]
      exact hd
  rw [hbij, Nat.card_Icc]
  omega

theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  refine ⟨Fin n, inferInstance, inferInstance, outStar n, inferInstance,
    Fintype.card_fin n, ?_,
    Fin (2 * n - 3), inferInstance, inferInstance, cyclicTournament n, inferInstance,
    Fintype.card_fin (2 * n - 3), cyclicTournament_isTournament hn, ?_⟩
  · refine ⟨starGraph n, starGraph_isTree hn, ?_, ?_⟩
    · intro u v huv
      exact Or.inl huv
    · intro u v huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [outStar, h1, h2]
      · simp [outStar, h1, h2]
  · rintro ⟨f, hfinj⟩
    let root : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.erase root
    have hS_card : S.card = n - 1 := by
      simp [S]
    let T : Finset (Fin (2 * n - 3)) :=
      Finset.univ.filter fun v => (cyclicTournament n).Adj (f root) v
    have hsub : S.image f ⊆ T := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hne : i.1 ≠ 0 := by
        intro h0
        exact (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      have hadj : (outStar n).Adj root i := ⟨rfl, hne⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact f.map_adj' hadj
    have hle : (S.image f).card ≤ T.card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective S hfinj, hS_card, cyclicTournament_outdeg hn (f root)] at hle
    omega

end SumnerUniversalTournamentConjecture

#print axioms SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp
