import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczLower
import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bridge for `FormalConjectures/ErdosProblems/573.lean` (`kst`)

Closes `Erdos573.erdos_573.variants.kst` (**Kővári–Sós–Turán 1954**):
$$\mathrm{ex}(n; \{C_4, C_3, C_5, C_7, \ldots\}) \sim (n / 2)^{3/2}$$
via:
- **Upper bound**: odd-cycle-free graphs are bipartite (`SimpleGraph.isBipartite_iff_forall_walk_even_length`),
  and symmetrizing `SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four`
  (`PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound`) with AM-GM gives
  `#G.edgeFinset ≤ (n / 2) ^ (3 / 2) + n`.
- **Lower bound**: embedding a `K_{2, 2}`-free bipartite witness on `Fin (n / 2) ⊕ Fin (n / 2)`
  into `Fin n` yields an odd-cycle-free, `C_4`-free graph with `zarankiewicz (n / 2) (n / 2) 2 2`
  edges, bounded below by `(n / 2)^(3/2) - (n / 2)^(4/3)` via
  `SimpleGraph.eventually_rpow_sub_rpow_le_zarankiewicz_symm`
  (`PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczLower`).
-/

open Filter Asymptotics SimpleGraph
open scoped Topology Finset

namespace BridgeErdos573

/-! ### Helper lemmas: odd-cycle-free ↔ bipartite, and sharp bipartite C₄-free upper bound -/

private lemma exists_odd_isCycle_of_exists_odd_walk {V : Type*} {G : SimpleGraph V}
    (hodd : ∃ (v : V) (p : G.Walk v v), Odd p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ Odd p.length := by
  classical
  have hex : ∃ m : ℕ, ∃ (v : V) (p : G.Walk v v), Odd p.length ∧ p.length = m := by
    obtain ⟨v, p, hp⟩ := hodd
    exact ⟨p.length, v, p, hp, rfl⟩
  let m := Nat.find hex
  have hm_spec : ∃ (v : V) (p : G.Walk v v), Odd p.length ∧ p.length = m := Nat.find_spec hex
  have hm_min : ∀ k < m, ¬ ∃ (v : V) (p : G.Walk v v), Odd p.length ∧ p.length = k :=
    fun k hk => Nat.find_min hex hk
  obtain ⟨v, p, hp_odd, hp_len⟩ := hm_spec
  have hlen3 : 3 ≤ p.length := by
    by_contra hlt
    have hp2 : p.length ≤ 2 := by omega
    rcases hp_odd with ⟨r, hr⟩
    have hp1 : p.length = 1 := by omega
    cases p with
    | nil => simp at hp1
    | @cons _ w _ hadj q =>
      simp only [Walk.length_cons] at hp1
      have hq0 : q.length = 0 := by omega
      cases q with
      | nil => exact G.loopless.irrefl v hadj
      | cons _ _ => simp at hq0
  have hpath : p.tail.IsPath := by
    rw [Walk.isPath_def]
    by_contra hnot
    have hp_not_nil : ¬ p.Nil := by
      intro hnil
      rw [Walk.length_eq_zero_iff.mpr hnil] at hlen3
      omega
    have hsup : p.tail.support = p.support.tail := by
      cases p with
      | nil => exact (hp_not_nil Walk.Nil.nil).elim
      | cons _ q => simp [Walk.tail_cons]
    rw [hsup] at hnot
    have hlen_tail : p.support.tail.length = p.length := by
      rw [List.length_tail, Walk.length_support]; omega
    rw [List.nodup_iff_injective_get] at hnot
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab_eq, hab_ne⟩ := hnot
    have hab_ne' : a ≠ b := fun h => hab_ne (Fin.ext h)
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab_eq.symm (fun h => hab_ne h.symm) hab_ne'.symm (by omega)
    let i := a + 1
    let j := b + 1
    have hi_le : i ≤ p.length := by omega
    have hj_le : j ≤ p.length := by omega
    have hget : ∀ k (hk : k < p.support.tail.length), p.support.tail[k] = p.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega)]
    have hvi_eq : p.getVert i = p.getVert j := by
      have h1 := hget a ha
      have h2 := hget b hb
      simpa [i, j, h1, h2] using hab_eq
    let q₁ : G.Walk (p.getVert i) (p.getVert i) :=
      ((p.drop i).take (j - i)).copy rfl (by
        rw [Walk.drop_getVert, show i + (j - i) = j by omega, hvi_eq])
    have hq₁_len : q₁.length = j - i := by
      simp only [q₁, Walk.length_copy, Walk.take_length, Walk.drop_length]
      omega
    let q₂ : G.Walk v v :=
      (p.take i).append ((p.drop j).copy hvi_eq.symm rfl)
    have hq₂_len : q₂.length = i + (p.length - j) := by
      simp only [q₂, Walk.length_append, Walk.take_length, Walk.length_copy, Walk.drop_length]
      omega
    have hsum : q₁.length + q₂.length = p.length := by omega
    have hq₁_lt : q₁.length < m := by omega
    have hq₂_lt : q₂.length < m := by omega
    rcases Nat.even_or_odd q₁.length with h1e | h1o
    · have h2o : Odd q₂.length := by
        rcases hp_odd with ⟨r, hr⟩
        rcases h1e with ⟨s, hs⟩
        exact ⟨r - s, by omega⟩
      exact hm_min q₂.length hq₂_lt ⟨v, q₂, h2o, rfl⟩
    · exact hm_min q₁.length hq₁_lt ⟨p.getVert i, q₁, h1o, rfl⟩
  exact ⟨v, p, (Walk.isCycle_iff_isPath_tail_and_le_length).mpr ⟨hpath, hlen3⟩, hp_odd⟩

private lemma isBipartite_of_odd_cycle_free {V : Type*} {G : SimpleGraph V}
    (hodd : ∀ k : ℕ, Odd k → 3 ≤ k → (cycleGraph k).Free G) :
    G.IsBipartite := by
  rw [isBipartite_iff_forall_walk_even_length]
  intro v p
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨u, c, hc_cyc, hc_odd⟩ := exists_odd_isCycle_of_exists_odd_walk ⟨v, p, hnot⟩
  have hlen3 : 3 ≤ c.length := hc_cyc.three_le_length
  have hcont : cycleGraph c.length ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc_cyc, rfl⟩
  exact hodd c.length hc_odd hlen3 hcont

private lemma odd_cycle_free_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    (cycleGraph k).Free G := by
  intro hcont
  obtain ⟨u, c, _, hlen⟩ := (cycleGraph_isContained_iff (by omega)).mp hcont
  have hev := (isBipartite_iff_forall_walk_even_length.mp hbip) u c
  rw [hlen] at hev
  exact (Nat.not_even_iff_odd.mpr hk_odd) hev

private lemma card_edgeFinset_le_kst_bipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (hc4 : (cycleGraph 4).Free G) :
    (#G.edgeFinset : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) + (n : ℝ) := by
  classical
  obtain ⟨col⟩ := hbip
  let A := {v : Fin n // col v = 0}
  let B := {v : Fin n // col v = 1}
  let e : A ⊕ B ≃ Fin n :=
    { toFun := fun x => Sum.elim Subtype.val Subtype.val x
      invFun := fun v =>
        if h : col v = 0 then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, by
          have hcv := col v
          have hlt := hcv.isLt
          exact Fin.ext (by
            have hne0 : (col v).val ≠ 0 := fun hz => h (Fin.ext hz)
            omega)⟩
      left_inv := fun x => by
        cases x with
        | inl a => simp [a.2]
        | inr b => simp [b.2]
      right_inv := fun v => by
        by_cases h : col v = 0 <;> simp [h] }
  let H : SimpleGraph (A ⊕ B) := G.comap e
  have hiso : H ≃g G := SimpleGraph.Iso.comap e G
  have hH_le : H ≤ completeBipartiteGraph A B := by
    intro x y hxy
    have hne : col (e x) ≠ col (e y) := col.valid hxy
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact (hne (by simp [e, a.2, a'.2])).elim
      | inr b => exact Or.inl ⟨rfl, rfl⟩
    | inr b =>
      cases y with
      | inl a => exact Or.inr ⟨rfl, rfl⟩
      | inr b' => exact (hne (by simp [e, b.2, b'.2])).elim
  have hH_c4 : (cycleGraph 4).Free H := fun h => hc4 (h.trans hiso.isContained)
  have hcard_eq : #H.edgeFinset = #G.edgeFinset := hiso.card_edgeFinset_eq
  have hsum_ab : Fintype.card A + Fintype.card B = n := by
    have := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_fin] using this
  let a : ℝ := Fintype.card A
  let b : ℝ := Fintype.card B
  let E : ℝ := #G.edgeFinset
  have hab_sum : a + b = (n : ℝ) := by dsimp only [a, b]; exact_mod_cast hsum_ab
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hbd1 : E ≤ a * Real.sqrt b + b := by
    have h := SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four hH_le hH_c4
    simpa [E, a, b, hcard_eq] using h
  let H' : SimpleGraph (B ⊕ A) := H.comap (Equiv.sumComm B A)
  have hiso' : H' ≃g H := SimpleGraph.Iso.comap (Equiv.sumComm B A) H
  have hH'_le : H' ≤ completeBipartiteGraph B A := by
    intro x y hxy
    have := hH_le hxy
    cases x <;> cases y <;> simp_all [completeBipartiteGraph]
  have hH'_c4 : (cycleGraph 4).Free H' := fun h => hH_c4 (h.trans hiso'.isContained)
  have hcard_eq' : #H'.edgeFinset = #H.edgeFinset := hiso'.card_edgeFinset_eq
  have hbd2 : E ≤ b * Real.sqrt a + a := by
    have h := SimpleGraph.card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four hH'_le hH'_c4
    simpa [E, a, b, hcard_eq', hcard_eq] using h
  by_cases hEn : E ≤ (n : ℝ)
  · linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity) (3 / 2 : ℝ)]
  · have hEn' : 0 ≤ E - (n : ℝ) := by linarith
    have h1 : E - (n : ℝ) ≤ a * Real.sqrt b := by linarith
    have h2 : E - (n : ℝ) ≤ b * Real.sqrt a := by linarith
    have hprod : (E - (n : ℝ)) ^ 2 ≤ (a * b) * Real.sqrt (a * b) := by
      calc (E - (n : ℝ)) ^ 2
          = (E - (n : ℝ)) * (E - (n : ℝ)) := sq _
        _ ≤ (a * Real.sqrt b) * (b * Real.sqrt a) :=
            mul_le_mul h1 h2 hEn' (by positivity)
        _ = (a * b) * (Real.sqrt a * Real.sqrt b) := by ring
        _ = (a * b) * Real.sqrt (a * b) := by rw [← Real.sqrt_mul ha0]
    have hamgm : a * b ≤ ((n : ℝ) / 2) ^ 2 := by
      have : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      nlinarith
    have hsqrt_le : Real.sqrt (a * b) ≤ (n : ℝ) / 2 := by
      calc Real.sqrt (a * b) ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hamgm
        _ = (n : ℝ) / 2 := Real.sqrt_sq (by positivity)
    have hcube : (E - (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 2) ^ 3 := by
      calc (E - (n : ℝ)) ^ 2
          ≤ (a * b) * Real.sqrt (a * b) := hprod
        _ ≤ ((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2) :=
            mul_le_mul hamgm hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = ((n : ℝ) / 2) ^ 3 := by ring
    have hrpow_sq : (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) / 2) ^ 3 := by
      rw [← Real.rpow_natCast (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
      norm_num
    have hle_rpow : E - (n : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by
      have hsq_le : (E - (n : ℝ)) ^ 2 ≤ (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [hrpow_sq]; exact hcube
      have hroot := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hEn',
        Real.sqrt_sq (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) _)] at hroot
      exact hroot
    linarith

/-! ### Verbatim definitions and target theorem from `FormalConjectures/ErdosProblems/573.lean` -/

namespace Erdos573

open scoped Classical in
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

private lemma zarankiewicz_half_le_cycleExtremalNumber (n : ℕ) :
    SimpleGraph.zarankiewicz (n / 2) (n / 2) 2 2 ≤
      cycleExtremalNumber ({4} ∪ {k | Odd k ∧ 3 ≤ k}) n := by
  classical
  let m := n / 2
  unfold SimpleGraph.zarankiewicz
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
  obtain ⟨hH_le, hH_k22⟩ := hH
  let emb : Fin m ⊕ Fin m ↪ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr j => ⟨m + j.1, by omega⟩
      inj' := by
        intro x y hxy
        cases x <;> cases y <;> simp only [Fin.mk.injEq] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega)) }
  let G : SimpleGraph (Fin n) := H.map emb
  have hG_bip : G.IsBipartite := by
    refine ⟨⟨fun v => if v.1 < m then 0 else 1, ?_⟩⟩
    intro u v huv
    rcases huv with ⟨_, x, y, hxy, rfl, rfl⟩
    have := hH_le hxy
    cases x with
    | inl i =>
      cases y with
      | inl i' => simp at this
      | inr j =>
        have hi : (emb (Sum.inl i)).1 < m := i.isLt
        have hj : ¬ (emb (Sum.inr j)).1 < m := by show ¬ (m + j.1 < m); omega
        simp [hi, hj]
    | inr j =>
      cases y with
      | inl i =>
        have hi : (emb (Sum.inl i)).1 < m := i.isLt
        have hj : ¬ (emb (Sum.inr j)).1 < m := by show ¬ (m + j.1 < m); omega
        simp [hi, hj]
      | inr j' => simp at this
  have hG_c4 : (cycleGraph 4).Free G := by
    have hH_c4 : (cycleGraph 4).Free H :=
      SimpleGraph.free_cycleGraph_four_iff_free_completeBipartiteGraph_two_two.mpr hH_k22
    intro hcont
    obtain ⟨f⟩ := hcont
    -- Any copy of C_4 in H.map emb lies inside the image of emb since every vertex of C_4 has degree ≥ 1.
    have hin : ∀ i : Fin 4, ∃ x : Fin m ⊕ Fin m, emb x = f.toHom i := by
      intro i
      have hadj : (cycleGraph 4).Adj i (i + 1) := by
        rw [cycleGraph_adj]; right; abel
      rcases f.toHom.map_rel hadj with ⟨_, x, _, _, hx, _⟩
      exact ⟨x, hx⟩
    let g : Fin 4 → Fin m ⊕ Fin m := fun i => (hin i).choose
    have hg_eq : ∀ i, emb (g i) = f.toHom i := fun i => (hin i).choose_spec
    have hg_inj : Function.Injective g := fun i j hij =>
      f.injective (by rw [← hg_eq i, ← hg_eq j, hij])
    have hg_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → H.Adj (g i) (g j) := by
      intro i j hij
      rcases f.toHom.map_rel hij with ⟨_, x, y, hxy, hx, hy⟩
      have hgx : g i = x := emb.injective (by rw [hg_eq i, hx])
      have hgy : g j = y := emb.injective (by rw [hg_eq j, hy])
      rwa [hgx, hgy]
    exact hH_c4 ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩
  have hG_mem : G ∈ Finset.univ.filter
      (fun G : SimpleGraph (Fin n) => ∀ k ∈ ({4} ∪ {k | Odd k ∧ 3 ≤ k}), (cycleGraph k).Free G) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    rintro k (rfl | ⟨hk_odd, hk3⟩)
    · exact hG_c4
    · exact odd_cycle_free_of_isBipartite hG_bip hk_odd hk3
  have hcard : #H.edgeFinset = #G.edgeFinset := (SimpleGraph.card_edgeFinset_map emb H).symm
  rw [hcard]
  unfold cycleExtremalNumber
  convert Finset.le_sup (f := fun G : SimpleGraph (Fin n) => G.edgeFinset.card) hG_mem

/-- Kővári–Sós–Turán (1954): the maximum number of edges of a bipartite $C_4$-free graph
(equivalently, avoiding $C_4$ and all odd cycles) on $n$ vertices is asymptotic to
$(n / 2)^{3 / 2}$. -/
theorem erdos_573.variants.kst :
    (fun n : ℕ ↦ (cycleExtremalNumber ({4} ∪ {k | Odd k ∧ 3 ≤ k}) n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by
  classical
  let L : Set ℕ := {4} ∪ {k | Odd k ∧ 3 ≤ k}
  let g : ℕ → ℝ := fun n => ((n : ℝ) / 2) ^ (3 / 2 : ℝ)
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n :=
    eventually_atTop.mpr ⟨1, fun n hn => Real.rpow_pos_of_pos (by positivity) _⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hg_pos.mono fun n hn => hn.ne')]
  have hupper : ∀ᶠ n : ℕ in atTop,
      (cycleExtremalNumber L n : ℝ) / g n ≤ 1 + (n : ℝ) / g n := by
    filter_upwards [hg_pos] with n hgn
    have hsup : (cycleExtremalNumber L n : ℝ) ≤ g n + (n : ℝ) := by
      unfold cycleExtremalNumber
      have hle_nat : ∀ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G),
          (G.edgeFinset.card : ℝ) ≤ g n + (n : ℝ) := by
        intro G hG
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
        have hc4 : (cycleGraph 4).Free G := hG 4 (Or.inl rfl)
        have hbip : G.IsBipartite := isBipartite_of_odd_cycle_free fun k ho h3 => hG k (Or.inr ⟨ho, h3⟩)
        exact card_edgeFinset_le_kst_bipartite hbip hc4
      by_cases hne : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G)).Nonempty
      · obtain ⟨G, hG, hGeq⟩ := Finset.exists_mem_eq_sup _ hne (fun G : SimpleGraph (Fin n) => G.edgeFinset.card)
        rw [hGeq]
        exact hle_nat G hG
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
        simp only [bot_eq_zero, Nat.cast_zero]
        linarith [hgn]
    rw [div_le_iff₀ hgn]
    have : (1 + (n : ℝ) / g n) * g n = g n + (n : ℝ) := by field_simp [hgn.ne']
    linarith
  have hlower_z := SimpleGraph.eventually_rpow_sub_rpow_le_zarankiewicz_symm
  have hdiv2_tendsto : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩
  have hlower_n := hdiv2_tendsto.eventually hlower_z
  have hlower : ∀ᶠ n : ℕ in atTop,
      (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ) - ((n : ℝ) / 2) ^ (-(1 / 6 : ℝ)) ≤
        (cycleExtremalNumber L n : ℝ) / g n := by
    filter_upwards [hlower_n, hg_pos, eventually_ge_atTop 4] with n hzn hgn hn4
    have hzn' : ((n / 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) - ((n / 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ) ≤
        (cycleExtremalNumber L n : ℝ) :=
      hzn.trans (by exact_mod_cast zarankiewicz_half_le_cycleExtremalNumber n)
    have hm_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hm_ge : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1sub_nonneg : 0 ≤ 1 - 2 / (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      rw [sub_nonneg, div_le_one hn_pos]; exact this
    have hterm1 : (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / g n := by
      have heq : (1 - 2 / (n : ℝ)) * ((n : ℝ) / 2) = (n : ℝ) / 2 - 1 := by
        field_simp [hn_pos.ne']
      rw [le_div_iff₀ hgn]
      calc (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ)
          = ((1 - 2 / (n : ℝ)) * ((n : ℝ) / 2)) ^ (3 / 2 : ℝ) :=
              (Real.mul_rpow h1sub_nonneg (by positivity)).symm
        _ = ((n : ℝ) / 2 - 1) ^ (3 / 2 : ℝ) := by rw [heq]
        _ ≤ ((n / 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 ≤ n by omega)])
                hm_ge (by norm_num)
    have hterm2 : ((n / 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ) / g n ≤ ((n : ℝ) / 2) ^ (-(1 / 6 : ℝ)) := by
      have hnum : ((n / 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ) ≤ ((n : ℝ) / 2) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by norm_num)
      calc ((n / 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ) / g n
          ≤ ((n : ℝ) / 2) ^ (4 / 3 : ℝ) / ((n : ℝ) / 2) ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_right hnum hgn.le
        _ = ((n : ℝ) / 2) ^ ((4 / 3 : ℝ) - (3 / 2 : ℝ)) :=
              (Real.rpow_sub (by positivity : (0 : ℝ) < (n : ℝ) / 2) _ _).symm
        _ = ((n : ℝ) / 2) ^ (-(1 / 6 : ℝ)) := by congr 1; norm_num
    have hdiv : (((n / 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) - ((n / 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ)) / g n ≤
        (cycleExtremalNumber L n : ℝ) / g n :=
      div_le_div_of_nonneg_right hzn' hgn.le
    rw [sub_div] at hdiv
    linarith
  have ht_upper : Tendsto (fun n : ℕ => 1 + (n : ℝ) / g n) atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ => (n : ℝ) / g n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
          tendsto_natCast_atTop_atTop |>.const_mul ((2 : ℝ) ^ (3 / 2 : ℝ))
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      dsimp only [g]
      rw [Real.div_rpow hn_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div,
        mul_comm (n : ℝ), mul_div_assoc]
      congr 1
      have hdiv_rpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) by
            rw [Real.rpow_one], ← Real.rpow_sub hn_pos]
        congr 1; norm_num
      exact hdiv_rpow
    simpa using tendsto_const_nhds.add hzero
  have ht_lower : Tendsto (fun n : ℕ => (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ) - ((n : ℝ) / 2) ^ (-(1 / 6 : ℝ)))
      atTop (𝓝 1) := by
    have ht1 : Tendsto (fun n : ℕ => (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
      have h2div : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub h2div
      have hc : Tendsto (fun n : ℕ => (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) :=
        (Real.continuousAt_rpow_const (1 : ℝ) (3 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hsub
      simpa using hc
    have ht2 : Tendsto (fun n : ℕ => ((n : ℝ) / 2) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp hhalf
    simpa using ht1.sub ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lower ht_upper hlower hupper

end Erdos573

end BridgeErdos573

#print axioms BridgeErdos573.Erdos573.erdos_573.variants.kst
