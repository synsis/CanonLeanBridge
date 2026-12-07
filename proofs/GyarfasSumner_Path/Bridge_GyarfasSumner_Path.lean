import Mathlib

/-!
# Standalone Lean 4 Proof of `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path`

Target: `FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean#L71-L74`
(`GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path`, `@[category research solved, AMS 5]`).

Proof: Gyárfás's (1987) classic χ-boundedness induction for $P_n$-free graphs.
We prove $\chi(G) \le f_n(\omega(G))$ where $f_n(0) = 0$ and $f_n(\omega+1) = 1 + (n-1) f_n(\omega)$.
-/

open SimpleGraph

namespace GyarfasSumnerConjecture

/-- Verbatim definition from `FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/-- Gyárfás bound: `f_n(0) = 0`, `f_n(ω + 1) = 1 + (n - 1) * f_n(ω)`. -/
private def gyarfasBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => 1 + (n - 1) * gyarfasBound n ω

/-- A graph is `k`-colorable if every connected component is `k`-colorable. -/
private lemma colorable_of_connectedComponents {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).Colorable k) :
    G.Colorable k := by
  let f : ∀ C : G.ConnectedComponent, (G.induce C.supp).Coloring (Fin k) :=
    fun C => Classical.choice (h C)
  refine ⟨SimpleGraph.Coloring.mk (fun v => f (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound huv.reachable
  have hvalid := (f (G.connectedComponentMk v)).valid
    (v := ⟨u, hcomp⟩) (w := ⟨v, rfl⟩) huv
  have htr : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (hu : G.connectedComponentMk u = C₁),
      f C₁ ⟨u, hu⟩ = f C₂ ⟨u, hu.trans h⟩ := by
    rintro C _ rfl hu; rfl
  have heq : f (G.connectedComponentMk u) ⟨u, rfl⟩ = f (G.connectedComponentMk v) ⟨u, hcomp⟩ :=
    htr hcomp rfl
  rw [heq]
  exact hvalid

/-- Coloring a graph by coloring a subset `S` with `a` colors and `Sᶜ` with `b` colors. -/
private lemma colorable_union_compl {V : Type*} {G : SimpleGraph V} (S : Set V) {a b : ℕ}
    (ha : (G.induce S).Colorable a) (hb : (G.induce Sᶜ).Colorable b) :
    G.Colorable (a + b) := by
  classical
  obtain ⟨ca⟩ := ha
  obtain ⟨cb⟩ := hb
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v ∈ S then Fin.castAdd b (ca ⟨v, hv⟩) else Fin.natAdd a (cb ⟨v, hv⟩)) ?_⟩
  intro u v huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    exact ca.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Fin.castAdd_injective a b heq)
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    have h1 := (ca ⟨u, hu⟩).isLt
    have h2 : (ca ⟨u, hu⟩ : ℕ) = a + (cb ⟨v, hv⟩ : ℕ) := by
      simpa using congrArg Fin.val heq
    omega
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    have h1 := (ca ⟨v, hv⟩).isLt
    have h2 : a + (cb ⟨u, hu⟩ : ℕ) = (ca ⟨v, hv⟩ : ℕ) := by
      simpa using congrArg Fin.val heq
    omega
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    exact cb.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Fin.natAdd_injective b a heq)

/-- Induced subgraphs inherit `CliqueFree`. -/
private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {r : ℕ} (S : Set V)
    (hG : G.CliqueFree r) : (G.induce S).CliqueFree r := by
  intro t ht
  refine hG (t.map (Function.Embedding.subtype _)) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe, Subtype.exists] at hx hy
    obtain ⟨u, hu, hut, rfl⟩ := hx
    obtain ⟨w, hw, hwt, rfl⟩ := hy
    exact ht.1 hut hwt (fun h => hxy (congrArg Subtype.val h))
  · rw [Finset.card_map, ht.2]

/-- If `G` is `(ω + 2)`-clique-free and every vertex in `S` is adjacent to `v`,
then `G.induce S` is `(ω + 1)`-clique-free. -/
private lemma induce_cliqueFree_of_adj {V : Type*} {G : SimpleGraph V} {ω : ℕ} {v : V}
    {S : Set V} (hG : G.CliqueFree (ω + 2)) (hS : ∀ u ∈ S, G.Adj v u) :
    (G.induce S).CliqueFree (ω + 1) := by
  classical
  intro t ht
  have hv_not : v ∉ S := fun hv => G.loopless.irrefl v (hS v hv)
  let t' : Finset V := t.map (Function.Embedding.subtype (· ∈ S))
  have hv_nmem : v ∉ t' := by
    simp only [t', Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    rintro ⟨hv, -⟩
    exact hv_not hv
  have hclique : G.IsNClique (ω + 2) (insert v t') := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · simp only [t', Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype,
          Subtype.exists] at hy
        obtain ⟨u, hu, -, rfl⟩ := hy
        exact hS u hu
      · simp only [t', Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype,
          Subtype.exists] at hx
        obtain ⟨u, hu, -, rfl⟩ := hx
        exact (hS u hu).symm
      · simp only [t', Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype,
          Subtype.exists] at hx hy
        obtain ⟨u, hu, hut, rfl⟩ := hx
        obtain ⟨w, hw, hwt, rfl⟩ := hy
        exact ht.1 hut hwt (fun heq => hxy (congrArg Subtype.val heq))
    · rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_map, ht.2]
  exact hG (insert v t') hclique

/-- Induced subgraphs preserve `¬ IsIndContained`. -/
private lemma not_isIndContained_induce {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    (S : Set V) (h : ¬ T.IsIndContained G) : ¬ T.IsIndContained (G.induce S) := by
  rintro ⟨e⟩
  exact h ⟨(SimpleGraph.Embedding.induce S).comp e⟩

/-- Every connected component induces a connected graph. -/
private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have hne : Nonempty C.supp := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun a b => ?_⟩
  have hreach : G.Reachable a.1 b.1 :=
    ConnectedComponent.exact (a.2.trans b.2.symm)
  obtain ⟨W⟩ := hreach
  suffices ∀ {u v : V} (W : G.Walk u v) (hu : G.connectedComponentMk u = C)
      (hv : G.connectedComponentMk v = C), (G.induce C.supp).Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
    this W a.2 b.2
  intro u v W
  induction W with
  | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy W' ih =>
    intro hx hz
    have hy : G.connectedComponentMk y = C :=
      (ConnectedComponent.sound hxy.reachable).symm.trans hx
    have hxy' : (G.induce C.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact hxy'.reachable.trans (ih hy hz)

/-- Walk-exit lemma: given a walk from `v ∈ Bᶜ` to `u ∈ B`, there is an edge from some
`w ∈ B` to some `z ∈ Bᶜ` such that `z` is reachable from `v` within `G.induce Bᶜ`. -/
private lemma exists_boundary_edge {V : Type*} {G : SimpleGraph V} {B : Set V}
    {v u : V} (W : G.Walk v u) (hv : v ∈ Bᶜ) (hu : u ∈ B) :
    ∃ (w : V) (_ : w ∈ B) (z : V) (hz : z ∈ Bᶜ),
      G.Adj w z ∧ (G.induce Bᶜ).Reachable ⟨z, hz⟩ ⟨v, hv⟩ := by
  induction W with
  | nil => exact absurd hu hv
  | @cons a b c hab W' ih =>
    by_cases hb : b ∈ B
    · exact ⟨b, hb, a, hv, hab.symm, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨w, hw, z, hz, hwz, hreach⟩ := ih hb hu
      have hab' : (G.induce Bᶜ).Adj ⟨b, hb⟩ ⟨a, hv⟩ := hab.symm
      exact ⟨w, hw, z, hz, hwz, hreach.trans hab'.reachable⟩

/-- Core Gyárfás path-extension induction. -/
private lemma gyarfas_extend {V : Type*} {G : SimpleGraph V} {n c : ℕ}
    (hPn : ¬ (pathGraph n).IsIndContained G)
    (hstep : ∀ (v : V) (T : Set V), (∀ u ∈ T, G.Adj v u) → (G.induce T).Colorable c)
    (m : ℕ) :
    ∀ {k : ℕ} (_ : 1 ≤ k) (_ : k + m = n) (p : pathGraph k ↪g G) (S : Set V),
      (G.induce S).Connected →
      (∀ i : Fin k, p i ∉ S) →
      (∀ (i : Fin k), i.1 + 1 < k → ∀ u ∈ S, ¬ G.Adj (p i) u) →
      (∃ u ∈ S, G.Adj (p ⟨k - 1, by omega⟩) u) →
      (G.induce S).Colorable (m * c) := by
  induction m with
  | zero =>
    intro k _ hkn p _ _ _ _ _
    have hEq : k = n := by omega
    subst hEq
    exact absurd ⟨p⟩ hPn
  | succ m ih =>
    intro k hk hkm p S hSconn hdisj hnonadj hnbr
    let vlast : V := p ⟨k - 1, by omega⟩
    let B : Set S := {x : S | G.Adj vlast x.1}
    -- Step 1: `B` is `c`-colorable since every vertex in `B` is adjacent to `vlast`.
    have hB_col : ((G.induce S).induce B).Colorable c := by
      let T : Set V := {u : V | u ∈ S ∧ G.Adj vlast u}
      obtain ⟨cT⟩ := hstep vlast T (fun _ hu => hu.2)
      let iso : (G.induce S).induce B ≃g G.induce T :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl
          map_rel_iff' := by intro a b; rfl }
      exact ⟨cT.comp iso.toHom⟩
    -- Step 2: `(G.induce S).induce Bᶜ` is `(m * c)`-colorable component-by-component.
    have hBc_col : ((G.induce S).induce Bᶜ).Colorable (m * c) := by
      apply colorable_of_connectedComponents
      intro C
      let S' : Set V := {u : V | ∃ (hu : u ∈ S) (hnu : ⟨u, hu⟩ ∈ Bᶜ),
        ((G.induce S).induce Bᶜ).connectedComponentMk ⟨⟨u, hu⟩, hnu⟩ = C}
      let isoC : (((G.induce S).induce Bᶜ).induce C.supp) ≃g G.induce S' :=
        { toFun := fun x => ⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨⟨y.1, y.2.1⟩, y.2.2.1⟩, y.2.2.2⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl
          map_rel_iff' := by intro a b; rfl }
      obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
      have hS'_ne : Nonempty S' := ⟨⟨x₀.1.1, x₀.1.2, x₀.2, hx₀⟩⟩
      have hC_conn : (((G.induce S).induce Bᶜ).induce C.supp).Connected :=
        connected_induce_supp C
      have hS'_conn : (G.induce S').Connected := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨W⟩ := hC_conn (isoC.symm a) (isoC.symm b)
        exact ⟨(W.map isoC.toHom).copy (isoC.apply_symm_apply a) (isoC.apply_symm_apply b)⟩
      obtain ⟨u₀, hu₀S, hu₀adj⟩ := hnbr
      have hb₀ : (⟨u₀, hu₀S⟩ : S) ∈ B := hu₀adj
      obtain ⟨W⟩ := hSconn x₀.1 ⟨u₀, hu₀S⟩
      obtain ⟨w, hwB, z, hzBc, hwz, hreach⟩ := exists_boundary_edge W x₀.2 hb₀
      have hzC : ((G.induce S).induce Bᶜ).connectedComponentMk ⟨z, hzBc⟩ = C := by
        rw [← hx₀]
        exact ConnectedComponent.eq.mpr hreach
      have hzS' : z.1 ∈ S' := ⟨z.2, hzBc, hzC⟩
      -- Extend `p` by `w.1` to get `p' : pathGraph (k + 1) ↪g G`.
      let f' : Fin (k + 1) → V := fun i =>
        if hi : i.1 < k then p ⟨i.1, hi⟩ else w.1
      have hf'_adj : ∀ a b : Fin (k + 1), G.Adj (f' a) (f' b) ↔ (pathGraph (k + 1)).Adj a b := by
        intro a b
        simp only [f', pathGraph_adj]
        by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
        · simp only [ha, hb, ↓reduceDIte]
          have h := p.map_rel_iff' (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩)
          simp only [pathGraph_adj] at h
          exact h
        · simp only [ha, hb, ↓reduceDIte]
          have hbk : b.1 = k := by omega
          constructor
          · intro hadj
            by_cases ha' : a.1 + 1 < k
            · exact absurd hadj (hnonadj ⟨a.1, ha⟩ ha' w.1 w.2)
            · left; omega
          · rintro (h1 | h2)
            · have ha_eq : (⟨a.1, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha_eq]
              exact hwB
            · omega
        · simp only [ha, hb, ↓reduceDIte]
          have hak : a.1 = k := by omega
          constructor
          · intro hadj
            by_cases hb' : b.1 + 1 < k
            · exact absurd hadj.symm (hnonadj ⟨b.1, hb⟩ hb' w.1 w.2)
            · right; omega
          · rintro (h1 | h2)
            · omega
            · have hb_eq : (⟨b.1, hb⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hb_eq]
              exact hwB.symm
        · simp only [ha, hb, ↓reduceDIte]
          have hak : a.1 = k := by omega
          have hbk : b.1 = k := by omega
          simp [hak, hbk]
      have hf'_inj : Function.Injective f' := by
        intro a b hab
        simp only [f'] at hab
        by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
        · simp only [ha, hb, ↓reduceDIte] at hab
          have hp : (⟨a.1, ha⟩ : Fin k) = ⟨b.1, hb⟩ := p.injective hab
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hp)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd (hab ▸ w.2) (hdisj ⟨a.1, ha⟩)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd (hab.symm ▸ w.2) (hdisj ⟨b.1, hb⟩)
        · exact Fin.ext (by omega)
      let p' : pathGraph (k + 1) ↪g G := ⟨⟨f', hf'_inj⟩, by intro a b; exact hf'_adj a b⟩
      have hdisj' : ∀ i : Fin (k + 1), p' i ∉ S' := by
        intro i hi
        rcases hi with ⟨hiS, hiBc, -⟩
        by_cases hi' : i.1 < k
        · have hpi : p' i = p ⟨i.1, hi'⟩ := by simp [p', f', hi']
          rw [hpi] at hiS
          exact hdisj ⟨i.1, hi'⟩ hiS
        · have hpi : p' i = w.1 := by simp [p', f', hi']
          have hEq : (⟨p' i, hiS⟩ : S) = w := Subtype.ext hpi
          exact hiBc (hEq ▸ hwB)
      have hnonadj' : ∀ (i : Fin (k + 1)), i.1 + 1 < k + 1 → ∀ u ∈ S', ¬ G.Adj (p' i) u := by
        intro i hi u hu hadj
        rcases hu with ⟨huS, huBc, -⟩
        have hik : i.1 < k := by omega
        have hpi : p' i = p ⟨i.1, hik⟩ := by simp [p', f', hik]
        rw [hpi] at hadj
        by_cases hi' : i.1 + 1 < k
        · exact hnonadj ⟨i.1, hik⟩ hi' u huS hadj
        · have heq : (⟨i.1, hik⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hadj
          exact huBc hadj
      have hnbr' : ∃ u ∈ S', G.Adj (p' ⟨k, by omega⟩) u := by
        refine ⟨z.1, hzS', ?_⟩
        have hpk : p' ⟨k, by omega⟩ = w.1 := by simp [p', f']
        rw [hpk]
        exact hwz
      obtain ⟨cS'⟩ := ih (k := k + 1) (by omega) (by omega) p' S' hS'_conn hdisj' hnonadj' hnbr'
      exact ⟨cS'.comp isoC.toHom⟩
    -- Step 3: Combine colorings of `B` and `Bᶜ`.
    have hcomb := colorable_union_compl B hB_col hBc_col
    simpa [Nat.succ_mul, Nat.add_comm] using hcomb

/-- Main inductive step on `ω`: every `(ω + 1)`-clique-free `P_n`-free graph is
`gyarfasBound n ω`-colorable. -/
private lemma colorable_of_cliqueFree_pathFree (n : ℕ) :
    ∀ ω : ℕ, ∀ {V : Type*} (G : SimpleGraph V),
      G.CliqueFree (ω + 1) → ¬ (pathGraph n).IsIndContained G →
      G.Colorable (gyarfasBound n ω) := by
  intro ω
  induction ω with
  | zero =>
    intro V G hcf _
    have hEmpty : IsEmpty V := by
      refine ⟨fun v => hcf {v} ?_⟩
      simp
    exact ⟨SimpleGraph.Coloring.mk (fun v => (hEmpty.false v).elim) (fun {v} => (hEmpty.false v).elim)⟩
  | succ ω ih =>
    intro V G hcf hPn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      exact hPn ⟨⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun {a} => Fin.elim0 a⟩⟩
    · apply colorable_of_connectedComponents
      intro C
      let H := G.induce C.supp
      have hH_conn : H.Connected := connected_induce_supp C
      have hH_cf : H.CliqueFree (ω + 2) := cliqueFree_induce C.supp hcf
      have hH_Pn : ¬ (pathGraph n).IsIndContained H := not_isIndContained_induce C.supp hPn
      obtain ⟨v₀⟩ := hH_conn.nonempty
      have h1 : (H.induce ({v₀} : Set C.supp)).Colorable 1 := by
        refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
        intro a b hab
        have ha : a.1 = v₀ := a.2
        have hb : b.1 = v₀ := b.2
        exact absurd (ha.trans hb.symm) (H.ne_of_adj hab)
      have hrest : (H.induce ({v₀} : Set C.supp)ᶜ).Colorable ((n - 1) * gyarfasBound n ω) := by
        apply colorable_of_connectedComponents
        intro D
        let S : Set C.supp := {u : C.supp | ∃ hu : u ∈ ({v₀} : Set C.supp)ᶜ,
          (H.induce ({v₀} : Set C.supp)ᶜ).connectedComponentMk ⟨u, hu⟩ = D}
        let isoD : ((H.induce ({v₀} : Set C.supp)ᶜ).induce D.supp) ≃g H.induce S :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl
            map_rel_iff' := by intro a b; rfl }
        obtain ⟨x₀, hx₀⟩ := D.nonempty_supp
        have hS_ne : Nonempty S := ⟨⟨x₀.1, x₀.2, hx₀⟩⟩
        have hS_conn : (H.induce S).Connected := by
          refine ⟨fun a b => ?_⟩
          obtain ⟨W⟩ := (connected_induce_supp D) (isoD.symm a) (isoD.symm b)
          exact ⟨(W.map isoD.toHom).copy (isoD.apply_symm_apply a) (isoD.apply_symm_apply b)⟩
        obtain ⟨W⟩ := hH_conn x₀.1 v₀
        obtain ⟨w, hwB, z, hzBc, hwz, hreach⟩ :=
          exists_boundary_edge (B := ({v₀} : Set C.supp)) W x₀.2 (Set.mem_singleton v₀)
        have hw_eq : w = v₀ := hwB
        have hzS : z ∈ S := ⟨hzBc, by rw [← hx₀]; exact ConnectedComponent.eq.mpr hreach⟩
        let p₀ : pathGraph 1 ↪g H :=
          ⟨⟨fun _ => v₀, fun a b _ => Subsingleton.elim a b⟩, by
            intro a b
            have ha : a = 0 := Subsingleton.elim a 0
            have hb : b = 0 := Subsingleton.elim b 0
            subst ha; subst hb
            simp⟩
        have hstep : ∀ (v : C.supp) (T : Set C.supp),
            (∀ u ∈ T, H.Adj v u) → (H.induce T).Colorable (gyarfasBound n ω) := by
          intro v T hT
          exact ih (H.induce T) (induce_cliqueFree_of_adj hH_cf hT)
            (not_isIndContained_induce T hH_Pn)
        obtain ⟨cS⟩ := gyarfas_extend hH_Pn hstep (n - 1) (k := 1) le_rfl (by omega) p₀ S hS_conn
          (fun _ hmem => hmem.1 rfl)
          (fun i hi => by omega)
          ⟨z, hzS, hw_eq ▸ hwz⟩
        exact ⟨cS.comp isoD.toHom⟩
      simpa [gyarfasBound] using colorable_union_compl ({v₀} : Set C.supp) h1 hrest

private lemma cliqueFree_cliqueNum_succ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.CliqueFree (G.cliqueNum + 1) := by
  intro t ht
  have hle : t.card ≤ G.cliqueNum := ht.1.card_le_cliqueNum
  have hcard : t.card = G.cliqueNum + 1 := ht.2
  omega

theorem gyarfas_sumner_conjecture.variants.path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  refine ⟨gyarfasBound n, ?_⟩
  intro V _ _ G _ hPn
  exact (colorable_of_cliqueFree_pathFree n G.cliqueNum G
    (cliqueFree_cliqueNum_succ G) hPn).chromaticNumber_le

end GyarfasSumnerConjecture

#print axioms GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path
