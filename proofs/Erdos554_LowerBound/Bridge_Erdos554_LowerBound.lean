import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos554.erdos_554.variants.lower_bound`

Target: `FormalConjectures/ErdosProblems/554.lean#L85-L88`
(`Erdos554.erdos_554.variants.lower_bound`, `@[category research solved, AMS 5]`).

Proof:
1. Multicolour Ramsey finiteness (by strong induction on `∑ i, r i`): for any `k` and
   `r : Fin k → ℕ`, there exists `N` such that every `k`-edge-coloring of `K_N` has a
   monochromatic clique of size `r i` in some color `i`. In particular, the set in
   `multicolourGraphRamsey k (cycleGraph (2 * n + 1))` is nonempty.
2. Bondy–Erdős (1973) / Erdős–Graham (1975) doubling lower bound: by induction on `k ≥ 1`,
   `K_{n * 2^k}` admits a `k`-edge-coloring with no monochromatic `C_{2n+1}`.
   - Base case `k = 1`: `2 * n < 2 * n + 1`, so no copy of `C_{2n+1}` fits in `2 * n` vertices.
   - Inductive step `k → k + 1`: take two copies of the `k`-colored `K_{n * 2^k}` and color all
     cross-edges with the new color `Fin.last k`. The new color is bipartite (hence has no odd
     cycle `C_{2n+1}`), while each old color has no cross-edges (and `C_{2n+1}` is connected, so
     any copy would stay inside one half, contradicting the IH).
-/

open SimpleGraph

namespace SimpleGraph
/-- Verbatim definition from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}
end SimpleGraph

namespace Erdos554

/-- Pull back a `TopEdgeLabeling` along an injection `f : V' ↪ V`. -/
private def pullbackLabeling {V V' K : Type*} (C : TopEdgeLabeling V K) (f : V' ↪ V) :
    TopEdgeLabeling V' K :=
  fun e => C ⟨e.1.map f, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, top_adj] at he ⊢
      exact fun h => he (f.injective h)⟩

private lemma pullbackLabeling_adj {V V' K : Type*} (C : TopEdgeLabeling V K) (f : V' ↪ V)
    (i : K) (x y : V') :
    ((pullbackLabeling C f).labelGraph i).Adj x y ↔ (C.labelGraph i).Adj (f x) (f y) := by
  simp only [EdgeLabeling.labelGraph_adj, top_adj, pullbackLabeling]
  constructor
  · rintro ⟨hxy, hcol⟩
    refine ⟨fun h => hxy (f.injective h), ?_⟩
    simpa using hcol
  · rintro ⟨hfx, hcol⟩
    refine ⟨fun h => hfx (congrArg f h), ?_⟩
    simpa using hcol

/-- Multicolour Ramsey's theorem for cliques: for every `k` and `r : Fin k → ℕ`, there exists `N`
such that every `k`-coloring of `K_N` has some color `i` with a monochromatic `(r i)`-clique. -/
private lemma multicolour_clique_ramsey (k : ℕ) :
    ∀ (s : ℕ) (r : Fin k → ℕ), (∑ i : Fin k, r i) = s →
      ∃ N : ℕ, ∀ C : TopEdgeLabeling (Fin N) (Fin k),
        ∃ (i : Fin k) (t : Finset (Fin N)), (C.labelGraph i).IsNClique (r i) t := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r hs
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨2, fun C => ?_⟩
      exact Fin.elim0 (C ⟨s(0, 1), by simp⟩)
    · by_cases hzero : ∃ i : Fin k, r i = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        refine ⟨0, fun _ => ⟨i₀, ∅, ?_⟩⟩
        simp [hi₀]
      · push Not at hzero
        by_cases hone : ∃ i : Fin k, r i = 1
        · obtain ⟨i₀, hi₀⟩ := hone
          refine ⟨1, fun _ => ⟨i₀, {0}, ?_⟩⟩
          simp [hi₀]
        · push Not at hone
          have hge2 : ∀ i : Fin k, 2 ≤ r i := fun i => by
            have h0 := hzero i
            have h1 := hone i
            omega
          have hexM : ∀ j : Fin k, ∃ M : ℕ, ∀ C : TopEdgeLabeling (Fin M) (Fin k),
              ∃ (i : Fin k) (t : Finset (Fin M)),
                (C.labelGraph i).IsNClique (Function.update r j (r j - 1) i) t := by
            intro j
            have hsum_lt : ∑ i : Fin k, Function.update r j (r j - 1) i < s := by
              rw [← hs]
              have hj_ge := hge2 j
              have hsplit : ∑ i : Fin k, Function.update r j (r j - 1) i =
                  (r j - 1) + ∑ i ∈ Finset.univ.erase j, r i := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
                congr 1
                refine Finset.sum_congr rfl fun i hi => ?_
                exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
              have hsplit2 : ∑ i : Fin k, r i = r j + ∑ i ∈ Finset.univ.erase j, r i :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
              omega
            exact ih _ hsum_lt (Function.update r j (r j - 1)) rfl
          choose M hM using hexM
          let N : ℕ := 2 + ∑ j : Fin k, M j
          refine ⟨N, fun C => ?_⟩
          let v₀ : Fin N := ⟨0, by omega⟩
          let rest : Finset (Fin N) := Finset.univ.erase v₀
          have hrest_card : rest.card = 1 + ∑ j : Fin k, M j := by
            simp [rest, N]
          let fiber : Fin k → Finset (Fin N) := fun j =>
            rest.filter fun v => (C.labelGraph j).Adj v₀ v
          have hrest_cov : rest ⊆ Finset.univ.biUnion fiber := by
            intro v hv
            have hne : v₀ ≠ v := (Finset.mem_erase.mp hv).1.symm
            let j : Fin k := C ⟨s(v₀, v), hne⟩
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
            simp only [fiber, Finset.mem_filter]
            refine ⟨hv, ?_⟩
            rw [EdgeLabeling.labelGraph_adj]
            exact ⟨hne, rfl⟩
          have hex_j : ∃ j₀ : Fin k, M j₀ ≤ (fiber j₀).card := by
            by_contra hall
            push Not at hall
            have hle1 : rest.card ≤ ∑ j : Fin k, (fiber j).card :=
              (Finset.card_le_card hrest_cov).trans Finset.card_biUnion_le
            have hle2 : ∑ j : Fin k, (fiber j).card ≤ ∑ j : Fin k, M j :=
              Finset.sum_le_sum fun j _ => (hall j).le
            omega
          obtain ⟨j₀, hj₀⟩ := hex_j
          obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hj₀
          let emb : Fin (M j₀) ↪ Fin N :=
            (S.orderEmbOfFin hS_card).toEmbedding
          have hemb_mem : ∀ x : Fin (M j₀), emb x ∈ fiber j₀ := fun x =>
            hS_sub (S.orderEmbOfFin_mem hS_card x)
          let C' : TopEdgeLabeling (Fin (M j₀)) (Fin k) := pullbackLabeling C emb
          obtain ⟨i, t, ht⟩ := hM j₀ C'
          by_cases hij : i = j₀
          · subst hij
            let t' : Finset (Fin N) := t.map emb
            have hv₀_nmem : v₀ ∉ t' := by
              simp only [t', Finset.mem_map]
              rintro ⟨x, _, hx⟩
              have hfx := hemb_mem x
              simp only [fiber, Finset.mem_filter, rest, Finset.mem_erase] at hfx
              exact hfx.1.1 hx
            refine ⟨i, insert v₀ t', ?_, ?_⟩
            · intro u hu w hw huw
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hw
              rcases hu with rfl | hu <;> rcases hw with rfl | hw
              · exact absurd rfl huw
              · simp only [t', Finset.mem_coe, Finset.mem_map] at hw
                obtain ⟨x, _, rfl⟩ := hw
                exact (Finset.mem_filter.mp (hemb_mem x)).2
              · simp only [t', Finset.mem_coe, Finset.mem_map] at hu
                obtain ⟨x, _, rfl⟩ := hu
                exact ((Finset.mem_filter.mp (hemb_mem x)).2).symm
              · simp only [t', Finset.mem_coe, Finset.mem_map] at hu hw
                obtain ⟨x, hx, rfl⟩ := hu
                obtain ⟨y, hy, rfl⟩ := hw
                have hxy : x ≠ y := fun h => huw (congrArg emb h)
                exact (pullbackLabeling_adj C emb i x y).mp (ht.1 hx hy hxy)
            · rw [Finset.card_insert_of_notMem hv₀_nmem, Finset.card_map, ht.2,
                Function.update_self]
              have := hge2 i
              omega
          · refine ⟨i, t.map emb, ?_, ?_⟩
            · intro u hu w hw huw
              simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hw
              obtain ⟨x, hx, rfl⟩ := hu
              obtain ⟨y, hy, rfl⟩ := hw
              have hxy : x ≠ y := fun h => huw (congrArg emb h)
              exact (pullbackLabeling_adj C emb i x y).mp (ht.1 hx hy hxy)
            · rw [Finset.card_map, ht.2, Function.update_of_ne hij]

/-- Any graph on `Fin m` is contained in any graph having an `m`-clique. -/
private lemma isContained_of_isNClique {m : ℕ} {V : Type*} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph V} {t : Finset V} (ht : H.IsNClique m t) : G.IsContained H := by
  classical
  let e : Fin m ↪ V := (t.equivFinOfCardEq ht.2).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
  intro u v huv
  have hu : e u ∈ t := ((t.equivFinOfCardEq ht.2).symm u).2
  have hv : e v ∈ t := ((t.equivFinOfCardEq ht.2).symm v).2
  have hne : e u ≠ e v := fun h => G.ne_of_adj huv (e.injective h)
  exact ht.1 hu hv hne

/-- The set defining `multicolourGraphRamsey k G` is nonempty for any finite `G` and `k`. -/
private lemma multicolourGraphRamsey_set_nonempty (k m : ℕ) (G : SimpleGraph (Fin m)) :
    {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}.Nonempty := by
  obtain ⟨N, hN⟩ := multicolour_clique_ramsey k (k * m) (fun _ => m) (by simp)
  exact ⟨N, fun C => let ⟨i, t, ht⟩ := hN C; ⟨i, isContained_of_isNClique ht⟩⟩

/-- Adjacent consecutive vertices in `cycleGraph (2 * n + 1)` (`n ≥ 1`). -/
private lemma cycleGraph_odd_adj_succ {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < 2 * n) :
    (cycleGraph (2 * n + 1)).Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by
  rcases n with _ | n'
  · omega
  · change (cycleGraph ((2 * n' + 1) + 2)).Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩
    rw [SimpleGraph.cycleGraph_adj]
    right
    rw [sub_eq_iff_eq_add]
    apply Fin.ext
    change j + 1 = (1 % (2 * n' + 1 + 2) + j) % (2 * n' + 1 + 2)
    rw [Nat.mod_eq_of_lt (show 1 < 2 * n' + 1 + 2 by omega),
      Nat.mod_eq_of_lt (show 1 + j < 2 * n' + 1 + 2 by omega)]
    omega

/-- Wrap-around edge `(2n, 0)` in `cycleGraph (2 * n + 1)` (`n ≥ 1`). -/
private lemma cycleGraph_odd_adj_wrap {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph (2 * n + 1)).Adj ⟨2 * n, by omega⟩ ⟨0, by omega⟩ := by
  rcases n with _ | n'
  · omega
  · change (cycleGraph ((2 * n' + 1) + 2)).Adj ⟨2 * (n' + 1), by omega⟩ ⟨0, by omega⟩
    rw [SimpleGraph.cycleGraph_adj]
    right
    rw [sub_eq_iff_eq_add]
    apply Fin.ext
    change 0 = (1 % (2 * n' + 1 + 2) + 2 * (n' + 1)) % (2 * n' + 1 + 2)
    rw [Nat.mod_eq_of_lt (show 1 < 2 * n' + 1 + 2 by omega)]
    have hsum : 1 + 2 * (n' + 1) = 2 * n' + 1 + 2 := by omega
    rw [hsum, Nat.mod_self]

/-- No bipartite graph contains an odd cycle `cycleGraph (2 * n + 1)` (`n ≥ 1`). -/
private lemma not_isContained_cycleGraph_odd_of_bipartite {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    {G : SimpleGraph V} (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    ¬ (cycleGraph (2 * n + 1)).IsContained G := by
  rintro ⟨f⟩
  have hparity : ∀ j : ℕ, (hj : j ≤ 2 * n) →
      col (f ⟨j, by omega⟩) = ((j % 2 == 1) ^^ col (f ⟨0, by omega⟩)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hne : col (f ⟨j, by omega⟩) ≠ col (f ⟨j + 1, by omega⟩) :=
        hcol _ _ (f.toHom.map_rel' (cycleGraph_odd_adj_succ hn (j := j) (by omega)))
      rw [hprev] at hne
      have hmod : (j + 1) % 2 = 1 - j % 2 := by omega
      cases hc : col (f ⟨0, by omega⟩) <;> cases hcur : col (f ⟨j + 1, by omega⟩) <;>
        rcases Nat.mod_two_eq_zero_or_one j with hjm | hjm <;>
        simp_all
  have h2n_eq := hparity (2 * n) le_rfl
  have hwrap_ne := hcol _ _ (f.toHom.map_rel' (cycleGraph_odd_adj_wrap hn))
  simp [Nat.mul_mod_right] at h2n_eq
  exact hwrap_ne h2n_eq

/-- Every vertex of `cycleGraph (2 * n + 1)` has the same `Bool` label if every edge preserves it. -/
private lemma cycleGraph_odd_const_of_adj {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    {G : SimpleGraph V} (f : (cycleGraph (2 * n + 1)).Copy G) (side : V → Bool)
    (hside : ∀ u v, G.Adj u v → side u = side v) :
    ∀ x : Fin (2 * n + 1), side (f x) = side (f ⟨0, by omega⟩) := by
  have hind : ∀ j : ℕ, (hj : j ≤ 2 * n) →
      side (f ⟨j, by omega⟩) = side (f ⟨0, by omega⟩) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have heq := hside _ _ (f.toHom.map_rel' (cycleGraph_odd_adj_succ hn (j := j) (by omega)))
      exact heq.symm.trans (ih (by omega))
  intro x
  exact hind x.1 (by omega)

/-- Bondy–Erdős doubling construction: for `n ≥ 1` and `k ≥ 1`, there exists a `k`-edge-coloring
of `K_{n * 2^k}` containing no monochromatic `C_{2n+1}`. -/
private lemma exists_cycleFree_coloring {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ∃ C : TopEdgeLabeling (Fin (n * 2 ^ k)) (Fin k),
      ∀ i : Fin k, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine ⟨fun _ => 0, fun i => ?_⟩
      rintro ⟨f⟩
      have hle : Fintype.card (Fin (2 * n + 1)) ≤ Fintype.card (Fin (n * 2 ^ 1)) :=
        Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hle
      omega
    · obtain ⟨C, hC⟩ := ih hkpos
      let m := n * 2 ^ k
      have hm_eq : n * 2 ^ (k + 1) = m + m := by
        simp [m, pow_succ]; ring
      let side : Fin (n * 2 ^ (k + 1)) → Bool := fun u => decide (u.1 < m)
      let proj : Fin (n * 2 ^ (k + 1)) → Fin m := fun u =>
        if h : u.1 < m then ⟨u.1, h⟩ else ⟨u.1 - m, by omega⟩
      have hproj_ne : ∀ u v : Fin (n * 2 ^ (k + 1)), u ≠ v → side u = side v →
          proj u ≠ proj v := by
        intro u v huv hsame
        simp only [side, decide_eq_decide] at hsame
        by_cases hu : u.1 < m
        · have hv : v.1 < m := hsame.mp hu
          simp only [proj, hu, hv, ↓reduceDIte]
          intro heq
          exact huv (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
        · have hv : ¬ v.1 < m := fun h => hu (hsame.mpr h)
          simp only [proj, hu, hv, ↓reduceDIte]
          intro heq
          have hval : u.1 - m = v.1 - m := congrArg (Fin.val : Fin m → ℕ) heq
          exact huv (Fin.ext (by omega))
      let C' : TopEdgeLabeling (Fin (n * 2 ^ (k + 1))) (Fin (k + 1)) := fun e =>
        e.1.lift ⟨fun u v =>
          if h : u ≠ v ∧ side u = side v then
            (C ⟨s(proj u, proj v), hproj_ne u v h.1 h.2⟩).castSucc
          else
            Fin.last k, by
          intro u v
          dsimp only
          split_ifs with h1 h2 h2
          · congr 2
            exact Subtype.ext Sym2.eq_swap
          · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
          · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
          · rfl⟩
      refine ⟨C', fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · refine not_isContained_cycleGraph_odd_of_bipartite hn side fun u v huv => ?_
        rw [EdgeLabeling.labelGraph_adj] at huv
        obtain ⟨hne, hcol⟩ := huv
        change (if h : u ≠ v ∧ side u = side v then
          (C ⟨s(proj u, proj v), hproj_ne u v h.1 h.2⟩).castSucc else Fin.last k) = Fin.last k at hcol
        intro hsame
        split_ifs at hcol with hcond
        · exact Fin.castSucc_ne_last _ hcol
        · exact hcond ⟨hne, hsame⟩
      · intro j
        rintro ⟨f⟩
        have hsame_edge : ∀ u v, (C'.labelGraph j.castSucc).Adj u v → side u = side v := by
          intro u v huv
          rw [EdgeLabeling.labelGraph_adj] at huv
          obtain ⟨hne, hcol⟩ := huv
          change (if h : u ≠ v ∧ side u = side v then
            (C ⟨s(proj u, proj v), hproj_ne u v h.1 h.2⟩).castSucc else Fin.last k) = j.castSucc at hcol
          split_ifs at hcol with hcond
          · exact hcond.2
          · exact absurd hcol.symm (Fin.castSucc_ne_last j)
        have hconst := cycleGraph_odd_const_of_adj hn f side hsame_edge
        have hpf_inj : Function.Injective (fun x => proj (f x)) := by
          intro x y hxy
          by_contra hne
          exact hproj_ne (f x) (f y) (fun h => hne (f.injective h))
            ((hconst x).trans (hconst y).symm) hxy
        have hpf_adj : ∀ {x y : Fin (2 * n + 1)}, (cycleGraph (2 * n + 1)).Adj x y →
            (C.labelGraph j).Adj (proj (f x)) (proj (f y)) := by
          intro x y hxy
          have huv := f.toHom.map_rel' hxy
          rw [EdgeLabeling.labelGraph_adj] at huv
          obtain ⟨hne, hcol⟩ := huv
          have hsame := (hconst x).trans (hconst y).symm
          change (if h : f x ≠ f y ∧ side (f x) = side (f y) then
            (C ⟨s(proj (f x), proj (f y)), hproj_ne (f x) (f y) h.1 h.2⟩).castSucc
            else Fin.last k) = j.castSucc at hcol
          split_ifs at hcol with hcond
          · rw [EdgeLabeling.labelGraph_adj]
            exact ⟨hproj_ne (f x) (f y) hne hsame, Fin.castSucc_injective k hcol⟩
          · exact absurd ⟨hne, hsame⟩ hcond
        exact hC j ⟨⟨⟨fun x => proj (f x), hpf_adj⟩, hpf_inj⟩⟩

theorem erdos_554.variants.lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  intro n hn k hk
  unfold multicolourGraphRamsey
  refine le_csInf (multicolourGraphRamsey_set_nonempty k (2 * n + 1) (cycleGraph (2 * n + 1))) ?_
  intro M hM
  by_contra hlt
  have hle : M ≤ n * 2 ^ k := by omega
  obtain ⟨C, hC⟩ := exists_cycleFree_coloring hn k hk
  let emb : Fin M ↪ Fin (n * 2 ^ k) := Fin.castLEEmb hle
  obtain ⟨i, ⟨f⟩⟩ := hM (pullbackLabeling C emb)
  have hf_copy : (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
    refine ⟨⟨⟨fun x => emb (f x), ?_⟩, emb.injective.comp f.injective⟩⟩
    intro u v huv
    exact (pullbackLabeling_adj C emb i (f u) (f v)).mp (f.toHom.map_rel' huv)
  exact hC i hf_copy

end Erdos554

#print axioms Erdos554.erdos_554.variants.lower_bound
