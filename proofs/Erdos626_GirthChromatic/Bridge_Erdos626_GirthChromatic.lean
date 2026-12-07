import Mathlib

open Filter SimpleGraph
open scoped Topology

namespace Erdos626

/--
`g k n` is $g_k(n)$: the largest $m$ such that some graph on $n$ vertices has chromatic number
exactly $k$ and girth $> m$, that is, no cycle of length $\leq m$.

The girth is `SimpleGraph.egirth`, which is `⊤` for an acyclic graph. The value `sSup ∅ = 0`
for $n < k$ affects only finitely many $n$. For $k \leq 2$ the set is unbounded whenever an
acyclic graph on $n$ vertices with chromatic number $k$ exists, and then `sSup` is also $0$; this
case is not used below, where $k \geq 4$.
-/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}

/--
`h m n` is $h^{(m)}(n)$: the largest chromatic number of a graph on $n$ vertices with girth
$> m$.
-/
noncomputable def h (m n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c}

section HelpersUpper

private lemma exists_path_of_edist_eq {V : Type*} {G : SimpleGraph V}
    {u v : V} {j : ℕ} (h : G.edist u v = j) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = j := by
  classical
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top j)
  have hp_len : p.length = j := ENat.natCast_inj.mp (hp.trans h)
  refine ⟨p.bypass, p.bypass_isPath, ?_⟩
  have h1 : p.bypass.length ≤ j := hp_len ▸ p.length_bypass_le_length
  have h2 : j ≤ p.bypass.length := ENat.natCast_le_natCast.mp (h ▸ SimpleGraph.edist_le p.bypass)
  omega

/-- If `egirth G > 2k + 1` and `j ≤ k`, then vertices at distance `j` from `v` form an
independent set in `G`. -/
private lemma edist_sphere_indep {V : Type*} {G : SimpleGraph V} {k j : ℕ}
    (hgirth : (2 * k + 1 : ℕ∞) < G.egirth) (hj : j ≤ k) {v x y : V}
    (hx : G.edist v x = j) (hy : G.edist v y = j) : ¬ G.Adj x y := by
  intro hxy
  obtain ⟨p, hp_path, hp_len⟩ := exists_path_of_edist_eq hx
  obtain ⟨q, hq_path, hq_len⟩ := exists_path_of_edist_eq hy
  by_cases hmem : x ∈ q.support
  · classical
    let q' := q.takeUntil x hmem
    have hq'_le : q'.length ≤ q.length := q.length_takeUntil_le_length hmem
    have hge : j ≤ (q.takeUntil x hmem).length := ENat.natCast_le_natCast.mp (hx ▸ SimpleGraph.edist_le q')
    have hspec := congrArg SimpleGraph.Walk.length (q.take_spec hmem)
    simp only [SimpleGraph.Walk.length_append] at hspec
    have hdrop : (q.dropUntil x hmem).length = 0 := by omega
    exact hxy.ne (SimpleGraph.Walk.eq_of_length_eq_zero hdrop)
  · let q1 : G.Walk v x := q.concat hxy.symm
    have hq1_path : q1.IsPath := hq_path.concat hmem hxy.symm
    have hq1_len : q1.length = j + 1 := by simp [q1, hq_len]
    have hne : p ≠ q1 := by
      intro heq
      have := congrArg SimpleGraph.Walk.length heq
      omega
    obtain ⟨w, -, -, c, hc_cyc, hc_len⟩ := hp_path.exists_isCycle_length_le_add_of_ne hq1_path hne
    have hge := hc_cyc.egirth_le_length
    have hle : (c.length : ℕ∞) ≤ (2 * k + 1 : ℕ∞) := by
      exact_mod_cast (by omega : c.length ≤ 2 * k + 1)
    exact not_lt_of_ge (hge.trans hle) hgirth

/-- If `egirth G > 2k + 1` and `j + 1 ≤ k`, then any vertex at distance `j + 1` from `v`
has at most one neighbor at distance `j` from `v`. -/
private lemma edist_sphere_unique_parent {V : Type*} {G : SimpleGraph V} {k j : ℕ}
    (hgirth : (2 * k + 1 : ℕ∞) < G.egirth) (hj : j + 1 ≤ k) {v w u₁ u₂ : V}
    (hw : G.edist v w = (j + 1 : ℕ)) (hu₁ : G.edist v u₁ = j) (hu₂ : G.edist v u₂ = j)
    (h1 : G.Adj u₁ w) (h2 : G.Adj u₂ w) : u₁ = u₂ := by
  classical
  by_contra hne_u
  obtain ⟨p₁, hp₁_path, hp₁_len⟩ := exists_path_of_edist_eq hu₁
  obtain ⟨p₂, hp₂_path, hp₂_len⟩ := exists_path_of_edist_eq hu₂
  have hw_not₁ : w ∉ p₁.support := by
    intro hm
    have hle := p₁.length_takeUntil_le_length hm
    have hge : j + 1 ≤ (p₁.takeUntil w hm).length :=
      ENat.natCast_le_natCast.mp (hw ▸ SimpleGraph.edist_le (p₁.takeUntil w hm))
    omega
  have hw_not₂ : w ∉ p₂.support := by
    intro hm
    have hle := p₂.length_takeUntil_le_length hm
    have hge : j + 1 ≤ (p₂.takeUntil w hm).length :=
      ENat.natCast_le_natCast.mp (hw ▸ SimpleGraph.edist_le (p₂.takeUntil w hm))
    omega
  let q₁ : G.Walk v w := p₁.concat h1
  let q₂ : G.Walk v w := p₂.concat h2
  have hq₁_len : q₁.length = j + 1 := by simp [q₁, hp₁_len]
  have hq₂_len : q₂.length = j + 1 := by simp [q₂, hp₂_len]
  have hq₁_path : q₁.IsPath := hp₁_path.concat hw_not₁ h1
  have hq₂_path : q₂.IsPath := hp₂_path.concat hw_not₂ h2
  have hq_ne : q₁ ≠ q₂ := by
    intro heq
    have hpen := congrArg SimpleGraph.Walk.penultimate heq
    simp [q₁, q₂] at hpen
    exact hne_u hpen
  obtain ⟨z, -, -, c, hc_cyc, hc_len⟩ := hq₁_path.exists_isCycle_length_le_add_of_ne hq₂_path hq_ne
  have hge := hc_cyc.egirth_le_length
  have hle : (c.length : ℕ∞) ≤ (2 * k + 1 : ℕ∞) := by
    exact_mod_cast (by omega : c.length ≤ 2 * k + 1)
  exact not_lt_of_ge (hge.trans hle) hgirth

/-- Triangle inequality for `edist`: adjacent vertices have distances differing by at most 1. -/
private lemma edist_adj_cases {V : Type*} {G : SimpleGraph V} {v u w : V} {j : ℕ}
    (hu : G.edist v u = j) (hadj : G.Adj u w) :
    G.edist v w = (j - 1 : ℕ) ∨ G.edist v w = j ∨ G.edist v w = (j + 1 : ℕ) := by
  have h1 : G.edist v w ≤ (j + 1 : ℕ) := by
    calc G.edist v w ≤ G.edist v u + G.edist u w := SimpleGraph.edist_triangle
      _ = (j : ℕ∞) + 1 := by rw [hu, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hne_top : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (j + 1)) h1
  obtain ⟨d, hd⟩ : ∃ d : ℕ, G.edist v w = d := ⟨(G.edist v w).toNat, (ENat.natCast_toNat hne_top).symm⟩
  have h2 : G.edist v u ≤ (d + 1 : ℕ) := by
    calc G.edist v u ≤ G.edist v w + G.edist w u := SimpleGraph.edist_triangle
      _ = (d : ℕ∞) + 1 := by rw [hd, SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hd] at h1
  rw [hu] at h2
  have hd1 : d ≤ j + 1 := ENat.natCast_le_natCast.mp h1
  have hd2 : j ≤ d + 1 := ENat.natCast_le_natCast.mp h2
  rw [hd]
  rcases (by omega : d = j - 1 ∨ d = j ∨ d = j + 1) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- In a graph with girth `> 2k + 1` and minimum degree `≥ t + 1`, the `k`-th BFS sphere
around any vertex `v` has size at least `t ^ k`. -/
private lemma edist_sphere_card_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (hk : 1 ≤ k)
    (hgirth : (2 * k + 1 : ℕ∞) < G.egirth) (hmindeg : ∀ u : V, t + 1 ≤ G.degree u)
    (v : V) :
    t ^ k ≤ (Finset.univ.filter fun u => G.edist v u = k).card := by
  classical
  let L : ℕ → Finset V := fun j => Finset.univ.filter fun u => G.edist v u = j
  have hstep : ∀ j, 1 ≤ j → j ≤ k → (t + 1) * t ^ (j - 1) ≤ (L j).card := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
      · simp only [Nat.add_sub_cancel, pow_zero, mul_one]
        have hsub : G.neighborFinset v ⊆ L 1 := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          exact SimpleGraph.edist_eq_one_iff_adj.mpr hu
        calc t + 1 ≤ G.degree v := hmindeg v
          _ = (G.neighborFinset v).card := rfl
          _ ≤ (L 1).card := Finset.card_le_card hsub
      · have ih' := ih hjpos (by omega)
        let E := (L j ×ˢ L (j + 1)).filter fun p => G.Adj p.1 p.2
        have hlower : t * (L j).card ≤ E.card := by
          have hcard : E.card = ∑ u ∈ L j, (L (j + 1) |>.filter (G.Adj u)).card := by
            rw [Finset.card_filter, Finset.sum_product]
            congr 1; ext u; rw [Finset.card_filter]
          rw [hcard]
          calc t * (L j).card = ∑ _u ∈ L j, t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ L j, (L (j + 1) |>.filter (G.Adj u)).card := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hu_dist : G.edist v u = j := (Finset.mem_filter.mp hu).2
              have hpart : G.neighborFinset u ⊆
                  (L (j - 1)).filter (G.Adj u) ∪ (L (j + 1)).filter (G.Adj u) := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset] at hw
                rcases edist_adj_cases hu_dist hw with hdm | hd0 | hdp
                · exact Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdm⟩, hw⟩)
                · exact absurd hw (edist_sphere_indep hgirth (by omega) hu_dist hd0)
                · exact Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdp⟩, hw⟩)
              have hpar_le : ((L (j - 1)).filter (G.Adj u)).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
                have hw₁' := Finset.mem_filter.mp hw₁
                have hw₂' := Finset.mem_filter.mp hw₂
                have hd₁ : G.edist v w₁ = (j - 1 : ℕ) := (Finset.mem_filter.mp hw₁'.1).2
                have hd₂ : G.edist v w₂ = (j - 1 : ℕ) := (Finset.mem_filter.mp hw₂'.1).2
                have hj_eq : j - 1 + 1 = j := by omega
                exact edist_sphere_unique_parent hgirth (by omega) (by rw [hj_eq]; exact hu_dist)
                  hd₁ hd₂ hw₁'.2.symm hw₂'.2.symm
              have hdeg : t + 1 ≤ (G.neighborFinset u).card := hmindeg u
              have hunion : (G.neighborFinset u).card ≤
                  ((L (j - 1)).filter (G.Adj u)).card + ((L (j + 1)).filter (G.Adj u)).card :=
                (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
              omega
        have hupper : E.card ≤ (L (j + 1)).card := by
          have hcard : E.card = ∑ w ∈ L (j + 1), (L j |>.filter (fun u => G.Adj u w)).card := by
            rw [Finset.card_filter, Finset.sum_product_right]
            congr 1; ext w; rw [Finset.card_filter]
          rw [hcard]
          calc ∑ w ∈ L (j + 1), (L j |>.filter (fun u => G.Adj u w)).card
              ≤ ∑ _w ∈ L (j + 1), 1 := by
                refine Finset.sum_le_sum fun w hw => Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
                have hu₁' := Finset.mem_filter.mp hu₁
                have hu₂' := Finset.mem_filter.mp hu₂
                exact edist_sphere_unique_parent hgirth hjk (Finset.mem_filter.mp hw).2
                  (Finset.mem_filter.mp hu₁'.1).2 (Finset.mem_filter.mp hu₂'.1).2 hu₁'.2 hu₂'.2
            _ = (L (j + 1)).card := by simp
        have hmul : (t + 1) * t ^ j = t * ((t + 1) * t ^ (j - 1)) := by
          cases j with
          | zero => omega
          | succ j' => simp [pow_succ]; ring
        rw [Nat.add_sub_cancel, hmul]
        exact (Nat.mul_le_mul_left t ih').trans (hlower.trans hupper)
  have h1 := hstep k hk le_rfl
  calc t ^ k = t * t ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ]; ring
    _ ≤ (t + 1) * t ^ (k - 1) := Nat.mul_le_mul_right _ (Nat.le_succ t)
    _ ≤ (L k).card := h1

/-- Induced subgraph has girth at least that of the ambient graph. -/
private lemma egirth_le_egirth_induce {V : Type*} (G : SimpleGraph V) (s : Set V) :
    G.egirth ≤ (G.induce s).egirth :=
  (SimpleGraph.Embedding.induce s).isContained.egirth_le

/-- Adding one color class (an independent set `I`) to a `c`-coloring of `G.induce Iᶜ` gives
a `(c + 1)`-coloring of `G`. -/
private lemma colorable_of_induce_compl_colorable {V : Type*} {G : SimpleGraph V}
    {I : Set V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) {c : ℕ}
    (hcol : (G.induce Iᶜ).Colorable c) : G.Colorable (c + 1) := by
  classical
  obtain ⟨f⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v ∈ I then Fin.last c else (f ⟨v, hv⟩).castSucc) ?_⟩
  intro u v huv
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact absurd huv (hI u hu v hv)
  · simp only [hu, hv, ↓reduceDIte]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [hu, hv, ↓reduceDIte]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    have hval := Fin.castSucc_injective c heq
    exact f.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv hval

/-- Removing a vertex of degree strictly less than `c` from a `c`-colorable graph preserves
`c`-colorability. -/
private lemma colorable_of_delete_low_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {c : ℕ}
    (hdeg : G.degree v < c)
    (hcol : (G.induce ({v}ᶜ : Set V)).Colorable c) : G.Colorable c := by
  classical
  obtain ⟨f⟩ := hcol
  let used : Finset (Fin c) :=
    (G.neighborFinset v).attach.image fun u =>
      f ⟨u.1, fun h => G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2) h.symm⟩
  have hcard_lt : used.card < (Finset.univ : Finset (Fin c)).card := by
    calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v).card := Finset.card_attach
      _ = G.degree v := G.card_neighborFinset_eq_degree (v := v)
      _ < c := hdeg
      _ = (Finset.univ : Finset (Fin c)).card := by simp
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨col_v, hcol_v⟩ := hne
  have hcol_v_not : col_v ∉ used := (Finset.mem_sdiff.mp hcol_v).2
  refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u = v then col_v else f ⟨u, hu⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact absurd hxy (G.irrefl)
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    apply hcol_v_not
    rw [heq]
    refine Finset.mem_image.mpr
      ⟨⟨y, (SimpleGraph.mem_neighborFinset G v y).mpr (hx ▸ hxy)⟩, Finset.mem_attach _ _, rfl⟩
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    apply hcol_v_not
    rw [← heq]
    refine Finset.mem_image.mpr
      ⟨⟨x, (SimpleGraph.mem_neighborFinset G v x).mpr (hy ▸ hxy.symm)⟩, Finset.mem_attach _ _, rfl⟩
  · simp only [hx, hy, ↓reduceDIte]
    exact f.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy

/-- Key coloring bound for odd-girth graphs: if `k ≥ 1`, `t ≥ 1`, and `G` on `n` vertices has
`egirth G > 2k + 1`, then `G` is `(t + 1 + n / t ^ k)`-colorable. -/
private lemma colorable_of_egirth_gt_odd {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → (2 * k + 1 : ℕ∞) < G.egirth →
      G.Colorable (t + 1 + n / t ^ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hgirth
    classical
    by_cases hV : Nonempty V
    · by_cases hlow : ∃ v : V, G.degree v ≤ t
      · obtain ⟨v, hv⟩ := hlow
        let s₀ : Set V := ({v}ᶜ : Set V)
        have hcard' : Fintype.card s₀ = n - 1 := by
          change Fintype.card {u : V // u ∉ ({v} : Set V)} = n - 1
          rw [Fintype.card_subtype_compl, hcard]; simp
        have hlt : n - 1 < n := by
          have : 0 < n := by rw [← hcard]; exact Fintype.card_pos
          omega
        have hgirth' : (2 * k + 1 : ℕ∞) < (G.induce s₀).egirth :=
          lt_of_lt_of_le hgirth (egirth_le_egirth_induce G _)
        have hcol' : (G.induce s₀).Colorable (t + 1 + (n - 1) / t ^ k) :=
          ih (n - 1) hlt s₀ (G.induce s₀) hcard' hgirth'
        have hmono : t + 1 + (n - 1) / t ^ k ≤ t + 1 + n / t ^ k :=
          Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le n 1)) _
        have hdeg_lt : G.degree v < t + 1 + n / t ^ k :=
          Nat.lt_of_le_of_lt hv (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_add_right _ _))
        exact colorable_of_delete_low_deg hdeg_lt (hcol'.mono hmono)
      · push Not at hlow
        obtain ⟨v⟩ := hV
        let S : Finset V := Finset.univ.filter fun u => G.edist v u = k
        let s : Set V := (S : Set V)ᶜ
        have hScard : t ^ k ≤ S.card :=
          edist_sphere_card_lower G hk hgirth (fun u => hlow u) v
        have htk_pos : 0 < t ^ k := pow_pos (by omega) k
        have hSpos : 0 < S.card := lt_of_lt_of_le htk_pos hScard
        have hSle : S.card ≤ n := by
          rw [← hcard]; exact Finset.card_le_univ S
        have hcard' : Fintype.card s = n - S.card := by
          change Fintype.card {u : V // u ∉ (S : Set V)} = n - S.card
          rw [Fintype.card_subtype_compl]
          have hSc : Fintype.card {u : V // u ∈ (S : Set V)} = S.card := Fintype.card_coe S
          rw [hSc, hcard]
        have hgirth' : (2 * k + 1 : ℕ∞) < (G.induce s).egirth :=
          lt_of_lt_of_le hgirth (egirth_le_egirth_induce G _)
        have hcol' : (G.induce s).Colorable (t + 1 + (n - S.card) / t ^ k) :=
          ih (n - S.card) (by omega) s (G.induce s) hcard' hgirth'
        have hInd : ∀ u ∈ (S : Set V), ∀ w ∈ (S : Set V), ¬ G.Adj u w := by
          intro u hu w hw
          exact edist_sphere_indep hgirth le_rfl (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
        have hcol_full : G.Colorable (t + 1 + (n - S.card) / t ^ k + 1) :=
          colorable_of_induce_compl_colorable hInd hcol'
        have hdiv : (n - S.card) / t ^ k + 1 ≤ n / t ^ k := by
          have h1 : n - S.card + t ^ k ≤ n := by omega
          calc (n - S.card) / t ^ k + 1 = (n - S.card + t ^ k) / t ^ k :=
                (Nat.add_div_right _ htk_pos).symm
            _ ≤ n / t ^ k := Nat.div_le_div_right h1
        exact hcol_full.mono (by omega)
    · rw [not_nonempty_iff] at hV
      exact ⟨SimpleGraph.Coloring.mk (fun v => (IsEmpty.false v).elim)
        (fun {v} => (IsEmpty.false v).elim)⟩

end HelpersUpper

/--
Erdős [Er59b] proved that for odd $m$
$$\lim_{n\to\infty}\frac{\log h^{(m)}(n)}{\log n} \leq \frac{2}{m+1}.$$
The existence of the limit is open, so we state the bound for the upper limit: for every
$\varepsilon > 0$, eventually $h^{(m)}(n) \leq n^{2/(m+1) + \varepsilon}$.
-/
theorem erdos_626.variants.h_upper_odd :
    ∀ m : ℕ, Odd m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (h m n : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε) := by
  intro m hm ε hε
  obtain ⟨k, rfl⟩ := hm
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : h (2 * 0 + 1) n ≤ n := by
      unfold h
      refine csSup_le' ?_
      rintro c ⟨G, -, hG⟩
      have h1 := G.chromaticNumber_le_card
      rw [hG, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : (2 : ℝ) / ((2 * 0 + 1 : ℕ) + 1) + ε = 1 + ε := by norm_num
    rw [hexp]
    calc (h (2 * 0 + 1) n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have h_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 1, h_tend.eventually_ge_atTop 4] with n hn hnε
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let α : ℝ := 1 / ((k : ℝ) + 1)
    have hα_pos : 0 < α := by positivity
    have hα_eq : (2 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) = α := by
      push_cast; simp only [α]; field_simp; ring
    let t : ℕ := ⌈(n : ℝ) ^ α⌉₊
    have ht_pos : 1 ≤ t := by
      have : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
      exact Nat.ceil_pos.mpr this
    have ht_ge : (n : ℝ) ^ α ≤ (t : ℝ) := Nat.le_ceil _
    have ht_le : (t : ℝ) ≤ (n : ℝ) ^ α + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htk_ge : (n : ℝ) ^ ((k : ℝ) * α) ≤ (t : ℝ) ^ k := by
      calc (n : ℝ) ^ ((k : ℝ) * α) = ((n : ℝ) ^ α) ^ (k : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le, mul_comm]
        _ = ((n : ℝ) ^ α) ^ k := Real.rpow_natCast _ k
        _ ≤ (t : ℝ) ^ k := pow_le_pow_left₀ (by positivity) ht_ge k
    have hdiv_le : ((n / t ^ k : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
      have h1 : ((n / t ^ k : ℕ) : ℝ) * (t : ℝ) ^ k ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (t ^ k)
      have htk_pos : (0 : ℝ) < (t : ℝ) ^ k := by positivity
      calc ((n / t ^ k : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) ^ k := (le_div_iff₀ htk_pos).mpr h1
        _ ≤ (n : ℝ) / (n : ℝ) ^ ((k : ℝ) * α) :=
            div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos _) htk_ge
        _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((k : ℝ) * α) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) * α) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ α := by
            congr 1; simp only [α]; field_simp; ring
    have h_bound : h (2 * k + 1) n ≤ t + 1 + n / t ^ k := by
      unfold h
      refine csSup_le' ?_
      rintro c ⟨G, hgirth, hG⟩
      have hgirth' : (2 * k + 1 : ℕ∞) < G.egirth := by exact_mod_cast hgirth
      have hcol := colorable_of_egirth_gt_odd hk ht_pos n (Fin n) G (Fintype.card_fin n) hgirth'
      have hle := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
      rw [hG] at hle
      exact_mod_cast hle
    have h1_le_nα : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα_pos.le
    rw [hα_eq]
    calc (h (2 * k + 1) n : ℝ) ≤ ((t + 1 + n / t ^ k : ℕ) : ℝ) := by exact_mod_cast h_bound
      _ = (t : ℝ) + 1 + ((n / t ^ k : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((n : ℝ) ^ α + 1) + 1 + (n : ℝ) ^ α := by linarith
      _ = 2 * (n : ℝ) ^ α + 2 := by ring
      _ ≤ 4 * (n : ℝ) ^ α := by linarith
      _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ α := mul_le_mul_of_nonneg_right hnε (by positivity)
      _ = (n : ℝ) ^ (α + ε) := by rw [← Real.rpow_add hn_pos, add_comm]

section HelpersLower

private def bernoulliWeight {α : Type*} (U : Finset α) (p : ℝ) (E : Finset α) : ℝ :=
  p ^ E.card * (1 - p) ^ (U.card - E.card)

private lemma bernoulliWeight_nonneg {α : Type*} (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset α) :
    0 ≤ bernoulliWeight U p E := by
  unfold bernoulliWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

private lemma sum_bernoulliWeight {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ E ∈ U.powerset, bernoulliWeight U p E = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ E ∈ s.powerset, bernoulliWeight (insert a s) p E =
          (1 - p) * ∑ E ∈ s.powerset, bernoulliWeight s p E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE => ?_
        have hle : E.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
        have hsub : (insert a s).card - E.card = (s.card - E.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        simp only [bernoulliWeight, hsub, pow_succ]
        ring
      have h2 : ∑ E ∈ s.powerset.image (insert a), bernoulliWeight (insert a s) p E =
          p * ∑ E ∈ s.powerset, bernoulliWeight s p E := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun E hE => ?_
          have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
          simp only [bernoulliWeight, Finset.card_insert_of_notMem ha,
            Finset.card_insert_of_notMem haE, Nat.add_sub_add_right, pow_succ]
          ring
        · intro E₁ hE₁ E₂ hE₂ heq
          have ha₁ : a ∉ E₁ := fun h => ha (Finset.mem_powerset.mp hE₁ h)
          have ha₂ : a ∉ E₂ := fun h => ha (Finset.mem_powerset.mp hE₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro E hE₁ hE₂
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.mp hE₂
      exact ha (Finset.mem_powerset.mp hE₁ (Finset.mem_insert_self a E'))

private lemma sum_bernoulliWeight_subset {α : Type*} [DecidableEq α]
    {U F : Finset α} (hFU : F ⊆ U) (p : ℝ) :
    ∑ E ∈ U.powerset with F ⊆ E, bernoulliWeight U p E = p ^ F.card := by
  have hbij : ∑ E ∈ U.powerset with F ⊆ E, bernoulliWeight U p E =
      ∑ E' ∈ (U \ F).powerset, bernoulliWeight U p (F ∪ E') := by
    refine Finset.sum_bij (fun E _ => E \ F) ?_ ?_ ?_ ?_
    · intro E hE
      rw [Finset.mem_filter, Finset.mem_powerset] at hE
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hE.1 subset_rfl
    · intro E₁ hE₁ E₂ hE₂ heq
      rw [Finset.mem_filter] at hE₁ hE₂
      calc E₁ = F ∪ (E₁ \ F) := (Finset.union_sdiff_of_subset hE₁.2).symm
        _ = F ∪ (E₂ \ F) := by rw [heq]
        _ = E₂ := Finset.union_sdiff_of_subset hE₂.2
    · intro E' hE'
      rw [Finset.mem_powerset] at hE'
      refine ⟨F ∪ E', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hFU (hE'.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
      have hdisj : Disjoint F E' := Finset.disjoint_of_subset_right hE' Finset.disjoint_sdiff
      exact Finset.union_sdiff_cancel_left hdisj
    · intro E hE
      rw [Finset.mem_filter] at hE
      rw [Finset.union_sdiff_of_subset hE.2]
  rw [hbij]
  have hfac : ∀ E' ∈ (U \ F).powerset,
      bernoulliWeight U p (F ∪ E') = p ^ F.card * bernoulliWeight (U \ F) p E' := by
    intro E' hE'
    rw [Finset.mem_powerset] at hE'
    have hdisj : Disjoint F E' := Finset.disjoint_of_subset_right hE' Finset.disjoint_sdiff
    have hcard_u : (F ∪ E').card = F.card + E'.card := Finset.card_union_of_disjoint hdisj
    have hcard_s : (U \ F).card = U.card - F.card := Finset.card_sdiff_of_subset hFU
    have hsub : U.card - (F.card + E'.card) = (U \ F).card - E'.card := by rw [hcard_s]; omega
    simp only [bernoulliWeight, hcard_u, hsub, pow_add]
    ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

private lemma sum_bernoulliWeight_disjoint {α : Type*} [DecidableEq α]
    {U F : Finset α} (hFU : F ⊆ U) (p : ℝ) :
    ∑ E ∈ U.powerset with Disjoint F E, bernoulliWeight U p E = (1 - p) ^ F.card := by
  have hfilt : U.powerset.filter (fun E => Disjoint F E) = (U \ F).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hEU, hdisj⟩
      exact Finset.subset_sdiff.mpr ⟨hEU, hdisj.symm⟩
    · intro hE
      have h := Finset.subset_sdiff.mp hE
      exact ⟨h.1, h.2.symm⟩
  rw [hfilt]
  have hfac : ∀ E' ∈ (U \ F).powerset,
      bernoulliWeight U p E' = (1 - p) ^ F.card * bernoulliWeight (U \ F) p E' := by
    intro E' hE'
    rw [Finset.mem_powerset] at hE'
    have hcard_s : (U \ F).card = U.card - F.card := Finset.card_sdiff_of_subset hFU
    have hle1 : F.card ≤ U.card := Finset.card_le_card hFU
    have hle2 : E'.card ≤ (U \ F).card := Finset.card_le_card hE'
    have hsub : U.card - E'.card = F.card + ((U \ F).card - E'.card) := by omega
    simp only [bernoulliWeight, hsub, pow_add]
    ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

private def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

private def cycEdges {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ → Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun i : Fin ℓ =>
    s(f i, f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)

private lemma cycEdges_subset {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Fin ℓ → Fin n}
    (hf : Function.Injective f) : cycEdges hℓ f ⊆ allEdges n := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  simp only [allEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
  intro heq
  have hi := congrArg Fin.val (hf heq)
  dsimp at hi
  by_cases hlast : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlast] at hi; omega
  · have : i.1 + 1 = ℓ := by omega
    rw [this, Nat.mod_self] at hi; omega

private lemma cycEdges_card {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Fin ℓ → Fin n}
    (hf : Function.Injective f) : (cycEdges hℓ f).card = ℓ := by
  unfold cycEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j heq
    have hne : ∀ k : Fin ℓ, (k.1 + 1) % ℓ ≠ k.1 := by
      intro k
      by_cases h : k.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt h]; omega
      · have : k.1 + 1 = ℓ := by omega
        rw [this, Nat.mod_self]; omega
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hf h1
    · have ha : i.1 = (j.1 + 1) % ℓ := congrArg Fin.val (hf h1)
      have hb : (i.1 + 1) % ℓ = j.1 := congrArg Fin.val (hf h2)
      -- Impossible for `ℓ ≥ 3` since `i ≡ j + 1` and `j ≡ i + 1 (mod ℓ)` forces `ℓ ∣ 2`.
      have h1' : (i.1 + 1) % ℓ = ((j.1 + 1) % ℓ + 1) % ℓ := by rw [ha]
      rw [Nat.mod_add_mod, hb] at h1'
      have h2' : j.1 = (j.1 + 2) % ℓ := by
        simpa [add_assoc] using h1'
      have hjlt : j.1 < ℓ := j.2
      by_cases hlt : j.1 + 2 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
      · have hmod : (j.1 + 2) % ℓ = j.1 + 2 - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h2'
        omega

private def pairEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  S.offDiag.image fun p => s(p.1, p.2)

private lemma pairEdges_subset {n : ℕ} (S : Finset (Fin n)) :
    pairEdges S ⊆ allEdges n := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  rw [Finset.mem_offDiag] at hp
  simp [allEdges, Sym2.mk_isDiag_iff, hp.2.2]

private lemma pairEdges_card {n : ℕ} (S : Finset (Fin n)) :
    (pairEdges S).card = S.card.choose 2 := by
  have h2 : 2 * (pairEdges S).card = S.offDiag.card := by
    have hfib : S.offDiag.card =
        ∑ e ∈ pairEdges S, (S.offDiag.filter fun p => s(p.1, p.2) = e).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [hfib]
    have heach : ∀ e ∈ pairEdges S, (S.offDiag.filter fun p => s(p.1, p.2) = e).card = 2 := by
      intro e he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_offDiag] at hab
      have hset : S.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hab.2.1, hab.1, hab.2.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro heq
      exact hab.2.2 (congrArg Prod.fst heq)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.offDiag_card, Nat.choose_two_right] at *
  have hdvd : 2 ∣ S.card * (S.card - 1) := Nat.even_mul_pred_self S.card |>.two_dvd
  have hsq : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases S.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  omega

/-- For `m ≥ 3` and large `n`, Erdős's probabilistic deletion yields a graph on `Fin n`
with girth `> m` and chromatic number `≥ n ^ (1 / (2 * m) - ε)`. -/
private lemma exists_high_girth_high_chrom {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (m : ℕ∞) < G.egirth ∧ (n : ℝ) ^ (1 / (2 * (m : ℝ)) - ε) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let θ : ℝ := 1 / (2 * (m : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 6 := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mθ_pos : 0 < 1 - θ := by linarith
  -- Asymptotic bounds as `n → ∞`:
  -- 1. `2 * m * n ^ (1 / 2) < (1 / 2) * n` (i.e. `4 * m < n ^ (1 / 2)`)
  have h_cyc : ∀ᶠ n : ℕ in atTop, (4 : ℝ) * m < (n : ℝ) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (4 * m)
  -- 2. `log n ≥ 2` and `4 * n ^ (1 - θ) * log n ≥ 4`
  have h_log : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have h_n1mθ : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 - θ) :=
    ((tendsto_rpow_atTop h1mθ_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  -- 3. `10 * log n ≤ n ^ ε` (from `isLittleO_log_rpow_atTop`)
  have h_log_rpow : ∀ᶠ n : ℕ in atTop, 10 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
    have hlo := (isLittleO_log_rpow_atTop hε).comp_tendsto tendsto_natCast_atTop_atTop
    have hbound := hlo.bound (show (0 : ℝ) < 1 / 10 by norm_num)
    filter_upwards [hbound, Filter.eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ε := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      abs_of_nonneg hrpow_nn] at hn
    linarith
  filter_upwards [Filter.eventually_ge_atTop 2, h_cyc, h_log, h_n1mθ, h_log_rpow] with
    n hn2 hcyc hlog hn1mθ hlogrpow
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let p : ℝ := (n : ℝ) ^ (θ - 1)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos _
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    calc (n : ℝ) ^ (θ - 1) ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  let s : ℕ := ⌈4 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ)⌉₊
  have hs_ge_real : 4 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le_real : (s : ℝ) ≤ 4 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hs_ge4 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast this
  -- Work over `U = allEdges n`.
  let U := allEdges n
  -- Short cycle witnesses: `(ℓ, f)` with `ℓ ∈ Icc 3 m` and `f : Fin ℓ → Fin n` injective.
  let CycWit := (Finset.Icc 3 m).sigma fun ℓ =>
    (Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective
  let X : Finset (Sym2 (Fin n)) → ℕ := fun E =>
    (CycWit.filter fun w =>
      if hℓ : 3 ≤ w.1 then cycEdges hℓ w.2 ⊆ E else False).card
  let IndepWit := (Finset.univ : Finset (Fin n)).powersetCard s
  let Y : Finset (Sym2 (Fin n)) → ℕ := fun E =>
    (IndepWit.filter fun S => Disjoint (pairEdges S) E).card
  -- Expectation of `X`:
  have hEX : ∑ E ∈ U.powerset, bernoulliWeight U p E * (X E : ℝ) < (n : ℝ) / 4 := by
    have hswap : ∑ E ∈ U.powerset, bernoulliWeight U p E * (X E : ℝ) =
        ∑ w ∈ CycWit, ∑ E ∈ U.powerset with
          (if hℓ : 3 ≤ w.1 then cycEdges hℓ w.2 ⊆ E else False), bernoulliWeight U p E := by
      simp only [X, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_filter]
    rw [hswap]
    have heach : ∀ w ∈ CycWit,
        (∑ E ∈ U.powerset with (if hℓ : 3 ≤ w.1 then cycEdges hℓ w.2 ⊆ E else False),
          bernoulliWeight U p E) = p ^ w.1 := by
      intro w hw
      rw [Finset.mem_sigma] at hw
      have hℓ : 3 ≤ w.1 := (Finset.mem_Icc.mp hw.1).1
      have hinj : Function.Injective w.2 := (Finset.mem_filter.mp hw.2).2
      simp only [hℓ, ↓reduceDIte]
      rw [sum_bernoulliWeight_subset (cycEdges_subset hℓ hinj), cycEdges_card hℓ hinj]
    rw [Finset.sum_congr rfl heach]
    have hsum_le : ∑ w ∈ CycWit, p ^ w.1 ≤ ∑ ℓ ∈ Finset.Icc 3 m, (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hℓm : ℓ ≤ m := (Finset.mem_Icc.mp hℓ).2
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective).card ≤ n ^ ℓ := by
        calc ((Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective).card
            ≤ (Finset.univ : Finset (Fin ℓ → Fin n)).card := Finset.card_filter_le _ _
          _ = n ^ ℓ := by simp
      have hnp : (n : ℝ) * p = (n : ℝ) ^ θ := by
        dsimp only [p]
        calc (n : ℝ) * (n : ℝ) ^ (θ - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (θ - 1) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + (θ - 1)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ θ := by ring_nf
      calc (((Finset.univ : Finset (Fin ℓ → Fin n)).filter Function.Injective).card : ℝ) * p ^ ℓ
          ≤ ((n ^ ℓ : ℕ) : ℝ) * p ^ ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = ((n : ℝ) * p) ^ ℓ := by push_cast; rw [mul_pow]
        _ = ((n : ℝ) ^ θ) ^ ℓ := by rw [hnp]
        _ = (n : ℝ) ^ ((ℓ : ℝ) * θ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            have hℓm' : (ℓ : ℝ) ≤ m := by exact_mod_cast hℓm
            dsimp only [θ]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hcard_Icc : (Finset.Icc 3 m).card ≤ m := by rw [Nat.card_Icc]; omega
    calc ∑ w ∈ CycWit, p ^ w.1
        ≤ ∑ _ℓ ∈ Finset.Icc 3 m, (n : ℝ) ^ (1 / 2 : ℝ) := hsum_le
      _ = ((Finset.Icc 3 m).card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Icc) (by positivity)
      _ < ((n : ℝ) ^ (1 / 2 : ℝ) / 4) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hpos_half : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
          nlinarith
      _ = (n : ℝ) / 4 := by
          have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          linarith
  -- Expectation of `Y`:
  have hEY : ∑ E ∈ U.powerset, bernoulliWeight U p E * (Y E : ℝ) < 1 / 2 := by
    have hswap : ∑ E ∈ U.powerset, bernoulliWeight U p E * (Y E : ℝ) =
        ∑ S ∈ IndepWit, ∑ E ∈ U.powerset with Disjoint (pairEdges S) E, bernoulliWeight U p E := by
      simp only [Y, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_filter]
    rw [hswap]
    have heach : ∀ S ∈ IndepWit,
        (∑ E ∈ U.powerset with Disjoint (pairEdges S) E, bernoulliWeight U p E) =
          (1 - p) ^ (s.choose 2) := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      rw [sum_bernoulliWeight_disjoint (pairEdges_subset S), pairEdges_card S, hScard]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hcard_ind : IndepWit.card = n.choose s := by simp [IndepWit]
    rw [hcard_ind]
    have hchoose_le : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by
      have hnat : n.choose s ≤ n ^ s := by
        calc n.choose s ≤ n.choose s * s.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)
          _ = s.factorial * n.choose s := mul_comm _ _
          _ = n.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
          _ ≤ n ^ s := Nat.descFactorial_le_pow n s
      exact_mod_cast hnat
    have h1mp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow_le : (1 - p) ^ (s.choose 2) ≤ Real.exp (-p * (s.choose 2 : ℝ)) := by
      calc (1 - p) ^ (s.choose 2) ≤ (Real.exp (-p)) ^ (s.choose 2) :=
            pow_le_pow_left₀ (by linarith) h1mp _
        _ = Real.exp ((s.choose 2 : ℝ) * (-p)) := (Real.exp_nat_mul (-p) (s.choose 2)).symm
        _ = Real.exp (-p * (s.choose 2 : ℝ)) := by ring_nf
    have hps : 4 * Real.log (n : ℝ) ≤ p * (s : ℝ) := by
      have hcancel : p * (n : ℝ) ^ (1 - θ) = 1 := by
        dsimp only [p]
        rw [← Real.rpow_add hn_pos]
        norm_num
      calc 4 * Real.log (n : ℝ) = p * (4 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ)) := by
            calc 4 * Real.log (n : ℝ) = 1 * (4 * Real.log (n : ℝ)) := (one_mul _).symm
              _ = (p * (n : ℝ) ^ (1 - θ)) * (4 * Real.log (n : ℝ)) := by rw [hcancel]
              _ = p * (4 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ)) := by ring
        _ ≤ p * (s : ℝ) := mul_le_mul_of_nonneg_left hs_ge_real hp_pos.le
    have hch2 : (3 : ℝ) / 8 * (s : ℝ) ^ 2 ≤ (s.choose 2 : ℝ) := by
      have h2 : 2 * s.choose 2 = s * (s - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
      have h2R : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
        have hs1 : 1 ≤ s := by omega
        have := congrArg (fun k : ℕ => (k : ℝ)) h2
        push_cast [Nat.cast_sub hs1] at this
        exact this
      have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge4
      nlinarith
    have hexp_arg : (s : ℝ) * Real.log (n : ℝ) + (-p * (s.choose 2 : ℝ)) ≤ -1 := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have h1 : (3 / 2 : ℝ) * (s : ℝ) * Real.log (n : ℝ) ≤ p * (s.choose 2 : ℝ) := by
        calc (3 / 2 : ℝ) * (s : ℝ) * Real.log (n : ℝ)
            = (3 / 8 : ℝ) * (s : ℝ) * (4 * Real.log (n : ℝ)) := by ring
          _ ≤ (3 / 8 : ℝ) * (s : ℝ) * (p * (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hps (by positivity)
          _ = p * ((3 / 8 : ℝ) * (s : ℝ) ^ 2) := by ring
          _ ≤ p * (s.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hch2 hp_pos.le
      have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge4
      nlinarith
    have hns : (n : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
    have hexpm1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    calc (n.choose s : ℝ) * (1 - p) ^ (s.choose 2)
        ≤ (n : ℝ) ^ s * Real.exp (-p * (s.choose 2 : ℝ)) :=
          mul_le_mul hchoose_le hpow_le (by positivity) (by positivity)
      _ = Real.exp ((s : ℝ) * Real.log (n : ℝ) + (-p * (s.choose 2 : ℝ))) := by
          rw [hns, ← Real.exp_add]
      _ ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr hexp_arg
      _ < 1 / 2 := hexpm1
  -- Probabilistic existence of a good edge set `E₀ ∈ U.powerset`:
  have hsum_lt : ∑ E ∈ U.powerset, bernoulliWeight U p E * (2 * (X E : ℝ) / (n : ℝ) + (Y E : ℝ)) <
      ∑ E ∈ U.powerset, bernoulliWeight U p E * 1 := by
    have h1 : ∑ E ∈ U.powerset, bernoulliWeight U p E * (2 * (X E : ℝ) / (n : ℝ) + (Y E : ℝ)) =
        (2 / (n : ℝ)) * (∑ E ∈ U.powerset, bernoulliWeight U p E * (X E : ℝ)) +
          ∑ E ∈ U.powerset, bernoulliWeight U p E * (Y E : ℝ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun E _ => ?_; ring
    rw [h1]
    have hsum1 : ∑ E ∈ U.powerset, bernoulliWeight U p E * 1 = 1 := by
      simp_rw [mul_one]; exact sum_bernoulliWeight U p
    rw [hsum1]
    have hXpart : (2 / (n : ℝ)) * (∑ E ∈ U.powerset, bernoulliWeight U p E * (X E : ℝ)) < 1 / 2 := by
      have : (2 / (n : ℝ)) * ((n : ℝ) / 4) = 1 / 2 := by field_simp; ring
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hn_pos]
    linarith
  have hexists : ∃ E ∈ U.powerset, 2 * (X E : ℝ) / (n : ℝ) + (Y E : ℝ) < 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ E ∈ U.powerset, bernoulliWeight U p E * 1 ≤
        ∑ E ∈ U.powerset, bernoulliWeight U p E * (2 * (X E : ℝ) / (n : ℝ) + (Y E : ℝ)) :=
      Finset.sum_le_sum fun E hE =>
        mul_le_mul_of_nonneg_left (hall E hE) (bernoulliWeight_nonneg U hp_pos.le hp_le1 E)
    linarith
  obtain ⟨E₀, hE₀, hgood⟩ := hexists
  have hY0 : Y E₀ = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (Y E₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have h2 : (0 : ℝ) ≤ 2 * (X E₀ : ℝ) / (n : ℝ) := by positivity
    linarith
  have hXlt : 2 * X E₀ < n := by
    have h1 : 2 * (X E₀ : ℝ) / (n : ℝ) < 1 := by
      have : (0 : ℝ) ≤ (Y E₀ : ℝ) := by positivity
      linarith
    have h2 : 2 * (X E₀ : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp h1
    exact_mod_cast h2
  -- Delete one vertex per short cycle witness in `E₀`.
  let BadWits := CycWit.filter fun w =>
    if hℓ : 3 ≤ w.1 then cycEdges hℓ w.2 ⊆ E₀ else False
  let D : Finset (Fin n) := BadWits.attach.image fun w =>
    w.1.2 ⟨0, by
      have hw := (Finset.mem_filter.mp w.2).1
      have hℓ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hw).1).1
      omega⟩
  have hD_card : D.card ≤ X E₀ := by
    calc D.card ≤ BadWits.attach.card := Finset.card_image_le
      _ = BadWits.card := Finset.card_attach
      _ = X E₀ := rfl
  let Uv : Finset (Fin n) := Finset.univ \ D
  have hUv_card : n ≤ 2 * Uv.card := by
    have hcard : Uv.card = n - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    omega
  -- Construct `G` on `Fin n` by keeping edges of `E₀` strictly inside `Uv`.
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ∈ Uv ∧ v ∈ Uv ∧ u ≠ v ∧ s(u, v) ∈ E₀
      symm := ⟨fun _ _ ⟨hu, hv, hne, he⟩ => ⟨hv, hu, hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩ }
  refine ⟨G, ?_, ?_⟩
  · -- Part 1: `(m : ℕ∞) < G.egirth`.
    rw [lt_iff_not_ge]
    intro hle
    have hnot_acyc : ¬ G.IsAcyclic := by
      intro ha
      rw [SimpleGraph.egirth_eq_top.mpr ha] at hle
      exact ENat.natCast_ne_top m (top_unique hle)
    obtain ⟨a, c, hc_cyc, hc_eq⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
    have hclen_le : c.length ≤ m := by
      rw [hc_eq] at hle
      exact ENat.natCast_le_natCast.mp hle
    have hclen_ge : 3 ≤ c.length := hc_cyc.three_le_length
    let f : Fin c.length → Fin n := fun i => c.getVert i.1
    have hf_inj : Function.Injective f := by
      intro i j hij
      have := hc_cyc.getVert_injOn' (by show i.1 ≤ c.length - 1; omega)
        (by show j.1 ≤ c.length - 1; omega) hij
      exact Fin.ext this
    have hf_edges : cycEdges hclen_ge f ⊆ E₀ := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      have hadj : G.Adj (c.getVert i.1) (c.getVert (i.1 + 1)) :=
        c.adj_getVert_succ i.2
      by_cases hlast : i.1 + 1 < c.length
      · have hmod : (i.1 + 1) % c.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
        simpa [f, hmod] using hadj.2.2.2
      · have hlast' : i.1 + 1 = c.length := by omega
        have hmod : (i.1 + 1) % c.length = 0 := by rw [hlast', Nat.mod_self]
        have hgv : c.getVert (i.1 + 1) = c.getVert 0 := by
          rw [hlast', SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        have he' := hadj.2.2.2
        rw [hgv] at he'
        simpa [f, hmod] using he'
    have hw_mem : (⟨c.length, f⟩ : Sigma fun ℓ => Fin ℓ → Fin n) ∈ BadWits := by
      simp only [BadWits, CycWit, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_univ, true_and, hclen_ge, ↓reduceDIte]
      exact ⟨⟨hclen_le, hf_inj⟩, hf_edges⟩
    have ha_in_D : a ∈ D := by
      have ha0 : f ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero c
      rw [← ha0]
      exact Finset.mem_image.mpr ⟨⟨⟨c.length, f⟩, hw_mem⟩, Finset.mem_attach _ _, rfl⟩
    have ha_in_Uv : a ∈ Uv := by
      have hadj0 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
      rw [SimpleGraph.Walk.getVert_zero] at hadj0
      exact hadj0.1
    exact (Finset.mem_sdiff.mp ha_in_Uv).2 ha_in_D
  · -- Part 2: `(n : ℝ) ^ (θ - ε) ≤ (G.chromaticNumber.toNat : ℝ)`.
    let k := G.chromaticNumber.toNat
    have hchrom_ne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top n) (by simpa using G.chromaticNumber_le_card)
    have hcol : G.Colorable k :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq (ENat.natCast_toNat hchrom_ne_top).symm)
    obtain ⟨col⟩ := hcol
    -- Every color class inside `Uv` has size `< s`.
    have hclass_lt : ∀ j : Fin k, (Uv.filter fun u => col u = j).card < s := by
      intro j
      by_contra hge
      push Not at hge
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
      have hT_disj : Disjoint (pairEdges T) E₀ := by
        rw [Finset.disjoint_left]
        intro e heT heE₀
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp heT
        rw [Finset.mem_offDiag] at huv
        have hu := Finset.mem_filter.mp (hTsub huv.1)
        have hv := Finset.mem_filter.mp (hTsub huv.2.1)
        have hadj : G.Adj u v := ⟨hu.1, hv.1, huv.2.2, heE₀⟩
        exact col.valid hadj (hu.2.trans hv.2.symm)
      have hT_mem : T ∈ IndepWit.filter fun S => Disjoint (pairEdges S) E₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, hT_disj⟩
      have hYpos : 0 < Y E₀ := Finset.card_pos.mpr ⟨T, hT_mem⟩
      omega
    have hUv_sum : Uv.card = ∑ j : Fin k, (Uv.filter fun u => col u = j).card := by
      rw [Finset.card_eq_sum_card_fiberwise (fun u _ => Finset.mem_univ (col u))]
    have hks : n ≤ 2 * k * s := by
      have h1 : Uv.card ≤ k * s := by
        calc Uv.card = ∑ j : Fin k, (Uv.filter fun u => col u = j).card := hUv_sum
          _ ≤ ∑ _j : Fin k, s := Finset.sum_le_sum fun j _ => (hclass_lt j).le
          _ = k * s := by simp
      calc n ≤ 2 * Uv.card := hUv_card
        _ ≤ 2 * (k * s) := Nat.mul_le_mul_left 2 h1
        _ = 2 * k * s := by ring
    have hs_ub : (s : ℝ) ≤ 5 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ) := by nlinarith
      linarith
    have h2s_pos : 0 < 2 * (s : ℝ) := by positivity
    have hk_ge : (n : ℝ) / (2 * (s : ℝ)) ≤ (k : ℝ) := by
      rw [div_le_iff₀ h2s_pos]
      have hksR : (n : ℝ) ≤ 2 * (k : ℝ) * (s : ℝ) := by exact_mod_cast hks
      linarith
    have h_final : (n : ℝ) ^ (θ - ε) ≤ (n : ℝ) / (2 * (s : ℝ)) := by
      have hdenom_le : 2 * (s : ℝ) ≤ (n : ℝ) ^ (1 - θ + ε) := by
        calc 2 * (s : ℝ) ≤ 2 * (5 * (n : ℝ) ^ (1 - θ) * Real.log (n : ℝ)) := by linarith
          _ = (n : ℝ) ^ (1 - θ) * (10 * Real.log (n : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ (1 - θ) * (n : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_left hlogrpow (by positivity)
          _ = (n : ℝ) ^ (1 - θ + ε) := (Real.rpow_add hn_pos _ _).symm
      calc (n : ℝ) ^ (θ - ε) = (n : ℝ) ^ ((1 : ℝ) - (1 - θ + ε)) := by ring_nf
        _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 - θ + ε) := Real.rpow_sub hn_pos _ _
        _ = (n : ℝ) / (n : ℝ) ^ (1 - θ + ε) := by rw [Real.rpow_one]
        _ ≤ (n : ℝ) / (2 * (s : ℝ)) :=
            div_le_div_of_nonneg_left hn_pos.le h2s_pos hdenom_le
    exact h_final.trans hk_ge

end HelpersLower

/--
Erdős [Er59b] proved that
$$\lim_{n\to\infty}\frac{\log h^{(m)}(n)}{\log n} \gg \frac{1}{m}.$$
The existence of the limit is open, so we state the lower bound for the lower limit: there is
an absolute constant $c > 0$ such that for every $m \geq 1$ and $\varepsilon > 0$, eventually
$h^{(m)}(n) \geq n^{c/m - \varepsilon}$.
-/
theorem erdos_626.variants.h_lower :
    ∃ c > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (c / (m : ℝ) - ε) ≤ (h m n : ℝ) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro m hm ε hε
  by_cases hm3 : 3 ≤ m
  · filter_upwards [exists_high_girth_high_chrom hm3 hε] with n ⟨G, hgirth, hchrom⟩
    have hchrom_ne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top n) (by simpa using G.chromaticNumber_le_card)
    have hmem : G.chromaticNumber.toNat ∈
        {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} :=
      ⟨G, hgirth, (ENat.natCast_toNat hchrom_ne_top).symm⟩
    have hbdd : BddAbove
        {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
      refine ⟨n, ?_⟩
      rintro c ⟨G', -, hG'⟩
      have hle := G'.chromaticNumber_le_card
      rw [hG', Fintype.card_fin] at hle
      exact_mod_cast hle
    have hle : G.chromaticNumber.toNat ≤ h m n := le_csSup hbdd hmem
    have hexp : (1 / 2 : ℝ) / (m : ℝ) - ε = 1 / (2 * (m : ℝ)) - ε := by ring
    rw [hexp]
    exact hchrom.trans (by exact_mod_cast hle)
  · -- Case `m = 1` or `m = 2`: `h m n = n ≥ n ^ (1 / (2 * m) - ε)`.
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_eq : h m n = n := by
      unfold h
      apply IsGreatest.csSup_eq
      refine ⟨⟨⊤, ?_, by simp [SimpleGraph.chromaticNumber_top]⟩, ?_⟩
      · exact lt_of_lt_of_le (by exact_mod_cast (by omega : m < 3))
          (⊤ : SimpleGraph (Fin n)).three_le_egirth
      · rintro c ⟨G, -, hG⟩
        have hle := G.chromaticNumber_le_card
        rw [hG, Fintype.card_fin] at hle
        exact_mod_cast hle
    rw [hn_eq]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hexp_le : (1 / 2 : ℝ) / (m : ℝ) - ε ≤ 1 := by
      have : (1 / 2 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    calc (n : ℝ) ^ ((1 / 2 : ℝ) / (m : ℝ) - ε) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hexp_le
      _ = (n : ℝ) := Real.rpow_one _

end Erdos626

#print axioms Erdos626.erdos_626.variants.h_upper_odd
#print axioms Erdos626.erdos_626.variants.h_lower
