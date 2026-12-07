import Papers.arxiv_2608_03965.MooreAsymptotics

open Filter

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at graph distance at least `t` from every vertex of
`{w, x}`, i.e. the shortest path between the two edges has length at least `t`. We use the
extended distance `SimpleGraph.edist`, so vertices in different components are at distance `⊤`.
For `1 ≤ t` the two edges are automatically distinct (indeed vertex-disjoint): `t = 1` means
vertex-disjoint edges and `t = 2` means an induced `2K₂`. Only `1 ≤ t` is intended. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is $h_t(d)$: the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` contains two edges at distance at least `t`. As in [CCJK22] and [KMP26],
"at least `m` edges" is used, so `h t d - 1` is the largest number of edges of a graph with
maximum degree at most `d` in which any two edges are at distance less than `t`, i.e. whose line
graph has diameter at most `t`. Graphs on `Fin n` for arbitrary `n` cover all finite graphs. The
set is nonempty (for example `3 * d ^ t / 2 + 1` belongs to it by [CCJK22, Theorem 6]), so
`sInf` is a genuine minimum. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

private lemma lineGraph_edist_le_one_of_mem_both {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {a : V} (ha₁ : a ∈ e₁.1) (ha₂ : a ∈ e₂.1) :
    G.lineGraph.edist e₁ e₂ ≤ 1 := by
  by_cases heq : e₁ = e₂
  · rw [heq, SimpleGraph.edist_self]; exact zero_le
  · have hadj : G.lineGraph.Adj e₁ e₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heq, a, ha₁, ha₂⟩
    simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)

private lemma lineGraph_edist_le_walk_length_add_one {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) :
    ∀ (e₁ e₂ : G.edgeSet), a ∈ e₁.1 → b ∈ e₂.1 →
      G.lineGraph.edist e₁ e₂ ≤ (p.length + 1 : ℕ) := by
  induction p with
  | nil =>
    intro e₁ e₂ ha₁ ha₂
    simpa using lineGraph_edist_le_one_of_mem_both ha₁ ha₂
  | @cons u v w huv p' ih =>
    intro e₁ e₂ hu₁ hw₂
    let e_uv : G.edgeSet := ⟨s(u, v), huv⟩
    have h1 : G.lineGraph.edist e₁ e_uv ≤ 1 :=
      lineGraph_edist_le_one_of_mem_both hu₁ (Sym2.mem_mk_left u v)
    have h2 : G.lineGraph.edist e_uv e₂ ≤ (p'.length + 1 : ℕ) :=
      ih e_uv e₂ (Sym2.mem_mk_right u v) hw₂
    calc G.lineGraph.edist e₁ e₂
      _ ≤ G.lineGraph.edist e₁ e_uv + G.lineGraph.edist e_uv e₂ := SimpleGraph.edist_triangle
      _ ≤ 1 + (p'.length + 1 : ℕ) := add_le_add h1 h2
      _ = ((p'.length + 1) + 1 : ℕ) := by push_cast; ring

private lemma ediam_lineGraph_le_of_not_hasFarEdges {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (hno : ¬ HasFarEdges G t) :
    G.lineGraph.ediam ≤ t := by
  rw [SimpleGraph.ediam_le_iff]
  rintro ⟨e₁_val, he₁⟩ ⟨e₂_val, he₂⟩
  induction e₁_val using Sym2.ind with | _ u v =>
  induction e₂_val using Sym2.ind with | _ w x =>
  have huv : G.Adj u v := he₁
  have hwx : G.Adj w x := he₂
  have hlt : ∃ a ∈ ({u, v} : Set V), ∃ b ∈ ({w, x} : Set V), G.edist a b < (t : ℕ∞) := by
    by_contra hall
    push Not at hall
    exact hno ⟨u, v, w, x, huv, hwx, hall⟩
  obtain ⟨a, ha, b, hb, hdist⟩ := hlt
  have hne_top : G.edist a b ≠ ⊤ := ne_top_of_lt hdist
  obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hp_lt : p.length < t := by
    rw [← hp_len] at hdist
    exact Nat.cast_lt.mp hdist
  have ha_e : a ∈ (⟨s(u, v), he₁⟩ : G.edgeSet).1 := by
    simpa [Sym2.mem_iff] using ha
  have hb_e : b ∈ (⟨s(w, x), he₂⟩ : G.edgeSet).1 := by
    simpa [Sym2.mem_iff] using hb
  calc G.lineGraph.edist ⟨s(u, v), he₁⟩ ⟨s(w, x), he₂⟩
    _ ≤ (p.length + 1 : ℕ) := lineGraph_edist_le_walk_length_add_one p _ _ ha_e hb_e
    _ ≤ (t : ℕ∞) := by exact_mod_cast hp_lt

private lemma edist_le_one_of_mem_edge {V : Type*} {G : SimpleGraph V}
    {e : G.edgeSet} {a b : V} (ha : a ∈ e.1) (hb : b ∈ e.1) :
    G.edist a b ≤ 1 := by
  by_cases hab : a = b
  · rw [hab, SimpleGraph.edist_self]; exact zero_le
  · rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact absurd rfl hab
    · simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons huv .nil)
    · simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons huv.symm .nil)
    · exact absurd rfl hab

private lemma exists_mem_edist_le_lineWalk {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (q : G.lineGraph.Walk e₁ e₂) :
    ∃ a ∈ e₁.1, ∃ b ∈ e₂.1, G.edist a b ≤ ((q.length - 1 : ℕ) : ℕ∞) := by
  induction q with
  | @nil e =>
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ u v =>
    exact ⟨u, Sym2.mem_mk_left u v, u, Sym2.mem_mk_left u v, by simp⟩
  | @cons e₁ e' e₂ hadj q' ih =>
    obtain ⟨_, z, hz₁, hz'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    cases q' with
    | nil =>
      exact ⟨z, hz₁, z, hz', by simp⟩
    | @cons _ e'' _ hadj' q'' =>
      obtain ⟨a', ha', b, hb, hdist⟩ := ih
      have hza' : G.edist z a' ≤ 1 := edist_le_one_of_mem_edge hz' ha'
      refine ⟨z, hz₁, b, hb, ?_⟩
      calc G.edist z b
        _ ≤ G.edist z a' + G.edist a' b := SimpleGraph.edist_triangle
        _ ≤ 1 + (((SimpleGraph.Walk.cons hadj' q'').length - 1 : ℕ) : ℕ∞) :=
            add_le_add hza' hdist
        _ = (((SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj' q'')).length - 1 : ℕ) : ℕ∞) := by
            simp only [SimpleGraph.Walk.length_cons]
            norm_cast
            omega

private lemma not_hasFarEdges_of_ediam_lineGraph_le {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hdiam : G.lineGraph.ediam ≤ t) :
    ¬ HasFarEdges G t := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  let e₁ : G.edgeSet := ⟨s(u, v), huv⟩
  let e₂ : G.edgeSet := ⟨s(w, x), hwx⟩
  have hed : G.lineGraph.edist e₁ e₂ ≤ t := (SimpleGraph.ediam_le_iff.mp hdiam) e₁ e₂
  have hne_top : G.lineGraph.edist e₁ e₂ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
  obtain ⟨q, hq_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hq_le : q.length ≤ t := by
    rw [← hq_len] at hed
    exact Nat.cast_le.mp hed
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_edist_le_lineWalk q
  have ha' : a ∈ ({u, v} : Set V) := by
    simpa [e₁, Sym2.mem_iff] using ha
  have hb' : b ∈ ({w, x} : Set V) := by
    simpa [e₂, Sym2.mem_iff] using hb
  have hge : (t : ℕ∞) ≤ G.edist a b := hfar a ha' b hb'
  have hle : (t : ℕ∞) ≤ ((q.length - 1 : ℕ) : ℕ∞) := hge.trans hab
  have hnat : t ≤ q.length - 1 := Nat.cast_le.mp hle
  omega

private lemma lineDiamEdgeBound_le_h (t d : ℕ) (ht : 1 ≤ t) :
    Papers.arxiv_2608_03965.SimpleGraph.lineDiamEdgeBound t d ≤ h t d := by
  classical
  have hne : {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}.Nonempty := by
    refine ⟨SimpleGraph.mooreBoundOdd (2 * d) t + 1, fun n G hdeg hedge ↦ ?_⟩
    by_contra hno
    have hdiam : G.lineGraph.ediam ≤ t := ediam_lineGraph_le_of_not_hasFarEdges hno
    have hmax : G.maxDegree ≤ d := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le G d fun v ↦ ?_
      have hv := hdeg v
      rwa [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree v] at hv
    have hmoore :=
      Papers.arxiv_2608_03965.SimpleGraph.card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le
        G hmax hdiam
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hedge
    omega
  unfold h
  refine le_csInf hne ?_
  intro m hm
  obtain ⟨V, hFV, G, hDec, hmax, hdiam, hedge⟩ :=
    (Papers.arxiv_2608_03965.SimpleGraph.isGreatest_maxEdgesDegLineDiam t d).1
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g G' := G.overFinIso rfl
  have hmax' : G'.maxDegree ≤ d := iso.maxDegree_eq.symm.trans_le hmax
  have hdiam' : G'.lineGraph.ediam ≤ t := by
    rw [SimpleGraph.ediam_le_iff]
    intro e₁ e₂
    have hed := (SimpleGraph.ediam_le_iff.mp hdiam) (iso.lineGraph.symm e₁) (iso.lineGraph.symm e₂)
    rwa [iso.lineGraph.symm.edist_eq] at hed
  have hedge' : G'.edgeSet.ncard =
      Papers.arxiv_2608_03965.SimpleGraph.maxEdgesDegLineDiam t d := by
    rw [← G'.coe_edgeFinset, Set.ncard_coe_finset, ← iso.card_edgeFinset_eq, hedge]
  have hdeg' : ∀ v, (G'.neighborSet v).ncard ≤ d := fun v ↦ by
    rw [← G'.coe_neighborFinset v, Set.ncard_coe_finset, G'.card_neighborFinset_eq_degree v]
    exact (G'.degree_le_maxDegree v).trans hmax'
  have hno' : ¬ HasFarEdges G' t := not_hasFarEdges_of_ediam_lineGraph_le ht hdiam'
  have hlt : G'.edgeSet.ncard < m := by
    by_contra hle
    exact hno' (hm (Fintype.card V) G' hdeg' (not_lt.mp hle))
  rw [Papers.arxiv_2608_03965.SimpleGraph.lineDiamEdgeBound_def]
  omega

/--
For every fixed $t\geq 2$, $\liminf_{d\to\infty} h_t(d)/d^t \geq 1$ [CvBK26, Corollary 1.2]. This
confirms, in a strong form, the conjecture of [CCJK22] that $h_t(d)\geq (1-o(1))d^t$ for
infinitely many $d$.
-/
theorem erdos_934.variants.lower_liminf :
    ∀ t : ℕ, 2 ≤ t → ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      (1 - ε) * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  intro t ht ε hε
  filter_upwards
    [Papers.arxiv_2608_03965.SimpleGraph.eventually_one_sub_mul_pow_le_lineDiamEdgeBound ht hε]
    with d hd
  exact hd.trans (Nat.cast_le.mpr (lineDiamEdgeBound_le_h t d (by omega)))

/--
The same authors prove that, if $t$ is large, then there are infinitely many $d$ such that
$h_t(d) \geq 0.629^td^t$. See [CCJK22, Proposition 5].
-/
theorem erdos_934.variants.lower_large_t :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ᶠ d : ℕ in atTop, ((629 : ℝ) / 1000) ^ t * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  refine ⟨2, fun t ht ↦ ?_⟩
  have hpow : ((629 : ℝ) / 1000) ^ t ≤ 1 - (1 / 2 : ℝ) := by
    have h2 : ((629 : ℝ) / 1000) ^ 2 ≤ 1 - (1 / 2 : ℝ) := by norm_num
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht).trans h2
  have hev := erdos_934.variants.lower_liminf t ht (1 / 2) (by norm_num)
  exact hev.frequently.mono fun d hd ↦
    (mul_le_mul_of_nonneg_right hpow (pow_nonneg (Nat.cast_nonneg d) t)).trans hd

end Erdos934

#print axioms Erdos934.erdos_934.variants.lower_liminf
#print axioms Erdos934.erdos_934.variants.lower_large_t
