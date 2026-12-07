import Mathlib

open SimpleGraph Filter

namespace Erdos667

/-- A graph `G` on `n` vertices is *`(p, q)`-locally dense* if every set of `p` of its vertices
spans at least `q` edges of `G`; equivalently, every induced subgraph on `p` vertices has at
least `q` edges. -/
def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
/-- `H p q n` is `H(n) = H(n; p, q)`: the largest `m` such that *every* `(p, q)`-locally dense
graph on `n` vertices must contain a complete graph on `m` vertices `Kₘ`.

The condition "`G` contains `Kₘ`" is `¬ G.CliqueFree m`. Any `m`-clique needs `m ≤ n` vertices,
and the property is downward closed in `m`, so `Nat.findGreatest _ n` returns the genuine maximum. -/
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

/-- The growth exponent `c(p, q) = liminf_{n → ∞} (log H(n)) / (log n)`. -/
noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

section HelpersLowerBound

/-- Classical Erdős–Szekeres Ramsey upper bound: any graph on at least
`((s + t - 2).choose (s - 1))` vertices has either a `t`-clique or an `s`-independent set
(an `s`-clique in the complement). -/
private lemma erdos_szekeres_ramsey :
    ∀ k : ℕ, ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → s + t = k →
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
        (s + t - 2).choose (s - 1) ≤ Fintype.card V →
        ¬ G.CliqueFree t ∨ ¬ Gᶜ.CliqueFree s := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hs ht hst V _ G hcard
    classical
    rcases eq_or_lt_of_le hs with rfl | hs2
    · -- `s = 1`: `1 ≤ Fintype.card V`, so any singleton is a `1`-clique in `Gᶜ`.
      right
      have hpos : 0 < Fintype.card V := by
        have h1 : (1 + t - 2).choose (1 - 1) = 1 := by simp
        omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      intro hcf
      exact hcf {v} (SimpleGraph.isNClique_singleton.mpr rfl)
    · rcases eq_or_lt_of_le ht with rfl | ht2
      · -- `t = 1`: `1 ≤ Fintype.card V`, so any singleton is a `1`-clique in `G`.
        left
        have hpos : 0 < Fintype.card V := by
          have h1 : (s + 1 - 2).choose (s - 1) = 1 := by
            have : s + 1 - 2 = s - 1 := by omega
            rw [this, Nat.choose_self]
          omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
        intro hcf
        exact hcf {v} (SimpleGraph.isNClique_singleton.mpr rfl)
      · -- `s ≥ 2` and `t ≥ 2`: pick a vertex `v` and split `V \ {v}` into neighbors / non-neighbors.
        have hch_pos : 0 < (s + t - 2).choose (s - 1) :=
          Nat.choose_pos (by omega)
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hch_pos hcard)
        let N : Finset V := G.neighborFinset v
        let M : Finset V := (Finset.univ.erase v) \ N
        have hvN : v ∉ N := by simp [N]
        have hNM_disj : Disjoint N M := Finset.disjoint_sdiff
        have hNM_union : N ∪ M = Finset.univ.erase v := by
          ext u
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
            and_true, M, N, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro (h | ⟨hne, -⟩)
            · exact (G.ne_of_adj h).symm
            · exact hne
          · intro hne
            by_cases hadj : G.Adj v u
            · exact Or.inl hadj
            · exact Or.inr ⟨hne, hadj⟩
        have hNM_card : N.card + M.card = Fintype.card V - 1 := by
          rw [← Finset.card_union_of_disjoint hNM_disj, hNM_union,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        have hpascal : (s + t - 2).choose (s - 1) =
            (s + (t - 1) - 2).choose (s - 1) + ((s - 1) + t - 2).choose ((s - 1) - 1) := by
          have h1 : s + t - 2 = (s + t - 3) + 1 := by omega
          have h2 : s - 1 = (s - 2) + 1 := by omega
          have h3 : s + (t - 1) - 2 = s + t - 3 := by omega
          have h4 : (s - 1) + t - 2 = s + t - 3 := by omega
          have h5 : (s - 1) - 1 = s - 2 := by omega
          rw [h1, h3, h4, h5, h2, Nat.choose_succ_succ, add_comm]
        by_cases hN : (s + (t - 1) - 2).choose (s - 1) ≤ N.card
        · have hrec := ih (s + (t - 1)) (by omega) s (t - 1) (by omega) (by omega) rfl
            N (G.induce (N : Set V)) (by rw [Fintype.card_coe]; exact hN)
          rcases hrec with hcl | hind
          · left
            intro hcf
            apply hcl
            intro T hT
            have hvT : v ∉ T.map (Function.Embedding.subtype _) := by
              intro hm
              obtain ⟨⟨u, hu⟩, -, heq⟩ := Finset.mem_map.mp hm
              exact hvN (heq ▸ hu)
            let T' : Finset V := insert v (T.map (Function.Embedding.subtype _))
            have hT'_cl : G.IsNClique t T' := by
              refine ⟨?_, ?_⟩
              · intro x hx y hy hxy
                simp only [T', Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
                  Function.Embedding.coe_subtype, Subtype.exists] at hx hy
                rcases hx with rfl | ⟨x', hx', hxT, rfl⟩
                · rcases hy with rfl | ⟨y', hy', -, rfl⟩
                  · exact absurd rfl hxy
                  · exact (SimpleGraph.mem_neighborFinset G x y').mp hy'
                · rcases hy with rfl | ⟨y', hy', hyT, rfl⟩
                  · exact ((SimpleGraph.mem_neighborFinset G y x').mp hx').symm
                  · exact hT.1 hxT hyT (fun heq => hxy (congrArg Subtype.val heq))
              · simp only [T', Finset.card_insert_of_notMem hvT, Finset.card_map, hT.2]
                omega
            exact hcf T' hT'_cl
          · right
            intro hcf
            apply hind
            intro S hS
            let S' : Finset V := S.map (Function.Embedding.subtype _)
            have hS'_cl : Gᶜ.IsNClique s S' := by
              refine ⟨?_, by simp [S', hS.2]⟩
              intro x hx y hy hxy
              simp only [S', Finset.mem_coe, Finset.mem_map,
                Function.Embedding.coe_subtype, Subtype.exists] at hx hy
              obtain ⟨x', hx', hxS, rfl⟩ := hx
              obtain ⟨y', hy', hyS, rfl⟩ := hy
              have hadj := hS.1 hxS hyS (fun heq => hxy (congrArg Subtype.val heq))
              exact ⟨hxy, fun h => hadj.2 h⟩
            exact hcf S' hS'_cl
        · have hM : ((s - 1) + t - 2).choose ((s - 1) - 1) ≤ M.card := by omega
          have hrec := ih ((s - 1) + t) (by omega) (s - 1) t (by omega) (by omega) rfl
            M (G.induce (M : Set V)) (by rw [Fintype.card_coe]; exact hM)
          rcases hrec with hcl | hind
          · left
            intro hcf
            apply hcl
            intro T hT
            let T' : Finset V := T.map (Function.Embedding.subtype _)
            have hT'_cl : G.IsNClique t T' := by
              refine ⟨?_, by simp [T', hT.2]⟩
              intro x hx y hy hxy
              simp only [T', Finset.mem_coe, Finset.mem_map,
                Function.Embedding.coe_subtype, Subtype.exists] at hx hy
              obtain ⟨x', hx', hxT, rfl⟩ := hx
              obtain ⟨y', hy', hyT, rfl⟩ := hy
              exact hT.1 hxT hyT (fun heq => hxy (congrArg Subtype.val heq))
            exact hcf T' hT'_cl
          · right
            intro hcf
            apply hind
            intro S hS
            have hvM : v ∉ M := by simp [M]
            have hvS : v ∉ S.map (Function.Embedding.subtype _) := by
              intro hm
              obtain ⟨⟨u, hu⟩, -, heq⟩ := Finset.mem_map.mp hm
              exact hvM (heq ▸ hu)
            let S' : Finset V := insert v (S.map (Function.Embedding.subtype _))
            have hS'_cl : Gᶜ.IsNClique s S' := by
              refine ⟨?_, ?_⟩
              · intro x hx y hy hxy
                simp only [S', Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
                  Function.Embedding.coe_subtype, Subtype.exists] at hx hy
                rcases hx with rfl | ⟨x', hx', hxS, rfl⟩
                · rcases hy with rfl | ⟨y', hy', -, rfl⟩
                  · exact absurd rfl hxy
                  · have hnotN : y' ∉ N := (Finset.mem_sdiff.mp hy').2
                    exact ⟨hxy, fun h => hnotN ((SimpleGraph.mem_neighborFinset G x y').mpr h)⟩
                · rcases hy with rfl | ⟨y', hy', hyS, rfl⟩
                  · have hnotN : x' ∉ N := (Finset.mem_sdiff.mp hx').2
                    exact ⟨hxy, fun h => hnotN ((SimpleGraph.mem_neighborFinset G y x').mpr h.symm)⟩
                  · have hadj := hS.1 hxS hyS (fun heq => hxy (congrArg Subtype.val heq))
                    exact ⟨hxy, fun h => hadj.2 h⟩
              · simp only [S', Finset.card_insert_of_notMem hvS, Finset.card_map, hS.2]
                omega
            exact hcf S' hS'_cl

/-- A `(p, 1)`-locally dense graph has no independent set of size `p` (`Gᶜ.CliqueFree p`). -/
private lemma compl_cliqueFree_of_locallyDense_one {p n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : LocallyDense p 1 G) : Gᶜ.CliqueFree p := by
  intro s hs
  have hcard : 1 ≤ (G.induce (s : Set (Fin n))).edgeSet.ncard := hG s hs.2
  have hne : (G.induce (s : Set (Fin n))).edgeSet.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.ncard_empty] at hcard
    omega
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u.1 v.1 := he
    have hne_uv : u.1 ≠ v.1 := G.ne_of_adj hadj
    exact (hs.1 u.2 v.2 hne_uv).2 hadj

private lemma locallyDense_one_of_compl_cliqueFree {p n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : Gᶜ.CliqueFree p) : LocallyDense p 1 G := by
  intro s hs
  by_contra hlt
  push Not at hlt
  have h0 : (G.induce (s : Set (Fin n))).edgeSet.ncard = 0 := by omega
  have hemp : (G.induce (s : Set (Fin n))).edgeSet = ∅ :=
    (Set.ncard_eq_zero (s := (G.induce (s : Set (Fin n))).edgeSet) (Set.toFinite _)).mp h0
  apply hG s
  refine ⟨?_, hs⟩
  intro u hu v hv huv
  refine ⟨huv, fun hadj => ?_⟩
  have hmem : s((⟨u, hu⟩ : s), (⟨v, hv⟩ : s)) ∈ (G.induce (s : Set (Fin n))).edgeSet := hadj
  rw [hemp] at hmem
  exact hmem

private lemma H_ge_of_choose_le {p n m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hch : (p + m - 2).choose (p - 1) ≤ n) : m ≤ H p 1 n := by
  classical
  unfold H
  refine Nat.le_findGreatest hmn ?_
  intro G hG
  have hcf := compl_cliqueFree_of_locallyDense_one hG
  rcases erdos_szekeres_ramsey (p + m) p m hp hm rfl (Fin n) G (by simpa using hch) with h1 | h2
  · exact h1
  · exact absurd hcf h2

private lemma ramsey_lower_bound (p : ℕ) (hp : 3 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ c p 1 := by
  classical
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  let α : ℝ := 1 / ((p : ℝ) - 1)
  have hα_pos : 0 < α := by positivity
  -- First show `f n = log (H p 1 n) / log n` is eventually in `[0, 1]`, giving boundedness.
  have hf_bdd : ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.log (H p 1 n) / Real.log n ∧ Real.log (H p 1 n) / Real.log n ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hH_le : H p 1 n ≤ n := Nat.findGreatest_le n
    have hH_pos : 1 ≤ H p 1 n := by
      unfold H
      refine Nat.le_findGreatest (by omega) ?_
      intro G _ hcf
      exact hcf {⟨0, by omega⟩} (SimpleGraph.isNClique_singleton.mpr rfl)
    have hlogH_nn : 0 ≤ Real.log (H p 1 n : ℝ) := Real.log_nonneg (by exact_mod_cast hH_pos)
    have hlogH_le : Real.log (H p 1 n : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hH_pos) (by exact_mod_cast hH_le)
    exact ⟨div_nonneg hlogH_nn hlogn_pos.le, (div_le_one hlogn_pos).mpr hlogH_le⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => Real.log (H p 1 n) / Real.log n) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (hf_bdd.mono fun _ h => h.2)
  -- For any `ε > 0`, eventually `α - ε ≤ log (H p 1 n) / log n`.
  suffices hε_all : ∀ ε > (0 : ℝ), α - ε ≤ c p 1 by
    by_contra hlt
    push Not at hlt
    have := hε_all ((α - c p 1) / 2) (by linarith)
    linarith
  intro ε hε
  unfold c
  refine Filter.le_liminf_of_le hcobdd ?_
  have h_nα : ∀ᶠ n : ℕ in atTop, (2 * (p : ℝ) + 4) ≤ (n : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * p + 4)
  have h_log : ∀ᶠ n : ℕ in atTop, Real.log 2 / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (Real.log 2 / ε)
  filter_upwards [Filter.eventually_ge_atTop 2, h_nα, h_log] with n hn2 hnα hlog
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let m : ℕ := ⌊(n : ℝ) ^ α⌋₊ - p + 2
  have hfl_ge : 2 * (p : ℝ) + 3 ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor ((n : ℝ) ^ α)
    linarith
  have hm_pos : 1 ≤ m := by
    have hfl_nat : 2 * p + 3 ≤ ⌊(n : ℝ) ^ α⌋₊ := by exact_mod_cast hfl_ge
    omega
  have hm_real_ge : (n : ℝ) ^ α / 2 ≤ (m : ℝ) := by
    have hfl_nat : p ≤ ⌊(n : ℝ) ^ α⌋₊ := by
      have : (p : ℝ) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by linarith
      exact_mod_cast this
    have hfl_gt : (n : ℝ) ^ α - 1 < (⌊(n : ℝ) ^ α⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hmR : (m : ℝ) = (⌊(n : ℝ) ^ α⌋₊ : ℝ) - (p : ℝ) + 2 := by
      dsimp only [m]
      rw [Nat.cast_add, Nat.cast_sub hfl_nat]
      norm_num
    linarith
  have hpm_le : (p + m - 2 : ℕ) ≤ ⌊(n : ℝ) ^ α⌋₊ := by
    have hfl_nat : p ≤ ⌊(n : ℝ) ^ α⌋₊ := by
      have : (p : ℝ) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hch_le : (p + m - 2).choose (p - 1) ≤ n := by
    have h1 : (p + m - 2).choose (p - 1) ≤ (p + m - 2) ^ (p - 1) := by
      calc (p + m - 2).choose (p - 1)
          ≤ (p + m - 2).choose (p - 1) * (p - 1).factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
        _ = (p - 1).factorial * (p + m - 2).choose (p - 1) := mul_comm _ _
        _ = (p + m - 2).descFactorial (p - 1) :=
            (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (p + m - 2) ^ (p - 1) := Nat.descFactorial_le_pow _ _
    have h2 : ((p + m - 2 : ℕ) : ℝ) ^ (p - 1) ≤ (n : ℝ) := by
      have hbase : ((p + m - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ α :=
        (by exact_mod_cast hpm_le : ((p + m - 2 : ℕ) : ℝ) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      calc ((p + m - 2 : ℕ) : ℝ) ^ (p - 1)
          ≤ ((n : ℝ) ^ α) ^ (p - 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ = ((n : ℝ) ^ α) ^ ((p - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (n : ℝ) ^ (α * ((p - 1 : ℕ) : ℝ)) := (Real.rpow_mul hn_pos.le _ _).symm
        _ = (n : ℝ) ^ (1 : ℝ) := by
            congr 1
            have hp1 : 1 ≤ p := by omega
            rw [Nat.cast_sub hp1, Nat.cast_one]
            dsimp only [α]
            field_simp
        _ = (n : ℝ) := Real.rpow_one _
    have h2' : (p + m - 2) ^ (p - 1) ≤ n := by exact_mod_cast h2
    exact h1.trans h2'
  have hmn : m ≤ n := by
    have h1 : p + m - 2 ≤ (p + m - 2) ^ (p - 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ p + m - 2) (by omega : 1 ≤ p - 1)
    have h2 : (p + m - 2) ^ (p - 1) ≤ n := by
      have hbase : ((p + m - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ α :=
        (by exact_mod_cast hpm_le : ((p + m - 2 : ℕ) : ℝ) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hreal : ((p + m - 2 : ℕ) : ℝ) ^ (p - 1) ≤ (n : ℝ) := by
        calc ((p + m - 2 : ℕ) : ℝ) ^ (p - 1)
            ≤ ((n : ℝ) ^ α) ^ (p - 1) := pow_le_pow_left₀ (by positivity) hbase _
          _ = ((n : ℝ) ^ α) ^ ((p - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (n : ℝ) ^ (α * ((p - 1 : ℕ) : ℝ)) := (Real.rpow_mul hn_pos.le _ _).symm
          _ = (n : ℝ) ^ (1 : ℝ) := by
              congr 1
              have hp1 : 1 ≤ p := by omega
              rw [Nat.cast_sub hp1, Nat.cast_one]
              dsimp only [α]
              field_simp
          _ = (n : ℝ) := Real.rpow_one _
      exact_mod_cast hreal
    omega
  have hm_le_H : m ≤ H p 1 n := H_ge_of_choose_le (by omega) hm_pos hmn hch_le
  have hlogH_ge : α * Real.log (n : ℝ) - Real.log 2 ≤ Real.log (H p 1 n : ℝ) := by
    have hpos_half : 0 < (n : ℝ) ^ α / 2 := by positivity
    calc α * Real.log (n : ℝ) - Real.log 2
        = Real.log ((n : ℝ) ^ α) - Real.log 2 := by rw [Real.log_rpow hn_pos]
      _ = Real.log ((n : ℝ) ^ α / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log hpos_half hm_real_ge
      _ ≤ Real.log (H p 1 n : ℝ) := Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le_H)
  have hlog2_div : Real.log 2 / Real.log (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlogn_pos]
    have := (div_le_iff₀ hε).mp hlog
    linarith
  calc α - ε ≤ α - Real.log 2 / Real.log (n : ℝ) := by linarith
    _ = (α * Real.log (n : ℝ) - Real.log 2) / Real.log (n : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hlogn_pos.ne']
    _ ≤ Real.log (H p 1 n : ℝ) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hlogH_ge hlogn_pos.le

end HelpersLowerBound

section HelpersUpperBound

private def bernoulliWeight {α : Type*} (U : Finset α) (q : ℝ) (E : Finset α) : ℝ :=
  q ^ E.card * (1 - q) ^ (U.card - E.card)

private lemma bernoulliWeight_nonneg {α : Type*} (U : Finset α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (E : Finset α) :
    0 ≤ bernoulliWeight U q E := by
  unfold bernoulliWeight
  have : 0 ≤ 1 - q := by linarith
  positivity

private lemma sum_bernoulliWeight {α : Type*} [DecidableEq α] (U : Finset α) (q : ℝ) :
    ∑ E ∈ U.powerset, bernoulliWeight U q E = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ E ∈ s.powerset, bernoulliWeight (insert a s) q E =
          (1 - q) * ∑ E ∈ s.powerset, bernoulliWeight s q E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE => ?_
        have hle : E.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
        have hsub : (insert a s).card - E.card = (s.card - E.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        simp only [bernoulliWeight, hsub, pow_succ]
        ring
      have h2 : ∑ E ∈ s.powerset.image (insert a), bernoulliWeight (insert a s) q E =
          q * ∑ E ∈ s.powerset, bernoulliWeight s q E := by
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

/-- Product factorization of the Bernoulli weight over a split `U = F ⊔ (U \ F)`:
events depending only on `E ∩ F` are independent of events depending only on `E ∩ (U \ F)`. -/
private lemma bernoulli_indep {α : Type*} [DecidableEq α] {U F : Finset α} (hFU : F ⊆ U) (q : ℝ)
    (P Q : Finset α → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ E₁ E₂, E₁ ∩ F = E₂ ∩ F → (P E₁ ↔ P E₂))
    (hQ : ∀ E₁ E₂, E₁ ∩ (U \ F) = E₂ ∩ (U \ F) → (Q E₁ ↔ Q E₂)) :
    (∑ E ∈ U.powerset with P E ∧ Q E, bernoulliWeight U q E) =
      (∑ E ∈ U.powerset with P E, bernoulliWeight U q E) *
        (∑ E ∈ U.powerset with Q E, bernoulliWeight U q E) := by
  -- Bijection `U.powerset ≃ F.powerset × (U \ F).powerset` via `E ↦ (E ∩ F, E ∩ (U \ F))`.
  have hfactor : ∀ (R : Finset α → Prop) [DecidablePred R],
      (∑ E ∈ U.powerset with R E, bernoulliWeight U q E) =
        ∑ p ∈ F.powerset ×ˢ (U \ F).powerset,
          if R (p.1 ∪ p.2) then bernoulliWeight F q p.1 * bernoulliWeight (U \ F) q p.2 else 0 := by
    intro R _
    rw [Finset.sum_filter]
    refine Finset.sum_bij (fun E _ => (E ∩ F, E ∩ (U \ F))) ?_ ?_ ?_ ?_
    · intro E hE
      rw [Finset.mem_powerset] at hE
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      rw [Finset.mem_powerset] at hE₁ hE₂
      have h1 : E₁ ∩ F = E₂ ∩ F := congrArg Prod.fst heq
      have h2 : E₁ ∩ (U \ F) = E₂ ∩ (U \ F) := congrArg Prod.snd heq
      have hdecomp : ∀ E, E ⊆ U → E = (E ∩ F) ∪ (E ∩ (U \ F)) := by
        intro E hE
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hx
          by_cases hxf : x ∈ F
          · exact Or.inl ⟨hx, hxf⟩
          · exact Or.inr ⟨hx, hE hx, hxf⟩
        · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
      rw [hdecomp E₁ hE₁, hdecomp E₂ hE₂, h1, h2]
    · intro ⟨E₁, E₂⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      have hdisj : Disjoint E₁ E₂ :=
        Finset.disjoint_of_subset_left hp.1 (Finset.disjoint_of_subset_right hp.2 Finset.disjoint_sdiff)
      have hU : E₁ ∪ E₂ ⊆ U := Finset.union_subset (hp.1.trans hFU) (hp.2.trans Finset.sdiff_subset)
      refine ⟨E₁ ∪ E₂, Finset.mem_powerset.mpr hU, Prod.ext ?_ ?_⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxf⟩
          · exact hx1
          · exact absurd hxf (Finset.mem_sdiff.mp (hp.2 hx2)).2
        · intro hx1; exact ⟨Or.inl hx1, hp.1 hx1⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxs⟩
          · exact absurd (hp.1 hx1) (Finset.mem_sdiff.mp hxs).2
          · exact hx2
        · intro hx2; exact ⟨Or.inr hx2, hp.2 hx2⟩
    · intro E hE
      rw [Finset.mem_powerset] at hE
      have hdecomp : (E ∩ F) ∪ (E ∩ (U \ F)) = E := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
        · intro hx
          by_cases hxf : x ∈ F
          · exact Or.inl ⟨hx, hxf⟩
          · exact Or.inr ⟨hx, hE hx, hxf⟩
      rw [hdecomp]
      split_ifs
      · have hdisj : Disjoint (E ∩ F) (E ∩ (U \ F)) :=
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)
        have hcardE : E.card = (E ∩ F).card + (E ∩ (U \ F)).card := by
          have := Finset.card_union_of_disjoint hdisj
          rwa [hdecomp] at this
        have hcardU : U.card = F.card + (U \ F).card := by
          have := Finset.card_sdiff_of_subset hFU
          have hle := Finset.card_le_card hFU
          omega
        have hle1 : (E ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
        have hle2 : (E ∩ (U \ F)).card ≤ (U \ F).card := Finset.card_le_card Finset.inter_subset_right
        have hsub : U.card - E.card = (F.card - (E ∩ F).card) + ((U \ F).card - (E ∩ (U \ F)).card) := by
          omega
        simp only [bernoulliWeight]
        rw [hsub, hcardE, pow_add, pow_add]
        ring
      · rfl
  have hP_union : ∀ E₁ ∈ F.powerset, ∀ E₂ ∈ (U \ F).powerset, P (E₁ ∪ E₂) ↔ P E₁ := by
    intro E₁ hE₁ E₂ hE₂
    rw [Finset.mem_powerset] at hE₁ hE₂
    apply hP
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hxf⟩
      · exact ⟨hx1, hxf⟩
      · exact absurd hxf (Finset.mem_sdiff.mp (hE₂ hx2)).2
    · rintro ⟨hx1, hxf⟩; exact ⟨Or.inl hx1, hxf⟩
  have hQ_union : ∀ E₁ ∈ F.powerset, ∀ E₂ ∈ (U \ F).powerset, Q (E₁ ∪ E₂) ↔ Q E₂ := by
    intro E₁ hE₁ E₂ hE₂
    rw [Finset.mem_powerset] at hE₁ hE₂
    apply hQ
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hxs⟩
      · exact absurd (hE₁ hx1) (Finset.mem_sdiff.mp hxs).2
      · exact ⟨hx2, hxs⟩
    · rintro ⟨hx2, hxs⟩; exact ⟨Or.inr hx2, hxs⟩
  rw [hfactor (fun E => P E ∧ Q E), hfactor P, hfactor Q]
  have hsum_PQ :
      (∑ p ∈ F.powerset ×ˢ (U \ F).powerset,
        if P (p.1 ∪ p.2) ∧ Q (p.1 ∪ p.2)
        then bernoulliWeight F q p.1 * bernoulliWeight (U \ F) q p.2 else 0) =
      (∑ E₁ ∈ F.powerset, if P E₁ then bernoulliWeight F q E₁ else 0) *
        (∑ E₂ ∈ (U \ F).powerset, if Q E₂ then bernoulliWeight (U \ F) q E₂ else 0) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E₁ hE₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E₂ hE₂ => ?_
    have hp := hP_union E₁ hE₁ E₂ hE₂
    have hq := hQ_union E₁ hE₁ E₂ hE₂
    by_cases h1 : P E₁ <;> by_cases h2 : Q E₂ <;> simp [hp, hq, h1, h2]
  have hsum_P :
      (∑ p ∈ F.powerset ×ˢ (U \ F).powerset,
        if P (p.1 ∪ p.2) then bernoulliWeight F q p.1 * bernoulliWeight (U \ F) q p.2 else 0) =
      ∑ E₁ ∈ F.powerset, if P E₁ then bernoulliWeight F q E₁ else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun E₁ hE₁ => ?_
    have hcongr : (∑ E₂ ∈ (U \ F).powerset,
        if P (E₁ ∪ E₂) then bernoulliWeight F q E₁ * bernoulliWeight (U \ F) q E₂ else 0) =
        ∑ E₂ ∈ (U \ F).powerset,
          (if P E₁ then bernoulliWeight F q E₁ else 0) * bernoulliWeight (U \ F) q E₂ := by
      refine Finset.sum_congr rfl fun E₂ hE₂ => ?_
      have hp := hP_union E₁ hE₁ E₂ hE₂
      by_cases h1 : P E₁ <;> simp [hp, h1]
    rw [hcongr, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  have hsum_Q :
      (∑ p ∈ F.powerset ×ˢ (U \ F).powerset,
        if Q (p.1 ∪ p.2) then bernoulliWeight F q p.1 * bernoulliWeight (U \ F) q p.2 else 0) =
      ∑ E₂ ∈ (U \ F).powerset, if Q E₂ then bernoulliWeight (U \ F) q E₂ else 0 := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun E₂ hE₂ => ?_
    have hcongr : (∑ E₁ ∈ F.powerset,
        if Q (E₁ ∪ E₂) then bernoulliWeight F q E₁ * bernoulliWeight (U \ F) q E₂ else 0) =
        ∑ E₁ ∈ F.powerset,
          bernoulliWeight F q E₁ * (if Q E₂ then bernoulliWeight (U \ F) q E₂ else 0) := by
      refine Finset.sum_congr rfl fun E₁ hE₁ => ?_
      have hq := hQ_union E₁ hE₁ E₂ hE₂
      by_cases h2 : Q E₂ <;> simp [hq, h2]
    rw [hcongr, ← Finset.sum_mul, sum_bernoulliWeight, one_mul]
  rw [hsum_PQ, hsum_P, hsum_Q]

private lemma sum_bernoulliWeight_subset {α : Type*} [DecidableEq α]
    {U F : Finset α} (hFU : F ⊆ U) (q : ℝ) :
    ∑ E ∈ U.powerset with F ⊆ E, bernoulliWeight U q E = q ^ F.card := by
  have hbij : ∑ E ∈ U.powerset with F ⊆ E, bernoulliWeight U q E =
      ∑ E' ∈ (U \ F).powerset, bernoulliWeight U q (F ∪ E') := by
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
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hE' Finset.disjoint_sdiff)
    · intro E hE
      rw [Finset.mem_filter] at hE
      rw [Finset.union_sdiff_of_subset hE.2]
  rw [hbij]
  have hfac : ∀ E' ∈ (U \ F).powerset,
      bernoulliWeight U q (F ∪ E') = q ^ F.card * bernoulliWeight (U \ F) q E' := by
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
    {U F : Finset α} (hFU : F ⊆ U) (q : ℝ) :
    ∑ E ∈ U.powerset with Disjoint F E, bernoulliWeight U q E = (1 - q) ^ F.card := by
  have hfilt : U.powerset.filter (fun E => Disjoint F E) = (U \ F).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hEU, hdisj⟩; exact Finset.subset_sdiff.mpr ⟨hEU, hdisj.symm⟩
    · intro hE; have h := Finset.subset_sdiff.mp hE; exact ⟨h.1, h.2.symm⟩
  rw [hfilt]
  have hfac : ∀ E' ∈ (U \ F).powerset,
      bernoulliWeight U q E' = (1 - q) ^ F.card * bernoulliWeight (U \ F) q E' := by
    intro E' hE'
    rw [Finset.mem_powerset] at hE'
    have hcard_s : (U \ F).card = U.card - F.card := Finset.card_sdiff_of_subset hFU
    have hle1 : F.card ≤ U.card := Finset.card_le_card hFU
    have hle2 : E'.card ≤ (U \ F).card := Finset.card_le_card hE'
    have hsub : U.card - E'.card = F.card + ((U \ F).card - E'.card) := by omega
    simp only [bernoulliWeight, hsub, pow_add]
    ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

/-- Asymmetric Lovász Local Lemma on the finite Bernoulli space `(U.powerset, bernoulliWeight U q)`. -/
private lemma asymmetric_lll {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (U : Finset α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (supp : ι → Finset α) (hsupp : ∀ i, supp i ⊆ U)
    (Ev : ι → Finset α → Prop) [∀ i, DecidablePred (Ev i)]
    (hEv_local : ∀ i E₁ E₂, E₁ ∩ supp i = E₂ ∩ supp i → (Ev i E₁ ↔ Ev i E₂))
    (x : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hLLL : ∀ i : ι,
      (∑ E ∈ U.powerset with Ev i E, bernoulliWeight U q E) ≤
        x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)), (1 - x j)) :
    ∃ E ∈ U.powerset, ∀ i : ι, ¬ Ev i E := by
  let P_none : Finset ι → ℝ := fun S =>
    ∑ E ∈ U.powerset with (∀ j ∈ S, ¬ Ev j E), bernoulliWeight U q E
  let P_and : ι → Finset ι → ℝ := fun i S =>
    ∑ E ∈ U.powerset with (Ev i E ∧ ∀ j ∈ S, ¬ Ev j E), bernoulliWeight U q E
  have hsplit : ∀ (k : ι) (T : Finset ι),
      P_none (insert k T) = P_none T - P_and k T := by
    intro k T
    have hadd : P_none (insert k T) + P_and k T = P_none T := by
      dsimp only [P_none, P_and]
      rw [← Finset.sum_union]
      · congr 1
        ext E
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro (⟨hE, hall⟩ | ⟨hE, -, hall⟩)
          · exact ⟨hE, fun j hj => hall j (Or.inr hj)⟩
          · exact ⟨hE, hall⟩
        · rintro ⟨hE, hall⟩
          by_cases hk : Ev k E
          · exact Or.inr ⟨hE, hk, hall⟩
          · exact Or.inl ⟨hE, fun j hj => by rcases hj with rfl | hj'; exact hk; exact hall j hj'⟩
      · rw [Finset.disjoint_left]
        intro E h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact h1.2 k (Finset.mem_insert_self k T) h2.2.1
    linarith
  have hP_nonneg : ∀ S, 0 ≤ P_none S := fun S =>
    Finset.sum_nonneg fun E _ => bernoulliWeight_nonneg U hq0 hq1 E
  -- Main induction on `m = S.card`:
  have hind : ∀ m : ℕ, ∀ S : Finset ι, S.card = m →
      0 < P_none S ∧ ∀ i ∉ S, P_and i S ≤ x i * P_none S := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hScard
      -- First prove `0 < P_none S`.
      have hpos : 0 < P_none S := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨k, hkS⟩
        · have : P_none ∅ = 1 := by simp [P_none, sum_bernoulliWeight]
          linarith
        · let T := S.erase k
          have hTcard : T.card < m := by
            have := Finset.card_erase_lt_of_mem hkS
            dsimp only [T]
            omega
          have hkT : k ∉ T := Finset.notMem_erase k S
          have hS_eq : insert k T = S := Finset.insert_erase hkS
          have ⟨hTpos, hTbound⟩ := ih T.card hTcard T rfl
          have h1 : (1 - x k) * P_none T ≤ P_none S := by
            rw [← hS_eq, hsplit k T]
            linarith [hTbound k hkT]
          have h1mx : 0 < 1 - x k := by linarith [hx1 k]
          exact lt_of_lt_of_le (mul_pos h1mx hTpos) h1
      refine ⟨hpos, fun i hiS => ?_⟩
      let Γ : Finset ι := Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)
      let S₁ : Finset ι := S ∩ Γ
      let S₂ : Finset ι := S \ Γ
      have hS_union : S₁ ∪ S₂ = S := by
        ext j
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hj : j ∈ Γ <;> tauto
      have hS12_disj : Disjoint S₁ S₂ := Finset.disjoint_of_subset_left Finset.inter_subset_right
        Finset.disjoint_sdiff
      -- Step 1: `P_and i S ≤ P_and i S₂ = P(Ev i) * P_none S₂`.
      have hle_S2 : P_and i S ≤ P_and i S₂ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun E _ _ => bernoulliWeight_nonneg U hq0 hq1 E)
        intro E hE
        rw [Finset.mem_filter] at hE ⊢
        exact ⟨hE.1, hE.2.1, fun j hj => hE.2.2 j (Finset.sdiff_subset hj)⟩
      have hQ_local : ∀ E₁ E₂, E₁ ∩ (U \ supp i) = E₂ ∩ (U \ supp i) →
          ((∀ j ∈ S₂, ¬ Ev j E₁) ↔ (∀ j ∈ S₂, ¬ Ev j E₂)) := by
        intro E₁ E₂ heq
        have hsub : ∀ j ∈ S₂, supp j ⊆ U \ supp i := by
          intro j hj
          have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
          have hjG : j ∉ Γ := (Finset.mem_sdiff.mp hj).2
          have hne : j ≠ i := fun h => hiS (h ▸ hjS)
          have hdisj : Disjoint (supp i) (supp j) := by
            by_contra hnd
            exact hjG (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hnd⟩)
          exact Finset.subset_sdiff.mpr ⟨hsupp j, hdisj.symm⟩
        refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
        · have hj_eq : E₁ ∩ supp j = E₂ ∩ supp j := by
            calc E₁ ∩ supp j = (E₁ ∩ (U \ supp i)) ∩ supp j := by
                  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hsub j hj)]
              _ = (E₂ ∩ (U \ supp i)) ∩ supp j := by rw [heq]
              _ = E₂ ∩ supp j := by
                  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hsub j hj)]
          exact (hEv_local j E₁ E₂ hj_eq).not.mp (h j hj)
        · have hj_eq : E₁ ∩ supp j = E₂ ∩ supp j := by
            calc E₁ ∩ supp j = (E₁ ∩ (U \ supp i)) ∩ supp j := by
                  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hsub j hj)]
              _ = (E₂ ∩ (U \ supp i)) ∩ supp j := by rw [heq]
              _ = E₂ ∩ supp j := by
                  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hsub j hj)]
          exact (hEv_local j E₁ E₂ hj_eq).not.mpr (h j hj)
      have hindep : P_and i S₂ =
          (∑ E ∈ U.powerset with Ev i E, bernoulliWeight U q E) * P_none S₂ :=
        bernoulli_indep (hsupp i) q (Ev i) (fun E => ∀ j ∈ S₂, ¬ Ev j E) (hEv_local i) hQ_local
      -- Step 2: `(∏ j ∈ S₁, (1 - x j)) * P_none S₂ ≤ P_none S`.
      have hchain : ∀ A : Finset ι, A ⊆ S₁ →
          (∏ j ∈ A, (1 - x j)) * P_none S₂ ≤ P_none (A ∪ S₂) := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _; simp
        | @insert a A' haA' ihA =>
          intro hsub
          have haS1 : a ∈ S₁ := hsub (Finset.mem_insert_self a A')
          have hA'sub : A' ⊆ S₁ := (Finset.subset_insert a A').trans hsub
          have haS2 : a ∉ S₂ := Finset.disjoint_left.mp hS12_disj haS1
          have ha_not : a ∉ A' ∪ S₂ := by simp [haA', haS2]
          have hcard_lt : (A' ∪ S₂).card < m := by
            have hsubS : A' ∪ S₂ ⊆ S := by
              rw [← hS_union]
              exact Finset.union_subset_union_left hA'sub
            have hss : A' ∪ S₂ ⊂ S := by
              rw [Finset.ssubset_iff_of_subset hsubS]
              exact ⟨a, (Finset.mem_inter.mp haS1).1, ha_not⟩
            have := Finset.card_lt_card hss
            omega
          have hbound := (ih (A' ∪ S₂).card hcard_lt (A' ∪ S₂) rfl).2 a ha_not
          have hstep : (1 - x a) * P_none (A' ∪ S₂) ≤ P_none (insert a (A' ∪ S₂)) := by
            rw [hsplit a (A' ∪ S₂)]
            linarith
          have h1mx_nn : 0 ≤ 1 - x a := by linarith [hx1 a]
          rw [Finset.prod_insert haA', Finset.insert_union, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (ihA hA'sub) h1mx_nn).trans hstep
      have hprod_S2 : (∏ j ∈ S₁, (1 - x j)) * P_none S₂ ≤ P_none S := by
        have := hchain S₁ subset_rfl
        rwa [hS_union] at this
      -- Step 3: `∏ j ∈ Γ, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j)` since `S₁ ⊆ Γ` and `0 ≤ 1 - x j ≤ 1`.
      have hprod_mono : (∏ j ∈ Γ, (1 - x j)) ≤ ∏ j ∈ S₁, (1 - x j) := by
        have hsplitG : Γ = S₁ ∪ (Γ \ S₁) := (Finset.union_sdiff_of_subset Finset.inter_subset_right).symm
        rw [hsplitG, Finset.prod_union Finset.disjoint_sdiff]
        have hle1 : (∏ j ∈ Γ \ S₁, (1 - x j)) ≤ 1 := by
          have hgen : ∀ T : Finset ι, (∏ j ∈ T, (1 - x j)) ≤ 1 := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert a T' ha ihT =>
              rw [Finset.prod_insert ha]
              have h1 : 0 ≤ 1 - x a := by linarith [hx1 a]
              have h2 : 1 - x a ≤ 1 := by linarith [hx0 a]
              have h3 : 0 ≤ ∏ j ∈ T', (1 - x j) :=
                Finset.prod_nonneg fun j _ => by linarith [hx1 j]
              nlinarith
          exact hgen (Γ \ S₁)
        have hnn : 0 ≤ ∏ j ∈ S₁, (1 - x j) :=
          Finset.prod_nonneg fun j _ => by linarith [hx1 j]
        calc (∏ j ∈ S₁, (1 - x j)) * (∏ j ∈ Γ \ S₁, (1 - x j))
            ≤ (∏ j ∈ S₁, (1 - x j)) * 1 := mul_le_mul_of_nonneg_left hle1 hnn
          _ = ∏ j ∈ S₁, (1 - x j) := mul_one _
      calc P_and i S ≤ P_and i S₂ := hle_S2
        _ = (∑ E ∈ U.powerset with Ev i E, bernoulliWeight U q E) * P_none S₂ := hindep
        _ ≤ (x i * ∏ j ∈ Γ, (1 - x j)) * P_none S₂ :=
            mul_le_mul_of_nonneg_right (hLLL i) (hP_nonneg S₂)
        _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * P_none S₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_mono (hx0 i)) (hP_nonneg S₂)
        _ = x i * ((∏ j ∈ S₁, (1 - x j)) * P_none S₂) := mul_assoc _ _ _
        _ ≤ x i * P_none S := mul_le_mul_of_nonneg_left hprod_S2 (hx0 i)
  have hpos_all : 0 < P_none Finset.univ := (hind (Fintype.card ι) Finset.univ rfl).1
  have hne : (U.powerset.filter fun E => ∀ j ∈ (Finset.univ : Finset ι), ¬ Ev j E).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : P_none Finset.univ = 0 := by dsimp only [P_none]; rw [hemp, Finset.sum_empty]
    linarith
  obtain ⟨E, hE⟩ := hne
  rw [Finset.mem_filter] at hE
  exact ⟨E, hE.1, fun i => hE.2 i (Finset.mem_univ i)⟩

private def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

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
  have hdvd : 2 ∣ S.card * (S.card - 1) := (Nat.even_mul_pred_self S.card).two_dvd
  have hsq : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases S.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  omega

/-- Number of `p`-element subsets of `Fin n` sharing an edge (i.e., ≥ 2 vertices) with a fixed
`S : Finset (Fin n)` is at most `S.card ^ 2 * n ^ (p - 2)`. -/
private lemma card_powersetCard_inter_edge_le {n p : ℕ} (hp : 2 ≤ p) (S : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard p).filter
      fun A => ¬ Disjoint (pairEdges S) (pairEdges A)).card ≤ S.card ^ 2 * n ^ (p - 2) := by
  -- Every such `A` contains two distinct vertices `u, v ∈ S` plus `p - 2` other vertices of `Fin n`.
  -- Build a surjection from `(S ×ˢ S) ×ˢ (Fin (p - 2) → Fin n)` onto the filtered set.
  let Dom : Finset ((Fin n × Fin n) × (Fin (p - 2) → Fin n)) := (S ×ˢ S) ×ˢ Finset.univ
  let build : (Fin n × Fin n) × (Fin (p - 2) → Fin n) → Finset (Fin n) :=
    fun ⟨⟨u, v⟩, f⟩ => insert u (insert v (Finset.univ.image f))
  have hsub : ((Finset.univ : Finset (Fin n)).powersetCard p).filter
      (fun A => ¬ Disjoint (pairEdges S) (pairEdges A)) ⊆ Dom.image build := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rw [Finset.not_disjoint_iff] at hA
    obtain ⟨⟨-, hAcard⟩, e, heS, heA⟩ := hA
    obtain ⟨⟨u, v⟩, huvS, rfl⟩ := Finset.mem_image.mp heS
    obtain ⟨⟨u', v'⟩, huvA, heq⟩ := Finset.mem_image.mp heA
    rw [Finset.mem_offDiag] at huvS huvA
    have huA : u ∈ A := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huvA.1
      · exact huvA.2.1
    have hvA : v ∈ A := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huvA.2.1
      · exact huvA.1
    let R : Finset (Fin n) := (A.erase u).erase v
    have hv_er : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huvS.2.2.symm, hvA⟩
    have hRcard : R.card = p - 2 := by
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huA, hAcard]
      omega
    have hcard_eq : Fintype.card (Fin (p - 2)) = Fintype.card R := by
      rw [Fintype.card_fin, Fintype.card_coe, hRcard]
    let eR : Fin (p - 2) ≃ R := Fintype.equivOfCardEq hcard_eq
    let f : Fin (p - 2) → Fin n := fun i => (eR i).1
    refine Finset.mem_image.mpr ⟨⟨⟨u, v⟩, f⟩, Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨huvS.1, huvS.2.1⟩, Finset.mem_univ _⟩, ?_⟩
    dsimp only [build]
    have himg : Finset.univ.image f = R := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, rfl⟩; exact (eR i).2
      · intro hx; exact ⟨eR.symm ⟨x, hx⟩, by simp⟩
    rw [himg, Finset.insert_erase hv_er, Finset.insert_erase huA]
  calc (((Finset.univ : Finset (Fin n)).powersetCard p).filter
        fun A => ¬ Disjoint (pairEdges S) (pairEdges A)).card
      ≤ (Dom.image build).card := Finset.card_le_card hsub
    _ ≤ Dom.card := Finset.card_image_le
    _ = S.card ^ 2 * n ^ (p - 2) := by
        simp [Dom, sq]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hsum
    linarith
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) := by
      have : (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) - 1 = x * (1 - 2 * x ^ 2) := by ring
      have hxsq : 2 * x ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

/-- Single-`n` Spencer (1977) LLL step: under the asymptotic parameter bounds, there exists a
`(p, 1)`-locally dense `m`-clique-free graph on `Fin n`, forcing `H p 1 n ≤ m`. -/
private lemma spencer_exists_graph {p n m : ℕ} {q β : ℝ}
    (hp : 3 ≤ p) (_hn : max p 4 ≤ n) (hm_ge4 : 4 ≤ m) (hmn : m ≤ n)
    (hq_pos : 0 < q) (hq_le_quarter : q ≤ 1 / 4)
    (hlog : 4 ≤ Real.log (n : ℝ))
    (hdecay : q ^ (p.choose 2) * (n : ℝ) ^ (p - 2) = q * (n : ℝ) ^ (-β))
    (hinv_nβ : (n : ℝ) ^ (-β) ≤ 1 / (32 * (p : ℝ) ^ 2))
    (hqm : 8 * Real.log (n : ℝ) ≤ q * (m : ℝ)) :
    H p 1 n ≤ m := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hq_le1 : q ≤ 1 := by linarith only [hq_le_quarter]
  let U := allEdges n
  let A_idx := {A : Finset (Fin n) // A ∈ (Finset.univ : Finset (Fin n)).powersetCard p}
  let B_idx := {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard m}
  let ι := A_idx ⊕ B_idx
  let supp : ι → Finset (Sym2 (Fin n)) := fun i =>
    match i with
    | Sum.inl A => pairEdges A.1
    | Sum.inr B => pairEdges B.1
  have hsupp : ∀ i : ι, supp i ⊆ U := by
    rintro (A | B) <;> exact pairEdges_subset _
  let Ev : ι → Finset (Sym2 (Fin n)) → Prop := fun i E =>
    match i with
    | Sum.inl A => pairEdges A.1 ⊆ E
    | Sum.inr B => Disjoint (pairEdges B.1) E
  have hEv_local : ∀ i E₁ E₂, E₁ ∩ supp i = E₂ ∩ supp i → (Ev i E₁ ↔ Ev i E₂) := by
    rintro (A | B) E₁ E₂ heq
    · dsimp only [Ev, supp] at heq ⊢
      constructor
      · intro h e he
        have : e ∈ E₁ ∩ pairEdges A.1 := Finset.mem_inter.mpr ⟨h he, he⟩
        rw [heq] at this
        exact (Finset.mem_inter.mp this).1
      · intro h e he
        have : e ∈ E₂ ∩ pairEdges A.1 := Finset.mem_inter.mpr ⟨h he, he⟩
        rw [← heq] at this
        exact (Finset.mem_inter.mp this).1
    · dsimp only [Ev, supp] at heq ⊢
      constructor
      · intro h
        rw [Finset.disjoint_left] at h ⊢
        intro e heB heE₂
        have : e ∈ E₂ ∩ pairEdges B.1 := Finset.mem_inter.mpr ⟨heE₂, heB⟩
        rw [← heq] at this
        exact h heB (Finset.mem_inter.mp this).1
      · intro h
        rw [Finset.disjoint_left] at h ⊢
        intro e heB heE₁
        have : e ∈ E₁ ∩ pairEdges B.1 := Finset.mem_inter.mpr ⟨heE₁, heB⟩
        rw [heq] at this
        exact h heB (Finset.mem_inter.mp this).1
  let xA : ℝ := 2 * q ^ (p.choose 2)
  let xB : ℝ := 1 / (8 * (n : ℝ) ^ m)
  let x : ι → ℝ := fun i => match i with | Sum.inl _ => xA | Sum.inr _ => xB
  have hxA_pos : 0 < xA := by positivity
  have hxA_le_half : xA ≤ 1 / 2 := by
    have hpch_ge2 : 2 ≤ p.choose 2 := by
      have : 3 ≤ p.choose 2 := by
        have h3 : (3 : ℕ).choose 2 = 3 := by decide
        exact h3 ▸ Nat.choose_le_choose 2 hp
      omega
    have hq_pow : q ^ (p.choose 2) ≤ (1 / 4 : ℝ) ^ 2 := by
      calc q ^ (p.choose 2) ≤ (1 / 4 : ℝ) ^ (p.choose 2) :=
            pow_le_pow_left₀ hq_pos.le hq_le_quarter _
        _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hpch_ge2
    dsimp only [xA]
    linarith only [hq_pow]
  have hxB_pos : 0 < xB := by positivity
  have hxB_le_half : xB ≤ 1 / 2 := by
    dsimp only [xB]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ m := one_le_pow₀ hn1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  have hx0 : ∀ i, 0 ≤ x i := by rintro (A | B) <;> linarith only [hxA_pos, hxB_pos]
  have hx1 : ∀ i, x i < 1 := by rintro (A | B) <;> linarith only [hxA_le_half, hxB_le_half]
  have hBcard : Fintype.card B_idx ≤ n ^ m := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc n.choose m ≤ n.choose m * m.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      _ = m.factorial * n.choose m := mul_comm _ _
      _ = n.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose n m).symm
      _ ≤ n ^ m := Nat.descFactorial_le_pow n m
  have hLLL : ∀ i : ι,
      (∑ E ∈ U.powerset with Ev i E, bernoulliWeight U q E) ≤
        x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)), (1 - x j) := by
    intro i
    let Γi := Finset.univ.filter fun j : ι => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)
    let ΓA : Finset ι := Γi.filter fun j => j.isLeft
    let ΓB : Finset ι := Γi.filter fun j => !j.isLeft
    have hΓ_split : Γi = ΓA ∪ ΓB := by
      ext j
      simp only [ΓA, ΓB, Finset.mem_union, Finset.mem_filter]
      cases j <;> simp
    have hΓ_disj : Disjoint ΓA ΓB := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [ΓA, ΓB, Finset.mem_filter] at h1 h2
      cases j <;> simp_all
    have hprod_split : (∏ j ∈ Γi, (1 - x j)) =
        (1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card := by
      rw [hΓ_split, Finset.prod_union hΓ_disj]
      have hA : (∏ j ∈ ΓA, (1 - x j)) = (1 - xA) ^ ΓA.card := by
        calc (∏ j ∈ ΓA, (1 - x j)) = ∏ _j ∈ ΓA, (1 - xA) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have := (Finset.mem_filter.mp hj).2
              cases j <;> simp_all [x]
          _ = (1 - xA) ^ ΓA.card := by simp
      have hB : (∏ j ∈ ΓB, (1 - x j)) = (1 - xB) ^ ΓB.card := by
        calc (∏ j ∈ ΓB, (1 - x j)) = ∏ _j ∈ ΓB, (1 - xB) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have := (Finset.mem_filter.mp hj).2
              cases j <;> simp_all [x]
          _ = (1 - xB) ^ ΓB.card := by simp
      rw [hA, hB]
    have hΓB_le : ΓB.card ≤ n ^ m := by
      have hsub : ΓB ⊆ (Finset.univ : Finset B_idx).image Sum.inr := by
        intro j hj
        have := (Finset.mem_filter.mp hj).2
        cases j with
        | inl _ => simp at this
        | inr b => exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      calc ΓB.card ≤ ((Finset.univ : Finset B_idx).image Sum.inr).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset B_idx).card := Finset.card_image_le
        _ = Fintype.card B_idx := Finset.card_univ
        _ ≤ n ^ m := hBcard
    have hB_factor : Real.exp (-(1 / 4 : ℝ)) ≤ (1 - xB) ^ ΓB.card := by
      have h1 : Real.exp (-2 * xB) ≤ 1 - xB := exp_neg_two_mul_le_one_sub hxB_pos.le hxB_le_half
      have h2 : Real.exp (-(2 * xB * (ΓB.card : ℝ))) ≤ (1 - xB) ^ ΓB.card := by
        calc Real.exp (-(2 * xB * (ΓB.card : ℝ)))
            = Real.exp ((ΓB.card : ℝ) * (-2 * xB)) := by ring_nf
          _ = (Real.exp (-2 * xB)) ^ ΓB.card := Real.exp_nat_mul _ _
          _ ≤ (1 - xB) ^ ΓB.card := pow_le_pow_left₀ (by positivity) h1 _
      have h3 : 2 * xB * (ΓB.card : ℝ) ≤ 1 / 4 := by
        have hΓBR : (ΓB.card : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast hΓB_le
        dsimp only [xB]
        have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
        calc 2 * (1 / (8 * (n : ℝ) ^ m)) * (ΓB.card : ℝ)
            ≤ 2 * (1 / (8 * (n : ℝ) ^ m)) * (n : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left hΓBR (by positivity)
          _ = 1 / 4 := by field_simp; ring
      exact (Real.exp_le_exp.mpr (by linarith only [h3])).trans h2
    have hA_factor : Real.exp (-(2 * xA * (ΓA.card : ℝ))) ≤ (1 - xA) ^ ΓA.card := by
      have h1 : Real.exp (-2 * xA) ≤ 1 - xA := exp_neg_two_mul_le_one_sub hxA_pos.le hxA_le_half
      calc Real.exp (-(2 * xA * (ΓA.card : ℝ)))
          = Real.exp ((ΓA.card : ℝ) * (-2 * xA)) := by ring_nf
        _ = (Real.exp (-2 * xA)) ^ ΓA.card := Real.exp_nat_mul _ _
        _ ≤ (1 - xA) ^ ΓA.card := pow_le_pow_left₀ (by positivity) h1 _
    have hA_nn : 0 ≤ (1 - xA) ^ ΓA.card := pow_nonneg (by linarith only [hxA_le_half]) _
    have hΓA_le : ∀ S : Finset (Fin n), supp i = pairEdges S →
        ΓA.card ≤ S.card ^ 2 * n ^ (p - 2) := by
      intro S hS
      let f : ι → Finset (Fin n) := fun j => match j with | Sum.inl A => A.1 | Sum.inr _ => ∅
      have hinj : Set.InjOn f (ΓA : Set ι) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        cases j₁ with
        | inr _ => simp at h1
        | inl A₁ =>
          cases j₂ with
          | inr _ => simp at h2
          | inl A₂ => exact congrArg Sum.inl (Subtype.ext heq)
      have himg : ΓA.image f ⊆ ((Finset.univ : Finset (Fin n)).powersetCard p).filter
          fun A => ¬ Disjoint (pairEdges S) (pairEdges A) := by
        intro A hA
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA
        have hj1 := Finset.mem_filter.mp hj
        have hjG := Finset.mem_filter.mp hj1.1
        cases j with
        | inr _ => simp at hj1
        | inl A' =>
          refine Finset.mem_filter.mpr ⟨A'.2, ?_⟩
          rw [← hS]
          exact hjG.2.2
      calc ΓA.card = (ΓA.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard p).filter
              fun A => ¬ Disjoint (pairEdges S) (pairEdges A)).card := Finset.card_le_card himg
        _ ≤ S.card ^ 2 * n ^ (p - 2) := card_powersetCard_inter_edge_le (by omega) S
    cases i with
    | inl A =>
      have hprob : (∑ E ∈ U.powerset with Ev (Sum.inl A) E, bernoulliWeight U q E) =
          q ^ (p.choose 2) := by
        have hAcard : A.1.card = p := (Finset.mem_powersetCard.mp A.2).2
        convert sum_bernoulliWeight_subset (pairEdges_subset A.1) q using 1
        rw [pairEdges_card, hAcard]
      suffices hgoal : q ^ (p.choose 2) ≤ xA * ∏ j ∈ Γi, (1 - x j) by
        exact (le_of_eq (by convert hprob)).trans (by convert hgoal)
      rw [hprod_split]
      have hAcard : A.1.card = p := (Finset.mem_powersetCard.mp A.2).2
      have hΓA_A : ΓA.card ≤ p ^ 2 * n ^ (p - 2) := by
        simpa [hAcard] using hΓA_le A.1 rfl
      have h2xA : 2 * xA * (ΓA.card : ℝ) ≤ 1 / 4 := by
        have hΓAR : (ΓA.card : ℝ) ≤ (p : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) := by exact_mod_cast hΓA_A
        calc 2 * xA * (ΓA.card : ℝ)
            ≤ 2 * xA * ((p : ℝ) ^ 2 * (n : ℝ) ^ (p - 2)) :=
              mul_le_mul_of_nonneg_left hΓAR (by positivity)
          _ = 4 * (p : ℝ) ^ 2 * (q ^ (p.choose 2) * (n : ℝ) ^ (p - 2)) := by dsimp only [xA]; ring
          _ = 4 * (p : ℝ) ^ 2 * (q * (n : ℝ) ^ (-β)) := by rw [hdecay]
          _ ≤ 4 * (p : ℝ) ^ 2 * (1 * (1 / (32 * (p : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hq_le1 hinv_nβ (by positivity) (by norm_num)) (by positivity)
          _ = 1 / 8 := by
              have hp_ne : (p : ℝ) ≠ 0 := by positivity
              field_simp; ring
          _ ≤ 1 / 4 := by norm_num
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
      have hprod_ge : (1 / 2 : ℝ) ≤ (1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card := by
        calc (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := hexp_half
          _ = Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) := by
              rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp (-(2 * xA * (ΓA.card : ℝ))) * Real.exp (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [h2xA])) (by positivity)
          _ ≤ (1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card :=
              mul_le_mul hA_factor hB_factor (by positivity) hA_nn
      dsimp only [xA]
      nlinarith only [hprod_ge, pow_pos hq_pos (p.choose 2)]
    | inr B =>
      have hprob : (∑ E ∈ U.powerset with Ev (Sum.inr B) E, bernoulliWeight U q E) =
          (1 - q) ^ (m.choose 2) := by
        have hBcard_eq : B.1.card = m := (Finset.mem_powersetCard.mp B.2).2
        convert sum_bernoulliWeight_disjoint (pairEdges_subset B.1) q using 1
        rw [pairEdges_card, hBcard_eq]
      suffices hgoal : (1 - q) ^ (m.choose 2) ≤ xB * ∏ j ∈ Γi, (1 - x j) by
        exact (le_of_eq (by convert hprob)).trans (by convert hgoal)
      rw [hprod_split]
      have hBcard_eq : B.1.card = m := (Finset.mem_powersetCard.mp B.2).2
      have hΓA_B : ΓA.card ≤ m ^ 2 * n ^ (p - 2) := by
        simpa [hBcard_eq] using hΓA_le B.1 rfl
      have h2xA_B : 2 * xA * (ΓA.card : ℝ) ≤ (1 / 8 : ℝ) * q * (m : ℝ) ^ 2 := by
        have hΓAR : (ΓA.card : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) := by exact_mod_cast hΓA_B
        have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
          nlinarith only [this]
        calc 2 * xA * (ΓA.card : ℝ)
            ≤ 2 * xA * ((m : ℝ) ^ 2 * (n : ℝ) ^ (p - 2)) :=
              mul_le_mul_of_nonneg_left hΓAR (by positivity)
          _ = 4 * (m : ℝ) ^ 2 * (q ^ (p.choose 2) * (n : ℝ) ^ (p - 2)) := by dsimp only [xA]; ring
          _ = 4 * (m : ℝ) ^ 2 * (q * (n : ℝ) ^ (-β)) := by rw [hdecay]
          _ ≤ 4 * (m : ℝ) ^ 2 * (q * (1 / (32 * (p : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv_nβ hq_pos.le) (by positivity)
          _ ≤ 4 * (m : ℝ) ^ 2 * (q * (1 / 32)) := by
              have hinv : (1 : ℝ) / (32 * (p : ℝ) ^ 2) ≤ 1 / 32 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith only [hp1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv hq_pos.le) (by positivity)
          _ = (1 / 8 : ℝ) * q * (m : ℝ) ^ 2 := by ring
      have hlhs : (1 - q) ^ (m.choose 2) ≤ Real.exp (-((3 / 8 : ℝ) * q * (m : ℝ) ^ 2)) := by
        have h1mq : 1 - q ≤ Real.exp (-q) := by linarith only [Real.add_one_le_exp (-q)]
        have hmch : (3 / 8 : ℝ) * (m : ℝ) ^ 2 ≤ (m.choose 2 : ℝ) := by
          have h2 : 2 * m.choose 2 = m * (m - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
          have hm1 : 1 ≤ m := by omega
          have h2R : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
            have := congrArg (fun k : ℕ => (k : ℝ)) h2
            push_cast [Nat.cast_sub hm1] at this
            exact this
          have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
          nlinarith only [h2R, hm4]
        calc (1 - q) ^ (m.choose 2) ≤ (Real.exp (-q)) ^ (m.choose 2) :=
              pow_le_pow_left₀ (by linarith only [hq_le1]) h1mq _
          _ = Real.exp ((m.choose 2 : ℝ) * (-q)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-((3 / 8 : ℝ) * q * (m : ℝ) ^ 2)) := by
              refine Real.exp_le_exp.mpr ?_
              nlinarith only [hmch, hq_pos]
      have hxB_exp : xB = Real.exp (-(Real.log 8 + (m : ℝ) * Real.log (n : ℝ))) := by
        have hnm : (n : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
        dsimp only [xB]
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8), ← hnm, one_div]
      have hlog8 : Real.log 8 ≤ 3 := by
        have : (8 : ℝ) ≤ Real.exp 3 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            linarith only [Real.add_one_le_exp (1 : ℝ)]
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      have hexp_cmp :
          -(Real.log 8 + (m : ℝ) * Real.log (n : ℝ)) +
            (-((1 / 8 : ℝ) * q * (m : ℝ) ^ 2)) + (-(1 / 4 : ℝ)) ≥
            -((3 / 8 : ℝ) * q * (m : ℝ) ^ 2) := by
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
        have h1 : (1 / 4 : ℝ) * q * (m : ℝ) ^ 2 ≥ 2 * (m : ℝ) * Real.log (n : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hqm (show (0 : ℝ) ≤ (m : ℝ) by positivity)
          linarith only [hmul]
        nlinarith only [h1, hm4, hlog, hlog8]
      calc (1 - q) ^ (m.choose 2)
          ≤ Real.exp (-((3 / 8 : ℝ) * q * (m : ℝ) ^ 2)) := hlhs
        _ ≤ Real.exp (-(Real.log 8 + (m : ℝ) * Real.log (n : ℝ)) +
              (-((1 / 8 : ℝ) * q * (m : ℝ) ^ 2)) + (-(1 / 4 : ℝ))) :=
            Real.exp_le_exp.mpr hexp_cmp
        _ = xB * Real.exp (-((1 / 8 : ℝ) * q * (m : ℝ) ^ 2)) * Real.exp (-(1 / 4 : ℝ)) := by
            rw [hxB_exp, ← Real.exp_add, ← Real.exp_add]
        _ ≤ xB * (Real.exp (-(2 * xA * (ΓA.card : ℝ))) * Real.exp (-(1 / 4 : ℝ))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [h2xA_B])) (by positivity))
              hxB_pos.le
        _ ≤ xB * ((1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA_factor hB_factor (by positivity) hA_nn) hxB_pos.le
  obtain ⟨E₀, -, havoid⟩ := asymmetric_lll U hq_pos.le hq_le1 supp hsupp Ev hEv_local x hx0 hx1 hLLL
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ s(u, v) ∉ E₀
      symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hG_ld : LocallyDense p 1 G := by
    apply locallyDense_one_of_compl_cliqueFree
    intro A hA
    have hAmem : A ∈ (Finset.univ : Finset (Fin n)).powersetCard p :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA.2⟩
    apply havoid (Sum.inl ⟨A, hAmem⟩)
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_offDiag] at huv
    have hcomp := hA.1 huv.1 huv.2.1 huv.2.2
    by_contra hnot
    exact hcomp.2 ⟨huv.2.2, hnot⟩
  have hG_cf : G.CliqueFree m := by
    intro B hB
    have hBmem : B ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB.2⟩
    apply havoid (Sum.inr ⟨B, hBmem⟩)
    dsimp only [Ev]
    rw [Finset.disjoint_left]
    intro e heB heE₀
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp heB
    rw [Finset.mem_offDiag] at huv
    exact (hB.1 huv.1 huv.2.1 huv.2.2).2 heE₀
  by_contra hgt
  push Not at hgt
  have hspec : ∀ G' : SimpleGraph (Fin n), LocallyDense p 1 G' → ¬ G'.CliqueFree (H p 1 n) := by
    unfold H
    exact @Nat.findGreatest_spec 1
      (fun k => ∀ G' : SimpleGraph (Fin n), LocallyDense p 1 G' → ¬ G'.CliqueFree k)
      _ n (by omega)
      (fun G' _ hcf => hcf {⟨0, by omega⟩} (SimpleGraph.isNClique_singleton.mpr rfl))
  exact hspec G hG_ld (hG_cf.mono hgt.le)

/-- Spencer (1977) off-diagonal Ramsey lower bound via asymmetric Lovász Local Lemma:
for `p ≥ 3` and `ε > 0`, eventually `H p 1 n ≤ n ^ (2 / (p + 1) + ε)`. -/
private lemma ramsey_upper_bound (p : ℕ) (hp : 3 ≤ p) :
    c p 1 ≤ 2 / ((p : ℝ) + 1) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => Real.log (H p 1 n) / Real.log n) := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hH_pos : 1 ≤ H p 1 n := by
      unfold H
      refine Nat.le_findGreatest (by omega) ?_
      intro G _ hcf
      exact hcf {⟨0, by omega⟩} (SimpleGraph.isNClique_singleton.mpr rfl)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hH_pos)) hlogn_pos.le
  suffices hε_all : ∀ ε > (0 : ℝ), c p 1 ≤ 2 / ((p : ℝ) + 1) + ε by
    by_contra hgt
    push Not at hgt
    have := hε_all ((c p 1 - 2 / ((p : ℝ) + 1)) / 2) (by linarith)
    linarith
  intro ε hε
  unfold c
  refine Filter.liminf_le_of_le hbdd_ge ?_
  let δ : ℝ := min (ε / 2) (1 / (2 * ((p : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le_half_eps : δ ≤ ε / 2 := min_le_left _ _
  let α : ℝ := 2 / ((p : ℝ) + 1) + δ
  have hα_pos : 0 < α := by positivity
  have hp_choose_id : (p.choose 2 : ℝ) = ((p : ℝ) + 1) * ((p : ℝ) - 2) / 2 + 1 := by
    have h2 : 2 * p.choose 2 = p * (p - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
    have hp1 : 1 ≤ p := by omega
    have h2R : 2 * (p.choose 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) h2
      push_cast [Nat.cast_sub hp1] at this
      exact this
    linarith
  let β : ℝ := δ * ((p : ℝ) + 1) * ((p : ℝ) - 2) / 2
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hβ_pos : 0 < β := by positivity
  have h_nβ : ∀ᶠ n : ℕ in atTop, (32 : ℝ) * (p : ℝ) ^ 2 ≤ (n : ℝ) ^ β :=
    ((tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (32 * p ^ 2)
  have h_nα_big : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have h_log_big : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have h_log_eps : ∀ᶠ n : ℕ in atTop, 16 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have hlo := (isLittleO_log_rpow_atTop (show 0 < ε / 2 by linarith)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have hbound := hlo.bound (show (0 : ℝ) < 1 / 16 by norm_num)
    filter_upwards [hbound, Filter.eventually_ge_atTop 2] with n hn hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (ε / 2) := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      abs_of_nonneg hrpow_nn] at hn
    linarith
  intro b hb
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.log (H p 1 n) / Real.log n ≤ 2 / ((p : ℝ) + 1) + ε := by
    filter_upwards [Filter.eventually_ge_atTop (max p 4), h_nβ, h_nα_big, h_log_big, h_log_eps] with
      n hn hnβ hnα hlog hlogeps
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    let q : ℝ := (n : ℝ) ^ (-α)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hn_pos _
    have hq_le_quarter : q ≤ 1 / 4 := by
      dsimp only [q]
      rw [Real.rpow_neg hn_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
      linarith only [hnα]
    let m : ℕ := ⌈8 * (n : ℝ) ^ α * Real.log (n : ℝ)⌉₊
    have hm_ge_real : 8 * (n : ℝ) ^ α * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le_real : (m : ℝ) ≤ 8 * (n : ℝ) ^ α * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hm_ge4 : 4 ≤ m := by
      have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith only [hnα, hlog, hm_ge_real]
      exact_mod_cast this
    have hdecay : q ^ (p.choose 2) * (n : ℝ) ^ (p - 2) = q * (n : ℝ) ^ (-β) := by
      have hq_pow : q ^ (p.choose 2) = (n : ℝ) ^ (-α * (p.choose 2 : ℝ)) := by
        dsimp only [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have hnp2 : (n : ℝ) ^ (p - 2) = (n : ℝ) ^ ((p : ℝ) - 2) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
      rw [hq_pow, hnp2, ← Real.rpow_add hn_pos]
      dsimp only [q]
      rw [← Real.rpow_add hn_pos]
      congr 1
      rw [hp_choose_id]
      dsimp only [α, β]
      field_simp
      ring
    have hinv_nβ : (n : ℝ) ^ (-β) ≤ 1 / (32 * (p : ℝ) ^ 2) := by
      rw [Real.rpow_neg hn_pos.le, one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by positivity)]
      exact hnβ
    have hqm : 8 * Real.log (n : ℝ) ≤ q * (m : ℝ) := by
      have hcancel : q * (n : ℝ) ^ α = 1 := by
        dsimp only [q]
        rw [Real.rpow_neg hn_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne']
      calc 8 * Real.log (n : ℝ) = (q * (n : ℝ) ^ α) * (8 * Real.log (n : ℝ)) := by rw [hcancel, one_mul]
        _ = q * (8 * (n : ℝ) ^ α * Real.log (n : ℝ)) := by ring
        _ ≤ q * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge_real hq_pos.le
    have hH_le_m : H p 1 n ≤ m := by
      by_cases hmn : n < m
      · exact (Nat.findGreatest_le n).trans hmn.le
      · push Not at hmn
        exact spencer_exists_graph hp hn hm_ge4 hmn hq_pos hq_le_quarter hlog hdecay hinv_nβ hqm
    have hm_ub : (m : ℝ) ≤ (n : ℝ) ^ (2 / ((p : ℝ) + 1) + ε) := by
      have h1 : (1 : ℝ) ≤ 8 * (n : ℝ) ^ α * Real.log (n : ℝ) := by nlinarith only [hnα, hlog]
      calc (m : ℝ) ≤ 16 * (n : ℝ) ^ α * Real.log (n : ℝ) := by linarith only [hm_le_real, h1]
        _ = (n : ℝ) ^ α * (16 * Real.log (n : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left hlogeps (by positivity)
        _ = (n : ℝ) ^ (α + ε / 2) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (2 / ((p : ℝ) + 1) + ε) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [α]; linarith only [hδ_le_half_eps])
    have hH_pos : (1 : ℝ) ≤ (H p 1 n : ℝ) := by
      have h1 : 1 ≤ H p 1 n := by
        unfold H
        refine Nat.le_findGreatest (by omega) ?_
        intro G _ hcf
        exact hcf {⟨0, by omega⟩} (SimpleGraph.isNClique_singleton.mpr rfl)
      exact_mod_cast h1
    have hlogH_le : Real.log (H p 1 n : ℝ) ≤ (2 / ((p : ℝ) + 1) + ε) * Real.log (n : ℝ) := by
      calc Real.log (H p 1 n : ℝ) ≤ Real.log (m : ℝ) :=
            Real.log_le_log (by linarith only [hH_pos]) (by exact_mod_cast hH_le_m)
        _ ≤ Real.log ((n : ℝ) ^ (2 / ((p : ℝ) + 1) + ε)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_ub
        _ = (2 / ((p : ℝ) + 1) + ε) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
    exact (div_le_iff₀ hlogn_pos).mpr hlogH_le
  obtain ⟨n, hbn, hnle⟩ := (hb.and hev).exists
  exact hbn.trans hnle

end HelpersUpperBound

/--
The case $q = 1$ is the classical Ramsey problem, giving the bounds
$\tfrac{1}{p-1} \leq c(p, 1) \leq \tfrac{2}{p+1}$ for $p \geq 3$. (For $p = 2$ the condition
forces $G$ to be complete, so $c(2, 1) = 1$ and the upper bound fails.)
-/
theorem erdos_667.variants.ramsey_bounds (p : ℕ) (hp : 3 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ c p 1 ∧ c p 1 ≤ 2 / ((p : ℝ) + 1) :=
  ⟨ramsey_lower_bound p hp, ramsey_upper_bound p hp⟩

end Erdos667

#print axioms Erdos667.erdos_667.variants.ramsey_bounds
