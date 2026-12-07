import OAI.Combinatorics.CliqueFree.Main

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos920.erdos_920.variants.upper_bound`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/920.lean` &
`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`):
  - `Erdos920.f`
  - `Erdos920.erdos_920.variants.upper_bound` (`@[category research solved, AMS 5]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/CliqueFree/Main.lean`):
  - `OAI.CliqueFreeLog.logarithmic_independence_bound`

Proof architecture:
1. Universal weighted-AM-GM Lyapunov greedy coloring (`chromaticNumber_le_of_hereditary_indep`):
   for any `p ∈ (0, 1)`, if every induced subgraph of `G` on `m ≥ 2` vertices has
   `indepNum ≥ γ * m^(1-p) * (log m)^p`, then `G.chromaticNumber ≤ C * (n / log n)^p`.
2. Induction on `k ≥ 3` proving the stronger bound
   `∀ k ≥ 3, ∃ C > 0, ∀ n ≥ 2, ∀ G : SimpleGraph (Fin n), G.CliqueFree k → (G.chromaticNumber.toNat : ℝ) ≤ C * (n / log n)^(1 - 1/(k-1))`:
   - Base `k = 3`: combines `logarithmic_independence_bound 4`, neighborhood independence
     (`averageDegree G ≤ G.indepNum`), and the sparse bound (`averageDegree G < 2 → m / 8 ≤ indepNum`).
   - Step `k → k + 1`: every vertex neighborhood is `K_k`-free, so IH + color-class pigeonhole
     yields `indepNum ≥ (1 / C_k) * d^(1/(k-1)) * (log d)^((k-2)/(k-1))`; balancing this with
     `logarithmic_independence_bound (k + 1)` via geometric weights `((k-1)/k, 1/k)` cancels `d`
     completely to give `indepNum ≥ γ_{k+1} * m^(1/k) * (log m)^((k-1)/k)`.
3. Taking `sSup` over all `K_k`-free graphs on `Fin n` and noting `1 ≤ log (log n)` for `n ≥ 21`
   immediately yields Graver–Yackel's bound `f k n ≪ (n * log (log n) / log n)^(1 - 1/(k-1))`.
-/

namespace LeanHarvest.Erdos920UpperBoundBridge

open Real Filter Finset
open scoped Classical

/-- Verbatim notation from `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`. -/
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- Verbatim target definition from `FormalConjectures/ErdosProblems/920.lean`. -/
noncomputable def f (k n : ℕ) : ℕ :=
  sSup {(G.chromaticNumber) | (G : SimpleGraph (Fin n)) (_ : G.CliqueFree k)}

/-! ### Part 1: Elementary graph helpers -/

private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hG : G.CliqueFree r) (S : Set V) : (G.induce S).CliqueFree r := by
  intro s hs
  exact hG (s.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h)))

private lemma cliqueFree_neighborSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.CliqueFree (k + 1)) (v : V) : (G.induce (G.neighborSet v)).CliqueFree k := by
  intro s hs
  let t : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_notMem : v ∉ t := by
    simp only [t, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro a _ hav
    have h : G.Adj v a.1 := a.2
    rw [hav] at h
    exact G.loopless.irrefl v h
  refine hG (insert v t) ⟨?_, by rw [Finset.card_insert_of_notMem hv_notMem]; simp [t, hs.card_eq]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, t, Finset.mem_map,
    Function.Embedding.coeFn_mk] at hx hy
  rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
  · exact False.elim (hxy rfl)
  · exact b.2
  · exact a.2.symm
  · exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h))

private lemma colorable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (Fintype.card V) :=
  ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V)
    (fun h heq => G.ne_of_adj h ((Fintype.equivFin V).injective heq))⟩

private lemma chromaticNumber_toNat_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ Fintype.card V :=
  ENat.toNat_le_of_le_natCast (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_card G))

private lemma colorable_chromaticNumber_toNat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable G.chromaticNumber.toNat := by
  have hle : G.chromaticNumber ≤ (Fintype.card V : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_card G)
  have hne : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  rw [ENat.natCast_toNat hne]

private lemma card_le_mul_indepNum_of_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hcol : G.Colorable q) :
    Fintype.card V ≤ q * G.indepNum := by
  obtain ⟨col⟩ := hcol
  have hcover : (Finset.univ : Finset V) ⊆
      (Finset.univ : Finset (Fin q)).biUnion (fun c => Finset.univ.filter fun v => col v = c) := by
    intro v _
    exact Finset.mem_biUnion.mpr ⟨col v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ ((Finset.univ : Finset (Fin q)).biUnion
          (fun c => Finset.univ.filter fun v => col v = c)).card := Finset.card_le_card hcover
    _ ≤ ∑ c : Fin q, (Finset.univ.filter fun v => col v = c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin q, G.indepNum := by
        apply Finset.sum_le_sum
        intro c _
        have hind : G.IsIndepSet ((Finset.univ.filter fun v => col v = c : Finset V) : Set V) := by
          intro x hx y hy _ hadj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact col.valid hadj (hx.trans hy.symm)
        exact hind.card_le_indepNum
    _ = q * G.indepNum := by simp

private lemma indepNum_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum := by
  obtain ⟨s, hs⟩ := (G.induce S).exists_isNIndepSet_indepNum
  let t : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht_indep : G.IsIndepSet (t : Set V) := by
    intro x hx y hy hxy hadj
    simp only [t, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
  have ht_card : t.card = (G.induce S).indepNum := by simp [t, hs.card_eq]
  rw [← ht_card]
  exact ht_indep.card_le_indepNum

private lemma chromaticNumber_map_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.map e.toEmbedding).chromaticNumber = G.chromaticNumber := by
  apply le_antisymm
  · exact SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Iso.map e G).symm.toHom
  · exact SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Iso.map e G).toHom

private lemma cliqueFree_map_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) {r : ℕ}
    (hG : G.CliqueFree r) : (G.map e.toEmbedding).CliqueFree r := by
  intro s hs
  exact hG (s.map e.symm.toEmbedding) (by
    refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (congrArg e.symm h)
    have hadj := hs.1 ha hb hab
    simp only [Equiv.coe_toEmbedding] at hadj
    obtain ⟨_, u, v, huv, hu, hv⟩ := hadj
    rw [← hu, ← hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact huv)

private lemma colorable_induce_of_indep_erase {n c : ℕ} (G : SimpleGraph (Fin n))
    (S I : Finset (Fin n)) (hI_indep : G.IsIndepSet (I : Set (Fin n)))
    (hcol : (G.induce ((S \ I : Finset (Fin n)) : Set (Fin n))).Colorable c) :
    (G.induce (S : Set (Fin n))).Colorable (c + 1) := by
  obtain ⟨col⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v.1 ∈ I then Fin.last c
      else (col ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).castSucc) ?_⟩
  intro u v huv
  split_ifs with hu hv hv
  · exact False.elim (hI_indep hu hv (fun h => G.ne_of_adj huv h) huv)
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · intro heq
    exact col.valid
      (show (G.induce ((S \ I : Finset (Fin n)) : Set (Fin n))).Adj
        ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ from huv)
      (Fin.castSucc_injective c heq)

private lemma sparse_indepNum_ge {V : Type} [Fintype V] (G : SimpleGraph V)
    (hd : OAI.CliqueFreeLog.averageDegree G < 2) :
    (1 / 8 : ℝ) * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · rw [hn]; simp
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hsum_eq : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have havg_eq : OAI.CliqueFreeLog.averageDegree G =
      (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
    unfold OAI.CliqueFreeLog.averageDegree
    rw [hsum_eq]
  rw [havg_eq] at hd
  have hsum_lt : (∑ v : V, (G.degree v : ℝ)) < 2 * (Fintype.card V : ℝ) :=
    (div_lt_iff₀ hn_pos).mp hd
  have hsum_nat : (∑ v : V, G.degree v) < 2 * Fintype.card V := by exact_mod_cast hsum_lt
  let S : Finset V := Finset.univ.filter fun v => G.degree v ≤ 3
  have hSc : 4 * Sᶜ.card ≤ ∑ v ∈ Sᶜ, G.degree v := by
    calc 4 * Sᶜ.card = ∑ _v ∈ Sᶜ, 4 := by simp [mul_comm]
      _ ≤ ∑ v ∈ Sᶜ, G.degree v := by
        apply Finset.sum_le_sum
        intro v hv
        simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
        omega
  have hSc_le : ∑ v ∈ Sᶜ, G.degree v ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hSc_lt : 4 * Sᶜ.card < 2 * Fintype.card V := lt_of_le_of_lt (hSc.trans hSc_le) hsum_nat
  have hcard_add : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hS_big : Fintype.card V < 2 * S.card := by omega
  let C : Finset (Finset V) := S.powerset.filter fun I => G.IsIndepSet (I : Set V)
  have hC_ne : C.Nonempty := ⟨∅, by simp [C, SimpleGraph.IsIndepSet]⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image C Finset.card hC_ne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hI_mem
  obtain ⟨hI_sub, hI_indep⟩ := hI_mem
  have hcover : S ⊆ I.biUnion (fun v => insert v (G.neighborFinset v)) := by
    intro u hu
    by_cases huI : u ∈ I
    · exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_insert_self u _⟩
    · by_contra hno
      have h_ins_indep : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact hxy rfl
        · exact hno (Finset.mem_biUnion.mpr
            ⟨y, hyI, Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hadj.symm)⟩)
        · exact hno (Finset.mem_biUnion.mpr
            ⟨x, hxI, Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj)⟩)
        · exact hI_indep hxI hyI hxy hadj
      have h_ins_C : insert u I ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hu hI_sub, h_ins_indep⟩
      have hle := hI_max (insert u I) h_ins_C
      rw [Finset.card_insert_of_notMem huI] at hle
      omega
  have hS_le_4I : S.card ≤ 4 * I.card := by
    calc S.card ≤ (I.biUnion (fun v => insert v (G.neighborFinset v))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ v ∈ I, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ I, 4 := by
        apply Finset.sum_le_sum
        intro v hv
        have hvS := hI_sub hv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
        have h1 := Finset.card_insert_le v (G.neighborFinset v)
        have h2 : (G.neighborFinset v).card = G.degree v := rfl
        omega
      _ = 4 * I.card := by simp [mul_comm]
  have hI_le_indep : I.card ≤ G.indepNum := hI_indep.card_le_indepNum
  have hnat : Fintype.card V ≤ 8 * G.indepNum := by omega
  have hreal : (Fintype.card V : ℝ) ≤ 8 * (G.indepNum : ℝ) := by exact_mod_cast hnat
  linarith

private lemma exists_degree_ge_avgDegree {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, OAI.CliqueFreeLog.averageDegree G ≤ (G.degree v : ℝ) := by
  by_contra hall
  push Not at hall
  have hsum_eq : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have havg_eq : OAI.CliqueFreeLog.averageDegree G =
      (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
    unfold OAI.CliqueFreeLog.averageDegree
    rw [hsum_eq]
  have hlt : ∑ v : V, (G.degree v : ℝ) < ∑ _v : V, OAI.CliqueFreeLog.averageDegree G :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hall v)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, havg_eq] at hlt
  rw [mul_div_cancel₀ _ hn_pos.ne'] at hlt
  exact lt_irrefl _ hlt

private lemma avgDegree_le_indepNum_of_cliqueFree_three {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    OAI.CliqueFreeLog.averageDegree G ≤ (G.indepNum : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · unfold OAI.CliqueFreeLog.averageDegree; rw [hn]; simp
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨v, hv⟩ := exists_degree_ge_avgDegree G
  have hind : G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
    exact hG {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hadj⟩)
  exact hv.trans (by exact_mod_cast hind.card_le_indepNum)

/-! ### Part 2: Universal weighted-AM-GM Lyapunov greedy coloring -/

private lemma log_le_sqrt_of_ge_256 {n : ℕ} (hn : 256 ≤ n) :
    Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
  have hx4 : x ^ 4 = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hx_ge4 : 4 ≤ x := by
    by_contra hlt; push Not at hlt
    have : x ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ hlt hx_pos.le (by norm_num)
    norm_num at this; linarith
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  have hlogn : Real.log (n : ℝ) = 4 * Real.log x := by rw [← hx4, Real.log_pow]; ring
  have hsq : x ^ 2 = Real.sqrt (n : ℝ) := by
    have h1 : (x ^ 2) ^ 2 = (n : ℝ) := by nlinarith [hx4]
    rw [← h1, Real.sqrt_sq (sq_nonneg x)]
  nlinarith

/-- Weighted AM-GM concave Lyapunov step: for `p ∈ (0, 1)`, `0 ≤ m'`, `0 < m`,
`(m')^p ≤ m^p - p * m^(p - 1) * (m - m')`. -/
private lemma rpow_concave_step {p m m' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : 0 < m) (hm'0 : 0 ≤ m') :
    m' ^ p + p * m ^ (p - 1) * (m - m') ≤ m ^ p := by
  have hratio0 : 0 ≤ m' / m := div_nonneg hm'0 hm.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1.le)
    hratio0 (by norm_num : (0 : ℝ) ≤ 1) (by ring : p + (1 - p) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  rw [Real.div_rpow hm'0 hm.le] at hgm
  have hmp : 0 < m ^ p := Real.rpow_pos_of_pos hm p
  have hmul := mul_le_mul_of_nonneg_right hgm hmp.le
  rw [div_mul_cancel₀ _ hmp.ne'] at hmul
  have hexp : m ^ (p - 1) * m = m ^ p := by
    rw [show m ^ (p - 1) * m = m ^ (p - 1) * m ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hm]; norm_num
  have hrhs : (p * (m' / m) + (1 - p)) * m ^ p = m ^ p - p * m ^ (p - 1) * (m - m') := by
    have h1 : m' / m * m ^ p = m' * m ^ (p - 1) := by
      rw [← hexp]; field_simp [hm.ne']
    nlinarith [h1, hexp]
  linarith

/-- Universal greedy-coloring lemma: if every induced subgraph of `G` on `m ≥ 2` vertices has
`indepNum ≥ γ * m^(1 - p) * (log m)^p`, then `G.chromaticNumber.toNat ≤ C * (n / log n)^p`
uniformly for all `n ≥ 2`. -/
private lemma chromaticNumber_le_of_hereditary_indep {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
        (∀ S : Finset (Fin n), 2 ≤ S.card →
          γ * (S.card : ℝ) ^ (1 - p) * (Real.log (S.card : ℝ)) ^ p ≤
            ((G.induce (S : Set (Fin n))).indepNum : ℝ)) →
        (G.chromaticNumber.toNat : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ)) ^ p := by
  let N₀ : ℕ := max 256 (⌈(2 : ℝ) ^ (2 / p)⌉₊ + 1)
  let C_big : ℝ := 1 / (p * γ * (p / 2) ^ p) + 2
  -- Absorb finitely many small n ∈ [2, N₀) via C_small = N₀ / ((2 / log 2)^p) ≥ N₀ / ...
  -- Actually for all n ≥ 2, n / log n ≥ 2 / log 2? Note x / log x ≥ e > 2 for x > 1!
  -- Indeed, log x ≤ x / e (since log(x/e) ≤ x/e - 1 → log x ≤ x / e), so x / log x ≥ e ≥ 2!
  have hdiv_ge2 : ∀ n : ℕ, 2 ≤ n → (2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ hlog_pos]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (Real.exp_pos 1))
    rw [Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) / Real.exp 1 := by linarith
    have h3 : 2 * Real.log (n : ℝ) ≤ 2 * ((n : ℝ) / Real.exp 1) := by linarith
    have h4 : 2 * ((n : ℝ) / Real.exp 1) ≤ (n : ℝ) := by
      rw [show 2 * ((n : ℝ) / Real.exp 1) = (2 / Real.exp 1) * (n : ℝ) by ring]
      exact mul_le_of_le_one_left hn_pos.le ((div_le_one (Real.exp_pos 1)).mpr he2)
    linarith
  let C : ℝ := max C_big (N₀ : ℝ)
  have hC_pos : 0 < C := by
    have : 0 < C_big := by dsimp only [C_big]; positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro n hn2 G hhered
  by_cases hn_small : n < N₀
  · have h1 : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := by
      have hcard : G.chromaticNumber.toNat ≤ n := by
        simpa using chromaticNumber_toNat_le_card G
      exact_mod_cast hcard
    have h2 : (1 : ℝ) ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ p :=
      Real.one_le_rpow (by linarith [hdiv_ge2 n hn2]) hp0.le
    calc (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := h1
      _ ≤ (N₀ : ℝ) := by exact_mod_cast hn_small.le
      _ ≤ C := le_max_right _ _
      _ ≤ C * ((n : ℝ) / Real.log (n : ℝ)) ^ p := le_mul_of_one_le_right hC_pos.le h2
  · push Not at hn_small
    have hn256 : 256 ≤ n := (le_max_left _ _).trans hn_small
    have hn_pow : (2 : ℝ) ^ (2 / p) ≤ (n : ℝ) := by
      have h1 : ⌈(2 : ℝ) ^ (2 / p)⌉₊ ≤ n :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans hn_small)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := log_le_sqrt_of_ge_256 hn256
    set t : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ p
    set β : ℝ := γ * ((p / 2) * Real.log (n : ℝ)) ^ p
    have hβ_pos : 0 < β := by positivity
    have ht_ge_pow : (n : ℝ) ^ (p / 2) ≤ t := by
      have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
        rw [← Real.sqrt_eq_rpow, le_div_iff₀ hlogn_pos]
        calc Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlogn_le_sqrt (Real.sqrt_nonneg _)
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc (n : ℝ) ^ (p / 2) = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ p := by
            rw [← Real.rpow_mul hn_pos.le]; ring_nf
        _ ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) h1 hp0.le
    have hpow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (p / 2) := by
      have h1 : ((2 : ℝ) ^ (2 / p)) ^ (p / 2) ≤ (n : ℝ) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) hn_pow (by positivity)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      have h2 : (2 / p) * (p / 2) = 1 := by field_simp [hp0.ne']
      rw [h2, Real.rpow_one] at h1
      exact h1
    have ht_ge2 : 2 ≤ t := hpow_ge2.trans ht_ge_pow
    -- Strong induction on m = S.card
    have hind_color : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
        (G.induce (S : Set (Fin n))).Colorable (⌊(1 / (p * β)) * (m : ℝ) ^ p + t + 1⌋₊) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro S hScard
        have hcardS : Fintype.card (S : Set (Fin n)) = m := by
          simp [hScard]
        by_cases hmt : (m : ℝ) ≤ t
        · have hcol_m : (G.induce (S : Set (Fin n))).Colorable m := by
            have hc := colorable_card (G.induce (S : Set (Fin n)))
            rwa [hcardS] at hc
          apply hcol_m.mono
          apply Nat.le_floor
          have hnn : (0 : ℝ) ≤ (1 / (p * β)) * (m : ℝ) ^ p := by positivity
          linarith
        · push Not at hmt
          have hm2 : 2 ≤ m := by
            have : (2 : ℝ) < (m : ℝ) := ht_ge2.trans_lt hmt
            exact_mod_cast this.le
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hlogm_ge : (p / 2) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
            calc (p / 2) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (p / 2)) := by
                  rw [Real.log_rpow hn_pos]
              _ ≤ Real.log (m : ℝ) :=
                  Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (ht_ge_pow.trans hmt.le)
          have hind_S := hhered S (by omega)
          rw [hScard] at hind_S
          have hind_beta : β * (m : ℝ) ^ (1 - p) ≤ ((G.induce (S : Set (Fin n))).indepNum : ℝ) := by
            calc β * (m : ℝ) ^ (1 - p)
                = γ * (m : ℝ) ^ (1 - p) * ((p / 2) * Real.log (n : ℝ)) ^ p := by
                  dsimp only [β]; ring
              _ ≤ γ * (m : ℝ) ^ (1 - p) * (Real.log (m : ℝ)) ^ p := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact Real.rpow_le_rpow (by positivity) hlogm_ge hp0.le
              _ ≤ ((G.induce (S : Set (Fin n))).indepNum : ℝ) := hind_S
          obtain ⟨I_sub, hI_sub⟩ := (G.induce (S : Set (Fin n))).exists_isNIndepSet_indepNum
          let I : Finset (Fin n) := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
          have hI_sub_S : I ⊆ S := by
            intro x hx
            simp only [I, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
            obtain ⟨⟨a, ha⟩, _, rfl⟩ := hx; exact ha
          have hI_card : I.card = (G.induce (S : Set (Fin n))).indepNum := by
            simp [I, hI_sub.card_eq]
          have hI_indep : G.IsIndepSet (I : Set (Fin n)) := by
            intro x hx y hy hxy hadj
            simp only [I, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
            obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
            exact hI_sub.1 ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
          have hI_pos : 0 < I.card := by
            have : (0 : ℝ) < (I.card : ℝ) := by
              rw [hI_card]
              exact lt_of_lt_of_le (mul_pos hβ_pos (Real.rpow_pos_of_pos hm_pos _)) hind_beta
            exact_mod_cast this
          let S' : Finset (Fin n) := S \ I
          have hS'_card : S'.card = m - I.card := by
            rw [Finset.card_sdiff_of_subset hI_sub_S, hScard]
          have hS'_lt : S'.card < m := by omega
          have hcol' := ih S'.card hS'_lt S' rfl
          have hcol_ext := colorable_induce_of_indep_erase G S I hI_indep hcol'
          have hI_le_m : I.card ≤ m := by rw [← hScard]; exact Finset.card_le_card hI_sub_S
          have hm'_real : (S'.card : ℝ) + (I.card : ℝ) = (m : ℝ) := by
            have : S'.card + I.card = m := by omega
            exact_mod_cast this
          have hdiff_ge : β * (m : ℝ) ^ (1 - p) ≤ (m : ℝ) - (S'.card : ℝ) := by
            rw [← hI_card] at hind_beta; linarith
          have hconc := rpow_concave_step hp0 hp1 hm_pos (Nat.cast_nonneg S'.card)
          have hstep_rpow : p * β ≤ (m : ℝ) ^ p - (S'.card : ℝ) ^ p := by
            have h1 : p * (m : ℝ) ^ (p - 1) * (β * (m : ℝ) ^ (1 - p)) ≤
                p * (m : ℝ) ^ (p - 1) * ((m : ℝ) - (S'.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
            have h2 : p * (m : ℝ) ^ (p - 1) * (β * (m : ℝ) ^ (1 - p)) = p * β := by
              have hcancel : (m : ℝ) ^ (p - 1) * (m : ℝ) ^ (1 - p) = 1 := by
                rw [← Real.rpow_add hm_pos]; norm_num
              calc p * (m : ℝ) ^ (p - 1) * (β * (m : ℝ) ^ (1 - p))
                  = p * β * ((m : ℝ) ^ (p - 1) * (m : ℝ) ^ (1 - p)) := by ring
                _ = p * β := by rw [hcancel, mul_one]
            linarith
          have hpot_step : (1 / (p * β)) * (S'.card : ℝ) ^ p + t + 1 + 1 ≤
              (1 / (p * β)) * (m : ℝ) ^ p + t + 1 := by
            have h1 := mul_le_mul_of_nonneg_left hstep_rpow (by positivity : (0 : ℝ) ≤ 1 / (p * β))
            have h2 : (1 / (p * β)) * (p * β) = 1 := by field_simp [(mul_pos hp0 hβ_pos).ne']
            linarith
          apply hcol_ext.mono
          have hnonneg : 0 ≤ (1 / (p * β)) * (S'.card : ℝ) ^ p + t + 1 := by positivity
          rw [← Nat.floor_add_one hnonneg]
          exact Nat.floor_mono hpot_step
    have hcol_univ := hind_color n Finset.univ (by simp)
    have hcol_G : G.Colorable (⌊(1 / (p * β)) * (n : ℝ) ^ p + t + 1⌋₊) := by
      obtain ⟨col⟩ := hcol_univ
      exact ⟨SimpleGraph.Coloring.mk (fun v => col ⟨v, Finset.mem_univ v⟩) (fun huv => col.valid huv)⟩
    have hχ_nat : G.chromaticNumber.toNat ≤ ⌊(1 / (p * β)) * (n : ℝ) ^ p + t + 1⌋₊ :=
      ENat.toNat_le_of_le_natCast (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_G)
    have hχ_real : (G.chromaticNumber.toNat : ℝ) ≤ (1 / (p * β)) * (n : ℝ) ^ p + t + 1 :=
      (Nat.cast_le.mpr hχ_nat).trans (Nat.floor_le (by positivity))
    have hterm : (1 / (p * β)) * (n : ℝ) ^ p = (1 / (p * γ * (p / 2) ^ p)) * t := by
      dsimp only [β, t]
      rw [Real.div_rpow hn_pos.le hlogn_pos.le, Real.mul_rpow (by positivity) hlogn_pos.le]
      field_simp [hp0.ne', hγ.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < p / 2) p).ne',
        (Real.rpow_pos_of_pos hlogn_pos p).ne']
    have h1_le_t : (1 : ℝ) ≤ t := by linarith
    calc (G.chromaticNumber.toNat : ℝ)
        ≤ (1 / (p * γ * (p / 2) ^ p)) * t + t + 1 := by linarith
      _ ≤ C_big * t := by dsimp only [C_big]; linarith
      _ ≤ C * t := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### Part 3: Base case (`k = 3`) & Inductive step (`k → k + 1`) -/

private lemma log_div_anti {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have ha0 : 0 < a := (Real.exp_pos 1).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hlog_a : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have hba_ge : 0 ≤ b / a - 1 := by rw [sub_nonneg, one_le_div ha0]; exact hab
  have h2 : Real.log b - Real.log a ≤ (b / a - 1) * Real.log a :=
    h1.trans (le_mul_of_one_le_right hba_ge hlog_a)
  rw [div_le_div_iff₀ hb0 ha0]
  have h3 : (Real.log b - Real.log a) * a ≤ ((b / a - 1) * Real.log a) * a :=
    mul_le_mul_of_nonneg_right h2 ha0.le
  have h4 : ((b / a - 1) * Real.log a) * a = Real.log a * b - Real.log a * a := by
    field_simp [ha0.ne']
  linarith

private lemma triangleFree_indepNum_base :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree 3 → 2 ≤ Fintype.card V →
        γ * (Fintype.card V : ℝ) ^ (1 - (1 / 2 : ℝ)) * (Real.log (Fintype.card V : ℝ)) ^ (1 / 2 : ℝ) ≤
          (G.indepNum : ℝ) := by
  obtain ⟨c₀, hc₀, hbound⟩ := OAI.CliqueFreeLog.logarithmic_independence_bound 4 (le_refl 4)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γ : ℝ := min (1 / 8 : ℝ) (min (c₀ * Real.log 2 / 3) (c₀ / 2))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨γ, hγ_pos, ?_⟩
  intro V _ G htri hm_nat
  set m : ℝ := (Fintype.card V : ℝ)
  have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm_nat
  have hm_pos : 0 < m := by linarith
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
  have hlogm_le_m : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
  set M : ℝ := Real.sqrt (m * Real.log m)
  have hM_eq : m ^ (1 - (1 / 2 : ℝ)) * (Real.log m) ^ (1 / 2 : ℝ) = M := by
    norm_num
    rw [← Real.mul_rpow hm_pos.le hlogm_pos.le, ← Real.sqrt_eq_rpow]
  rw [mul_assoc, hM_eq]
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hm_pos hlogm_pos)
  have hM_le_m : M ≤ m := by
    calc M ≤ Real.sqrt (m * m) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogm_le_m hm_pos.le)
      _ = m := Real.sqrt_mul_self hm_pos.le
  set d : ℝ := OAI.CliqueFreeLog.averageDegree G
  by_cases hd2 : d < 2
  · calc γ * M ≤ (1 / 8 : ℝ) * m :=
          mul_le_mul (min_le_left _ _) hM_le_m hM_pos.le (by positivity)
      _ ≤ (G.indepNum : ℝ) := sparse_indepNum_ge G hd2
  · push Not at hd2
    have hoai := hbound G (htri.mono (by omega)) hd2
    by_cases hd3 : d ≤ 3
    · have hd_pos : 0 < d := by linarith
      have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hfrac : Real.log 2 / 3 ≤ Real.log d / d := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd_pos]
        calc Real.log 2 * d ≤ Real.log 2 * 3 := mul_le_mul_of_nonneg_left hd3 hlog2.le
          _ ≤ Real.log d * 3 := mul_le_mul_of_nonneg_right hlogd (by norm_num)
      calc γ * M ≤ (c₀ * Real.log 2 / 3) * m :=
            mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hM_le_m hM_pos.le (by positivity)
        _ = c₀ * m * (Real.log 2 / 3) := by ring
        _ ≤ c₀ * m * (Real.log d / d) := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = c₀ * m * Real.log d / d := by ring
        _ ≤ (G.indepNum : ℝ) := hoai
    · push Not at hd3
      by_cases hMd : M ≤ d
      · have hγ1 : γ ≤ 1 := (min_le_left _ _).trans (by norm_num)
        calc γ * M ≤ 1 * M := mul_le_mul_of_nonneg_right hγ1 hM_pos.le
          _ = M := one_mul M
          _ ≤ d := hMd
          _ ≤ (G.indepNum : ℝ) := avgDegree_le_indepNum_of_cliqueFree_three G htri
      · push Not at hMd
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hanti : Real.log M / M ≤ Real.log d / d := log_div_anti (he3.trans hd3.le) hMd.le
        have hm3 : (3 : ℝ) ≤ m := by
          by_contra hlt; push Not at hlt
          have hmeq : Fintype.card V = 2 := by
            have : Fintype.card V < 3 := by
              change (Fintype.card V : ℝ) < 3 at hlt
              exact_mod_cast hlt
            omega
          have hlog2_lt : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          have hM_sq : M ^ 2 = m * Real.log m := Real.sq_sqrt (mul_pos hm_pos hlogm_pos).le
          have hm_eq2 : m = 2 := by dsimp only [m]; exact_mod_cast hmeq
          have hM_lt3 : M < 3 := by rw [hm_eq2] at hM_sq; nlinarith
          linarith
        have hlogm_ge1 : 1 ≤ Real.log m := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he3.trans hm3)
        have hsqrt_le_M : Real.sqrt m ≤ M :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_right hm_pos.le hlogm_ge1)
        have hlogM_ge : (1 / 2 : ℝ) * Real.log m ≤ Real.log M := by
          calc (1 / 2 : ℝ) * Real.log m = Real.log (Real.sqrt m) := by
                rw [Real.log_sqrt hm_pos.le]; ring
            _ ≤ Real.log M := Real.log_le_log (Real.sqrt_pos.mpr hm_pos) hsqrt_le_M
        have hM_sq : M * M = m * Real.log m := Real.mul_self_sqrt (mul_pos hm_pos hlogm_pos).le
        calc γ * M ≤ (c₀ / 2) * M :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hM_pos.le
          _ = c₀ * m * ((1 / 2 : ℝ) * Real.log m / M) := by
              field_simp [hM_pos.ne']; nlinarith [hM_sq]
          _ ≤ c₀ * m * (Real.log M / M) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right hlogM_ge hM_pos.le
          _ ≤ c₀ * m * (Real.log d / d) := mul_le_mul_of_nonneg_left hanti (by positivity)
          _ = c₀ * m * Real.log d / d := by ring
          _ ≤ (G.indepNum : ℝ) := hoai

/-- Main inductive chromatic-number upper bound for all `k ≥ 3`:
`G.chromaticNumber.toNat ≤ C_k * (n / log n)^(1 - 1/(k - 1))`. -/
private lemma cliqueFree_chromaticNumber_upper :
    ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.CliqueFree k →
        (G.chromaticNumber.toNat : ℝ) ≤
          C * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 - 1 / ((k : ℝ) - 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨γ, hγ, hind⟩ := triangleFree_indepNum_base
    obtain ⟨C, hC, hcol⟩ := chromaticNumber_le_of_hereditary_indep
      (p := 1 / 2) (by norm_num) (by norm_num) hγ
    refine ⟨C, hC, ?_⟩
    intro n hn G htri
    have h1 := hcol n hn G (fun S hS => by
      have hcardS : Fintype.card (S : Set (Fin n)) = S.card := by
        simp
      have h2 := hind (G.induce (S : Set (Fin n))) (cliqueFree_induce htri (S : Set (Fin n)))
        (by rw [hcardS]; exact hS)
      rwa [hcardS] at h2)
    have hexp : (1 - 1 / (((3 : ℕ) : ℝ) - 1)) = 1 / 2 := by norm_num
    rw [hexp]
    exact h1
  | succ k hk ih =>
    obtain ⟨Ck, hCk, hIH⟩ := ih
    obtain ⟨c₀, hc₀, hbound⟩ := OAI.CliqueFreeLog.logarithmic_independence_bound (k + 1) (by omega)
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set p : ℝ := 1 - 1 / (k : ℝ)
    have hp0 : 0 < p := by dsimp only [p]; rw [sub_pos, div_lt_one hk_pos]; linarith
    have hp1 : p < 1 := by dsimp only [p]; linarith [div_pos one_pos hk_pos]
    have h1mp : 1 - p = 1 / (k : ℝ) := by dsimp only [p]; ring
    have hp_eq : p = ((k : ℝ) - 1) / (k : ℝ) := by dsimp only [p]; field_simp [hk_pos.ne']
    let γ : ℝ := min (1 / 8 : ℝ) (min (c₀ * Real.log 2 / (2 * (k : ℝ)))
      ((1 / Ck) ^ p * c₀ ^ (1 / (k : ℝ)) * (1 / (2 * (k : ℝ))) ^ p))
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    -- Prove hereditary independence bound for every K_{k+1}-free graph on m ≥ 2 vertices
    have hind_step : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree (k + 1) → 2 ≤ Fintype.card V →
        γ * (Fintype.card V : ℝ) ^ (1 - p) * (Real.log (Fintype.card V : ℝ)) ^ p ≤ (G.indepNum : ℝ) := by
      intro V _ G hcf hm_nat
      set m : ℝ := (Fintype.card V : ℝ)
      have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm_nat
      have hm_pos : 0 < m := by linarith
      have hm1 : (1 : ℝ) ≤ m := by linarith
      have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
      have hlogm_le_m : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
      set d : ℝ := OAI.CliqueFreeLog.averageDegree G
      by_cases hd2 : d < 2
      · have hprod_le : m ^ (1 - p) * (Real.log m) ^ p ≤ m := by
          calc m ^ (1 - p) * (Real.log m) ^ p
              ≤ m ^ (1 - p) * m ^ p :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogm_pos.le hlogm_le_m hp0.le) (by positivity)
            _ = m := by rw [← Real.rpow_add hm_pos]; norm_num
        calc γ * m ^ (1 - p) * (Real.log m) ^ p
            = γ * (m ^ (1 - p) * (Real.log m) ^ p) := by ring
          _ ≤ (1 / 8 : ℝ) * m :=
              mul_le_mul (min_le_left _ _) hprod_le (by positivity) (by positivity)
          _ ≤ (G.indepNum : ℝ) := sparse_indepNum_ge G hd2
      · push Not at hd2
        have hoai := hbound G hcf hd2
        have hd_pos : 0 < d := by linarith
        by_cases hd_small : d ≤ m ^ (1 / (2 * (k : ℝ)))
        · -- Case 2: 2 ≤ d ≤ m^(1/(2k))
          have hlog_bound : Real.log m ≤ (2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ))) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (1 / (2 * (k : ℝ))))
            rw [Real.log_rpow hm_pos] at h1
            have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
            have h2 := mul_le_mul_of_nonneg_left h1 h2k_pos.le
            have h3 : (2 * (k : ℝ)) * (1 / (2 * (k : ℝ)) * Real.log m) = Real.log m := by
              field_simp [h2k_pos.ne']
            linarith
          have hlogp_le : (Real.log m) ^ p ≤ (2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ))) := by
            have h1 : (Real.log m) ^ p ≤ ((2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ)))) ^ p :=
              Real.rpow_le_rpow hlogm_pos.le hlog_bound hp0.le
            have hbase_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ))) :=
              one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hm1 (by positivity))
            exact h1.trans (by
              calc ((2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ)))) ^ p
                  ≤ ((2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ)))) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hbase_ge1 hp1.le
                _ = (2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ))) := Real.rpow_one _)
          have hexp_le : (1 - p) + 1 / (2 * (k : ℝ)) ≤ 1 - 1 / (2 * (k : ℝ)) := by
            rw [h1mp]
            have : (2 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
            linarith [show 1 / (k : ℝ) + 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 2 / (k : ℝ) by
              field_simp [hk_pos.ne']; ring]
          have hm_pow_le : m ^ (1 - p) * (Real.log m) ^ p ≤
              (2 * (k : ℝ)) * m ^ (1 - 1 / (2 * (k : ℝ))) := by
            calc m ^ (1 - p) * (Real.log m) ^ p
                ≤ m ^ (1 - p) * ((2 * (k : ℝ)) * m ^ (1 / (2 * (k : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hlogp_le (by positivity)
              _ = (2 * (k : ℝ)) * (m ^ (1 - p) * m ^ (1 / (2 * (k : ℝ)))) := by ring
              _ = (2 * (k : ℝ)) * m ^ ((1 - p) + 1 / (2 * (k : ℝ))) := by rw [← Real.rpow_add hm_pos]
              _ ≤ (2 * (k : ℝ)) * m ^ (1 - 1 / (2 * (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 hexp_le) (by positivity)
          have hγ2 : γ ≤ c₀ * Real.log 2 / (2 * (k : ℝ)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hoai2 : c₀ * Real.log 2 * m ^ (1 - 1 / (2 * (k : ℝ))) ≤ (G.indepNum : ℝ) := by
            have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
            have hdiv_ge : m ^ (1 - 1 / (2 * (k : ℝ))) ≤ m / d := by
              rw [le_div_iff₀ hd_pos]
              calc m ^ (1 - 1 / (2 * (k : ℝ))) * d
                  ≤ m ^ (1 - 1 / (2 * (k : ℝ))) * m ^ (1 / (2 * (k : ℝ))) :=
                    mul_le_mul_of_nonneg_left hd_small (by positivity)
                _ = m := by rw [← Real.rpow_add hm_pos]; norm_num
            calc c₀ * Real.log 2 * m ^ (1 - 1 / (2 * (k : ℝ)))
                ≤ c₀ * Real.log d * (m / d) := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_left hlogd hc₀.le) hdiv_ge
                    (by positivity) (mul_nonneg hc₀.le (hlog2.le.trans hlogd))
              _ = c₀ * m * Real.log d / d := by ring
              _ ≤ (G.indepNum : ℝ) := hoai
          calc γ * m ^ (1 - p) * (Real.log m) ^ p
              = γ * (m ^ (1 - p) * (Real.log m) ^ p) := by ring
            _ ≤ (c₀ * Real.log 2 / (2 * (k : ℝ))) * ((2 * (k : ℝ)) * m ^ (1 - 1 / (2 * (k : ℝ)))) :=
                mul_le_mul hγ2 hm_pow_le (by positivity) (by positivity)
            _ = c₀ * Real.log 2 * m ^ (1 - 1 / (2 * (k : ℝ))) := by field_simp [hk_pos.ne']
            _ ≤ (G.indepNum : ℝ) := hoai2
        · -- Case 3: d > m^(1/(2k)) and d ≥ 2; balance IH on max-degree neighborhood with hoai
          push Not at hd_small
          have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨v, hv_deg⟩ := exists_degree_ge_avgDegree G
          have hdv2 : 2 ≤ G.degree v := by
            have : (2 : ℝ) ≤ (G.degree v : ℝ) := hd2.trans hv_deg
            exact_mod_cast this
          have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := by positivity
          have hlog_dv_pos : 0 < Real.log (G.degree v : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < G.degree v))
          have hlogd_pos : 0 < Real.log d := Real.log_pos (by linarith)
          -- Apply IH to G.induce (G.neighborSet v), transported to Fin (G.degree v)
          let H := G.induce (G.neighborSet v)
          have hH_card : Fintype.card (G.neighborSet v) = G.degree v :=
            G.card_neighborSet_eq_degree v
          let eH : G.neighborSet v ≃ Fin (G.degree v) := Fintype.equivFinOfCardEq hH_card
          have hH_cf : H.CliqueFree k := cliqueFree_neighborSet hcf v
          have hH_IH := hIH (G.degree v) hdv2 (H.map eH.toEmbedding) (cliqueFree_map_equiv H eH hH_cf)
          rw [chromaticNumber_map_equiv] at hH_IH
          -- Color-class pigeonhole on H: deg v ≤ H.chromaticNumber.toNat * H.indepNum
          have hpig_nat : G.degree v ≤ H.chromaticNumber.toNat * G.indepNum := by
            have h1 := card_le_mul_indepNum_of_colorable H (colorable_chromaticNumber_toNat H)
            rw [hH_card] at h1
            exact h1.trans (Nat.mul_le_mul_left _ (indepNum_induce_le G (G.neighborSet v)))
          have hpig_real : (G.degree v : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) * (G.indepNum : ℝ) := by
            exact_mod_cast hpig_nat
          set θ : ℝ := 1 - 1 / ((k : ℝ) - 1)
          have hθ0 : 0 ≤ θ := by
            dsimp only [θ]; rw [sub_nonneg, div_le_one hkm1_pos]; linarith
          have h1mθ : 1 - θ = 1 / ((k : ℝ) - 1) := by dsimp only [θ]; ring
          -- Lower bound A: indepNum ≥ (1 / Ck) * d^(1/(k-1)) * (log d)^θ
          have hboundA : (1 / Ck) * d ^ (1 / ((k : ℝ) - 1)) * (Real.log d) ^ θ ≤ (G.indepNum : ℝ) := by
            have hdv_bound : (1 / Ck) * (G.degree v : ℝ) ^ (1 / ((k : ℝ) - 1)) *
                (Real.log (G.degree v : ℝ)) ^ θ ≤ (G.indepNum : ℝ) := by
              have h1 : (G.degree v : ℝ) ≤
                  (Ck * ((G.degree v : ℝ) / Real.log (G.degree v : ℝ)) ^ θ) * (G.indepNum : ℝ) :=
                hpig_real.trans (mul_le_mul_of_nonneg_right hH_IH (Nat.cast_nonneg _))
              rw [Real.div_rpow hdv_pos.le hlog_dv_pos.le] at h1
              have hdenom_pos : 0 < Ck * (G.degree v : ℝ) ^ θ := by positivity
              have h2 : (G.degree v : ℝ) * (Real.log (G.degree v : ℝ)) ^ θ ≤
                  (Ck * (G.degree v : ℝ) ^ θ) * (G.indepNum : ℝ) := by
                have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hlog_dv_pos θ).le
                have h4 : Ck * ((G.degree v : ℝ) ^ θ / (Real.log (G.degree v : ℝ)) ^ θ) *
                    (G.indepNum : ℝ) * (Real.log (G.degree v : ℝ)) ^ θ =
                    (Ck * (G.degree v : ℝ) ^ θ) * (G.indepNum : ℝ) := by
                  field_simp [(Real.rpow_pos_of_pos hlog_dv_pos θ).ne']
                linarith
              have h3 : (1 / Ck) * (G.degree v : ℝ) ^ (1 / ((k : ℝ) - 1)) *
                  (Real.log (G.degree v : ℝ)) ^ θ * (Ck * (G.degree v : ℝ) ^ θ) =
                  (G.degree v : ℝ) * (Real.log (G.degree v : ℝ)) ^ θ := by
                have hexp : (G.degree v : ℝ) ^ (1 / ((k : ℝ) - 1)) * (G.degree v : ℝ) ^ θ =
                    (G.degree v : ℝ) := by
                  rw [← Real.rpow_add hdv_pos, ← h1mθ]; norm_num
                calc (1 / Ck) * (G.degree v : ℝ) ^ (1 / ((k : ℝ) - 1)) *
                      (Real.log (G.degree v : ℝ)) ^ θ * (Ck * (G.degree v : ℝ) ^ θ)
                    = ((1 / Ck) * Ck) *
                      ((G.degree v : ℝ) ^ (1 / ((k : ℝ) - 1)) * (G.degree v : ℝ) ^ θ) *
                      (Real.log (G.degree v : ℝ)) ^ θ := by ring
                  _ = (G.degree v : ℝ) * (Real.log (G.degree v : ℝ)) ^ θ := by
                      rw [one_div_mul_cancel hCk.ne', one_mul, hexp]
              exact le_of_mul_le_mul_right (by linarith) hdenom_pos
            have hmon1 : d ^ (1 / ((k : ℝ) - 1)) ≤ (G.degree v : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
              Real.rpow_le_rpow hd_pos.le hv_deg (by positivity)
            have hmon2 : (Real.log d) ^ θ ≤ (Real.log (G.degree v : ℝ)) ^ θ :=
              Real.rpow_le_rpow hlogd_pos.le (Real.log_le_log hd_pos hv_deg) hθ0
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hmon1 (by positivity)) hmon2
              (by positivity) (by positivity)).trans hdv_bound
          -- Balance Bound A (weight p = (k-1)/k) and hoai (weight 1-p = 1/k): d cancels completely!
          have hind_pos : 0 < (G.indepNum : ℝ) :=
            lt_of_lt_of_le (by positivity) hboundA
          have hA_pow := Real.rpow_le_rpow (by positivity) hboundA hp0.le
          have hB_pow := Real.rpow_le_rpow (by positivity) hoai (by linarith : 0 ≤ 1 - p)
          have hcomb := mul_le_mul hA_pow hB_pow (by positivity) (by positivity)
          rw [← Real.rpow_add hind_pos, add_sub_cancel, Real.rpow_one] at hcomb
          -- Simplify LHS of hcomb
          have hLHS_eq :
              ((1 / Ck) * d ^ (1 / ((k : ℝ) - 1)) * (Real.log d) ^ θ) ^ p *
                (c₀ * m * Real.log d / d) ^ (1 - p) =
              (1 / Ck) ^ p * c₀ ^ (1 / (k : ℝ)) * m ^ (1 - p) * (Real.log d) ^ p := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.div_rpow (by positivity) hd_pos.le,
              Real.mul_rpow (by positivity) hlogd_pos.le,
              Real.mul_rpow hc₀.le hm_pos.le,
              ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hlogd_pos.le]
            have hd_exp : (1 / ((k : ℝ) - 1)) * p = 1 - p := by
              rw [hp_eq]; field_simp [hkm1_pos.ne', hk_pos.ne']; ring
            have hlog_exp : θ * p + (1 - p) = p := by
              dsimp only [θ]; rw [hp_eq]; field_simp [hkm1_pos.ne', hk_pos.ne']; ring
            rw [hd_exp, ← h1mp]
            have hlog_mul : (Real.log d) ^ (θ * p) * (Real.log d) ^ (1 - p) = (Real.log d) ^ p := by
              rw [← Real.rpow_add hlogd_pos, hlog_exp]
            have hd_ne : (d ^ (1 - p)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
            calc (1 / Ck) ^ p * d ^ (1 - p) * (Real.log d) ^ (θ * p) *
                  (c₀ ^ (1 - p) * m ^ (1 - p) * (Real.log d) ^ (1 - p) / d ^ (1 - p))
                = (1 / Ck) ^ p * c₀ ^ (1 - p) * m ^ (1 - p) *
                    ((Real.log d) ^ (θ * p) * (Real.log d) ^ (1 - p)) *
                    (d ^ (1 - p) / d ^ (1 - p)) := by ring
              _ = (1 / Ck) ^ p * c₀ ^ (1 - p) * m ^ (1 - p) * (Real.log d) ^ p := by
                  rw [hlog_mul, div_self hd_ne, mul_one]
          rw [hLHS_eq] at hcomb
          -- Now use d > m^(1/(2k)) → log d ≥ (1/(2k)) * log m
          have hlogd_ge : (1 / (2 * (k : ℝ))) * Real.log m ≤ Real.log d := by
            calc (1 / (2 * (k : ℝ))) * Real.log m = Real.log (m ^ (1 / (2 * (k : ℝ)))) := by
                  rw [Real.log_rpow hm_pos]
              _ ≤ Real.log d := Real.log_le_log (Real.rpow_pos_of_pos hm_pos _) hd_small.le
          have hlogd_p : (1 / (2 * (k : ℝ))) ^ p * (Real.log m) ^ p ≤ (Real.log d) ^ p := by
            rw [← Real.mul_rpow (by positivity) hlogm_pos.le]
            exact Real.rpow_le_rpow (by positivity) hlogd_ge hp0.le
          have hγ3 : γ ≤ (1 / Ck) ^ p * c₀ ^ (1 / (k : ℝ)) * (1 / (2 * (k : ℝ))) ^ p :=
            (min_le_right _ _).trans (min_le_right _ _)
          calc γ * m ^ (1 - p) * (Real.log m) ^ p
              ≤ ((1 / Ck) ^ p * c₀ ^ (1 / (k : ℝ)) * (1 / (2 * (k : ℝ))) ^ p) *
                  m ^ (1 - p) * (Real.log m) ^ p := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hγ3 (by positivity)
            _ = (1 / Ck) ^ p * c₀ ^ (1 / (k : ℝ)) * m ^ (1 - p) *
                  ((1 / (2 * (k : ℝ))) ^ p * (Real.log m) ^ p) := by ring
            _ ≤ (1 / Ck) ^ p * c₀ ^ (1 / (k : ℝ)) * m ^ (1 - p) * (Real.log d) ^ p :=
                mul_le_mul_of_nonneg_left hlogd_p (by positivity)
            _ ≤ (G.indepNum : ℝ) := hcomb
    -- Feed hind_step into the universal Lyapunov greedy coloring lemma!
    obtain ⟨C_next, hC_next, hcol⟩ := chromaticNumber_le_of_hereditary_indep hp0 hp1 hγ_pos
    refine ⟨C_next, hC_next, ?_⟩
    intro n hn G hcf
    have h1 := hcol n hn G (fun S hS => by
      have hcardS : Fintype.card (S : Set (Fin n)) = S.card := by
        simp
      have h2 := hind_step (G.induce (S : Set (Fin n))) (cliqueFree_induce hcf (S : Set (Fin n)))
        (by rw [hcardS]; exact hS)
      rwa [hcardS] at h2)
    have hexp : (1 - 1 / (((k + 1 : ℕ) : ℝ) - 1)) = p := by
      push_cast; dsimp only [p]; ring_nf
    rw [hexp]
    exact h1

/-! ### Part 4: Final Closure of `Erdos920.erdos_920.variants.upper_bound` -/

/-- Certified closure of `Erdos920.erdos_920.variants.upper_bound` (Graver–Yackel 1968):
for every `k ≥ 3`, `f k n ≪ (n * log (log n) / log n)^(1 - 1/(k - 1))`. -/
theorem erdos_920_upper_bound (k : ℕ) (hk : k ≥ 3) :
    (fun n ↦ f k n) ≪ (fun n ↦ ((n : ℝ) * Real.log (Real.log n) / Real.log n) ^ (1 - 1 / ((k : ℝ) - 1))) := by
  obtain ⟨C, hC, hupper⟩ := cliqueFree_chromaticNumber_upper k hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨21, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- Show 1 ≤ Real.log (Real.log n) for n ≥ 21
  have hexp3_lt : Real.exp 3 < (n : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hn21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    norm_num at h2
    linarith
  have hlogn_gt3 : (3 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]; exact hexp3_lt
  have hloglogn_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- Bound f k n via csSup_le
  have hbot_ne : (⊥ : SimpleGraph (Fin n)).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_card (⊥ : SimpleGraph (Fin n))))
  have hf_le : (f k n : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 - 1 / ((k : ℝ) - 1)) := by
    have hnat : f k n ≤ ⌊C * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 - 1 / ((k : ℝ) - 1))⌋₊ := by
      unfold f
      apply csSup_le
      · refine ⟨(⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat, ⊥,
          SimpleGraph.cliqueFree_bot (by omega), ?_⟩
        exact (ENat.natCast_toNat hbot_ne).symm
      · rintro m ⟨G, hG, hm⟩
        have hm_eq : G.chromaticNumber.toNat = m := by
          rw [hm, ENat.toNat_natCast]
        rw [← hm_eq]
        exact Nat.le_floor (hupper n hn2 G hG)
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
  have hexp_nonneg : 0 ≤ 1 - 1 / ((k : ℝ) - 1) := by
    have hkm1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hkm1
  have hbase_le : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hlogn_pos.le
    exact le_mul_of_one_le_right hn_pos.le hloglogn_ge1
  have hrhs_nonneg : 0 ≤ ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ (1 - 1 / ((k : ℝ) - 1)) :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hn_pos.le (by linarith)) hlogn_pos.le) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact hf_le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hn_pos.le hlogn_pos.le) hbase_le hexp_nonneg) hC.le)

#print axioms erdos_920_upper_bound

end LeanHarvest.Erdos920UpperBoundBridge
