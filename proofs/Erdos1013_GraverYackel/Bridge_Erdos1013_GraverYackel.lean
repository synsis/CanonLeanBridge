import OAI.Combinatorics.CliqueFree.Main

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos1013.erdos_1013.variants.graver_yackel`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/1013.lean`):
  - `Erdos1013.h3`
  - `Erdos1013.erdos_1013.variants.graver_yackel` (`@[category research solved, AMS 5]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/CliqueFree/Main.lean`):
  - `OAI.CliqueFreeLog.logarithmic_independence_bound`

Proof architecture:
1. Self-contained Mycielski construction proving that for every `k ≥ 2`, there exists a finite
   triangle-free graph on `Fin n` with chromatic number `k`, so the `sInf` defining `h3 k` is
   attained (`Nat.sInf_mem`).
2. Combining `OAI.CliqueFreeLog.logarithmic_independence_bound` (at `r = 4` via `CliqueFree.mono`),
   neighborhood independence (`averageDegree G ≤ G.indepNum`), and the elementary sparse bound
   (`averageDegree G < 2 → n / 8 ≤ G.indepNum`) yields `γ * √(m * log m) ≤ G.indepNum` for every
   triangle-free graph on `m ≥ 2` vertices.
3. Hereditary two-phase greedy coloring via the Lyapunov potential `Φ(m) = (2 / β) * √m` gives
   `G.chromaticNumber ≤ C * √(n / log n)` for all `n ≥ 256`.
4. Inverting on a minimum witness `G` of size `n = h3 k ≥ k` immediately yields
   `h3 k ≥ (1 / C^2) * k^2 * log k ≥ (1 / C^2) * (log k / log (log k)) * k^2` for all large `k`.
-/

namespace LeanHarvest.Erdos1013GraverYackelBridge

open Real Filter Finset
open scoped Classical

/-- Verbatim target definition from `FormalConjectures/ErdosProblems/1013.lean`. -/
noncomputable def h3 (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

/-! ### Part 1: Self-contained Mycielski construction (nonemptiness of the `h3 k` witness set) -/

private def mycielskiAdj {V : Type*} (G : SimpleGraph V) :
    Option (V ⊕ V) → Option (V ⊕ V) → Prop
  | none, some (.inr _) => True
  | some (.inr _), none => True
  | some (.inl v), some (.inl w) => G.Adj v w
  | some (.inl v), some (.inr w) => G.Adj v w
  | some (.inr v), some (.inl w) => G.Adj v w
  | _, _ => False

private def mycielski {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option (V ⊕ V)) where
  Adj := mycielskiAdj G
  symm := ⟨by
    rintro (_ | (_ | _)) (_ | (_ | _)) <;> simp [mycielskiAdj, G.adj_comm]⟩
  loopless := ⟨by
    rintro (_ | (_ | _)) <;> simp [mycielskiAdj]⟩

private lemma mycielski_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.Colorable k) : (mycielski G).Colorable (k + 1) := by
  obtain ⟨C⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun
      | none => Fin.last k
      | some (.inl v) => (C v).castSucc
      | some (.inr v) => (C v).castSucc) ?_⟩
  rintro (_ | (_ | v)) (_ | (_ | w)) hadj
  · simp [mycielski] at hadj
  · simp [mycielski, mycielskiAdj] at hadj
  · exact (Fin.castSucc_lt_last (C w)).ne'
  · simp [mycielski, mycielskiAdj] at hadj
  · intro heq; exact C.valid hadj (Fin.castSucc_injective k heq)
  · intro heq; exact C.valid hadj (Fin.castSucc_injective k heq)
  · exact (Fin.castSucc_lt_last (C v)).ne
  · intro heq; exact C.valid hadj (Fin.castSucc_injective k heq)
  · simp [mycielski, mycielskiAdj] at hadj

private lemma not_colorable_mycielski {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : (k : ℕ∞) ≤ G.chromaticNumber) : ¬ (mycielski G).Colorable k := by
  rintro ⟨C⟩
  rcases k with _ | m
  · exact Fin.elim0 (C none)
  · let col : V → Fin (m + 1) := fun v =>
      if C (some (.inl v)) = C none then C (some (.inr v)) else C (some (.inl v))
    have hne_apex : ∀ v : V, col v ≠ C none := by
      intro v
      dsimp only [col]
      split_ifs with hv
      · exact C.valid (show (mycielski G).Adj (some (.inr v)) none from trivial)
      · exact hv
    have hvalid : ∀ {v w : V}, G.Adj v w → col v ≠ col w := by
      intro v w hvw
      dsimp only [col]
      have hoo : C (some (.inl v)) ≠ C (some (.inl w)) := C.valid hvw
      have hos : C (some (.inl v)) ≠ C (some (.inr w)) := C.valid hvw
      have hso : C (some (.inr v)) ≠ C (some (.inl w)) := C.valid hvw
      split_ifs with hv hw
      · exact False.elim (hoo (hv.trans hw.symm))
      · exact hso
      · exact hos
      · exact hoo
    have hcard : Fintype.card {x : Fin (m + 1) // x ≠ C none} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {x : Fin (m + 1) // x = C none} = 1 :=
        Fintype.card_unique
      omega
    let e : {x : Fin (m + 1) // x ≠ C none} ≃ Fin m := Fintype.equivFinOfCardEq hcard
    have hcol : G.Colorable m :=
      ⟨SimpleGraph.Coloring.mk (fun v => e ⟨col v, hne_apex v⟩)
        (fun hvw heq => hvalid hvw (congrArg Subtype.val (e.injective heq)))⟩
    have hle : G.chromaticNumber ≤ (m : ℕ∞) := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    have hlt : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
    exact not_lt_of_ge (h.trans hle) hlt

private lemma chromaticNumber_mycielski {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.chromaticNumber = (k : ℕ∞)) :
    (mycielski G).chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
      (mycielski_colorable (SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le))
  · by_contra hlt
    push Not at hlt
    have hle : (mycielski G).chromaticNumber ≤ (k : ℕ∞) := by
      cases hχ : (mycielski G).chromaticNumber with
      | top => simp [hχ] at hlt
      | coe c =>
        rw [hχ] at hlt
        have hc : c < k + 1 := by exact_mod_cast hlt
        exact_mod_cast Nat.le_of_lt_succ hc
    exact not_colorable_mycielski h.ge (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)

private lemma cliqueFree_three_mycielski {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) : (mycielski G).CliqueFree 3 := by
  have htri : ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b) <;> rcases c with _ | (_ | c) <;>
    simp_all only [mycielski, mycielskiAdj]
  all_goals exact htri _ _ _ hab hac hbc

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

private lemma exists_triangleFree_chromaticNumber_eq (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ G.chromaticNumber = (k : ℕ∞) := by
  have hex : ∀ j : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ G.chromaticNumber = ((j + 2 : ℕ) : ℕ∞) := by
    intro j
    induction j with
    | zero =>
      refine ⟨Fin 2, inferInstance, ⊤, ?_, ?_⟩
      · intro s hs
        have h1 : s.card = 3 := hs.card_eq
        have h2 : s.card ≤ 2 := by simpa using Finset.card_le_univ s
        omega
      · simp
    | succ j ih =>
      obtain ⟨V, hV, G, htri, hχ⟩ := ih
      let _ := hV
      refine ⟨Option (V ⊕ V), inferInstance, mycielski G, cliqueFree_three_mycielski htri, ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 2] using chromaticNumber_mycielski hχ
  obtain ⟨V, hV, G, htri, hχ⟩ := hex (k - 2)
  let _ := hV
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, G.map e.toEmbedding, cliqueFree_map_equiv G e htri, ?_⟩
  rw [chromaticNumber_map_equiv, hχ, Nat.sub_add_cancel hk]

/-! ### Part 2: Elementary independence bounds for sparse & triangle-free graphs -/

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

private lemma avgDegree_le_indepNum_of_cliqueFree_three {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    OAI.CliqueFreeLog.averageDegree G ≤ (G.indepNum : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · unfold OAI.CliqueFreeLog.averageDegree
    rw [hn]; simp
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hdeg_le : ∀ v : V, G.degree v ≤ G.indepNum := by
    intro v
    have hind : G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
      exact hG {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hadj⟩)
    exact hind.card_le_indepNum
  have hsum_le : ∑ v : V, G.degree v ≤ Fintype.card V * G.indepNum := by
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, G.indepNum :=
          Finset.sum_le_sum fun v _ => hdeg_le v
      _ = Fintype.card V * G.indepNum := by simp
  have hsum_eq : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have havg_eq : OAI.CliqueFreeLog.averageDegree G =
      (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
    unfold OAI.CliqueFreeLog.averageDegree
    rw [hsum_eq]
  rw [havg_eq, div_le_iff₀ hn_pos]
  have hreal : (∑ v : V, (G.degree v : ℝ)) ≤ (Fintype.card V : ℝ) * (G.indepNum : ℝ) := by
    exact_mod_cast hsum_le
  linarith

private lemma log_div_anti {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have ha0 : 0 < a := (Real.exp_pos 1).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hlog_a : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ha
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have hba_ge : 0 ≤ b / a - 1 := by
    rw [sub_nonneg, one_le_div ha0]; exact hab
  have h2 : Real.log b - Real.log a ≤ (b / a - 1) * Real.log a :=
    h1.trans (le_mul_of_one_le_right hba_ge hlog_a)
  rw [div_le_div_iff₀ hb0 ha0]
  have h3 : (Real.log b - Real.log a) * a ≤ ((b / a - 1) * Real.log a) * a :=
    mul_le_mul_of_nonneg_right h2 ha0.le
  have h4 : ((b / a - 1) * Real.log a) * a = Real.log a * b - Real.log a * a := by
    field_simp [ha0.ne']
  linarith

private lemma triangleFree_indepNum_sqrt_log :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 8 ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree 3 → 2 ≤ Fintype.card V →
        γ * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ (G.indepNum : ℝ) := by
  obtain ⟨c₀, hc₀, hbound⟩ := OAI.CliqueFreeLog.logarithmic_independence_bound 4 (le_refl 4)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γ : ℝ := min (1 / 8 : ℝ) (min (c₀ * Real.log 2 / 3) (c₀ / 2))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  have hγ_le_eighth : γ ≤ 1 / 8 := min_le_left _ _
  have hγ_le_mid : γ ≤ c₀ * Real.log 2 / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_le_half : γ ≤ c₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ, hγ_pos, hγ_le_eighth, ?_⟩
  intro V _ G htri hm_nat
  set m : ℝ := (Fintype.card V : ℝ)
  have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm_nat
  have hm_pos : 0 < m := by linarith
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
  have hlogm_le_m : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
  set M : ℝ := Real.sqrt (m * Real.log m)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hm_pos hlogm_pos)
  have hM_le_m : M ≤ m := by
    calc M = Real.sqrt (m * Real.log m) := rfl
      _ ≤ Real.sqrt (m * m) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogm_le_m hm_pos.le)
      _ = m := Real.sqrt_mul_self hm_pos.le
  set d : ℝ := OAI.CliqueFreeLog.averageDegree G
  by_cases hd2 : d < 2
  · have hsp := sparse_indepNum_ge G hd2
    calc γ * M ≤ (1 / 8 : ℝ) * m :=
          mul_le_mul hγ_le_eighth hM_le_m hM_pos.le (by positivity)
      _ ≤ (G.indepNum : ℝ) := hsp
  · push Not at hd2
    have htri4 : G.CliqueFree 4 := htri.mono (by omega)
    have hoai := hbound G htri4 hd2
    by_cases hd3 : d ≤ 3
    · have hd_pos : 0 < d := by linarith
      have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hfrac : Real.log 2 / 3 ≤ Real.log d / d := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd_pos]
        calc Real.log 2 * d ≤ Real.log 2 * 3 := mul_le_mul_of_nonneg_left hd3 hlog2.le
          _ ≤ Real.log d * 3 := mul_le_mul_of_nonneg_right hlogd (by norm_num)
      calc γ * M ≤ (c₀ * Real.log 2 / 3) * m :=
            mul_le_mul hγ_le_mid hM_le_m hM_pos.le (by positivity)
        _ = c₀ * m * (Real.log 2 / 3) := by ring
        _ ≤ c₀ * m * (Real.log d / d) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = c₀ * m * Real.log d / d := by ring
        _ ≤ (G.indepNum : ℝ) := hoai
    · push Not at hd3
      by_cases hMd : M ≤ d
      · have hdeg := avgDegree_le_indepNum_of_cliqueFree_three G htri
        have hγ1 : γ ≤ 1 := hγ_le_eighth.trans (by norm_num)
        calc γ * M ≤ 1 * M := mul_le_mul_of_nonneg_right hγ1 hM_pos.le
          _ = M := one_mul M
          _ ≤ d := hMd
          _ ≤ (G.indepNum : ℝ) := hdeg
      · push Not at hMd
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hanti : Real.log M / M ≤ Real.log d / d := log_div_anti (he3.trans hd3.le) hMd.le
        -- Since 3 < d < M = √(m * log m), we must have m ≥ 3, hence log m ≥ 1 and √m ≤ M
        have hm3 : (3 : ℝ) ≤ m := by
          by_contra hlt
          push Not at hlt
          have hmeq : Fintype.card V = 2 := by
            have : Fintype.card V < 3 := by
              change (Fintype.card V : ℝ) < 3 at hlt
              exact_mod_cast hlt
            omega
          have hlog2_lt : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            linarith [Real.exp_one_gt_d9]
          have hM_sq : M ^ 2 = m * Real.log m := Real.sq_sqrt (mul_pos hm_pos hlogm_pos).le
          have hm_eq2 : m = 2 := by dsimp only [m]; exact_mod_cast hmeq
          have hM_lt3 : M < 3 := by
            rw [hm_eq2] at hM_sq
            nlinarith
          linarith
        have hlogm_ge1 : 1 ≤ Real.log m := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) (he3.trans hm3)
        have hsqrt_le_M : Real.sqrt m ≤ M :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_right hm_pos.le hlogm_ge1)
        have hlogM_ge : (1 / 2 : ℝ) * Real.log m ≤ Real.log M := by
          calc (1 / 2 : ℝ) * Real.log m = Real.log (Real.sqrt m) := by
                rw [Real.log_sqrt hm_pos.le]; ring
            _ ≤ Real.log M := Real.log_le_log (Real.sqrt_pos.mpr hm_pos) hsqrt_le_M
        have hM_sq : M * M = m * Real.log m := Real.mul_self_sqrt (mul_pos hm_pos hlogm_pos).le
        calc γ * M ≤ (c₀ / 2) * M := mul_le_mul_of_nonneg_right hγ_le_half hM_pos.le
          _ = c₀ * m * ((1 / 2 : ℝ) * Real.log m / M) := by
              field_simp [hM_pos.ne']
              nlinarith [hM_sq]
          _ ≤ c₀ * m * (Real.log M / M) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right hlogM_ge hM_pos.le
          _ ≤ c₀ * m * (Real.log d / d) :=
              mul_le_mul_of_nonneg_left hanti (by positivity)
          _ = c₀ * m * Real.log d / d := by ring
          _ ≤ (G.indepNum : ℝ) := hoai

/-! ### Part 3: Two-phase Lyapunov greedy coloring for triangle-free graphs -/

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

private lemma colorable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (Fintype.card V) :=
  ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V)
    (fun h heq => G.ne_of_adj h ((Fintype.equivFin V).injective heq))⟩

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

private lemma log_le_sqrt_of_ge_256 {n : ℕ} (hn : 256 ≤ n) :
    Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
  have hx4 : x ^ 4 = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hx_ge4 : 4 ≤ x := by
    by_contra hlt; push Not at hlt
    have : x ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ hlt hx_pos.le (by norm_num)
    norm_num at this
    linarith
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  have hlogn : Real.log (n : ℝ) = 4 * Real.log x := by
    rw [← hx4, Real.log_pow]; ring
  have hsq : x ^ 2 = Real.sqrt (n : ℝ) := by
    have h1 : (x ^ 2) ^ 2 = (n : ℝ) := by nlinarith [hx4]
    rw [← h1, Real.sqrt_sq (sq_nonneg x)]
  nlinarith

private lemma triangleFree_chromaticNumber_upper :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ, 256 ≤ n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
        ∀ k : ℕ, G.chromaticNumber = (k : ℕ∞) →
          (k : ℝ) ≤ C * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
  obtain ⟨γ, hγ_pos, _, hind⟩ := triangleFree_indepNum_sqrt_log
  refine ⟨4 / γ + 2, by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hγ_pos], ?_⟩
  intro n hn G htri k hχ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogn_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := log_le_sqrt_of_ge_256 hn
  set t : ℝ := Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
  set β : ℝ := (γ / 2) * Real.sqrt (Real.log (n : ℝ))
  have hβ_pos : 0 < β := by positivity
  have ht_ge_fourth : (n : ℝ) ^ (1 / 4 : ℝ) ≤ t := by
    have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn_pos]
      calc Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogn_le_sqrt (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_le_sqrt h1
  have hfourth_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h4
    norm_num at h4; exact h4
  have ht_ge4 : 4 ≤ t := hfourth_ge4.trans ht_ge_fourth
  -- Strong induction on m = S.card
  have hind_color : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      (G.induce (S : Set (Fin n))).Colorable (⌊(2 / β) * Real.sqrt (m : ℝ) + t + 1⌋₊) := by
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
        have hnn : (0 : ℝ) ≤ (2 / β) * Real.sqrt (m : ℝ) := by positivity
        linarith
      · push Not at hmt
        have hm2 : 2 ≤ m := by
          have : (4 : ℝ) < (m : ℝ) := ht_ge4.trans_lt hmt
          exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hlogm_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
          calc (1 / 4 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by
                rw [Real.log_rpow hn_pos]
            _ ≤ Real.log (m : ℝ) :=
                Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (ht_ge_fourth.trans hmt.le)
        have hsqrt_logm : (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (m : ℝ)) := by
          calc (1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ))
              = Real.sqrt ((1 / 4 : ℝ) * Real.log (n : ℝ)) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
                have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
                  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [this]
            _ ≤ Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_le_sqrt hlogm_ge
        have hind_S := hind (G.induce (S : Set (Fin n))) (cliqueFree_induce htri (S : Set (Fin n)))
          (by rw [hcardS]; exact hm2)
        rw [hcardS] at hind_S
        have hind_beta : β * Real.sqrt (m : ℝ) ≤ ((G.induce (S : Set (Fin n))).indepNum : ℝ) := by
          calc β * Real.sqrt (m : ℝ)
              = γ * (Real.sqrt (m : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)))) := by
                dsimp only [β]; ring
            _ ≤ γ * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (m : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ hγ_pos.le
                exact mul_le_mul_of_nonneg_left hsqrt_logm (Real.sqrt_nonneg _)
            _ = γ * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := by
                rw [← Real.sqrt_mul hm_pos.le]
            _ ≤ ((G.induce (S : Set (Fin n))).indepNum : ℝ) := hind_S
        obtain ⟨I_sub, hI_sub⟩ := (G.induce (S : Set (Fin n))).exists_isNIndepSet_indepNum
        let I : Finset (Fin n) := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
        have hI_sub_S : I ⊆ S := by
          intro x hx
          simp only [I, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := hx
          exact ha
        have hI_card : I.card = (G.induce (S : Set (Fin n))).indepNum := by
          simp [I, hI_sub.card_eq]
        have hI_indep : G.IsIndepSet (I : Set (Fin n)) := by
          intro x hx y hy hxy hadj
          simp only [I, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          exact hI_sub.1 ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
        have hI_pos : 0 < I.card := by
          have : (0 : ℝ) < (I.card : ℝ) := by
            rw [hI_card]
            exact lt_of_lt_of_le (mul_pos hβ_pos (Real.sqrt_pos.mpr hm_pos)) hind_beta
          exact_mod_cast this
        let S' : Finset (Fin n) := S \ I
        have hS'_card : S'.card = m - I.card := by
          rw [Finset.card_sdiff_of_subset hI_sub_S, hScard]
        have hS'_lt : S'.card < m := by omega
        have hcol' := ih S'.card hS'_lt S' rfl
        have hcol_ext := colorable_induce_of_indep_erase G S I hI_indep hcol'
        -- Lyapunov step: √m - √m' ≥ β / 2
        have hI_le_m : I.card ≤ m := by
          rw [← hScard]; exact Finset.card_le_card hI_sub_S
        have hm'_real : (S'.card : ℝ) + (I.card : ℝ) = (m : ℝ) := by
          have : S'.card + I.card = m := by omega
          exact_mod_cast this
        have hdiff_ge : β * Real.sqrt (m : ℝ) ≤ (m : ℝ) - (S'.card : ℝ) := by
          rw [← hI_card] at hind_beta; linarith
        have hsqrt_le : Real.sqrt (S'.card : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hS'_lt.le)
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt (S'.card : ℝ) := by
          linarith [Real.sqrt_pos.mpr hm_pos, Real.sqrt_nonneg (S'.card : ℝ)]
        have hmul_eq : (Real.sqrt (m : ℝ) - Real.sqrt (S'.card : ℝ)) *
            (Real.sqrt (m : ℝ) + Real.sqrt (S'.card : ℝ)) = (m : ℝ) - (S'.card : ℝ) := by
          nlinarith [Real.mul_self_sqrt hm_pos.le, Real.mul_self_sqrt (Nat.cast_nonneg S'.card)]
        have hsqrt_step : β / 2 ≤ Real.sqrt (m : ℝ) - Real.sqrt (S'.card : ℝ) := by
          have h1 : (β / 2) * (Real.sqrt (m : ℝ) + Real.sqrt (S'.card : ℝ)) ≤
              (Real.sqrt (m : ℝ) - Real.sqrt (S'.card : ℝ)) *
                (Real.sqrt (m : ℝ) + Real.sqrt (S'.card : ℝ)) := by
            rw [hmul_eq]
            calc (β / 2) * (Real.sqrt (m : ℝ) + Real.sqrt (S'.card : ℝ))
                ≤ (β / 2) * (2 * Real.sqrt (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = β * Real.sqrt (m : ℝ) := by ring
              _ ≤ (m : ℝ) - (S'.card : ℝ) := hdiff_ge
          exact le_of_mul_le_mul_right h1 hsum_pos
        have hpot_step : (2 / β) * Real.sqrt (S'.card : ℝ) + t + 1 + 1 ≤
            (2 / β) * Real.sqrt (m : ℝ) + t + 1 := by
          have h1 : (2 / β) * (β / 2) ≤ (2 / β) * (Real.sqrt (m : ℝ) - Real.sqrt (S'.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_step (by positivity)
          have h2 : (2 / β) * (β / 2) = 1 := by field_simp [hβ_pos.ne']
          linarith
        apply hcol_ext.mono
        have hnonneg : 0 ≤ (2 / β) * Real.sqrt (S'.card : ℝ) + t + 1 := by positivity
        have hfl_add : ⌊(2 / β) * Real.sqrt (S'.card : ℝ) + t + 1⌋₊ + 1 =
            ⌊(2 / β) * Real.sqrt (S'.card : ℝ) + t + 1 + 1⌋₊ := by
          rw [Nat.floor_add_one hnonneg]
        rw [hfl_add]
        exact Nat.floor_mono hpot_step
  have hcol_univ := hind_color n Finset.univ (by simp)
  have hcol_G : G.Colorable (⌊(2 / β) * Real.sqrt (n : ℝ) + t + 1⌋₊) := by
    obtain ⟨col⟩ := hcol_univ
    exact ⟨SimpleGraph.Coloring.mk (fun v => col ⟨v, Finset.mem_univ v⟩) (fun huv => col.valid huv)⟩
  have hχ_le : (k : ℕ∞) ≤ (⌊(2 / β) * Real.sqrt (n : ℝ) + t + 1⌋₊ : ℕ∞) := by
    rw [← hχ]
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_G
  have hk_nat : k ≤ ⌊(2 / β) * Real.sqrt (n : ℝ) + t + 1⌋₊ := by exact_mod_cast hχ_le
  have hk_real : (k : ℝ) ≤ (2 / β) * Real.sqrt (n : ℝ) + t + 1 :=
    (Nat.cast_le.mpr hk_nat).trans (Nat.floor_le (by positivity))
  have hterm : (2 / β) * Real.sqrt (n : ℝ) = (4 / γ) * t := by
    dsimp only [β, t]
    rw [Real.sqrt_div hn_pos.le]
    field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr hlogn_pos).ne']
    ring
  have h1_le_t : (1 : ℝ) ≤ t := by linarith
  linarith

/-! ### Part 4: Final Closure of `Erdos1013.erdos_1013.variants.graver_yackel` -/

/-- Certified closure of `Erdos1013.erdos_1013.variants.graver_yackel` (Graver–Yackel 1968):
`h3 k ≫ (log k / log (log k)) * k^2`. -/
theorem erdos_1013_graver_yackel :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      c * (Real.log k / Real.log (Real.log k)) * k ^ 2 ≤ (h3 k : ℝ) := by
  obtain ⟨C, hC1, hupper⟩ := triangleFree_chromaticNumber_upper
  have hC_pos : 0 < C := by linarith
  refine ⟨1 / C ^ 2, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨256, ?_⟩
  intro k hk
  have hne : {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = (k : ℕ∞)}.Nonempty := by
    obtain ⟨n, G, htri, hχ⟩ := exists_triangleFree_chromaticNumber_eq k (by omega)
    exact ⟨n, G, htri, hχ⟩
  have hmem := Nat.sInf_mem hne
  change ∃ G : SimpleGraph (Fin (h3 k)), G.CliqueFree 3 ∧ G.chromaticNumber = (k : ℕ∞) at hmem
  obtain ⟨G, htri, hχ⟩ := hmem
  -- k ≤ h3 k since G is (h3 k)-colorable
  have hk_le_n : k ≤ h3 k := by
    have hle : G.chromaticNumber ≤ (h3 k : ℕ∞) := by
      have := SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_card G)
      simpa using this
    rw [hχ] at hle
    exact_mod_cast hle
  have hn256 : 256 ≤ h3 k := hk.trans hk_le_n
  have hk_bound := hupper (h3 k) hn256 G htri k hχ
  have hn_pos : (0 : ℝ) < (h3 k : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (h3 k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h3 k))
  have hlogk_le_logn : Real.log (k : ℝ) ≤ Real.log (h3 k : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hk_le_n)
  -- Show 1 ≤ Real.log (Real.log k) for k ≥ 256 (since exp 3 = (exp 1)^3 < 2.72^3 < 256 ≤ k)
  have hexp3_lt : Real.exp 3 < (k : ℝ) := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hk256 : (256 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    norm_num at h2
    linarith
  have hlogk_gt3 : (3 : ℝ) < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hk_pos]; exact hexp3_lt
  have hloglogk_ge1 : (1 : ℝ) ≤ Real.log (Real.log (k : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- Square hk_bound: k^2 ≤ C^2 * (h3 k / log (h3 k))
  have hsq : (k : ℝ) ^ 2 ≤ C ^ 2 * ((h3 k : ℝ) / Real.log (h3 k : ℝ)) := by
    have h1 := pow_le_pow_left₀ hk_pos.le hk_bound 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hlogn_pos.le)] at h1
    exact h1
  have hinv : (1 / C ^ 2) * Real.log (h3 k : ℝ) * (k : ℝ) ^ 2 ≤ (h3 k : ℝ) := by
    have h1 : (k : ℝ) ^ 2 * Real.log (h3 k : ℝ) ≤ C ^ 2 * (h3 k : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hsq hlogn_pos.le
      have h3eq : C ^ 2 * ((h3 k : ℝ) / Real.log (h3 k : ℝ)) * Real.log (h3 k : ℝ) =
          C ^ 2 * (h3 k : ℝ) := by field_simp [hlogn_pos.ne']
      linarith
    have hC2_pos : 0 < C ^ 2 := by positivity
    rw [show (1 / C ^ 2) * Real.log (h3 k : ℝ) * (k : ℝ) ^ 2 =
        ((k : ℝ) ^ 2 * Real.log (h3 k : ℝ)) / C ^ 2 by ring]
    exact (div_le_iff₀ hC2_pos).mpr (by linarith)
  have hdiv_le : Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) :=
    div_le_self (by linarith) hloglogk_ge1
  calc (1 / C ^ 2) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) * (k : ℝ) ^ 2
      ≤ (1 / C ^ 2) * Real.log (k : ℝ) * (k : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ ≤ (1 / C ^ 2) * Real.log (h3 k : ℝ) * (k : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hlogk_le_logn (by positivity)
    _ ≤ (h3 k : ℝ) := hinv

#print axioms erdos_1013_graver_yackel

end LeanHarvest.Erdos1013GraverYackelBridge
