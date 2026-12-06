import OAI.Combinatorics.CliqueFree.Main

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos802` (Open Conjecture + 3 Variants)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/802.lean` & `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`):
  - `erdos_802` (`@[category research open, question, AMS 5]`, unlinked `sorry`)
  - `erdos_802.variants.r_eq_three` (`@[category research solved, AMS 5]`, `sorry`)
  - `erdos_802.variants.aeks` (`@[category research solved, AMS 5]`, `sorry`)
  - `erdos_802.variants.shearer` (`@[category research solved, AMS 5]`, `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/CliqueFree/Main.lean`):
  `OAI.CliqueFreeLog.logarithmic_independence_bound`

Note on environment: checked in Lean `v4.34.1` (Mathlib `d13f23b7...`, OpenAI's pinned environment;
target definitions and theorem statements ported verbatim from `v4.33.1`).
-/

namespace LeanHarvest.Erdos802Bridge

open Real Finset
open scoped Classical

/-- Verbatim definition from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`. -/
noncomputable def fcAverageDegree {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

/-- Interface transport: FormalConjectures' `ℚ`-valued degree-sum average degree equals
OpenAI's `ℝ`-valued edge-count average degree (via the handshaking lemma), handling `n = 0` cleanly. -/
lemma fcAverageDegree_eq_oai {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fcAverageDegree G : ℝ) = OAI.CliqueFreeLog.averageDegree G := by
  classical
  unfold fcAverageDegree OAI.CliqueFreeLog.averageDegree
  push_cast
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]
  congr 1
  congr 1
  congr 1
  congr 1
  ext e
  simp

/-- Elementary greedy independent-set bound for sparse graphs (`averageDegree < 2`):
vertices of degree `≤ 3` form > half the graph, and a maximal independent set inside them
has size `> n / 8`, hence `(1 / 8 : ℝ) * n ≤ G.indepNum`. -/
lemma sparse_indepNum_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : (fcAverageDegree G : ℝ) < 2) :
    (1 / 8 : ℝ) * (n : ℝ) ≤ (G.indepNum : ℝ) := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum_lt : (∑ v : Fin n, (G.degree v : ℝ)) < 2 * (n : ℝ) := by
    unfold fcAverageDegree at hd
    push_cast at hd
    rw [Fintype.card_fin] at hd
    exact (div_lt_iff₀ hn_pos).mp hd
  have hsum_nat : (∑ v : Fin n, G.degree v) < 2 * n := by
    exact_mod_cast hsum_lt
  let S : Finset (Fin n) := Finset.univ.filter fun v => G.degree v ≤ 3
  have hSc : 4 * Sᶜ.card ≤ ∑ v ∈ Sᶜ, G.degree v := by
    calc 4 * Sᶜ.card = ∑ _v ∈ Sᶜ, 4 := by simp [mul_comm]
      _ ≤ ∑ v ∈ Sᶜ, G.degree v := by
        apply Finset.sum_le_sum
        intro v hv
        simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
        omega
  have hSc_le : ∑ v ∈ Sᶜ, G.degree v ≤ ∑ v : Fin n, G.degree v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hSc_lt : 4 * Sᶜ.card < 2 * n := lt_of_le_of_lt (hSc.trans hSc_le) hsum_nat
  have hcard_add : S.card + Sᶜ.card = n := by
    simp [Finset.card_add_card_compl]
  have hS_big : n < 2 * S.card := by omega
  -- Pick a maximum-cardinality independent subset `I` of `S`
  let C : Finset (Finset (Fin n)) := S.powerset.filter fun I => G.IsIndepSet (I : Set (Fin n))
  have hC_ne : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C, SimpleGraph.IsIndepSet]
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image C Finset.card hC_ne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hI_mem
  obtain ⟨hI_sub, hI_indep⟩ := hI_mem
  -- Every vertex `u ∈ S` is in `I` or adjacent to some `v ∈ I`
  have hcover : S ⊆ I.biUnion (fun v => insert v (G.neighborFinset v)) := by
    intro u hu
    by_cases huI : u ∈ I
    · exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_insert_self u _⟩
    · by_contra hno
      -- Then `insert u I` is a strictly larger independent subset of `S`
      have h_ins_sub : insert u I ⊆ S := Finset.insert_subset hu hI_sub
      have h_ins_indep : G.IsIndepSet ((insert u I : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact hxy rfl
        · apply hno
          exact Finset.mem_biUnion.mpr ⟨y, hyI, Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hadj.symm)⟩
        · apply hno
          exact Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj)⟩
        · exact hI_indep hxI hyI hxy hadj
      have h_ins_C : insert u I ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨h_ins_sub, h_ins_indep⟩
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
        have hvS : v ∈ S := hI_sub hv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
        have h1 : (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
          Finset.card_insert_le _ _
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      _ = 4 * I.card := by simp [mul_comm]
  have hI_le_indep : I.card ≤ G.indepNum :=
    hI_indep.card_le_indepNum
  have hn_le : n ≤ 8 * G.indepNum := by omega
  have hn_le_r : (n : ℝ) ≤ 8 * (G.indepNum : ℝ) := by exact_mod_cast hn_le
  linarith

/-- Certified closure of `FormalConjectures.Erdos802.erdos_802` (`@[category research open]`). -/
theorem erdos_802 : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log (fcAverageDegree G : ℝ) / (fcAverageDegree G : ℝ)) * n ≤ G.indepNum := by
  classical
  intro r
  obtain ⟨c0, hc0_pos, hc0⟩ :=
    OAI.CliqueFreeLog.logarithmic_independence_bound (max r 4) (le_max_right r 4)
  refine ⟨min c0 (1 / 8), lt_min hc0_pos (by norm_num), ?_⟩
  intro n G hfree
  set d : ℝ := (fcAverageDegree G : ℝ) with hd_def
  by_cases hd2 : 2 ≤ d
  · have hfree' : G.CliqueFree (max r 4) := hfree.mono (le_max_left r 4)
    have hd_oai : 2 ≤ OAI.CliqueFreeLog.averageDegree G := by
      rwa [← fcAverageDegree_eq_oai G]
    have hmain := hc0 G hfree' hd_oai
    rw [← fcAverageDegree_eq_oai G, Fintype.card_fin] at hmain
    have hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
    have hfrac_nonneg : 0 ≤ Real.log d / d := div_nonneg hlog_nonneg (by linarith)
    have hstep : min c0 (1 / 8) * (Real.log d / d) * (n : ℝ) ≤
        c0 * (n : ℝ) * Real.log d / d := by
      have hmin : min c0 (1 / 8) ≤ c0 := min_le_left _ _
      have h1 : min c0 (1 / 8) * (Real.log d / d) * (n : ℝ) ≤ c0 * (Real.log d / d) * (n : ℝ) := by
        have hfac : 0 ≤ (Real.log d / d) * (n : ℝ) := mul_nonneg hfrac_nonneg (Nat.cast_nonneg n)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hmin hfac
      linarith [show c0 * (Real.log d / d) * (n : ℝ) = c0 * (n : ℝ) * Real.log d / d by ring]
    exact hstep.trans hmain
  · push Not at hd2
    by_cases hd1 : d ≤ 1
    · -- For `d = 0`, `log 0 / 0 = 0`; for `0 < d ≤ 1`, `log d ≤ 0`, so LHS ≤ 0 ≤ indepNum.
      have hfrac_le : Real.log d / d ≤ 0 := by
        by_cases hd0 : d ≤ 0
        · have hd_nonneg : 0 ≤ d := by
            rw [hd_def, fcAverageDegree_eq_oai]
            unfold OAI.CliqueFreeLog.averageDegree
            positivity
          have hdeq0 : d = 0 := le_antisymm hd0 hd_nonneg
          simp [hdeq0]
        · push Not at hd0
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hd0.le hd1) hd0.le
      have hc_pos : 0 ≤ min c0 (1 / 8) := le_of_lt (lt_min hc0_pos (by norm_num))
      have hlhs_le : min c0 (1 / 8) * (Real.log d / d) * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc_pos hfrac_le) (Nat.cast_nonneg n)
      exact hlhs_le.trans (Nat.cast_nonneg _)
    · push Not at hd1
      -- `1 < d < 2`: `log d / d ≤ 1` and `G.indepNum ≥ (1/8) * n`
      have hlog_le : Real.log d ≤ d := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < d)
        linarith
      have hfrac_le1 : Real.log d / d ≤ 1 := (div_le_one (by linarith : 0 < d)).mpr hlog_le
      have hsparse := sparse_indepNum_ge G hd2
      have hmin : min c0 (1 / 8) ≤ 1 / 8 := min_le_right _ _
      have hfrac_nn : 0 ≤ Real.log d / d := div_nonneg (Real.log_nonneg hd1.le) (by linarith)
      calc min c0 (1 / 8) * (Real.log d / d) * (n : ℝ)
          ≤ (1 / 8) * (Real.log d / d) * (n : ℝ) := by
            have hfac : 0 ≤ (Real.log d / d) * (n : ℝ) := mul_nonneg hfrac_nn (Nat.cast_nonneg n)
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hmin hfac
        _ ≤ (1 / 8) * 1 * (n : ℝ) := by
            have : (1 / 8 : ℝ) * (Real.log d / d) ≤ (1 / 8) * 1 :=
              mul_le_mul_of_nonneg_left hfrac_le1 (by norm_num)
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n)
        _ = (1 / 8 : ℝ) * (n : ℝ) := by ring
        _ ≤ (G.indepNum : ℝ) := hsparse

/-- Certified closure of `erdos_802.variants.r_eq_three` (AKS 1980). -/
theorem erdos_802_r_eq_three : ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 →
      c * (log (fcAverageDegree G : ℝ) / (fcAverageDegree G : ℝ)) * n ≤ G.indepNum :=
  erdos_802 3

/-- Certified closure of `erdos_802.variants.aeks` (AEKS 1981). -/
theorem erdos_802_aeks : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log (log ((fcAverageDegree G : ℝ) + 1)) / (fcAverageDegree G : ℝ)) * n ≤ G.indepNum := by
  classical
  intro r
  obtain ⟨c, hc_pos, hc⟩ := erdos_802 r
  refine ⟨c, hc_pos, ?_⟩
  intro n G hfree
  set d : ℝ := (fcAverageDegree G : ℝ) with hd_def
  by_cases hd0 : d ≤ 0
  · have hd_nn : 0 ≤ d := by
      rw [hd_def, fcAverageDegree_eq_oai]; unfold OAI.CliqueFreeLog.averageDegree; positivity
    have hdeq0 : d = 0 := le_antisymm hd0 hd_nn
    simp [hdeq0]
  · push Not at hd0
    have hlog1_pos : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
    have hlog1_le : Real.log (d + 1) ≤ d := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < d + 1)
      linarith
    have hll_le : Real.log (Real.log (d + 1)) ≤ Real.log d :=
      Real.log_le_log hlog1_pos hlog1_le
    have hdiv_le : Real.log (Real.log (d + 1)) / d ≤ Real.log d / d :=
      div_le_div_of_nonneg_right hll_le hd0.le
    have hstep : c * (Real.log (Real.log (d + 1)) / d) * (n : ℝ) ≤ c * (Real.log d / d) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le hc_pos.le) (Nat.cast_nonneg n)
    exact hstep.trans (hc n G hfree)

/-- Certified closure of `erdos_802.variants.shearer` (Shearer 1995). -/
theorem erdos_802_shearer : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r → 2 ≤ (fcAverageDegree G : ℝ) →
      c * (log (fcAverageDegree G : ℝ) / (log (log ((fcAverageDegree G : ℝ) + 1)) * (fcAverageDegree G : ℝ))) * n ≤
        G.indepNum := by
  classical
  intro r
  obtain ⟨c, hc_pos, hc⟩ := erdos_802 r
  have hlog3_gt1 : 1 < Real.log 3 := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  refine ⟨c * Real.log (Real.log 3), mul_pos hc_pos hll3_pos, ?_⟩
  intro n G hfree hd2
  set d : ℝ := (fcAverageDegree G : ℝ) with hd_def
  have hlog_ge : Real.log 3 ≤ Real.log (d + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hll_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (d + 1)) :=
    Real.log_le_log (by linarith) hlog_ge
  have hll_pos : 0 < Real.log (Real.log (d + 1)) := lt_of_lt_of_le hll3_pos hll_ge
  have hd_pos : 0 < d := by linarith
  have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hratio : Real.log (Real.log 3) / Real.log (Real.log (d + 1)) ≤ 1 :=
    (div_le_one hll_pos).mpr hll_ge
  have hrew : (c * Real.log (Real.log 3)) * (Real.log d / (Real.log (Real.log (d + 1)) * d)) * (n : ℝ) =
      (Real.log (Real.log 3) / Real.log (Real.log (d + 1))) * (c * (Real.log d / d) * (n : ℝ)) := by
    field_simp
  rw [hrew]
  have hrhs_nn : 0 ≤ c * (Real.log d / d) * (n : ℝ) :=
    mul_nonneg (mul_nonneg hc_pos.le (div_nonneg hlogd_nn hd_pos.le)) (Nat.cast_nonneg n)
  calc (Real.log (Real.log 3) / Real.log (Real.log (d + 1))) * (c * (Real.log d / d) * (n : ℝ))
      ≤ 1 * (c * (Real.log d / d) * (n : ℝ)) := mul_le_mul_of_nonneg_right hratio hrhs_nn
    _ = c * (Real.log d / d) * (n : ℝ) := one_mul _
    _ ≤ (G.indepNum : ℝ) := hc n G hfree

#print axioms erdos_802
#print axioms erdos_802_r_eq_three
#print axioms erdos_802_aeks
#print axioms erdos_802_shearer

end LeanHarvest.Erdos802Bridge
