import OAI.Combinatorics.CliqueFree.Main

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos802.erdos_802.variants.alon`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/802.lean` &
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`):
  - `Erdos802.erdos_802.variants.alon` (`@[category research solved, AMS 5]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/CliqueFree/Main.lean`):
  - `OAI.CliqueFreeLog.logarithmic_independence_bound`

Note: `erdos_802`, `.r_eq_three`, `.aeks`, and `.shearer` were already closed in
`CanonLeanBridge/proofs/Erdos802`. This standalone bridge closes the remaining 5th unlinked
theorem in `ErdosProblems/802.lean`: Alon's (1996) locally `(r - 2)`-colorable neighborhood variant.
-/

namespace LeanHarvest.Erdos802AlonBridge

open Real Finset
open scoped Classical

/-- Verbatim definition from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`. -/
noncomputable def fcAverageDegree {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

/-- Interface transport: `ℚ`-valued degree-sum average degree equals `ℝ`-valued edge-count
average degree (via handshaking). -/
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

/-- If every vertex neighborhood of `G` is `(r - 2)`-colorable (for `2 ≤ r`),
then `G` is `K_r`-free: any `r`-clique `s` contains a vertex `v` whose neighborhood
contains the `(r - 1)`-clique `s.erase v`, contradicting `(r - 2)`-colorability. -/
lemma cliqueFree_of_neighborSet_colorable {V : Type*} (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    (hcol : ∀ v, (G.induce (G.neighborSet v)).Colorable (r - 2)) :
    G.CliqueFree r := by
  intro s hs
  obtain ⟨hclique, hcard⟩ := hs
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hs_ne
  obtain ⟨col⟩ := hcol v
  let t : Finset (G.neighborSet v) :=
    (s.erase v).attach.map ⟨fun x => ⟨x.1, by
      have hx : x.1 ∈ s.erase v := x.2
      exact hclique hv (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm⟩,
      fun a b hab => Subtype.ext (Subtype.mk.inj hab)⟩
  have ht_card : t.card = r - 1 := by
    simp [t, Finset.card_erase_of_mem hv, hcard]
  have hcol_inj : Set.InjOn col (t : Set (G.neighborSet v)) := by
    intro a ha b hb hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have ha_s : a.1 ∈ s := by
      simp only [t, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at ha
      obtain ⟨⟨x, hx⟩, hxa⟩ := ha
      have : x = a.1 := congrArg Subtype.val hxa
      subst this
      exact Finset.mem_of_mem_erase hx
    have hb_s : b.1 ∈ s := by
      simp only [t, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at hb
      obtain ⟨⟨x, hx⟩, hxb⟩ := hb
      have : x = b.1 := congrArg Subtype.val hxb
      subst this
      exact Finset.mem_of_mem_erase hx
    have hadj : (G.induce (G.neighborSet v)).Adj a b := hclique ha_s hb_s hval_ne
    exact col.valid hadj hab
  have hcard_le : t.card ≤ Fintype.card (Fin (r - 2)) := by
    calc t.card = (t.image col).card := (Finset.card_image_of_injOn hcol_inj).symm
      _ ≤ (Finset.univ : Finset (Fin (r - 2))).card := Finset.card_le_univ _
      _ = Fintype.card (Fin (r - 2)) := Finset.card_univ
  rw [ht_card, Fintype.card_fin] at hcard_le
  omega

/-- If every vertex neighborhood is `0`-colorable, `G` has no edges, so its average degree is `0`. -/
lemma averageDegree_eq_zero_of_colorable_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hcol : ∀ v, (G.induce (G.neighborSet v)).Colorable 0) :
    fcAverageDegree G = 0 := by
  have hdeg0 : ∀ v : Fin n, G.degree v = 0 := by
    intro v
    obtain ⟨col⟩ := hcol v
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact Fin.elim0 (col ⟨w, (G.mem_neighborFinset v w).mp hw⟩)
  simp [fcAverageDegree, hdeg0]

/-- Elementary greedy independent-set bound for sparse graphs (`averageDegree < 2`). -/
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
  let C : Finset (Finset (Fin n)) := S.powerset.filter fun I => G.IsIndepSet (I : Set (Fin n))
  have hC_ne : C.Nonempty := ⟨∅, by simp [C, SimpleGraph.IsIndepSet]⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image C Finset.card hC_ne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hI_mem
  obtain ⟨hI_sub, hI_indep⟩ := hI_mem
  have hcover : S ⊆ I.biUnion (fun v => insert v (G.neighborFinset v)) := by
    intro u hu
    by_cases huI : u ∈ I
    · exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_insert_self u _⟩
    · by_contra hno
      have h_ins_sub : insert u I ⊆ S := Finset.insert_subset hu hI_sub
      have h_ins_indep : G.IsIndepSet ((insert u I : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact hxy rfl
        · apply hno
          exact Finset.mem_biUnion.mpr
            ⟨y, hyI, Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hadj.symm)⟩
        · apply hno
          exact Finset.mem_biUnion.mpr
            ⟨x, hxI, Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj)⟩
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
        have h2 : (G.neighborFinset v).card = G.degree v := rfl
        omega
      _ = 4 * I.card := by simp [mul_comm]
  have hI_le_indep : I.card ≤ G.indepNum := hI_indep.card_le_indepNum
  have hnat : n ≤ 8 * G.indepNum := by omega
  have hreal : (n : ℝ) ≤ 8 * (G.indepNum : ℝ) := by exact_mod_cast hnat
  linarith

/-- Certified closure of `Erdos802.erdos_802.variants.alon` (Alon 1996):
if every vertex neighborhood of `G` is `(r - 2)`-colorable, then `G` has an independent set
of size `≫_r (log d / d) * n`. -/
theorem erdos_802_alon : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (∀ v, (G.induce (G.neighborSet v)).Colorable (r - 2)) →
      c * (log (fcAverageDegree G : ℝ) / (fcAverageDegree G : ℝ)) * n ≤ G.indepNum := by
  intro r
  by_cases hr2 : r < 2
  · refine ⟨1, by norm_num, fun n G hcol => ?_⟩
    have hr0 : r - 2 = 0 := by omega
    rw [hr0] at hcol
    rw [averageDegree_eq_zero_of_colorable_zero G hcol]
    simp
  · have hr2' : 2 ≤ r := by omega
    obtain ⟨c₀, hc₀_pos, hmain⟩ :=
      OAI.CliqueFreeLog.logarithmic_independence_bound (max r 4) (le_max_right r 4)
    refine ⟨min c₀ (1 / 8), lt_min hc₀_pos (by norm_num), ?_⟩
    intro n G hcol
    have hfree : G.CliqueFree r := cliqueFree_of_neighborSet_colorable G hr2' hcol
    have hfree' : G.CliqueFree (max r 4) := hfree.mono (le_max_left r 4)
    set d : ℝ := (fcAverageDegree G : ℝ)
    have hd_eq : d = OAI.CliqueFreeLog.averageDegree G := fcAverageDegree_eq_oai G
    have hc_le_c₀ : min c₀ (1 / 8) ≤ c₀ := min_le_left _ _
    have hc_le_eighth : min c₀ (1 / 8) ≤ 1 / 8 := min_le_right _ _
    have hc_pos : 0 < min c₀ (1 / 8) := lt_min hc₀_pos (by norm_num)
    by_cases hd0 : d ≤ 0
    · have hnonneg : 0 ≤ d := by
        rw [hd_eq]; unfold OAI.CliqueFreeLog.averageDegree; positivity
      have hd_zero : d = 0 := le_antisymm hd0 hnonneg
      rw [hd_zero]; simp
    · push Not at hd0
      by_cases hd1 : d ≤ 1
      · have hlog_le : Real.log d ≤ 0 := Real.log_nonpos hd0.le hd1
        have hdiv_le : Real.log d / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_le hd0.le
        have hmul_le : min c₀ (1 / 8) * (Real.log d / d) * (n : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hdiv_le)
            (Nat.cast_nonneg n)
        exact hmul_le.trans (Nat.cast_nonneg G.indepNum)
      · push Not at hd1
        by_cases hd2 : d < 2
        · have hlog_le_d : Real.log d ≤ d := le_trans (Real.log_le_sub_one_of_pos hd0) (by linarith)
          have hdiv_le_one : Real.log d / d ≤ 1 := (div_le_one hd0).mpr hlog_le_d
          have hsparse := sparse_indepNum_ge G hd2
          have hstep1 : min c₀ (1 / 8) * (Real.log d / d) * (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) := by
            have h1 : min c₀ (1 / 8) * (Real.log d / d) ≤ min c₀ (1 / 8) * 1 :=
              mul_le_mul_of_nonneg_left hdiv_le_one hc_pos.le
            have h2 : min c₀ (1 / 8) * (Real.log d / d) ≤ 1 / 8 := by linarith
            exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
          exact hstep1.trans hsparse
        · push Not at hd2
          have hoai := hmain G hfree' (by rwa [← hd_eq])
          rw [Fintype.card_fin, ← hd_eq] at hoai
          have hlog_pos : 0 ≤ Real.log d := Real.log_nonneg hd1.le
          have hterm_nonneg : 0 ≤ (Real.log d / d) * (n : ℝ) := by positivity
          have hrearr : c₀ * (n : ℝ) * Real.log d / d = c₀ * (Real.log d / d) * (n : ℝ) := by ring
          rw [hrearr] at hoai
          have hmono : min c₀ (1 / 8) * (Real.log d / d) * (n : ℝ) ≤
              c₀ * (Real.log d / d) * (n : ℝ) := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc_le_c₀ hterm_nonneg
          exact hmono.trans hoai

end LeanHarvest.Erdos802AlonBridge

#print axioms LeanHarvest.Erdos802AlonBridge.erdos_802_alon
