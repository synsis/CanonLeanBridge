import OAI.NumberTheory.PrimeGaps.Main

/-!
# Certified Cross-Repo Bridge: Closure of Westzynthius's Theorem in `FormalConjectures`

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`):
  1. `CramerConjecture.cramer_conjecture.variants.westzynthius`
     (`FormalConjectures/Wikipedia/CramerConjecture.lean#L137-L140`, `@[category research solved, AMS 11]`, unlinked `sorry`)
  2. `Erdos5.erdos_5.variants.westzynthius`
     (`FormalConjectures/ErdosProblems/5.lean#L103-L105`, `@[category research solved, AMS 11]`, unlinked `sorry`)

Target definitions (verbatim from `FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean#L29`
and `FormalConjectures/ErdosProblems/5.lean#L59`):
  - `primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime`
  - `normalizedGap (n : ℕ) : ℝ := primeGap n / Real.log n`

Upstream certified proof source (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/NumberTheory/PrimeGaps/Main.lean#L161-L164`):
  - `OAI.LargePrimeGaps.main` (positive-density large prime gaps; 0 `sorry`, 0 custom `axiom`)
-/

namespace LeanHarvest.WestzynthiusBridge

open Filter Real
open scoped Classical

/-- Verbatim from `FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean#L29`. -/
noncomputable def fcPrimeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- Verbatim from `FormalConjectures/ErdosProblems/5.lean#L59`. -/
noncomputable def fcNormalizedGap (n : ℕ) : ℝ :=
  (fcPrimeGap n : ℝ) / Real.log (n : ℝ)

/-- Off-by-one interface transport: for every `k : ℕ`, `OAI.LargePrimeGaps.prime (k + 1)`
equals `Nat.nth Nat.Prime k`. -/
lemma oai_prime_succ_eq_nth (k : ℕ) :
    OAI.LargePrimeGaps.prime (k + 1) = Nat.nth Nat.Prime k := by
  simp [OAI.LargePrimeGaps.prime]

/-- For every `k : ℕ`, `k ≤ Nat.nth Nat.Prime k` (strictly monotone `ℕ → ℕ` satisfies `id ≤ f`). -/
lemma le_nth_prime (k : ℕ) : k ≤ Nat.nth Nat.Prime k :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le k

/-- Positive density of `largeGapIndices C N` produces arbitrarily large 0-based indices `k ≥ K`
satisfying `C * log (p_k) < p_{k+1} - p_k`. -/
lemma exists_large_gap_ge (C : ℝ) (hC : 0 < C) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ C * Real.log (Nat.nth Nat.Prime k : ℝ) < (fcPrimeGap k : ℝ) := by
  obtain ⟨c, hc_pos, N0, hN0⟩ := OAI.LargePrimeGaps.main C hC
  -- Choose `N ≥ max N0 1` large enough that `(K : ℝ) < c * (N : ℝ)`
  obtain ⟨M, hM⟩ := exists_nat_gt ((K : ℝ) / c)
  let N : ℕ := max N0 (max M 1)
  have hN_ge0 : N0 ≤ N := le_max_left _ _
  have hN_geM : M ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hK_lt_cN : (K : ℝ) < c * (N : ℝ) := by
    have h1 : (K : ℝ) / c < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hN_geM)
    simpa [mul_comm] using (div_lt_iff₀ hc_pos).mp h1
  have hcard_ge : c * (N : ℝ) ≤ ((OAI.LargePrimeGaps.largeGapIndices C N).card : ℝ) :=
    hN0 N hN_ge0
  have hcard_gt_K : K < (OAI.LargePrimeGaps.largeGapIndices C N).card := by
    exact_mod_cast lt_of_lt_of_le hK_lt_cN hcard_ge
  -- Not all elements of `largeGapIndices C N ⊆ Icc 1 N` can be `≤ K`, since `card (Icc 1 K) = K`
  have hnot_sub : ¬ (OAI.LargePrimeGaps.largeGapIndices C N ⊆ Finset.Icc 1 K) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨m, hm_mem, hm_not⟩ := hnot_sub
  simp only [OAI.LargePrimeGaps.largeGapIndices, Finset.mem_filter, Finset.mem_Icc] at hm_mem
  obtain ⟨⟨hm1, _hmN⟩, hgap⟩ := hm_mem
  have hm_gt_K : K < m := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm_not
    omega
  -- Shift `m = k + 1` so `k ≥ K`
  refine ⟨m - 1, by omega, ?_⟩
  have hm_eq : m - 1 + 1 = m := by omega
  have hlt_p : Nat.nth Nat.Prime (m - 1) < Nat.nth Nat.Prime (m - 1 + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  have hgap' : C * Real.log (Nat.nth Nat.Prime (m - 1) : ℝ) <
      (Nat.nth Nat.Prime (m - 1 + 1) : ℝ) - (Nat.nth Nat.Prime (m - 1) : ℝ) := by
    simpa [OAI.LargePrimeGaps.prime, hm_eq] using hgap
  have hcast : (fcPrimeGap (m - 1) : ℝ) =
      (Nat.nth Nat.Prime (m - 1 + 1) : ℝ) - (Nat.nth Nat.Prime (m - 1) : ℝ) := by
    unfold fcPrimeGap
    rw [Nat.cast_sub hlt_p.le]
  linarith

/-- Certified closure of `CramerConjecture.cramer_conjecture.variants.westzynthius`. -/
theorem cramer_westzynthius (M : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (fcPrimeGap n : ℝ) := by
  rw [Filter.frequently_atTop]
  intro K
  let C : ℝ := max M 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨k, hk_ge, hk_gap⟩ := exists_large_gap_ge C hC_pos K
  refine ⟨k, hk_ge, ?_⟩
  have hp_ge2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime k).two_le
  have hlog_nn : 0 ≤ Real.log (Nat.nth Nat.Prime k : ℝ) :=
    Real.log_nonneg (by linarith)
  have hMC : M ≤ C := le_max_left M 1
  have hmul : M * Real.log (Nat.nth Nat.Prime k : ℝ) ≤ C * Real.log (Nat.nth Nat.Prime k : ℝ) :=
    mul_le_mul_of_nonneg_right hMC hlog_nn
  exact hmul.trans hk_gap.le

/-- Helper: for every threshold `C > 0` and lower bound `K ≥ 2`, there exists `k ≥ K` with
`C ≤ fcNormalizedGap k` (since `log p_k ≥ log k > 0`, no PNT is needed in this direction). -/
lemma exists_normalizedGap_ge (C : ℝ) (hC : 0 < C) (K : ℕ) :
    ∃ k : ℕ, max K 2 ≤ k ∧ C ≤ fcNormalizedGap k := by
  obtain ⟨k, hk_ge, hk_gap⟩ := exists_large_gap_ge C hC (max K 2)
  refine ⟨k, hk_ge, ?_⟩
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hle_p : (k : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast le_nth_prime k
  have hlog_le : Real.log (k : ℝ) ≤ Real.log (Nat.nth Nat.Prime k : ℝ) :=
    Real.log_le_log hk_pos hle_p
  have hC_logk : C * Real.log (k : ℝ) ≤ (fcPrimeGap k : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_le hC.le).trans hk_gap.le
  unfold fcNormalizedGap
  exact (le_div_iff₀ hlogk_pos).mpr hC_logk

/-- Certified closure of `Erdos5.erdos_5.variants.westzynthius`. -/
theorem erdos_5_westzynthius :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => fcNormalizedGap (n i)) atTop atTop := by
  let nextIdx : ℕ → ℕ → ℕ := fun i prev =>
    Classical.choose (exists_normalizedGap_ge ((i + 1 : ℕ) : ℝ) (by positivity) (prev + 1))
  let seq : ℕ → ℕ := Nat.rec
    (Classical.choose (exists_normalizedGap_ge 1 zero_lt_one 2))
    (fun i prev => nextIdx (i + 1) prev)
  have hstrict : StrictMono seq := strictMono_nat_of_lt_succ fun i => by
    have hs := (Classical.choose_spec
      (exists_normalizedGap_ge ((i + 1 + 1 : ℕ) : ℝ) (by positivity) (seq i + 1))).1
    have hle : seq i + 1 ≤ seq (i + 1) := (le_max_left _ _).trans hs
    omega
  have hge : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) ≤ fcNormalizedGap (seq i) := by
    intro i
    cases i with
    | zero =>
      simpa [seq] using (Classical.choose_spec (exists_normalizedGap_ge 1 zero_lt_one 2)).2
    | succ j =>
      simpa [seq, nextIdx] using (Classical.choose_spec
        (exists_normalizedGap_ge ((j + 1 + 1 : ℕ) : ℝ) (by positivity) (seq j + 1))).2
  have htend : Tendsto (fun i => fcNormalizedGap (seq i)) atTop atTop := by
    refine Filter.tendsto_atTop_mono hge ?_
    have hnat : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa [Nat.cast_add, Nat.cast_one] using hnat.atTop_add tendsto_const_nhds
  exact ⟨seq, hstrict, htend⟩

#print axioms cramer_westzynthius
#print axioms erdos_5_westzynthius

end LeanHarvest.WestzynthiusBridge
