import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth

/-!
# Bridge: PaperLib (`BoundedPrimeGaps.MaynardTao`) -> FormalConjectures/ErdosProblems/968

This file reproduces verbatim the definition `Erdos968.u` and the unlinked `research solved`
theorem statement `Erdos968.erdos_968.variants.infinite_decreasingTriples` from
`FormalConjectures/ErdosProblems/968.lean` (zero open PRs touching `infinite_decreasingTriples`;
PR `#7621` only touches the two Erdős–Prachar companion theorems!).

We deduce `{n | u n > u (n + 1) ∧ u (n + 1) > u (n + 2)}.Infinite` unconditionally from PaperLib's
Maynard–Tao bounded 3-prime cluster theorem `Nat.exists_bounded_prime_cluster (m := 3)` combined
with Mathlib's Chebyshev upper bound `Chebyshev.eventually_primeCounting_le`.

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Filter Real

namespace Erdos968

-- ============================================================================
-- Verbatim definition & theorem from FormalConjectures/ErdosProblems/968.lean
-- ============================================================================

noncomputable def u (n : ℕ) : ℝ :=
  (n.nth Nat.Prime : ℝ) / (n + 1)

/--
Erdős asked whether there are infinitely many solutions to `uₙ > uₙ₊₁ > uₙ₊₂`.

The answer is yes. Since `uₙ > uₙ₊₁` is equivalent to `pₙ₊₁ - pₙ < pₙ / n`, it suffices to have
infinitely many `n` with `pₙ₊₂ - pₙ` bounded, because `pₙ / n → ∞`. Maynard [Ma15] proved that
`liminf (pₙ₊₂ - pₙ) < ∞`.
-/
theorem erdos_968.variants.infinite_decreasingTriples :
    {n : ℕ | u n > u (n + 1) ∧ u (n + 1) > u (n + 2)}.Infinite := by
  obtain ⟨B, -, hB⟩ := Nat.exists_bounded_prime_cluster (m := 3) (by decide)
  have hnth_mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount_nth : ∀ k : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k := fun k =>
    hnth_mono.injective (Nat.nth_count (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k))
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one
  have hlog : ∀ᶠ x : ℝ in atTop, (Real.log 4 + 1) * (4 * (B : ℝ) + 4) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Ioi_mem_atTop _)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hcheb.and (hlog.and (eventually_ge_atTop (4 : ℝ))))
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  let M_thr := max (Nat.nth Nat.Prime (N₀ + 1) + 1) (max (⌈X₀⌉₊ + 1) 4)
  obtain ⟨x, hxM, hcard3⟩ := hB M_thr
  have hx_gt : Nat.nth Nat.Prime (N₀ + 1) < x :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hxM)
  have hx_ge_X0 : X₀ ≤ (x : ℝ) := by
    have h1 : ⌈X₀⌉₊ ≤ x := by
      have := (le_max_right _ _).trans hxM
      have := (le_max_left (⌈X₀⌉₊ + 1) 4).trans this
      omega
    exact (Nat.le_ceil X₀).trans (Nat.cast_le.mpr h1)
  let P_x := (Finset.Icc x (x + B)).filter Nat.Prime
  let n := Nat.count Nat.Prime x
  have hN₀_lt : N₀ < n := by
    have hle : N₀ + 1 ≤ n := by
      dsimp only [n]
      rw [← hcount_nth (N₀ + 1), Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hx_gt.le))
    omega
  have hmem_Px : ∀ j < 3, Nat.nth Nat.Prime (n + j) ∈ P_x := by
    intro j hj
    set q_j := Nat.nth Nat.Prime (n + j)
    have hq_j_pr : q_j.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + j)
    have hcnt_qj : Nat.count Nat.Prime q_j = n + j := hcount_nth (n + j)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq_j_pr⟩
    · by_contra! hlt_x
      have hsub : insert q_j ((Finset.range q_j).filter Nat.Prime) ⊆
          (Finset.range x).filter Nat.Prime := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw_r
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_x, hq_j_pr⟩
        · obtain ⟨hw_lt, hw_pr⟩ := Finset.mem_filter.mp hw_r
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hw_lt).trans hlt_x), hw_pr⟩
      have hnotMem : q_j ∉ (Finset.range q_j).filter Nat.Prime := fun hm =>
        Nat.lt_irrefl q_j (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotMem, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard
      omega
    · by_contra! hgt
      have hsub : ((Finset.range x).filter Nat.Prime) ∪ P_x ⊆
          (Finset.range q_j).filter Nat.Prime := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · obtain ⟨hw_lt, hw_pr⟩ := Finset.mem_filter.mp hw1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hw_lt).trans (by omega)), hw_pr⟩
        · obtain ⟨hw_Icc, hw_pr⟩ := Finset.mem_filter.mp hw2
          have hw_le := (Finset.mem_Icc.mp hw_Icc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hw_le hgt), hw_pr⟩
      have hdisj : Disjoint ((Finset.range x).filter Nat.Prime) P_x := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hw1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw2).1).1
        omega
      have hcard := Finset.card_le_card hsub
      have hcard3' : 3 ≤ P_x.card := hcard3
      rw [Finset.card_union_of_disjoint hdisj, ← Nat.count_eq_card_filter_range,
        ← Nat.count_eq_card_filter_range, hcnt_qj] at hcard
      omega
  have hp0_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem_Px 0 (by omega))).1
  have hp1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem_Px 1 (by omega))).1
  have hp2_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem_Px 2 (by omega))).1
  have hgap1 : (n + 1).nth Nat.Prime ≤ n.nth Nat.Prime + B := by
    have : n + 0 = n := by omega
    rw [this] at hp0_Icc
    omega
  have hgap2 : (n + 2).nth Nat.Prime ≤ (n + 1).nth Nat.Prime + B := by omega
  have hp0_ge_x : x ≤ n.nth Nat.Prime := by simpa using hp0_Icc.1
  have hp1_ge_x : x ≤ (n + 1).nth Nat.Prime := hp1_Icc.1
  have hX0_p := hX₀ (x : ℝ) hx_ge_X0
  obtain ⟨hpi_le, hlog_gt, hx4⟩ := hX0_p
  have hn_le_pi : (n : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
    have hle : n ≤ Nat.primeCounting x := by
      dsimp only [n]
      rw [Nat.primeCounting, Nat.primeCounting']
      exact Nat.count_monotone Nat.Prime (Nat.le_succ x)
    exact_mod_cast hle
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlog4_pos : 0 < Real.log 4 + 1 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hn_bound : ((n : ℝ) + 2) * (B : ℝ) < (x : ℝ) := by
    have hpi_x : (Nat.primeCounting x : ℝ) ≤ (Real.log 4 + 1) * (x : ℝ) / Real.log (x : ℝ) := by
      simpa [Nat.floor_natCast] using hpi_le
    have hdiv : (Real.log 4 + 1) / Real.log (x : ℝ) < 1 / (4 * (B : ℝ) + 4) := by
      rw [div_lt_div_iff₀ hlog_pos (by positivity)]
      linarith
    have hn_lt : (n : ℝ) < (x : ℝ) / (4 * (B : ℝ) + 4) := by
      calc (n : ℝ) ≤ (Nat.primeCounting x : ℝ) := hn_le_pi
        _ ≤ (Real.log 4 + 1) * (x : ℝ) / Real.log (x : ℝ) := hpi_x
        _ = ((Real.log 4 + 1) / Real.log (x : ℝ)) * (x : ℝ) := by ring
        _ < (1 / (4 * (B : ℝ) + 4)) * (x : ℝ) := mul_lt_mul_of_pos_right hdiv (by linarith)
        _ = (x : ℝ) / (4 * (B : ℝ) + 4) := by ring
    have h1 : (n : ℝ) * (4 * (B : ℝ) + 4) < (x : ℝ) := (lt_div_iff₀ (by positivity)).mp hn_lt
    have h2 : 4 * (B : ℝ) + 4 < (x : ℝ) := by
      have hlogx : Real.log (x : ℝ) < (x : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
      have hlog4_ge1 : 1 ≤ Real.log 4 + 1 := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith
      nlinarith
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  refine ⟨n, ⟨?_, ?_⟩, hN₀_lt⟩
  · change u (n + 1) < u n
    unfold u
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hgap1R : ((n + 1).nth Nat.Prime : ℝ) ≤ (n.nth Nat.Prime : ℝ) + (B : ℝ) := by
      exact_mod_cast hgap1
    have hp0R : (x : ℝ) ≤ (n.nth Nat.Prime : ℝ) := by exact_mod_cast hp0_ge_x
    push_cast
    nlinarith
  · change u (n + 2) < u (n + 1)
    unfold u
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hgap2R : ((n + 2).nth Nat.Prime : ℝ) ≤ ((n + 1).nth Nat.Prime : ℝ) + (B : ℝ) := by
      exact_mod_cast hgap2
    have hp1R : (x : ℝ) ≤ ((n + 1).nth Nat.Prime : ℝ) := by exact_mod_cast hp1_ge_x
    push_cast
    nlinarith

#print axioms erdos_968.variants.infinite_decreasingTriples

end Erdos968
