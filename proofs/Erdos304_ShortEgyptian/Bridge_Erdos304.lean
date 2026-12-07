import OAI.NumberTheory.ShortEgyptian.Main

/-!
# Bridge: OAI/NumberTheory/ShortEgyptian -> FormalConjectures/ErdosProblems/304

This file reproduces verbatim the definitions and target statements from
`FormalConjectures/ErdosProblems/304.lean` and proves:
- `Erdos304.erdos_304.variants.upper_1950` (`[category research solved, AMS 11]`, **UNLINKED!**)
- `Erdos304.erdos_304.variants.upper_1985` (`[category research solved, AMS 11]`, **UNLINKED!**)
- `Erdos304.upper_bound` (`[category research solved, question, AMS 11]`)
- `Erdos304.erdos_304.variants.lower_1950` (`[category research solved, AMS 11]`)

Mathematical bridge:
1. Establish exact equivalence between `FormalConjectures`'s `Finset`-based `unitFractionExpressible` /
   `smallestCollection` / `smallestCollectionTo` and `OAI.ShortEgyptian`'s sorted-`List`-based
   `IsExpansion` / `minLength` / `maxMinLength` (via `List.toFinset` and `Finset.sort (· ≤ ·)`).
2. Derive `upper_bound` (`=O(log log b)`) and `lower_1950` (`log log b =O N(b)`) from
   `OAI.ShortEgyptian.main`.
3. Derive the two unlinked historical bounds `upper_1985` (`=O(√(log b))`) and `upper_1950`
   (`=O(log b / log log b)`) from `upper_bound` via elementary asymptotic comparison of
   `log (log b)` with `√(log b)` and `log b / log (log b)`.
-/

open Asymptotics Filter

namespace Erdos304

-- Verbatim definitions from FormalConjectures/ErdosProblems/304.lean

def unitFractionExpressible (a b : ℕ) : Set ℕ :=
  {k | ∃ s : Finset ℕ, s.card = k ∧ (∀ n ∈ s, n > 1) ∧ (a / b : ℚ) = ∑ n ∈ s, (n : ℚ)⁻¹}

noncomputable def smallestCollection (a b : ℕ) : ℕ := sInf (unitFractionExpressible a b)

noncomputable def smallestCollectionTo (b : ℕ) : ℕ :=
  sSup {smallestCollection a b | a ∈ Finset.Ico 1 b}

-- Bridge lemmas between FormalConjectures and OAI.ShortEgyptian

private lemma flatMap_cast_eq_map (l : List ℕ) :
    (l.flatMap fun a : ℕ => [(a : ℚ)]) = l.map (fun a : ℕ => (a : ℚ)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma unitFractionExpressible_eq_oai (a b : ℕ) :
    unitFractionExpressible a b =
      {k : ℕ | ∃ ns : List ℕ, OAI.ShortEgyptian.IsExpansion a b ns ∧ ns.length = k} := by
  ext k
  constructor
  · rintro ⟨s, hcard, hgt, hsum⟩
    refine ⟨s.sort (· ≤ ·), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp
        fun h => lt_of_le_of_ne h.1 h.2
    · intro n hn
      exact hgt n ((Finset.mem_sort (· ≤ ·)).mp hn)
    · have hnd : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
      have hto : (s.sort (· ≤ ·)).toFinset = s := by
        ext x
        simp
      have hlist : ((s.sort (· ≤ ·)).map (fun n : ℕ => (n : ℚ)⁻¹)).sum =
          ∑ n ∈ (s.sort (· ≤ ·)).toFinset, (n : ℚ)⁻¹ :=
        (List.sum_toFinset (fun n : ℕ => (n : ℚ)⁻¹) hnd).symm
      rw [hto] at hlist
      have hsum' : ((s.sort (· ≤ ·)).map (fun n : ℕ => (n : ℚ)⁻¹)).sum = (a : ℚ) / (b : ℚ) :=
        hlist.trans hsum.symm
      simpa [one_div, flatMap_cast_eq_map, List.map_map, Function.comp_def] using hsum'
    · rw [Finset.length_sort, hcard]
  · rintro ⟨ns, ⟨hpair, hge, hsum⟩, hlen⟩
    have hnodup : ns.Nodup := hpair.imp fun h => ne_of_lt h
    refine ⟨ns.toFinset, ?_, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup hnodup, hlen]
    · intro n hn
      exact hge n (List.mem_toFinset.mp hn)
    · rw [List.sum_toFinset _ hnodup]
      simpa [one_div, flatMap_cast_eq_map, List.map_map, Function.comp_def] using hsum.symm

private lemma smallestCollection_eq_minLength (a b : ℕ) :
    smallestCollection a b = OAI.ShortEgyptian.minLength a b := by
  dsimp [smallestCollection, OAI.ShortEgyptian.minLength]
  rw [unitFractionExpressible_eq_oai]

private lemma smallestCollectionTo_eq_maxMinLength (b : ℕ) :
    smallestCollectionTo b = OAI.ShortEgyptian.maxMinLength b := by
  dsimp [smallestCollectionTo, OAI.ShortEgyptian.maxMinLength]
  simp_rw [smallestCollection_eq_minLength]
  by_cases hb : (Finset.Ico 1 b).Nonempty
  · apply le_antisymm
    · apply csSup_le
      · obtain ⟨a, ha⟩ := hb
        exact ⟨OAI.ShortEgyptian.minLength a b, a, ha, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact Finset.le_sup (f := fun a => OAI.ShortEgyptian.minLength a b) ha
    · apply Finset.sup_le
      intro a ha
      apply le_csSup
      · refine ⟨(Finset.Ico 1 b).sup (fun a => OAI.ShortEgyptian.minLength a b), ?_⟩
        rintro _ ⟨a', ha', rfl⟩
        exact Finset.le_sup (f := fun a => OAI.ShortEgyptian.minLength a b) ha'
      · exact ⟨a, ha, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hb
    simp [hb]

-- Target theorems (verbatim signatures from FormalConjectures/ErdosProblems/304.lean)

theorem upper_bound :
    (fun b : ℕ => (smallestCollectionTo b : ℝ)) =O[atTop] (fun b : ℕ => Real.log (Real.log b)) := by
  obtain ⟨_, c₁, c₂, hc₁, hc₂, b₀, _, hbounds⟩ := OAI.ShortEgyptian.main
  rw [Asymptotics.isBigO_iff]
  refine ⟨c₂, ?_⟩
  filter_upwards [eventually_ge_atTop (max b₀ 3)] with b hb
  have hb0 : b₀ ≤ b := (le_max_left _ _).trans hb
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hb)
  have hlog_gt1 : (1 : ℝ) < Real.log (b : ℝ) := by
    have he : Real.exp 1 < (b : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hb3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (b : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (b : ℝ)) := Real.log_nonneg hlog_gt1.le
  rw [smallestCollectionTo_eq_maxMinLength, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hloglog_nonneg]
  exact (hbounds b hb0).2

theorem erdos_304.variants.lower_1950 :
    (fun b : ℕ => Real.log (Real.log b)) =O[atTop]
      (fun b => (smallestCollectionTo b : ℝ)) := by
  obtain ⟨_, c₁, c₂, hc₁, hc₂, b₀, _, hbounds⟩ := OAI.ShortEgyptian.main
  rw [Asymptotics.isBigO_iff]
  refine ⟨c₁⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop (max b₀ 3)] with b hb
  have hb0 : b₀ ≤ b := (le_max_left _ _).trans hb
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hb)
  have hlog_gt1 : (1 : ℝ) < Real.log (b : ℝ) := by
    have he : Real.exp 1 < (b : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hb3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (b : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (b : ℝ)) := Real.log_nonneg hlog_gt1.le
  rw [smallestCollectionTo_eq_maxMinLength, Real.norm_of_nonneg hloglog_nonneg,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hlow := (hbounds b hb0).1
  calc
    Real.log (Real.log (b : ℝ))
        = c₁⁻¹ * (c₁ * Real.log (Real.log (b : ℝ))) := by field_simp [hc₁.ne']
    _ ≤ c₁⁻¹ * (OAI.ShortEgyptian.maxMinLength b : ℝ) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc₁.le)

theorem erdos_304.variants.upper_1985 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.sqrt (Real.log b)) := by
  refine upper_bound.trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with b hb
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog_gt1 : (1 : ℝ) < Real.log (b : ℝ) := by
    have he : Real.exp 1 < (b : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hb3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (b : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (b : ℝ)) := Real.log_nonneg hlog_gt1.le
  rw [Real.norm_of_nonneg hloglog_nonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_pos : 0 < Real.sqrt (Real.log (b : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hlog_sq : Real.log (Real.log (b : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (b : ℝ))) := by
    have hsq : Real.sqrt (Real.log (b : ℝ)) ^ 2 = Real.log (b : ℝ) := Real.sq_sqrt (by linarith)
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    ring
  rw [hlog_sq]
  have hle : Real.log (Real.sqrt (Real.log (b : ℝ))) ≤ Real.sqrt (Real.log (b : ℝ)) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  linarith

theorem erdos_304.variants.upper_1950 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.log b / Real.log (Real.log b)) := by
  refine upper_bound.trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with b hb
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog_gt1 : (1 : ℝ) < Real.log (b : ℝ) := by
    have he : Real.exp 1 < (b : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hb3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (b : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  have hloglog_pos : 0 < Real.log (Real.log (b : ℝ)) := Real.log_pos hlog_gt1
  rw [Real.norm_of_nonneg hloglog_pos.le,
    Real.norm_of_nonneg (div_nonneg (by linarith) hloglog_pos.le)]
  have hsqrt_pos : 0 < Real.sqrt (Real.log (b : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hlog_le : Real.log (Real.log (b : ℝ)) ≤ 2 * Real.sqrt (Real.log (b : ℝ)) := by
    have hsq : Real.sqrt (Real.log (b : ℝ)) ^ 2 = Real.log (b : ℝ) := Real.sq_sqrt (by linarith)
    have h1 : Real.log (Real.log (b : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (b : ℝ))) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      ring
    rw [h1]
    have hle : Real.log (Real.sqrt (Real.log (b : ℝ))) ≤ Real.sqrt (Real.log (b : ℝ)) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    linarith
  have hsq_le : Real.log (Real.log (b : ℝ)) ^ 2 ≤ 4 * Real.log (b : ℝ) := by
    have hsq : (2 * Real.sqrt (Real.log (b : ℝ))) ^ 2 = 4 * Real.log (b : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    nlinarith [hlog_le, hsq, hloglog_pos]
  rw [mul_div_assoc', le_div_iff₀ hloglog_pos]
  nlinarith [hsq_le]

end Erdos304

#print axioms Erdos304.erdos_304.variants.upper_1950
#print axioms Erdos304.erdos_304.variants.upper_1985
#print axioms Erdos304.upper_bound
#print axioms Erdos304.erdos_304.variants.lower_1950
