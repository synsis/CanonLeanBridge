import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Verified Pure-Mathlib Proofs for `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`

Proves BOTH unlinked `research solved` theorems from
`FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean` (0 open PRs):
1. `Equidistribution.isAccumulationPoint_three_halves_pow_infinite`:
   `{x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite`
   (Vijayaraghavan 1940: if the set of accumulation points `T` were finite, then choosing `δ > 0`
   smaller than `1/6` of every nonzero `|2a - 3b - k|` over `a, b ∈ T`, `k ∈ [-5, 5]`, the relation
   `2 f(n+1) - 3 f(n) ∈ ℤ` forces `2 a_{n+1} - 3 a_n = 2 f(n+1) - 3 f(n)` and thus
   `Δ_{n+1} = (3/2) Δ_n` for all `n ≥ N`, forcing `Δ_N = 0` and contradicting injectivity of `f`.)
2. `Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow`:
   `¬ ∀ x : ℝ, Transcendental ℚ x → IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n)`
   (Cantor nested-interval construction with `q = (3/2)^8 = 6561/256`: builds an injective family
   `x : (ℕ → Bool) → ℝ` with `Int.fract (x s * (3/2)^(8*j)) ∈ [0, 1/10]` for all `j`; since
   `ℕ → Bool` is uncountable while algebraic numbers over `ℚ` are countable, some `x s` is
   transcendental over `ℚ`, yet along `n = 8 * N` the proportion of indices landing in `[11/100, 1]`
   is at most `7/8 < 89/100`, refuting equidistribution modulo 1.)
-/

open scoped Topology

/-- Verbatim from `FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`. -/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/-- Verbatim from `FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`. -/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

namespace Equidistribution

/-- Verbatim from `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`. -/
def IsAccumulationPoint (x : ℝ) (s : ℕ → ℝ) : Prop :=
  x ∈ closure (Set.range s \ {x})

section Helpers

/-- Verbatim helper from `Equidistribution.lean`: `(3/2)^n mod 1` takes pairwise distinct values. -/
private lemma fract_three_halves_pow_injective' :
    Function.Injective fun n : ℕ => Int.fract ((3 / 2 : ℝ) ^ n) := by
  intro n m hnm
  by_contra hne
  wlog hlt : m < n generalizing n m
  · exact this hnm.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) hne)
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hnm
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have key : ((3 : ℤ) ^ n - 3 ^ m * 2 ^ (n - m) : ℤ) = z * 2 ^ n := by
    have : ((3 : ℝ) ^ n - 3 ^ m * 2 ^ (n - m)) = z * 2 ^ n := by
      have hm : (2 : ℝ) ^ n = 2 ^ m * 2 ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have e1 : (3 / 2 : ℝ) ^ n * 2 ^ n = 3 ^ n := by
        rw [div_pow, div_mul_cancel₀ _ h2]
      have e2 : (3 / 2 : ℝ) ^ m * 2 ^ n = 3 ^ m * 2 ^ (n - m) := by
        rw [hm, ← mul_assoc, div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [← e1, ← e2, ← sub_mul, hz]
    exact_mod_cast this
  have hmod := congrArg (fun t : ℤ => (t : ZMod 2)) key
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hmod
  rw [show (2 : ZMod 2) = 0 from rfl, zero_pow (by omega), zero_pow (by omega),
    show (3 : ZMod 2) = 1 from rfl] at hmod
  simp at hmod

/-- The set of real algebraic numbers over `ℚ` is countable. -/
private lemma countable_isAlgebraic_rat : {y : ℝ | IsAlgebraic ℚ y}.Countable := by
  have hpoly_inj : Function.Injective
      (fun p : Polynomial ℚ => (List.range (p.natDegree + 1)).map p.coeff) := by
    intro p q h
    have hlen : p.natDegree = q.natDegree := by
      have := congrArg List.length h
      simp only [List.length_map, List.length_range] at this
      omega
    ext i
    by_cases hi : i < p.natDegree + 1
    · have hget := congrArg (fun l => l[i]?) h
      simp only [List.getElem?_map, List.getElem?_range hi,
        List.getElem?_range (hlen ▸ hi), Option.map_some, Option.some.injEq] at hget
      exact hget
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have : Countable (Polynomial ℚ) := Function.Injective.countable hpoly_inj
  have hsub : {y : ℝ | IsAlgebraic ℚ y} ⊆
      ⋃ p : {p : Polynomial ℚ // p ≠ 0}, {y : ℝ | Polynomial.aeval y p.1 = 0} := by
    rintro y ⟨p, hp0, hpy⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpy⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  have hmap_ne : p.1.map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h0
    apply p.2
    exact Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
      (by simpa using h0)
  have hfin : {y : ℝ | (p.1.map (algebraMap ℚ ℝ)).IsRoot y}.Finite :=
    (p.1.map (algebraMap ℚ ℝ)).roots.toFinset.finite_toSet.subset fun y hy => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
      exact hy
  refine hfin.countable.mono fun y hy => ?_
  change Polynomial.eval y (p.1.map (algebraMap ℚ ℝ)) = 0
  rw [Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hy

/-- Nested-interval integer sequence for `q = (3/2)^8` indexed by `s : ℕ → Bool`. -/
private noncomputable def cantorStep (s : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | j + 1 => ⌈((3 / 2 : ℝ) ^ 8) * (cantorStep s j : ℝ)⌉ + if s j then 1 else 0

private noncomputable def cantorLeft (s : ℕ → Bool) (j : ℕ) : ℝ :=
  (cantorStep s j : ℝ) / ((3 / 2 : ℝ) ^ 8) ^ j

private noncomputable def cantorRight (s : ℕ → Bool) (j : ℕ) : ℝ :=
  ((cantorStep s j : ℝ) + 1 / 10) / ((3 / 2 : ℝ) ^ 8) ^ j

private lemma q_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ 8 := by norm_num

private lemma q_ge_25 : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ 8 := by norm_num

private lemma cantorLeft_le_right (s : ℕ → Bool) (j : ℕ) :
    cantorLeft s j ≤ cantorRight s j := by
  dsimp only [cantorLeft, cantorRight]
  have hq : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ j := pow_pos q_pos j
  exact div_le_div_of_nonneg_right (by linarith) hq.le

private lemma cantorLeft_step_le (s : ℕ → Bool) (j : ℕ) :
    cantorLeft s j ≤ cantorLeft s (j + 1) := by
  dsimp only [cantorLeft]
  have hqj : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ j := pow_pos q_pos j
  have hq1 : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ (j + 1) := pow_pos q_pos (j + 1)
  rw [div_le_div_iff₀ hqj hq1, pow_succ ((3 / 2 : ℝ) ^ 8) j]
  have hceil : (3 / 2 : ℝ) ^ 8 * (cantorStep s j : ℝ) ≤ ⌈(3 / 2 : ℝ) ^ 8 * (cantorStep s j : ℝ)⌉ :=
    Int.le_ceil _
  have hbool : (0 : ℝ) ≤ ((if s j then (1 : ℤ) else 0) : ℤ) := by
    cases s j <;> norm_num
  have hstep : (cantorStep s (j + 1) : ℝ) =
      (⌈(3 / 2 : ℝ) ^ 8 * (cantorStep s j : ℝ)⌉ : ℝ) + ((if s j then (1 : ℤ) else 0) : ℤ) := by
    simp [cantorStep]
  nlinarith

private lemma cantorRight_step_le (s : ℕ → Bool) (j : ℕ) :
    cantorRight s (j + 1) ≤ cantorRight s j := by
  dsimp only [cantorRight]
  have hqj : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ j := pow_pos q_pos j
  have hq1 : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ (j + 1) := pow_pos q_pos (j + 1)
  rw [div_le_div_iff₀ hq1 hqj, pow_succ ((3 / 2 : ℝ) ^ 8) j]
  have hceil : (⌈(3 / 2 : ℝ) ^ 8 * (cantorStep s j : ℝ)⌉ : ℝ) <
      (3 / 2 : ℝ) ^ 8 * (cantorStep s j : ℝ) + 1 := Int.ceil_lt_add_one _
  have hbool : ((if s j then (1 : ℤ) else 0 : ℤ) : ℝ) ≤ 1 := by
    cases s j <;> norm_num
  have hstep : (cantorStep s (j + 1) : ℝ) =
      (⌈(3 / 2 : ℝ) ^ 8 * (cantorStep s j : ℝ)⌉ : ℝ) + ((if s j then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    simp [cantorStep]
  have hq : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ 8 := q_ge_25
  have hmain : (cantorStep s (j + 1) : ℝ) + 1 / 10 ≤
      ((cantorStep s j : ℝ) + 1 / 10) * (3 / 2 : ℝ) ^ 8 := by
    linarith
  nlinarith

private lemma cantorLeft_mono (s : ℕ → Bool) : Monotone (cantorLeft s) :=
  monotone_nat_of_le_succ (cantorLeft_step_le s)

private lemma cantorRight_anti (s : ℕ → Bool) : Antitone (cantorRight s) :=
  antitone_nat_of_succ_le (cantorRight_step_le s)

private lemma cantorLeft_le_cantorRight (s : ℕ → Bool) (i j : ℕ) :
    cantorLeft s i ≤ cantorRight s j := by
  calc cantorLeft s i ≤ cantorLeft s (max i j) := cantorLeft_mono s (le_max_left i j)
    _ ≤ cantorRight s (max i j) := cantorLeft_le_right s (max i j)
    _ ≤ cantorRight s j := cantorRight_anti s (le_max_right i j)

private noncomputable def cantorPoint (s : ℕ → Bool) : ℝ :=
  ⨆ j, cantorLeft s j

private lemma cantorLeft_le_point (s : ℕ → Bool) (j : ℕ) :
    cantorLeft s j ≤ cantorPoint s := by
  refine le_ciSup ?_ j
  exact ⟨cantorRight s 0, Set.forall_mem_range.mpr fun i => cantorLeft_le_cantorRight s i 0⟩

private lemma cantorPoint_le_right (s : ℕ → Bool) (j : ℕ) :
    cantorPoint s ≤ cantorRight s j :=
  ciSup_le fun i => cantorLeft_le_cantorRight s i j

private lemma cantorStep_eq_of_eq_lt {s₁ s₂ : ℕ → Bool} :
    ∀ n : ℕ, (∀ i < n, s₁ i = s₂ i) → cantorStep s₁ n = cantorStep s₂ n
  | 0, _ => rfl
  | n + 1, h => by
    have hprev : cantorStep s₁ n = cantorStep s₂ n :=
      cantorStep_eq_of_eq_lt n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn : s₁ n = s₂ n := h n (Nat.lt_succ_self n)
    simp [cantorStep, hprev, hn]

private lemma cantorPoint_injective : Function.Injective cantorPoint := by
  classical
  intro s₁ s₂ hEq
  by_contra hne
  have hex : ∃ n, s₁ n ≠ s₂ n := Function.ne_iff.mp hne
  let n₀ := Nat.find hex
  have hn₀_ne : s₁ n₀ ≠ s₂ n₀ := Nat.find_spec hex
  have hprev : cantorStep s₁ n₀ = cantorStep s₂ n₀ :=
    cantorStep_eq_of_eq_lt n₀ fun i hi => not_not.mp (Nat.find_min hex hi)
  have hsep : ∀ a b : ℕ → Bool,
      cantorStep a n₀ = cantorStep b n₀ → a n₀ = false → b n₀ = true →
      cantorPoint a < cantorPoint b := by
    intro a b hstep ha hb
    have hqpos : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ (n₀ + 1) := pow_pos q_pos (n₀ + 1)
    have hlt : cantorRight a (n₀ + 1) < cantorLeft b (n₀ + 1) := by
      dsimp only [cantorRight, cantorLeft]
      refine div_lt_div_of_pos_right ?_ hqpos
      simp [cantorStep, hstep, ha, hb]
      norm_num
    exact lt_of_le_of_lt (cantorPoint_le_right a (n₀ + 1))
      (lt_of_lt_of_le hlt (cantorLeft_le_point b (n₀ + 1)))
  cases h1 : s₁ n₀ <;> cases h2 : s₂ n₀
  · exact hn₀_ne (h1.trans h2.symm)
  · exact (ne_of_lt (hsep s₁ s₂ hprev h1 h2)) hEq
  · exact (ne_of_gt (hsep s₂ s₁ hprev.symm h2 h1)) hEq
  · exact hn₀_ne (h1.trans h2.symm)

private lemma not_countable_range_cantorPoint : ¬ (Set.range cantorPoint).Countable := by
  intro hc
  have hsurj : ∃ f : ℕ → ℕ → Bool, Function.Surjective f := by
    rw [Set.countable_iff_exists_surjective (Set.range_nonempty cantorPoint)] at hc
    obtain ⟨g, hg⟩ := hc
    choose inv hinv using fun n : ℕ => (g n).2
    refine ⟨inv, fun s => ?_⟩
    obtain ⟨n, hn⟩ := hg ⟨cantorPoint s, s, rfl⟩
    refine ⟨n, cantorPoint_injective ?_⟩
    have h1 : cantorPoint (inv n) = (g n : ℝ) := hinv n
    have h2 : (g n : ℝ) = cantorPoint s := congrArg Subtype.val hn
    exact h1.trans h2
  obtain ⟨f, hf⟩ := hsurj
  let diag : ℕ → Bool := fun n => !(f n n)
  obtain ⟨n, hn⟩ := hf diag
  have hnn : f n n = !(f n n) := congrFun hn n
  cases h : f n n <;> simp [h] at hnn

end Helpers

/-- Verbatim statement of `Equidistribution.isAccumulationPoint_three_halves_pow_infinite` from
`FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`. -/
theorem isAccumulationPoint_three_halves_pow_infinite :
    {x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite := by
  classical
  let f : ℕ → ℝ := fun n => Int.fract ((3 / 2 : ℝ) ^ n)
  intro hfin
  let T : Finset ℝ := hfin.toFinset
  let K : Finset ℤ := Finset.Icc (-5) 5
  let diffs : Finset ℝ :=
    ((T ×ˢ T ×ˢ K).image fun p => |2 * p.1 - 3 * p.2.1 - (p.2.2 : ℝ)| / 6).filter (0 < ·)
  let candidates : Finset ℝ := insert (1 / 10 : ℝ) diffs
  have hcand_ne : candidates.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := candidates.min' hcand_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ candidates := Finset.min'_mem candidates hcand_ne
    simp only [candidates, Finset.mem_insert] at hmem
    rcases hmem with h0 | h0
    · rw [h0]; norm_num
    · exact (Finset.mem_filter.mp h0).2
  have hδ_gap : ∀ a ∈ T, ∀ b ∈ T, ∀ k ∈ K,
      |2 * a - 3 * b - (k : ℝ)| < 5 * δ → 2 * a - 3 * b - (k : ℝ) = 0 := by
    intro a ha b hb k hk hlt
    by_contra hne
    have hpos : 0 < |2 * a - 3 * b - (k : ℝ)| / 6 := by
      have : 0 < |2 * a - 3 * b - (k : ℝ)| := abs_pos.mpr hne
      linarith
    have hmem_d : |2 * a - 3 * b - (k : ℝ)| / 6 ∈ diffs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b, k), ?_, rfl⟩, hpos⟩
      exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hk⟩⟩
    have hle : δ ≤ |2 * a - 3 * b - (k : ℝ)| / 6 :=
      Finset.min'_le candidates _ (Finset.mem_insert_of_mem hmem_d)
    linarith
  -- Claim 1: eventually every f n is within δ of some point of T
  have hev : ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ T, |f n - a| < δ := by
    by_contra hnot
    push Not at hnot
    let B : Set ℕ := {n | ∀ a ∈ T, δ ≤ |f n - a|}
    have hB_inf : B.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun m => ?_
      obtain ⟨n, hn, hfar⟩ := hnot (m + 1)
      exact ⟨n, hfar, by omega⟩
    have hfB_inf : (f '' B).Infinite := hB_inf.image fract_three_halves_pow_injective'.injOn
    have hfB_sub : f '' B ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨n, -, rfl⟩
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨x, -, hx_acc⟩ := hfB_inf.exists_accPt_of_subset_isCompact isCompact_Icc hfB_sub
    have hx_mem_T : x ∈ T := by
      rw [Set.Finite.mem_toFinset]
      have hx_cl : x ∈ closure (f '' B \ {x}) :=
        mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hx_acc)
      refine closure_mono ?_ hx_cl
      exact Set.sdiff_subset_sdiff_left (Set.image_subset_range f B)
    have hx_cl : x ∈ closure (f '' B \ {x}) :=
      mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hx_acc)
    obtain ⟨y, hy_ball, ⟨n, hnB, rfl⟩, -⟩ :=
      mem_closure_iff_nhds.mp hx_cl (Metric.ball x δ) (Metric.ball_mem_nhds x hδ_pos)
    have hfar : δ ≤ |f n - x| := hnB x hx_mem_T
    have hnear : |f n - x| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
    linarith
  obtain ⟨N, hN⟩ := hev
  let a : ℕ → ℝ := fun n => if h : N ≤ n then Classical.choose (hN n h) else 0
  have ha_mem : ∀ n ≥ N, a n ∈ T := fun n hn => by
    simp only [a, hn, ↓reduceDIte]
    exact (Classical.choose_spec (hN n hn)).1
  have ha_near : ∀ n ≥ N, |f n - a n| < δ := fun n hn => by
    simp only [a, hn, ↓reduceDIte]
    exact (Classical.choose_spec (hN n hn)).2
  let Δ : ℕ → ℝ := fun n => f n - a n
  have hΔ_step : ∀ n ≥ N, Δ (n + 1) = (3 / 2 : ℝ) * Δ n := by
    intro n hn
    have hn1 : N ≤ n + 1 := by omega
    let m : ℤ := 3 * ⌊(3 / 2 : ℝ) ^ n⌋ - 2 * ⌊(3 / 2 : ℝ) ^ (n + 1)⌋
    have hf_rel : 2 * f (n + 1) - 3 * f n = (m : ℝ) := by
      dsimp only [f, m]
      rw [Int.fract, Int.fract]
      have hpow : 2 * (3 / 2 : ℝ) ^ (n + 1) = 3 * (3 / 2 : ℝ) ^ n := by
        rw [pow_succ]; ring
      push_cast
      linarith
    have hm_mem : m ∈ K := by
      have hf0 : 0 ≤ f n ∧ f n < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hf1 : 0 ≤ f (n + 1) ∧ f (n + 1) < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hm_lo : (-5 : ℝ) ≤ (m : ℝ) := by linarith
      have hm_hi : (m : ℝ) ≤ 5 := by linarith
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact_mod_cast hm_lo
      · exact_mod_cast hm_hi
    have hdiff_small : |2 * a (n + 1) - 3 * a n - (m : ℝ)| < 5 * δ := by
      have hid : 2 * a (n + 1) - 3 * a n - (m : ℝ) = 3 * Δ n - 2 * Δ (n + 1) := by
        dsimp only [Δ]; linarith
      rw [hid]
      have htri : |3 * Δ n - 2 * Δ (n + 1)| ≤ 3 * |Δ n| + 2 * |Δ (n + 1)| := by
        calc |3 * Δ n - 2 * Δ (n + 1)|
            = |3 * Δ n + (-(2 * Δ (n + 1)))| := by ring_nf
          _ ≤ |3 * Δ n| + |-(2 * Δ (n + 1))| := abs_add_le _ _
          _ = 3 * |Δ n| + 2 * |Δ (n + 1)| := by
                rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Δ n| < δ := ha_near n hn
      have h2 : |Δ (n + 1)| < δ := ha_near (n + 1) hn1
      linarith
    have ha_rel : 2 * a (n + 1) - 3 * a n - (m : ℝ) = 0 :=
      hδ_gap (a (n + 1)) (ha_mem (n + 1) hn1) (a n) (ha_mem n hn) m hm_mem hdiff_small
    dsimp only [Δ]
    linarith
  have hΔ_pow : ∀ k : ℕ, Δ (N + k) = (3 / 2 : ℝ) ^ k * Δ N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, hΔ_step (N + k) (by omega), ih, pow_succ']
      ring
  have hΔ_zero : Δ N = 0 := by
    by_contra hne
    have hpos : 0 < |Δ N| := abs_pos.mpr hne
    have htend : Filter.atTop.Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k) Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨k, hk⟩ := (htend.eventually (Filter.eventually_gt_atTop (δ / |Δ N|))).exists
    have hgt : δ < |Δ (N + k)| := by
      rw [hΔ_pow k, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ k)]
      exact (div_lt_iff₀ hpos).mp hk
    have hlt : |Δ (N + k)| < δ := ha_near (N + k) (by omega)
    linarith
  have hrange_sub : Set.range (fun k : ℕ => f (N + k)) ⊆ (T : Set ℝ) := by
    rintro _ ⟨k, rfl⟩
    have hfk : f (N + k) = a (N + k) := by
      have h0 : Δ (N + k) = 0 := by rw [hΔ_pow k, hΔ_zero, mul_zero]
      dsimp only [Δ] at h0
      linarith
    dsimp only
    rw [hfk]
    exact Finset.mem_coe.mpr (ha_mem (N + k) (by omega))
  have hrange_inf : (Set.range (fun k : ℕ => f (N + k))).Infinite := by
    refine Set.infinite_range_of_injective fun k₁ k₂ h => ?_
    have := fract_three_halves_pow_injective' h
    omega
  exact hrange_inf (T.finite_toSet.subset hrange_sub)

/-- Verbatim statement of `Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow`
from `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`. -/
theorem isEquidistributedModuloOne_transcendental_three_halves_pow :
    ¬ ∀ x : ℝ, Transcendental ℚ x →
      IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n) := by
  intro hall
  -- Pick a transcendental Cantor point x = cantorPoint s
  have hex : ∃ s : ℕ → Bool, Transcendental ℚ (cantorPoint s) := by
    by_contra hnot
    push Not at hnot
    have hsub : Set.range cantorPoint ⊆ {y : ℝ | IsAlgebraic ℚ y} := by
      rintro _ ⟨s, rfl⟩
      exact not_not.mp (hnot s)
    exact not_countable_range_cantorPoint (countable_isAlgebraic_rat.mono hsub)
  obtain ⟨s, hs_trans⟩ := hex
  have hEq := hall (cantorPoint s) hs_trans
  -- Every index n = 8 * j satisfies Int.fract (cantorPoint s * (3/2)^(8*j)) ≤ 1/10
  have hfract_small : ∀ j : ℕ, Int.fract (cantorPoint s * (3 / 2 : ℝ) ^ (8 * j)) ≤ 1 / 10 := by
    intro j
    have hqj : (0 : ℝ) < ((3 / 2 : ℝ) ^ 8) ^ j := pow_pos q_pos j
    have hlo : (cantorStep s j : ℝ) ≤ cantorPoint s * ((3 / 2 : ℝ) ^ 8) ^ j := by
      have h1 := cantorLeft_le_point s j
      dsimp only [cantorLeft] at h1
      exact (div_le_iff₀ hqj).mp h1
    have hhi : cantorPoint s * ((3 / 2 : ℝ) ^ 8) ^ j ≤ (cantorStep s j : ℝ) + 1 / 10 := by
      have h1 := cantorPoint_le_right s j
      dsimp only [cantorRight] at h1
      exact (le_div_iff₀ hqj).mp h1
    have hpow : (3 / 2 : ℝ) ^ (8 * j) = ((3 / 2 : ℝ) ^ 8) ^ j := pow_mul (3 / 2 : ℝ) 8 j
    rw [hpow]
    have hfl : ⌊cantorPoint s * ((3 / 2 : ℝ) ^ 8) ^ j⌋ = cantorStep s j := by
      rw [Int.floor_eq_iff]
      exact ⟨hlo, by linarith⟩
    rw [Int.fract, hfl]
    linarith
  -- Apply equidistribution on [11/100, 1] ⊆ [0, 1], whose length is 89/100 > 7/8
  have hlim := hEq (11 / 100) 1 (by norm_num) (Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [show ((1 : ℝ) - 11 / 100) / (1 - 0) = (89 / 100 : ℝ) by norm_num] at hlim
  -- Restrict to the subsequence n = 8 * N
  have hsub_tend : Filter.atTop.Tendsto (fun N : ℕ => 8 * N) Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have hlim8 := hlim.comp hsub_tend
  -- For every N ≥ 1, the proportion of m < 8 * N landing in [11/100, 1] is ≤ 7/8
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.range (8 * N)).filter fun m =>
          Int.fract (cantorPoint s * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (11 / 100) 1).card : ℝ) /
        ((8 * N : ℕ) : ℝ) ≤ 7 / 8 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    let good := (Finset.range (8 * N)).filter fun m =>
      Int.fract (cantorPoint s * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (11 / 100) 1
    let bad := (Finset.range N).image (fun j => 8 * j)
    have hbad_sub : bad ⊆ Finset.range (8 * N) := by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range] at hj ⊢
      omega
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro m hmg hmb
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hmb
      have hm_in := (Finset.mem_filter.mp hmg).2.1
      have hm_sm := hfract_small j
      linarith
    have hcard_union : (good ∪ bad).card ≤ (Finset.range (8 * N)).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hbad_sub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hcard_union
    have hbad_card : bad.card = N := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by omega), Finset.card_range]
    have hgood_le : good.card ≤ 7 * N := by omega
    have h8N_pos : (0 : ℝ) < ((8 * N : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h8N_pos]
    have hgoodR : (good.card : ℝ) ≤ 7 * (N : ℝ) := by exact_mod_cast hgood_le
    push_cast
    linarith
  have hle : (89 / 100 : ℝ) ≤ 7 / 8 := le_of_tendsto hlim8 hbound
  norm_num at hle

end Equidistribution

#print axioms Equidistribution.isAccumulationPoint_three_halves_pow_infinite
#print axioms Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow
