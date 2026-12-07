import Papers.arxiv_2201_05704.MainBound

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Erdos36` (2 Unlinked Lower Bounds)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/36.lean`, lines 38–316;
both targets are **100% UNLINKED `sorry`**, zero `formal_proof` links, and ZERO conflicting open
PRs — open PRs #9297 and #9330 only touch `erdos_36.variants.lower` and `erdos_36.variants.upper`):

1. `Erdos36.minimum_overlap.variants.lower.white_2022` (`@[category research solved, AMS 5 11]`):
   `0.379005 ≤ atTop.liminf MinOverlapQuotient`

2. `Erdos36.minimum_overlap.variants.lower.haugland_1996` (`@[category research solved, AMS 5 11]`):
   `(4 - 15 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) < atTop.liminf MinOverlapQuotient`

Source certified proof (`google-deepmind/formal-papers-2022`,
SHA `52d0e0da7256318b16298f175e93b54a529e2bbd`,
`arxiv/2201.05704/Papers/arxiv_2201_05704/MainBound.lean`, lines 1349 & 1376,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  - `Papers.arxiv_2201_05704.theorem_one_overlapSupNorm`
  - `Papers.arxiv_2201_05704.sqrt_four_sub_sqrt_fifteen_lt_theorem_one_bound`
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).

## Mathematical Bridge Provided Here

`Papers.arxiv_2201_05704.theorem_one_overlapSupNorm` establishes `0.379005 ≤ overlapSupNorm f` for
every continuous admissible density `f : ℝ → ℝ` on `[-1, 1]`. To bridge this to the discrete
minimum overlap `M(n)` of `FormalConjectures/ErdosProblems/36.lean`, we prove the exact
step-function embedding:

1. For any `n ≥ 1` and any balanced partition `(A, B)` of `Finset.Icc (1 : ℤ) (2 * n)`, partition
   `[-1, 1)` into `2 * n` half-open bins `bin n j = [-1 + (j - 1) / n, -1 + j / n)` and set
   `stepA n A := ∑ a ∈ A, 1_{bin n a}` and `stepB n B := ∑ b ∈ B, 1_{bin n b}`.
2. We prove `IsAdmissibleDensity (stepA n A)` and that `complementaryDensity (stepA n A)` agrees
   a.e. with `stepB n B` (differing only at the single endpoint `t = 1`).
3. For every shift `x ∈ ℝ`, writing `n * x = k + θ` with `k = ⌊n * x⌋ : ℤ` and `θ ∈ [0, 1)`,
   each pair `(a, b) ∈ A × B` has intersection length `(1 - θ) / n` when `b - a = k`, `θ / n` when
   `b - a = k + 1`, and `0` otherwise. Summing over `A × B` yields the exact piecewise-linear
   identity:
     `overlapFunction (stepA n A) x = ((1 - θ) * Overlap A B (-k) + θ * Overlap A B (-(k + 1))) / n`
     `≤ (MaxOverlap A B : ℝ) / n`.
4. Combining with `theorem_one_overlapSupNorm` gives `0.379005 ≤ (MaxOverlap A B : ℝ) / n` for
   every balanced partition `(A, B)`, hence `0.379005 ≤ MinOverlapQuotient n` for every `n ≥ 1`,
   closing both `white_2022` and `haugland_1996` upon taking `atTop.liminf`.
-/

namespace LeanHarvest.Erdos36Bridge

open Filter MeasureTheory
open Papers.arxiv_2201_05704

/-- Verbatim from `FormalConjectures/ErdosProblems/36.lean`. -/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A ×ˢ B).filter <| fun (a, b) => a - b = k).card

/-- Verbatim from `FormalConjectures/ErdosProblems/36.lean`. -/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/-- Verbatim from `FormalConjectures/ErdosProblems/36.lean`. -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- Verbatim from `FormalConjectures/ErdosProblems/36.lean`. -/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

private lemma overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    exact Prod.ext h (by omega)

private lemma overlap_le_maxOverlap (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ MaxOverlap A B := by
  refine le_ciSup ⟨A.card, ?_⟩ k
  rintro _ ⟨j, rfl⟩
  exact overlap_le_card_left A B j

/-- The `j`-th half-open bin `[-1 + (j - 1) / n, -1 + j / n)` in `[-1, 1)`. -/
private noncomputable def bin (n : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico (-1 + ((j - 1 : ℤ) : ℝ) / (n : ℝ)) (-1 + (j : ℝ) / (n : ℝ))

/-- Step function equal to `1` on bins `bin n a` for `a ∈ S` and `0` elsewhere. -/
private noncomputable def stepFun (n : ℕ) (S : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ j ∈ S, Set.indicator (bin n j) (fun _ => (1 : ℝ)) t

private lemma pairwiseDisjoint_bin {n : ℕ} (hn : 0 < n) :
    Set.PairwiseDisjoint (Set.univ : Set ℤ) (bin n) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hti with ⟨hi1, hi2⟩
  rcases htj with ⟨hj1, hj2⟩
  have hlt1 : ((i - 1 : ℤ) : ℝ) < (j : ℝ) := by
    have : ((i - 1 : ℤ) : ℝ) / (n : ℝ) < (j : ℝ) / (n : ℝ) := by linarith
    exact (div_lt_div_iff_of_pos_right hnR).mp this
  have hlt2 : ((j - 1 : ℤ) : ℝ) < (i : ℝ) := by
    have : ((j - 1 : ℤ) : ℝ) / (n : ℝ) < (i : ℝ) / (n : ℝ) := by linarith
    exact (div_lt_div_iff_of_pos_right hnR).mp this
  have h1 : i - 1 < j := by exact_mod_cast hlt1
  have h2 : j - 1 < i := by exact_mod_cast hlt2
  omega

private lemma measurable_stepFun (n : ℕ) (S : Finset ℤ) : Measurable (stepFun n S) := by
  unfold stepFun
  exact Finset.measurable_sum S fun j _ => measurable_const.indicator measurableSet_Ico

private lemma stepFun_mem_Icc {n : ℕ} (hn : 0 < n) (S : Finset ℤ) (t : ℝ) :
    stepFun n S t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stepFun
  constructor
  · exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · by_cases hex : ∃ j ∈ S, t ∈ bin n j
    · obtain ⟨j₀, hj₀S, hj₀t⟩ := hex
      have hsum : ∑ j ∈ S, Set.indicator (bin n j) (fun _ => (1 : ℝ)) t = 1 := by
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀t _
        · intro j _ hne
          have hdisj := pairwiseDisjoint_bin hn (Set.mem_univ j) (Set.mem_univ j₀) hne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hj₀t) _
        · intro hnot; exact absurd hj₀S hnot
      linarith
    · push Not at hex
      have hsum : ∑ j ∈ S, Set.indicator (bin n j) (fun _ => (1 : ℝ)) t = 0 :=
        Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _
      linarith

private lemma bin_subset_Ico {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) (2 * n)) :
    bin n j ⊆ Set.Ico (-1 : ℝ) 1 := by
  intro t ht
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  rcases ht with ⟨ht1, ht2⟩
  have h0 : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) / (n : ℝ) := by
    refine div_nonneg ?_ hnR.le
    exact_mod_cast (by omega : (0 : ℤ) ≤ j - 1)
  have h2 : (j : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hnR]
    exact_mod_cast (by omega : j ≤ 2 * (n : ℤ))
  exact ⟨by linarith, by linarith⟩

private lemma exists_bin_of_mem_Ico {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    ∃ j ∈ Finset.Icc (1 : ℤ) (2 * n), t ∈ bin n j := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases ht with ⟨ht1, ht2⟩
  let m : ℤ := ⌊(n : ℝ) * (t + 1)⌋
  have hm_le : (m : ℝ) ≤ (n : ℝ) * (t + 1) := Int.floor_le _
  have hm_gt : (n : ℝ) * (t + 1) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr (by nlinarith)
  have hm_lt : m < 2 * (n : ℤ) := by
    have hltR : (m : ℝ) < ((2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast hltR
  refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · have : ((m + 1 - 1 : ℤ) : ℝ) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by push_cast; ring
    rw [this, le_iff_eq_or_lt]
    have hdiv : (m : ℝ) / (n : ℝ) ≤ t + 1 := (div_le_iff₀ hnR).mpr (by linarith)
    rcases eq_or_lt_of_le hdiv with heq | hlt
    · left; linarith
    · right; linarith
  · have hdiv : t + 1 < ((m + 1 : ℤ) : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hnR]; push_cast; linarith
    linarith

private lemma stepFun_add_eq_one_on_Ico {n : ℕ} (hn : 0 < n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    stepFun n A t + stepFun n B t = 1 := by
  unfold stepFun
  rw [← Finset.sum_union hdisj, hunion]
  obtain ⟨j₀, hj₀, htj₀⟩ := exists_bin_of_mem_Ico hn ht
  rw [Finset.sum_eq_single j₀]
  · exact Set.indicator_of_mem htj₀ _
  · intro j _ hne
    have hd := pairwiseDisjoint_bin hn (Set.mem_univ j) (Set.mem_univ j₀) hne
    exact Set.indicator_of_notMem (Set.disjoint_left.mp hd.symm htj₀) _
  · intro hnot; exact absurd hj₀ hnot

private lemma stepFun_eq_zero_of_notMem_Ico {n : ℕ} (hn : 0 < n) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (2 * n)) {t : ℝ} (ht : t ∉ Set.Ico (-1 : ℝ) 1) :
    stepFun n S t = 0 := by
  unfold stepFun
  exact Finset.sum_eq_zero fun j hj =>
    Set.indicator_of_notMem (fun hmem => ht (bin_subset_Ico hn (hS hj) hmem)) _

private lemma integral_bin {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∫ t, Set.indicator (bin n j) (fun _ => (1 : ℝ)) t = 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold bin
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico_of_le]
  · push_cast; field_simp [hnR.ne']; ring
  · have hle : ((j - 1 : ℤ) : ℝ) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hnR.le
      push_cast; linarith
    linarith

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t => ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ t, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma isAdmissibleDensity_stepFun {n : ℕ} (hn : 0 < n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hcard : A.card = B.card) :
    IsAdmissibleDensity (stepFun n A) := by
  have hA_sub : A ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_left
  have hA_card : A.card = n := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Int.card_Icc] at hu
    omega
  refine ⟨measurable_stepFun n A, fun x _ => stepFun_mem_Icc hn A x, ?_⟩
  have hze : ∀ t, zeroExtendIcc (stepFun n A) t = stepFun n A t := fun t => by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · exact zeroExtendIcc_of_mem _ ht
    · rw [zeroExtendIcc_of_notMem _ ht,
        stepFun_eq_zero_of_notMem_Ico hn hA_sub (fun h => ht ⟨h.1, h.2.le⟩)]
  rw [← integral_zeroExtendIcc]
  simp_rw [hze]
  unfold stepFun
  rw [integral_finset_sum']
  · simp_rw [integral_bin hn, Finset.sum_const, nsmul_eq_mul, hA_card]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnR]
  · intro j _
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := measure_Ico_lt_top.ne))

private lemma bin_inter_shift_measure {n : ℕ} (hn : 0 < n) (a b : ℤ) (x : ℝ) :
    ∫ t, Set.indicator (bin n a) (fun _ => (1 : ℝ)) t *
        Set.indicator (bin n b) (fun _ => (1 : ℝ)) (x + t) =
      let k : ℤ := ⌊(n : ℝ) * x⌋
      let θ : ℝ := (n : ℝ) * x - (k : ℝ)
      if b - a = k then (1 - θ) / (n : ℝ)
      else if b - a = k + 1 then θ / (n : ℝ)
      else 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set k : ℤ := ⌊(n : ℝ) * x⌋
  set θ : ℝ := (n : ℝ) * x - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hx_eq : x = ((k : ℝ) + θ) / (n : ℝ) := by
    dsimp only [θ]; field_simp [hnR.ne']; ring
  let lo : ℝ := max (-1 + ((a - 1 : ℤ) : ℝ) / (n : ℝ)) (-1 + ((b - 1 : ℤ) : ℝ) / (n : ℝ) - x)
  let hi : ℝ := min (-1 + (a : ℝ) / (n : ℝ)) (-1 + (b : ℝ) / (n : ℝ) - x)
  have hprod :
      (fun t => Set.indicator (bin n a) (fun _ => (1 : ℝ)) t *
          Set.indicator (bin n b) (fun _ => (1 : ℝ)) (x + t)) =
        Set.indicator (Set.Ico lo hi) (fun _ => (1 : ℝ)) := by
    ext t
    by_cases h1 : t ∈ bin n a <;> by_cases h2 : x + t ∈ bin n b
    · have hmem : t ∈ Set.Ico lo hi := by
        rcases h1 with ⟨h1a, h1b⟩; rcases h2 with ⟨h2a, h2b⟩
        exact ⟨max_le h1a (by linarith), lt_min h1b (by linarith)⟩
      simp [h1, h2, hmem]
    · have hnot : t ∉ Set.Ico lo hi := fun hm =>
        h2 ⟨by linarith [(max_le_iff.mp hm.1).2], by linarith [(lt_min_iff.mp hm.2).2]⟩
      simp [h1, h2, hnot]
    · have hnot : t ∉ Set.Ico lo hi := fun hm =>
        h1 ⟨(max_le_iff.mp hm.1).1, (lt_min_iff.mp hm.2).1⟩
      simp [h1, h2, hnot]
    · have hnot : t ∉ Set.Ico lo hi := fun hm =>
        h1 ⟨(max_le_iff.mp hm.1).1, (lt_min_iff.mp hm.2).1⟩
      simp [h1, h2, hnot]
  rw [hprod, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico]
  have hlo_eq : lo = -1 + (max ((a : ℝ) - 1) ((b : ℝ) - 1 - (k : ℝ) - θ)) / (n : ℝ) := by
    have h1 : -1 + ((a - 1 : ℤ) : ℝ) / (n : ℝ) = -1 + ((a : ℝ) - 1) / (n : ℝ) := by
      push_cast; ring
    have h2 : -1 + ((b - 1 : ℤ) : ℝ) / (n : ℝ) - x = -1 + ((b : ℝ) - 1 - (k : ℝ) - θ) / (n : ℝ) := by
      rw [hx_eq]; push_cast; field_simp [hnR.ne']; ring
    dsimp only [lo]
    rw [h1, h2, ← add_max, max_div_div_right hnR.le]
  have hhi_eq : hi = -1 + (min (a : ℝ) ((b : ℝ) - (k : ℝ) - θ)) / (n : ℝ) := by
    have h2 : -1 + (b : ℝ) / (n : ℝ) - x = -1 + ((b : ℝ) - (k : ℝ) - θ) / (n : ℝ) := by
      rw [hx_eq]; field_simp [hnR.ne']; ring
    dsimp only [hi]
    rw [h2, ← add_min, min_div_div_right hnR.le]
  rw [hlo_eq, hhi_eq]
  dsimp only
  split_ifs with hk1 hk2
  · have hba : (b : ℝ) - (k : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : b - k = a)
    have hmax : max ((a : ℝ) - 1) ((b : ℝ) - 1 - (k : ℝ) - θ) = (a : ℝ) - 1 :=
      max_eq_left (by linarith)
    have hmin : min (a : ℝ) ((b : ℝ) - (k : ℝ) - θ) = (a : ℝ) - θ := by
      rw [min_eq_right (by linarith)]; linarith
    rw [hmax, hmin]
    have hdiff : (-1 + ((a : ℝ) - θ) / (n : ℝ)) - (-1 + ((a : ℝ) - 1) / (n : ℝ)) =
        (1 - θ) / (n : ℝ) := by field_simp [hnR.ne']; ring
    rw [hdiff, max_eq_left (div_nonneg (by linarith) hnR.le)]
  · have hba : (b : ℝ) - (k : ℝ) = (a : ℝ) + 1 := by exact_mod_cast (by omega : b - k = a + 1)
    have hmax : max ((a : ℝ) - 1) ((b : ℝ) - 1 - (k : ℝ) - θ) = (a : ℝ) - θ := by
      rw [max_eq_right (by linarith)]; linarith
    have hmin : min (a : ℝ) ((b : ℝ) - (k : ℝ) - θ) = (a : ℝ) :=
      min_eq_left (by linarith)
    rw [hmax, hmin]
    have hdiff : (-1 + (a : ℝ) / (n : ℝ)) - (-1 + ((a : ℝ) - θ) / (n : ℝ)) =
        θ / (n : ℝ) := by field_simp [hnR.ne']; ring
    rw [hdiff, max_eq_left (div_nonneg hθ0 hnR.le)]
  · refine max_eq_right ?_
    have hcases : b - a ≤ k - 1 ∨ k + 2 ≤ b - a := by omega
    rcases hcases with hle | hge
    · have hba : (b : ℝ) - (k : ℝ) ≤ (a : ℝ) - 1 := by
        have : (b : ℝ) - (a : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hle
        linarith
      have hmin_le : min (a : ℝ) ((b : ℝ) - (k : ℝ) - θ) ≤ (a : ℝ) - 1 :=
        (min_le_right _ _).trans (by linarith)
      have hle_max : (a : ℝ) - 1 ≤ max ((a : ℝ) - 1) ((b : ℝ) - 1 - (k : ℝ) - θ) :=
        le_max_left _ _
      have hdiv := div_le_div_of_nonneg_right (hmin_le.trans hle_max) hnR.le
      linarith
    · have hba : (a : ℝ) + 2 ≤ (b : ℝ) - (k : ℝ) := by
        have : (k : ℝ) + 2 ≤ (b : ℝ) - (a : ℝ) := by exact_mod_cast hge
        linarith
      have hmin_le : min (a : ℝ) ((b : ℝ) - (k : ℝ) - θ) ≤ (a : ℝ) := min_le_left _ _
      have hle_max : (a : ℝ) ≤ max ((a : ℝ) - 1) ((b : ℝ) - 1 - (k : ℝ) - θ) :=
        (by linarith : (a : ℝ) ≤ (b : ℝ) - 1 - (k : ℝ) - θ).trans (le_max_right _ _)
      have hdiv := div_le_div_of_nonneg_right (hmin_le.trans hle_max) hnR.le
      linarith

private lemma overlapFunction_stepFun_le {n : ℕ} (hn : 0 < n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n)) (x : ℝ) :
    overlapFunction (stepFun n A) x ≤ (MaxOverlap A B : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA_sub : A ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_left
  have hB_sub : B ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_right
  have hae :
      (fun t => zeroExtendIcc (stepFun n A) t * complementaryDensity (stepFun n A) (x + t)) =ᵐ[volume]
        (fun t => stepFun n A t * stepFun n B (x + t)) := by
    have hnull : volume ({1 - x} : Set ℝ) = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    have hxt_ne : x + t ≠ 1 := by
      intro h
      apply ht
      simp only [Set.mem_singleton_iff]
      linarith
    have hze : zeroExtendIcc (stepFun n A) t = stepFun n A t := by
      by_cases hmem : t ∈ Set.Icc (-1 : ℝ) 1
      · exact zeroExtendIcc_of_mem _ hmem
      · rw [zeroExtendIcc_of_notMem _ hmem,
          stepFun_eq_zero_of_notMem_Ico hn hA_sub (fun h => hmem ⟨h.1, h.2.le⟩)]
    have hcomp : complementaryDensity (stepFun n A) (x + t) = stepFun n B (x + t) := by
      by_cases hmem : x + t ∈ Set.Icc (-1 : ℝ) 1
      · have hico : x + t ∈ Set.Ico (-1 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hxt_ne⟩
        rw [complementaryDensity_of_mem _ hmem]
        linarith [stepFun_add_eq_one_on_Ico hn hdisj hunion hico]
      · rw [complementaryDensity_of_notMem _ hmem,
          stepFun_eq_zero_of_notMem_Ico hn hB_sub (fun h => hmem ⟨h.1, h.2.le⟩)]
    rw [hze, hcomp]
  rw [overlapFunction_eq_integral_univ, integral_congr_ae hae]
  have hexpand :
      (fun t => stepFun n A t * stepFun n B (x + t)) =
        fun t => ∑ p ∈ A ×ˢ B,
          Set.indicator (bin n p.1) (fun _ => (1 : ℝ)) t *
            Set.indicator (bin n p.2) (fun _ => (1 : ℝ)) (x + t) := by
    ext t
    simp only [stepFun, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
    exact Finset.sum_comm
  rw [hexpand, integral_finset_sum']
  · simp_rw [bin_inter_shift_measure hn]
    set k : ℤ := ⌊(n : ℝ) * x⌋
    set θ : ℝ := (n : ℝ) * x - (k : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have hsplit :
        (∑ p ∈ A ×ˢ B,
          if p.2 - p.1 = k then (1 - θ) / (n : ℝ)
          else if p.2 - p.1 = k + 1 then θ / (n : ℝ)
          else 0) =
        ((Overlap A B (-k) : ℝ) * ((1 - θ) / (n : ℝ))) +
          ((Overlap A B (-(k + 1)) : ℝ) * (θ / (n : ℝ))) := by
      have hterm (p : ℤ × ℤ) :
          (if p.2 - p.1 = k then (1 - θ) / (n : ℝ)
            else if p.2 - p.1 = k + 1 then θ / (n : ℝ)
            else 0) =
          (if p.1 - p.2 = -k then (1 - θ) / (n : ℝ) else 0) +
            (if p.1 - p.2 = -(k + 1) then θ / (n : ℝ) else 0) := by
        by_cases h1 : p.2 - p.1 = k
        · have h1' : p.1 - p.2 = -k := by omega
          have h2' : p.1 - p.2 ≠ -(k + 1) := by omega
          rw [ite_eq_left h1, ite_eq_left h1', ite_eq_right h2', add_zero]
        · by_cases h2 : p.2 - p.1 = k + 1
          · have h1' : p.1 - p.2 ≠ -k := by omega
            have h2' : p.1 - p.2 = -(k + 1) := by omega
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h2', zero_add]
          · have h1' : p.1 - p.2 ≠ -k := by omega
            have h2' : p.1 - p.2 ≠ -(k + 1) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2', add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
        Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      rfl
    rw [hsplit]
    have h1 : (Overlap A B (-k) : ℝ) ≤ (MaxOverlap A B : ℝ) :=
      Nat.cast_le.mpr (overlap_le_maxOverlap A B (-k))
    have h2 : (Overlap A B (-(k + 1)) : ℝ) ≤ (MaxOverlap A B : ℝ) :=
      Nat.cast_le.mpr (overlap_le_maxOverlap A B (-(k + 1)))
    have h1' : (Overlap A B (-k) : ℝ) * ((1 - θ) / (n : ℝ)) ≤
        (MaxOverlap A B : ℝ) * ((1 - θ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (div_nonneg (by linarith) hnR.le)
    have h2' : (Overlap A B (-(k + 1)) : ℝ) * (θ / (n : ℝ)) ≤
        (MaxOverlap A B : ℝ) * (θ / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (div_nonneg hθ0 hnR.le)
    calc (Overlap A B (-k) : ℝ) * ((1 - θ) / (n : ℝ)) +
          (Overlap A B (-(k + 1)) : ℝ) * (θ / (n : ℝ))
        ≤ (MaxOverlap A B : ℝ) * ((1 - θ) / (n : ℝ)) +
            (MaxOverlap A B : ℝ) * (θ / (n : ℝ)) := add_le_add h1' h2'
      _ = (MaxOverlap A B : ℝ) / (n : ℝ) := by ring
  · intro p _
    have hg : Integrable (Set.indicator (bin n p.1) (fun _ => (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (hs := measure_Ico_lt_top.ne))
    refine Integrable.mono' hg ?_ ?_
    · exact ((measurable_const.indicator measurableSet_Ico).mul
        ((measurable_const.indicator measurableSet_Ico).comp
          (measurable_const.add measurable_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (mul_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) (x + t)))]
      refine mul_le_of_le_one_right (Set.indicator_nonneg (fun _ _ => zero_le_one) t) ?_
      by_cases h : x + t ∈ bin n p.2 <;> simp [h]

private lemma white_bound_le_minOverlapQuotient {n : ℕ} (hn : 0 < n) :
    (0.379005 : ℝ) ≤ MinOverlapQuotient n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne :
      {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
        (_disjoint : Disjoint A B)
        (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
        (_same_card : A.card = B.card)}.Nonempty := by
    let A := Finset.Icc (1 : ℤ) n
    let B := Finset.Icc ((n : ℤ) + 1) (2 * n)
    refine ⟨MaxOverlap A B, A, B, ?_, ?_, ?_, rfl⟩
    · rw [Finset.disjoint_left]; intro z hzA hzB
      simp only [A, B, Finset.mem_Icc] at hzA hzB; omega
    · ext z; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
    · simp only [A, B, Int.card_Icc]; omega
  obtain ⟨A, B, hdisj, hunion, hcard, hMeq⟩ := Nat.sInf_mem hne
  have hf : IsAdmissibleDensity (stepFun n A) :=
    isAdmissibleDensity_stepFun hn hdisj hunion hcard
  have hlow : (0.379005 : ℝ) ≤ overlapSupNorm (stepFun n A) :=
    theorem_one_overlapSupNorm hf
  have hup : overlapSupNorm (stepFun n A) ≤ (MaxOverlap A B : ℝ) / (n : ℝ) :=
    (overlapSupNorm_le_iff hf).mpr fun x _ => overlapFunction_stepFun_le hn hdisj hunion x
  have hM : MaxOverlap A B = M n := hMeq
  rw [MinOverlapQuotient, ← hM]
  exact hlow.trans hup

/-- Verbatim statement of `Erdos36.minimum_overlap.variants.lower.white_2022` from
`FormalConjectures/ErdosProblems/36.lean` (unlinked `sorry`). -/
theorem minimum_overlap_variants_lower_white_2022 :
    (0.379005 : ℝ) ≤ atTop.liminf MinOverlapQuotient := by
  refine Filter.le_liminf_of_le ?_ ?_
  · refine Filter.isCoboundedUnder_ge_of_le atTop (x := 1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [MinOverlapQuotient]
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [MinOverlapQuotient, div_le_one hnR]
      let A := Finset.Icc (1 : ℤ) n
      let B := Finset.Icc ((n : ℤ) + 1) (2 * n)
      have hle : M n ≤ MaxOverlap A B := by
        refine Nat.sInf_le ⟨A, B, ?_, ?_, ?_, rfl⟩
        · rw [Finset.disjoint_left]; intro z hzA hzB
          simp only [A, B, Finset.mem_Icc] at hzA hzB; omega
        · ext z; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
        · simp only [A, B, Int.card_Icc]; omega
      have hmax : MaxOverlap A B ≤ A.card := ciSup_le fun k => overlap_le_card_left A B k
      have hAcard : A.card = n := by simp only [A, Int.card_Icc]; omega
      exact_mod_cast hle.trans (hmax.trans_eq hAcard)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact white_bound_le_minOverlapQuotient hn

/-- Verbatim statement of `Erdos36.minimum_overlap.variants.lower.haugland_1996` from
`FormalConjectures/ErdosProblems/36.lean` (unlinked `sorry`). -/
theorem minimum_overlap_variants_lower_haugland_1996 :
    (4 - 15 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) < atTop.liminf MinOverlapQuotient := by
  have heq : (4 - (15 : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) = Real.sqrt (4 - Real.sqrt 15) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [heq]
  exact sqrt_four_sub_sqrt_fifteen_lt_theorem_one_bound.trans_le
    minimum_overlap_variants_lower_white_2022

#print axioms minimum_overlap_variants_lower_white_2022
#print axioms minimum_overlap_variants_lower_haugland_1996

end LeanHarvest.Erdos36Bridge
