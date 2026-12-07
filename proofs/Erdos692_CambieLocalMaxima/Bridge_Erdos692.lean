import Papers.arxiv_2501_10333.AsymptoticMaxima

/-!
# Certified Cross-Repo Bridge: Closure of Erdős Problem #692 (`Erdos692`)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/692.lean`,
`FormalConjecturesForMathlib/Data/Set/Density.lean`, &
`FormalConjecturesForMathlib/Order/Unimodular.lean`):
  - `Erdos692.erdos_692.variants.cambie_local_maxima` (`@[category research solved, AMS 11]`, **UNLINKED `sorry`**!)
  - `Erdos692.erdos_692.parts.i` (`@[category research solved, question, AMS 11]`)
  - `Erdos692.erdos_692.variants.cambie_three` (`@[category research solved, AMS 11]`)

Source certified theorems (`google-deepmind/formal-papers-2025`,
SHA `9723d7c647bd42b3c8f451f3913d535195da94a2`, `arxiv/2501.10333`):
  - `Papers.arxiv_2501_10333.eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one`
  - `Papers.arxiv_2501_10333.finite_peaks_divisorIooDensity_one`
  - `Papers.arxiv_2501_10333.hasAsymptoticDensity_divisorIooSet`
  - `Papers.arxiv_2501_10333.divisorIooDensity_one_three_{six,seven,eight}`

Note on environment: checked in Lean `v4.36.0` (Mathlib `v4.36.0`, `formal-papers-2025` pinned
environment; target definitions and statements ported verbatim from `formal-conjectures`).
-/

namespace LeanHarvest.Erdos692Bridge

open Filter Set ProbabilityTheory
open scoped Topology

/-- Verbatim definition from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
noncomputable abbrev fcPartialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Verbatim definition from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def fcHasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => fcPartialDensity S A b) atTop (𝓝 α)

/-- Verbatim definition from `FormalConjecturesForMathlib/Order/Unimodular.lean`. -/
def UnimodularOn (f : ℕ → ℝ) (a : ℕ) : Prop :=
  ∃ M > a, MonotoneOn f (Set.Ioc a M) ∧ AntitoneOn f (Set.Ici M)

/-- Verbatim definition from `FormalConjectures/ErdosProblems/692.lean`. -/
def exactlyOneDivisorIn (n m : ℕ) : Set ℕ :=
  {x | {d ∈ Set.Ioo n m | d ∣ x}.ncard = 1}

/-- Verbatim definition from `FormalConjectures/ErdosProblems/692.lean`. -/
def IsDelta₁ (n m : ℕ) (δ : ℝ) : Prop :=
  fcHasDensity (exactlyOneDivisorIn n m) δ

/-- Verbatim definition from `FormalConjectures/ErdosProblems/692.lean`. -/
def localMaxima (f : ℕ → ℝ) (a : ℕ) : Set ℕ :=
  {m | a < m ∧ f (m - 1) < f m ∧ ∃ b, m ≤ b ∧ (∀ j ∈ Set.Icc m b, f j = f m) ∧ f (b + 1) < f m}

/-- Interface transport: `FormalConjectures`' `fcPartialDensity S univ N` equals
`PaperLib`'s `natInitialDensity S N` identically for every `N : ℕ`. -/
lemma fcPartialDensity_eq_natInitialDensity (S : Set ℕ) (N : ℕ) :
    fcPartialDensity S Set.univ N = natInitialDensity S N := by
  classical
  unfold fcPartialDensity natInitialDensity
  rw [natInitialCount_eq_card_filter]
  have h1 : ((S ∩ Set.univ) ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ S)).card := by
    have heq : (S ∩ Set.univ) ∩ Set.Iio N = (((Finset.range N).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio, Finset.mem_range, and_comm]
    rw [heq, Set.ncard_coe_finset]
  have h2 : (Set.univ ∩ Set.Iio N).ncard = N := by
    have heq : Set.univ ∩ Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio]
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  rw [h1, h2]

/-- Interface transport: `fcHasDensity S α` is equivalent to `HasAsymptoticDensity S α`. -/
lemma fcHasDensity_iff_hasAsymptoticDensity (S : Set ℕ) (α : ℝ) :
    fcHasDensity S α ↔ HasAsymptoticDensity S α := by
  unfold fcHasDensity HasAsymptoticDensity
  simp_rw [fcPartialDensity_eq_natInitialDensity]

/-- Two subsets of `ℕ` that agree on all positive naturals have the same asymptotic density. -/
lemma hasAsymptoticDensity_iff_of_eq_pos {A B : Set ℕ} (h : ∀ x : ℕ, 0 < x → (x ∈ A ↔ x ∈ B))
    (α : ℝ) : HasAsymptoticDensity A α ↔ HasAsymptoticDensity B α := by
  classical
  have hdiff : Tendsto (fun N : ℕ => natInitialDensity A N - natInitialDensity B N) atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ, 1 ≤ N →
        |natInitialDensity A N - natInitialDensity B N| ≤ (1 : ℝ) / (N : ℝ) := by
      intro N hN
      unfold natInitialDensity
      rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter, ← sub_div, abs_div,
        Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      have hsub_le : ∀ X Y : Set ℕ, (∀ x : ℕ, 0 < x → (x ∈ X ↔ x ∈ Y)) →
          ((Finset.range N).filter (· ∈ X)).card ≤ ((Finset.range N).filter (· ∈ Y)).card + 1 := by
        intro X Y hXY
        have hsub : (Finset.range N).filter (· ∈ X) ⊆
            insert 0 ((Finset.range N).filter (· ∈ Y)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          by_cases hx0 : x = 0
          · subst hx0; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hx.1, (hXY x (Nat.pos_of_ne_zero hx0)).mp hx.2⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hAB := hsub_le A B h
      have hBA := hsub_le B A (fun x hx => (h x hx).symm)
      rw [abs_le]
      constructor <;> linarith [show (((Finset.range N).filter (· ∈ A)).card : ℝ) ≤
          (((Finset.range N).filter (· ∈ B)).card : ℝ) + 1 by exact_mod_cast hAB,
        show (((Finset.range N).filter (· ∈ B)).card : ℝ) ≤
          (((Finset.range N).filter (· ∈ A)).card : ℝ) + 1 by exact_mod_cast hBA]
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hbound N hN
  constructor
  · intro hA
    have := hA.sub hdiff
    simpa using this
  · intro hB
    have := hB.add hdiff
    simpa using this

/-- Every density function `δ` satisfying `IsDelta₁ a b (δ a b)` agrees everywhere with
`Papers.arxiv_2501_10333.divisorIooDensity 1 a b`. -/
lemma delta_eq_divisorIooDensity {δ : ℕ → ℕ → ℝ} (hδ : ∀ a b, IsDelta₁ a b (δ a b)) (n m : ℕ) :
    δ n m = Papers.arxiv_2501_10333.divisorIooDensity 1 n m := by
  have h1 : HasAsymptoticDensity (exactlyOneDivisorIn n m) (δ n m) :=
    (fcHasDensity_iff_hasAsymptoticDensity _ _).mp (hδ n m)
  have h2 : HasAsymptoticDensity (Papers.arxiv_2501_10333.divisorIooSet 1 n m)
      (Papers.arxiv_2501_10333.divisorIooDensity 1 n m) :=
    Papers.arxiv_2501_10333.hasAsymptoticDensity_divisorIooSet 1 n m
  have heq_pos : ∀ x : ℕ, 0 < x →
      (x ∈ exactlyOneDivisorIn n m ↔ x ∈ Papers.arxiv_2501_10333.divisorIooSet 1 n m) := by
    intro x hx
    simp only [exactlyOneDivisorIn, Papers.arxiv_2501_10333.divisorIooSet,
      Papers.arxiv_2501_10333.divisorIooCount, Set.mem_ofPred_eq, hx, true_and]
    have hset : {d ∈ Set.Ioo n m | d ∣ x} = (((Finset.Ioo n m).filter (· ∣ x) : Finset ℕ) : Set ℕ) := by
      ext d
      simp [Set.mem_Ioo, Finset.mem_Ioo]
    rw [hset, Set.ncard_coe_finset]
  have h1' : HasAsymptoticDensity (Papers.arxiv_2501_10333.divisorIooSet 1 n m) (δ n m) :=
    (hasAsymptoticDensity_iff_of_eq_pos heq_pos (δ n m)).mp h1
  exact h1'.unique h2

/-- Elementary growth bound: for every `k : ℕ`, eventually `n ^ k + 1 ≤ (1 / 11) * exp (sqrt n)`. -/
lemma eventually_pow_add_one_le_exp_sqrt (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ k + 1 ≤ (1 / 11 : ℝ) * Real.exp ((n : ℝ) ^ (1 / 2 : ℝ)) := by
  let M : ℕ := 22 * (2 * k + 1).factorial
  filter_upwards [eventually_ge_atTop (max 1 (M ^ 2))] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnM : M ^ 2 ≤ n := (le_max_right _ _).trans hn
  set s : ℝ := Real.sqrt (n : ℝ)
  have hs_eq : (n : ℝ) ^ (1 / 2 : ℝ) = s := (Real.sqrt_eq_rpow (n : ℝ)).symm
  rw [hs_eq]
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_ge_M : (M : ℝ) ≤ s := by
    have h1 : (M : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnM
    simpa [s, Real.sqrt_sq (Nat.cast_nonneg M)] using Real.sqrt_le_sqrt h1
  have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by positivity
  have hexp : s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤ Real.exp s :=
    Real.pow_div_factorial_le_exp s hs_nonneg (2 * k + 1)
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hpow : s ^ (2 * k + 1) = (n : ℝ) ^ k * s := by
    rw [pow_succ, pow_mul, hs_sq]
  rw [hpow] at hexp
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn_ge1
  have hM_def : (M : ℝ) = 22 * ((2 * k + 1).factorial : ℝ) := by push_cast [M]; ring
  have hstep : 2 * (n : ℝ) ^ k ≤ (1 / 11 : ℝ) * ((n : ℝ) ^ k * s / ((2 * k + 1).factorial : ℝ)) := by
    have hmul : (22 : ℝ) * ((2 * k + 1).factorial : ℝ) ≤ s := by linarith
    have hdiv : (22 : ℝ) ≤ s / ((2 * k + 1).factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hmul
    have hnk_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    have h1 := mul_le_mul_of_nonneg_left hdiv hnk_nonneg
    nlinarith [show (n : ℝ) ^ k * (s / ((2 * k + 1).factorial : ℝ)) =
      (n : ℝ) ^ k * s / ((2 * k + 1).factorial : ℝ) by ring]
  have h11 : (1 / 11 : ℝ) * ((n : ℝ) ^ k * s / ((2 * k + 1).factorial : ℝ)) ≤
      (1 / 11 : ℝ) * Real.exp s :=
    mul_le_mul_of_nonneg_left hexp (by norm_num)
  linarith

/-- Certified closure of `Erdos692.erdos_692.variants.cambie_local_maxima` (**UNLINKED `sorry`**):
for every `k : ℕ`, eventually `δ₁(n, ·)` has at least `n ^ k` local maxima on `(n + 1, ∞)`. -/
theorem erdos_692_cambie_local_maxima (k : ℕ) :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      ∀ᶠ n : ℕ in atTop, (n : ℕ∞) ^ k ≤ (localMaxima (δ n) (n + 1)).encard := by
  intro δ hδ
  have hδ_eq : ∀ n m, δ n m = Papers.arxiv_2501_10333.divisorIooDensity 1 n m :=
    fun n m => delta_eq_divisorIooDensity hδ n m
  filter_upwards [Papers.arxiv_2501_10333.eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one,
    eventually_pow_add_one_le_exp_sqrt k, eventually_ge_atTop 1] with n hpeaks hgrowth hn1
  let P : Set ℕ := {j : ℕ |
    Papers.arxiv_2501_10333.IsSeqPlateauPeak
      (fun m ↦ Papers.arxiv_2501_10333.divisorIooDensity 1 n (m + (n + 2))) j}
  have hP_fin : P.Finite := Papers.arxiv_2501_10333.finite_peaks_divisorIooDensity_one hn1
  have hmap : (fun j : ℕ => j + (n + 2)) '' (P \ {0}) ⊆ localMaxima (δ n) (n + 1) := by
    rintro m ⟨j, ⟨hjP, hj0⟩, rfl⟩
    have hj_pos : j ≠ 0 := by simpa using hj0
    obtain ⟨v, hjv, hflat, hleft, hright⟩ := hjP
    have hleft' : Papers.arxiv_2501_10333.divisorIooDensity 1 n ((j - 1) + (n + 2)) <
        Papers.arxiv_2501_10333.divisorIooDensity 1 n (j + (n + 2)) :=
      hleft.resolve_left hj_pos
    have hsub : j + (n + 2) - 1 = (j - 1) + (n + 2) := by omega
    refine ⟨by dsimp only; omega, ?_, v + (n + 2), by dsimp only; omega, ?_, ?_⟩
    · dsimp only
      rw [hsub, hδ_eq, hδ_eq]
      exact hleft'
    · intro t ht
      dsimp only at ht ⊢
      have ht1 : j + (n + 2) ≤ t := ht.1
      have ht2 : t ≤ v + (n + 2) := ht.2
      have ht_eq : (t - (n + 2)) + (n + 2) = t := by omega
      rw [hδ_eq, hδ_eq, ← ht_eq]
      exact hflat (t - (n + 2)) (by omega) (by omega)
    · dsimp only
      have hadd : v + (n + 2) + 1 = (v + 1) + (n + 2) := by omega
      rw [hadd, hδ_eq, hδ_eq]
      exact hright
  have hinj : Function.Injective (fun j : ℕ => j + (n + 2)) := fun a b h => by dsimp only at h; omega
  have henc1 : ((P \ {0}).ncard : ℕ∞) ≤ (localMaxima (δ n) (n + 1)).encard := by
    calc ((P \ {0}).ncard : ℕ∞)
        = (P \ {0}).encard := (hP_fin.subset Set.sdiff_subset).cast_ncard_eq
      _ = ((fun j : ℕ => j + (n + 2)) '' (P \ {0})).encard := (hinj.encard_image _).symm
      _ ≤ (localMaxima (δ n) (n + 1)).encard := Set.encard_le_encard hmap
  have hcard_diff : P.ncard - 1 ≤ (P \ {0}).ncard := by
    have hge : P.ncard ≤ (P \ {0}).ncard + 1 := by
      have hsub : P ⊆ (P \ {0}) ∪ {0} := by intro x hx; by_cases hx0 : x = 0 <;> simp [hx, hx0]
      calc P.ncard ≤ ((P \ {0}) ∪ {0}).ncard :=
            Set.ncard_le_ncard hsub ((hP_fin.subset Set.sdiff_subset).union (Set.finite_singleton 0))
        _ ≤ (P \ {0}).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
        _ = (P \ {0}).ncard + 1 := by rw [Set.ncard_singleton]
    omega
  have hreal_bound : (n : ℝ) ^ k + 1 ≤ (P.ncard : ℝ) := hgrowth.trans hpeaks
  have hnat_bound : n ^ k + 1 ≤ P.ncard := by exact_mod_cast hreal_bound
  have hnk_le : n ^ k ≤ (P \ {0}).ncard := by omega
  calc (n : ℕ∞) ^ k = ((n ^ k : ℕ) : ℕ∞) := by norm_cast
    _ ≤ ((P \ {0}).ncard : ℕ∞) := Nat.cast_le.mpr hnk_le
    _ ≤ (localMaxima (δ n) (n + 1)).encard := henc1

/-- Certified closure of `Erdos692.erdos_692.variants.cambie_three`:
`δ₁(3, 7) < δ₁(3, 6)` and `δ₁(3, 7) < δ₁(3, 8)`. -/
theorem erdos_692_cambie_three :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      δ 3 7 < δ 3 6 ∧ δ 3 7 < δ 3 8 := by
  intro δ hδ
  rw [delta_eq_divisorIooDensity hδ 3 7,
      delta_eq_divisorIooDensity hδ 3 6,
      delta_eq_divisorIooDensity hδ 3 8,
      Papers.arxiv_2501_10333.divisorIooDensity_one_three_six,
      Papers.arxiv_2501_10333.divisorIooDensity_one_three_seven,
      Papers.arxiv_2501_10333.divisorIooDensity_one_three_eight]
  norm_num

/-- Certified closure of `Erdos692.erdos_692.parts.i`:
`δ₁(n, m)` is not unimodular for `m > n + 1` in general (fails at `n = 3`). -/
theorem erdos_692_parts_i :
    ¬ ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) → ∀ n, UnimodularOn (δ n) (n + 1) := by
  intro hall
  let δ : ℕ → ℕ → ℝ := fun a b => Papers.arxiv_2501_10333.divisorIooDensity 1 a b
  have hδ : ∀ a b, IsDelta₁ a b (δ a b) := by
    intro a b
    rw [IsDelta₁, fcHasDensity_iff_hasAsymptoticDensity]
    have heq_pos : ∀ x : ℕ, 0 < x →
        (x ∈ exactlyOneDivisorIn a b ↔ x ∈ Papers.arxiv_2501_10333.divisorIooSet 1 a b) := by
      intro x hx
      simp only [exactlyOneDivisorIn, Papers.arxiv_2501_10333.divisorIooSet,
        Papers.arxiv_2501_10333.divisorIooCount, Set.mem_ofPred_eq, hx, true_and]
      have hset : {d ∈ Set.Ioo a b | d ∣ x} =
          (((Finset.Ioo a b).filter (· ∣ x) : Finset ℕ) : Set ℕ) := by
        ext d; simp [Set.mem_Ioo, Finset.mem_Ioo]
      rw [hset, Set.ncard_coe_finset]
    exact (hasAsymptoticDensity_iff_of_eq_pos heq_pos _).mpr
      (Papers.arxiv_2501_10333.hasAsymptoticDensity_divisorIooSet 1 a b)
  obtain ⟨M, hM, hmono, hanti⟩ := hall δ hδ 3
  obtain ⟨h76, h78⟩ := erdos_692_cambie_three δ hδ
  by_cases hM7 : 7 ≤ M
  · have hle : δ 3 6 ≤ δ 3 7 := hmono ⟨by omega, by omega⟩ ⟨by omega, hM7⟩ (by omega)
    linarith
  · have hle : δ 3 8 ≤ δ 3 7 := hanti (show M ≤ 7 by omega) (show M ≤ 8 by omega) (by omega)
    linarith

end LeanHarvest.Erdos692Bridge

#print axioms LeanHarvest.Erdos692Bridge.erdos_692_cambie_local_maxima
#print axioms LeanHarvest.Erdos692Bridge.erdos_692_cambie_three
#print axioms LeanHarvest.Erdos692Bridge.erdos_692_parts_i
