import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1136.lean`

Closes BOTH unlinked, zero-PR `research solved` variants in `1136.lean`:
1. `Erdos1136.erdos_1136.variants.mueller`: Müller's set
   $M = \{n \in \mathbb{N} \mid \exists i \ge 0,\; n \equiv 3 \cdot 2^i \pmod{2^{i+2}}\}$
   avoids sums equal to powers of $2$ and has natural density $1 / 2$.
2. `Erdos1136.erdos_1136.variants.upper_bound`: every $A \subseteq \mathbb{N}$ avoiding sums equal
   to powers of $2$ satisfies $\underline{d}(A) \le 1 / 2$.

(Note: `erdos_1136.variants.multiples_of_three` is skipped because open PR #6870 covers it.)
-/

open Filter
open scoped Topology

-- ============================================================================
-- Verbatim definitions from FormalConjecturesForMathlib/Data/Set/Density.lean
-- ============================================================================

section VerbatimDefs

@[inline]
noncomputable abbrev Set.partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

noncomputable def Set.lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

def Set.HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end VerbatimDefs

namespace Erdos1136

/--
A set `A` of natural numbers has the property in the question if `a + b ≠ 2 ^ k` for all
`a, b ∈ A` (not necessarily distinct) and all `k ≥ 0`.
-/
def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- The set of all integers congruent to $3\cdot 2^i\pmod{2^{i+2}}$ for some $i\geq 0$. -/
def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

-- ============================================================================
-- Helper lemmas for Müller's set
-- ============================================================================

private def muellerPiece (i : ℕ) : Set ℕ :=
  {n | n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

private lemma mem_muellerPiece_iff (i n : ℕ) :
    n ∈ muellerPiece i ↔ ∃ u : ℕ, n = 2 ^ i * (4 * u + 3) := by
  have hlt : 3 * 2 ^ i < 2 ^ (i + 2) := by
    rw [pow_add]
    have hpos : 0 < 2 ^ i := by positivity
    omega
  constructor
  · intro h
    rw [muellerPiece, Set.mem_ofPred_eq, Nat.ModEq, Nat.mod_eq_of_lt hlt] at h
    refine ⟨n / 2 ^ (i + 2), ?_⟩
    have hdiv := Nat.div_add_mod n (2 ^ (i + 2))
    rw [h] at hdiv
    calc n = 2 ^ (i + 2) * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := hdiv.symm
      _ = 2 ^ i * (4 * (n / 2 ^ (i + 2)) + 3) := by rw [pow_add]; ring
  · rintro ⟨u, rfl⟩
    rw [muellerPiece, Set.mem_ofPred_eq, Nat.ModEq, Nat.mod_eq_of_lt hlt]
    have hrew : 2 ^ i * (4 * u + 3) = 3 * 2 ^ i + 2 ^ (i + 2) * u := by
      rw [pow_add]; ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma odd_ge_three_not_dvd_pow_two {m k : ℕ} (hm_odd : m % 2 = 1) (hm_ge : 3 ≤ m)
    (hdvd : m ∣ 2 ^ k) : False := by
  have hcop2 : Nat.Coprime m 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    exact hm_odd
  have hcop : Nat.Coprime m (2 ^ k) := hcop2.pow_right k
  have hm1 : m ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd)
  have := Nat.le_of_dvd Nat.one_pos hm1
  omega

private lemma muellerSet_avoidsPowersOfTwo : AvoidsPowersOfTwo muellerSet := by
  intro a ha b hb k hab
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨u, rfl⟩ := (mem_muellerPiece_iff i a).mp hi
  obtain ⟨v, rfl⟩ := (mem_muellerPiece_iff j b).mp hj
  -- WLOG i ≤ j by symmetry of addition
  suffices hmain : ∀ (i j u v : ℕ), i ≤ j →
      2 ^ i * (4 * u + 3) + 2 ^ j * (4 * v + 3) ≠ 2 ^ k by
    rcases le_total i j with hij | hji
    · exact hmain i j u v hij hab
    · exact hmain j i v u hji (by linarith)
  intro i j u v hij heq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfac : 2 ^ i * (4 * u + 3) + 2 ^ (i + 0) * (4 * v + 3) =
        2 ^ (i + 1) * (2 * (u + v) + 3) := by
      rw [pow_add]; ring
    rw [hfac] at heq
    exact odd_ge_three_not_dvd_pow_two (m := 2 * (u + v) + 3) (k := k)
      (by omega) (by omega) ⟨2 ^ (i + 1), by linarith⟩
  · have hfac : 2 ^ i * (4 * u + 3) + 2 ^ (i + d) * (4 * v + 3) =
        2 ^ i * (4 * u + 3 + 2 ^ d * (4 * v + 3)) := by
      rw [pow_add]; ring
    rw [hfac] at heq
    have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := h2d
    have hodd : (4 * u + 3 + 2 ^ d * (4 * v + 3)) % 2 = 1 := by
      have hrew : 4 * u + 3 + 2 ^ d * (4 * v + 3) = 2 * (2 * u + 1 + t * (4 * v + 3)) + 1 := by
        rw [ht]; ring
      omega
    exact odd_ge_three_not_dvd_pow_two (m := 4 * u + 3 + 2 ^ d * (4 * v + 3)) (k := k)
      hodd (by omega) ⟨2 ^ i, by linarith⟩

private lemma muellerPiece_pairwiseDisjoint :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) muellerPiece := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro n hni hnj
  obtain ⟨u, rfl⟩ := (mem_muellerPiece_iff i n).mp hni
  obtain ⟨v, heq⟩ := (mem_muellerPiece_iff j _).mp hnj
  suffices h : ∀ (a b x y : ℕ), a < b → 2 ^ a * (4 * x + 3) ≠ 2 ^ b * (4 * y + 3) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j u v hlt heq
    · exact h j i v u hgt heq.symm
  intro a b x y hab hEq
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have h1 : 2 ^ b = 2 ^ a * (2 * 2 ^ d) := by
    rw [hd, pow_add, pow_add, pow_one]; ring
  rw [h1, mul_assoc] at hEq
  have h2 : 4 * x + 3 = 2 * (2 ^ d * (4 * y + 3)) := by
    have h3 : 4 * x + 3 = 2 * 2 ^ d * (4 * y + 3) :=
      mul_left_cancel₀ (by positivity : (2 ^ a : ℕ) ≠ 0) hEq
    linarith
  omega

private lemma ncard_Iio_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  have : Set.Iio n = (Finset.range n : Set ℕ) := by ext x; simp
  rw [this, Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_Ioo_zero_nat (n : ℕ) : (Set.Ioo 0 n).ncard = n - 1 := by
  have : Set.Ioo 0 n = (Finset.Ioo 0 n : Set ℕ) := by ext x; simp
  rw [this, Set.ncard_coe_finset, Nat.card_Ioo]
  omega

/-- For `0 < d` and `r < d`, the number of `n < N` with `n % d = r` lies in `[N / d, N / d + 1]`. -/
private lemma ncard_mod_bounds {d r : ℕ} (hd : 0 < d) (hr : r < d) (N : ℕ) :
    N / d ≤ ({n : ℕ | n % d = r} ∩ Set.Iio N).ncard ∧
      ({n : ℕ | n % d = r} ∩ Set.Iio N).ncard ≤ N / d + 1 := by
  have hinj : Function.Injective (fun u : ℕ => d * u + r) := by
    intro u₁ u₂ h
    dsimp only at h
    exact mul_left_cancel₀ hd.ne' (by omega)
  have hfin : ({n : ℕ | n % d = r} ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  constructor
  · have hsub : (fun u : ℕ => d * u + r) '' Set.Iio (N / d) ⊆
        {n : ℕ | n % d = r} ∩ Set.Iio N := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
      · simp only [Set.mem_Iio] at hu ⊢
        have h1 : d * (u + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d hu
        have h2 : d * (N / d) ≤ N := Nat.mul_div_le N d
        rw [mul_add, mul_one] at h1
        omega
    calc N / d = (Set.Iio (N / d)).ncard := (ncard_Iio_nat _).symm
      _ = ((fun u : ℕ => d * u + r) '' Set.Iio (N / d)).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ ({n : ℕ | n % d = r} ∩ Set.Iio N).ncard := Set.ncard_le_ncard hsub hfin
  · have hsub : {n : ℕ | n % d = r} ∩ Set.Iio N ⊆
        (fun u : ℕ => d * u + r) '' Set.Iio (N / d + 1) := by
      rintro n ⟨hmod, hn⟩
      simp only [Set.mem_ofPred_eq] at hmod
      simp only [Set.mem_Iio] at hn
      refine ⟨n / d, ?_, ?_⟩
      · simp only [Set.mem_Iio]
        have : n / d ≤ N / d := Nat.div_le_div_right (le_of_lt hn)
        omega
      · dsimp only
        rw [← hmod, Nat.div_add_mod]
    calc ({n : ℕ | n % d = r} ∩ Set.Iio N).ncard
        ≤ ((fun u : ℕ => d * u + r) '' Set.Iio (N / d + 1)).ncard :=
          Set.ncard_le_ncard hsub ((Set.finite_Iio _).image _)
      _ = (Set.Iio (N / d + 1)).ncard := Set.ncard_image_of_injective _ hinj
      _ = N / d + 1 := ncard_Iio_nat _

private lemma ncard_muellerPiece_bounds (i N : ℕ) :
    N / 2 ^ (i + 2) ≤ (muellerPiece i ∩ Set.Iio N).ncard ∧
      (muellerPiece i ∩ Set.Iio N).ncard ≤ N / 2 ^ (i + 2) + 1 := by
  have hlt : 3 * 2 ^ i < 2 ^ (i + 2) := by
    rw [pow_add]
    have : 0 < 2 ^ i := by positivity
    omega
  have heq : muellerPiece i = {n : ℕ | n % 2 ^ (i + 2) = 3 * 2 ^ i} := by
    ext n
    simp only [muellerPiece, Set.mem_ofPred_eq, Nat.ModEq, Nat.mod_eq_of_lt hlt]
  rw [heq]
  exact ncard_mod_bounds (by positivity) hlt N

private lemma ncard_biUnion_muellerPiece (K N : ℕ) :
    ((⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N).ncard =
      ∑ i ∈ Finset.range K, (muellerPiece i ∩ Set.Iio N).ncard := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (⋃ i ∈ Finset.range (K + 1), muellerPiece i) ∩ Set.Iio N =
        ((⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N) ∪ (muellerPiece K ∩ Set.Iio N) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨⟨i, hi, hni⟩, hn⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨⟨i, hlt, hni⟩, hn⟩
        · exact Or.inr ⟨hni, hn⟩
      · rintro (⟨⟨i, hi, hni⟩, hn⟩ | ⟨hnK, hn⟩)
        · exact ⟨⟨i, Nat.lt_succ_of_lt hi, hni⟩, hn⟩
        · exact ⟨⟨K, Nat.lt_succ_self K, hnK⟩, hn⟩
    have hdisj : Disjoint ((⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N)
        (muellerPiece K ∩ Set.Iio N) := by
      rw [Set.disjoint_left]
      rintro n ⟨hnU, _⟩ ⟨hnK, _⟩
      simp only [Set.mem_iUnion, Finset.mem_range] at hnU
      obtain ⟨i, hi, hni⟩ := hnU
      have hd := muellerPiece_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ K) (by omega)
      exact Set.disjoint_left.mp hd hni hnK
    rw [hsplit, Set.ncard_union_eq hdisj ((Set.finite_Iio N).subset Set.inter_subset_right)
      ((Set.finite_Iio N).subset Set.inter_subset_right), ih]

private lemma geom_sum_mueller (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ) = 1 / 2 - 1 / (2 ^ (K + 1) : ℝ) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 : ℝ) ^ (K + 2) = 2 * (2 : ℝ) ^ (K + 1) := by ring
    rw [h1]
    have hpos : (2 : ℝ) ^ (K + 1) ≠ 0 := by positivity
    field_simp [hpos]
    ring

private lemma muellerSet_hasDensity : muellerSet.HasDensity (1 / 2) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  -- Choose K large enough that 1 / 2^(K+1) < ε / 2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 : ℝ) / (2 ^ (K + 1) : ℝ) < ε / 2 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨K, ?_⟩
    have hpow : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      have : K < 2 ^ (K + 1) := lt_trans (Nat.lt_two_pow_self (n := K))
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))
      exact_mod_cast this
    have hgt : 2 / ε < (2 : ℝ) ^ (K + 1) := lt_trans hK hpow
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  -- Choose N₀ large enough that (K + 1) / N₀ < ε / 2 and N₀ ≥ 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((K : ℝ) + 1) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_gt : 2 * ((K : ℝ) + 1) / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hKN : ((K : ℝ) + 1) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  -- Simplify partialDensity on ℕ
  have hpd : muellerSet.partialDensity Set.univ N =
      ((muellerSet ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ncard_Iio_nat]
  rw [Real.dist_eq, hpd, abs_lt]
  -- Lower bound: ⋃_{i < K} muellerPiece i ⊆ muellerSet
  have hsub_lo : (⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N ⊆
      muellerSet ∩ Set.Iio N := by
    rintro n ⟨hnU, hn⟩
    simp only [Set.mem_iUnion, Finset.mem_range] at hnU
    obtain ⟨i, _, hni⟩ := hnU
    exact ⟨⟨i, hni⟩, hn⟩
  have hcard_lo_nat : ∑ i ∈ Finset.range K, (N / 2 ^ (i + 2)) ≤
      (muellerSet ∩ Set.Iio N).ncard := by
    calc ∑ i ∈ Finset.range K, (N / 2 ^ (i + 2))
        ≤ ∑ i ∈ Finset.range K, (muellerPiece i ∩ Set.Iio N).ncard :=
          Finset.sum_le_sum fun i _ => (ncard_muellerPiece_bounds i N).1
      _ = ((⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N).ncard :=
          (ncard_biUnion_muellerPiece K N).symm
      _ ≤ (muellerSet ∩ Set.Iio N).ncard :=
          Set.ncard_le_ncard hsub_lo ((Set.finite_Iio N).subset Set.inter_subset_right)
  have hcard_lo_real : (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) - (K : ℝ) ≤
      ((muellerSet ∩ Set.Iio N).ncard : ℝ) := by
    have hstep : ∀ i ∈ Finset.range K,
        (N : ℝ) / (2 ^ (i + 2) : ℝ) - 1 ≤ ((N / 2 ^ (i + 2) : ℕ) : ℝ) := by
      intro i _
      have hd_pos : (0 : ℝ) < (2 ^ (i + 2) : ℝ) := by positivity
      have hdiv_lt : N < 2 ^ (i + 2) * (N / 2 ^ (i + 2) + 1) := by
        have := Nat.lt_mul_div_succ N (by positivity : 0 < 2 ^ (i + 2))
        simpa [Nat.mul_add, mul_one] using this
      have hdiv_real : (N : ℝ) < (2 ^ (i + 2) : ℝ) * (((N / 2 ^ (i + 2) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hdiv_lt
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      linarith
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    have hfactor : ∑ i ∈ Finset.range K, (N : ℝ) / (2 ^ (i + 2) : ℝ) =
        (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) := by
      rw [← geom_sum_mueller K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor] at hsum
    have hcast : (∑ i ∈ Finset.range K, ((N / 2 ^ (i + 2) : ℕ) : ℝ)) ≤
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) := by
      exact_mod_cast hcard_lo_nat
    linarith
  -- Upper bound: muellerSet ⊆ (⋃_{i < K} muellerPiece i) ∪ {n | n % 2^K = 0}
  have hsub_hi : muellerSet ∩ Set.Iio N ⊆
      ((⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N) ∪
        ({n : ℕ | n % 2 ^ K = 0} ∩ Set.Iio N) := by
    rintro n ⟨⟨i, hi⟩, hn⟩
    by_cases hiK : i < K
    · exact Or.inl ⟨Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiK, hi⟩, hn⟩
    · refine Or.inr ⟨?_, hn⟩
      obtain ⟨u, rfl⟩ := (mem_muellerPiece_iff i n).mp hi
      have hle : K ≤ i := le_of_not_gt hiK
      have hdvd : 2 ^ K ∣ 2 ^ i * (4 * u + 3) :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) _
      exact Nat.mod_eq_zero_of_dvd hdvd
  have hcard_hi_nat : (muellerSet ∩ Set.Iio N).ncard ≤
      (∑ i ∈ Finset.range K, (N / 2 ^ (i + 2) + 1)) + (N / 2 ^ K + 1) := by
    have hunion := Set.ncard_le_ncard hsub_hi
      (((Set.finite_Iio N).subset Set.inter_subset_right).union
        ((Set.finite_Iio N).subset Set.inter_subset_right))
    have hadd := Set.ncard_union_le
      ((⋃ i ∈ Finset.range K, muellerPiece i) ∩ Set.Iio N)
      ({n : ℕ | n % 2 ^ K = 0} ∩ Set.Iio N)
    rw [ncard_biUnion_muellerPiece] at hadd
    have hsum_le : ∑ i ∈ Finset.range K, (muellerPiece i ∩ Set.Iio N).ncard ≤
        ∑ i ∈ Finset.range K, (N / 2 ^ (i + 2) + 1) :=
      Finset.sum_le_sum fun i _ => (ncard_muellerPiece_bounds i N).2
    have htail_le : ({n : ℕ | n % 2 ^ K = 0} ∩ Set.Iio N).ncard ≤ N / 2 ^ K + 1 :=
      (ncard_mod_bounds (by positivity) (by positivity) N).2
    omega
  have hcard_hi_real : ((muellerSet ∩ Set.Iio N).ncard : ℝ) ≤
      (N : ℝ) * (1 / 2 + 1 / (2 ^ (K + 1) : ℝ)) + ((K : ℝ) + 1) := by
    have hnat_cast : ((muellerSet ∩ Set.Iio N).ncard : ℝ) ≤
        (∑ i ∈ Finset.range K, (((N / 2 ^ (i + 2) : ℕ) : ℝ) + 1)) +
          (((N / 2 ^ K : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard_hi_nat
    have hstep : ∀ i ∈ Finset.range K,
        ((N / 2 ^ (i + 2) : ℕ) : ℝ) ≤ (N : ℝ) / (2 ^ (i + 2) : ℝ) := by
      intro i _
      have hd_pos : (0 : ℝ) < (2 ^ (i + 2) : ℝ) := by positivity
      rw [le_div_iff₀ hd_pos]
      have hmul : (N / 2 ^ (i + 2)) * 2 ^ (i + 2) ≤ N := Nat.div_mul_le_self N _
      exact_mod_cast hmul
    have htail : ((N / 2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) / (2 ^ K : ℝ) := by
      have hd_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
      rw [le_div_iff₀ hd_pos]
      have hmul : (N / 2 ^ K) * 2 ^ K ≤ N := Nat.div_mul_le_self N _
      exact_mod_cast hmul
    have hsum_step : ∑ i ∈ Finset.range K, (((N / 2 ^ (i + 2) : ℕ) : ℝ) + 1) ≤
        (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) + (K : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hs := Finset.sum_le_sum hstep
      have hfactor : ∑ i ∈ Finset.range K, (N : ℝ) / (2 ^ (i + 2) : ℝ) =
          (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) := by
        rw [← geom_sum_mueller K, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have htail_eq : (N : ℝ) / (2 ^ K : ℝ) = (N : ℝ) * (2 / (2 ^ (K + 1) : ℝ)) := by
      have hpow : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by ring
      rw [hpow]
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h2K]
    have hcomb_eq : (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) +
        (N : ℝ) * (2 / (2 ^ (K + 1) : ℝ)) =
        (N : ℝ) * (1 / 2 + 1 / (2 ^ (K + 1) : ℝ)) := by ring
    linarith
  -- Combine lower and upper bounds with division by N > 0
  constructor
  · have hdiv : 1 / 2 - 1 / (2 ^ (K + 1) : ℝ) - (K : ℝ) / (N : ℝ) ≤
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      have hmul : (1 / 2 - 1 / (2 ^ (K + 1) : ℝ) - (K : ℝ) / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) - (K : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    have hK_le : (K : ℝ) / (N : ℝ) < ε / 2 := by
      have : (K : ℝ) / (N : ℝ) ≤ ((K : ℝ) + 1) / (N : ℝ) := by gcongr; linarith
      linarith
    linarith
  · have hdiv : ((muellerSet ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤
        1 / 2 + 1 / (2 ^ (K + 1) : ℝ) + ((K : ℝ) + 1) / (N : ℝ) := by
      rw [div_le_iff₀ hN_pos]
      have hmul : (1 / 2 + 1 / (2 ^ (K + 1) : ℝ) + ((K : ℝ) + 1) / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * (1 / 2 + 1 / (2 ^ (K + 1) : ℝ)) + ((K : ℝ) + 1) := by
        field_simp [hN_pos.ne']
      linarith
    linarith

/--
Müller [Mu11] settled this question in the affirmative: in fact one can take $A$ to be
the set of all integers congruent to $3\cdot 2^i\pmod{2^{i+2}}$ for any $i\geq 0$, which has
density $1/2$.
-/
theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) :=
  ⟨muellerSet_avoidsPowersOfTwo, muellerSet_hasDensity⟩

-- ============================================================================
-- Proof of Müller's upper bound: lowerDensity A ≤ 1 / 2
-- ============================================================================

private lemma ncard_avoidsPowersOfTwo_le_half (A : Set ℕ) (hA : AvoidsPowersOfTwo A)
    {k : ℕ} (hk : 1 ≤ k) :
    (A ∩ Set.Iio (2 ^ k)).ncard ≤ 2 ^ (k - 1) := by
  let S : Set ℕ := A ∩ Set.Ioo 0 (2 ^ k)
  let T : Set ℕ := (fun x => 2 ^ k - x) '' S
  have hS_fin : S.Finite := (Set.finite_Ioo 0 (2 ^ k)).subset Set.inter_subset_right
  have hT_fin : T.Finite := hS_fin.image _
  have hT_sub : T ⊆ Set.Ioo 0 (2 ^ k) := by
    rintro _ ⟨x, ⟨_, hx0, hxk⟩, rfl⟩
    exact ⟨Nat.sub_pos_of_lt hxk, Nat.sub_lt (by positivity) hx0⟩
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro y ⟨hyA, _, _⟩ ⟨x, ⟨hxA, _, hxk⟩, rfl⟩
    exact hA x hxA (2 ^ k - x) hyA k (by omega)
  have hinj : Set.InjOn (fun x : ℕ => 2 ^ k - x) S := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hxk : x < 2 ^ k := hx.2.2
    have hyk : y < 2 ^ k := hy.2.2
    omega
  have hcard_T : T.ncard = S.ncard := by
    have hST : T = ((hS_fin.toFinset.image (fun x : ℕ => 2 ^ k - x)) : Set ℕ) := by
      ext y; simp [T]
    have hS_eq : S = (hS_fin.toFinset : Set ℕ) := (Set.Finite.coe_toFinset hS_fin).symm
    rw [hST, Set.ncard_coe_finset, Finset.card_image_of_injOn (by simpa [← hS_eq] using hinj)]
    exact (Set.ncard_eq_toFinset_card S hS_fin).symm
  have hunion_sub : S ∪ T ⊆ Set.Ioo 0 (2 ^ k) :=
    Set.union_subset Set.inter_subset_right hT_sub
  have h2S : 2 * S.ncard ≤ 2 ^ k - 1 := by
    have h1 : (S ∪ T).ncard ≤ (Set.Ioo 0 (2 ^ k)).ncard :=
      Set.ncard_le_ncard hunion_sub (Set.finite_Ioo 0 (2 ^ k))
    rw [Set.ncard_union_eq hdisj hS_fin hT_fin, hcard_T, ncard_Ioo_zero_nat] at h1
    omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hS_le : S.ncard ≤ 2 ^ (k - 1) - 1 := by omega
  have hsub_all : A ∩ Set.Iio (2 ^ k) ⊆ S ∪ {0} := by
    rintro x ⟨hxA, hxk⟩
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · exact Or.inr rfl
    · exact Or.inl ⟨hxA, hpos, hxk⟩
  have hcard_all : (A ∩ Set.Iio (2 ^ k)).ncard ≤ S.ncard + 1 := by
    calc (A ∩ Set.Iio (2 ^ k)).ncard
        ≤ (S ∪ {0}).ncard := Set.ncard_le_ncard hsub_all (hS_fin.union (Set.finite_singleton 0))
      _ ≤ S.ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le S {0}
      _ = S.ncard + 1 := by simp
  have hpos_half : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/--
Müller also proved this is best possible, in that $A$ with the property in the question has
lower density at most $1/2$.
-/
theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  apply Real.sSup_le _ (by norm_num)
  intro y hy
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hy
  obtain ⟨N₀, hN₀⟩ := hy
  -- Pick k ≥ 1 with N₀ ≤ 2 ^ k
  let k : ℕ := max N₀ 1
  have hk1 : 1 ≤ k := le_max_right N₀ 1
  have hN₀_le : N₀ ≤ 2 ^ k := le_trans (le_max_left N₀ 1) (le_of_lt Nat.lt_two_pow_self)
  have hy_le := hN₀ (2 ^ k) hN₀_le
  have hpd : A.partialDensity Set.univ (2 ^ k) ≤ 1 / 2 := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ncard_Iio_nat]
    have hcard : ((A ∩ Set.Iio (2 ^ k)).ncard : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by
      exact_mod_cast ncard_avoidsPowersOfTwo_le_half A hA hk1
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      cases hk_eq : k with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (k - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ k := by rw [hpow]; ring
    linarith
  exact le_trans hy_le hpd

end Erdos1136

#print axioms Erdos1136.erdos_1136.variants.mueller
#print axioms Erdos1136.erdos_1136.variants.upper_bound
