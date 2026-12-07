import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Gowers–Long (arXiv:1609.08688): Eventual Power Lower Bound for 2-Increasing Sequences

Standalone pure-Mathlib proof of `Arxiv.«1609.08688».maximalLength_pow_eventually` from
`FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean`.
-/

namespace Arxiv.«1609.08688»

/--
Let $a = (a_1, a_2, a_3)$ and $b = (b_1, b_2, b_3)$ be two triples of integers.
Say that $a$ is $2$-less than $b$, or $a <_2 b$, if $a_i < b_i$ for at least
two coordinates $i$.
-/
def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

/--
Since the $2$-less relation is not transitive, we make a further definition to
specify transivity.
-/
def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

/--
Let $F(n)$ be the maximal length of a $2$-increasing sequence of triples with each coordinate
belong to $[n]$ ($= \{1, 2, ..., n\}$).
-/
noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" => maximalLength

section ProofHelpers

private def validSet (n : ℕ) : Set ℕ :=
  { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

private lemma validSet_nonempty (n : ℕ) : (validSet n).Nonempty :=
  ⟨0, [], by simp, List.Pairwise.nil, rfl⟩

private lemma valid_length_le_sq (n : ℕ) {s : List (Fin 3 → ℕ)}
    (hs_range : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs_inc : IsIncreasing₂ s) :
    s.length ≤ n ^ 2 := by
  classical
  by_contra hlt
  have hs_len : n ^ 2 < s.length := Nat.lt_of_not_ge hlt
  let f : Fin s.length → ℕ × ℕ := fun k => (s[k.1] 0, s[k.1] 1)
  let t : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have ht_card : t.card < (Finset.univ : Finset (Fin s.length)).card := by
    simp only [t, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      Nat.card_Icc, Nat.add_sub_cancel, ← sq]
    exact hs_len
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin s.length)), f k ∈ t := by
    intro k _
    have hmem : s[k.1] ∈ s := List.getElem_mem k.isLt
    have h0 := hs_range _ hmem ⟨0, rfl⟩
    have h1 := hs_range _ hmem ⟨1, rfl⟩
    rw [Set.mem_Icc] at h0 h1
    simp only [t, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h0, h1⟩
  obtain ⟨i, _, j, _, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hf
  have h0 : s[i.1] 0 = s[j.1] 0 := congrArg Prod.fst hfij
  have h1 : s[i.1] 1 = s[j.1] 1 := congrArg Prod.snd hfij
  have hnot : ∀ a b : Fin 3 → ℕ, a 0 = b 0 → a 1 = b 1 → ¬a <₂ b := by
    rintro a b ha0 ha1 ⟨p, q, hpq, hp, hq⟩
    have hp2 : p = 2 := by fin_cases p <;> simp_all
    have hq2 : q = 2 := by fin_cases q <;> simp_all
    exact hpq (hp2.trans hq2.symm)
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact hnot _ _ h0 h1 (List.pairwise_iff_getElem.mp hs_inc i.1 j.1 i.2 j.2 hij')
  · exact hnot _ _ h0.symm h1.symm (List.pairwise_iff_getElem.mp hs_inc j.1 i.1 j.2 i.2 hji')

private lemma validSet_bddAbove (n : ℕ) : BddAbove (validSet n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro _ ⟨s, hs_range, hs_inc, rfl⟩
  exact valid_length_le_sq n hs_range hs_inc

private lemma length_le_maximalLength {n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs_range : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs_inc : IsIncreasing₂ s) :
    s.length ≤ F n :=
  le_csSup (validSet_bddAbove n) ⟨s, hs_range, hs_inc, rfl⟩

private lemma exists_maximal_sequence (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ),
      (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧ IsIncreasing₂ s ∧ s.length = F n := by
  have hmem : F n ∈ validSet n := Nat.sSup_mem (validSet_nonempty n) (validSet_bddAbove n)
  rcases hmem with ⟨s, hs_range, hs_inc, hlen⟩
  exact ⟨s, hs_range, hs_inc, hlen⟩

private lemma one_le_maximalLength {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F n := by
  have h1 := length_le_maximalLength (n := n) (s := [fun _ => 1])
    (by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      rintro x ⟨_, rfl⟩
      exact ⟨le_rfl, hn⟩)
    (by simp [IsIncreasing₂])
  simpa using h1

private lemma maximalLength_mono {n m : ℕ} (hnm : n ≤ m) : F n ≤ F m := by
  obtain ⟨s, hs_range, hs_inc, hlen⟩ := exists_maximal_sequence n
  rw [← hlen]
  refine length_le_maximalLength (fun a ha x hx => ?_) hs_inc
  have hmem := hs_range a ha hx
  exact ⟨hmem.1, hmem.2.trans hnm⟩

private lemma maximalLength_supermul (n m : ℕ) : F n * F m ≤ F (n * m) := by
  obtain ⟨s, hs_range, hs_inc, hlen_s⟩ := exists_maximal_sequence n
  obtain ⟨t, ht_range, ht_inc, hlen_t⟩ := exists_maximal_sequence m
  let combine : (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) :=
    fun a b i => (a i - 1) * m + b i
  let prodSeq : List (Fin 3 → ℕ) := s.flatMap fun a => t.map (combine a)
  have hprod_len : prodSeq.length = s.length * t.length := by
    simp [prodSeq, List.length_flatMap, List.map_const']
  have hprod_range : ∀ c ∈ prodSeq, Set.range c ⊆ Set.Icc 1 (n * m) := by
    intro c hc
    simp only [prodSeq, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨a, ha, b, hb, rfl⟩
    rintro _ ⟨i, rfl⟩
    have hai := hs_range a ha ⟨i, rfl⟩
    have hbi := ht_range b hb ⟨i, rfl⟩
    simp only [Set.mem_Icc] at hai hbi ⊢
    dsimp only [combine]
    refine ⟨by omega, ?_⟩
    have hmul : (a i - 1) * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
    have hnm : (n - 1) * m + m = n * m := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  have hprod_inc : IsIncreasing₂ prodSeq := by
    unfold IsIncreasing₂
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [List.pairwise_map]
      refine ht_inc.imp ?_
      intro b₁ b₂ ⟨i, j, hij, hi, hj⟩
      refine ⟨i, j, hij, ?_, ?_⟩
      · dsimp [combine]; omega
      · dsimp [combine]; omega
    · refine List.Pairwise.imp_of_mem ?_ hs_inc
      intro a₁ a₂ ha₁ ha₂ ⟨i, j, hij, hi, hj⟩ x hx y hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨b₁, hb₁, rfl⟩
      rcases hy with ⟨b₂, hb₂, rfl⟩
      have ha₁i := hs_range a₁ ha₁ ⟨i, rfl⟩
      have ha₁j := hs_range a₁ ha₁ ⟨j, rfl⟩
      have hb₁i := ht_range b₁ hb₁ ⟨i, rfl⟩
      have hb₁j := ht_range b₁ hb₁ ⟨j, rfl⟩
      have hb₂i := ht_range b₂ hb₂ ⟨i, rfl⟩
      have hb₂j := ht_range b₂ hb₂ ⟨j, rfl⟩
      simp only [Set.mem_Icc] at ha₁i ha₁j hb₁i hb₁j hb₂i hb₂j
      refine ⟨i, j, hij, ?_, ?_⟩
      · dsimp [combine]
        have hstep : a₁ i * m ≤ (a₂ i - 1) * m := Nat.mul_le_mul_right m (by omega)
        have hadd : (a₁ i - 1) * m + m = a₁ i * m := by
          cases h : a₁ i with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        omega
      · dsimp [combine]
        have hstep : a₁ j * m ≤ (a₂ j - 1) * m := Nat.mul_le_mul_right m (by omega)
        have hadd : (a₁ j - 1) * m + m = a₁ j * m := by
          cases h : a₁ j with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        omega
  calc F n * F m = s.length * t.length := by rw [hlen_s, hlen_t]
    _ = prodSeq.length := hprod_len.symm
    _ ≤ F (n * m) := length_le_maximalLength hprod_range hprod_inc

private lemma maximalLength_pow_le (n k : ℕ) : (F n) ^ k ≤ F (n ^ k) := by
  induction k with
  | zero =>
    simpa using one_le_maximalLength (n := 1) le_rfl
  | succ k ih =>
    calc (F n) ^ (k + 1) = (F n) ^ k * F n := pow_succ _ _
      _ ≤ F (n ^ k) * F n := Nat.mul_le_mul_right _ ih
      _ ≤ F (n ^ k * n) := maximalLength_supermul _ _
      _ = F (n ^ (k + 1)) := by rw [pow_succ]

end ProofHelpers

/-- Moreover, for every $\beta < \alpha$ and all sufficiently large $m$ we have
$F(m) \geq m^{\beta}$. -/
theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  rw [Filter.eventually_atTop]
  by_cases hb0 : b ≤ 0
  · refine ⟨1, fun m hm => ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : (m : ℝ) ^ b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 hb0
    have h2 : (1 : ℝ) ≤ (F m : ℝ) := by exact_mod_cast one_le_maximalLength hm
    exact h1.trans h2
  · have hb_pos : 0 < b := lt_of_not_ge hb0
    have heb_pos : 0 < e - b := sub_pos.mpr hb
    let K : ℕ := Nat.ceil (b / (e - b))
    refine ⟨n ^ K, fun m hm => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by omega)) hm
    let k : ℕ := Nat.log n m
    have hk_ge_K : K ≤ k := Nat.le_log_of_pow_le hn hm
    have hpow_le : n ^ k ≤ m := Nat.pow_log_le_self n hm_pos.ne'
    have hm_lt_pow : m < n ^ (k + 1) := Nat.lt_pow_succ_log_self hn m
    have hK_ineq : b ≤ (K : ℝ) * (e - b) := by
      have hdiv : b / (e - b) ≤ (K : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ heb_pos).mp hdiv
    have hk_ineq : b ≤ (k : ℝ) * (e - b) := by
      have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_K
      nlinarith
    have hexp_le : ((k : ℝ) + 1) * b ≤ (k : ℝ) * e := by linarith
    have hm_le_real : (m : ℝ) ≤ ((n ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt_pow.le
    calc (m : ℝ) ^ b
        ≤ ((n ^ (k + 1) : ℕ) : ℝ) ^ b := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_real hb_pos.le
      _ = ((n : ℝ) ^ ((k : ℝ) + 1)) ^ b := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      _ = (n : ℝ) ^ (((k : ℝ) + 1) * b) := by rw [← Real.rpow_mul hn_pos.le]
      _ ≤ (n : ℝ) ^ ((k : ℝ) * e) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      _ = ((n : ℝ) ^ e) ^ (k : ℝ) := by rw [← Real.rpow_mul hn_pos.le, mul_comm]
      _ = ((n : ℝ) ^ e) ^ k := Real.rpow_natCast _ k
      _ = (F n : ℝ) ^ k := by rw [← h]
      _ = (((F n) ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]
      _ ≤ (F (n ^ k) : ℝ) := by exact_mod_cast maximalLength_pow_le n k
      _ ≤ (F m : ℝ) := by exact_mod_cast maximalLength_mono hpow_le

end Arxiv.«1609.08688»

#print axioms Arxiv.«1609.08688».maximalLength_pow_eventually
