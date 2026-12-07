import Mathlib

/-!
# Generic Continuous-to-Discrete Bridge and Kronecker Base-B Certification for `Constant1a.C1a`

This module contains:
1. The verbatim definition of `Constant1a.C1a` from `FormalConjectures/OptimizationConstants/1a.lean`.
2. Pure `Nat` Kronecker base-`B` binary-tree digit verification (`checkDigitsLeList`, `sumDigitsList`)
   and its algebraic soundness theorem (`kronecker_conv_le`), proving `∀ k < 2 * N, conv a k ≤ M`
   from `checkDigitsLeList (P * P) (powList B (d + 1)) M = true`.
3. The continuous-to-discrete step-function bridge (`c1a_le_of_step_bound`), proving
   `Constant1a.C1a ≤ (2 * N * M : ℝ) / (S : ℝ) ^ 2` for any nonnegative step function with
   `N ≥ 1`, `S = ∑ i < N, a i > 0`, and `∀ k < 2 * N, conv a k ≤ M`.
-/

open MeasureTheory Set

namespace Constant1a

/-- Verbatim from `FormalConjectures/OptimizationConstants/1a.lean`. -/
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

end Constant1a

namespace WorldRecordC1a

/-! ## Part 1: Pure `Nat` Kronecker Base-`B` Verification -/

def digit (P B k : ℕ) : ℕ := (P / B ^ k) % B

def powList (B : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 =>
    let rest := powList B d
    match rest with
    | [] => [B]
    | h :: _ => (h * h) :: rest

def checkDigitsLeList (q : ℕ) : List ℕ → ℕ → Bool
  | [], M => decide (q ≤ M)
  | b :: rest, M => checkDigitsLeList (q % b) rest M && checkDigitsLeList (q / b) rest M

lemma checkDigitsLeList_cons {q b : ℕ} {rest : List ℕ} {M : ℕ}
    (hlo : checkDigitsLeList (q % b) rest M = true)
    (hhi : checkDigitsLeList (q / b) rest M = true) :
    checkDigitsLeList q (b :: rest) M = true := by
  simp [checkDigitsLeList, hlo, hhi]

def sumDigitsList (q : ℕ) : List ℕ → ℕ
  | [] => q
  | b :: rest => sumDigitsList (q % b) rest + sumDigitsList (q / b) rest

def discreteConv (N : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i + j = k then a i * a j else 0

lemma powList_succ (B d : ℕ) : powList B (d + 1) = B ^ (2 ^ d) :: powList B d := by
  induction d with
  | zero => simp [powList]
  | succ d ih =>
    change (match powList B (d + 1) with | [] => [B] | h :: _ => (h * h) :: powList B (d + 1)) = _
    rw [ih]
    dsimp only
    congr 1
    rw [← pow_add, pow_succ, mul_two]

lemma digit_mod_pow {q B m k : ℕ} (hkm : k < m) :
    digit (q % B ^ m) B k = digit q B k := by
  unfold digit
  have hdiv : B ^ (k + 1) ∣ B ^ m := pow_dvd_pow B (Nat.succ_le_of_lt hkm)
  obtain ⟨c, hc⟩ := hdiv
  rw [hc, pow_succ, mul_assoc]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

lemma digit_div_pow {q B m r : ℕ} :
    digit (q / B ^ m) B r = digit q B (m + r) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add]

lemma checkDigitsLeList_sound {q B d M : ℕ} (hB : 0 < B) (hMB : M < B)
    (h : checkDigitsLeList q (powList B d) M = true) :
    q < B ^ (2 ^ d) ∧ ∀ k < 2 ^ d, digit q B k ≤ M := by
  induction d generalizing q with
  | zero =>
    simp only [powList, checkDigitsLeList, decide_eq_true_eq] at h
    refine ⟨by simpa using lt_of_le_of_lt h hMB, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold digit
    rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (lt_of_le_of_lt h hMB)]
    exact h
  | succ d ih =>
    rw [powList_succ] at h
    simp only [checkDigitsLeList, Bool.and_eq_true] at h
    have hlo := ih h.1
    have hhi := ih h.2
    have hbpos : 0 < B ^ (2 ^ d) := pow_pos hB _
    refine ⟨?_, ?_⟩
    · have hq : q = q % B ^ (2 ^ d) + B ^ (2 ^ d) * (q / B ^ (2 ^ d)) :=
        (Nat.mod_add_div q (B ^ (2 ^ d))).symm
      rw [pow_succ, mul_two, pow_add]
      calc q = q % B ^ (2 ^ d) + B ^ (2 ^ d) * (q / B ^ (2 ^ d)) := hq
        _ < B ^ (2 ^ d) + B ^ (2 ^ d) * (q / B ^ (2 ^ d)) :=
            Nat.add_lt_add_right (Nat.mod_lt q hbpos) _
        _ = B ^ (2 ^ d) * (q / B ^ (2 ^ d) + 1) := by ring
        _ ≤ B ^ (2 ^ d) * B ^ (2 ^ d) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhi.1)
    · intro k hk
      by_cases hkm : k < 2 ^ d
      · rw [← digit_mod_pow hkm]
        exact hlo.2 k hkm
      · have hr : k - 2 ^ d < 2 ^ d := by
          rw [pow_succ, mul_two] at hk; omega
        have hk_eq : k = 2 ^ d + (k - 2 ^ d) := by omega
        rw [hk_eq, ← digit_div_pow]
        exact hhi.2 (k - 2 ^ d) hr

lemma sumDigitsList_eq {q B d : ℕ} (hB : 0 < B) (hq : q < B ^ (2 ^ d)) :
    sumDigitsList q (powList B d) = ∑ i ∈ Finset.range (2 ^ d), digit q B i := by
  induction d generalizing q with
  | zero =>
    simp only [powList, sumDigitsList, pow_zero, Finset.range_one, Finset.sum_singleton, digit,
      Nat.div_one]
    rw [Nat.mod_eq_of_lt (by simpa using hq)]
  | succ d ih =>
    rw [powList_succ, sumDigitsList]
    have hbpos : 0 < B ^ (2 ^ d) := pow_pos hB _
    have hlo_lt : q % B ^ (2 ^ d) < B ^ (2 ^ d) := Nat.mod_lt q hbpos
    have hhi_lt : q / B ^ (2 ^ d) < B ^ (2 ^ d) := by
      rw [Nat.div_lt_iff_lt_mul hbpos, ← pow_add, ← mul_two, ← pow_succ]
      exact hq
    rw [ih hlo_lt, ih hhi_lt, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      exact digit_mod_pow (Finset.mem_range.mp hi)
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact digit_div_pow

lemma eq_sum_digits {q B m : ℕ} (hB : 0 < B) (hq : q < B ^ m) :
    q = ∑ k ∈ Finset.range m, digit q B k * B ^ k := by
  induction m generalizing q with
  | zero =>
    simp only [pow_zero] at hq
    have : q = 0 := by omega
    simp [this]
  | succ m ih =>
    have hdiv_lt : q / B < B ^ m := by
      rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      exact hq
    have hstep := ih hdiv_lt
    rw [Finset.sum_range_succ']
    have h0 : digit q B 0 * B ^ 0 = q % B := by simp [digit]
    rw [h0]
    have htail : ∑ k ∈ Finset.range m, digit q B (k + 1) * B ^ (k + 1) =
        (∑ k ∈ Finset.range m, digit (q / B) B k * B ^ k) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd : digit (q / B) B k = digit q B (k + 1) := by
        simpa [pow_one, add_comm] using (@digit_div_pow q B 1 k)
      rw [hd, pow_succ]
      ring
    rw [htail, ← hstep, mul_comm, Nat.div_add_mod]

lemma digit_sum_base {B m : ℕ} (c : ℕ → ℕ) (hc : ∀ k < m, c k < B) (k : ℕ) (hk : k < m) :
    digit (∑ i ∈ Finset.range m, c i * B ^ i) B k = c k := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hc k hk)
  -- Split sum at k: lo (< k), k, hi (> k)
  have hsplit : ∑ i ∈ Finset.range m, c i * B ^ i =
      (∑ i ∈ Finset.range k, c i * B ^ i) +
      B ^ k * (c k + B * ∑ r ∈ Finset.range (m - k - 1), c (k + 1 + r) * B ^ r) := by
    have hm1 : m = k + (m - k) := by omega
    have hm2 : m - k = 1 + (m - k - 1) := by omega
    have htail_eq : ∑ i ∈ Finset.range (m - k - 1), c (k + 1 + i) * B ^ (k + 1 + i) =
        B ^ k * (B * ∑ r ∈ Finset.range (m - k - 1), c (k + 1 + r) * B ^ r) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add, pow_succ]
      ring
    conv_lhs => rw [hm1, Finset.sum_range_add]
    congr 1
    have hsplit2 : ∑ x ∈ Finset.range (m - k), c (k + x) * B ^ (k + x) =
        c k * B ^ k + ∑ r ∈ Finset.range (m - k - 1), c (k + 1 + r) * B ^ (k + 1 + r) := by
      conv_lhs => rw [hm2, Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]
      simp only [add_zero, add_assoc]
    rw [hsplit2, htail_eq]
    ring
  have hlo_lt : ∑ i ∈ Finset.range k, c i * B ^ i < B ^ k := by
    clear hsplit
    have hlo_gen : ∀ n ≤ m, ∑ i ∈ Finset.range n, c i * B ^ i < B ^ n := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        have hcn : c n < B := hc n (by omega)
        have hih : ∑ i ∈ Finset.range n, c i * B ^ i < B ^ n := ihn (by omega)
        calc ∑ i ∈ Finset.range n, c i * B ^ i + c n * B ^ n
            < B ^ n + c n * B ^ n := Nat.add_lt_add_right hih _
          _ = (c n + 1) * B ^ n := by ring
          _ ≤ B * B ^ n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hcn)
          _ = B ^ (n + 1) := by rw [pow_succ, mul_comm]
    exact hlo_gen k hk.le
  unfold digit
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hB k), Nat.div_eq_of_lt hlo_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc k hk)]

lemma discreteConv_le_bound {N Amax : ℕ} {a : ℕ → ℕ} (ha : ∀ i < N, a i ≤ Amax) (k : ℕ) :
    discreteConv N a k ≤ N * (Amax * Amax) := by
  unfold discreteConv
  calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (if i + j = k then a i * a j else 0)
      ≤ ∑ i ∈ Finset.range N, (Amax * Amax) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiN := Finset.mem_range.mp hi
        by_cases hjk : k - i < N ∧ i + (k - i) = k
        · rw [Finset.sum_eq_single (k - i)]
          · simp only [hjk.2, ↓reduceIte]
            exact Nat.mul_le_mul (ha i hiN) (ha (k - i) hjk.1)
          · intro j _ hne
            have : i + j ≠ k := by omega
            simp [this]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hjk.1) hnot
        · have hzero : ∀ j ∈ Finset.range N, (if i + j = k then a i * a j else 0) = 0 := by
            intro j hj
            have hjN := Finset.mem_range.mp hj
            have : i + j ≠ k := by omega
            simp [this]
          rw [Finset.sum_eq_zero hzero]
          exact Nat.zero_le _
    _ = N * (Amax * Amax) := by simp

lemma sq_sum_eq_sum_discreteConv {N B : ℕ} (a : ℕ → ℕ) :
    (∑ i ∈ Finset.range N, a i * B ^ i) * (∑ j ∈ Finset.range N, a j * B ^ j) =
      ∑ k ∈ Finset.range (2 * N), discreteConv N a k * B ^ k := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (a i * a j) * B ^ (i + j)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  · symm
    simp_rw [discreteConv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i + j < 2 * N := by
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    rw [Finset.sum_eq_single (i + j)]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hij) hnot

theorem kronecker_conv_le {P B d Amax M : ℕ} (hB : 0 < B)
    (hAmaxB : Amax < B) (hMB : M < B)
    (hNoCarry : 2 ^ d * (Amax * Amax) < B)
    (hCheckP : checkDigitsLeList P (powList B d) Amax = true)
    (hCheckQ : checkDigitsLeList (P * P) (powList B (d + 1)) M = true) :
    ∀ k < 2 * 2 ^ d, discreteConv (2 ^ d) (digit P B) k ≤ M := by
  have hP := checkDigitsLeList_sound hB hAmaxB hCheckP
  have hQ := checkDigitsLeList_sound hB hMB hCheckQ
  have hPeq : P = ∑ i ∈ Finset.range (2 ^ d), digit P B i * B ^ i := eq_sum_digits hB hP.1
  have hQeq : P * P = ∑ k ∈ Finset.range (2 * 2 ^ d), discreteConv (2 ^ d) (digit P B) k * B ^ k := by
    conv_lhs => rw [hPeq]
    exact sq_sum_eq_sum_discreteConv (digit P B)
  have hconv_lt : ∀ k < 2 * 2 ^ d, discreteConv (2 ^ d) (digit P B) k < B := fun k _ =>
    lt_of_le_of_lt (discreteConv_le_bound hP.2 k) hNoCarry
  intro k hk
  have hdig : discreteConv (2 ^ d) (digit P B) k = digit (P * P) B k := by
    rw [hQeq]
    exact (digit_sum_base (discreteConv (2 ^ d) (digit P B)) hconv_lt k hk).symm
  rw [hdig]
  have hk' : k < 2 ^ (d + 1) := by rw [pow_succ, mul_comm]; exact hk
  exact hQ.2 k hk'

/-! ## Part 2: Continuous-to-Discrete Step-Function Bridge for `Constant1a.C1a` -/

noncomputable def binInterval (N : ℕ) (i : ℕ) : Set ℝ :=
  Set.Ico (- (1 : ℝ) / 4 + (i : ℝ) / (2 * (N : ℝ)))
          (- (1 : ℝ) / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ)))

noncomputable def stepFn (N : ℕ) (a : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (binInterval N i).indicator (fun _ => (a i : ℝ)) x

lemma stepFn_nonneg (N : ℕ) (a : ℕ → ℕ) : 0 ≤ stepFn N a := by
  intro x
  unfold stepFn
  exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) x

lemma measure_union_null_right {s t : Set ℝ} (ht : volume t = 0) :
    volume (s ∪ t) = volume s :=
  le_antisymm ((measure_union_le s t).trans (by simp [ht])) (measure_mono subset_union_left)

lemma stepFn_memLp (N : ℕ) (a : ℕ → ℕ) : MemLp (stepFn N a) 2 := by
  have hfn : ∀ s : Finset ℕ, MemLp (fun x => ∑ i ∈ s, (binInterval N i).indicator (fun _ => (a i : ℝ)) x) 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
    | insert i s his ih =>
      have hmeas : MeasurableSet (binInterval N i) := measurableSet_Ico
      have hfin : volume (binInterval N i) ≠ ⊤ := measure_Ico_lt_top.ne
      have hterm : MemLp ((binInterval N i).indicator (fun _ => (a i : ℝ))) 2 volume :=
        memLp_indicator_const 2 hmeas.nullMeasurableSet (a i : ℝ) (Or.inr hfin)
      have hadd := hterm.add ih
      have heq : (fun x => ∑ j ∈ insert i s, (binInterval N j).indicator (fun _ => (a j : ℝ)) x) =
          ((binInterval N i).indicator (fun _ => (a i : ℝ))) +
          (fun x => ∑ j ∈ s, (binInterval N j).indicator (fun _ => (a j : ℝ)) x) := by
        ext x; simp [Finset.sum_insert his]
      rw [heq]; exact hadd
  exact hfn (Finset.range N)

lemma intervalIntegral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  have hgen : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hjt iht =>
      simp_rw [Finset.sum_insert hjt]
      exact (ht j (Finset.mem_insert_self j t)).add
        (iht (fun k hk => ht k (Finset.mem_insert_of_mem hk)))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hi := hf i (Finset.mem_insert_self i s)
    have hs := hgen s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hi hs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma integrable_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ s, f i x) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma integral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hi := hf i (Finset.mem_insert_self i s)
    have hs := integrable_finset_sum_aux s f (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [MeasureTheory.integral_add hi hs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma integral_stepFn_Icc (N : ℕ) (hN : 0 < N) (a : ℕ → ℕ) :
    ∫ x in (- 1 / 4 : ℝ)..(1 / 4 : ℝ), stepFn N a x =
      (∑ i ∈ Finset.range N, (a i : ℝ)) / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  unfold stepFn
  rw [intervalIntegral_finset_sum_aux (Finset.range N) _ _ _ (fun i _ => ?_)]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hle1 : (-1 / 4 : ℝ) ≤ -1 / 4 + (i : ℝ) / (2 * (N : ℝ)) := by
      have : (0 : ℝ) ≤ (i : ℝ) / (2 * (N : ℝ)) := by positivity
      linarith
    have hle2 : -1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ)) ≤ (1 / 4 : ℝ) := by
      have hi1 : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hiN
      have hdiv : ((i : ℝ) + 1) / (2 * (N : ℝ)) ≤ (N : ℝ) / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hi1 h2Npos.le
      have hhalf : (N : ℝ) / (2 * (N : ℝ)) = 1 / 2 := by field_simp
      linarith
    have hlt_mid : -1 / 4 + (i : ℝ) / (2 * (N : ℝ)) < -1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ)) := by
      have : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
      have hadd : ((i : ℝ) + 1) / (2 * (N : ℝ)) = (i : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) :=
        add_div _ _ _
      linarith
    have hle_mid : -1 / 4 + (i : ℝ) / (2 * (N : ℝ)) ≤ -1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ)) :=
      hlt_mid.le
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
    have hmeas_bin : MeasurableSet (binInterval N i) := measurableSet_Ico
    rw [MeasureTheory.setIntegral_indicator hmeas_bin]
    have hsub : Set.Ico (-1 / 4 + (i : ℝ) / (2 * (N : ℝ))) (-1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ))) ⊆
        Set.Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) := fun x hx => ⟨hle1.trans hx.1, hx.2.le.trans hle2⟩
    have hmeas_eq : volume (Set.Ioc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩ binInterval N i) =
        volume (binInterval N i) := by
      unfold binInterval
      have h1 : Set.Ioc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩
          Set.Ico (-1 / 4 + (i : ℝ) / (2 * (N : ℝ))) (-1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ))) =
          Set.Ioo (-1 / 4 + (i : ℝ) / (2 * (N : ℝ))) (-1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ))) ∪
          (if i = 0 then ∅ else {-1 / 4 + (i : ℝ) / (2 * (N : ℝ))}) := by
        ext x
        by_cases hi0 : i = 0
        · subst hi0; simp only [Nat.cast_zero, zero_div, add_zero, ↓reduceIte, union_empty,
            mem_inter_iff, mem_Ioc, mem_Ico, mem_Ioo]
          constructor
          · rintro ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩; exact ⟨hx1, hx2⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨⟨hx1, hx2.le.trans hle2⟩, ⟨hx1.le, hx2⟩⟩
        · have hipos : (0 : ℝ) < (i : ℝ) / (2 * (N : ℝ)) := by
            have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
            positivity
          simp only [hi0, ↓reduceIte, mem_inter_iff, mem_Ioc, mem_Ico, mem_union, mem_Ioo,
            mem_singleton_iff]
          constructor
          · rintro ⟨_, ⟨hx1, hx2⟩⟩
            rcases eq_or_lt_of_le hx1 with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hlt, hx2⟩
          · rintro (⟨hx1, hx2⟩ | rfl)
            · exact ⟨⟨by linarith, hx2.le.trans hle2⟩, ⟨hx1.le, hx2⟩⟩
            · exact ⟨⟨by linarith, hle_mid.trans hle2⟩, ⟨le_rfl, hlt_mid⟩⟩
      rw [h1]
      by_cases hi0 : i = 0
      · simp [hi0, Real.volume_Ioo, Real.volume_Ico]
      · simp only [hi0, ↓reduceIte]
        rw [measure_union_null_right (measure_singleton _), Real.volume_Ioo, Real.volume_Ico]
    rw [MeasureTheory.setIntegral_const, Measure.real, hmeas_eq]
    unfold binInterval
    rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    have hdiff : (-1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ))) - (-1 / 4 + (i : ℝ) / (2 * (N : ℝ))) =
        1 / (2 * (N : ℝ)) := by
      have hadd : ((i : ℝ) + 1) / (2 * (N : ℝ)) = (i : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) :=
        add_div _ _ _
      linarith
    rw [hdiff]
    ring
  · have hmeas_bin : MeasurableSet (binInterval N i) := measurableSet_Ico
    have hfin_bin : volume (binInterval N i) ≠ ⊤ := measure_Ico_lt_top.ne
    exact ((integrable_indicator_iff hmeas_bin).mpr (integrableOn_const (hs := hfin_bin) (C := (a i : ℝ)))).intervalIntegrable

lemma volume_inter_bin_reflect (N : ℕ) (hN : 0 < N) (i j : ℕ) (t : ℝ) :
    (volume {x : ℝ | t - x ∈ binInterval N i ∧ x ∈ binInterval N j}).toReal =
      max 0 (min (1 / (2 * (N : ℝ)) - |(t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ))|)
                 (1 / (2 * (N : ℝ)))) := by
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  set h : ℝ := 1 / (2 * (N : ℝ))
  have hhpos : 0 < h := by positivity
  set u : ℝ := -1 / 4 + (j : ℝ) * h
  set v : ℝ := t + 1 / 4 - (i : ℝ) * h
  have hset : {x : ℝ | t - x ∈ binInterval N i ∧ x ∈ binInterval N j} =
      Set.Ioo (max u (v - h)) (min (u + h) v) ∪
      ({x : ℝ | x = u ∧ v - h < u ∧ u < v} ∪ {x : ℝ | x = v ∧ u ≤ v ∧ v < u + h}) := by
    ext x
    simp only [mem_ofPred_eq, binInterval, mem_Ico, mem_union, mem_Ioo, lt_min_iff, max_lt_iff]
    have hi_eq : -1 / 4 + (i : ℝ) / (2 * (N : ℝ)) = -1 / 4 + (i : ℝ) * h := by simp [h, div_eq_mul_inv]
    have hi1_eq : -1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ)) = -1 / 4 + (i : ℝ) * h + h := by
      simp only [h]; ring
    have hj_eq : -1 / 4 + (j : ℝ) / (2 * (N : ℝ)) = u := by simp [u, h, div_eq_mul_inv]
    have hj1_eq : -1 / 4 + ((j : ℝ) + 1) / (2 * (N : ℝ)) = u + h := by
      simp only [u, h]; ring
    rw [hi_eq, hi1_eq, hj_eq, hj1_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hv1 : v - h < x := by simp only [v]; linarith
      have hv2 : x ≤ v := by simp only [v]; linarith
      rcases eq_or_lt_of_le h3 with rfl | h3lt
      · rcases eq_or_lt_of_le hv2 with huv | hv2lt
        · exact Or.inr (Or.inr ⟨huv, huv.le, huv ▸ h4⟩)
        · exact Or.inr (Or.inl ⟨rfl, hv1, hv2lt⟩)
      · rcases eq_or_lt_of_le hv2 with rfl | hv2lt
        · exact Or.inr (Or.inr ⟨rfl, h3, h4⟩)
        · exact Or.inl ⟨⟨h3lt, hv1⟩, ⟨h4, hv2lt⟩⟩
    · rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · exact ⟨⟨by simp only [v] at h4; linarith, by simp only [v] at h2; linarith⟩, ⟨h1.le, h3⟩⟩
      · exact ⟨⟨by simp only [v] at h2; linarith, by simp only [v] at h1; linarith⟩, ⟨le_rfl, by linarith⟩⟩
      · exact ⟨⟨by simp only [v]; linarith, by simp only [v]; linarith⟩, ⟨h1, h2⟩⟩
  have hnull1 : volume {x : ℝ | x = u ∧ v - h < u ∧ u < v} = 0 :=
    measure_mono_null (fun x hx => hx.1) (measure_singleton u)
  have hnull2 : volume {x : ℝ | x = v ∧ u ≤ v ∧ v < u + h} = 0 :=
    measure_mono_null (fun x hx => hx.1) (measure_singleton v)
  have hnull : volume ({x : ℝ | x = u ∧ v - h < u ∧ u < v} ∪ {x : ℝ | x = v ∧ u ≤ v ∧ v < u + h}) = 0 :=
    measure_union_null hnull1 hnull2
  rw [hset, measure_union_null_right hnull]
  rw [Real.volume_Ioo]
  have hmin_sub_max : min (u + h) v - max u (v - h) =
      h - |(t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ))| := by
    have hd : v - u - h = (t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ)) := by
      simp only [u, v, h]; ring
    rw [← hd]
    rcases le_total (v - u) h with hle | hge
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
  have hle_h : min (u + h) v - max u (v - h) ≤ h := by
    rw [hmin_sub_max]
    linarith [abs_nonneg ((t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ)))]
  rw [← hmin_sub_max, min_eq_left hle_h]
  rcases le_total 0 (min (u + h) v - max u (v - h)) with hnn | hnp
  · rw [ENNReal.toReal_ofReal hnn, max_eq_right hnn]
  · rw [ENNReal.ofReal_eq_zero.mpr hnp, ENNReal.toReal_zero, max_eq_left hnp]

lemma autoconv_stepFn_le (N : ℕ) (hN : 0 < N) (a : ℕ → ℕ) (M : ℕ)
    (hM : ∀ k < 2 * N, discreteConv N a k ≤ M) (t : ℝ) :
    ∫ x, stepFn N a (t - x) * stepFn N a x ≤ (M : ℝ) / (2 * (N : ℝ)) := by
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  set h : ℝ := 1 / (2 * (N : ℝ))
  have hhpos : 0 < h := by positivity
  -- Expand product of two finite sums
  have hprod : ∀ x, stepFn N a (t - x) * stepFn N a x =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ({y : ℝ | t - y ∈ binInterval N i ∧ y ∈ binInterval N j}).indicator
          (fun _ => ((a i * a j : ℕ) : ℝ)) x := by
    intro x
    unfold stepFn
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : t - x ∈ binInterval N i <;> by_cases hj : x ∈ binInterval N j <;>
      simp [hi, hj, Nat.cast_mul]
  have hint_pair : ∀ i j, Integrable
      (({y : ℝ | t - y ∈ binInterval N i ∧ y ∈ binInterval N j}).indicator
        (fun _ => ((a i * a j : ℕ) : ℝ))) := by
    intro i j
    have hmeas : MeasurableSet {y : ℝ | t - y ∈ binInterval N i ∧ y ∈ binInterval N j} :=
      (measurableSet_Ico.preimage (measurable_const.sub measurable_id)).inter measurableSet_Ico
    have hfin : volume {y : ℝ | t - y ∈ binInterval N i ∧ y ∈ binInterval N j} < ⊤ :=
      lt_of_le_of_lt (measure_mono fun y hy => hy.2) measure_Ico_lt_top
    exact (integrable_indicator_iff hmeas).mpr (integrableOn_const (hs := hfin.ne) (C := ((a i * a j : ℕ) : ℝ)))
  simp_rw [hprod]
  rw [integral_finset_sum_aux _ _ (fun i _ => integrable_finset_sum_aux _ _ (fun j _ => hint_pair i j))]
  have hinner : ∀ i ∈ Finset.range N,
      ∫ x, ∑ j ∈ Finset.range N,
        ({y : ℝ | t - y ∈ binInterval N i ∧ y ∈ binInterval N j}).indicator
          (fun _ => ((a i * a j : ℕ) : ℝ)) x =
      ∑ j ∈ Finset.range N, ((a i * a j : ℕ) : ℝ) *
        max 0 (h - |(t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) * h|) := by
    intro i _
    rw [integral_finset_sum_aux _ _ (fun j _ => hint_pair i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmeas : MeasurableSet {y : ℝ | t - y ∈ binInterval N i ∧ y ∈ binInterval N j} :=
      (measurableSet_Ico.preimage (measurable_const.sub measurable_id)).inter measurableSet_Ico
    rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_comm, Measure.real, volume_inter_bin_reflect N hN i j t]
    have hle_h : h - |(t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ))| ≤ h := by
      linarith [abs_nonneg ((t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ)))]
    rw [min_eq_left hle_h]
    simp only [h, div_eq_mul_inv, one_mul]
  rw [Finset.sum_congr rfl hinner]
  -- Group by k = i + j ∈ Finset.range (2 * N)
  have hgroup : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((a i * a j : ℕ) : ℝ) * max 0 (h - |(t + 1 / 2) - ((i : ℝ) + (j : ℝ) + 1) * h|) =
      ∑ k ∈ Finset.range (2 * N),
        (discreteConv N a k : ℝ) * max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|) := by
    symm
    simp_rw [discreteConv, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i + j < 2 * N := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · simp [Nat.cast_add]
    · intro k _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hij) hnot
  rw [hgroup]
  -- Bound each discreteConv N a k by M
  have hleM : ∑ k ∈ Finset.range (2 * N),
      (discreteConv N a k : ℝ) * max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|) ≤
      (M : ℝ) * ∑ k ∈ Finset.range (2 * N), max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM k (Finset.mem_range.mp hk)) (le_max_left _ _)
  -- Partition of unity: ∑_{k < 2N} max 0 (h - |u - (k+1)*h|) ≤ h
  set u : ℝ := (t + 1 / 2) / h
  have htent_sum : ∑ k ∈ Finset.range (2 * N), max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|) ≤ h := by
    -- Let m = ⌊u⌋ : ℤ. Only k with (k : ℤ) + 1 = m or (k : ℤ) + 1 = m + 1 can have nonzero term!
    set m : ℤ := Int.floor u
    have hm1 : (m : ℝ) ≤ u := Int.floor_le u
    have hm2 : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
    have hterm_eq : ∀ k : ℕ, max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|) =
        h * max 0 (1 - |u - ((k : ℝ) + 1)|) := by
      intro k
      have hu : t + 1 / 2 = u * h := (div_mul_cancel₀ _ hhpos.ne').symm
      rw [hu, ← sub_mul, abs_mul, abs_of_pos hhpos]
      have : h - |u - ((k : ℝ) + 1)| * h = h * (1 - |u - ((k : ℝ) + 1)|) := by ring
      rw [this, mul_max_of_nonneg _ _ hhpos.le, mul_zero]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    suffices hsum1 : ∑ k ∈ Finset.range (2 * N), max 0 (1 - |u - ((k : ℝ) + 1)|) ≤ 1 by
      nlinarith
    -- Every k with (k : ℤ) + 1 ∉ {m, m + 1} has |u - (k+1)| ≥ 1, so max 0 (1 - |...|) = 0!
    have hzero_other : ∀ k ∈ Finset.range (2 * N),
        (k : ℤ) + 1 ≠ m → (k : ℤ) + 1 ≠ m + 1 → max 0 (1 - |u - ((k : ℝ) + 1)|) = 0 := by
      intro k _ h1 h2
      have hge1 : 1 ≤ |u - ((k : ℝ) + 1)| := by
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hk_le : ((k : ℝ) + 1) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hgt2 : m + 1 < (k : ℤ) + 1 := lt_of_le_of_ne (Int.add_one_le_of_lt hgt) h2.symm
          have hk_ge : (m : ℝ) + 1 + 1 ≤ ((k : ℝ) + 1) := by exact_mod_cast Int.add_one_le_of_lt hgt2
          rw [abs_of_nonpos (by linarith)]; linarith
      exact max_eq_left (by linarith)
    -- Bound sum over range (2*N) by sum over the at most 2 integers m-1 and m
    have hsub_sum : ∑ k ∈ Finset.range (2 * N), max 0 (1 - |u - ((k : ℝ) + 1)|) ≤
        max 0 (1 - |u - (m : ℝ)|) + max 0 (1 - |u - ((m : ℝ) + 1)|) := by
      set S2 : Finset ℕ := (Finset.range (2 * N)).filter (fun k : ℕ => (k : ℤ) + 1 = m ∨ (k : ℤ) + 1 = m + 1)
      have hfeq : ∑ k ∈ Finset.range (2 * N), max 0 (1 - |u - ((k : ℝ) + 1)|) =
          ∑ k ∈ S2, max 0 (1 - |u - ((k : ℝ) + 1)|) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
        simp only [S2, Finset.mem_filter, not_and, not_or] at hnot
        exact hzero_other k hk (hnot hk).1 (hnot hk).2
      rw [hfeq]
      set S_a : Finset ℕ := S2.filter (fun k : ℕ => (k : ℤ) + 1 = m)
      set S_b : Finset ℕ := S2.filter (fun k : ℕ => (k : ℤ) + 1 = m + 1)
      have hcov : S2 ⊆ S_a ∪ S_b := by
        intro k hk
        simp only [S2, S_a, S_b, Finset.mem_union, Finset.mem_filter] at hk ⊢
        rcases hk.2 with h1 | h2
        · exact Or.inl ⟨hk, h1⟩
        · exact Or.inr ⟨hk, h2⟩
      have hdisj : Disjoint S_a S_b := by
        rw [Finset.disjoint_left]
        intro k hka hkb
        simp only [S_a, S_b, Finset.mem_filter] at hka hkb
        omega
      have h1 : ∑ k ∈ S2, max 0 (1 - |u - ((k : ℝ) + 1)|) ≤
          ∑ k ∈ S_a, max 0 (1 - |u - ((k : ℝ) + 1)|) +
          ∑ k ∈ S_b, max 0 (1 - |u - ((k : ℝ) + 1)|) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => le_max_left _ _)
      have hSa_le : ∑ k ∈ S_a, max 0 (1 - |u - ((k : ℝ) + 1)|) ≤ max 0 (1 - |u - (m : ℝ)|) := by
        rcases Finset.eq_empty_or_nonempty S_a with he | ⟨k0, hk0⟩
        · rw [he, Finset.sum_empty]; exact le_max_left _ _
        · have hsing : S_a = {k0} := by
            ext k; simp only [Finset.mem_singleton]
            constructor
            · intro hk
              have h1 := (Finset.mem_filter.mp hk).2
              have h2 := (Finset.mem_filter.mp hk0).2
              omega
            · rintro rfl; exact hk0
          rw [hsing, Finset.sum_singleton]
          have hkm : ((k0 : ℝ) + 1) = (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk0).2
          rw [hkm]
      have hSb_le : ∑ k ∈ S_b, max 0 (1 - |u - ((k : ℝ) + 1)|) ≤ max 0 (1 - |u - ((m : ℝ) + 1)|) := by
        rcases Finset.eq_empty_or_nonempty S_b with he | ⟨k0, hk0⟩
        · rw [he, Finset.sum_empty]; exact le_max_left _ _
        · have hsing : S_b = {k0} := by
            ext k; simp only [Finset.mem_singleton]
            constructor
            · intro hk
              have h1 := (Finset.mem_filter.mp hk).2
              have h2 := (Finset.mem_filter.mp hk0).2
              omega
            · rintro rfl; exact hk0
          rw [hsing, Finset.sum_singleton]
          have hkm : ((k0 : ℝ) + 1) = (m : ℝ) + 1 := by exact_mod_cast (Finset.mem_filter.mp hk0).2
          rw [hkm]
      linarith
    have hsum_exact : max 0 (1 - |u - (m : ℝ)|) + max 0 (1 - |u - ((m : ℝ) + 1)|) = 1 := by
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    linarith
  calc ∑ k ∈ Finset.range (2 * N),
        (discreteConv N a k : ℝ) * max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|)
      ≤ (M : ℝ) * ∑ k ∈ Finset.range (2 * N), max 0 (h - |(t + 1 / 2) - ((k : ℝ) + 1) * h|) := hleM
    _ ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_left htent_sum (Nat.cast_nonneg M)
    _ = (M : ℝ) / (2 * (N : ℝ)) := by simp [h, div_eq_mul_inv]

theorem c1a_le_of_step_bound {N S M : ℕ} {a : ℕ → ℕ} (hN : 0 < N)
    (hS : ∑ i ∈ Finset.range N, a i = S) (hSpos : 0 < S)
    (hM : ∀ k < 2 * N, discreteConv N a k ≤ M) :
    Constant1a.C1a ≤ (2 * (N : ℝ) * (M : ℝ)) / (S : ℝ) ^ 2 := by
  unfold Constant1a.C1a
  apply Real.sSup_le
  · intro C hC
    have hstep := hC (stepFn_nonneg N a) (stepFn_memLp N a)
    rw [integral_stepFn_Icc N hN a] at hstep
    have hScast : (∑ i ∈ Finset.range N, (a i : ℝ)) = (S : ℝ) := by exact_mod_cast hS
    rw [hScast] at hstep
    have hsup_le : sSup {∫ x, stepFn N a (t - x) * stepFn N a x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)} ≤
        (M : ℝ) / (2 * (N : ℝ)) := by
      apply Real.sSup_le
      · rintro _ ⟨t, _, rfl⟩
        exact autoconv_stepFn_le N hN a M hM t
      · positivity
    have hC_ineq : C * ((S : ℝ) / (2 * (N : ℝ))) ^ 2 ≤ (M : ℝ) / (2 * (N : ℝ)) :=
      hstep.trans hsup_le
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hSposR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) ^ 2)]
    have hmul : (C * (S : ℝ) ^ 2) / (4 * (N : ℝ) ^ 2) ≤ (M : ℝ) / (2 * (N : ℝ)) := by
      have : C * ((S : ℝ) / (2 * (N : ℝ))) ^ 2 = (C * (S : ℝ) ^ 2) / (4 * (N : ℝ) ^ 2) := by ring
      linarith
    have h4N2 : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
    have hcle := (div_le_iff₀ h4N2).mp hmul
    have hsimp : (M : ℝ) / (2 * (N : ℝ)) * (4 * (N : ℝ) ^ 2) = 2 * (N : ℝ) * (M : ℝ) := by
      field_simp; ring
    linarith
  · positivity

theorem c1a_le_of_kronecker_cert {P B d Amax S M num den : ℕ}
    (hB : 0 < B) (hAmaxB : Amax < B) (hMB : M < B)
    (hNoCarry : 2 ^ d * (Amax * Amax) < B)
    (hCheckP : checkDigitsLeList P (powList B d) Amax = true)
    (hCheckQ : checkDigitsLeList (P * P) (powList B (d + 1)) M = true)
    (hSum : sumDigitsList P (powList B d) = S)
    (hSpos : 0 < S) (hden : 0 < den)
    (hRatio : 2 * 2 ^ d * M * den ≤ num * (S * S)) :
    Constant1a.C1a ≤ (num : ℝ) / (den : ℝ) := by
  have hP := checkDigitsLeList_sound hB hAmaxB hCheckP
  have hS_eq : ∑ i ∈ Finset.range (2 ^ d), digit P B i = S := by
    rw [← sumDigitsList_eq hB hP.1, hSum]
  have hConv := kronecker_conv_le hB hAmaxB hMB hNoCarry hCheckP hCheckQ
  have hC := c1a_le_of_step_bound (Nat.pos_of_ne_zero (by positivity)) hS_eq hSpos hConv
  refine hC.trans ?_
  have hS2pos : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have hdenpos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_div_iff₀ hS2pos hdenpos]
  have hR : ((2 * 2 ^ d * M * den : ℕ) : ℝ) ≤ ((num * (S * S) : ℕ) : ℝ) := by
    exact_mod_cast hRatio
  push_cast at hR ⊢
  nlinarith

end WorldRecordC1a

#print axioms WorldRecordC1a.c1a_le_of_kronecker_cert
