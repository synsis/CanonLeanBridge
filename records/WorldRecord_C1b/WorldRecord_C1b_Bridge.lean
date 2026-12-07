import Mathlib

/-!
# Generic Continuous-to-Discrete Bridge and Kronecker Base-B Certification for `Constant1b.C1b`

This module contains:
1. The verbatim continuous definition of `Constant1b.C1b` (Erdős minimum overlap constant)
   from `teorth/optimizationproblems/constants/1b.md`.
2. Pure `Nat` Kronecker base-`B` binary-tree digit verification (`checkMirrorComp`,
   `checkDigitsLeList`, `sumDigitsList`) and its algebraic soundness theorem
   (`kronecker_cross_conv_le`), proving `∀ m < 2 * 2^d, discreteCrossConv (2^d) a b m ≤ T`
   from `checkDigitsLeList (P * Q) (powList B (d + 1)) T = true`, where `a i = q i` for `i < N`
   (`0` otherwise) and `b (2^d - 1 - i) = D - q i` for `i < N` (`0` otherwise).
3. The continuous-to-discrete step-function bridge (`c1b_le_of_step_bound`), proving
   `Constant1b.C1b ≤ (2 * T : ℝ) / ((N : ℝ) * (D : ℝ) ^ 2)` for any `N`-cell equal-step function
   on `[-1, 1]` with `0 ≤ q i ≤ D`, exact mass `2 * ∑ i < N, q i = N * D`, and discrete
   cross-correlation bound `≤ T` over all shifts.
-/

open MeasureTheory Set

namespace Constant1b

/-- Verbatim continuous definition of the Erdős minimum overlap constant `C1b`
from `teorth/optimizationproblems/constants/1b.md`:
`C1b` is the largest constant for which
`sup_{x ∈ [-2, 2]} ∫_{-1}^1 f(t) g(x + t) dt ≥ C1b`
for all non-negative measurable `f, g : ℝ → ℝ` with `f + g = 1` on `[-1, 1]`,
`f = g = 0` outside `[-1, 1]`, and `∫ t, f t = 1`. -/
noncomputable def C1b : ℝ :=
  sSup {C : ℝ | ∀ ⦃f g : ℝ → ℝ⦄,
    Measurable f → Measurable g →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f t ∧ 0 ≤ g t ∧ f t + g t = 1) →
    (∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → f t = 0 ∧ g t = 0) →
    (∫ t, f t = 1) →
    C ≤ sSup {∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (x + t) | x ∈ Set.Icc (-2 : ℝ) 2}}

end Constant1b

namespace WorldRecordC1b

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

/-- Recursive mirror-complement checker on `2^d` base-`B` digits.
Verifies simultaneously:
- `P < B^(2^d)` and `Q < B^(2^d)`
- for `lo + k < N`: `digit P B k + digit Q B (2^d - 1 - k) = D`
- for `lo + k ≥ N`: `digit P B k = 0 ∧ digit Q B (2^d - 1 - k) = 0`. -/
def checkMirrorComp (P Q : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], lo, _len, N, D =>
      if lo < N then decide (P + Q = D) else decide (P = 0 ∧ Q = 0)
  | b :: rest, lo, len, N, D =>
      let half := len / 2
      checkMirrorComp (P % b) (Q / b) rest lo half N D &&
      checkMirrorComp (P / b) (Q % b) rest (lo + half) half N D

def discreteCrossConv (M : ℕ) (a b : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, if i + j = m then a i * b j else 0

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

lemma checkMirrorComp_sound {P Q B d lo N D : ℕ} (hB : 0 < B) (hDB : D < B)
    (h : checkMirrorComp P Q (powList B d) lo (2 ^ d) N D = true) :
    P < B ^ (2 ^ d) ∧ Q < B ^ (2 ^ d) ∧
    ∀ k < 2 ^ d,
      if lo + k < N then
        digit P B k + digit Q B (2 ^ d - 1 - k) = D
      else
        digit P B k = 0 ∧ digit Q B (2 ^ d - 1 - k) = 0 := by
  induction d generalizing P Q lo with
  | zero =>
    simp only [powList, checkMirrorComp] at h
    split_ifs at h with hlt
    · simp only [decide_eq_true_eq] at h
      have hP : P < B := by omega
      have hQ : Q < B := by omega
      refine ⟨by simpa using hP, by simpa using hQ, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [add_zero, hlt, ↓reduceIte, pow_zero, Nat.sub_self, digit, Nat.div_one,
        Nat.mod_eq_of_lt hP, Nat.mod_eq_of_lt hQ]
      exact h
    · simp only [decide_eq_true_eq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simpa using hB, by simpa using hB, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [hlt, digit]
  | succ d ih =>
    rw [powList_succ] at h
    simp only [checkMirrorComp, Bool.and_eq_true] at h
    have hhalf_eq : 2 ^ (d + 1) / 2 = 2 ^ d := by
      rw [pow_succ]; omega
    rw [hhalf_eq] at h
    have h1 := ih h.1
    have h2 := ih h.2
    have hbpos : 0 < B ^ (2 ^ d) := pow_pos hB _
    refine ⟨?_, ?_, ?_⟩
    · have hP : P = P % B ^ (2 ^ d) + B ^ (2 ^ d) * (P / B ^ (2 ^ d)) :=
        (Nat.mod_add_div P (B ^ (2 ^ d))).symm
      rw [pow_succ, mul_two, pow_add]
      calc P = P % B ^ (2 ^ d) + B ^ (2 ^ d) * (P / B ^ (2 ^ d)) := hP
        _ < B ^ (2 ^ d) + B ^ (2 ^ d) * (P / B ^ (2 ^ d)) :=
            Nat.add_lt_add_right (Nat.mod_lt P hbpos) _
        _ = B ^ (2 ^ d) * (P / B ^ (2 ^ d) + 1) := by ring
        _ ≤ B ^ (2 ^ d) * B ^ (2 ^ d) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h2.1)
    · have hQ : Q = Q % B ^ (2 ^ d) + B ^ (2 ^ d) * (Q / B ^ (2 ^ d)) :=
        (Nat.mod_add_div Q (B ^ (2 ^ d))).symm
      rw [pow_succ, mul_two, pow_add]
      calc Q = Q % B ^ (2 ^ d) + B ^ (2 ^ d) * (Q / B ^ (2 ^ d)) := hQ
        _ < B ^ (2 ^ d) + B ^ (2 ^ d) * (Q / B ^ (2 ^ d)) :=
            Nat.add_lt_add_right (Nat.mod_lt Q hbpos) _
        _ = B ^ (2 ^ d) * (Q / B ^ (2 ^ d) + 1) := by ring
        _ ≤ B ^ (2 ^ d) * B ^ (2 ^ d) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h1.2.1)
    · intro k hk
      by_cases hkm : k < 2 ^ d
      · have hspec := h1.2.2 k hkm
        have hP_dig : digit (P % B ^ (2 ^ d)) B k = digit P B k := digit_mod_pow hkm
        have hidx : 2 ^ d + (2 ^ d - 1 - k) = 2 ^ (d + 1) - 1 - k := by
          rw [pow_succ, mul_two]; omega
        have hQ_dig : digit (Q / B ^ (2 ^ d)) B (2 ^ d - 1 - k) = digit Q B (2 ^ (d + 1) - 1 - k) := by
          rw [digit_div_pow, hidx]
        rw [hP_dig, hQ_dig] at hspec
        exact hspec
      · have hr : k - 2 ^ d < 2 ^ d := by
          rw [pow_succ, mul_two] at hk; omega
        have hspec := h2.2.2 (k - 2 ^ d) hr
        have hk_eq : 2 ^ d + (k - 2 ^ d) = k := by omega
        have hlo_eq : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        have hP_dig : digit (P / B ^ (2 ^ d)) B (k - 2 ^ d) = digit P B k := by
          rw [digit_div_pow, hk_eq]
        have hqidx : 2 ^ d - 1 - (k - 2 ^ d) = 2 ^ (d + 1) - 1 - k := by
          rw [pow_succ, mul_two]; omega
        have hqlt : 2 ^ d - 1 - (k - 2 ^ d) < 2 ^ d := by omega
        have hQ_dig : digit (Q % B ^ (2 ^ d)) B (2 ^ d - 1 - (k - 2 ^ d)) = digit Q B (2 ^ (d + 1) - 1 - k) := by
          rw [digit_mod_pow hqlt, hqidx]
        rw [hlo_eq, hP_dig, hQ_dig] at hspec
        exact hspec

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

lemma discreteCrossConv_le_bound {M D : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i < M, a i ≤ D) (hb : ∀ j < M, b j ≤ D) (m : ℕ) :
    discreteCrossConv M a b m ≤ M * (D * D) := by
  unfold discreteCrossConv
  calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (if i + j = m then a i * b j else 0)
      ≤ ∑ i ∈ Finset.range M, (D * D) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiM := Finset.mem_range.mp hi
        by_cases hjm : m - i < M ∧ i + (m - i) = m
        · rw [Finset.sum_eq_single (m - i)]
          · simp only [hjm.2, ↓reduceIte]
            exact Nat.mul_le_mul (ha i hiM) (hb (m - i) hjm.1)
          · intro j _ hne
            have : i + j ≠ m := by omega
            simp [this]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hjm.1) hnot
        · have hzero : ∀ j ∈ Finset.range M, (if i + j = m then a i * b j else 0) = 0 := by
            intro j hj
            have hjM := Finset.mem_range.mp hj
            have : i + j ≠ m := by omega
            simp [this]
          rw [Finset.sum_eq_zero hzero]
          exact Nat.zero_le _
    _ = M * (D * D) := by simp

lemma mul_sum_eq_sum_discreteCrossConv {M B : ℕ} (a b : ℕ → ℕ) :
    (∑ i ∈ Finset.range M, a i * B ^ i) * (∑ j ∈ Finset.range M, b j * B ^ j) =
      ∑ m ∈ Finset.range (2 * M), discreteCrossConv M a b m * B ^ m := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (a i * b j) * B ^ (i + j)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  · symm
    simp_rw [discreteCrossConv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i + j < 2 * M := by
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    rw [Finset.sum_eq_single (i + j)]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hij) hnot

theorem kronecker_cross_conv_le {P Q B d N D T : ℕ} (hB : 0 < B)
    (hDB : D < B) (hTB : T < B)
    (hNoCarry : 2 ^ d * (D * D) < B)
    (hMirror : checkMirrorComp P Q (powList B d) 0 (2 ^ d) N D = true)
    (hCheckProd : checkDigitsLeList (P * Q) (powList B (d + 1)) T = true) :
    ∀ m < 2 * 2 ^ d, discreteCrossConv (2 ^ d) (digit P B) (digit Q B) m ≤ T := by
  have hM := checkMirrorComp_sound hB hDB hMirror
  have hR := checkDigitsLeList_sound hB hTB hCheckProd
  have hPeq : P = ∑ i ∈ Finset.range (2 ^ d), digit P B i * B ^ i := eq_sum_digits hB hM.1
  have hQeq : Q = ∑ j ∈ Finset.range (2 ^ d), digit Q B j * B ^ j := eq_sum_digits hB hM.2.1
  have hP_le : ∀ i < 2 ^ d, digit P B i ≤ D := by
    intro i hi
    have hsp := hM.2.2 i hi
    simp only [zero_add] at hsp
    split_ifs at hsp with hlt <;> omega
  have hQ_le : ∀ j < 2 ^ d, digit Q B j ≤ D := by
    intro j hj
    have hi : 2 ^ d - 1 - j < 2 ^ d := by omega
    have hsp := hM.2.2 (2 ^ d - 1 - j) hi
    have hrev : 2 ^ d - 1 - (2 ^ d - 1 - j) = j := by omega
    rw [hrev] at hsp
    split_ifs at hsp with hlt <;> omega
  have hPQeq : P * Q = ∑ m ∈ Finset.range (2 * 2 ^ d),
      discreteCrossConv (2 ^ d) (digit P B) (digit Q B) m * B ^ m := by
    conv_lhs => rw [hPeq, hQeq]
    exact mul_sum_eq_sum_discreteCrossConv (digit P B) (digit Q B)
  have hconv_lt : ∀ m < 2 * 2 ^ d, discreteCrossConv (2 ^ d) (digit P B) (digit Q B) m < B :=
    fun m _ => lt_of_le_of_lt (discreteCrossConv_le_bound hP_le hQ_le m) hNoCarry
  intro m hm
  have hdig : discreteCrossConv (2 ^ d) (digit P B) (digit Q B) m = digit (P * Q) B m := by
    rw [hPQeq]
    exact (digit_sum_base (discreteCrossConv (2 ^ d) (digit P B) (digit Q B)) hconv_lt m hm).symm
  rw [hdig]
  have hm' : m < 2 ^ (d + 1) := by rw [pow_succ, mul_comm]; exact hm
  exact hR.2 m hm'

/-! ## Part 2: Continuous-to-Discrete Step-Function Bridge for `Constant1b.C1b` -/

noncomputable def binInterval (N : ℕ) (i : ℕ) : Set ℝ :=
  Set.Ico (-1 + (i : ℝ) * (2 / (N : ℝ)))
          (-1 + ((i : ℝ) + 1) * (2 / (N : ℝ)))

noncomputable def stepF (N D : ℕ) (q : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (binInterval N i).indicator (fun _ => (q i : ℝ) / (D : ℝ)) t

noncomputable def stepG (N D : ℕ) (q : ℕ → ℕ) (t : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun u => 1 - stepF N D q u) t

noncomputable def stepG_bins (N D : ℕ) (q : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (binInterval N j).indicator (fun _ => ((D - q j : ℕ) : ℝ) / (D : ℝ)) t

lemma binInterval_disjoint {N i j : ℕ} (hN : 0 < N) (hij : i ≠ j) :
    Disjoint (binInterval N i) (binInterval N j) := by
  have hhpos : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : -1 + ((i : ℝ) + 1) * (2 / (N : ℝ)) ≤ -1 + (j : ℝ) * (2 / (N : ℝ)) := by nlinarith
    linarith [hi.2, hj.1]
  · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : -1 + ((j : ℝ) + 1) * (2 / (N : ℝ)) ≤ -1 + (i : ℝ) * (2 / (N : ℝ)) := by nlinarith
    linarith [hi.1, hj.2]

lemma binInterval_subset_Ico {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    binInterval N i ⊆ Set.Ico (-1 : ℝ) 1 := by
  intro t ht
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hhpos : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have h1 : (0 : ℝ) ≤ (i : ℝ) * (2 / (N : ℝ)) := by positivity
  have h2 : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  have h3 : ((i : ℝ) + 1) * (2 / (N : ℝ)) ≤ (N : ℝ) * (2 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right h2 hhpos.le
  have h4 : (N : ℝ) * (2 / (N : ℝ)) = 2 := by field_simp
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma mem_Ico_exists_bin {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    ∃ i < N, t ∈ binInterval N i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hhpos : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  set u : ℝ := (t + 1) * (N : ℝ) / 2
  have hu0 : 0 ≤ u := by
    have : 0 ≤ t + 1 := by linarith [ht.1]
    positivity
  have huN : u < (N : ℝ) := by
    have : t + 1 < 2 := by linarith [ht.2]
    have hmul : (t + 1) * (N : ℝ) < 2 * (N : ℝ) := mul_lt_mul_of_pos_right this hNpos
    simp only [u]
    linarith
  set i : ℕ := Nat.floor u
  have hi_le : (i : ℝ) ≤ u := Nat.floor_le hu0
  have hi_lt : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
  have hiN : i < N := by
    have : (i : ℝ) < (N : ℝ) := lt_of_le_of_lt hi_le huN
    exact_mod_cast this
  refine ⟨i, hiN, ?_, ?_⟩
  · have hmul : (i : ℝ) * (2 / (N : ℝ)) ≤ u * (2 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hi_le hhpos.le
    have hu_eq : u * (2 / (N : ℝ)) = t + 1 := by simp only [u]; field_simp
    linarith
  · have hmul : u * (2 / (N : ℝ)) < ((i : ℝ) + 1) * (2 / (N : ℝ)) :=
      mul_lt_mul_of_pos_right hi_lt hhpos
    have hu_eq : u * (2 / (N : ℝ)) = t + 1 := by simp only [u]; field_simp
    linarith

lemma stepF_measurable (N D : ℕ) (q : ℕ → ℕ) : Measurable (stepF N D q) := by
  unfold stepF
  refine Finset.measurable_sum (Finset.range N) fun i _ => ?_
  exact measurable_const.indicator measurableSet_Ico

lemma stepG_measurable (N D : ℕ) (q : ℕ → ℕ) : Measurable (stepG N D q) := by
  unfold stepG
  exact (measurable_const.sub (stepF_measurable N D q)).indicator measurableSet_Icc

lemma stepF_bounds {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (q : ℕ → ℕ)
    (hq : ∀ i < N, q i ≤ D) (t : ℝ) :
    0 ≤ stepF N D q t ∧ stepF N D q t ≤ 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  unfold stepF
  constructor
  · exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) t
  · by_cases hex : ∃ i ∈ Finset.range N, t ∈ binInterval N i
    · rcases hex with ⟨i, hi, hti⟩
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hti]
        exact (div_le_one hDpos).mpr (by exact_mod_cast hq i (Finset.mem_range.mp hi))
      · intro j _ hji
        have hnot : t ∉ binInterval N j :=
          Set.disjoint_left.mp (binInterval_disjoint hN hji.symm) hti
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd hi hnot
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _]
      norm_num

lemma stepF_zero_outside {N D : ℕ} (hN : 0 < N) (q : ℕ → ℕ) {t : ℝ}
    (ht : t ∉ Set.Icc (-1 : ℝ) 1) : stepF N D q t = 0 := by
  unfold stepF
  refine Finset.sum_eq_zero fun i hi => ?_
  have hnot : t ∉ binInterval N i := fun hmem =>
    ht (Set.Ico_subset_Icc_self (binInterval_subset_Ico hN (Finset.mem_range.mp hi) hmem))
  exact Set.indicator_of_notMem hnot _

lemma stepG_eq_bins_of_ne_one {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (q : ℕ → ℕ)
    (hq : ∀ i < N, q i ≤ D) {t : ℝ} (ht1 : t ≠ 1) :
    stepG N D q t = stepG_bins N D q t := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases htIcc : t ∈ Set.Icc (-1 : ℝ) 1
  · have htIco : t ∈ Set.Ico (-1 : ℝ) 1 := ⟨htIcc.1, lt_of_le_of_ne htIcc.2 ht1⟩
    rcases mem_Ico_exists_bin hN htIco with ⟨i, hiN, hti⟩
    have hi : i ∈ Finset.range N := Finset.mem_range.mpr hiN
    unfold stepG stepF stepG_bins
    rw [Set.indicator_of_mem htIcc]
    rw [Finset.sum_eq_single i _ (fun hnot => absurd hi hnot),
        Finset.sum_eq_single i _ (fun hnot => absurd hi hnot)]
    · rw [Set.indicator_of_mem hti, Set.indicator_of_mem hti, Nat.cast_sub (hq i hiN)]
      field_simp
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (binInterval_disjoint hN hji.symm) hti) _
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (binInterval_disjoint hN hji.symm) hti) _
  · unfold stepG stepG_bins
    rw [Set.indicator_of_notMem htIcc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : t ∉ binInterval N j := fun hmem =>
      htIcc (Set.Ico_subset_Icc_self (binInterval_subset_Ico hN (Finset.mem_range.mp hj) hmem))
    exact Set.indicator_of_notMem hnot _

lemma measure_union_null_right {s t : Set ℝ} (ht : volume t = 0) :
    volume (s ∪ t) = volume s :=
  le_antisymm ((measure_union_le s t).trans (by simp [ht])) (measure_mono subset_union_left)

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

lemma integral_stepF_eq_one {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (q : ℕ → ℕ)
    (hMass : 2 * ∑ i ∈ Finset.range N, q i = N * D) :
    ∫ t, stepF N D q t = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hhpos : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  unfold stepF
  rw [integral_finset_sum_aux (Finset.range N) _ (fun i _ => ?_)]
  · have hterm : ∀ i ∈ Finset.range N,
        ∫ t, (binInterval N i).indicator (fun _ => (q i : ℝ) / (D : ℝ)) t =
        ((q i : ℝ) / (D : ℝ)) * (2 / (N : ℝ)) := by
      intro i _
      unfold binInterval
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_comm, Measure.real, Real.volume_Ico]
      have hdiff : (-1 + ((i : ℝ) + 1) * (2 / (N : ℝ))) - (-1 + (i : ℝ) * (2 / (N : ℝ))) =
          2 / (N : ℝ) := by ring
      rw [hdiff, ENNReal.toReal_ofReal hhpos.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
    have hMassR : (2 : ℝ) * (∑ i ∈ Finset.range N, (q i : ℝ)) = (N : ℝ) * (D : ℝ) := by
      exact_mod_cast hMass
    field_simp
    linarith
  · exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := measure_Ico_lt_top.ne) (C := (q i : ℝ) / (D : ℝ)))

lemma volume_inter_bin_shift (N : ℕ) (hN : 0 < N) (i j : ℕ) (x : ℝ) :
    (volume {t : ℝ | t ∈ binInterval N i ∧ x + t ∈ binInterval N j}).toReal =
      max 0 ((2 / (N : ℝ)) - |x - ((j : ℝ) - (i : ℝ)) * (2 / (N : ℝ))|) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set h : ℝ := 2 / (N : ℝ)
  have hhpos : 0 < h := by positivity
  set u : ℝ := -1 + (i : ℝ) * h
  set v : ℝ := -1 + (j : ℝ) * h - x
  have hset : {t : ℝ | t ∈ binInterval N i ∧ x + t ∈ binInterval N j} =
      Set.Ico (max u v) (min (u + h) (v + h)) := by
    ext t
    simp only [mem_ofPred_eq, binInterval, mem_Ico, max_le_iff, lt_min_iff]
    have hu1 : -1 + ((i : ℝ) + 1) * h = u + h := by simp only [u]; ring
    have hv1 : -1 + ((j : ℝ) + 1) * h = v + h + x := by simp only [v]; ring
    have hv0 : -1 + (j : ℝ) * h = v + x := by simp only [v]; ring
    rw [hu1, hv1, hv0]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, h3⟩, ⟨by linarith, by linarith⟩⟩
  rw [hset, Real.volume_Ico]
  have hdiff : min (u + h) (v + h) - max u v = h - |x - ((j : ℝ) - (i : ℝ)) * h| := by
    have huv : u - v = x - ((j : ℝ) - (i : ℝ)) * h := by simp only [u, v]; ring
    rw [← huv]
    rcases le_total u v with hle | hge
    · rw [min_eq_left (by linarith), max_eq_right hle, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left hge, abs_of_nonneg (by linarith)]
      ring
  rw [hdiff]
  rcases le_total 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|) with hnn | hnp
  · rw [ENNReal.toReal_ofReal hnn, max_eq_right hnn]
  · rw [ENNReal.ofReal_eq_zero.mpr hnp, ENNReal.toReal_zero, max_eq_left hnp]

lemma overlap_stepFn_le {N D M T : ℕ} (hN : 0 < N) (hD : 0 < D) (hNM : N ≤ M)
    (q a b : ℕ → ℕ)
    (hq : ∀ i < N, q i ≤ D)
    (ha_lo : ∀ i < N, a i = q i)
    (hb_hi : ∀ j < N, b (M - 1 - j) = D - q j)
    (hT : ∀ m < 2 * M, discreteCrossConv M a b m ≤ T) (x : ℝ) :
    ∫ t in (-1 : ℝ)..(1 : ℝ), stepF N D q t * stepG N D q (x + t) ≤
      (2 * (T : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set h : ℝ := 2 / (N : ℝ)
  have hhpos : 0 < h := by positivity
  -- Replace interval integral on [-1, 1] by full integral using support of stepF, and replace stepG by stepG_bins a.e.
  have h_ae : (fun t => stepF N D q t * stepG N D q (x + t)) =ᵐ[volume]
      (fun t => stepF N D q t * stepG_bins N D q (x + t)) := by
    have hnull : volume ({1 - x} : Set ℝ) = 0 := measure_singleton (1 - x)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    have hne : x + t ≠ 1 := by
      intro heq
      apply ht
      simp only [mem_singleton_iff]
      linarith
    rw [stepG_eq_bins_of_ne_one hN hD q hq hne]
  have h_eq_full : ∫ t in (-1 : ℝ)..(1 : ℝ), stepF N D q t * stepG N D q (x + t) =
      ∫ t, stepF N D q t * stepG_bins N D q (x + t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h_ae_res : (fun t => stepF N D q t * stepG N D q (x + t)) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)]
        (fun t => stepF N D q t * stepG_bins N D q (x + t)) := ae_restrict_of_ae h_ae
    rw [MeasureTheory.integral_congr_ae h_ae_res]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    have hnull : volume ({-1} : Set ℝ) = 0 := measure_singleton (-1)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    by_cases hmem : t ∈ Set.Ioc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hnotIcc : t ∉ Set.Icc (-1 : ℝ) 1 := by
        intro hIcc
        apply hmem
        refine ⟨lt_of_le_of_ne hIcc.1 ?_, hIcc.2⟩
        intro heq; apply ht; simp [heq.symm]
      rw [stepF_zero_outside hN q hnotIcc, zero_mul]
  rw [h_eq_full]
  -- Expand product of two finite sums
  have hprod : ∀ t, stepF N D q t * stepG_bins N D q (x + t) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ({y : ℝ | y ∈ binInterval N i ∧ x + y ∈ binInterval N j}).indicator
          (fun _ => (((q i * (D - q j) : ℕ) : ℝ) / (D : ℝ) ^ 2)) t := by
    intro t
    unfold stepF stepG_bins
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : t ∈ binInterval N i <;> by_cases hj : x + t ∈ binInterval N j <;>
      simp [hi, hj, Nat.cast_mul, div_mul_div_comm, sq]
  have hint_pair : ∀ i j, Integrable
      (({y : ℝ | y ∈ binInterval N i ∧ x + y ∈ binInterval N j}).indicator
        (fun _ => (((q i * (D - q j) : ℕ) : ℝ) / (D : ℝ) ^ 2))) := by
    intro i j
    have hmeas : MeasurableSet {y : ℝ | y ∈ binInterval N i ∧ x + y ∈ binInterval N j} :=
      measurableSet_Ico.inter (measurableSet_Ico.preimage (measurable_const.add measurable_id))
    have hfin : volume {y : ℝ | y ∈ binInterval N i ∧ x + y ∈ binInterval N j} < ⊤ :=
      lt_of_le_of_lt (measure_mono fun y hy => hy.1) measure_Ico_lt_top
    exact (integrable_indicator_iff hmeas).mpr
      (integrableOn_const (hs := hfin.ne) (C := (((q i * (D - q j) : ℕ) : ℝ) / (D : ℝ) ^ 2)))
  simp_rw [hprod]
  rw [integral_finset_sum_aux _ _ (fun i _ => integrable_finset_sum_aux _ _ (fun j _ => hint_pair i j))]
  have hinner : ∀ i ∈ Finset.range N,
      ∫ t, ∑ j ∈ Finset.range N,
        ({y : ℝ | y ∈ binInterval N i ∧ x + y ∈ binInterval N j}).indicator
          (fun _ => (((q i * (D - q j) : ℕ) : ℝ) / (D : ℝ) ^ 2)) t =
      (∑ j ∈ Finset.range N, ((q i * (D - q j) : ℕ) : ℝ) *
        max 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|)) / (D : ℝ) ^ 2 := by
    intro i _
    rw [integral_finset_sum_aux _ _ (fun j _ => hint_pair i j), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmeas : MeasurableSet {y : ℝ | y ∈ binInterval N i ∧ x + y ∈ binInterval N j} :=
      measurableSet_Ico.inter (measurableSet_Ico.preimage (measurable_const.add measurable_id))
    rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_comm, Measure.real, volume_inter_bin_shift N hN i j x]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
  -- Bound double sum over (i, j) ∈ [0, N)^2 by sum over m = i + (M - 1 - j) ∈ [0, 2M)
  have hle_cross : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((q i * (D - q j) : ℕ) : ℝ) * max 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|) ≤
      ∑ m ∈ Finset.range (2 * M),
        (discreteCrossConv M a b m : ℝ) * max 0 (h - |(x - ((M : ℝ) - 1) * h) + (m : ℝ) * h|) := by
    -- Re-index inner sum by j' = M - 1 - j, noting q i * (D - q j) = a i * b j'
    have hstep1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((q i * (D - q j) : ℕ) : ℝ) * max 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|) ≤
        ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range M,
          ((a i * b r : ℕ) : ℝ) * max 0 (h - |(x - ((M : ℝ) - 1) * h) + ((i : ℝ) + (r : ℝ)) * h|) := by
      have hsub_i : Finset.range N ⊆ Finset.range M := Finset.range_mono hNM
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_i (fun i _ _ =>
        Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))
      refine Finset.sum_le_sum fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hinj : ∀ j ∈ Finset.range N, M - 1 - j ∈ Finset.range M := fun j hj => by
        have := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hsum_img : ∑ j ∈ Finset.range N,
          ((q i * (D - q j) : ℕ) : ℝ) * max 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|) =
          ∑ r ∈ (Finset.range N).image (fun j => M - 1 - j),
            ((a i * b r : ℕ) : ℝ) * max 0 (h - |(x - ((M : ℝ) - 1) * h) + ((i : ℝ) + (r : ℝ)) * h|) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjN : j < N := Finset.mem_range.mp hj
          rw [ha_lo i hiN, hb_hi j hjN]
          congr 2
          have hcast : ((M - 1 - j : ℕ) : ℝ) = (M : ℝ) - 1 - (j : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]
          have heq : x - ((j : ℝ) - (i : ℝ)) * h = (x - ((M : ℝ) - 1) * h) + ((i : ℝ) + ((M : ℝ) - 1 - (j : ℝ))) * h := by
            ring
          rw [heq]
        · intro j1 hj1 j2 hj2 heq
          dsimp only at heq
          have h1 := Finset.mem_range.mp hj1
          have h2 := Finset.mem_range.mp hj2
          omega
      rw [hsum_img]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      exact hinj j hj
    refine le_trans hstep1 (le_of_eq ?_)
    symm
    simp_rw [discreteCrossConv, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hir : i + r < 2 * M := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hr; omega
    rw [Finset.sum_eq_single (i + r)]
    · simp [Nat.cast_add]
    · intro m _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hir) hnot
  -- Bound each discreteCrossConv M a b m by T and apply tent partition of unity
  have hleT : ∑ m ∈ Finset.range (2 * M),
      (discreteCrossConv M a b m : ℝ) * max 0 (h - |(x - ((M : ℝ) - 1) * h) + (m : ℝ) * h|) ≤
      (T : ℝ) * ∑ m ∈ Finset.range (2 * M), max 0 (h - |(x - ((M : ℝ) - 1) * h) + (m : ℝ) * h|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT m (Finset.mem_range.mp hm)) (le_max_left _ _)
  set u : ℝ := (((M : ℝ) - 1) * h - x) / h
  have htent_sum : ∑ m ∈ Finset.range (2 * M),
      max 0 (h - |(x - ((M : ℝ) - 1) * h) + (m : ℝ) * h|) ≤ h := by
    set k0 : ℤ := Int.floor u
    have hk1 : (k0 : ℝ) ≤ u := Int.floor_le u
    have hk2 : u < (k0 : ℝ) + 1 := Int.lt_floor_add_one u
    have hterm_eq : ∀ m : ℕ, max 0 (h - |(x - ((M : ℝ) - 1) * h) + (m : ℝ) * h|) =
        h * max 0 (1 - |u - (m : ℝ)|) := by
      intro m
      have hu : ((M : ℝ) - 1) * h - x = u * h := (div_mul_cancel₀ _ hhpos.ne').symm
      have habs : |(x - ((M : ℝ) - 1) * h) + (m : ℝ) * h| = |u - (m : ℝ)| * h := by
        have h1 : (x - ((M : ℝ) - 1) * h) + (m : ℝ) * h = -((u - (m : ℝ)) * h) := by linarith
        rw [h1, abs_neg, abs_mul, abs_of_pos hhpos]
      rw [habs]
      have : h - |u - (m : ℝ)| * h = h * (1 - |u - (m : ℝ)|) := by ring
      rw [this, mul_max_of_nonneg _ _ hhpos.le, mul_zero]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    suffices hsum1 : ∑ m ∈ Finset.range (2 * M), max 0 (1 - |u - (m : ℝ)|) ≤ 1 by nlinarith
    have hzero_other : ∀ m ∈ Finset.range (2 * M),
        (m : ℤ) ≠ k0 → (m : ℤ) ≠ k0 + 1 → max 0 (1 - |u - (m : ℝ)|) = 0 := by
      intro m _ h1 h2
      have hge1 : 1 ≤ |u - (m : ℝ)| := by
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hm_le : (m : ℝ) ≤ (k0 : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hgt2 : k0 + 1 < (m : ℤ) := lt_of_le_of_ne (Int.add_one_le_of_lt hgt) h2.symm
          have hm_ge : (k0 : ℝ) + 1 + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt2
          rw [abs_of_nonpos (by linarith)]; linarith
      exact max_eq_left (by linarith)
    set S2 : Finset ℕ := (Finset.range (2 * M)).filter (fun m => (m : ℤ) = k0 ∨ (m : ℤ) = k0 + 1)
    have hsub_sum : ∑ m ∈ Finset.range (2 * M), max 0 (1 - |u - (m : ℝ)|) =
        ∑ m ∈ S2, max 0 (1 - |u - (m : ℝ)|) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m hm hnot
      simp only [S2, Finset.mem_filter, not_and, not_or] at hnot
      have hne := hnot hm
      exact hzero_other m hm hne.1 hne.2
    rw [hsub_sum]
    have hS2_sub : S2 ⊆ {k0.toNat, (k0 + 1).toNat} := by
      intro m hm
      simp only [S2, Finset.mem_filter] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm.2 with h1 | h2
      · left; omega
      · right; omega
    have hle_pair : ∑ m ∈ S2, max 0 (1 - |u - (m : ℝ)|) ≤
        (if (0 : ℤ) ≤ k0 then max 0 (1 - |u - (k0 : ℝ)|) else 0) +
        (if (0 : ℤ) ≤ k0 + 1 then max 0 (1 - |u - ((k0 : ℝ) + 1)|) else 0) := by
      have h1_nonneg : ∀ m, 0 ≤ max 0 (1 - |u - (m : ℝ)|) := fun _ => le_max_left _ _
      by_cases hne : k0.toNat = (k0 + 1).toNat
      · have hk0_neg : k0 < 0 := by omega
        have hS2_sub' : S2 ⊆ {0} := by
          intro m hm
          have := hS2_sub hm
          have h0 : k0.toNat = 0 := Int.toNat_of_nonpos hk0_neg.le
          rw [hne] at h0
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl <;> omega
        calc ∑ m ∈ S2, max 0 (1 - |u - (m : ℝ)|)
            ≤ ∑ m ∈ ({0} : Finset ℕ), max 0 (1 - |u - (m : ℝ)|) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS2_sub' (fun m _ _ => h1_nonneg m)
          _ = max 0 (1 - |u - (0 : ℝ)|) := by simp
          _ ≤ (if (0 : ℤ) ≤ k0 then max 0 (1 - |u - (k0 : ℝ)|) else 0) +
              (if (0 : ℤ) ≤ k0 + 1 then max 0 (1 - |u - ((k0 : ℝ) + 1)|) else 0) := by
            have hnot1 : ¬ ((0 : ℤ) ≤ k0) := by omega
            simp only [hnot1, ↓reduceIte, zero_add]
            by_cases hk1_nn : (0 : ℤ) ≤ k0 + 1
            · have hk1_eq : k0 + 1 = 0 := by omega
              have hk1_r : (k0 : ℝ) + 1 = 0 := by exact_mod_cast hk1_eq
              simp [hk1_nn, hk1_r]
            · simp only [hk1_nn, ↓reduceIte]
              have hu_le : u ≤ -1 := by
                have hk_le : (k0 : ℝ) + 1 ≤ -1 := by exact_mod_cast (show k0 + 1 ≤ -1 by omega)
                linarith
              have habs : 1 ≤ |u - (0 : ℝ)| := by rw [sub_zero, abs_of_nonpos (by linarith)]; linarith
              rw [max_eq_left (by linarith)]
      · calc ∑ m ∈ S2, max 0 (1 - |u - (m : ℝ)|)
            ≤ ∑ m ∈ ({k0.toNat, (k0 + 1).toNat} : Finset ℕ), max 0 (1 - |u - (m : ℝ)|) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun m _ _ => h1_nonneg m)
          _ = max 0 (1 - |u - (k0.toNat : ℝ)|) + max 0 (1 - |u - ((k0 + 1).toNat : ℝ)|) := by
              rw [Finset.sum_pair hne]
          _ ≤ (if (0 : ℤ) ≤ k0 then max 0 (1 - |u - (k0 : ℝ)|) else 0) +
              (if (0 : ℤ) ≤ k0 + 1 then max 0 (1 - |u - ((k0 : ℝ) + 1)|) else 0) := by
            have hne_neg : (0 : ℤ) ≤ k0 + 1 := by omega
            have hcast2 : ((k0 + 1).toNat : ℝ) = (k0 : ℝ) + 1 := by
              have : ((k0 + 1).toNat : ℤ) = k0 + 1 := Int.toNat_of_nonneg hne_neg
              exact_mod_cast this
            by_cases hk0_nn : (0 : ℤ) ≤ k0
            · have hcast1 : (k0.toNat : ℝ) = (k0 : ℝ) := by
                have : (k0.toNat : ℤ) = k0 := Int.toNat_of_nonneg hk0_nn
                exact_mod_cast this
              simp [hk0_nn, hne_neg, hcast1, hcast2]
            · have h0 : k0.toNat = 0 := Int.toNat_of_nonpos (by omega)
              have hk1_pos : (k0 + 1).toNat ≠ 0 := by omega
              omega
    refine le_trans hle_pair ?_
    have ha_val : max 0 (1 - |u - (k0 : ℝ)|) = 1 - (u - (k0 : ℝ)) := by
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have hb_val : max 0 (1 - |u - ((k0 : ℝ) + 1)|) = u - (k0 : ℝ) := by
      rw [abs_of_nonpos (by linarith)]
      have : 1 - -(u - ((k0 : ℝ) + 1)) = u - (k0 : ℝ) := by ring
      rw [this, max_eq_right (by linarith)]
    split_ifs <;> linarith
  have hnum_le : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((q i * (D - q j) : ℕ) : ℝ) * max 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|)) ≤ (T : ℝ) * h :=
    le_trans hle_cross (le_trans hleT (mul_le_mul_of_nonneg_left htent_sum (Nat.cast_nonneg T)))
  have hD2pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  calc (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((q i * (D - q j) : ℕ) : ℝ) * max 0 (h - |x - ((j : ℝ) - (i : ℝ)) * h|)) / (D : ℝ) ^ 2
      ≤ ((T : ℝ) * h) / (D : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum_le hD2pos.le
    _ = (2 * (T : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by simp only [h]; field_simp

theorem c1b_le_of_step_bound {N D M T : ℕ} (hN : 0 < N) (hD : 0 < D) (hNM : N ≤ M)
    (q a b : ℕ → ℕ)
    (hq : ∀ i < N, q i ≤ D)
    (hMass : 2 * ∑ i ∈ Finset.range N, q i = N * D)
    (ha_lo : ∀ i < N, a i = q i)
    (hb_hi : ∀ j < N, b (M - 1 - j) = D - q j)
    (hT : ∀ m < 2 * M, discreteCrossConv M a b m ≤ T) :
    Constant1b.C1b ≤ (2 * (T : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
  unfold Constant1b.C1b
  have hne : {C : ℝ | ∀ ⦃f g : ℝ → ℝ⦄,
      Measurable f → Measurable g →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f t ∧ 0 ≤ g t ∧ f t + g t = 1) →
      (∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → f t = 0 ∧ g t = 0) →
      (∫ t, f t = 1) →
      C ≤ sSup {∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (x + t) | x ∈ Set.Icc (-2 : ℝ) 2}}.Nonempty := by
    refine ⟨0, fun f g hf hg hfg hout _ => ?_⟩
    have hbdd : BddAbove {∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (x + t) | x ∈ Set.Icc (-2 : ℝ) 2} := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      have hle1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t * g (x + t) ≤ 1 := by
        intro t ht
        have hf1 := hfg t ht
        have hgle : g (x + t) ≤ 1 := by
          by_cases hx : x + t ∈ Set.Icc (-1 : ℝ) 1
          · linarith [(hfg (x + t) hx).1, (hfg (x + t) hx).2.2]
          · rw [(hout (x + t) hx).2]; norm_num
        have hgnn : 0 ≤ g (x + t) := by
          by_cases hx : x + t ∈ Set.Icc (-1 : ℝ) 1
          · exact (hfg (x + t) hx).2.1
          · rw [(hout (x + t) hx).2]
        nlinarith
      have hnn : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f t * g (x + t) := by
        intro t ht
        have hgnn : 0 ≤ g (x + t) := by
          by_cases hx : x + t ∈ Set.Icc (-1 : ℝ) 1
          · exact (hfg (x + t) hx).2.1
          · rw [(hout (x + t) hx).2]
        exact mul_nonneg (hfg t ht).1 hgnn
      have hint : IntervalIntegrable (fun t => f t * g (x + t)) volume (-1) 1 := by
        refine (IntegrableOn.intervalIntegrable ?_)
        have hmeas : Measurable (fun t => f t * g (x + t)) :=
          hf.mul (hg.comp (measurable_const.add measurable_id))
        refine IntegrableOn.mono_set (t := Set.Icc (-1 : ℝ) 1) ?_
          (by rw [Set.uIcc_of_le (by norm_num)])
        refine MeasureTheory.Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ)))
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_of_nonneg (hnn t ht)]
        exact hle1 t ht
      have hle_int : ∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (x + t) ≤ ∫ _t in (-1 : ℝ)..(1 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const hle1
      have h1 : ∫ _t in (-1 : ℝ)..(1 : ℝ), (1 : ℝ) = 2 := by
        rw [intervalIntegral.integral_const]; norm_num
      linarith
    have h0mem : (∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (0 + t)) ∈
        {∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (x + t) | x ∈ Set.Icc (-2 : ℝ) 2} :=
      ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h0nn : 0 ≤ ∫ t in (-1 : ℝ)..(1 : ℝ), f t * g (0 + t) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
      rw [zero_add]
      exact mul_nonneg (hfg t ht).1 (hfg t ht).2.1
    exact le_trans h0nn (le_csSup hbdd h0mem)
  refine csSup_le hne fun C hC => ?_
  have hf_meas : Measurable (stepF N D q) := stepF_measurable N D q
  have hg_meas : Measurable (stepG N D q) := stepG_measurable N D q
  have hfg : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ stepF N D q t ∧ 0 ≤ stepG N D q t ∧ stepF N D q t + stepG N D q t = 1 := by
    intro t ht
    have hfb := stepF_bounds hN hD q hq t
    unfold stepG
    rw [Set.indicator_of_mem ht]
    exact ⟨hfb.1, by linarith [hfb.2], by ring⟩
  have hout : ∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → stepF N D q t = 0 ∧ stepG N D q t = 0 := by
    intro t ht
    refine ⟨stepF_zero_outside hN q ht, ?_⟩
    unfold stepG
    exact Set.indicator_of_notMem ht _
  have hmass_int : ∫ t, stepF N D q t = 1 := integral_stepF_eq_one hN hD q hMass
  have hC_le := hC hf_meas hg_meas hfg hout hmass_int
  have hne_x : {∫ t in (-1 : ℝ)..(1 : ℝ), stepF N D q t * stepG N D q (x + t) | x ∈ Set.Icc (-2 : ℝ) 2}.Nonempty :=
    ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  refine le_trans hC_le (csSup_le hne_x ?_)
  rintro _ ⟨x, _, rfl⟩
  exact overlap_stepFn_le hN hD hNM q a b hq ha_lo hb_hi hT x

/-! ## Part 3: End-to-End Kronecker Certification Theorem for `Constant1b.C1b` -/

theorem c1b_le_of_kronecker_cert {P Q B d N D S T num den : ℕ}
    (hB : 0 < B) (hN : 0 < N) (hD : 0 < D) (hNle : N ≤ 2 ^ d)
    (hDB : D < B) (hTB : T < B)
    (hNoCarry : 2 ^ d * (D * D) < B)
    (hMirror : checkMirrorComp P Q (powList B d) 0 (2 ^ d) N D = true)
    (hCheckProd : checkDigitsLeList (P * Q) (powList B (d + 1)) T = true)
    (hSum : sumDigitsList P (powList B d) = S)
    (hMass : 2 * S = N * D)
    (hden : 0 < den)
    (hRatio : 2 * T * den ≤ num * (N * (D * D))) :
    Constant1b.C1b ≤ (num : ℝ) / (den : ℝ) := by
  have hM := checkMirrorComp_sound hB hDB hMirror
  have hq_le : ∀ i < N, digit P B i ≤ D := by
    intro i hi
    have hsp := hM.2.2 i (lt_of_lt_of_le hi hNle)
    simp only [zero_add, hi, ↓reduceIte] at hsp
    omega
  have hb_hi : ∀ j < N, digit Q B (2 ^ d - 1 - j) = D - digit P B j := by
    intro j hj
    have hsp := hM.2.2 j (lt_of_lt_of_le hj hNle)
    simp only [zero_add, hj, ↓reduceIte] at hsp
    omega
  have hS_full : ∑ i ∈ Finset.range (2 ^ d), digit P B i = S := by
    rw [← sumDigitsList_eq hB hM.1, hSum]
  have hS_N : ∑ i ∈ Finset.range N, digit P B i = S := by
    rw [← hS_full]
    refine Finset.sum_subset (Finset.range_mono hNle) ?_
    intro i hi hnot
    have hsp := hM.2.2 i (Finset.mem_range.mp hi)
    have hge : ¬ (0 + i < N) := by
      have : ¬ (i < N) := fun hlt => hnot (Finset.mem_range.mpr hlt)
      omega
    simp only [hge, ↓reduceIte] at hsp
    exact hsp.1
  have hMass_q : 2 * ∑ i ∈ Finset.range N, digit P B i = N * D := by
    rw [hS_N]; exact hMass
  have hT := kronecker_cross_conv_le hB hDB hTB hNoCarry hMirror hCheckProd
  have hstep := c1b_le_of_step_bound hN hD hNle (digit P B) (digit P B) (digit Q B)
    hq_le hMass_q (fun _ _ => rfl) hb_hi hT
  refine le_trans hstep ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdenpos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_div_iff₀ (by positivity) hdenpos]
  have hRatioR : ((2 * T * den : ℕ) : ℝ) ≤ ((num * (N * (D * D)) : ℕ) : ℝ) := by
    exact_mod_cast hRatio
  push_cast at hRatioR
  nlinarith

end WorldRecordC1b
