import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Klazar–Luca Counting Bound for Base-10 Keith Numbers

This file proves `KeithNumber.klazar_luca_keith_counting_bound` from
`FormalConjectures/Wikipedia/KeithNumber.lean`:
there exists `C > 0` such that for every integer `x ≥ 2`,
`({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤ C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ)))`.

## Proof Architecture (Pure Mathlib `v4.36.0`)
1. Express `m` iterations of `keithWindowStep` on a `k`-digit vector `d : Fin k → ℕ` linearly as
   `∑ i : Fin k, keithCoeff k hk m i * d i`.
2. Establish the elementary properties of `keithCoeff k hk m i` for `k ≥ 2`, `m ≥ 1`:
   - monotonicity in `i`: `i ≤ j → keithCoeff k hk m i ≤ keithCoeff k hk m j`,
   - shift identity: `keithCoeff k hk (m + 1) 0 = keithCoeff k hk m (k - 1)`,
   - doubling upper/lower bounds:
     `keithCoeff k hk (m + 1) 0 ≤ 2 * keithCoeff k hk m 0` and
     `2 * keithCoeff k hk m 0 ≤ keithCoeff k hk (m + 2) 0`.
3. Split `k`-digit Keith numbers by their digit sum `S(N) = ∑ i, d i`:
   - **Bucket A (`S(N) < k`)**: by a Markov bound on `∑ d, (1/2) ^ (∑ i, d i) = (∑_{r<10} 2^(-r))^k < 2^k`,
     at most `4^k ≤ 10^k / √k` integers have digit sum `< k`.
   - **Bucket B (`k ≤ S(N) ≤ 9k`)**: the coefficient bounds force `10^(k-1) ≤ 18 * k * c(m, 0)` and
     `k * c(m, 0) < 10^k`, leaving at most `16` possible step counts `m`. For each fixed `(k, m)`,
     the Keith equation `∑ i, (c(m, i) - 10^(k - 1 - i)) * d i = 0` has strictly increasing
     coefficients (hence at least `k - 1` nonzero coefficients). Writing `d i = r i + 5 * b i` with
     `r i ∈ Fin 5`, `b i ∈ Bool` reduces solutions for fixed `(r, b_{z₀})` to an antichain in
     `Finset {i : Fin k // i ≠ z₀}`, bounded by `IsAntichain.sperner`
     (`(k - 1).choose ((k - 1) / 2) ≤ 2^(k - 1) / √k`), giving at most `16 * 10^k / √k` solutions in Bucket B.
4. Summing `17 * 10^k / √k` over `2 ≤ k ≤ (Nat.digits 10 x).length` yields `≤ 700 * x / √(log x)`.
-/

namespace KeithNumber

/-- Advances the sliding $k$-term recurrence window by dropping its oldest entry and appending the
window sum. -/
def keithWindowStep (w : List ℕ) : List ℕ :=
  w.tail ++ [w.sum]

/-- Predicate asserting that $N \ge b$ in base $b \ge 2$ appears in the $k$-step recurrence seeded
by its base-$b$ digits (most-significant digit first). -/
def IsKeithNumberBase (b N : ℕ) : Prop :=
  2 ≤ b ∧ b ≤ N ∧
    ∃ m : ℕ, 1 ≤ m ∧ ((keithWindowStep^[m]) (Nat.digits b N).reverse).getLast? = some N

/-- Base-$10$ Keith integers (`OEIS A007629`), requiring $N \ge 10$ to exclude single-digit
integers. -/
abbrev IsKeithNumber : ℕ → Prop := IsKeithNumberBase 10

section Recurrence

/-- Vector version of `keithWindowStep` on `Fin k → ℕ`. -/
private def keithStepVec {k : ℕ} (v : Fin k → ℕ) : Fin k → ℕ :=
  fun i => if h : i.val + 1 < k then v ⟨i.val + 1, h⟩ else ∑ j : Fin k, v j

private lemma keithStepVec_add {k : ℕ} (v w : Fin k → ℕ) :
    keithStepVec (v + w) = keithStepVec v + keithStepVec w := by
  ext i
  simp only [keithStepVec, Pi.add_apply]
  split_ifs
  · rfl
  · exact Finset.sum_add_distrib

private lemma keithStepVec_smul {k : ℕ} (c : ℕ) (v : Fin k → ℕ) :
    keithStepVec (c • v) = c • keithStepVec v := by
  ext i
  simp only [keithStepVec, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · rw [← Finset.mul_sum]

private lemma keithStepVec_zero {k : ℕ} :
    keithStepVec (0 : Fin k → ℕ) = 0 := by
  ext i
  simp [keithStepVec]

private lemma keithStepVec_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin k → ℕ) :
    keithStepVec (∑ j ∈ s, f j) = ∑ j ∈ s, keithStepVec (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [keithStepVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, keithStepVec_add, ih]

private lemma keithStepVec_iter_sum {k : ℕ} (m : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin k → ℕ) :
    (keithStepVec^[m]) (∑ j ∈ s, f j) = ∑ j ∈ s, (keithStepVec^[m]) (f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, keithStepVec_sum]
    simp only [Function.iterate_succ_apply']

private lemma keithStepVec_iter_smul {k : ℕ} (m c : ℕ) (v : Fin k → ℕ) :
    (keithStepVec^[m]) (c • v) = c • (keithStepVec^[m]) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, keithStepVec_smul]

private lemma ofFn_keithStepVec {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    List.ofFn (keithStepVec v) = keithWindowStep (List.ofFn v) := by
  apply List.ext_getElem
  · simp [keithWindowStep, hk]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, keithWindowStep, keithStepVec]
    by_cases hlt : i + 1 < k
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega)]
      simp [List.getElem_tail]
    · have hi_eq : i = k - 1 := by omega
      simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega)]
      have hlen : (List.ofFn v).tail.length = k - 1 := by simp
      simp only [hlen, hi_eq, Nat.sub_self, List.getElem_singleton, List.sum_ofFn]

private lemma ofFn_keithStepVec_iter {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (v : Fin k → ℕ) :
    List.ofFn ((keithStepVec^[m]) v) = (keithWindowStep^[m]) (List.ofFn v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ofFn_keithStepVec hk, ih]

private lemma getLast?_ofFn {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    (List.ofFn v).getLast? = some (v ⟨k - 1, by omega⟩) := by
  have hne : List.ofFn v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
  simp

/-- The linear coefficient `c_{k, m, i}` of digit `d_i` in the `m`-th Keith recurrence term. -/
private def keithCoeff (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (i : Fin k) : ℕ :=
  ((keithStepVec^[m]) (Pi.single i 1)) ⟨k - 1, by omega⟩

private lemma keithStepVec_iter_last_eq_sum {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (d : Fin k → ℕ) :
    ((keithStepVec^[m]) d) ⟨k - 1, by omega⟩ = ∑ i : Fin k, keithCoeff k hk m i * d i := by
  have hd : d = ∑ i : Fin k, d i • (Pi.single i 1 : Fin k → ℕ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hd, keithStepVec_iter_sum]
  simp only [Finset.sum_apply, keithStepVec_iter_smul, Pi.smul_apply, smul_eq_mul, keithCoeff]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma keithStepVec_last {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    keithStepVec v ⟨k - 1, by omega⟩ = ∑ j : Fin k, v j := by
  have hnot : ¬ (k - 1 + 1 < k) := by omega
  simp [keithStepVec, hnot]

private lemma sum_keithStepVec_ge {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    ∑ j : Fin k, v j ≤ ∑ j : Fin k, keithStepVec v j := by
  have hlast : keithStepVec v ⟨k - 1, by omega⟩ = ∑ j : Fin k, v j := keithStepVec_last hk v
  calc
    ∑ j : Fin k, v j = keithStepVec v ⟨k - 1, by omega⟩ := hlast.symm
    _ ≤ ∑ j : Fin k, keithStepVec v j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

private lemma sum_keithStepVec_le_two_mul {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    ∑ j : Fin k, keithStepVec v j ≤ 2 * ∑ j : Fin k, v j := by
  have hsum : ∑ j : Fin k, keithStepVec v j =
      (∑ j ∈ Finset.univ.erase ⟨k - 1, by omega⟩, keithStepVec v j) + ∑ j : Fin k, v j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨k - 1, by omega⟩), keithStepVec_last hk]
  rw [hsum, two_mul]
  apply Nat.add_le_add_right
  have hinj : ∀ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), j.val + 1 < k := by
    intro j hj
    have hne : j ≠ ⟨k - 1, by omega⟩ := Finset.ne_of_mem_erase hj
    have hval : j.val ≠ k - 1 := fun h => hne (Fin.ext h)
    omega
  let f : Fin k → Fin k := fun j => if h : j.val + 1 < k then ⟨j.val + 1, h⟩ else ⟨0, by omega⟩
  have hf_inj : Set.InjOn f (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)) := by
    intro a ha b hb hab
    have ha' := hinj a ha
    have hb' := hinj b hb
    simp only [f, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  calc
    ∑ j ∈ Finset.univ.erase ⟨k - 1, by omega⟩, keithStepVec v j
        = ∑ j ∈ Finset.univ.erase ⟨k - 1, by omega⟩, v (f j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := hinj j hj
          simp [keithStepVec, f, hj']
    _ = ∑ x ∈ (Finset.univ.erase ⟨k - 1, by omega⟩).image f, v x :=
          (Finset.sum_image (fun a ha b hb h => hf_inj ha hb h)).symm
    _ ≤ ∑ x : Fin k, v x :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private lemma keithStepVec_single_zero {k : ℕ} (hk : 1 ≤ k) :
    keithStepVec (Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℕ)) =
      Pi.single ⟨k - 1, by omega⟩ 1 := by
  ext j
  have hjlt : j.val < k := j.isLt
  by_cases hj : j.val + 1 < k
  · have h1 : keithStepVec (Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℕ)) j =
        (Pi.single (M := fun _ : Fin k => ℕ) (⟨0, by omega⟩ : Fin k) (1 : ℕ)) ⟨j.val + 1, hj⟩ := by
      simp [keithStepVec, hj]
    have hne1 : (⟨j.val + 1, hj⟩ : Fin k) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hne2 : j ≠ ⟨k - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [h1, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  · have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext (show j.val = k - 1 by omega)
    rw [hjeq, keithStepVec_last hk, Pi.single_eq_same]
    simp

private lemma keithStepVec_single_succ {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (hi : i + 1 < k) :
    keithStepVec (Pi.single (⟨i + 1, hi⟩ : Fin k) (1 : ℕ)) =
      Pi.single ⟨i, by omega⟩ 1 + Pi.single ⟨k - 1, by omega⟩ 1 := by
  ext j
  have hjlt : j.val < k := j.isLt
  simp only [Pi.add_apply]
  by_cases hj : j.val + 1 < k
  · have h1 : keithStepVec (Pi.single (⟨i + 1, hi⟩ : Fin k) (1 : ℕ)) j =
        (Pi.single (M := fun _ : Fin k => ℕ) (⟨i + 1, hi⟩ : Fin k) (1 : ℕ)) ⟨j.val + 1, hj⟩ := by
      simp [keithStepVec, hj]
    have hne_last : j ≠ ⟨k - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [h1, Pi.single_eq_of_ne hne_last, add_zero]
    by_cases hji : j = ⟨i, by omega⟩
    · have h1' : (⟨j.val + 1, hj⟩ : Fin k) = ⟨i + 1, hi⟩ := Fin.ext (by simp [hji])
      rw [h1', Pi.single_eq_same, hji, Pi.single_eq_same]
    · have hne_succ : (⟨j.val + 1, hj⟩ : Fin k) ≠ ⟨i + 1, hi⟩ := by
        intro h; apply hji; have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
      rw [Pi.single_eq_of_ne hne_succ, Pi.single_eq_of_ne hji]
  · have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext (show j.val = k - 1 by omega)
    have hne_i : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨i, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [hjeq, keithStepVec_last hk, Pi.single_eq_of_ne hne_i, Pi.single_eq_same, zero_add]
    simp

private lemma keithCoeff_one {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    keithCoeff k hk 1 i = 1 := by
  simp [keithCoeff, keithStepVec_last hk]

private lemma keithCoeff_succ_zero {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    keithCoeff k hk (m + 1) ⟨0, by omega⟩ = keithCoeff k hk m ⟨k - 1, by omega⟩ := by
  simp only [keithCoeff, Function.iterate_succ_apply, keithStepVec_single_zero hk]

private lemma keithCoeff_mono_m {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {m₁ m₂ : ℕ}
    (hm1 : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    keithCoeff k hk m₁ i ≤ keithCoeff k hk m₂ i := by
  have hstep : ∀ m, 1 ≤ m → keithCoeff k hk m i ≤ keithCoeff k hk (m + 1) i := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [keithCoeff]
    rw [show r + 1 + 1 = (r + 1) + 1 from rfl,
      Function.iterate_succ_apply' keithStepVec (r + 1), keithStepVec_last hk,
      Function.iterate_succ_apply' keithStepVec r, keithStepVec_last hk]
    exact sum_keithStepVec_ge hk _
  induction hle with
  | refl => exact le_rfl
  | @step m hle ih => exact ih.trans (hstep m (le_trans hm1 hle))

private lemma keithCoeff_succ_le_two_mul {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {m : ℕ} (hm : 1 ≤ m) :
    keithCoeff k hk (m + 1) i ≤ 2 * keithCoeff k hk m i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [keithCoeff]
  rw [show r + 1 + 1 = (r + 1) + 1 from rfl,
    Function.iterate_succ_apply' keithStepVec (r + 1), keithStepVec_last hk,
    Function.iterate_succ_apply' keithStepVec r, keithStepVec_last hk]
  exact sum_keithStepVec_le_two_mul hk _

private lemma keithCoeff_mono_i {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    ∀ {i j : Fin k}, i ≤ j → keithCoeff k hk m i ≤ keithCoeff k hk m j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    intro i j _
    simp [keithCoeff_one]
  | succ r ih =>
    have hdecomp : ∀ (t : ℕ) (ht : t + 1 < k),
        keithCoeff k hk (r + 2) ⟨t + 1, ht⟩ =
        keithCoeff k hk (r + 1) ⟨t, by omega⟩ + keithCoeff k hk (r + 1) ⟨k - 1, by omega⟩ := by
      intro t ht
      simp only [keithCoeff]
      rw [Function.iterate_succ_apply keithStepVec (r + 1),
        keithStepVec_single_succ hk t ht,
        show (Pi.single ⟨t, by omega⟩ 1 + Pi.single ⟨k - 1, by omega⟩ 1 : Fin k → ℕ) =
          ∑ b ∈ ({false, true} : Finset Bool),
            if b then Pi.single ⟨k - 1, by omega⟩ 1 else Pi.single ⟨t, by omega⟩ 1 by
          simp]
      rw [keithStepVec_iter_sum]
      simp [Finset.sum_apply, Finset.sum_pair (by decide : (false : Bool) ≠ true)]
    have hstep : ∀ (a : ℕ) (ha : a + 1 < k),
        keithCoeff k hk (r + 2) ⟨a, by omega⟩ ≤ keithCoeff k hk (r + 2) ⟨a + 1, ha⟩ := by
      intro a ha
      cases a with
      | zero =>
        rw [keithCoeff_succ_zero, hdecomp 0 ha]
        omega
      | succ a =>
        rw [hdecomp a (by omega), hdecomp (a + 1) ha]
        have hlt : (⟨a, by omega⟩ : Fin k) ≤ ⟨a + 1, by omega⟩ := by simp [Fin.le_def]
        exact Nat.add_le_add_right (ih hlt) _
    intro i j hij
    have hnat : ∀ (a b : ℕ) (ha : a < k) (hb : b < k), a ≤ b →
        keithCoeff k hk (r + 2) ⟨a, ha⟩ ≤ keithCoeff k hk (r + 2) ⟨b, hb⟩ := by
      intro a b ha hb hab
      induction hab with
      | refl => exact le_rfl
      | @step m hm ihm => exact (ihm (by omega)).trans (hstep m hb)
    exact hnat i.val j.val i.isLt j.isLt hij

private lemma keithCoeff_double_two_steps {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    2 * keithCoeff k (by omega) m ⟨0, by omega⟩ ≤
      keithCoeff k (by omega) (m + 2) ⟨0, by omega⟩ := by
  have hk1 : 1 ≤ k := by omega
  have h1 : ∀ (j : ℕ),
      ((keithStepVec^[j + 1]) (Pi.single (⟨0, by omega⟩ : Fin k) 1)) ⟨k - 2, by omega⟩ =
        keithCoeff k hk1 j ⟨0, by omega⟩ := by
    intro j
    have hlt : k - 2 + 1 < k := by omega
    simp only [keithCoeff, Function.iterate_succ_apply', keithStepVec, hlt, ↓reduceDIte]
    exact congrArg ((keithStepVec^[j]) (Pi.single (⟨0, by omega⟩ : Fin k) 1))
      (Fin.ext (show k - 2 + 1 = k - 1 by omega))
  have hsum : keithCoeff k hk1 (m + 2) ⟨0, by omega⟩ =
      ∑ j : Fin k, ((keithStepVec^[m + 1]) (Pi.single (⟨0, by omega⟩ : Fin k) 1)) j := by
    simp only [keithCoeff]
    rw [Function.iterate_succ_apply', keithStepVec_last hk1]
  have hne : (⟨k - 2, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hpair :
      ((keithStepVec^[m + 1]) (Pi.single (⟨0, by omega⟩ : Fin k) 1)) ⟨k - 2, by omega⟩ +
      ((keithStepVec^[m + 1]) (Pi.single (⟨0, by omega⟩ : Fin k) 1)) ⟨k - 1, by omega⟩ ≤
      ∑ j : Fin k, ((keithStepVec^[m + 1]) (Pi.single (⟨0, by omega⟩ : Fin k) 1)) j := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [hsum]
  rw [h1 m] at hpair
  have hmono : keithCoeff k hk1 m ⟨0, by omega⟩ ≤ keithCoeff k hk1 (m + 1) ⟨0, by omega⟩ :=
    keithCoeff_mono_m hk1 ⟨0, by omega⟩ hm (by omega)
  change keithCoeff k hk1 m ⟨0, by omega⟩ + keithCoeff k hk1 (m + 1) ⟨0, by omega⟩ ≤ _ at hpair
  omega

private lemma keithCoeff_pow_two_steps {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    2 ^ t * keithCoeff k (by omega) m ⟨0, by omega⟩ ≤
      keithCoeff k (by omega) (m + 2 * t) ⟨0, by omega⟩ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := keithCoeff_double_two_steps hk (m := m + 2 * t) (by omega)
    rw [show m + 2 * (t + 1) = (m + 2 * t) + 2 by omega, pow_succ']
    calc
      2 * 2 ^ t * keithCoeff k (by omega) m ⟨0, by omega⟩
          = 2 * (2 ^ t * keithCoeff k (by omega) m ⟨0, by omega⟩) := by ring
      _ ≤ 2 * keithCoeff k (by omega) (m + 2 * t) ⟨0, by omega⟩ := Nat.mul_le_mul_left 2 ih
      _ ≤ keithCoeff k (by omega) (m + 2 * t + 2) ⟨0, by omega⟩ := hstep

end Recurrence

section Combinatorics

/-- Elementary central binomial bound: `n.choose (n / 2) ≤ 2^n / √(n + 1)` for all `n : ℕ`. -/
private lemma choose_half_le_pow_div_sqrt (n : ℕ) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) := by
  have hchoose_step : ∀ a b : ℕ, (a + 1) * a.choose b = (b + 1) * (a + 1).choose (b + 1) := by
    intro a b
    exact (Nat.add_one_mul_choose_eq a b).trans (mul_comm _ _)
  have heven : ∀ m : ℕ, ((2 * m).choose m : ℝ) ≤ (4 : ℝ) ^ m / Real.sqrt (2 * (m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) * (m + 1 : ℝ) =
          (2 * (2 * (m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by
        have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) =
            2 * (2 * m + 1) * (2 * m).choose m := by
          have h1 := hchoose_step (2 * m + 1) m
          have h2 := hchoose_step (2 * m) m
          have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            exact Nat.choose_symm_of_eq_add (show 2 * m + 1 = (m + 1) + m by omega)
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          rw [h3] at h2
          nlinarith
        exact_mod_cast hnat
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hs1 : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hs2 : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      have hratio : (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) ≤
          Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hs2]
        have hsq : ((2 * (m : ℝ) + 1) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
            (Real.sqrt (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast
          nlinarith
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (m : ℝ) + 1 by positivity) hs2.le,
          mul_nonneg hs1.le (show (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) by positivity)]
      have hval : ((2 * (m + 1)).choose (m + 1) : ℝ) =
          4 * ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * ((2 * m).choose m : ℝ) := by
        field_simp [hm1.ne']
        linarith
      rw [hval]
      calc
        4 * ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * ((2 * m).choose m : ℝ)
            ≤ 4 * (Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
              ((4 : ℝ) ^ m / Real.sqrt (2 * (m : ℝ) + 1)) := by
              gcongr
        _ = (4 : ℝ) ^ (m + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
              rw [pow_succ']
              field_simp [hs1.ne', hs2.ne']
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [Nat.mul_div_right _ (by omega : 0 < 2)]
    have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
      rw [pow_mul]; norm_num
    rw [h4]
    simpa [Nat.cast_mul] using heven m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hnat : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
      have h2 := hchoose_step (2 * m) m
      have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        exact Nat.choose_symm_of_eq_add (show 2 * m + 1 = (m + 1) + m by omega)
      rw [h3] at h2
      linarith
    have hR : ((2 * m + 1).choose m : ℝ) =
        ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm1]
      exact_mod_cast hnat
    have hs1 : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : (0 : ℝ) < Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    have h4 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have hratio : (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) ≤
        2 * Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hs2]
      have hsq : ((2 * (m : ℝ) + 1) * Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
          (2 * Real.sqrt (2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast
        nlinarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (m : ℝ) + 1 by positivity) hs2.le,
        mul_nonneg (show (0 : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ) + 1) by positivity)
          (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)]
    rw [hR, h4]
    calc
      ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ)
          ≤ (2 * Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1)) *
            ((4 : ℝ) ^ m / Real.sqrt (2 * (m : ℝ) + 1)) := by
            gcongr
            exact heven m
      _ = 2 * (4 : ℝ) ^ m / Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1) := by
            field_simp [hs1.ne', hs2.ne']

/-- Littlewood–Offord bound on `{0, ..., 9}^k` via Sperner's theorem:
if `α : Fin k → ℤ` is strictly increasing (for `k ≥ 2`), then at most
`5^k * 2 * (k - 1).choose ((k - 1) / 2)` tuples `d : Fin k → Fin 10` satisfy `∑ i, α i * d i = 0`. -/
private lemma card_linear_zero_digits_le {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ℤ)
    (hstrict : StrictMono α) :
    (Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, α i * ((d i).val : ℤ) = 0)).card ≤
      5 ^ k * (2 * (k - 1).choose ((k - 1) / 2)) := by
  classical
  have hex : ∃ z₀ : Fin k, ∀ i : Fin k, i ≠ z₀ → α i ≠ 0 := by
    by_cases h0 : ∃ j : Fin k, α j = 0
    · rcases h0 with ⟨j, hj⟩
      exact ⟨j, fun i hij hα => hij (hstrict.injective (hα.trans hj.symm))⟩
    · push Not at h0
      exact ⟨⟨0, by omega⟩, fun i _ => h0 i⟩
  obtain ⟨z₀, hz₀⟩ := hex
  let rOf : (Fin k → Fin 10) → (Fin k → Fin 5) := fun d i => ⟨(d i).val % 5, Nat.mod_lt _ (by omega)⟩
  let bOf : (Fin k → Fin 10) → (Fin k → Bool) := fun d i => decide (5 ≤ (d i).val)
  have hdecomp : ∀ (d : Fin k → Fin 10) (i : Fin k),
      ((d i).val : ℤ) = ((rOf d i).val : ℤ) + 5 * (if bOf d i then 1 else 0) := by
    intro d i
    have hlt := (d i).isLt
    simp only [rOf, bOf]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h; omega
    · simp only [decide_eq_true_eq] at h; omega
  have hpair_inj : Function.Injective (fun d : Fin k → Fin 10 => (rOf d, bOf d)) := by
    intro d₁ d₂ h
    rcases Prod.mk.inj h with ⟨hr, hb⟩
    ext i
    have h1 := hdecomp d₁ i
    have h2 := hdecomp d₂ i
    have hri : rOf d₁ i = rOf d₂ i := congrFun hr i
    have hbi : bOf d₁ i = bOf d₂ i := congrFun hb i
    rw [hri, hbi] at h1
    omega
  set Sol := Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, α i * ((d i).val : ℤ) = 0)
  have hfiber : ∀ (p : (Fin k → Fin 5) × Bool),
      (Sol.filter (fun d => (rOf d, bOf d z₀) = p)).card ≤ (k - 1).choose ((k - 1) / 2) := by
    rintro ⟨r, b₀⟩
    let I := {i : Fin k // i ≠ z₀}
    have hcardI : Fintype.card I = k - 1 := by
      simp [I, Fintype.card_subtype_compl, Fintype.card_fin]
    let toSet : (Fin k → Fin 10) → Finset I := fun d =>
      Finset.univ.filter fun i : I => if 0 < α i.val then bOf d i.val else !(bOf d i.val)
    let Fib := Sol.filter (fun d => (rOf d, bOf d z₀) = (r, b₀))
    have htoSet_inj : Set.InjOn toSet Fib := by
      intro d₁ hd₁ d₂ hd₂ heq
      rcases Finset.mem_filter.mp hd₁ with ⟨_, hp1⟩
      rcases Finset.mem_filter.mp hd₂ with ⟨_, hp2⟩
      rcases Prod.mk.inj hp1 with ⟨hr1, hb1⟩
      rcases Prod.mk.inj hp2 with ⟨hr2, hb2⟩
      apply hpair_inj
      refine Prod.ext (hr1.trans hr2.symm) ?_
      funext i
      by_cases hi : i = z₀
      · subst hi; exact hb1.trans hb2.symm
      · have hmem := Finset.ext_iff.mp heq ⟨i, hi⟩
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        split_ifs at hmem
        · exact Bool.eq_iff_iff.mpr hmem
        · cases h1 : bOf d₁ i <;> cases h2 : bOf d₂ i <;> simp_all
    have hweight_eq : ∀ d ∈ Fib,
        5 * (∑ i ∈ toSet d, |α i.val|) +
        5 * (∑ i : I, if 0 < α i.val then (0 : ℤ) else α i.val) +
        5 * (α z₀ * (if b₀ then 1 else 0)) +
        ∑ i : Fin k, α i * ((r i).val : ℤ) = 0 := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdSol, hp⟩
      rcases Prod.mk.inj hp with ⟨hr, hb⟩
      have hzero : ∑ i : Fin k, α i * ((d i).val : ℤ) = 0 := (Finset.mem_filter.mp hdSol).2
      have hsplit : ∑ i : Fin k, α i * ((d i).val : ℤ) =
          (∑ i : Fin k, α i * ((r i).val : ℤ)) +
          5 * ∑ i : Fin k, α i * (if bOf d i then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdecomp d i, hr]
        ring
      have hsplit_z0 : ∑ i : Fin k, α i * (if bOf d i then 1 else 0) =
          α z₀ * (if b₀ then 1 else 0) +
          ∑ i : I, α i.val * (if bOf d i.val then 1 else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hb]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase z₀)
          (fun x => by simp) (fun x => α x * (if bOf d x then 1 else 0))
      have hterm : ∀ i : I,
          α i.val * (if bOf d i.val then 1 else 0) =
          (if i ∈ toSet d then |α i.val| else 0) + (if 0 < α i.val then 0 else α i.val) := by
        intro i
        have hne : α i.val ≠ 0 := hz₀ i.val i.property
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hpos : 0 < α i.val
        · simp only [hpos, ↓reduceIte, abs_of_pos hpos]
          cases bOf d i.val <;> simp
        · have hneg : α i.val < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          simp only [hpos, ↓reduceIte, abs_of_neg hneg]
          cases bOf d i.val <;> simp
      have hsumI : ∑ i : I, α i.val * (if bOf d i.val then 1 else 0) =
          (∑ i ∈ toSet d, |α i.val|) + ∑ i : I, if 0 < α i.val then (0 : ℤ) else α i.val := by
        calc
          ∑ i : I, α i.val * (if bOf d i.val then 1 else 0)
              = ∑ i : I, ((if i ∈ toSet d then |α i.val| else 0) +
                  (if 0 < α i.val then 0 else α i.val)) :=
                Finset.sum_congr rfl fun i _ => hterm i
          _ = (∑ i : I, if i ∈ toSet d then |α i.val| else 0) +
              (∑ i : I, if 0 < α i.val then 0 else α i.val) := Finset.sum_add_distrib
          _ = (∑ i ∈ toSet d, |α i.val|) +
              (∑ i : I, if 0 < α i.val then 0 else α i.val) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsplit, hsplit_z0, hsumI] at hzero
      linarith
    let 𝒜 : Finset (Finset I) := Fib.image toSet
    have hantichain : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset I)) := by
      intro s₁ hs₁ s₂ hs₂ hne hsub
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨d₂, hd₂, rfl⟩
      have heq_w : ∑ i ∈ toSet d₁, |α i.val| = ∑ i ∈ toSet d₂, |α i.val| := by
        have hw1 := hweight_eq d₁ hd₁
        have hw2 := hweight_eq d₂ hd₂
        linarith
      have hssub : toSet d₁ ⊂ toSet d₂ := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      obtain ⟨j, hj2, hj1⟩ := Finset.exists_of_ssubset hssub
      have hdiff : ∑ i ∈ toSet d₂, |α i.val| =
          (∑ i ∈ toSet d₁, |α i.val|) + ∑ i ∈ toSet d₂ \ toSet d₁, |α i.val| := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      have hpos_j : 0 < |α j.val| := abs_pos.mpr (hz₀ j.val j.property)
      have hpos_sum : 0 < ∑ i ∈ toSet d₂ \ toSet d₁, |α i.val| :=
        lt_of_lt_of_le hpos_j
          (Finset.single_le_sum (f := fun i : I => |α i.val|) (fun _ _ => abs_nonneg _)
            (Finset.mem_sdiff.mpr ⟨hj2, hj1⟩))
      linarith
    have hsperner := hantichain.sperner
    rw [hcardI] at hsperner
    calc
      Fib.card = 𝒜.card := (Finset.card_image_of_injOn htoSet_inj).symm
      _ ≤ (k - 1).choose ((k - 1) / 2) := hsperner
  have hpart : Sol.card =
      ∑ p : (Fin k → Fin 5) × Bool, (Sol.filter (fun d => (rOf d, bOf d z₀) = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext d
      simp
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  rw [hpart]
  calc
    ∑ p : (Fin k → Fin 5) × Bool, (Sol.filter (fun d => (rOf d, bOf d z₀) = p)).card
        ≤ ∑ _p : (Fin k → Fin 5) × Bool, (k - 1).choose ((k - 1) / 2) :=
          Finset.sum_le_sum fun p _ => hfiber p
    _ = Fintype.card ((Fin k → Fin 5) × Bool) * (k - 1).choose ((k - 1) / 2) := by
          simp
    _ = 5 ^ k * (2 * (k - 1).choose ((k - 1) / 2)) := by
          simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
          ring

/-- Bucket A Markov bound: at most `4^k` digit tuples `d : Fin k → Fin 10` have digit sum `< k`. -/
private lemma card_small_digit_sum_le (k : ℕ) :
    (Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card ≤ 4 ^ k := by
  have hsum_single : ∑ r : Fin 10, ((1 / 2 : ℝ)) ^ r.val ≤ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num
  have hsum_prod : ∑ d : Fin k → Fin 10, ((1 / 2 : ℝ)) ^ (∑ i : Fin k, (d i).val) =
      (∑ r : Fin 10, ((1 / 2 : ℝ)) ^ r.val) ^ k := by
    have h1 : ∀ d : Fin k → Fin 10,
        ((1 / 2 : ℝ)) ^ (∑ i : Fin k, (d i).val) = ∏ i : Fin k, ((1 / 2 : ℝ)) ^ (d i).val := by
      intro d
      rw [Finset.prod_pow_eq_pow_sum]
    simp_rw [h1]
    have hps := (Fintype.prod_sum (fun (_ : Fin k) (r : Fin 10) => ((1 / 2 : ℝ)) ^ r.val)).symm
    simpa using hps
  have hmarkov :
      ((Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card : ℝ) *
        (1 / 2 : ℝ) ^ k ≤
      ∑ d : Fin k → Fin 10, ((1 / 2 : ℝ)) ^ (∑ i : Fin k, (d i).val) := by
    calc
      ((Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card : ℝ) *
          (1 / 2 : ℝ) ^ k
          = ∑ _d ∈ Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k),
              (1 / 2 : ℝ) ^ k := by simp
      _ ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k),
              (1 / 2 : ℝ) ^ (∑ i : Fin k, (d i).val) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hlt : ∑ i : Fin k, (d i).val < k := (Finset.mem_filter.mp hd).2
            exact pow_le_pow_of_le_one (by positivity) (by norm_num) hlt.le
      _ ≤ ∑ d : Fin k → Fin 10, (1 / 2 : ℝ) ^ (∑ i : Fin k, (d i).val) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  have hle : ((Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card : ℝ) ≤
      (4 : ℝ) ^ k := by
    have hpow2 : ∑ d : Fin k → Fin 10, ((1 / 2 : ℝ)) ^ (∑ i : Fin k, (d i).val) ≤ (2 : ℝ) ^ k := by
      rw [hsum_prod]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_single k
    have hmul : ((Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card : ℝ) *
        (1 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := hmarkov.trans hpow2
    calc
      ((Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card : ℝ)
          = (((Finset.univ.filter (fun d : Fin k → Fin 10 => ∑ i : Fin k, (d i).val < k)).card : ℝ) *
              (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by gcongr
      _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  exact_mod_cast hle

private lemma four_pow_le_ten_pow_div_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ^ k ≤ (10 : ℝ) ^ k / Real.sqrt (k : ℝ) := by
  have hnat : 4 ^ k * k ≤ 10 ^ k := by
    induction k with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · norm_num
      · have ih' := ih (by omega)
        have hstep : 4 ^ (n + 2) * (n + 2) ≤ 8 * (4 ^ (n + 1) * (n + 1)) := by
          have hlin : n + 2 ≤ 2 * (n + 1) := by omega
          calc
            4 ^ (n + 2) * (n + 2) = 4 * 4 ^ (n + 1) * (n + 2) := by rw [pow_succ']
            _ ≤ 4 * 4 ^ (n + 1) * (2 * (n + 1)) := Nat.mul_le_mul_left _ hlin
            _ = 8 * (4 ^ (n + 1) * (n + 1)) := by ring
        have h10 : 8 * 10 ^ (n + 1) ≤ 10 ^ (n + 2) := by
          rw [pow_succ' 10 (n + 1)]
          exact Nat.mul_le_mul_right _ (by omega)
        exact hstep.trans ((Nat.mul_le_mul_left 8 ih').trans h10)
  have hsqrt : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  calc
    (4 : ℝ) ^ k * Real.sqrt (k : ℝ) ≤ (4 : ℝ) ^ k * (k : ℝ) := by gcongr
    _ ≤ (10 : ℝ) ^ k := by exact_mod_cast hnat

end Combinatorics

section MainBound

/-- Helper: reconstruct an integer from a `Fin k → Fin 10` digit vector (most-significant first). -/
private def valOfDigits {k : ℕ} (d : Fin k → Fin 10) : ℕ :=
  ∑ i : Fin k, (d i).val * 10 ^ (k - 1 - i.val)

private lemma valOfDigits_eq_ofDigits {k : ℕ} (d : Fin k → Fin 10) :
    valOfDigits d = Nat.ofDigits 10 (List.ofFn (fun i : Fin k => (d i).val)).reverse := by
  have hlist : ∀ (l : List ℕ),
      Nat.ofDigits 10 l.reverse =
        ∑ i : Fin l.length, l[i.val] * 10 ^ (l.length - 1 - i.val) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.reverse_cons, Nat.ofDigits_append, ih]
      simp only [List.length_reverse, Nat.ofDigits_singleton]
      have hsum_cons :
          ∑ i : Fin (a :: t).length, (a :: t)[i.val] * 10 ^ ((a :: t).length - 1 - i.val) =
          a * 10 ^ t.length + ∑ i : Fin t.length, t[i.val] * 10 ^ (t.length - 1 - i.val) := by
        change ∑ i : Fin (t.length + 1), (a :: t)[i.val] * 10 ^ (t.length + 1 - 1 - i.val) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; omega
      rw [hsum_cons, add_comm, mul_comm a]
  rw [hlist (List.ofFn fun i : Fin k => (d i).val)]
  unfold valOfDigits
  refine Finset.sum_equiv (finCongr List.length_ofFn.symm) (fun _ => by simp) fun i _ => ?_
  simp

/-- Every `k`-digit base-10 integer `N` maps to its `Fin k → Fin 10` digit vector `d`
satisfying `valOfDigits d = N` and `List.ofFn (fun i => (d i).val) = (Nat.digits 10 N).reverse`. -/
private lemma exists_digitVec_of_length {k N : ℕ} (hN : (Nat.digits 10 N).length = k) :
    ∃ d : Fin k → Fin 10,
      List.ofFn (fun i : Fin k => (d i).val) = (Nat.digits 10 N).reverse ∧
      valOfDigits d = N := by
  have hlen : (Nat.digits 10 N).reverse.length = k := by simp [hN]
  have hlt : ∀ i : Fin k, (Nat.digits 10 N).reverse[i.val]'(by rw [hlen]; exact i.isLt) < 10 := by
    intro i
    have hmem : (Nat.digits 10 N).reverse[i.val]'(by rw [hlen]; exact i.isLt) ∈ Nat.digits 10 N := by
      rw [← List.mem_reverse]
      exact List.getElem_mem _
    exact Nat.digits_lt_base (by omega) hmem
  let d : Fin k → Fin 10 := fun i =>
    ⟨(Nat.digits 10 N).reverse[i.val]'(by rw [hlen]; exact i.isLt), hlt i⟩
  have hofFn : List.ofFn (fun i : Fin k => (d i).val) = (Nat.digits 10 N).reverse := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [d]
  refine ⟨d, hofFn, ?_⟩
  rw [valOfDigits_eq_ofDigits, hofFn, List.reverse_reverse, Nat.ofDigits_digits]

/-- Number of `k`-digit base-10 Keith numbers (`k ≥ 2`) is at most `17 * 10^k / √k`. -/
private lemma card_keith_digits_length_le {k : ℕ} (hk : 2 ≤ k) :
    ({N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}.ncard : ℝ) ≤
      17 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  set S_k : Set ℕ := {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}
  let BucketA : Finset (Fin k → Fin 10) :=
    Finset.univ.filter fun d => ∑ i : Fin k, (d i).val < k
  let Mset : Set ℕ :=
    {m : ℕ | 1 ≤ m ∧ 10 ^ (k - 1) ≤ 18 * k * keithCoeff k hk1 m ⟨0, by omega⟩ ∧
      k * keithCoeff k hk1 m ⟨0, by omega⟩ < 10 ^ k}
  have hM_sub : ∃ m₀ : ℕ, Mset ⊆ (Finset.Ico m₀ (m₀ + 16) : Set ℕ) := by
    by_cases hne : Mset.Nonempty
    · refine ⟨sInf Mset, fun m hm => ?_⟩
      simp only [Finset.coe_Ico, Set.mem_Ico]
      have hm₀_mem : sInf Mset ∈ Mset := Nat.sInf_mem hne
      have hm_ge : sInf Mset ≤ m := Nat.sInf_le hm
      refine ⟨hm_ge, ?_⟩
      by_contra hnot
      push Not at hnot
      have hpow : 2 ^ 8 * keithCoeff k hk1 (sInf Mset) ⟨0, by omega⟩ ≤
          keithCoeff k hk1 (sInf Mset + 2 * 8) ⟨0, by omega⟩ :=
        keithCoeff_pow_two_steps hk hm₀_mem.1 8
      have hmono : keithCoeff k hk1 (sInf Mset + 2 * 8) ⟨0, by omega⟩ ≤
          keithCoeff k hk1 m ⟨0, by omega⟩ :=
        keithCoeff_mono_m hk1 ⟨0, by omega⟩ (by omega) (by omega)
      have hbig : 256 * keithCoeff k hk1 (sInf Mset) ⟨0, by omega⟩ ≤
          keithCoeff k hk1 m ⟨0, by omega⟩ := by
        calc
          256 * keithCoeff k hk1 (sInf Mset) ⟨0, by omega⟩
              = 2 ^ 8 * keithCoeff k hk1 (sInf Mset) ⟨0, by omega⟩ := by norm_num
          _ ≤ keithCoeff k hk1 (sInf Mset + 2 * 8) ⟨0, by omega⟩ := hpow
          _ ≤ keithCoeff k hk1 m ⟨0, by omega⟩ := hmono
      have h1 := hm₀_mem.2.1
      have h2 := hm.2.2
      have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      nlinarith
    · refine ⟨0, fun m hm => False.elim (hne ⟨m, hm⟩)⟩
  obtain ⟨m₀, hm₀_sub⟩ := hM_sub
  let SolOf (m : ℕ) : Finset (Fin k → Fin 10) :=
    Finset.univ.filter fun d =>
      ∑ i : Fin k, ((keithCoeff k hk1 m i : ℤ) - (10 ^ (k - 1 - i.val) : ℤ)) * ((d i).val : ℤ) = 0
  let Cover : Finset (Fin k → Fin 10) :=
    BucketA ∪ (Finset.Ico m₀ (m₀ + 16)).biUnion SolOf
  have hSk_sub : S_k ⊆ (Cover.image valOfDigits : Set ℕ) := by
    intro N ⟨hNlen, _, hN10, m, hm1, hlast⟩
    obtain ⟨d, hofFn, hval⟩ := exists_digitVec_of_length hNlen
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, ?_, hval⟩)
    by_cases hsmall : ∑ i : Fin k, (d i).val < k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall⟩)
    · apply Finset.mem_union_right
      push Not at hsmall
      have hkeith_eq : ∑ i : Fin k, keithCoeff k hk1 m i * (d i).val = N := by
        rw [← hofFn, ← ofFn_keithStepVec_iter hk1 m, getLast?_ofFn hk1, Option.some.injEq] at hlast
        rw [← keithStepVec_iter_last_eq_sum hk1 m, hlast]
      have hd_sol : d ∈ SolOf m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : (∑ i : Fin k, (keithCoeff k hk1 m i : ℤ) * ((d i).val : ℤ)) = (N : ℤ) := by
          exact_mod_cast hkeith_eq
        have h2 : (∑ i : Fin k, (10 ^ (k - 1 - i.val) : ℤ) * ((d i).val : ℤ)) = (N : ℤ) := by
          have : ∑ i : Fin k, 10 ^ (k - 1 - i.val) * (d i).val = N := by
            rw [← hval, valOfDigits]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          exact_mod_cast this
        calc
          ∑ i : Fin k, ((keithCoeff k hk1 m i : ℤ) - (10 ^ (k - 1 - i.val) : ℤ)) * ((d i).val : ℤ)
              = ∑ i : Fin k, ((keithCoeff k hk1 m i : ℤ) * ((d i).val : ℤ) -
                  (10 ^ (k - 1 - i.val) : ℤ) * ((d i).val : ℤ)) :=
                Finset.sum_congr rfl fun i _ => sub_mul _ _ _
          _ = (∑ i : Fin k, (keithCoeff k hk1 m i : ℤ) * ((d i).val : ℤ)) -
              (∑ i : Fin k, (10 ^ (k - 1 - i.val) : ℤ) * ((d i).val : ℤ)) :=
                Finset.sum_sub_distrib _ _
          _ = (N : ℤ) - (N : ℤ) := by rw [h1, h2]
          _ = 0 := sub_self _
      have hN_pos : N ≠ 0 := by omega
      have hN_ge : 10 ^ (k - 1) ≤ N := by
        have h1 := Nat.base_pow_length_digits_le 10 N (by omega) hN_pos
        rw [hNlen] at h1
        have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        omega
      have hN_lt : N < 10 ^ k := by
        rw [← hNlen]
        exact Nat.lt_base_pow_length_digits (by omega)
      have hc_lo : keithCoeff k hk1 m ⟨0, by omega⟩ * (∑ i : Fin k, (d i).val) ≤ N := by
        calc
          keithCoeff k hk1 m ⟨0, by omega⟩ * (∑ i : Fin k, (d i).val)
              = ∑ i : Fin k, keithCoeff k hk1 m ⟨0, by omega⟩ * (d i).val := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin k, keithCoeff k hk1 m i * (d i).val :=
                Finset.sum_le_sum fun i _ =>
                  Nat.mul_le_mul_right _
                    (keithCoeff_mono_i hk1 m hm1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
          _ = N := hkeith_eq
      have hc_hi : N ≤ 2 * keithCoeff k hk1 m ⟨0, by omega⟩ * (∑ i : Fin k, (d i).val) := by
        calc
          N = ∑ i : Fin k, keithCoeff k hk1 m i * (d i).val := hkeith_eq.symm
          _ ≤ ∑ i : Fin k, (2 * keithCoeff k hk1 m ⟨0, by omega⟩) * (d i).val := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hilt : i.val < k := i.isLt
                have hle_last : keithCoeff k hk1 m i ≤ keithCoeff k hk1 m ⟨k - 1, by omega⟩ :=
                  keithCoeff_mono_i hk1 m hm1 (Fin.le_iff_val_le_val.mpr (show i.val ≤ k - 1 by omega))
                have hlast_le : keithCoeff k hk1 m ⟨k - 1, by omega⟩ ≤
                    2 * keithCoeff k hk1 m ⟨0, by omega⟩ := by
                  rw [← keithCoeff_succ_zero hk1 m]
                  exact keithCoeff_succ_le_two_mul hk1 ⟨0, by omega⟩ hm1
                exact Nat.mul_le_mul_right _ (hle_last.trans hlast_le)
          _ = 2 * keithCoeff k hk1 m ⟨0, by omega⟩ * (∑ i : Fin k, (d i).val) :=
                (Finset.mul_sum _ _ _).symm
      have hS_le : ∑ i : Fin k, (d i).val ≤ 9 * k := by
        calc
          ∑ i : Fin k, (d i).val ≤ ∑ _i : Fin k, 9 := Finset.sum_le_sum fun i _ => by
            have := (d i).isLt; omega
          _ = 9 * k := by simp [mul_comm]
      have hm_mem : m ∈ Mset := by
        refine ⟨hm1, ?_, ?_⟩
        · calc
            10 ^ (k - 1) ≤ N := hN_ge
            _ ≤ 2 * keithCoeff k hk1 m ⟨0, by omega⟩ * (∑ i : Fin k, (d i).val) := hc_hi
            _ ≤ 2 * keithCoeff k hk1 m ⟨0, by omega⟩ * (9 * k) := Nat.mul_le_mul_left _ hS_le
            _ = 18 * k * keithCoeff k hk1 m ⟨0, by omega⟩ := by ring
        · calc
            k * keithCoeff k hk1 m ⟨0, by omega⟩
                = keithCoeff k hk1 m ⟨0, by omega⟩ * k := mul_comm _ _
            _ ≤ keithCoeff k hk1 m ⟨0, by omega⟩ * (∑ i : Fin k, (d i).val) :=
                  Nat.mul_le_mul_left _ hsmall
            _ ≤ N := hc_lo
            _ < 10 ^ k := hN_lt
      have hm_ico : m ∈ Finset.Ico m₀ (m₀ + 16) := Finset.mem_coe.mp (hm₀_sub hm_mem)
      exact Finset.mem_biUnion.mpr ⟨m, hm_ico, hd_sol⟩
  have hSol_card_all : ∀ m : ℕ, ((SolOf m).card : ℝ) ≤ (10 : ℝ) ^ k / Real.sqrt (k : ℝ) := by
    intro m
    let α : Fin k → ℤ := fun i => (keithCoeff k hk1 m i : ℤ) - (10 ^ (k - 1 - i.val) : ℤ)
    have hstrict : StrictMono α := by
      intro i j hij
      have h1 : keithCoeff k hk1 m i ≤ keithCoeff k hk1 m j := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp only [keithCoeff, Function.iterate_zero_apply, Pi.single_apply]
          by_cases hj : (⟨k - 1, by omega⟩ : Fin k) = j
          · simp only [hj, ↓reduceIte]
            split_ifs <;> omega
          · have hi : (⟨k - 1, by omega⟩ : Fin k) ≠ i := by
              intro h
              have := congrArg Fin.val h
              have hlt := Fin.lt_def.mp hij
              simp at this; omega
            simp only [hi, hj, ↓reduceIte, le_refl]
        · exact keithCoeff_mono_i hk1 m hmpos hij.le
      have h2 : 10 ^ (k - 1 - j.val) < 10 ^ (k - 1 - i.val) :=
        Nat.pow_lt_pow_right (by omega) (by have := Fin.lt_def.mp hij; omega)
      have h1Z : (keithCoeff k hk1 m i : ℤ) ≤ (keithCoeff k hk1 m j : ℤ) := by exact_mod_cast h1
      have h2Z : (10 ^ (k - 1 - j.val) : ℤ) < (10 ^ (k - 1 - i.val) : ℤ) := by exact_mod_cast h2
      dsimp [α]; linarith
    have hlo := card_linear_zero_digits_le hk α hstrict
    have hbin := choose_half_le_pow_div_sqrt (k - 1)
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by rw [Nat.cast_sub hk1]; simp
    rw [hcast] at hbin
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    calc
      ((SolOf m).card : ℝ)
          ≤ (5 : ℝ) ^ k * (2 * ((k - 1).choose ((k - 1) / 2) : ℝ)) := by exact_mod_cast hlo
      _ ≤ (5 : ℝ) ^ k * (2 * ((2 : ℝ) ^ (k - 1) / Real.sqrt (k : ℝ))) := by gcongr
      _ = (5 : ℝ) ^ k * ((2 : ℝ) * (2 : ℝ) ^ (k - 1)) / Real.sqrt (k : ℝ) := by ring
      _ = (5 : ℝ) ^ k * (2 : ℝ) ^ k / Real.sqrt (k : ℝ) := by rw [h2pow]
      _ = (10 : ℝ) ^ k / Real.sqrt (k : ℝ) := by rw [← mul_pow]; norm_num
  have hCover_card : (Cover.card : ℝ) ≤ 17 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
    have h1 : Cover.card ≤ BucketA.card + ((Finset.Ico m₀ (m₀ + 16)).biUnion SolOf).card :=
      Finset.card_union_le _ _
    have h2 : (((Finset.Ico m₀ (m₀ + 16)).biUnion SolOf).card : ℝ) ≤
        16 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
      have hbi : ((Finset.Ico m₀ (m₀ + 16)).biUnion SolOf).card ≤
          ∑ m ∈ Finset.Ico m₀ (m₀ + 16), (SolOf m).card := Finset.card_biUnion_le
      calc
        (((Finset.Ico m₀ (m₀ + 16)).biUnion SolOf).card : ℝ)
            ≤ ∑ m ∈ Finset.Ico m₀ (m₀ + 16), ((SolOf m).card : ℝ) := by exact_mod_cast hbi
        _ ≤ ∑ _m ∈ Finset.Ico m₀ (m₀ + 16), ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) :=
              Finset.sum_le_sum fun m _ => hSol_card_all m
        _ = 16 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by simp
    have hA : (BucketA.card : ℝ) ≤ (10 : ℝ) ^ k / Real.sqrt (k : ℝ) :=
      (by exact_mod_cast card_small_digit_sum_le k : (BucketA.card : ℝ) ≤ (4 : ℝ) ^ k).trans
        (four_pow_le_ten_pow_div_sqrt hk1)
    calc
      (Cover.card : ℝ)
          ≤ (BucketA.card : ℝ) + (((Finset.Ico m₀ (m₀ + 16)).biUnion SolOf).card : ℝ) := by
            exact_mod_cast h1
      _ ≤ (10 : ℝ) ^ k / Real.sqrt (k : ℝ) + 16 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
            linarith
      _ = 17 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by ring
  have hncard : S_k.ncard ≤ Cover.card := by
    calc
      S_k.ncard ≤ ((Cover.image valOfDigits : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hSk_sub (Finset.finite_toSet _)
      _ = (Cover.image valOfDigits).card := Set.ncard_coe_finset _
      _ ≤ Cover.card := Finset.card_image_le
  exact (by exact_mod_cast hncard : (S_k.ncard : ℝ) ≤ (Cover.card : ℝ)).trans hCover_card

private lemma sum_ten_pow_div_sqrt_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) ≤
      2 * ((10 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by
  induction K with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · norm_num
    · have ih' := ih (by omega)
      have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hs1 : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs2 : (0 : ℝ) < Real.sqrt ((n + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_le : Real.sqrt ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hsq : (Real.sqrt ((n + 2 : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast; linarith
        nlinarith [hs1.le, hs2.le]
      have hstep : 2 * ((10 : ℝ) ^ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
          (10 : ℝ) ^ (n + 2) / Real.sqrt ((n + 2 : ℕ) : ℝ) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hs1 hs2,
          show (10 : ℝ) ^ (n + 2) = 10 * (10 : ℝ) ^ (n + 1) by rw [pow_succ']]
        have hpow : (0 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := by positivity
        nlinarith [hs1.le, hs2.le]
      linarith

/--
Klazar–Luca counting bound (2007, Theorem 1.2): there exists a constant $C > 0$ such that for every
integer $x \ge 2$, the number of base-$10$ Keith integers at most $x$ satisfies
$$\#\{N \le x : N \text{ is a Keith number}\} \le \frac{C x}{\sqrt{\log x}}.$$
-/
theorem klazar_luca_keith_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  refine ⟨700, by norm_num, fun x hx => ?_⟩
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  by_cases hx10 : x < 10
  · have hempty : {N : ℕ | N ≤ x ∧ IsKeithNumber N} = ∅ := by
      ext N
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hK
      have h10 : 10 ≤ N := hK.2.1
      omega
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    positivity
  · push Not at hx10
    set K := (Nat.digits 10 x).length
    have hK2 : 2 ≤ K := by
      have hlt : x < 10 ^ K := Nat.lt_base_pow_length_digits (by omega)
      by_contra hlt2
      push Not at hlt2
      have hK1 : K ≤ 1 := by omega
      have : 10 ^ K ≤ 10 := by
        calc 10 ^ K ≤ 10 ^ 1 := Nat.pow_le_pow_right (by omega) hK1
        _ = 10 := by norm_num
      omega
    have hsub : {N : ℕ | N ≤ x ∧ IsKeithNumber N} ⊆
        ⋃ k ∈ Finset.Icc 2 K, {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N} := by
      intro N ⟨hNx, hK⟩
      have hN10 : 10 ≤ N := hK.2.1
      have hNlen_ge : 2 ≤ (Nat.digits 10 N).length := by
        have hlt : N < 10 ^ (Nat.digits 10 N).length := Nat.lt_base_pow_length_digits (by omega)
        by_contra hlt2
        push Not at hlt2
        have h1 : 10 ^ (Nat.digits 10 N).length ≤ 10 := by
          calc 10 ^ (Nat.digits 10 N).length ≤ 10 ^ 1 :=
                Nat.pow_le_pow_right (by omega) (by omega)
          _ = 10 := by norm_num
        omega
      have hNlen_le : (Nat.digits 10 N).length ≤ K := by
        have hpow1 : 10 ^ (Nat.digits 10 N).length ≤ 10 * N :=
          Nat.base_pow_length_digits_le 10 N (by omega) (by omega)
        have hpow2 : x < 10 ^ K := Nat.lt_base_pow_length_digits (by omega)
        have hlt_pow : 10 ^ (Nat.digits 10 N).length < 10 ^ (K + 1) := by
          rw [pow_succ']
          omega
        have hlt_exp : (Nat.digits 10 N).length < K + 1 :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp hlt_pow
        omega
      exact Set.mem_iUnion₂.mpr ⟨(Nat.digits 10 N).length,
        Finset.mem_Icc.mpr ⟨hNlen_ge, hNlen_le⟩, rfl, hK⟩
    have hfin_k : ∀ k ∈ Finset.Icc 2 K,
        {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}.Finite := by
      intro k _
      refine (Set.finite_lt_nat (10 ^ k)).subset fun N ⟨hNk, _⟩ => ?_
      rw [← hNk]
      exact Nat.lt_base_pow_length_digits (by omega)
    have hncard_union : ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        ∑ k ∈ Finset.Icc 2 K,
          ({N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}.ncard : ℝ) := by
      have hnat : {N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard ≤
          ∑ k ∈ Finset.Icc 2 K,
            {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}.ncard := by
        calc
          {N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard
              ≤ (⋃ k ∈ Finset.Icc 2 K,
                  {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}).ncard :=
                Set.ncard_le_ncard hsub (Set.Finite.biUnion (Finset.finite_toSet _) hfin_k)
          _ ≤ ∑ k ∈ Finset.Icc 2 K,
                  {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}.ncard := by
                classical
                induction (Finset.Icc 2 K) using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.sum_insert ha]
                  have hrew : (⋃ k ∈ insert a s,
                      {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}) =
                      {N : ℕ | (Nat.digits 10 N).length = a ∧ IsKeithNumber N} ∪
                      ⋃ k ∈ s, {N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N} := by
                    ext N; simp
                  rw [hrew]
                  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      exact_mod_cast hnat
    have hsum_sub : ∑ k ∈ Finset.Icc 2 K, ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 K, ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (by omega)) (fun _ _ _ => by positivity)
    have hsum_bound : ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        34 * ((10 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by
      calc
        ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ)
            ≤ ∑ k ∈ Finset.Icc 2 K,
                ({N : ℕ | (Nat.digits 10 N).length = k ∧ IsKeithNumber N}.ncard : ℝ) :=
              hncard_union
        _ ≤ ∑ k ∈ Finset.Icc 2 K, 17 * ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) :=
              Finset.sum_le_sum fun k hk => card_keith_digits_length_le (Finset.mem_Icc.mp hk).1
        _ = 17 * ∑ k ∈ Finset.Icc 2 K, ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
              rw [← Finset.mul_sum]
        _ ≤ 17 * ∑ k ∈ Finset.Icc 1 K, ((10 : ℝ) ^ k / Real.sqrt (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_sub (by norm_num)
        _ ≤ 17 * (2 * ((10 : ℝ) ^ K / Real.sqrt (K : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_ten_pow_div_sqrt_le K (by omega)) (by norm_num)
        _ = 34 * ((10 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by ring
    have h10K_le : (10 : ℝ) ^ K ≤ 10 * (x : ℝ) := by
      exact_mod_cast Nat.base_pow_length_digits_le 10 x (by omega) (by omega)
    have hlogx_le : Real.log (x : ℝ) ≤ 3 * (K : ℝ) := by
      have hx_lt : (x : ℝ) < (10 : ℝ) ^ K := by
        exact_mod_cast Nat.lt_base_pow_length_digits (b := 10) (m := x) (by omega)
      have hlog10 : Real.log 10 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have hexp : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp 3
        rw [← Real.exp_nat_mul] at h3
        norm_num at h3 ⊢
        linarith
      calc
        Real.log (x : ℝ) ≤ Real.log ((10 : ℝ) ^ K) := Real.log_le_log (by positivity) hx_lt.le
        _ = (K : ℝ) * Real.log 10 := Real.log_pow 10 K
        _ ≤ (K : ℝ) * 3 := by gcongr
        _ = 3 * (K : ℝ) := mul_comm _ _
    have hsqrt_le : Real.sqrt (Real.log (x : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
      have h1 : Real.sqrt (Real.log (x : ℝ)) ≤ Real.sqrt (4 * (K : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    have hdiv_le : 1 / Real.sqrt (K : ℝ) ≤ 2 / Real.sqrt (Real.log (x : ℝ)) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hlogx_pos)]
      linarith
    calc
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ)
          ≤ 34 * ((10 : ℝ) ^ K / Real.sqrt (K : ℝ)) := hsum_bound
      _ = 34 * (10 : ℝ) ^ K * (1 / Real.sqrt (K : ℝ)) := by ring
      _ ≤ 34 * (10 * (x : ℝ)) * (2 / Real.sqrt (Real.log (x : ℝ))) := by gcongr
      _ = 680 * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by ring
      _ ≤ 700 * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
            gcongr; norm_num

end MainBound

end KeithNumber

#print axioms KeithNumber.klazar_luca_keith_counting_bound
