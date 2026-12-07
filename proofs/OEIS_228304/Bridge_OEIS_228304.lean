/-
Bridge for `FormalConjectures/OEIS/228304.lean`:
  - `OeisA228304.conjecture_1` (`research solved`, unlinked `sorry`, 0 open PRs)
  - `OeisA228304.conjecture_2` (`research solved`, unlinked `sorry`, 0 open PRs)

Proof architecture (100% pure Mathlib, zero `sorry`):
- By Lucas's theorem (`Choose.choose_modEq_choose_mod_mul_choose_div`), for any odd prime `p`
  and `p ≤ n ≤ 2 * (p - 1)`:
  - `a n ≡ (1 + (-1)^p) * a (n - p) = 0 [ZMOD p]`
  - `c n ≡ (2 + 2 * (-1)^p) * c (n - p) = 0 [ZMOD p]` (using `p ∣ (2 * s).choose s` for `p / 2 < s < p`)
- Thus both `p × p` Hankel matrices `(f (i + j))` become anti-upper-triangular modulo `p`.
  Reversing rows via `Fin.revPerm` (whose sign is `(-1) ^ (p / 2) = (-1) ^ ((p - 1) / 2)`) yields
  a lower-triangular matrix over `ZMod p` with constant diagonal `(f (p - 1) : ZMod p)`, so
  `det ≡ (-1) ^ ((p - 1) / 2) * f (p - 1) ^ p ≡ (-1) ^ ((p - 1) / 2) * f (p - 1) [ZMOD p]`.
- Finally, using `((p - 1).choose k : ZMod p) = (-1)^k`:
  - `a (p - 1) ≡ ∑ k < p, (-1)^k * ((-1)^k)^4 = ∑ k < p, (-1)^k = 1 [ZMOD p]`,
    so `A.det ≡ (-1) ^ ((p - 1) / 2) [ZMOD p]`.
  - In `c (p - 1)`, every term with `k ≠ (p - 1) / 2` vanishes mod `p` (since either `2k ≥ p` or
    `2(p - 1 - k) ≥ p`), leaving `k = (p - 1) / 2`, which evaluates to `(-1) ^ ((p - 1) / 2)` mod `p`,
    so `C.det ≡ (-1) ^ ((p - 1) / 2) * (-1) ^ ((p - 1) / 2) = 1 [ZMOD p]`.
-/

import Mathlib

namespace OeisA228304

open Matrix

/-- Alternating sum of fourth powers of binomial coefficients:
$$a(n) = \sum_{k=0}^n \binom{n}{k}^4 (-1)^k.$$ -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 4

/-- Auxiliary sequence:
$$c(n) = \sum_{k=0}^n (-1)^k \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}.$$ -/
def c (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) *
      ((2 * (n - k)).choose (n - k) : ℤ)

section Helpers

/-- Product of the first `k` disjoint reversal swaps `(j, n - 1 - j)` on `Fin n`. -/
private def revPrefix (n : ℕ) : (k : ℕ) → k ≤ n / 2 → Equiv.Perm (Fin n)
  | 0, _ => 1
  | j + 1, hk =>
    revPrefix n j (by omega) * Equiv.swap ⟨j, by omega⟩ ⟨n - 1 - j, by omega⟩

/-- Sign of the reversal permutation `Fin.revPerm` on `Fin n` is `(-1) ^ (n / 2)`. -/
private lemma sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1 : ℤˣ) ^ (n / 2) := by
  have hprod_sign : ∀ (k : ℕ) (hk : k ≤ n / 2),
      Equiv.Perm.sign (revPrefix n k hk) = (-1 : ℤˣ) ^ k := by
    intro k hk
    induction k with
    | zero => simp [revPrefix]
    | succ j ih =>
      simp only [revPrefix, map_mul, ih (by omega)]
      rw [Equiv.Perm.sign_swap]
      · rw [pow_succ]
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
  have hprod_apply : ∀ (k : ℕ) (hk : k ≤ n / 2) (x : Fin n),
      revPrefix n k hk x = if x.val < k ∨ n - k ≤ x.val then x.rev else x := by
    intro k hk
    induction k with
    | zero =>
      intro x
      change x = if x.val < 0 ∨ n - 0 ≤ x.val then x.rev else x
      simp
    | succ j ih =>
      intro x
      simp only [revPrefix, Equiv.Perm.mul_apply]
      by_cases h1 : x = ⟨j, by omega⟩
      · subst h1
        rw [Equiv.swap_apply_left, ih (by omega)]
        have hnot : ¬ ((⟨n - 1 - j, by omega⟩ : Fin n).val < j ∨
            n - j ≤ (⟨n - 1 - j, by omega⟩ : Fin n).val) := by dsimp only; omega
        have hyes : (⟨j, by omega⟩ : Fin n).val < j + 1 ∨
            n - (j + 1) ≤ (⟨j, by omega⟩ : Fin n).val := Or.inl (by dsimp only; omega)
        simp only [hnot, ↓reduceIte, hyes]
        ext; simp [Fin.val_rev]; omega
      · by_cases h2 : x = ⟨n - 1 - j, by omega⟩
        · subst h2
          rw [Equiv.swap_apply_right, ih (by omega)]
          have hnot : ¬ ((⟨j, by omega⟩ : Fin n).val < j ∨
              n - j ≤ (⟨j, by omega⟩ : Fin n).val) := by dsimp only; omega
          have hyes : (⟨n - 1 - j, by omega⟩ : Fin n).val < j + 1 ∨
              n - (j + 1) ≤ (⟨n - 1 - j, by omega⟩ : Fin n).val := Or.inr (by dsimp only; omega)
          simp only [hnot, ↓reduceIte, hyes]
          ext; simp [Fin.val_rev]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ih (by omega)]
          have hne1 : x.val ≠ j := fun h => h1 (Fin.ext h)
          have hne2 : x.val ≠ n - 1 - j := fun h => h2 (Fin.ext h)
          have hiff : (x.val < j ∨ n - j ≤ x.val) ↔ (x.val < j + 1 ∨ n - (j + 1) ≤ x.val) := by
            omega
          simp only [hiff]
  have heq : (Fin.revPerm : Equiv.Perm (Fin n)) = revPrefix n (n / 2) le_rfl := by
    ext x
    rw [hprod_apply (n / 2) le_rfl x]
    simp only [Fin.revPerm_apply]
    split_ifs with h
    · rfl
    · have hmid : x.val = n / 2 ∧ n % 2 = 1 := by omega
      simp [Fin.val_rev]; omega
  rw [heq, hprod_sign]

/-- Determinant of a lower-triangular matrix on `Fin n` over a commutative ring. -/
private lemma det_lower_triangular {n : ℕ} {R : Type*} [CommRing R] (U : Matrix (Fin n) (Fin n) R)
    (hU : ∀ i j : Fin n, i < j → U i j = 0) :
    U.det = ∏ i : Fin n, U i i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    -- Since `σ ≠ 1`, pick the minimum `i` with `σ i ≠ i`; then `σ⁻¹ i > i` and `σ (σ⁻¹ i) = i < σ⁻¹ i`.
    have hex : ∃ i : Fin n, σ i ≠ i := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => σ i ≠ i)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ : Fin n := S.min' hS
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_ne : σ i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    let j : Fin n := σ⁻¹ i₀
    have hσj : σ j = i₀ := σ.apply_symm_apply i₀
    have hj_ne : σ j ≠ j := by
      intro h
      rw [hσj] at h
      exact hi₀_ne (h ▸ hσj)
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩
    have hle : i₀ ≤ j := Finset.min'_le S j hj_mem
    have hlt : i₀ < j := lt_of_le_of_ne hle (fun h => hi₀_ne (by
      have := congrArg σ h; rw [hσj] at this; exact this))
    have hzero : U (σ j) j = 0 := by
      rw [hσj]
      exact hU i₀ j hlt
    have hprod0 : ∏ i : Fin n, U (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shared Hankel-determinant congruence modulo an odd prime `p`:
if `f n ≡ 0 (mod p)` for all `p ≤ n ≤ 2 * (p - 1)`, then
`det (fun i j => f (i + j)) ≡ (-1) ^ ((p - 1) / 2) * f (p - 1) [ZMOD p]`. -/
private lemma hankel_det_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (f : ℕ → ℤ)
    (hf : ∀ n, p ≤ n → n ≤ 2 * (p - 1) → (f n : ZMod p) = 0) :
    let M : Matrix (Fin p) (Fin p) ℤ := fun i j => f (i.val + j.val)
    (M.det : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) * (f (p - 1) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro M
  let Mbar : Matrix (Fin p) (Fin p) (ZMod p) := M.map (Int.castRingHom (ZMod p))
  have hdet_map : (M.det : ZMod p) = Mbar.det :=
    RingHom.map_det (Int.castRingHom (ZMod p)) M
  let U : Matrix (Fin p) (Fin p) (ZMod p) := Mbar.submatrix Fin.revPerm id
  have hU_lower : ∀ i j : Fin p, i < j → U i j = 0 := by
    intro i j hij
    change ((f (i.rev.val + j.val) : ℤ) : ZMod p) = 0
    apply hf
    · rw [Fin.val_rev]; omega
    · rw [Fin.val_rev]; omega
  have hU_diag : ∀ i : Fin p, U i i = (f (p - 1) : ZMod p) := by
    intro i
    change ((f (i.rev.val + i.val) : ℤ) : ZMod p) = (f (p - 1) : ZMod p)
    rw [Fin.val_rev, show p - (i.val + 1) + i.val = p - 1 by omega]
  have hU_det : U.det = (f (p - 1) : ZMod p) := by
    rw [det_lower_triangular U hU_lower]
    simp_rw [hU_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ZMod.pow_card (f (p - 1) : ZMod p)
  have hU_perm : U.det = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin p)) : ℤ) : ZMod p) * Mbar.det := by
    dsimp only [U]
    rw [Matrix.det_permute]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin p)) : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) := by
    rw [sign_revPerm p, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hdiv : p / 2 = (p - 1) / 2 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · omega
    rw [hdiv]
    push_cast
    rfl
  rw [hU_det, hsign] at hU_perm
  have hmul := congrArg (fun x : ZMod p => (-1 : ZMod p) ^ ((p - 1) / 2) * x) hU_perm
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
  rw [hdet_map, ← hmul]

/-- For prime `p` and `k < p`, `((p - 1).choose k : ZMod p) = (-1)^k`. -/
private lemma choose_pred_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      simpa [h1] using (Nat.choose_succ_succ (p - 1) k).symm
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have hzero : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : (((p - 1).choose k : ℕ) : ZMod p) + (((p - 1).choose (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hadd, hzero]
    rw [ih (by omega)] at hcast
    rw [pow_succ]
    linear_combination hcast

/-- Lucas's theorem in `ZMod p` for `p ≤ n < 2 * p`:
`(n.choose k : ZMod p) = if k < p then ((n - p).choose k : ZMod p) else ((n - p).choose (k - p) : ZMod p)`. -/
private lemma choose_mod_p_of_ge_p (p : ℕ) [Fact p.Prime] {n k : ℕ}
    (hn1 : p ≤ n) (hn2 : n < 2 * p) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ZMod p) =
      if k < p then (((n - p).choose k : ℕ) : ZMod p)
      else (((n - p).choose (k - p) : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (n := n) (k := k) (p := p)
  rw [← ZMod.intCast_eq_intCast_iff] at hluc
  push_cast at hluc
  have hn_mod : n % p = n - p := by
    rw [Nat.mod_eq_sub_mod hn1, Nat.mod_eq_of_lt (by omega)]
  have hn_div : n / p = 1 := by
    rw [Nat.div_eq_sub_div hp.pos hn1, Nat.div_eq_of_lt (by omega)]
  split_ifs with hkp
  · have hk_mod : k % p = k := Nat.mod_eq_of_lt hkp
    have hk_div : k / p = 0 := Nat.div_eq_of_lt hkp
    rw [hn_mod, hn_div, hk_mod, hk_div, Nat.choose_zero_right, Nat.cast_one, mul_one] at hluc
    exact hluc
  · have hk_mod : k % p = k - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hk_div : k / p = 1 := by
      rw [Nat.div_eq_sub_div hp.pos (by omega), Nat.div_eq_of_lt (by omega)]
    rw [hn_mod, hn_div, hk_mod, hk_div, Nat.choose_self, Nat.cast_one, mul_one] at hluc
    exact hluc

/-- For prime `p` and `s < p`, if `p ≤ 2 * s` then `((2 * s).choose s : ZMod p) = 0`. -/
private lemma central_binom_zero_mod_p (p : ℕ) [Fact p.Prime] {s : ℕ}
    (hs1 : p ≤ 2 * s) (hs2 : s < p) :
    (((2 * s).choose s : ℕ) : ZMod p) = 0 := by
  have hluc := choose_mod_p_of_ge_p p (n := 2 * s) (k := s) hs1 (by omega) (by omega)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hs2)] at hluc
  rw [hluc, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- For prime `p` and `s < p`, `((2 * (p + s)).choose (p + s) : ZMod p) = 2 * ((2 * s).choose s : ZMod p)`. -/
private lemma central_binom_shift_p (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s < p) :
    (((2 * (p + s)).choose (p + s) : ℕ) : ZMod p) = 2 * (((2 * s).choose s : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (n := 2 * (p + s)) (k := p + s) (p := p)
  rw [← ZMod.intCast_eq_intCast_iff] at hluc
  push_cast at hluc
  have hk_mod : (p + s) % p = s := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs]
  have hk_div : (p + s) / p = 1 := by
    rw [Nat.div_eq_sub_div hp.pos (by omega), show p + s - p = s by omega, Nat.div_eq_of_lt hs]
  by_cases h2s : 2 * s < p
  · have hn_mod : (2 * (p + s)) % p = 2 * s := by
      rw [show 2 * (p + s) = 2 * p + 2 * s by ring, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt h2s]
    have hn_div : (2 * (p + s)) / p = 2 := by
      rw [show 2 * (p + s) = p * 2 + 2 * s by ring, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt h2s, add_zero]
    rw [hn_mod, hn_div, hk_mod, hk_div] at hluc
    rw [hluc]
    norm_num
    ring
  · have hn_mod : (2 * (p + s)) % p = 2 * s - p := by
      rw [show 2 * (p + s) = 3 * p + (2 * s - p) by omega, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hn_div : (2 * (p + s)) / p = 3 := by
      rw [show 2 * (p + s) = p * 3 + (2 * s - p) by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    rw [hn_mod, hn_div, hk_mod, hk_div] at hluc
    rw [Nat.choose_eq_zero_of_lt (show 2 * s - p < s by omega), Nat.cast_zero, zero_mul] at hluc
    rw [hluc, central_binom_zero_mod_p p (by omega) hs, mul_zero]

private lemma sum_neg_one_pow_odd {R : Type*} [CommRing R] (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (-1 : R) ^ k = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : R) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have h2 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
    rw [h1, h2]; ring

/-- For odd prime `p` and `p ≤ n ≤ 2 * (p - 1)`, `(a n : ZMod p) = 0`. -/
private lemma a_eq_zero_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hn1 : p ≤ n) (hn2 : n ≤ 2 * (p - 1)) :
    (a n : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set r := n - p
  have hr : r < p := by omega
  dsimp only [a]
  push_cast
  -- Split `Finset.range (n + 1)` into `k < p` (`range p`) and `p ≤ k ≤ p + r` (`Ico p (p + r + 1)`).
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : p ≤ n + 1)]
  -- On `k < p`: terms with `r < k` have `r.choose k = 0`.
  have hleft : ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) ^ 4 =
      ∑ s ∈ Finset.range (r + 1), (-1 : ZMod p) ^ s * ((r.choose s : ℕ) : ZMod p) ^ 4 := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ p)]
    have htail : ∑ k ∈ Finset.Ico (r + 1) p, (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) ^ 4 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [choose_mod_p_of_ge_p p hn1 (by omega) (by omega), ite_eq_left_of_eq_true _ _ (eq_true hk.2),
        show n - p = r from rfl, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [choose_mod_p_of_ge_p p hn1 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  -- On `Ico p (n + 1)`: reindex `k = p + s` for `s ∈ range (r + 1)`.
  have hright : ∑ k ∈ Finset.Ico p (n + 1), (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) ^ 4 =
      -∑ s ∈ Finset.range (r + 1), (-1 : ZMod p) ^ s * ((r.choose s : ℕ) : ZMod p) ^ 4 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => k - p) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨p + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [choose_mod_p_of_ge_p p hn1 (by omega) (by omega),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hpow : (-1 : ZMod p) ^ k = -((-1 : ZMod p) ^ (k - p)) := by
        conv_lhs => rw [show k = p + (k - p) by omega]
        rw [pow_add, hp_odd.neg_one_pow]; ring
      rw [hpow]; ring
  rw [hleft, hright, add_neg_cancel]

/-- For odd prime `p`, `(a (p - 1) : ZMod p) = 1`. -/
private lemma a_pred_prime_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (a (p - 1) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  dsimp only [a]
  push_cast
  rw [show p - 1 + 1 = p by omega]
  have hterm : ∀ k ∈ Finset.range p,
      (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) ^ 4 = (-1 : ZMod p) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [choose_pred_prime p hk, ← pow_mul, mul_comm k 4, pow_mul]
    have h4 : (-1 : ZMod p) ^ 4 = 1 := by norm_num
    rw [h4, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm]
  obtain ⟨m, hm⟩ := hp_odd
  rw [congrArg Finset.range hm]
  exact sum_neg_one_pow_odd m

/-- For odd prime `p` and `p ≤ n ≤ 2 * (p - 1)`, `(c n : ZMod p) = 0`. -/
private lemma c_eq_zero_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hn1 : p ≤ n) (hn2 : n ≤ 2 * (p - 1)) :
    (c n : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set r := n - p
  have hr : r < p := by omega
  dsimp only [c]
  push_cast
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : p ≤ n + 1)]
  let term : ℕ → ZMod p := fun s =>
    (-1 : ZMod p) ^ s * ((r.choose s : ℕ) : ZMod p) ^ 2 *
      (((2 * s).choose s : ℕ) : ZMod p) * (((2 * (r - s)).choose (r - s) : ℕ) : ZMod p)
  have hleft : ∑ k ∈ Finset.range p,
      (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) * (((2 * (n - k)).choose (n - k) : ℕ) : ZMod p) =
      2 * ∑ s ∈ Finset.range (r + 1), term s := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ p)]
    have htail : ∑ k ∈ Finset.Ico (r + 1) p,
        (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) ^ 2 *
          (((2 * k).choose k : ℕ) : ZMod p) * (((2 * (n - k)).choose (n - k) : ℕ) : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [choose_mod_p_of_ge_p p hn1 (by omega) (by omega), ite_eq_left_of_eq_true _ _ (eq_true hk.2),
        show n - p = r from rfl, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [htail, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [choose_mod_p_of_ge_p p hn1 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      show n - s = p + (r - s) by omega,
      central_binom_shift_p p (by omega : r - s < p)]
    dsimp only [term]
    ring
  have hright : ∑ k ∈ Finset.Ico p (n + 1),
      (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) * (((2 * (n - k)).choose (n - k) : ℕ) : ZMod p) =
      -(2 * ∑ s ∈ Finset.range (r + 1), term s) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => k - p) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨p + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [choose_mod_p_of_ge_p p hn1 (by omega) (by omega),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hkp : k = p + (k - p) := by omega
      have hnk : n - k = r - (k - p) := by omega
      have hpow : (-1 : ZMod p) ^ k = -((-1 : ZMod p) ^ (k - p)) := by
        conv_lhs => rw [hkp]
        rw [pow_add, hp_odd.neg_one_pow]; ring
      have hcb : (((2 * k).choose k : ℕ) : ZMod p) =
          2 * (((2 * (k - p)).choose (k - p) : ℕ) : ZMod p) := by
        conv_lhs => rw [hkp]
        exact central_binom_shift_p p (by omega : k - p < p)
      rw [hpow, hnk, hcb]
      dsimp only [term]
      ring
  rw [hleft, hright, add_neg_cancel]

/-- For odd prime `p`, `(c (p - 1) : ZMod p) = (-1) ^ ((p - 1) / 2)`. -/
private lemma c_pred_prime_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (c (p - 1) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hp_odd; omega
  dsimp only [c]
  push_cast
  rw [show p - 1 + 1 = p by omega]
  rw [Finset.sum_eq_single m]
  · have hm_lt : m < p := by omega
    rw [show p - 1 - m = m by omega, h2m, choose_pred_prime p hm_lt]
    rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    by_cases hgt : m < k
    · rw [central_binom_zero_mod_p p (by omega) hk]
      ring
    · have hlt : k < m := by omega
      rw [central_binom_zero_mod_p p (s := p - 1 - k) (by omega) (by omega)]
      ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end Helpers

/-- Verbatim statement of `OeisA228304.conjecture_1` from `FormalConjectures/OEIS/228304.lean`. -/
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
    A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro A
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := hankel_det_mod_p p hp hodd a (fun _ hn1 hn2 => a_eq_zero_mod_p p hp hodd hn1 hn2)
  rw [a_pred_prime_mod_p p hp hodd, mul_one] at h
  simpa using h

/-- Verbatim statement of `OeisA228304.conjecture_2` from `FormalConjectures/OEIS/228304.lean`. -/
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
    C.det ≡ 1 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro C
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := hankel_det_mod_p p hp hodd c (fun _ hn1 hn2 => c_eq_zero_mod_p p hp hodd hn1 hn2)
  rw [c_pred_prime_mod_p p hp hodd, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow] at h
  simpa using h

end OeisA228304

#print axioms OeisA228304.conjecture_1
#print axioms OeisA228304.conjecture_2
