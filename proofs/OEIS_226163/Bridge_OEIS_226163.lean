/-
Bridge for `FormalConjectures/OEIS/226163.lean`:
  `OeisA226163.conjecture` (`research solved`, unlinked `sorry`, 0 open PRs).

Proof architecture (100% pure Mathlib, zero `sorry`):
- For `n ≥ 2`, `p := Nat.nth Nat.Prime (n - 1)` is an odd prime, `m := (p - 1) / 2`, `C := (m! : ℤ)`.
- By Wilson's theorem, `(C : ZMod p)^2 = (-1)^(m + 1)`.
- Case `p % 4 = 3` (`m` odd, `(C : ZMod p) = ±1`):
  Reorder the columns so `C * (π j + 1) ≡ ε j * (j + 1)^2 (mod p)` with `ε j ∈ {±1}` and
  `∏ j, ε j = (χ C)^(m + 1) = 1`. Writing `P i j = χ(q i - q j)`, `N i j = χ(q i + q j)` over `ℚ`,
  `X := P + N` satisfies `Xᵀ = N - P`, `P * N = N * P`, `Xᵀ * X = p • I - 2 • J` (invertible!),
  and `2 • A = X * (1 - O)` where `O := X⁻¹ * Xᵀ * diag(ε)` is orthogonal with `det O = 1`.
  Since `m` is odd, `det (1 - O) = - det (1 - O) = 0`, hence `det (legendreMatrix p) = 0`.
- Case `p % 4 = 1` (`m` even, `(C : ZMod p)^2 = -1`):
  Reduce `legendreMatrix p` modulo `p` via Euler's criterion `χ(a) ≡ a^m (mod p)`. Expanding
  `(x i + z j)^m` with `x i = (i + 1)^2` (`x i ^ m = 1`) and `z j = -C * (j + 1)` yields
  `M̄ = vandermonde x * diag(m.choose k) * W`, with `det W = ± (1 - ∏ j, z j) * det (vandermonde z)`.
  Here `∏ j, z j = (-1)^(m/2) * C ≠ 1` (else `C^2 = 1`, contradicting `C^2 = -1` mod odd `p`),
  so `det M̄ ≠ 0` in `ZMod p`, hence `det (legendreMatrix p) ≠ 0` in `ℤ`.
-/

import Mathlib

namespace OeisA226163

open Matrix
open scoped Nat

/-- The $(p-1)/2$-by-$(p-1)/2$ matrix with $(i,j)$-entry being the Jacobi symbol
$\left(\frac{i^2 - \left(\frac{p-1}{2}\right)! j}{p}\right)$ for $1 \le i, j \le (p-1)/2$. -/
def legendreMatrix (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  let m : ℕ := (p - 1) / 2
  let C : ℤ := m.factorial
  fun i j =>
    let i' : ℤ := i.val + 1
    let j' : ℤ := j.val + 1
    jacobiSym (i' * i' - C * j') p

/-- Determinant of `legendreMatrix` for the $n$-th prime $p_n$. -/
noncomputable def a (n : ℕ) : ℤ :=
  (legendreMatrix (Nat.nth Nat.Prime (n - 1))).det

section Helpers

/-- For `n ≥ 2`, the `n`-th prime (`Nat.nth Nat.Prime (n - 1)`) is an odd prime. -/
private lemma nth_prime_odd {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n - 1)).Prime ∧ Nat.nth Nat.Prime (n - 1) ≠ 2 := by
  have hinf : Set.Infinite {p : ℕ | p.Prime} := Nat.infinite_setOfPred_prime
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.nth_mem_of_infinite hinf (n - 1)
  have hgt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
    Nat.nth_strictMono hinf (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hgt
  exact ⟨hp, by omega⟩

/-- Wilson's theorem half-factorial identity: for an odd prime `p` and `m = (p - 1) / 2`,
`(m! : ZMod p) ^ 2 = (-1) ^ (m + 1)`. -/
private lemma half_factorial_sq_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((((p - 1) / 2)! : ℕ) : ZMod p) ^ 2 = (-1 : ZMod p) ^ ((p - 1) / 2 + 1) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    omega
  have hw : ((p - 1)! : ZMod p) = -1 := ZMod.wilsons_lemma p
  -- Express `(2 * m)! = (∏ k ∈ range m, (k + 1)) * (∏ k ∈ range m, (p - (k + 1)))`.
  have hfac_split : (2 * m)! = (∏ k ∈ Finset.range m, (k + 1)) *
      (∏ k ∈ Finset.range m, (2 * m - k)) := by
    have h2 : ∏ k ∈ Finset.range m, (2 * m - k) = ∏ j ∈ Finset.Ico m (2 * m), (j + 1) := by
      refine Finset.prod_bij (fun k _ => 2 * m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨2 * m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        omega
    rw [h2, Finset.prod_range_mul_prod_Ico (fun k => k + 1) (by omega : m ≤ 2 * m),
      Finset.prod_range_add_one_eq_factorial]
  have hprod_neg : (∏ k ∈ Finset.range m, ((2 * m - k : ℕ) : ZMod p)) =
      (-1 : ZMod p) ^ m * (m ! : ZMod p) := by
    have hterm : ∀ k ∈ Finset.range m, ((2 * m - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hle : k + 1 ≤ p := by omega
      have heq : 2 * m - k = p - (k + 1) := by omega
      rw [heq, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    rw [Finset.prod_congr rfl hterm, Finset.prod_neg, Finset.card_range,
      ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprod_pos : (∏ k ∈ Finset.range m, ((k + 1 : ℕ) : ZMod p)) = (m ! : ZMod p) := by
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hcast : ((p - 1)! : ZMod p) = (-1 : ZMod p) ^ m * (m ! : ZMod p) ^ 2 := by
    rw [← h2m, hfac_split, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, hprod_pos, hprod_neg]
    ring
  rw [hcast] at hw
  have hmul := congrArg (fun x : ZMod p => (-1 : ZMod p) ^ m * x) hw
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
  rw [hmul, pow_succ]

/-- For a prime `p`, `jacobiSym a p = quadraticChar (ZMod p) (a : ZMod p)`. -/
private lemma jacobiSym_eq_quadraticChar (p : ℕ) [Fact p.Prime] (a : ℤ) :
    jacobiSym a p = quadraticChar (ZMod p) (a : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rfl

/-- Character orthogonality over `ZMod p` for odd prime `p`:
`∑ x : ZMod p, χ(a + x) * χ(b + x) = if a = b then p - 1 else -1`. -/
private lemma quadraticChar_shift_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) (a + x) : ℤ) * (quadraticChar (ZMod p) (b + x) : ℤ) =
      if a = b then (p : ℤ) - 1 else -1 := by
  have hp : p.Prime := Fact.out
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  -- Shift `x ↦ x - a`
  have hshift : ∑ x : ZMod p,
      (quadraticChar (ZMod p) (a + x) : ℤ) * (quadraticChar (ZMod p) (b + x) : ℤ) =
      ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℤ) * (quadraticChar (ZMod p) (y + (b - a)) : ℤ) := by
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => ?_
    change (quadraticChar (ZMod p) (a + x) : ℤ) * (quadraticChar (ZMod p) (b + x) : ℤ) =
      (quadraticChar (ZMod p) (a + x) : ℤ) * (quadraticChar (ZMod p) ((a + x) + (b - a)) : ℤ)
    congr 2
    ring
  rw [hshift]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, add_zero, ↓reduceIte]
    have hterm : ∀ y : ZMod p,
        (quadraticChar (ZMod p) y : ℤ) * (quadraticChar (ZMod p) y : ℤ) =
        if y = 0 then 0 else 1 := by
      intro y
      split_ifs with hy
      · subst hy; simp
      · rcases quadraticChar_dichotomy hy with h | h <;> simp [h]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun y : ZMod p => ¬ y = 0).card = p - 1 := by
      have h1 : (Finset.univ.filter fun y : ZMod p => ¬ y = 0) = Finset.univ.erase 0 := by
        ext y; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hcard]
    have hp1 : 1 ≤ p := hp.one_le
    omega
  · simp only [hab, ↓reduceIte]
    set d : ZMod p := b - a
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hsplit := Fintype.sum_eq_add_sum_compl (0 : ZMod p)
      (fun y : ZMod p => (quadraticChar (ZMod p) y : ℤ) * (quadraticChar (ZMod p) (y + d) : ℤ))
    rw [hsplit, quadraticChar_zero, zero_mul, zero_add]
    -- For `y ≠ 0`, `χ(y) * χ(y + d) = χ(1 + d * y⁻¹)`.
    have hbij : ∑ y ∈ ({0}ᶜ : Finset (ZMod p)),
        (quadraticChar (ZMod p) y : ℤ) * (quadraticChar (ZMod p) (y + d) : ℤ) =
        ∑ u ∈ ({1}ᶜ : Finset (ZMod p)), (quadraticChar (ZMod p) u : ℤ) := by
      refine Finset.sum_bij (fun y _ => 1 + d * y⁻¹) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_compl, Finset.mem_singleton] at hy ⊢
        intro h1
        have : d * y⁻¹ = 0 := by linear_combination h1
        rcases mul_eq_zero.mp this with h | h
        · exact hd h
        · exact hy (inv_eq_zero.mp h)
      · intro y₁ hy₁ y₂ hy₂ h
        simp only [Finset.mem_compl, Finset.mem_singleton] at hy₁ hy₂
        have h1 : d * y₁⁻¹ = d * y₂⁻¹ := add_left_cancel h
        exact inv_injective (mul_left_cancel₀ hd h1)
      · intro u hu
        simp only [Finset.mem_compl, Finset.mem_singleton] at hu
        have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
        refine ⟨d * (u - 1)⁻¹, ?_, ?_⟩
        · simp only [Finset.mem_compl, Finset.mem_singleton]
          exact mul_ne_zero hd (inv_ne_zero hu1)
        · field_simp [hd, hu1]; ring
      · intro y hy
        simp only [Finset.mem_compl, Finset.mem_singleton] at hy
        rw [← map_mul (quadraticChar (ZMod p))]
        have heq : y * (y + d) = y ^ 2 * (1 + d * y⁻¹) := by field_simp [hy]
        rw [heq, map_mul (quadraticChar (ZMod p)), quadraticChar_sq_one' hy, one_mul]
    rw [hbij]
    have hsum0 : ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℤ) = 0 :=
      quadraticChar_sum_zero hrc
    have h1 := Fintype.sum_eq_add_sum_compl (1 : ZMod p) (fun u : ZMod p => (quadraticChar (ZMod p) u : ℤ))
    rw [hsum0, map_one] at h1
    linarith

/-- Helper: cyclic shift `i ↦ (i + 1) % m` on `Fin m` (`m ≥ 1`) has sign `(-1)^(m - 1)`. -/
private def cycShift (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = m := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    ext
    dsimp only
    by_cases h : i.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (a := m - 1) (by omega),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private lemma cycShift_sign (m : ℕ) (hm : 0 < m) :
    Equiv.Perm.sign (cycShift m hm) = (-1 : ℤˣ) ^ (m - 1) := by
  -- Prove by induction on `m ≥ 1`, factoring out `swap 0 (m - 1)`? Even cleaner:
  -- `cycShift m hm = Fin.cycleRange (Fin.last (m - 1))`? No, compute directly via `IsCycle`!
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · have h1 : cycShift 1 hm = 1 := by ext i; fin_cases i; rfl
    rw [h1, map_one]; rfl
  · have hcyc : (cycShift m hm).IsCycle := by
      refine ⟨⟨0, hm⟩, ?_, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp only [cycShift, Equiv.coe_fn_mk] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · intro x _
        have hpow : ∀ k : ℕ, ((cycShift m hm ^ k) ⟨0, hm⟩).val = k % m := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            change (((cycShift m hm ^ k) ⟨0, hm⟩).val + 1) % m = (k + 1) % m
            rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact ⟨(x.val : ℤ), by
          rw [zpow_natCast]
          exact Fin.ext ((hpow x.val).trans (Nat.mod_eq_of_lt x.isLt))⟩
    have hsupp : (cycShift m hm).support = Finset.univ := by
      ext i
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro h
      have hv := congrArg Fin.val h
      dsimp only [cycShift, Equiv.coe_fn_mk] at hv
      by_cases hi : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_fin]
    have hne : m - 1 + 1 = m := by omega
    rw [show -((-1 : ℤˣ) ^ m) = (-1 : ℤˣ) ^ (m - 1) from by
      conv_lhs => rw [← hne, pow_succ]
      simp]

/-- Direction 1: If `p` is prime and `p % 4 = 3`, then `(legendreMatrix p).det = 0`. -/
private lemma det_eq_zero_of_mod_four_eq_three (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    (legendreMatrix p).det = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have hm_odd : Odd m := ⟨p / 4, by omega⟩
  have h2m : 2 * m = p - 1 := by omega
  have hχ_neg_one : quadraticChar (ZMod p) (-1 : ZMod p) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact hp2), ZMod.card]
    rw [show (p : ZMod 4) = 3 from by rw [← ZMod.natCast_mod p 4, hp3]; rfl]
    decide
  have hχ_neg : ∀ u : ZMod p, quadraticChar (ZMod p) (-u) = -quadraticChar (ZMod p) u := fun u => by
    rw [neg_eq_neg_one_mul, map_mul, hχ_neg_one]; ring
  -- `c := (m! : ZMod p)` satisfies `c ^ 2 = 1`, hence `c = 1 ∨ c = -1`.
  set c : ZMod p := (m ! : ZMod p)
  have hc_sq : c ^ 2 = 1 := by
    have h := half_factorial_sq_zmod p hp2
    change c ^ 2 = (-1 : ZMod p) ^ (m + 1) at h
    have heven : Even (m + 1) := hm_odd.add_one
    rw [h, heven.neg_one_pow]
  have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
  have hc_ne : c ≠ 0 := by rcases hc_cases with h | h <;> simp [h]
  -- Define `q i = (i + 1)^2` and `s j = c * (j + 1)` in `ZMod p`.
  let q : Fin m → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p) ^ 2
  let s : Fin m → ZMod p := fun j => c * ((j.val + 1 : ℕ) : ZMod p)
  have hnat_ne : ∀ i : Fin m, ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun i => by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hq_ne : ∀ i : Fin m, q i ≠ 0 := fun i => pow_ne_zero 2 (hnat_ne i)
  have hq_inj : Function.Injective q := by
    intro i j h
    have hsq : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) ∨
        ((i.val + 1 : ℕ) : ZMod p) = -((j.val + 1 : ℕ) : ZMod p) := sq_eq_sq_iff_eq_or_eq_neg.mp h
    rcases hsq with h1 | h1
    · have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · exfalso
      have hadd : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
        push_cast at h1 ⊢; linear_combination h1
      rw [ZMod.natCast_eq_zero_iff] at hadd
      have := Nat.le_of_dvd (by omega) hadd
      omega
  have hq_char : ∀ i : Fin m, quadraticChar (ZMod p) (q i) = 1 := fun i =>
    quadraticChar_sq_one' (hnat_ne i)
  -- Every nonzero element of `ZMod p` is either `q i` or `-q i` (exclusively).
  have hq_neg_disj : ∀ i j : Fin m, q i ≠ -q j := by
    intro i j h
    have h1 := congrArg (quadraticChar (ZMod p)) h
    rw [hχ_neg, hq_char, hq_char] at h1
    omega
  have hq_cover : ∀ x : ZMod p, x ≠ 0 → (∃ i : Fin m, x = q i) ∨ (∃ i : Fin m, x = -q i) := by
    intro x hx
    rcases quadraticChar_dichotomy hx with h1 | h1
    · left
      rw [quadraticChar_one_iff_isSquare hx] at h1
      obtain ⟨r, hr⟩ := h1
      have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hx hr
      have hrv_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hr0 (by
        have := ZMod.natCast_zmod_val r; rw [h0] at this; simpa using this.symm))
      have hrv_lt : r.val < p := r.val_lt
      by_cases hle : r.val ≤ m
      · refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
        dsimp only [q]
        rw [show r.val - 1 + 1 = r.val by omega, ZMod.natCast_zmod_val, sq, ← hr]
      · refine ⟨⟨p - r.val - 1, by omega⟩, ?_⟩
        dsimp only [q]
        rw [show p - r.val - 1 + 1 = p - r.val by omega, Nat.cast_sub hrv_lt.le,
          ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_sq, sq, ← hr]
    · right
      have hneg : quadraticChar (ZMod p) (-x) = 1 := by
        rw [hχ_neg, h1]; norm_num
      rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)] at hneg
      obtain ⟨r, hr⟩ := hneg
      have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hx hr
      have hrv_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hr0 (by
        have := ZMod.natCast_zmod_val r; rw [h0] at this; simpa using this.symm))
      have hrv_lt : r.val < p := r.val_lt
      by_cases hle : r.val ≤ m
      · refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
        dsimp only [q]
        rw [show r.val - 1 + 1 = r.val by omega, ZMod.natCast_zmod_val, sq, ← hr, neg_neg]
      · refine ⟨⟨p - r.val - 1, by omega⟩, ?_⟩
        dsimp only [q]
        rw [show p - r.val - 1 + 1 = p - r.val by omega, Nat.cast_sub hrv_lt.le,
          ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_sq, sq, ← hr, neg_neg]
  -- Similarly, every nonzero element of `ZMod p` is either `s j` or `-s j` (exclusively).
  have hs_inj : Function.Injective s := by
    intro i j h
    have h1 := mul_left_cancel₀ hc_ne h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  have hs_neg_disj : ∀ i j : Fin m, s i ≠ -s j := by
    intro i j h
    have h1 : ((i.val + 1 : ℕ) : ZMod p) = -((j.val + 1 : ℕ) : ZMod p) :=
      mul_left_cancel₀ hc_ne (by dsimp only [s] at h; rw [← mul_neg] at h; exact h)
    have hadd : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
      push_cast at h1 ⊢; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff] at hadd
    have := Nat.le_of_dvd (by omega) hadd
    omega
  have hs_cover : ∀ x : ZMod p, x ≠ 0 → (∃ j : Fin m, x = s j) ∨ (∃ j : Fin m, x = -s j) := by
    intro x hx
    have hcx : (c⁻¹ * x) ≠ 0 := mul_ne_zero (inv_ne_zero hc_ne) hx
    have hv_pos : 0 < (c⁻¹ * x).val := Nat.pos_of_ne_zero (fun h0 => hcx (by
      have := ZMod.natCast_zmod_val (c⁻¹ * x); rw [h0] at this; simpa using this.symm))
    have hv_lt : (c⁻¹ * x).val < p := (c⁻¹ * x).val_lt
    by_cases hle : (c⁻¹ * x).val ≤ m
    · left
      refine ⟨⟨(c⁻¹ * x).val - 1, by omega⟩, ?_⟩
      dsimp only [s]
      rw [show (c⁻¹ * x).val - 1 + 1 = (c⁻¹ * x).val by omega, ZMod.natCast_zmod_val,
        ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    · right
      refine ⟨⟨p - (c⁻¹ * x).val - 1, by omega⟩, ?_⟩
      dsimp only [s]
      rw [show p - (c⁻¹ * x).val - 1 + 1 = p - (c⁻¹ * x).val by omega, Nat.cast_sub hv_lt.le,
        ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, mul_neg, neg_neg,
        ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  -- Construct `π : Equiv.Perm (Fin m)` and `ε : Fin m → ℤ` with `ε j ∈ {±1}` and `s (π j) = ε j * q j`.
  have hex_pair : ∀ j : Fin m, ∃ k : Fin m, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ s k = (e : ZMod p) * q j := by
    intro j
    rcases hs_cover (q j) (hq_ne j) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, 1, Or.inl rfl, by rw [← hk]; simp⟩
    · exact ⟨k, -1, Or.inr rfl, by rw [hk]; simp⟩
  choose π_fun ε hε_pm hπ_eq using hex_pair
  have hπ_inj : Function.Injective π_fun := by
    intro j₁ j₂ h
    have h1 := hπ_eq j₁
    have h2 := hπ_eq j₂
    rw [h] at h1
    have hqeq : (ε j₁ : ZMod p) * q j₁ = (ε j₂ : ZMod p) * q j₂ := h1.symm.trans h2
    rcases hε_pm j₁ with e1 | e1 <;> rcases hε_pm j₂ with e2 | e2 <;> simp only [e1, e2, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul] at hqeq
    · exact hq_inj hqeq
    · exact absurd hqeq (hq_neg_disj j₁ j₂)
    · exact absurd (neg_eq_iff_eq_neg.mp hqeq) (hq_neg_disj j₁ j₂)
    · exact hq_inj (neg_inj.mp hqeq)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
  -- Product of signs `∏ j, ε j = 1`!
  have hε_char : ∀ j : Fin m, ε j = quadraticChar (ZMod p) (s (π j)) := by
    intro j
    change ε j = quadraticChar (ZMod p) (s (π_fun j))
    rw [hπ_eq j, map_mul (quadraticChar (ZMod p)), hq_char j, mul_one]
    rcases hε_pm j with h | h <;> rw [h]
    · simp
    · simpa using hχ_neg_one.symm
  have hprod_ε : ∏ j : Fin m, ε j = 1 := by
    simp_rw [hε_char]
    rw [Fintype.prod_equiv π _ (fun k : Fin m => quadraticChar (ZMod p) (s k)) (fun _ => rfl)]
    dsimp only [s]
    simp_rw [map_mul (quadraticChar (ZMod p)), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hprod_nat : ∏ k : Fin m, quadraticChar (ZMod p) ((k.val + 1 : ℕ) : ZMod p) =
        quadraticChar (ZMod p) c := by
      rw [← map_prod (quadraticChar (ZMod p))]
      congr 1
      rw [← Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k => k + 1),
        Finset.prod_range_add_one_eq_factorial]
    rw [hprod_nat, ← pow_succ]
    have hcsq : quadraticChar (ZMod p) c ^ 2 = 1 := quadraticChar_sq_one hc_ne
    obtain ⟨t, ht⟩ := hm_odd.add_one
    rw [ht, ← two_mul, pow_mul, hcsq, one_pow]
  -- Define `P, N, A : Matrix (Fin m) (Fin m) ℚ`.
  let P : Matrix (Fin m) (Fin m) ℚ := fun i j => (quadraticChar (ZMod p) (q i - q j) : ℚ)
  let N : Matrix (Fin m) (Fin m) ℚ := fun i j => (quadraticChar (ZMod p) (q i + q j) : ℚ)
  let A : Matrix (Fin m) (Fin m) ℚ := fun i j =>
    (quadraticChar (ZMod p) (q i - (ε j : ZMod p) * q j) : ℚ)
  have hP_skew : P.transpose = -P := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp only [P]
    rw [show q j - q i = -(q i - q j) by ring, hχ_neg]
    push_cast; ring
  have hN_sym : N.transpose = N := by
    ext i j
    rw [Matrix.transpose_apply]
    dsimp only [N]
    rw [add_comm]
  -- Group-circulant commutativity `P * N = N * P`.
  have hPN : P * N = N * P := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [P, N]
    -- For fixed `i, j`, `q k ↦ q i * q j * (q k)⁻¹` is a square, hence defines a bijection on `Fin m`!
    have hex_k : ∀ k : Fin m, ∃ k' : Fin m, q k' = q i * q j * (q k)⁻¹ := by
      intro k
      have hne : q i * q j * (q k)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hq_ne i) (hq_ne j)) (inv_ne_zero (hq_ne k))
      have hinv_ch : quadraticChar (ZMod p) (q k)⁻¹ = 1 := by
        have h := map_mul (quadraticChar (ZMod p)) (q k) (q k)⁻¹
        rw [mul_inv_cancel₀ (hq_ne k), map_one, hq_char, one_mul] at h
        exact h.symm
      have hch : quadraticChar (ZMod p) (q i * q j * (q k)⁻¹) = 1 := by
        rw [map_mul, map_mul, hq_char, hq_char, hinv_ch]; norm_num
      rcases hq_cover _ hne with ⟨k', hk'⟩ | ⟨k', hk'⟩
      · exact ⟨k', hk'.symm⟩
      · exfalso
        rw [hk', hχ_neg, hq_char] at hch
        omega
    choose τ hτ using hex_k
    have hτ_inj : Function.Injective τ := by
      intro k₁ k₂ h
      have h1 := (hτ k₁).symm.trans (congrArg q h |>.trans (hτ k₂))
      have h2 := mul_left_cancel₀ (mul_ne_zero (hq_ne i) (hq_ne j)) h1
      exact hq_inj (inv_injective h2)
    let eτ : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
    refine Fintype.sum_equiv eτ _ _ fun k => ?_
    have hk' : q (eτ k) = q i * q j * (q k)⁻¹ := hτ k
    have hsq_factor : (q i + q (eτ k)) * (q (eτ k) - q j) =
        (q i * q j * ((q k)⁻¹) ^ 2) * ((q i - q k) * (q k + q j)) := by
      rw [hk']
      field_simp [hq_ne k]
    have hch_fac : quadraticChar (ZMod p) (q i * q j * ((q k)⁻¹) ^ 2) = 1 := by
      rw [map_mul, map_mul, hq_char, hq_char, quadraticChar_sq_one' (inv_ne_zero (hq_ne k))]
      norm_num
    have hch_eq : quadraticChar (ZMod p) (q i + q (eτ k)) *
        quadraticChar (ZMod p) (q (eτ k) - q j) =
        quadraticChar (ZMod p) (q i - q k) * quadraticChar (ZMod p) (q k + q j) := by
      rw [← map_mul, ← map_mul, hsq_factor, map_mul, hch_fac, one_mul]
    exact_mod_cast hch_eq.symm
  let X : Matrix (Fin m) (Fin m) ℚ := P + N
  have hXt : X.transpose = N - P := by
    dsimp only [X]
    rw [Matrix.transpose_add, hP_skew, hN_sym]
    abel
  have hXXt_comm : X * X.transpose = X.transpose * X := by
    rw [hXt]
    dsimp only [X]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_add, hPN]
    abel
  -- Compute `Xᵀ * X = p • 1 - 2 • J`.
  have hXtX : X.transpose * X = (p : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) -
      2 • Matrix.of (fun _ _ => (1 : ℚ)) := by
    rw [hXt]
    dsimp only [X]
    have hexpand : (N - P) * (P + N) = N * N - P * P := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hPN]
      abel
    rw [hexpand]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    dsimp only [P, N]
    rw [← Finset.sum_sub_distrib]
    -- Rewrite each summand as `χ(q i + q k) χ(q j + q k) + χ(q i - q k) χ(q j - q k)`.
    have hterm : ∀ k : Fin m,
        (quadraticChar (ZMod p) (q i + q k) : ℚ) * (quadraticChar (ZMod p) (q k + q j) : ℚ) -
        (quadraticChar (ZMod p) (q i - q k) : ℚ) * (quadraticChar (ZMod p) (q k - q j) : ℚ) =
        (quadraticChar (ZMod p) (q i + q k) : ℚ) * (quadraticChar (ZMod p) (q j + q k) : ℚ) +
        (quadraticChar (ZMod p) (q i + -q k) : ℚ) * (quadraticChar (ZMod p) (q j + -q k) : ℚ) := by
      intro k
      have h1 : q k - q j = -(q j + -q k) := by ring
      have h2 : q i - q k = q i + -q k := by ring
      have h3 : q k + q j = q j + q k := add_comm _ _
      rw [h1, h2, h3, hχ_neg]
      push_cast; ring
    simp_rw [hterm]
    -- Partition `(ZMod p) \ {0}` into `q '' univ` and `(-q) '' univ`!
    let f : ZMod p → ℤ := fun x =>
      (quadraticChar (ZMod p) (q i + x) : ℤ) * (quadraticChar (ZMod p) (q j + x) : ℤ)
    have hsum_int : ∑ k : Fin m, (f (q k) + f (-q k)) = ∑ x : ZMod p, f x - f 0 := by
      have hsplit := Fintype.sum_eq_add_sum_compl (0 : ZMod p) f
      have hpart : ∑ x ∈ ({0}ᶜ : Finset (ZMod p)), f x = ∑ k : Fin m, (f (q k) + f (-q k)) := by
        let e : Fin m ⊕ Fin m → ZMod p := Sum.elim q (fun k => -q k)
        have he_mem : ∀ u : Fin m ⊕ Fin m, e u ∈ ({0}ᶜ : Finset (ZMod p)) := by
          rintro (k | k) <;> simp [e, hq_ne k]
        have he_inj : Function.Injective e := by
          rintro (k₁ | k₁) (k₂ | k₂) h
          · exact congrArg Sum.inl (hq_inj h)
          · exact absurd h (hq_neg_disj k₁ k₂)
          · exact absurd h.symm (hq_neg_disj k₂ k₁)
          · exact congrArg Sum.inr (hq_inj (neg_inj.mp h))
        have he_surj : ∀ x ∈ ({0}ᶜ : Finset (ZMod p)), ∃ u : Fin m ⊕ Fin m, e u = x := by
          intro x hx
          simp only [Finset.mem_compl, Finset.mem_singleton] at hx
          rcases hq_cover x hx with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨Sum.inl k, hk.symm⟩
          · exact ⟨Sum.inr k, hk.symm⟩
        have hbij : ∑ u : Fin m ⊕ Fin m, f (e u) = ∑ x ∈ ({0}ᶜ : Finset (ZMod p)), f x :=
          Finset.sum_bij (fun u _ => e u) (fun u _ => he_mem u)
            (fun _ _ _ _ h => he_inj h) (fun x hx => by
              obtain ⟨u, hu⟩ := he_surj x hx; exact ⟨u, Finset.mem_univ u, hu⟩)
            (fun _ _ => rfl)
        rw [← hbij, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        rfl
      linarith
    have hf0 : f 0 = 1 := by
      dsimp only [f]
      rw [add_zero, add_zero, hq_char, hq_char]
      norm_num
    have hsum_eval : ∑ k : Fin m, (f (q k) + f (-q k)) =
        (if i = j then (p : ℤ) - 1 else -1) - 1 := by
      rw [hsum_int, hf0, quadraticChar_shift_sum p hp2 (q i) (q j)]
      by_cases hij : i = j
      · simp [hij]
      · have hqne : q i ≠ q j := fun h => hij (hq_inj h)
        simp [hij, hqne]
    have hq_cast : ∑ k : Fin m,
        ((quadraticChar (ZMod p) (q i + q k) : ℚ) * (quadraticChar (ZMod p) (q j + q k) : ℚ) +
         (quadraticChar (ZMod p) (q i + -q k) : ℚ) * (quadraticChar (ZMod p) (q j + -q k) : ℚ)) =
        ((∑ k : Fin m, (f (q k) + f (-q k)) : ℤ) : ℚ) := by
      push_cast [f]; rfl
    rw [hq_cast, hsum_eval]
    split_ifs <;> push_cast <;> ring
  -- Deduce `X.det ≠ 0` from `Xᵀ * X = p • 1 - 2 • J`.
  have hX_det_ne : X.det ≠ 0 := by
    intro hdet0
    have hXtX_det : (X.transpose * X).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose, hdet0, mul_zero]
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hXtX_det
    rw [hXtX, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv_ker
    have hcoord : ∀ i : Fin m, (p : ℚ) * v i = 2 * ∑ j : Fin m, v j := by
      intro i
      have hi := congrFun hv_ker i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Matrix.mulVec, dotProduct, Matrix.of_apply,
        one_mul] at hi
      linarith
    have hsum_v : (p : ℚ) * (∑ i : Fin m, v i) = (2 * m : ℚ) * (∑ j : Fin m, v j) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin m, (p : ℚ) * v i
          = ∑ _i : Fin m, (2 * ∑ j : Fin m, v j) := Finset.sum_congr rfl fun i _ => hcoord i
        _ = (m : ℚ) * (2 * ∑ j : Fin m, v j) := by simp
        _ = (2 * m : ℚ) * (∑ j : Fin m, v j) := by ring
    have h2m_q : (2 * m : ℚ) = (p : ℚ) - 1 := by
      have hp1 : 1 ≤ p := hp.one_le
      exact_mod_cast (show (2 * m : ℤ) = (p : ℤ) - 1 by omega)
    have hS0 : ∑ j : Fin m, v j = 0 := by
      rw [h2m_q] at hsum_v
      linarith
    apply hv_ne
    ext i
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have := hcoord i
    rw [hS0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hp_ne
  -- Form orthogonal matrix `O := X⁻¹ * Xᵀ * D` with `det O = 1` and `2 • A = X * (1 - O)`.
  let D : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal (fun j => (ε j : ℚ))
  have hD_sq : D * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rcases hε_pm i with he | he <;> simp [he]
    · rfl
  have hD_sym : D.transpose = D := Matrix.diagonal_transpose _
  have hD_det : D.det = 1 := by
    rw [Matrix.det_diagonal]
    have : ∏ j : Fin m, (ε j : ℚ) = ((∏ j : Fin m, ε j : ℤ) : ℚ) := by push_cast; rfl
    rw [this, hprod_ε, Int.cast_one]
  have hX_unit : IsUnit X.det := isUnit_iff_ne_zero.mpr hX_det_ne
  have hXt_unit : IsUnit X.transpose.det := by rw [Matrix.det_transpose]; exact hX_unit
  have hXXinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_unit
  have hXinvX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_unit
  let U : Matrix (Fin m) (Fin m) ℚ := X⁻¹ * X.transpose
  have hU_orth : U.transpose * U = 1 := by
    have hXinv_tr : (X⁻¹).transpose = (X.transpose)⁻¹ := Matrix.transpose_nonsing_inv X
    have hXt_Xinv : X.transpose * X⁻¹ = X⁻¹ * X.transpose := by
      calc X.transpose * X⁻¹
          = (X⁻¹ * X) * (X.transpose * X⁻¹) := by rw [hXinvX, Matrix.one_mul]
        _ = X⁻¹ * (X * X.transpose) * X⁻¹ := by simp only [Matrix.mul_assoc]
        _ = X⁻¹ * (X.transpose * X) * X⁻¹ := by rw [hXXt_comm]
        _ = X⁻¹ * X.transpose * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
        _ = X⁻¹ * X.transpose := by rw [hXXinv, Matrix.mul_one]
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hXinv_tr]
    calc X * (X.transpose)⁻¹ * (X⁻¹ * X.transpose)
        = X * ((X.transpose)⁻¹ * (X.transpose * X⁻¹)) := by rw [← hXt_Xinv, Matrix.mul_assoc]
      _ = X * (((X.transpose)⁻¹ * X.transpose) * X⁻¹) := by rw [Matrix.mul_assoc]
      _ = X * (1 * X⁻¹) := by rw [Matrix.nonsing_inv_mul X.transpose hXt_unit]
      _ = 1 := by rw [Matrix.one_mul, hXXinv]
  have hU_det : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv_mul_det X hX_unit]
  let O : Matrix (Fin m) (Fin m) ℚ := U * D
  have hO_orth : O.transpose * O = 1 := by
    dsimp only [O]
    rw [Matrix.transpose_mul, hD_sym]
    calc D * U.transpose * (U * D)
        = D * (U.transpose * U) * D := by simp only [Matrix.mul_assoc]
      _ = D * D := by rw [hU_orth, Matrix.mul_one]
      _ = 1 := hD_sq
  have hO_det : O.det = 1 := by
    dsimp only [O]
    rw [Matrix.det_mul, hU_det, hD_det, mul_one]
  -- Odd-dimensional special orthogonal matrix has `det (1 - O) = 0`.
  have hIO_det : (1 - O).det = 0 := by
    have hneg : (1 - O).det = -(1 - O).det := by
      calc (1 - O).det
          = (1 - O).transpose.det := (Matrix.det_transpose _).symm
        _ = (1 - O.transpose).det := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (O.transpose * (O - 1)).det := by
            congr 1
            rw [Matrix.mul_sub, hO_orth, Matrix.mul_one]
        _ = O.transpose.det * (O - 1).det := Matrix.det_mul _ _
        _ = (-(1 - O)).det := by rw [Matrix.det_transpose, hO_det, one_mul, neg_sub]
        _ = (-1 : ℚ) ^ m * (1 - O).det := by
            rw [Matrix.det_neg, Fintype.card_fin]
        _ = -(1 - O).det := by rw [hm_odd.neg_one_pow]; ring
    linarith
  -- Relate `2 • A = X * (1 - O)`!
  have h2A : (2 : ℚ) • A = X * (1 - O) := by
    have hX1O : X * (1 - O) = X - X.transpose * D := by
      dsimp only [O, U]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hXXinv, Matrix.one_mul]
    rw [hX1O, hXt]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_diagonal, D]
    dsimp only [X]
    simp only [Matrix.add_apply]
    dsimp only [A, P, N]
    rcases hε_pm j with he | he <;>
      simp only [he, Int.cast_one, Int.cast_neg, one_mul, neg_mul, sub_neg_eq_add] <;> ring
  have hA_det : A.det = 0 := by
    have h := congrArg Matrix.det h2A
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hIO_det, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m (by norm_num))
  -- Connect `A` to `legendreMatrix p` via column permutation `π`.
  have hM_perm : ((legendreMatrix p).map (Int.cast : ℤ → ℚ)).submatrix id π = A := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.map_apply]
    dsimp only [id_eq, legendreMatrix, A]
    rw [jacobiSym_eq_quadraticChar]
    congr 2
    have hcast : (((i.val + 1 : ℤ) * (i.val + 1) - (m ! : ℤ) * ((π j).val + 1) : ℤ) : ZMod p) =
        q i - s (π j) := by
      dsimp only [q, s, c]
      push_cast
      ring
    rw [hcast, show s (π j) = (ε j : ZMod p) * q j from hπ_eq j]
  have hM_det_q : ((legendreMatrix p).map (Int.cast : ℤ → ℚ)).det = 0 := by
    have h1 := congrArg Matrix.det hM_perm
    rw [hA_det, Matrix.det_permute'] at h1
    have hsign_ne : ((Equiv.Perm.sign π : ℤ) : ℚ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    exact (mul_eq_zero.mp h1).resolve_left hsign_ne
  have hmap_det : ((legendreMatrix p).det : ℚ) =
      ((legendreMatrix p).map (Int.cast : ℤ → ℚ)).det :=
    RingHom.map_det (Int.castRingHom ℚ) (legendreMatrix p)
  rw [hM_det_q] at hmap_det
  exact_mod_cast hmap_det

/-- Direction 2: If `p` is prime and `p % 4 = 1`, then `(legendreMatrix p).det ≠ 0`. -/
private lemma det_ne_zero_of_mod_four_eq_one (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) :
    (legendreMatrix p).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have hm_pos : 0 < m := by have := hp.two_le; omega
  have hm_even : Even m := ⟨p / 4, by omega⟩
  have h2m : 2 * m = p - 1 := by omega
  have hp_div2 : p / 2 = m := by omega
  set c : ZMod p := (m ! : ZMod p)
  have hc_sq : c ^ 2 = -1 := by
    have h := half_factorial_sq_zmod p hp2
    change c ^ 2 = (-1 : ZMod p) ^ (m + 1) at h
    rw [h, (hm_even.add_one).neg_one_pow]
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hc_sq
    exact neg_ne_zero.mpr (one_ne_zero (α := ZMod p)) hc_sq.symm
  -- Suffices to show the mod `p` reduction `Mbar` has nonzero determinant in `ZMod p`.
  let Mbar : Matrix (Fin m) (Fin m) (ZMod p) := (legendreMatrix p).map (Int.castRingHom (ZMod p))
  intro hdet0
  have hMbar_det0 : Mbar.det = 0 := by
    have h := RingHom.map_det (Int.castRingHom (ZMod p)) (legendreMatrix p)
    rw [hdet0, map_zero] at h
    exact h.symm
  -- Define `x i = (i + 1)^2` and `z j = -c * (j + 1)` in `ZMod p`.
  let x : Fin m → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p) ^ 2
  let z : Fin m → ZMod p := fun j => -c * ((j.val + 1 : ℕ) : ZMod p)
  have hnat_ne : ∀ i : Fin m, ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun i => by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hx_pow_m : ∀ i : Fin m, (x i) ^ m = 1 := fun i => by
    dsimp only [x]
    rw [← pow_mul, h2m]
    exact ZMod.pow_card_sub_one_eq_one (hnat_ne i)
  have hx_inj : Function.Injective x := by
    intro i j h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
    · have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · exfalso
      have hadd : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
        push_cast at h1 ⊢; linear_combination h1
      rw [ZMod.natCast_eq_zero_iff] at hadd
      have := Nat.le_of_dvd (by omega) hadd
      omega
  have hz_inj : Function.Injective z := by
    intro i j h
    have h1 := mul_left_cancel₀ (neg_ne_zero.mpr hc_ne) h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  -- Factor `Mbar = vandermonde x * diag(m.choose k) * W`.
  let D : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.diagonal (fun k : Fin m => (m.choose k.val : ZMod p))
  let W : Matrix (Fin m) (Fin m) (ZMod p) := fun k j =>
    if k.val = 0 then 1 + (z j) ^ m else (z j) ^ (m - k.val)
  have hMbar_fac : Mbar = Matrix.vandermonde x * D * W := by
    ext i j
    dsimp only [Mbar]
    rw [Matrix.map_apply]
    simp only [Int.coe_castRingHom, legendreMatrix]
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, hp_div2]
    have hcast : (((i.val + 1 : ℤ) * (i.val + 1) - (m ! : ℤ) * (j.val + 1) : ℤ) : ZMod p) =
        x i + z j := by
      dsimp only [x, z, c]
      push_cast; ring
    rw [hcast, add_pow]
    -- Split off the `k = m` term from `∑ k ∈ range (m + 1)`.
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero,
      mul_one, hx_pow_m i]
    -- Convert `∑ k ∈ range m` to `∑ k : Fin m` and merge the `+ 1` into `k = 0`.
    rw [← Fin.sum_univ_eq_sum_range]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.vandermonde_apply, D, W]
    -- Split both sides at `k = ⟨0, hm_pos⟩`.
    let k0 : Fin m := ⟨0, hm_pos⟩
    rw [Fintype.sum_eq_add_sum_compl k0, Fintype.sum_eq_add_sum_compl k0]
    have hrest : ∑ k ∈ ({k0}ᶜ : Finset (Fin m)), x i ^ k.val * (z j) ^ (m - k.val) * (m.choose k.val : ZMod p) =
        ∑ k ∈ ({k0}ᶜ : Finset (Fin m)),
          (x i ^ k.val * (m.choose k.val : ZMod p)) *
            (if k.val = 0 then 1 + (z j) ^ m else (z j) ^ (m - k.val)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkne : k.val ≠ 0 := by
        intro h0
        have hk0 : k = k0 := Fin.ext h0
        exact (Finset.mem_compl.mp hk) (Finset.mem_singleton.mpr hk0)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hkne)]
      ring
    rw [hrest]
    simp only [k0, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      ↓reduceIte]
    ring
  -- Show each of the three factors has nonzero determinant.
  have hVx_ne : (Matrix.vandermonde x).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx_inj
  have hD_ne : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle : m.choose k.val ∣ m ! := by
      have := Nat.choose_mul_factorial_mul_factorial k.isLt.le
      exact ⟨k.val ! * (m - k.val)!, by linarith⟩
    have hp_fac : p ∣ m ! := dvd_trans hdvd hle
    have := hp.dvd_factorial.mp hp_fac
    omega
  -- Compute `W.det` via row involution `τ` reversing `{1, ..., m - 1}`.
  let τ : Equiv.Perm (Fin m) :=
    { toFun := fun k => if h : k.val = 0 then k else ⟨m - k.val, by omega⟩
      invFun := fun k => if h : k.val = 0 then k else ⟨m - k.val, by omega⟩
      left_inv := fun k => by
        by_cases h : k.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hne : m - k.val ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun k => by
        by_cases h : k.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hne : m - k.val ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega) }
  let W' : Matrix (Fin m) (Fin m) (ZMod p) := W.submatrix τ id
  have hW'_row0 : W' ⟨0, hm_pos⟩ = (fun _ => (1 : ZMod p)) + (fun j => (z j) ^ m) := by
    ext j
    change W (τ ⟨0, hm_pos⟩) j = 1 + (z j) ^ m
    simp [W, τ]
  have hW'_row_pos : ∀ k : Fin m, k ≠ ⟨0, hm_pos⟩ → W' k = fun j => (z j) ^ k.val := by
    intro k hk
    have hkne : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    ext j
    change W (τ k) j = (z j) ^ k.val
    have hτk : (τ k).val = m - k.val := by simp [τ, hkne]
    dsimp only [W]
    rw [hτk]
    have hne' : m - k.val ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), show m - (m - k.val) = k.val by omega]
  -- Split row 0 using `Matrix.det_updateRow_add`.
  let VzT : Matrix (Fin m) (Fin m) (ZMod p) := (Matrix.vandermonde z).transpose
  let B : Matrix (Fin m) (Fin m) (ZMod p) :=
    Matrix.updateRow VzT ⟨0, hm_pos⟩ (fun j => (z j) ^ m)
  have hW'_upd : W' = Matrix.updateRow VzT ⟨0, hm_pos⟩
      ((fun _ => (1 : ZMod p)) + (fun j => (z j) ^ m)) := by
    ext k j
    by_cases hk : k = ⟨0, hm_pos⟩
    · subst hk; simp [hW'_row0]
    · simp only [Matrix.updateRow_ne hk, VzT, Matrix.transpose_apply, Matrix.vandermonde_apply]
      exact congrFun (hW'_row_pos k hk) j
  have hVzT_upd : Matrix.updateRow VzT ⟨0, hm_pos⟩ (fun _ => (1 : ZMod p)) = VzT := by
    ext k j
    by_cases hk : k = ⟨0, hm_pos⟩
    · subst hk; simp [VzT]
    · simp [Matrix.updateRow_ne hk]
  have hW'_det : W'.det = VzT.det + B.det := by
    rw [hW'_upd, Matrix.det_updateRow_add, hVzT_upd]
  -- Cyclic shift `B.submatrix (cycShift m hm_pos) id = fun k j => VzT k j * z j`.
  have hB_shift : B.submatrix (cycShift m hm_pos) id = fun k j => VzT k j * z j := by
    ext k j
    simp only [Matrix.submatrix_apply, id_eq, B, cycShift, Equiv.coe_fn_mk, VzT,
      Matrix.transpose_apply, Matrix.vandermonde_apply]
    by_cases hlast : k.val + 1 = m
    · have h0 : (⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ := by
        ext; simp [hlast]
      rw [h0, Matrix.updateRow_self, ← pow_succ, hlast]
    · have hlt : k.val + 1 < m := by omega
      have hne : (⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ≠ ⟨0, hm_pos⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      rw [Matrix.updateRow_ne hne]
      simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Nat.mod_eq_of_lt hlt, pow_succ]
  have hB_det : B.det = -(∏ j : Fin m, z j) * VzT.det := by
    have h1 := congrArg Matrix.det hB_shift
    rw [Matrix.det_permute, cycShift_sign m hm_pos] at h1
    have hmul : (fun k j => VzT k j * z j) = VzT * Matrix.diagonal z := by
      ext k j; simp [Matrix.mul_diagonal]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have hsign : ((((-1 : ℤˣ) ^ (m - 1) : ℤˣ) : ℤ) : ZMod p) = -1 := by
      have hodd : Odd (m - 1) := by obtain ⟨t, ht⟩ := hm_even; exact ⟨t - 1, by omega⟩
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hodd.neg_one_pow]
      simp
    rw [hsign] at h1
    linear_combination -h1
  -- Compute `∏ j, z j = (-1)^(m/2) * c`, hence `1 - ∏ j, z j ≠ 0`.
  have hprod_z : ∏ j : Fin m, z j = (-1 : ZMod p) ^ (m / 2) * c := by
    dsimp only [z]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_nat : ∏ j : Fin m, ((j.val + 1 : ℕ) : ZMod p) = c := by
      rw [← Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k => k + 1),
        Finset.prod_range_add_one_eq_factorial]
    rw [hprod_nat, hm_even.neg_pow]
    obtain ⟨t, ht⟩ := hm_even
    have hmt : m = 2 * t := by omega
    have hdiv : m / 2 = t := by omega
    rw [hdiv, hmt, pow_mul, hc_sq]
  have hfac_ne : (1 : ZMod p) - ∏ j : Fin m, z j ≠ 0 := by
    rw [hprod_z]
    intro h0
    have heq : (-1 : ZMod p) ^ (m / 2) * c = 1 := by linear_combination -h0
    have hsq := congrArg (fun u : ZMod p => u ^ 2) heq
    rw [mul_pow, ← pow_mul, mul_comm (m / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul,
      hc_sq, one_pow] at hsq
    have h20 : (2 : ZMod p) = 0 := by linear_combination -hsq
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hVzT_ne : VzT.det ≠ 0 := by
    dsimp only [VzT]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz_inj
  have hW'_ne : W'.det ≠ 0 := by
    rw [hW'_det, hB_det]
    have : VzT.det + -(∏ j : Fin m, z j) * VzT.det = (1 - ∏ j : Fin m, z j) * VzT.det := by ring
    rw [this]
    exact mul_ne_zero hfac_ne hVzT_ne
  have hW_ne : W.det ≠ 0 := by
    intro hW0
    apply hW'_ne
    dsimp only [W']
    rw [Matrix.det_permute, hW0, mul_zero]
  rw [hMbar_fac, Matrix.det_mul, Matrix.det_mul] at hMbar_det0
  exact mul_ne_zero (mul_ne_zero hVx_ne hD_ne) hW_ne hMbar_det0

end Helpers

/-- Verbatim statement of `OeisA226163.conjecture` from `FormalConjectures/OEIS/226163.lean`. -/
theorem conjecture (n : ℕ) (hn : 2 ≤ n) :
    a n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3 := by
  obtain ⟨hp, hp2⟩ := nth_prime_odd hn
  set p := Nat.nth Nat.Prime (n - 1)
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · omega
  constructor
  · intro ha0
    rcases hmod with h1 | h3
    · exact absurd ha0 (det_ne_zero_of_mod_four_eq_one p hp h1)
    · exact h3
  · intro h3
    exact det_eq_zero_of_mod_four_eq_three p hp h3

end OeisA226163

#print axioms OeisA226163.conjecture
