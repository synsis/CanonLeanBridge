import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge: Geneson's Bound `k ≤ 5` on Monotone Arithmetic Progressions (`Erdos195.erdos_195.variants.leq_5_bound`)

Proves `Erdos195.erdos_195.variants.leq_5_bound` from `FormalConjectures/ErdosProblems/195.lean`
(Geneson 2019, [Ge19], with verbatim `List.IsAPOfLengthWith`, `List.IsAPOfLength`, and
`HasMonotoneAP` from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`):
`5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`.

Proof method:
1. Partition `ℤ` into exponentially growing shells `shell 0 = 0`,
   `shell x = Nat.log 10 x.natAbs + 1` (`x ≠ 0`), so `|x| < 10 ^ shell x` and
   `10 ^ (shell x - 1) ≤ |x|` whenever `1 ≤ shell x`.
2. Within shell `m`, order integers by the `bitRev (4 * m + 2)` key of `(x + 10 ^ m).toNat`,
   which is injective and avoids all monotone 3-term arithmetic progressions.
3. Combine shell and bit-reversal into a single injective key `keyNat : ℤ → ℕ`; ordering `ℤ` by
   `keyNat` (via `Nat.nth`) produces `f : ℕ ≃ ℤ` such that `i < j ↔ keyNat (f i) < keyNat (f j)`.
4. Any monotone 6-term AP `x₀, …, x₅` along `f` has nondecreasing shells `m₀ ≤ ⋯ ≤ m₅` with at
   most two terms per shell (`m_r < m_{r+2}`). Both cases `m₂ = m₃` and `m₂ < m₃` force `|x₅|`
   below the next shell threshold via the triangle inequality, yielding 3 terms in one shell —
   contradiction.
-/

section VerbatimAPDefs

variable {α : Type*} [AddCommMonoid α]

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

end VerbatimAPDefs

namespace Erdos195

private def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, n => (n % 2) * 2 ^ b + bitRev b (n / 2)

private lemma bitRev_lt (b n : ℕ) : bitRev b n < 2 ^ b := by
  induction b generalizing n with
  | zero => simp [bitRev]
  | succ b ih =>
    simp only [bitRev, pow_succ']
    have hlt := ih (n / 2)
    have hmod : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by decide))
    nlinarith

private lemma bitRev_inj {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (heq : bitRev b x = bitRev b y) : x = y := by
  induction b generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    omega
  | succ b ih =>
    simp only [bitRev] at heq
    have hlt1 := bitRev_lt b (x / 2)
    have hlt2 := bitRev_lt b (y / 2)
    have hm1 : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    have hm2 : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
    have hmod : x % 2 = y % 2 := by
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp only [h1, h2] at heq ⊢ <;> omega
    have hdiv_eq : bitRev b (x / 2) = bitRev b (y / 2) := by
      rw [hmod] at heq
      omega
    have hx' : x / 2 < 2 ^ b := by
      rw [pow_succ'] at hx
      omega
    have hy' : y / 2 < 2 ^ b := by
      rw [pow_succ'] at hy
      omega
    have hdiv : x / 2 = y / 2 := ih hx' hy' hdiv_eq
    omega

private lemma bitRev_no_3ap {b x y z : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (hz : z < 2 ^ b)
    (hap : x + z = 2 * y) (hne : x ≠ z)
    (hord : bitRev b x < bitRev b y ∧ bitRev b y < bitRev b z) : False := by
  induction b generalizing x y z with
  | zero =>
    simp only [pow_zero] at hx hz
    omega
  | succ b ih =>
    rcases hord with ⟨hxy, hyz⟩
    simp only [bitRev] at hxy hyz
    have hlt_x := bitRev_lt b (x / 2)
    have hlt_y := bitRev_lt b (y / 2)
    have hlt_z := bitRev_lt b (z / 2)
    have hmx : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    have hmy : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
    have hmz : z % 2 = 0 ∨ z % 2 = 1 := Nat.mod_two_eq_zero_or_one z
    have hxz_mod : x % 2 = z % 2 := by omega
    have hxy_le : x % 2 ≤ y % 2 := by
      rcases hmx with h1 | h1 <;> rcases hmy with h2 | h2 <;> simp only [h1, h2] at hxy ⊢ <;> omega
    have hyz_le : y % 2 ≤ z % 2 := by
      rcases hmy with h1 | h1 <;> rcases hmz with h2 | h2 <;> simp only [h1, h2] at hyz ⊢ <;> omega
    have hmod_xy : x % 2 = y % 2 := by omega
    have hmod_yz : y % 2 = z % 2 := by omega
    rw [pow_succ'] at hx hy hz
    refine ih (x := x / 2) (y := y / 2) (z := z / 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) ⟨?_, ?_⟩
    · rw [hmod_xy] at hxy; omega
    · rw [hmod_yz] at hyz; omega

private def shell (x : ℤ) : ℕ :=
  if x = 0 then 0 else Nat.log 10 x.natAbs + 1

private lemma natAbs_lt_ten_pow_shell (x : ℤ) : x.natAbs < 10 ^ shell x := by
  unfold shell
  split_ifs with hx
  · subst hx; simp
  · have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) x.natAbs

private lemma ten_pow_pred_le_natAbs {x : ℤ} (h : 1 ≤ shell x) :
    10 ^ (shell x - 1) ≤ x.natAbs := by
  unfold shell at h ⊢
  split_ifs at h ⊢ with hx
  · omega
  · have hpos : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
    simpa using Nat.pow_log_le_self 10 hpos

private lemma ten_pow_le_two_pow (m : ℕ) : 2 * 10 ^ m < 2 ^ (4 * m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (4 * (m + 1) + 2) = 16 * 2 ^ (4 * m + 2) := by
      have : 4 * (m + 1) + 2 = (4 * m + 2) + 4 := by omega
      rw [this, pow_add]; ring
    rw [pow_succ, hpow]
    omega

private def shiftNat (x : ℤ) : ℕ :=
  (x + (10 ^ shell x : ℕ)).toNat

private lemma shiftNat_eq (x : ℤ) : (shiftNat x : ℤ) = x + (10 ^ shell x : ℕ) := by
  unfold shiftNat
  have hlt : x.natAbs < 10 ^ shell x := natAbs_lt_ten_pow_shell x
  have hnn : 0 ≤ x + (10 ^ shell x : ℕ) := by
    omega
  exact Int.toNat_of_nonneg hnn

private lemma shiftNat_lt (x : ℤ) : shiftNat x < 2 ^ (4 * shell x + 2) := by
  have hlt : x.natAbs < 10 ^ shell x := natAbs_lt_ten_pow_shell x
  have heq : (shiftNat x : ℤ) = x + (10 ^ shell x : ℕ) := shiftNat_eq x
  have h1 : shiftNat x < 2 * 10 ^ shell x := by
    have hle : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
    omega
  exact lt_trans h1 (ten_pow_le_two_pow (shell x))

private def keyNat (x : ℤ) : ℕ :=
  2 ^ (4 * shell x + 3) + bitRev (4 * shell x + 2) (shiftNat x)

private lemma keyNat_ge (x : ℤ) : 2 ^ (4 * shell x + 3) ≤ keyNat x :=
  Nat.le_add_right _ _

private lemma keyNat_lt (x : ℤ) : keyNat x < 2 ^ (4 * shell x + 4) := by
  unfold keyNat
  have hlt := bitRev_lt (4 * shell x + 2) (shiftNat x)
  have h1 : 2 ^ (4 * shell x + 4) = 2 ^ (4 * shell x + 3) + 2 ^ (4 * shell x + 3) := by
    rw [pow_succ]; ring
  have h2 : 2 ^ (4 * shell x + 2) ≤ 2 ^ (4 * shell x + 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma shell_le_of_keyNat_lt {x y : ℤ} (h : keyNat x < keyNat y) :
    shell x ≤ shell y := by
  by_contra hgt
  push Not at hgt
  have hpow : 4 * shell y + 4 ≤ 4 * shell x + 3 := by omega
  have h1 : keyNat y < 2 ^ (4 * shell y + 4) := keyNat_lt y
  have h2 : 2 ^ (4 * shell y + 4) ≤ 2 ^ (4 * shell x + 3) :=
    Nat.pow_le_pow_right (by decide) hpow
  have h3 : 2 ^ (4 * shell x + 3) ≤ keyNat x := keyNat_ge x
  omega

private lemma keyNat_injective : Function.Injective keyNat := by
  intro x y hxy
  have hsh : shell x = shell y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := keyNat_lt x
      have h2 := keyNat_ge y
      have h3 : 2 ^ (4 * shell x + 4) ≤ 2 ^ (4 * shell y + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h1 := keyNat_lt y
      have h2 := keyNat_ge x
      have h3 : 2 ^ (4 * shell y + 4) ≤ 2 ^ (4 * shell x + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hbr : bitRev (4 * shell x + 2) (shiftNat x) = bitRev (4 * shell x + 2) (shiftNat y) := by
    unfold keyNat at hxy
    rw [hsh] at hxy ⊢
    omega
  have hsn : shiftNat x = shiftNat y :=
    bitRev_inj (shiftNat_lt x) (hsh ▸ shiftNat_lt y) hbr
  have hx := shiftNat_eq x
  have hy := shiftNat_eq y
  rw [hsn, hsh] at hx
  omega

private lemma no_3ap_same_shell {x y z : ℤ} (hxy_sh : shell x = shell y)
    (hyz_sh : shell y = shell z) (hap : x + z = 2 * y) (hne : x ≠ z)
    (hxy_k : keyNat x < keyNat y) (hyz_k : keyNat y < keyNat z) : False := by
  have hxz_sh : shell x = shell z := hxy_sh.trans hyz_sh
  have hbr1 : bitRev (4 * shell x + 2) (shiftNat x) < bitRev (4 * shell x + 2) (shiftNat y) := by
    unfold keyNat at hxy_k
    rw [← hxy_sh] at hxy_k
    omega
  have hbr2 : bitRev (4 * shell x + 2) (shiftNat y) < bitRev (4 * shell x + 2) (shiftNat z) := by
    unfold keyNat at hyz_k
    rw [← hxy_sh, ← hxz_sh] at hyz_k
    omega
  have hx := shiftNat_eq x
  have hy := shiftNat_eq y
  have hz := shiftNat_eq z
  have hsum : shiftNat x + shiftNat z = 2 * shiftNat y := by
    have : (shiftNat x : ℤ) + (shiftNat z : ℤ) = 2 * (shiftNat y : ℤ) := by
      rw [hx, hy, hz, hxy_sh, hyz_sh]
      omega
    exact_mod_cast this
  have hne' : shiftNat x ≠ shiftNat z := by
    intro h
    have : (shiftNat x : ℤ) = (shiftNat z : ℤ) := by exact_mod_cast h
    rw [hx, hz, hxz_sh] at this
    exact hne (by omega)
  exact bitRev_no_3ap (shiftNat_lt x) (hxy_sh ▸ shiftNat_lt y) (hxz_sh ▸ shiftNat_lt z)
    hsum hne' ⟨hbr1, hbr2⟩

private lemma shell_le_of_natAbs_lt {x : ℤ} {M : ℕ} (h : x.natAbs < 10 ^ M) :
    shell x ≤ M := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 ≤ shell x := by omega
  have hge := ten_pow_pred_le_natAbs h1
  have hpow : 10 ^ M ≤ 10 ^ (shell x - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma no_6ap_keyNat (xs : Fin 6 → ℤ) (a d : ℤ) (hd : d ≠ 0)
    (hap : ∀ i : Fin 6, xs i = a + (i.val : ℤ) * d)
    (hord : ∀ i j : Fin 6, i < j → keyNat (xs i) < keyNat (xs j)) : False := by
  let m : Fin 6 → ℕ := fun i ↦ shell (xs i)
  have hm_mono : ∀ i j : Fin 6, i < j → m i ≤ m j := fun i j hij ↦
    shell_le_of_keyNat_lt (hord i j hij)
  have hno3 : ∀ r : ℕ, (hr : r + 2 < 6) → m ⟨r, by omega⟩ < m ⟨r + 2, hr⟩ := by
    intro r hr
    have hle1 : m ⟨r, by omega⟩ ≤ m ⟨r + 1, by omega⟩ := hm_mono _ _ (by simp [Fin.lt_def])
    have hle2 : m ⟨r + 1, by omega⟩ ≤ m ⟨r + 2, hr⟩ := hm_mono _ _ (by simp [Fin.lt_def])
    by_contra hge
    have heq1 : m ⟨r, by omega⟩ = m ⟨r + 1, by omega⟩ := by omega
    have heq2 : m ⟨r + 1, by omega⟩ = m ⟨r + 2, hr⟩ := by omega
    have hsum : xs ⟨r, by omega⟩ + xs ⟨r + 2, hr⟩ = 2 * xs ⟨r + 1, by omega⟩ := by
      rw [hap, hap, hap]; push_cast; ring
    have hne : xs ⟨r, by omega⟩ ≠ xs ⟨r + 2, hr⟩ := by
      rw [hap, hap]; push_cast; intro h; apply hd; linarith
    exact no_3ap_same_shell heq1 heq2 hsum hne
      (hord _ _ (by simp [Fin.lt_def])) (hord _ _ (by simp [Fin.lt_def]))
  have hm02 : m 0 < m 2 := hno3 0 (by decide)
  have hm13 : m 1 < m 3 := hno3 1 (by decide)
  have hm24 : m 2 < m 4 := hno3 2 (by decide)
  have hm35 : m 3 < m 5 := hno3 3 (by decide)
  have hm01 : m 0 ≤ m 1 := hm_mono 0 1 (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono 1 2 (by decide)
  have hm23 : m 2 ≤ m 3 := hm_mono 2 3 (by decide)
  have hm34 : m 3 ≤ m 4 := hm_mono 3 4 (by decide)
  have hm45 : m 4 ≤ m 5 := hm_mono 4 5 (by decide)
  have hlt_abs : ∀ i : Fin 6, (xs i).natAbs < 10 ^ m i := fun i ↦ natAbs_lt_ten_pow_shell (xs i)
  have hd_eq01 : d = xs 1 - xs 0 := by rw [hap 0, hap 1]; simp
  have hd_eq12 : d = xs 2 - xs 1 := by rw [hap 1, hap 2]; norm_num; ring
  have hx5_1 : xs 5 = xs 1 + 4 * d := by rw [hap 1, hap 5]; norm_num; ring
  have hx5_2 : xs 5 = xs 2 + 3 * d := by rw [hap 2, hap 5]; norm_num; ring
  by_cases h23 : m 2 = m 3
  · set M := m 2
    have hM1 : 1 ≤ M := by omega
    have hm0_le : m 0 ≤ M - 1 := by omega
    have hm1_le : m 1 ≤ M - 1 := by omega
    have hx0_lt : (xs 0).natAbs < 10 ^ (M - 1) :=
      lt_of_lt_of_le (hlt_abs 0) (Nat.pow_le_pow_right (by decide) hm0_le)
    have hx1_lt : (xs 1).natAbs < 10 ^ (M - 1) :=
      lt_of_lt_of_le (hlt_abs 1) (Nat.pow_le_pow_right (by decide) hm1_le)
    have hd_lt : d.natAbs < 2 * 10 ^ (M - 1) := by
      have : (d.natAbs : ℤ) ≤ (xs 1).natAbs + (xs 0).natAbs := by
        rw [hd_eq01]
        have := Int.natAbs_sub_le (xs 1) (xs 0)
        exact_mod_cast this
      omega
    have hx5_lt : (xs 5).natAbs < 10 ^ M := by
      have h1 : (xs 5).natAbs ≤ (xs 1).natAbs + 4 * d.natAbs := by
        rw [hx5_1]
        calc (xs 1 + 4 * d).natAbs ≤ (xs 1).natAbs + (4 * d).natAbs := Int.natAbs_add_le _ _
          _ = (xs 1).natAbs + 4 * d.natAbs := by simp [Int.natAbs_mul]
      have hpow : 10 ^ M = 10 * 10 ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      omega
    have hm5_le : m 5 ≤ M := shell_le_of_natAbs_lt hx5_lt
    omega
  · have h23_lt : m 2 < m 3 := by omega
    set M := m 2
    have hx1_lt : (xs 1).natAbs < 10 ^ M :=
      lt_of_lt_of_le (hlt_abs 1) (Nat.pow_le_pow_right (by decide) hm12)
    have hx2_lt : (xs 2).natAbs < 10 ^ M := hlt_abs 2
    have hd_lt : d.natAbs < 2 * 10 ^ M := by
      have : (d.natAbs : ℤ) ≤ (xs 2).natAbs + (xs 1).natAbs := by
        rw [hd_eq12]
        have := Int.natAbs_sub_le (xs 2) (xs 1)
        exact_mod_cast this
      omega
    have hx5_lt : (xs 5).natAbs < 10 ^ (M + 1) := by
      have h1 : (xs 5).natAbs ≤ (xs 2).natAbs + 3 * d.natAbs := by
        rw [hx5_2]
        calc (xs 2 + 3 * d).natAbs ≤ (xs 2).natAbs + (3 * d).natAbs := Int.natAbs_add_le _ _
          _ = (xs 2).natAbs + 3 * d.natAbs := by simp [Int.natAbs_mul]
      rw [pow_succ']
      omega
    have hm5_le : m 5 ≤ M + 1 := shell_le_of_natAbs_lt hx5_lt
    omega

open scoped Classical in
private noncomputable def goodPerm : ℕ ≃ ℤ := by
  have hinf : (Set.range keyNat).Infinite := Set.infinite_range_of_injective keyNat_injective
  let e1 : ℕ ≃ Set.range keyNat :=
    Equiv.ofBijective
      (fun n ↦ ⟨Nat.nth (· ∈ Set.range keyNat) n, Nat.nth_mem_of_infinite hinf n⟩)
      ⟨fun i j h ↦ (Nat.nth_strictMono hinf).injective (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ ⟨Nat.count (· ∈ Set.range keyNat) y, Subtype.ext (Nat.nth_count hy)⟩⟩
  let e2 : ℤ ≃ Set.range keyNat := Equiv.ofInjective keyNat keyNat_injective
  exact e1.trans e2.symm

private lemma goodPerm_keyNat_strictMono : StrictMono (fun n ↦ keyNat (goodPerm n)) := by
  intro i j hij
  have hinf : (Set.range keyNat).Infinite := Set.infinite_range_of_injective keyNat_injective
  change (Equiv.ofInjective keyNat keyNat_injective (goodPerm i)).1 <
    (Equiv.ofInjective keyNat keyNat_injective (goodPerm j)).1
  have hval : ∀ n, (Equiv.ofInjective keyNat keyNat_injective (goodPerm n)).1 =
      Nat.nth (· ∈ Set.range keyNat) n := fun n ↦ by
    simp [goodPerm]
  rw [hval i, hval j]
  exact Nat.nth_strictMono hinf hij

private lemma not_hasMonotoneAP_goodPerm {k : ℕ} (hk : 6 ≤ k) :
    ¬ HasMonotoneAP goodPerm k := by
  rintro ⟨l, ⟨a, d, hap⟩, hpair⟩
  have hlen : l.length = k := by
    have hml : (l.map goodPerm).length = k := by
      rcases hap with h | h <;> rw [h] <;> simp
    simpa using hml
  have hget_lt : ∀ i j : Fin 6, i < j →
      l[i.val]'(by omega) < l[j.val]'(by omega) := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hpair i.val j.val (by omega) (by omega) hij
  have hord : ∀ i j : Fin 6, i < j →
      keyNat (goodPerm (l[i.val]'(by omega))) < keyNat (goodPerm (l[j.val]'(by omega))) :=
    fun i j hij ↦ goodPerm_keyNat_strictMono (hget_lt i j hij)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h01_lt : l[0]'(by omega) < l[1]'(by omega) := hget_lt 0 1 (by decide)
    have hne : goodPerm (l[0]'(by omega)) ≠ goodPerm (l[1]'(by omega)) :=
      goodPerm.injective.ne (ne_of_lt h01_lt)
    have heq : goodPerm (l[0]'(by omega)) = goodPerm (l[1]'(by omega)) := by
      have h0 : (l.map goodPerm)[0]'(by simp [hlen]; omega) = goodPerm (l[0]'(by omega)) := by simp
      have h1 : (l.map goodPerm)[1]'(by simp [hlen]; omega) = goodPerm (l[1]'(by omega)) := by simp
      rw [← h0, ← h1]
      rcases hap with h | h <;> simp [h, hd0]
    exact hne heq
  rcases hap with h | h
  · refine no_6ap_keyNat (fun i ↦ goodPerm (l[i.val]'(by omega))) a d hd_ne (fun i ↦ ?_) hord
    have hgi : (l.map goodPerm)[i.val]'(by simp [hlen]; omega) = goodPerm (l[i.val]'(by omega)) := by
      simp
    rw [← hgi]
    simp [h]
  · refine no_6ap_keyNat (fun i ↦ goodPerm (l[i.val]'(by omega))) (a + ((k - 1 : ℕ) : ℤ) * d) (-d)
      (neg_ne_zero.mpr hd_ne) (fun i ↦ ?_) hord
    have hgi : (l.map goodPerm)[i.val]'(by simp [hlen]; omega) = goodPerm (l[i.val]'(by omega)) := by
      simp
    rw [← hgi]
    have hrev : ((List.range k).reverse.map (fun n ↦ a + n • d))[i.val]'(by simp; omega) =
        a + ((k - 1 - i.val : ℕ) : ℤ) * d := by
      rw [List.getElem_map, List.getElem_reverse, List.getElem_range]
      simp
    have hsub : ((k - 1 - i.val : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i.val : ℤ) := by
      have : i.val ≤ k - 1 := by omega
      exact_mod_cast Int.ofNat_sub this
    simp only [h]
    rw [hrev, hsub]
    ring

/--
Geneson [Ge19] proved that k ≤ 5.
-/
theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  refine csSup_le' ?_
  intro k hk
  by_contra hgt
  exact not_hasMonotoneAP_goodPerm (by omega : 6 ≤ k) (hk goodPerm)

end Erdos195

#print axioms Erdos195.erdos_195.variants.leq_5_bound
