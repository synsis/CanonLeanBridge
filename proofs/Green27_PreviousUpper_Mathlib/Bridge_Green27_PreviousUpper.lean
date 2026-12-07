import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pure-Mathlib Bridge for `FormalConjectures/GreensOpenProblems/27.lean` (`green_27.variants.previous_upper`)

Closes `Green27.green_27.variants.previous_upper` (**Bedert [Be23]**, previous upper bound
$m(p) \ll \sqrt{p}$ for sets in $\mathbb{Z}/p\mathbb{Z}$ with no unique sum):
for every prime $p \ge 11$, set $h = (p - 1)/2$ and $k = \lfloor \sqrt{h} \rfloor + 1$.
1. The subset $B_1 \subseteq \{0, 1, \dots, h\} \subseteq \mathbb{Z}/p\mathbb{Z}$ given by
   $\{0, \dots, k-1\} \cup \{jk : j < k, jk \le h\} \cup \{h - i : i < k\} \cup \{h - jk : j < k, jk \le h\}$
   has $|B_1| \le 4k$ and satisfies $B_1 + B_1 = \mathbb{Z}/p\mathbb{Z}$.
2. Its translate $B_2 = B_1 + (h + 1)$ also has $|B_2| \le 4k$, $B_2 + B_2 = \mathbb{Z}/p\mathbb{Z}$,
   and satisfies $B_1 \cap B_2 \subseteq \{0\}$ with $-1 \in B_2$.
3. Putting $A = B_1 \cup B_2$ gives $2 \le |A| \le 8k \le 16 \sqrt{p}$ and every element of
   $\mathbb{Z}/p\mathbb{Z}$ has at least two distinct unordered representations in $A + A$
   ($0 = 0 + 0 = 1 + (-1)$, while any $z \ne 0$ has representations in $B_1 + B_1$ and
   $B_2 + B_2$ which cannot coincide since $B_1 \cap B_2 \subseteq \{0\}$).
-/

open Asymptotics Filter Set

namespace BridgeGreen27

/-! ### Verbatim definitions from `FormalConjecturesForMathlib` and `GreensOpenProblems/27.lean` -/

def allUniqueSums {α : Type*} [AddCommMonoid α] (A : Set α) : Set α :=
  { n | ∃ p : α × α, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ = n → (a₁ = p.1 ∧ a₂ = p.2) ∨ (a₁ = p.2 ∧ a₂ = p.1) }

def HasNoUniqueRepresentation {α : Type*} [AddCommMonoid α] (A : Finset α) : Prop :=
  allUniqueSums (A : Set α) = ∅

namespace Green27

noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

/-! ### Explicit `O(√p)` construction with no unique sum -/

private lemma exists_noUniqueRep_card_le {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ HasNoUniqueRepresentation A ∧
      (A.card : ℝ) ≤ 16 * Real.sqrt (p : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact (h2 rfl).elim
    · exact hodd
  set h : ℕ := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by omega
  have hh5 : 5 ≤ h := by omega
  set k : ℕ := Nat.sqrt h + 1
  have hk3 : 3 ≤ k := by
    have : 2 ≤ Nat.sqrt h := Nat.le_sqrt.mpr (by omega)
    omega
  have hk_sq : h < k * k := Nat.lt_succ_sqrt h
  have hk_le_h : k ≤ h := by
    have h1 : Nat.sqrt h * Nat.sqrt h ≤ h := Nat.sqrt_le h
    have h2 : 2 ≤ Nat.sqrt h := Nat.le_sqrt.mpr (by omega)
    dsimp only [k]
    nlinarith
  -- Natural-number base set S₁ ⊆ [0, h]
  let R := Finset.range k
  let Rf := R.filter (fun j => j * k ≤ h)
  let S₁ : Finset ℕ :=
    ((R ∪ Rf.image (fun j => j * k)) ∪ R.image (fun i => h - i)) ∪ Rf.image (fun j => h - j * k)
  have hS₁_le_h : ∀ a ∈ S₁, a ≤ h := by
    intro a ha
    simp only [S₁, R, Rf, Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_filter] at ha
    rcases ha with ((ha | ⟨j, ⟨_, hjk⟩, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩ <;> omega
  have hS₁_card : S₁.card ≤ 4 * k := by
    have hR : R.card = k := Finset.card_range k
    have hRf : Rf.card ≤ k := (Finset.card_filter_le _ _).trans_eq hR
    calc S₁.card
        ≤ ((R ∪ Rf.image (fun j => j * k)) ∪ R.image (fun i => h - i)).card +
            (Rf.image (fun j => h - j * k)).card := Finset.card_union_le _ _
      _ ≤ (R ∪ Rf.image (fun j => j * k)).card + (R.image (fun i => h - i)).card + Rf.card := by
            have h1 := Finset.card_union_le (R ∪ Rf.image (fun j => j * k)) (R.image (fun i => h - i))
            have h2 := Finset.card_image_le (f := fun j => h - j * k) (s := Rf)
            omega
      _ ≤ R.card + (Rf.image (fun j => j * k)).card + R.card + Rf.card := by
            have h1 := Finset.card_union_le R (Rf.image (fun j => j * k))
            have h2 := Finset.card_image_le (f := fun i => h - i) (s := R)
            omega
      _ ≤ R.card + Rf.card + R.card + Rf.card := by
            have h2 := Finset.card_image_le (f := fun j => j * k) (s := Rf)
            omega
      _ ≤ 4 * k := by omega
  have hS₁_sum : ∀ n ≤ 2 * h, ∃ a ∈ S₁, ∃ b ∈ S₁, a + b = n := by
    intro n hn
    by_cases hnh : n ≤ h
    · let i := n % k
      let j := n / k
      have hi : i < k := Nat.mod_lt n (by omega)
      have hj_mul : j * k ≤ h := by
        have := Nat.div_mul_le_self n k
        dsimp only [j]
        omega
      have hj : j < k := by
        by_contra hge
        push Not at hge
        have : k * k ≤ j * k := Nat.mul_le_mul_right k hge
        omega
      refine ⟨i, ?_, j * k, ?_, ?_⟩
      · simp only [S₁, R, Finset.mem_union, Finset.mem_range]; left; left; left; exact hi
      · simp only [S₁, R, Rf, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        left; left; right; exact ⟨j, ⟨hj, hj_mul⟩, rfl⟩
      · have := Nat.div_add_mod n k
        dsimp only [i, j]
        linarith
    · let w := 2 * h - n
      have hwh : w ≤ h := by omega
      let i := w % k
      let j := w / k
      have hi : i < k := Nat.mod_lt w (by omega)
      have hj_mul : j * k ≤ h := by
        have := Nat.div_mul_le_self w k
        dsimp only [j]
        omega
      have hj : j < k := by
        by_contra hge
        push Not at hge
        have : k * k ≤ j * k := Nat.mul_le_mul_right k hge
        omega
      refine ⟨h - i, ?_, h - j * k, ?_, ?_⟩
      · simp only [S₁, R, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        left; right; exact ⟨i, hi, rfl⟩
      · simp only [S₁, R, Rf, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        right; exact ⟨j, ⟨hj, hj_mul⟩, rfl⟩
      · have hsum : k * j + i = w := Nat.div_add_mod w k
        have hcomm : j * k = k * j := Nat.mul_comm j k
        have hi_le : i ≤ h := by omega
        omega
  -- Embed S₁ into ZMod p as B₁, and shift by h + 1 to get B₂
  let B₁ : Finset (ZMod p) := S₁.image (fun a : ℕ => (a : ZMod p))
  let s : ZMod p := ((h + 1 : ℕ) : ZMod p)
  let B₂ : Finset (ZMod p) := B₁.image (fun x => x + s)
  have hB₁_sum : ∀ z : ZMod p, ∃ x ∈ B₁, ∃ y ∈ B₁, x + y = z := by
    intro z
    have hz : z.val ≤ 2 * h := by
      have := z.val_lt
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := hS₁_sum z.val hz
    refine ⟨(a : ZMod p), Finset.mem_image_of_mem _ ha, (b : ZMod p), Finset.mem_image_of_mem _ hb, ?_⟩
    rw [← Nat.cast_add, hab, ZMod.natCast_zmod_val]
  have hB₂_sum : ∀ z : ZMod p, ∃ x ∈ B₂, ∃ y ∈ B₂, x + y = z := by
    intro z
    obtain ⟨x, hx, y, hy, hxy⟩ := hB₁_sum (z - (s + s))
    refine ⟨x + s, Finset.mem_image_of_mem _ hx, y + s, Finset.mem_image_of_mem _ hy, ?_⟩
    calc (x + s) + (y + s) = (x + y) + (s + s) := by abel
      _ = z := by rw [hxy]; abel
  have hB₁_inter_B₂ : ∀ u : ZMod p, u ∈ B₁ → u ∈ B₂ → u = 0 := by
    intro u hu1 hu2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨x, hx, hxs⟩ := Finset.mem_image.mp hu2
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    have ha_le : a ≤ h := hS₁_le_h a ha
    have hb_le : b ≤ h := hS₁_le_h b hb
    have hEq : ((b + (h + 1) : ℕ) : ZMod p) = (a : ZMod p) := by
      simpa [s, Nat.cast_add] using hxs
    by_cases hbh : b < h
    · have hval1 : (((b + (h + 1) : ℕ) : ZMod p)).val = b + (h + 1) :=
        ZMod.val_natCast_of_lt (by omega)
      have hval2 : ((a : ZMod p)).val = a := ZMod.val_natCast_of_lt (by omega)
      have := congrArg ZMod.val hEq
      rw [hval1, hval2] at this
      omega
    · have hbeq : b = h := by omega
      subst hbeq
      have hp_eq : h + (h + 1) = p := by omega
      rw [← hEq, hp_eq, ZMod.natCast_self]
  let A : Finset (ZMod p) := B₁ ∪ B₂
  have h0_mem : (0 : ZMod p) ∈ A := by
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0, by
      simp only [S₁, R, Finset.mem_union, Finset.mem_range]; left; left; left; omega, by simp⟩
  have h1_mem : (1 : ZMod p) ∈ A := by
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨1, by
      simp only [S₁, R, Finset.mem_union, Finset.mem_range]; left; left; left; omega, by simp⟩
  have hneg1_mem : (-1 : ZMod p) ∈ A := by
    apply Finset.mem_union_right
    have hm1_S₁ : h - 1 ∈ S₁ := by
      simp only [S₁, R, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      left; right; exact ⟨1, by omega, rfl⟩
    refine Finset.mem_image.mpr ⟨((h - 1 : ℕ) : ZMod p), Finset.mem_image_of_mem _ hm1_S₁, ?_⟩
    have hsum_nat : (h - 1) + (h + 1) = p - 1 := by omega
    have hcast : ((h - 1 : ℕ) : ZMod p) + s = ((p - 1 : ℕ) : ZMod p) := by
      dsimp only [s]
      rw [← Nat.cast_add, hsum_nat]
    rw [hcast]
    have hp1 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
      rw [h1, ← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hp1
  have h0_ne_1 : (0 : ZMod p) ≠ 1 := by
    intro h01
    have h := congrArg ZMod.val h01
    have hv0 : (0 : ZMod p).val = 0 := ZMod.val_zero
    have hv1 : (1 : ZMod p).val = 1 := by
      have : ((1 : ℕ) : ZMod p).val = 1 := ZMod.val_natCast_of_lt (by omega)
      simpa using this
    omega
  have h0_ne_neg1 : (0 : ZMod p) ≠ -1 := by
    intro h0n
    apply h0_ne_1
    have := congrArg Neg.neg h0n
    simpa using this
  have hA_card_ge2 : 2 ≤ A.card := by
    have hsub : ({(0 : ZMod p), 1} : Finset (ZMod p)) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx']; exact h1_mem
    have hpair : ({(0 : ZMod p), 1} : Finset (ZMod p)).card = 2 := by
      rw [Finset.card_pair h0_ne_1]
    exact hpair ▸ Finset.card_le_card hsub
  have hA_noUnique : HasNoUniqueRepresentation A := by
    unfold HasNoUniqueRepresentation allUniqueSums
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨p₁, p₂⟩, _, _, _, huniq⟩
    by_cases hz0 : z = 0
    · subst hz0
      have h00 := huniq 0 h0_mem 0 h0_mem (by simp)
      have h1n := huniq 1 h1_mem (-1) hneg1_mem (by simp)
      rcases h00 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rcases h1n with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h0_ne_1 (hp1.trans h1.symm)
        · exact h0_ne_1 (hp2.trans h1.symm)
      · rcases h1n with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h0_ne_1 (hp2.trans h1.symm)
        · exact h0_ne_1 (hp1.trans h1.symm)
    · obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hB₁_sum z
      obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ := hB₂_sum z
      have hr₁ := huniq x₁ (Finset.mem_union_left _ hx₁) y₁ (Finset.mem_union_left _ hy₁) hxy₁
      have hr₂ := huniq x₂ (Finset.mem_union_right _ hx₂) y₂ (Finset.mem_union_right _ hy₂) hxy₂
      dsimp only at hr₁ hr₂
      have hx₁_or_y₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2, add_zero] at hxy₁
        exact hz0 hxy₁.symm
      rcases hx₁_or_y₁ with hx₁_ne | hy₁_ne
      · have hx₁_notB₂ : x₁ ∉ B₂ := fun hm => hx₁_ne (hB₁_inter_B₂ x₁ hx₁ hm)
        rcases hr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hx₁_notB₂ (h1 ▸ hx₂)
        · exact hx₁_notB₂ (h2 ▸ hy₂)
        · exact hx₁_notB₂ (h2 ▸ hy₂)
        · exact hx₁_notB₂ (h1 ▸ hx₂)
      · have hy₁_notB₂ : y₁ ∉ B₂ := fun hm => hy₁_ne (hB₁_inter_B₂ y₁ hy₁ hm)
        rcases hr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hy₁_notB₂ (h2 ▸ hy₂)
        · exact hy₁_notB₂ (h1 ▸ hx₂)
        · exact hy₁_notB₂ (h1 ▸ hx₂)
        · exact hy₁_notB₂ (h2 ▸ hy₂)
  have hA_card_le : (A.card : ℝ) ≤ 16 * Real.sqrt (p : ℝ) := by
    have hB₁_le : B₁.card ≤ 4 * k := Finset.card_image_le.trans hS₁_card
    have hB₂_le : B₂.card ≤ 4 * k := Finset.card_image_le.trans hB₁_le
    have hA_nat : A.card ≤ 8 * k := (Finset.card_union_le B₁ B₂).trans (by omega)
    have hA_r : (A.card : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast hA_nat
    have hsqrt_le : (Nat.sqrt h : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have hsq : ((Nat.sqrt h : ℝ)) ^ 2 ≤ (p : ℝ) := by
        have hnat : Nat.sqrt h * Nat.sqrt h ≤ p := (Nat.sqrt_le h).trans (by omega)
        have hr : (Nat.sqrt h : ℝ) * (Nat.sqrt h : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
        nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    have h1_le : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp1
    have hk_r : (k : ℝ) = (Nat.sqrt h : ℝ) + 1 := by simp [k]
    linarith
  exact ⟨A, hA_card_ge2, hA_noUnique, hA_card_le⟩

/-! ### Main Theorem: `green_27.variants.previous_upper` -/

theorem green_27.variants.previous_upper :
    m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, ?_⟩
  have hev : ∀ᶠ p : ℕ in primesAtTop, 11 ≤ p ∧ p.Prime := by
    rw [primesAtTop, Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 11] with p hp11 hp
    exact ⟨hp11, hp⟩
  filter_upwards [hev] with p ⟨hp11, hp⟩
  obtain ⟨A, hA2, hAno, hAcard⟩ := exists_noUniqueRep_card_le hp hp11
  have hm_nonneg : 0 ≤ m p := by
    unfold m
    apply Real.sInf_nonneg
    rintro x ⟨B, _, _, rfl⟩
    exact Nat.cast_nonneg _
  have hm_le : m p ≤ (A.card : ℝ) := by
    unfold m
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro x ⟨B, _, _, rfl⟩
      exact Nat.cast_nonneg _
    · exact ⟨A, hA2, hAno, rfl⟩
  rw [Real.norm_of_nonneg hm_nonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hm_le.trans hAcard

end Green27

end BridgeGreen27

#print axioms BridgeGreen27.Green27.green_27.variants.previous_upper
