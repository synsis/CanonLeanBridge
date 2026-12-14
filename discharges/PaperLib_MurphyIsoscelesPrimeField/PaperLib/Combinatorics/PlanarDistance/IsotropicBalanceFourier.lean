module

public import PaperLib.Combinatorics.PlanarDistance.IsotropicBalance

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Multiplicative Character Fourth-Moment Bound for Isotropic Balance

Proves `PlanarDistance.sum_mIso_sub_muIso_sq_le`: when every isotropic line holds at most `K`
points of `A'`, Parseval on `Fˣ` and the linear-in-`v₀` fourth-moment bound give
`∑_{ℓ ∈ nonIsoLines ι} ∑_{x ∈ lineFinset ℓ} (mIso A' x ℓ - μIso A' x) ^ 2 ≤ 8 * |F| * K * |A'|`.
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence

section MultiplicativeFourthMoment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Discrete-log character family on `Fˣ` via a cyclic generator. -/
private lemma exists_unit_chars :
    ∃ (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ),
      (∀ a : Fˣ, χ ⟨0, Fintype.card_pos⟩ a = 1) ∧
      (∀ j (a b : Fˣ), χ j (a * b) = χ j a * χ j b) ∧
      (∀ j (a : Fˣ), star (χ j a) = χ j a⁻¹) ∧
      (∀ (a : Fˣ), ∑ j : Fin (Fintype.card Fˣ), χ j a =
        if a = 1 then (Fintype.card Fˣ : ℂ) else 0) ∧
      (∀ j₁ j₂ : Fin (Fintype.card Fˣ),
        ∑ lam : Fˣ, star (χ j₁ lam) * χ j₂ lam =
          if j₁ = j₂ then (Fintype.card Fˣ : ℂ) else 0) := by
  classical
  set N := Fintype.card Fˣ with hNdef
  have hNpos : 0 < N := Fintype.card_pos
  have hN0 : N ≠ 0 := hNpos.ne'
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hsurj : ∀ a : Fˣ, ∃ k : Fin N, g ^ k.val = a := fun a ↦ by
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    dsimp only at hm
    refine ⟨⟨m % N, Nat.mod_lt m hNpos⟩, ?_⟩
    rw [← pow_mod_orderOf, hord] at hm
    exact hm
  choose logG hlogG using hsurj
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  let χ : Fin N → Fˣ → ℂ := fun j a ↦ ζ ^ (j.val * (logG a).val)
  have hpow_mod : ∀ m : ℕ, ζ ^ (m % N) = ζ ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hmul : ∀ j (a b : Fˣ), χ j (a * b) = χ j a * χ j b := fun j a b ↦ by
    have hgab : g ^ ((logG a).val + (logG b).val) = g ^ (logG (a * b)).val := by
      rw [pow_add, hlogG a, hlogG b, hlogG (a * b)]
    have hmod : ((logG a).val + (logG b).val) % N = (logG (a * b)).val % N := by
      have hm := pow_eq_pow_iff_modEq.mp hgab
      rw [hord] at hm
      exact hm
    have hmodj : (j.val * (logG (a * b)).val) % N =
        (j.val * ((logG a).val + (logG b).val)) % N := by
      rw [Nat.mul_mod, ← hmod, ← Nat.mul_mod]
    simp only [χ]
    rw [← pow_add, ← mul_add, ← hpow_mod, hmodj, hpow_mod]
  have hstar : ∀ j (a : Fˣ), star (χ j a) = χ j a⁻¹ := fun j a ↦ by
    have hnorm : ‖ζ‖ = 1 := by
      rw [hζdef, show (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I
        by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hnormχ : ‖χ j a‖ = 1 := by simp [χ, hnorm]
    have hstmul : star (χ j a) * χ j a = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hnormχ]; norm_num
    have h1 : χ j a * χ j a⁻¹ = 1 := by
      rw [← hmul, mul_inv_cancel]
      have hlog1 : (logG 1).val = 0 := by
        have h0 : g ^ (logG 1).val = g ^ 0 := by rw [hlogG 1, pow_zero]
        have hm := pow_eq_pow_iff_modEq.mp h0
        rw [hord, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (logG 1).isLt] at hm
        exact hm
      simp [χ, hlog1]
    calc star (χ j a) = star (χ j a) * (χ j a * χ j a⁻¹) := by rw [h1, mul_one]
      _ = (star (χ j a) * χ j a) * χ j a⁻¹ := (mul_assoc _ _ _).symm
      _ = χ j a⁻¹ := by rw [hstmul, one_mul]
  refine ⟨χ, ?_, hmul, hstar, ?_, ?_⟩
  · intro a; simp [χ]
  · intro a
    by_cases ha : a = 1
    · subst ha
      have hlog1 : (logG 1).val = 0 := by
        have h0 : g ^ (logG 1).val = g ^ 0 := by rw [hlogG 1, pow_zero]
        have hm := pow_eq_pow_iff_modEq.mp h0
        rw [hord, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (logG 1).isLt] at hm
        exact hm
      simp [χ, hlog1]
    · simp only [ha, ↓reduceIte]
      have hkpos : 0 < (logG a).val := by
        by_contra h0; push Not at h0
        have hk0 : (logG a).val = 0 := by omega
        apply ha
        rw [← hlogG a, hk0, pow_zero]
      set w : ℂ := ζ ^ (logG a).val
      have hw1 : w ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hkpos.ne' (logG a).isLt
      have hwN : w ^ N = 1 := by
        rw [show w ^ N = (ζ ^ N) ^ (logG a).val by rw [← pow_mul, mul_comm, pow_mul],
          hζ.pow_eq_one, one_pow]
      have hsum_eq : ∑ j : Fin N, χ j a = ∑ j ∈ Finset.range N, w ^ j := by
        dsimp only [χ]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ (j * (logG a).val))]
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [w, ← pow_mul, mul_comm]
      rw [hsum_eq]
      have hgeom : (w - 1) * ∑ j ∈ Finset.range N, w ^ j = 0 := by
        rw [mul_comm, geom_sum_mul, hwN, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw1)
  · intro j₁ j₂
    have hlog1 : (logG 1).val = 0 := by
      have h0 : g ^ (logG 1).val = g ^ 0 := by rw [hlogG 1, pow_zero]
      have hm := pow_eq_pow_iff_modEq.mp h0
      rw [hord, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (logG 1).isLt] at hm
      exact hm
    have hχ1 : ∀ j : Fin N, χ j 1 = 1 := fun j ↦ by simp [χ, hlog1]
    by_cases heq : j₁ = j₂
    · subst heq
      have h1 : ∀ lam : Fˣ, star (χ j₁ lam) * χ j₁ lam = 1 := fun lam ↦ by
        rw [hstar, ← hmul, inv_mul_cancel, hχ1]
      simp only [↓reduceIte]
      rw [sum_congr rfl fun lam _ ↦ h1 lam, sum_const, nsmul_eq_mul, mul_one, card_univ]
    · simp only [heq, ↓reduceIte]
      have hlogg : (logG g).val = 1 % N := by
        have h0 : g ^ (logG g).val = g ^ 1 := by rw [hlogG g, pow_one]
        have hm := pow_eq_pow_iff_modEq.mp h0
        rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (logG g).isLt] at hm
        exact hm
      have hne_g : star (χ j₁ g) * χ j₂ g ≠ 1 := by
        intro h1
        have hχg : ∀ j : Fin N, χ j g = ζ ^ j.val := fun j ↦ by
          simp only [χ, hlogg]
          rw [← hpow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one, hpow_mod]
        have hnorm : ‖ζ ^ j₁.val‖ = 1 := by
          have hnz : ‖ζ‖ = 1 := by
            rw [hζdef, show (2 * Real.pi * Complex.I / (N : ℂ)) =
              ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          simp [hnz]
        have heqz : ζ ^ j₁.val = ζ ^ j₂.val := by
          have hst : ζ ^ j₁.val * star (ζ ^ j₁.val) = 1 := by
            rw [RCLike.star_def, Complex.mul_conj', hnorm]; norm_num
          rw [hχg j₁, hχg j₂] at h1
          calc ζ ^ j₁.val = ζ ^ j₁.val * (star (ζ ^ j₁.val) * ζ ^ j₂.val) := by rw [h1, mul_one]
            _ = (ζ ^ j₁.val * star (ζ ^ j₁.val)) * ζ ^ j₂.val := (mul_assoc _ _ _).symm
            _ = ζ ^ j₂.val := by rw [hst, one_mul]
        exact heq (Fin.ext (hζ.injOn_pow (mem_coe.mpr (mem_range.mpr j₁.isLt))
          (mem_coe.mpr (mem_range.mpr j₂.isLt)) heqz))
      have hshift : (star (χ j₁ g) * χ j₂ g) * ∑ lam : Fˣ, star (χ j₁ lam) * χ j₂ lam =
          ∑ lam : Fˣ, star (χ j₁ lam) * χ j₂ lam := by
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun lam ↦ ?_
        change (star (χ j₁ g) * χ j₂ g) * (star (χ j₁ lam) * χ j₂ lam) =
          star (χ j₁ (lam * g)) * χ j₂ (lam * g)
        rw [hmul, hmul, star_mul]; ring
      have h0 : (star (χ j₁ g) * χ j₂ g - 1) * ∑ lam : Fˣ, star (χ j₁ lam) * χ j₂ lam = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne_g)

/-- Extension of a multiplicative character `χ j : Fˣ → ℂ` to all of `F` by `0 ↦ 0`. -/
private noncomputable def charExt (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ)
    (j : Fin (Fintype.card Fˣ)) (a : F) : ℂ :=
  if h : a = 0 then 0 else χ j (Units.mk0 a h)

private lemma charExt_zero (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ) (j : Fin (Fintype.card Fˣ)) :
    charExt χ j 0 = 0 := by simp [charExt]

private lemma charExt_ne_zero (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ) (j : Fin (Fintype.card Fˣ))
    {a : F} (ha : a ≠ 0) : charExt χ j a = χ j (Units.mk0 a ha) := by simp [charExt, ha]

private lemma charExt_mul (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ)
    (hχmul : ∀ j (a b : Fˣ), χ j (a * b) = χ j a * χ j b)
    (j : Fin (Fintype.card Fˣ)) (a b : F) :
    charExt χ j (a * b) = charExt χ j a * charExt χ j b := by
  by_cases ha : a = 0
  · subst ha; simp [charExt]
  · by_cases hb : b = 0
    · subst hb; simp [charExt]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      rw [charExt_ne_zero _ _ hab, charExt_ne_zero _ _ ha, charExt_ne_zero _ _ hb, ← hχmul]
      congr 1; ext; simp

private lemma charExt_star (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ)
    (hχstar : ∀ j (a : Fˣ), star (χ j a) = χ j a⁻¹)
    (j : Fin (Fintype.card Fˣ)) (a : F) :
    star (charExt χ j a) = charExt χ j a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp [charExt]
  · have hai : a⁻¹ ≠ 0 := inv_ne_zero ha
    rw [charExt_ne_zero _ _ ha, charExt_ne_zero _ _ hai, hχstar]
    congr 1; ext; simp

private lemma sum_charExt_mul_star (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ)
    (hχmul : ∀ j (a b : Fˣ), χ j (a * b) = χ j a * χ j b)
    (hχstar : ∀ j (a : Fˣ), star (χ j a) = χ j a⁻¹)
    (hχorth : ∀ (a : Fˣ), ∑ j : Fin (Fintype.card Fˣ), χ j a =
      if a = 1 then (Fintype.card Fˣ : ℂ) else 0)
    (a b : F) :
    ∑ j : Fin (Fintype.card Fˣ), charExt χ j a * star (charExt χ j b) =
      if a = b ∧ a ≠ 0 then (Fintype.card Fˣ : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [charExt]
  · by_cases hb : b = 0
    · subst hb; simp [charExt, ha]
    · have hterm : ∀ j : Fin (Fintype.card Fˣ),
          charExt χ j a * star (charExt χ j b) =
            χ j (Units.mk0 a ha * (Units.mk0 b hb)⁻¹) := fun j ↦ by
        rw [charExt_ne_zero _ _ ha, charExt_ne_zero _ _ hb, hχstar, ← hχmul]
      simp_rw [hterm, hχorth]
      have heq : Units.mk0 a ha * (Units.mk0 b hb)⁻¹ = 1 ↔ a = b := by
        rw [mul_inv_eq_one, Units.ext_iff]; rfl
      by_cases hab : a = b
      · subst hab; simp [mul_inv_cancel, ha]
      · simp [mt heq.mp hab, hab]

/-- Fourth-moment bound for shifted multiplicative character sums of any subset `R : Finset F`:
`∑_{j ≠ 0} ∑_{v₀ : F} ‖∑_{v ∈ R} charExt χ j (v - v₀)‖ ^ 4 ≤ 8 * |F| * |Fˣ| * |R| ^ 2`. -/
private lemma sum_nonprincipal_char_fourth_moment_le
    (χ : Fin (Fintype.card Fˣ) → Fˣ → ℂ)
    (hχ0 : ∀ a : Fˣ, χ ⟨0, Fintype.card_pos⟩ a = 1)
    (hχmul : ∀ j (a b : Fˣ), χ j (a * b) = χ j a * χ j b)
    (hχstar : ∀ j (a : Fˣ), star (χ j a) = χ j a⁻¹)
    (hχorth : ∀ (a : Fˣ), ∑ j : Fin (Fintype.card Fˣ), χ j a =
      if a = 1 then (Fintype.card Fˣ : ℂ) else 0)
    (R : Finset F) :
    ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        ∑ v₀ : F, ‖∑ v ∈ R, charExt χ j (v - v₀)‖ ^ 4 ≤
      8 * (Fintype.card F : ℝ) * (Fintype.card Fˣ : ℝ) * (R.card : ℝ) ^ 2 := by
  let N := Fintype.card Fˣ
  let q := Fintype.card F
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNq : N + 1 = q := by
    change Fintype.card Fˣ + 1 = Fintype.card F
    rw [Fintype.card_units]
    have := Fintype.one_lt_card (α := F); omega
  -- Step 1: Full fourth moment (including `j = 0`) equals `N * #{(v₀, v₁, v₂, v₃, v₄) ...}`.
  let S (j : Fin N) (v₀ : F) : ℂ := ∑ v ∈ R, charExt χ j (v - v₀)
  have hfull_eq : ∀ v₀ : F,
      ∑ j : Fin N, ‖S j v₀‖ ^ 4 =
        (N : ℝ) * (((R.erase v₀ ×ˢ R.erase v₀) ×ˢ (R.erase v₀ ×ˢ R.erase v₀)).filter fun q4 ↦
          (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card := by
    intro v₀
    have hcomplex :
        (∑ j : Fin N, ((‖S j v₀‖ ^ 4 : ℝ) : ℂ)) =
          (N : ℂ) * (((R.erase v₀ ×ˢ R.erase v₀) ×ˢ (R.erase v₀ ×ˢ R.erase v₀)).filter fun q4 ↦
            (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card := by
      have hterm : ∀ j : Fin N, ((‖S j v₀‖ ^ 4 : ℝ) : ℂ) =
          ∑ q4 ∈ (R ×ˢ R) ×ˢ (R ×ˢ R),
            charExt χ j ((q4.1.1 - v₀) * (q4.1.2 - v₀)) *
              star (charExt χ j ((q4.2.1 - v₀) * (q4.2.2 - v₀))) := fun j ↦ by
        have hsq : ((‖S j v₀‖ ^ 2 : ℝ) : ℂ) = S j v₀ * star (S j v₀) := by
          rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
        have h4 : ((‖S j v₀‖ ^ 4 : ℝ) : ℂ) = (S j v₀ * S j v₀) * star (S j v₀ * S j v₀) := by
          calc ((‖S j v₀‖ ^ 4 : ℝ) : ℂ) = ((‖S j v₀‖ ^ 2 : ℝ) : ℂ) * ((‖S j v₀‖ ^ 2 : ℝ) : ℂ) := by
                push_cast; ring
            _ = (S j v₀ * star (S j v₀)) * (S j v₀ * star (S j v₀)) := by rw [hsq]
            _ = (S j v₀ * S j v₀) * star (S j v₀ * S j v₀) := by rw [star_mul]; ring
        have hSS : S j v₀ * S j v₀ =
            ∑ p ∈ R ×ˢ R, charExt χ j ((p.1 - v₀) * (p.2 - v₀)) := by
          dsimp only [S]
          rw [sum_mul_sum, ← sum_product']
          refine sum_congr rfl fun ⟨v₁, v₂⟩ _ ↦ (charExt_mul χ hχmul j _ _).symm
        rw [h4, hSS, star_sum, sum_mul_sum, ← sum_product']
      simp_rw [hterm]
      rw [sum_comm]
      have horth_sum : ∀ q4 ∈ (R ×ˢ R) ×ˢ (R ×ˢ R),
          ∑ j : Fin N, charExt χ j ((q4.1.1 - v₀) * (q4.1.2 - v₀)) *
              star (charExt χ j ((q4.2.1 - v₀) * (q4.2.2 - v₀))) =
            if (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀) ∧
                (q4.1.1 - v₀) * (q4.1.2 - v₀) ≠ 0 then (N : ℂ) else 0 := fun q4 _ ↦
        sum_charExt_mul_star χ hχmul hχstar hχorth _ _
      rw [sum_congr rfl horth_sum]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext ⟨⟨v₁, v₂⟩, ⟨v₃, v₄⟩⟩
      simp only [mem_filter, mem_product, mem_erase]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, heq, hne⟩
        have h12 : v₁ ≠ v₀ ∧ v₂ ≠ v₀ := by
          have := mul_ne_zero_iff.mp hne
          exact ⟨sub_ne_zero.mp this.1, sub_ne_zero.mp this.2⟩
        have h34 : v₃ ≠ v₀ ∧ v₄ ≠ v₀ := by
          rw [heq] at hne
          have := mul_ne_zero_iff.mp hne
          exact ⟨sub_ne_zero.mp this.1, sub_ne_zero.mp this.2⟩
        exact ⟨⟨⟨⟨h12.1, h1⟩, ⟨h12.2, h2⟩⟩, ⟨⟨h34.1, h3⟩, ⟨h34.2, h4⟩⟩⟩, heq⟩
      · rintro ⟨⟨⟨⟨h1', h1⟩, ⟨h2', h2⟩⟩, ⟨⟨-, h3⟩, ⟨-, h4⟩⟩⟩, heq⟩
        exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, heq, mul_ne_zero (sub_ne_zero.mpr h1') (sub_ne_zero.mpr h2')⟩
    exact_mod_cast hcomplex
  -- Step 2: Count solutions summed over `v₀ : F` by linearity in `v₀`:
  -- at most `2 * q * |R| ^ 2 + |R| ^ 4`.
  have hcount :
      ∑ v₀ : F, (((R.erase v₀ ×ˢ R.erase v₀) ×ˢ (R.erase v₀ ×ˢ R.erase v₀)).filter fun q4 ↦
        (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card ≤
      2 * q * R.card ^ 2 + R.card ^ 4 := by
    have hle_R : ∀ v₀ : F,
        (((R.erase v₀ ×ˢ R.erase v₀) ×ˢ (R.erase v₀ ×ˢ R.erase v₀)).filter fun q4 ↦
          (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card ≤
        (((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun q4 ↦
          (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card := fun v₀ ↦
      card_le_card (filter_subset_filter _
        (product_subset_product (product_subset_product (erase_subset _ _) (erase_subset _ _))
          (product_subset_product (erase_subset _ _) (erase_subset _ _))))
    have hswap :
        ∑ v₀ : F, (((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun q4 ↦
          (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card =
        ∑ q4 ∈ (R ×ˢ R) ×ˢ (R ×ˢ R),
          (Finset.univ.filter fun v₀ : F ↦
            (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card := by
      simp_rw [card_filter]; rw [sum_comm]
    refine (sum_le_sum fun v₀ _ ↦ hle_R v₀).trans ?_
    rw [hswap]
    let Qdiag := ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun q4 ↦
      (q4.1.1 = q4.2.1 ∧ q4.1.2 = q4.2.2) ∨ (q4.1.1 = q4.2.2 ∧ q4.1.2 = q4.2.1)
    let Qoff := ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun q4 ↦
      ¬ ((q4.1.1 = q4.2.1 ∧ q4.1.2 = q4.2.2) ∨ (q4.1.1 = q4.2.2 ∧ q4.1.2 = q4.2.1))
    rw [← sum_filter_add_sum_filter_not ((R ×ˢ R) ×ˢ (R ×ˢ R))
      (fun q4 ↦ (q4.1.1 = q4.2.1 ∧ q4.1.2 = q4.2.2) ∨ (q4.1.1 = q4.2.2 ∧ q4.1.2 = q4.2.1))]
    refine Nat.add_le_add ?_ ?_
    · -- Diagonal `{v₁, v₂} = {v₃, v₄}`: at most `2 * |R| ^ 2` quadruples, each with `≤ q`
      -- values of `v₀`.
      have hdiag_card : Qdiag.card ≤ 2 * R.card ^ 2 := by
        let D1 := (R ×ˢ R).image fun p ↦ ((p.1, p.2), (p.1, p.2))
        let D2 := (R ×ˢ R).image fun p ↦ ((p.1, p.2), (p.2, p.1))
        have hsub : Qdiag ⊆ D1 ∪ D2 := by
          rintro ⟨⟨v₁, v₂⟩, ⟨v₃, v₄⟩⟩ hq
          obtain ⟨hp, hcond⟩ := mem_filter.mp hq
          have h12 := (mem_product.mp hp).1
          dsimp only at hcond
          rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact mem_union_left _ (mem_image.mpr ⟨(v₁, v₂), h12, rfl⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨(v₁, v₂), h12, rfl⟩)
        calc Qdiag.card ≤ (D1 ∪ D2).card := card_le_card hsub
          _ ≤ D1.card + D2.card := card_union_le _ _
          _ ≤ (R ×ˢ R).card + (R ×ˢ R).card := Nat.add_le_add card_image_le card_image_le
          _ = 2 * R.card ^ 2 := by rw [card_product, sq]; ring
      calc ∑ q4 ∈ Qdiag, (Finset.univ.filter fun v₀ : F ↦
              (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card
          ≤ ∑ _q4 ∈ Qdiag, q := sum_le_sum fun _ _ ↦ (card_filter_le _ _).trans (by rw [card_univ])
        _ = Qdiag.card * q := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 * R.card ^ 2) * q := Nat.mul_le_mul_right q hdiag_card
        _ = 2 * q * R.card ^ 2 := by ring
    · -- Off-diagonal `{v₁, v₂} ≠ {v₃, v₄}`: at most `1` value of `v₀` per quadruple!
      have hoff_one : ∀ q4 ∈ Qoff,
          (Finset.univ.filter fun v₀ : F ↦
            (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card ≤ 1 := by
        intro ⟨⟨v₁, v₂⟩, ⟨v₃, v₄⟩⟩ hq
        have hnot := (mem_filter.mp hq).2
        refine card_le_one.mpr fun x hx y hy ↦ ?_
        have hx' := (mem_filter.mp hx).2
        have hy' := (mem_filter.mp hy).2
        have hlin : (v₁ + v₂ - v₃ - v₄) * (x - y) = 0 := by linear_combination hy' - hx'
        rcases mul_eq_zero.mp hlin with hsum0 | hxy
        · exfalso
          have hprod0 : v₁ * v₂ - v₃ * v₄ = 0 := by linear_combination hx' + x * hsum0
          have hfac : (v₁ - v₃) * (v₁ - v₄) = 0 := by linear_combination v₁ * hsum0 - hprod0
          rcases mul_eq_zero.mp hfac with h13 | h14
          · have e13 : v₁ = v₃ := sub_eq_zero.mp h13
            have e24 : v₂ = v₄ := by linear_combination hsum0 - e13
            exact hnot (Or.inl ⟨e13, e24⟩)
          · have e14 : v₁ = v₄ := sub_eq_zero.mp h14
            have e23 : v₂ = v₃ := by linear_combination hsum0 - e14
            exact hnot (Or.inr ⟨e14, e23⟩)
        · exact sub_eq_zero.mp hxy
      calc ∑ q4 ∈ Qoff, (Finset.univ.filter fun v₀ : F ↦
              (q4.1.1 - v₀) * (q4.1.2 - v₀) = (q4.2.1 - v₀) * (q4.2.2 - v₀)).card
          ≤ ∑ _q4 ∈ Qoff, 1 := sum_le_sum hoff_one
        _ = Qoff.card := by simp
        _ ≤ ((R ×ˢ R) ×ˢ (R ×ˢ R)).card := card_filter_le _ _
        _ = R.card ^ 4 := by rw [card_product, card_product]; ring
  -- Step 3: Subtract the principal character `j = 0` (`S 0 v₀ = |(R.erase v₀)|`).
  have hprin : ∑ v₀ : F, ‖S ⟨0, Fintype.card_pos⟩ v₀‖ ^ 4 =
      ((q - R.card : ℕ) : ℝ) * (R.card : ℝ) ^ 4 +
        (R.card : ℝ) * ((R.card - 1 : ℕ) : ℝ) ^ 4 := by
    have hnorm0 : ∀ v₀ : F, ‖S ⟨0, Fintype.card_pos⟩ v₀‖ = ((R.erase v₀).card : ℝ) := fun v₀ ↦ by
      have hsum : S ⟨0, Fintype.card_pos⟩ v₀ = ((R.erase v₀).card : ℂ) := by
        simp only [S]
        rw [← sum_filter_add_sum_filter_not R (fun v ↦ v = v₀)]
        have h1 : ∑ v ∈ R.filter (fun v ↦ v = v₀), charExt χ ⟨0, Fintype.card_pos⟩ (v - v₀) = 0 :=
          sum_eq_zero fun v hv ↦ by rw [(mem_filter.mp hv).2, sub_self, charExt_zero]
        have h2 : R.filter (fun v ↦ ¬ v = v₀) = R.erase v₀ := by
          ext v; simp [mem_erase, and_comm]
        rw [h1, zero_add, h2]
        have hones : ∀ v ∈ R.erase v₀, charExt χ ⟨0, Fintype.card_pos⟩ (v - v₀) = 1 := fun v hv ↦ by
          rw [charExt_ne_zero _ _ (sub_ne_zero.mpr (mem_erase.mp hv).1), hχ0]
        rw [sum_congr rfl hones, sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, Complex.norm_natCast]
    simp_rw [hnorm0]
    rw [← sum_filter_add_sum_filter_not Finset.univ (fun v₀ : F ↦ v₀ ∉ R)]
    have h1 : ∑ v₀ ∈ Finset.univ.filter (fun v₀ : F ↦ v₀ ∉ R), ((R.erase v₀).card : ℝ) ^ 4 =
        ((q - R.card : ℕ) : ℝ) * (R.card : ℝ) ^ 4 := by
      have hcongr : ∀ v₀ ∈ Finset.univ.filter (fun v₀ : F ↦ v₀ ∉ R),
          ((R.erase v₀).card : ℝ) ^ 4 = (R.card : ℝ) ^ 4 := fun v₀ hv ↦ by
        rw [erase_eq_of_notMem (mem_filter.mp hv).2]
      rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun v₀ : F ↦ v₀ ∉ R).card = q - R.card := by
        have := card_sdiff_of_subset (subset_univ R)
        rw [show Finset.univ.filter (fun v₀ : F ↦ v₀ ∉ R) = Finset.univ \ R by ext x; simp,
          this, card_univ]
      rw [hcard]
    have h2 : ∑ v₀ ∈ Finset.univ.filter (fun v₀ : F ↦ ¬ v₀ ∉ R), ((R.erase v₀).card : ℝ) ^ 4 =
        (R.card : ℝ) * ((R.card - 1 : ℕ) : ℝ) ^ 4 := by
      have hf : Finset.univ.filter (fun v₀ : F ↦ ¬ v₀ ∉ R) = R := by ext x; simp
      rw [hf]
      have hcongr : ∀ v₀ ∈ R, ((R.erase v₀).card : ℝ) ^ 4 = ((R.card - 1 : ℕ) : ℝ) ^ 4 :=
        fun v₀ hv ↦ by rw [card_erase_of_mem hv]
      rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
    rw [h1, h2]
  -- Combine full fourth moment minus principal term.
  have hsplit : ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ∑ v₀ : F, ‖S j v₀‖ ^ 4 =
      (∑ v₀ : F, ∑ j : Fin N, ‖S j v₀‖ ^ 4) - ∑ v₀ : F, ‖S ⟨0, Fintype.card_pos⟩ v₀‖ ^ 4 := by
    have hadd := add_sum_erase (s := Finset.univ)
      (f := fun j : Fin N ↦ ∑ v₀ : F, ‖S j v₀‖ ^ 4) (a := ⟨0, Fintype.card_pos⟩) (mem_univ _)
    have hcomm : ∑ j : Fin N, ∑ v₀ : F, ‖S j v₀‖ ^ 4 = ∑ v₀ : F, ∑ j : Fin N, ‖S j v₀‖ ^ 4 :=
      sum_comm
    linarith
  rw [hsplit]
  have hfull_le : ∑ v₀ : F, ∑ j : Fin N, ‖S j v₀‖ ^ 4 ≤
      (N : ℝ) * (2 * (q : ℝ) * (R.card : ℝ) ^ 2 + (R.card : ℝ) ^ 4) := by
    simp_rw [hfull_eq]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    exact_mod_cast hcount
  -- Show `(N : ℝ) * |R| ^ 4 - hprin ≤ 6 * q * N * |R| ^ 2`.
  have hdiff_le : (N : ℝ) * (R.card : ℝ) ^ 4 - ∑ v₀ : F, ‖S ⟨0, Fintype.card_pos⟩ v₀‖ ^ 4 ≤
      6 * (q : ℝ) * (N : ℝ) * (R.card : ℝ) ^ 2 := by
    rw [hprin]
    rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
    · simp [hR0]
    · have hRq : R.card ≤ q := (card_le_univ R).trans_eq rfl
      have hRqR : (R.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hRq
      have hsub1 : ((q - R.card : ℕ) : ℝ) = (q : ℝ) - (R.card : ℝ) := Nat.cast_sub hRq
      have hsub2 : ((R.card - 1 : ℕ) : ℝ) = (R.card : ℝ) - 1 := by
        rw [Nat.cast_sub hRpos, Nat.cast_one]
      have hNR : (N : ℝ) = (q : ℝ) - 1 := by
        have : (N : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hNq
        linarith
      have hqge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
      have hRge1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hRpos
      rw [hsub1, hsub2, hNR]
      -- Expand `(q - 1) r^4 - (q - r) r^4 - r (r - 1)^4 = 3 r^4 - 6 r^3 + 4 r^2 - r ≤ 3 r^4`.
      have halg : ((q : ℝ) - 1) * (R.card : ℝ) ^ 4 -
          (((q : ℝ) - (R.card : ℝ)) * (R.card : ℝ) ^ 4 +
            (R.card : ℝ) * ((R.card : ℝ) - 1) ^ 4) ≤ 3 * (R.card : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((R.card : ℝ) - 1),
          mul_nonneg (sq_nonneg (R.card : ℝ)) (show (0 : ℝ) ≤ (R.card : ℝ) by linarith)]
      have h3r4 : 3 * (R.card : ℝ) ^ 4 ≤ 6 * (q : ℝ) * ((q : ℝ) - 1) * (R.card : ℝ) ^ 2 := by
        have hqN : (q : ℝ) ≤ 2 * ((q : ℝ) - 1) := by linarith
        have hr2q2 : (R.card : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hRqR 2
        calc 3 * (R.card : ℝ) ^ 4
            = 3 * (R.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2 := by ring
          _ ≤ 3 * (q : ℝ) ^ 2 * (R.card : ℝ) ^ 2 := by gcongr
          _ = 3 * (q : ℝ) * (q : ℝ) * (R.card : ℝ) ^ 2 := by ring
          _ ≤ 3 * (q : ℝ) * (2 * ((q : ℝ) - 1)) * (R.card : ℝ) ^ 2 := by gcongr
          _ = 6 * (q : ℝ) * ((q : ℝ) - 1) * (R.card : ℝ) ^ 2 := by ring
      linarith
  nlinarith

/-- **Multiplicative fourth-moment bound for the diagonal balance sum `D`**:
when every isotropic line holds at most `K` points of `A'`,
`∑_{ℓ ∈ nonIsoLines ι} ∑_{x ∈ lineFinset ℓ} (mIso A' x ℓ - μIso A' x) ^ 2 ≤ 8 * |F| * K * |A'|`. -/
theorem sum_mIso_sub_muIso_sq_le (h2 : (2 : F) ≠ 0) {ι : F} (hι : ι ^ 2 = -1)
    (A' : Finset (F × F)) (K : ℕ)
    (hU : ∀ u₀ : F, (A'.filter fun p ↦ isoU ι p = u₀).card ≤ K)
    (hV : ∀ v₀ : F, (A'.filter fun p ↦ isoV ι p = v₀).card ≤ K) :
    ∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ lineFinset ℓ, ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 ≤
      8 * (Fintype.card F : ℝ) * (K : ℝ) * (A'.card : ℝ) := by
  classical
  let N := Fintype.card Fˣ
  let q := Fintype.card F
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNR : (N : ℝ) = (q : ℝ) - 1 := by
    have h1 : N + 1 = q := by
      change Fintype.card Fˣ + 1 = Fintype.card F
      rw [Fintype.card_units]
      have := Fintype.one_lt_card (α := F); omega
    have h2' : (N : ℝ) + 1 = (q : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨χ, hχ0, hχmul, hχstar, hχorth, hχdual⟩ := exists_unit_chars (F := F)
  -- Swap the outer sum over `ℓ ∈ nonIsoLines ι` and `x ∈ lineFinset ℓ`
  -- to `x : F × F` and `lam : Fˣ`.
  have hswap :
      ∑ ℓ ∈ nonIsoLines ι, ∑ x ∈ lineFinset ℓ, ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 =
        ∑ x : F × F, ∑ lam : Fˣ,
          ((mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) - μIso ι A' x) ^ 2 := by
    have h1 : ∀ ℓ ∈ nonIsoLines ι,
        ∑ x ∈ lineFinset ℓ, ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 =
          ∑ x : F × F, if ℓ.mem x then ((mIso h2 hι A' x ℓ : ℝ) - μIso ι A' x) ^ 2 else 0 :=
      fun ℓ _ ↦ by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp [mem_lineFinset_iff]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, ← image_nonIsoLineAt_eq h2 hι x,
      sum_image (fun a _ b _ h ↦ nonIsoLineAt_injective h2 hι x h)]
  rw [hswap]
  -- Define coordinate projections `Rset u₀` and `Cset v₀`.
  let Rset (u₀ : F) : Finset F := (A'.filter fun a ↦ isoU ι a = u₀).image (isoV ι)
  let Cset (v₀ : F) : Finset F := (A'.filter fun b ↦ isoV ι b = v₀).image (isoU ι)
  have hRcard : ∀ u₀ : F, (Rset u₀).card = (A'.filter fun a ↦ isoU ι a = u₀).card := fun u₀ ↦
    card_image_of_injOn fun a ha b hb h ↦
      (isoEquiv h2 hι).injective (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h)
  have hCcard : ∀ v₀ : F, (Cset v₀).card = (A'.filter fun b ↦ isoV ι b = v₀).card := fun v₀ ↦
    card_image_of_injOn fun a ha b hb h ↦
      (isoEquiv h2 hι).injective (Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  -- Exact identification of `mIso A' x (nonIsoLineAt ι x lam)` via `Rset` and `Cset`.
  have hm_eq : ∀ (x : F × F) (lam : Fˣ),
      mIso h2 hι A' x (nonIsoLineAt ι x lam) =
        ((Rset (isoU ι x) ×ˢ Cset (isoV ι x)).filter fun p ↦
          p.1 - isoV ι x = (lam : F) * (p.2 - isoU ι x) ∧ p.1 ≠ isoV ι x).card := by
    intro x lam
    unfold mIso
    refine Finset.card_bij (fun p _ ↦ (isoV ι p.1, isoU ι p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨hprod, hnorm, hbis, hg1⟩ := mem_filter.mp hp
      obtain ⟨haA, hbA⟩ := mem_product.mp hprod
      have hua : isoU ι a = isoU ι x := by
        have := congrArg (isoU ι) hg1; simpa [g1Iso] using this
      have hvb : isoV ι b = isoV ι x := by
        have := congrArg (isoV ι) hg1; simpa [g1Iso] using this
      have hne_v : isoV ι a ≠ isoV ι x := by
        intro h0; apply hnorm
        rw [planarNormSq_sub_eq_iso hι, hvb, h0, sub_self, mul_zero]
      have hne_u : isoU ι b ≠ isoU ι x := by
        intro h0; apply hnorm
        rw [planarNormSq_sub_eq_iso hι, hua, h0, sub_self, zero_mul]
      -- The midpoint `m = (a + b) / 2` lies on `perpendicularBisector a b = nonIsoLineAt ι x lam`.
      have hmid_mem : (nonIsoLineAt ι x lam).mem ((2 : F)⁻¹ • (a + b)) := by
        rw [← hbis, mem_perpendicularBisector_iff h2
          (fun h ↦ hnorm (by rw [h, sub_self, planarNormSq_zero]))]
        simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp [h2]; ring
      rw [mem_nonIsoLineAt_iff h2 hι] at hmid_mem
      have hmid_u : isoU ι ((2 : F)⁻¹ • (a + b)) = (2 : F)⁻¹ * (isoU ι a + isoU ι b) := by
        simp only [isoU, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      have hmid_v : isoV ι ((2 : F)⁻¹ • (a + b)) = (2 : F)⁻¹ * (isoV ι a + isoV ι b) := by
        simp only [isoV, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hmid_u, hmid_v, hua, hvb] at hmid_mem
      have hratio : isoV ι a - isoV ι x = (lam : F) * (isoU ι b - isoU ι x) := by
        have h2m : 2 * ((2 : F)⁻¹ * (isoV ι a + isoV ι x) - isoV ι x) =
            2 * ((lam : F) * ((2 : F)⁻¹ * (isoU ι x + isoU ι b) - isoU ι x)) :=
          congrArg (2 * ·) hmid_mem
        field_simp [h2] at h2m
        linear_combination h2m
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨haA, hua⟩),
        mem_image_of_mem _ (mem_filter.mpr ⟨hbA, hvb⟩)⟩, hratio, hne_v⟩
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2' heq
      have hg1 := (mem_filter.mp h1).2.2.2
      have hg2 := (mem_filter.mp h2').2.2.2
      have hua1 : isoU ι a₁ = isoU ι x := by simpa [g1Iso] using congrArg (isoU ι) hg1
      have hvb1 : isoV ι b₁ = isoV ι x := by simpa [g1Iso] using congrArg (isoV ι) hg1
      have hua2 : isoU ι a₂ = isoU ι x := by simpa [g1Iso] using congrArg (isoU ι) hg2
      have hvb2 : isoV ι b₂ = isoV ι x := by simpa [g1Iso] using congrArg (isoV ι) hg2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext
        ((isoEquiv h2 hι).injective (Prod.ext (hua1.trans hua2.symm) heq.1))
        ((isoEquiv h2 hι).injective (Prod.ext heq.2 (hvb1.trans hvb2.symm)))
    · rintro ⟨va, ub⟩ hp
      obtain ⟨hprod, hratio, hne_v⟩ := mem_filter.mp hp
      obtain ⟨hva, hub⟩ := mem_product.mp hprod
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hva
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hub
      obtain ⟨haA, hua⟩ := mem_filter.mp ha
      obtain ⟨hbA, hvb⟩ := mem_filter.mp hb
      have hne_u : isoU ι b ≠ isoU ι x := by
        intro h0
        rw [h0, sub_self, mul_zero] at hratio
        exact hne_v (sub_eq_zero.mp hratio)
      have hnorm : planarNormSq (a - b) ≠ 0 := by
        rw [planarNormSq_sub_eq_iso hι, hua, hvb]
        exact mul_ne_zero (sub_ne_zero.mpr hne_u.symm) (sub_ne_zero.mpr hne_v)
      have hab_ne : a ≠ b := fun h ↦ hnorm (by rw [h, sub_self, planarNormSq_zero])
      have hg1 : g1Iso h2 hι a b = x :=
        (isoEquiv h2 hι).injective (by
          rw [g1Iso, (isoEquiv h2 hι).apply_symm_apply]
          exact Prod.ext hua hvb)
      -- Show `perpendicularBisector a b = nonIsoLineAt ι x lam` by checking two distinct points:
      -- `x` and `m = (a + b) / 2`.
      have hx_bis : (perpendicularBisector a b).mem x := by
        rw [← hg1]; exact mem_perpendicularBisector_g1Iso h2 hι hnorm
      have hx_line : (nonIsoLineAt ι x lam).mem x :=
        (mem_nonIsoLineAt_iff h2 hι x x lam).mpr (by simp)
      let m := (2 : F)⁻¹ • (a + b)
      have hm_ne : m ≠ x := by
        intro hmx
        have hmu : isoU ι m = isoU ι x := congrArg (isoU ι) hmx
        have hmu' : (2 : F)⁻¹ * (isoU ι a + isoU ι b) = isoU ι x := by
          simp only [m, isoU, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul] at hmu ⊢
          linear_combination hmu
        rw [hua] at hmu'
        apply hne_u
        field_simp [h2] at hmu'
        linear_combination hmu'
      have hm_bis : (perpendicularBisector a b).mem m := by
        rw [mem_perpendicularBisector_iff h2 hab_ne]
        simp only [m, planarNormSq_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp [h2]; ring
      have hm_line : (nonIsoLineAt ι x lam).mem m := by
        rw [mem_nonIsoLineAt_iff h2 hι]
        have hmu : isoU ι m = (2 : F)⁻¹ * (isoU ι x + isoU ι b) := by
          rw [← hua]
          simp only [m, isoU, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul]; ring
        have hmv : isoV ι m = (2 : F)⁻¹ * (isoV ι a + isoV ι x) := by
          rw [← hvb]
          simp only [m, isoV, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul]; ring
        rw [hmu, hmv]
        field_simp [h2]
        linear_combination hratio
      have hbis : perpendicularBisector a b = nonIsoLineAt ι x lam :=
        eq_of_mem_of_mem_of_ne hm_ne hm_bis hx_bis hm_line hx_line
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨haA, hbA⟩, hnorm, hbis, hg1⟩, rfl⟩
  -- Parseval on `Fˣ` at each fixed `x : F × F`.
  let SR (u₀ v₀ : F) (j : Fin N) : ℂ := ∑ v ∈ Rset u₀, charExt χ j (v - v₀)
  let SC (u₀ v₀ : F) (j : Fin N) : ℂ := ∑ u ∈ Cset v₀, charExt χ j (u - u₀)
  have hparseval : ∀ x : F × F,
      ∑ lam : Fˣ, ((mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) - μIso ι A' x) ^ 2 =
        (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          ‖SR (isoU ι x) (isoV ι x) j‖ ^ 2 * ‖SC (isoU ι x) (isoV ι x) j‖ ^ 2 := by
    intro x
    set u₀ := isoU ι x
    set v₀ := isoV ι x
    have hRoff : (rowOff ι A' x).card = ((Rset u₀).erase v₀).card := by
      refine Finset.card_bij (fun a _ ↦ isoV ι a) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haA, hua, hax⟩ := mem_filter.mp ha
        refine mem_erase.mpr ⟨fun hv ↦ hax ((isoEquiv h2 hι).injective (Prod.ext hua hv)),
          mem_image_of_mem _ (mem_filter.mpr ⟨haA, hua⟩)⟩
      · intro a₁ h1 a₂ h2' hv
        exact (isoEquiv h2 hι).injective
          (Prod.ext ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2').2.1.symm) hv)
      · intro va hva
        obtain ⟨hne, hmem⟩ := mem_erase.mp hva
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hmem
        obtain ⟨haA, hua⟩ := mem_filter.mp ha
        exact ⟨a, mem_filter.mpr ⟨haA, hua, fun hax ↦ hne (congrArg (isoV ι) hax)⟩, rfl⟩
    have hCoff : (colOff ι A' x).card = ((Cset v₀).erase u₀).card := by
      refine Finset.card_bij (fun b _ ↦ isoU ι b) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbA, hvb, hbx⟩ := mem_filter.mp hb
        refine mem_erase.mpr ⟨fun hu ↦ hbx ((isoEquiv h2 hι).injective (Prod.ext hu hvb)),
          mem_image_of_mem _ (mem_filter.mpr ⟨hbA, hvb⟩)⟩
      · intro b₁ h1 b₂ h2' hu
        exact (isoEquiv h2 hι).injective
          (Prod.ext hu ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2').2.1.symm))
      · intro ub hub
        obtain ⟨hne, hmem⟩ := mem_erase.mp hub
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hmem
        obtain ⟨hbA, hvb⟩ := mem_filter.mp hb
        exact ⟨b, mem_filter.mpr ⟨hbA, hvb, fun hbx ↦ hne (congrArg (isoU ι) hbx)⟩, rfl⟩
    have hSR0 : SR u₀ v₀ ⟨0, Fintype.card_pos⟩ = (((rowOff ι A' x).card : ℝ) : ℂ) := by
      rw [hRoff]
      simp only [SR]
      rw [← sum_filter_add_sum_filter_not (Rset u₀) (fun v ↦ v = v₀)]
      have h1 : ∑ v ∈ (Rset u₀).filter (fun v ↦ v = v₀),
          charExt χ ⟨0, Fintype.card_pos⟩ (v - v₀) = 0 :=
        sum_eq_zero fun v hv ↦ by rw [(mem_filter.mp hv).2, sub_self, charExt_zero]
      have h2' : (Rset u₀).filter (fun v ↦ ¬ v = v₀) = (Rset u₀).erase v₀ := by
        ext v; simp [mem_erase, and_comm]
      rw [h1, zero_add, h2']
      have hones : ∀ v ∈ (Rset u₀).erase v₀, charExt χ ⟨0, Fintype.card_pos⟩ (v - v₀) = 1 :=
        fun v hv ↦ by rw [charExt_ne_zero _ _ (sub_ne_zero.mpr (mem_erase.mp hv).1), hχ0]
      rw [sum_congr rfl hones, sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    have hSC0 : SC u₀ v₀ ⟨0, Fintype.card_pos⟩ = (((colOff ι A' x).card : ℝ) : ℂ) := by
      rw [hCoff]
      simp only [SC]
      rw [← sum_filter_add_sum_filter_not (Cset v₀) (fun u ↦ u = u₀)]
      have h1 : ∑ u ∈ (Cset v₀).filter (fun u ↦ u = u₀),
          charExt χ ⟨0, Fintype.card_pos⟩ (u - u₀) = 0 :=
        sum_eq_zero fun u hu ↦ by rw [(mem_filter.mp hu).2, sub_self, charExt_zero]
      have h2' : (Cset v₀).filter (fun u ↦ ¬ u = u₀) = (Cset v₀).erase u₀ := by
        ext u; simp [mem_erase, and_comm]
      rw [h1, zero_add, h2']
      have hones : ∀ u ∈ (Cset v₀).erase u₀, charExt χ ⟨0, Fintype.card_pos⟩ (u - u₀) = 1 :=
        fun u hu ↦ by rw [charExt_ne_zero _ _ (sub_ne_zero.mpr (mem_erase.mp hu).1), hχ0]
      rw [sum_congr rfl hones, sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    -- Fourier expansion of `m(x, lam) - μ(x)`.
    have hdiff_fourier : ∀ lam : Fˣ,
        (((mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) - μIso ι A' x : ℝ) : ℂ) =
          (1 / (N : ℂ)) * ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
            SR u₀ v₀ j * star (SC u₀ v₀ j) * star (χ j lam) := by
      intro lam
      have hfull : ((mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) : ℂ) =
          (1 / (N : ℂ)) * ∑ j : Fin N, SR u₀ v₀ j * star (SC u₀ v₀ j) * star (χ j lam) := by
        rw [hm_eq x lam, Complex.ofReal_natCast]
        have hsum :
            ∑ j : Fin N, SR u₀ v₀ j * star (SC u₀ v₀ j) * star (χ j lam) =
              (N : ℂ) * (((Rset u₀ ×ˢ Cset v₀).filter fun p ↦
                p.1 - v₀ = (lam : F) * (p.2 - u₀) ∧ p.1 ≠ v₀).card : ℂ) := by
          have hexp : ∀ j : Fin N,
              SR u₀ v₀ j * star (SC u₀ v₀ j) * star (χ j lam) =
                ∑ p ∈ Rset u₀ ×ˢ Cset v₀,
                  charExt χ j (p.1 - v₀) * star (charExt χ j ((lam : F) * (p.2 - u₀))) := fun j ↦ by
            have h1 : SR u₀ v₀ j * star (SC u₀ v₀ j) =
                ∑ p ∈ Rset u₀ ×ˢ Cset v₀,
                  charExt χ j (p.1 - v₀) * star (charExt χ j (p.2 - u₀)) := by
              dsimp only [SR, SC]
              rw [star_sum, sum_mul_sum, ← sum_product']
            rw [h1, sum_mul]
            refine sum_congr rfl fun ⟨va, ub⟩ _ ↦ ?_
            have hmk : Units.mk0 (lam : F) lam.ne_zero = lam := Units.ext rfl
            rw [charExt_mul χ hχmul, charExt_ne_zero _ _ lam.ne_zero, hmk, star_mul]
            ring
          simp_rw [hexp]
          rw [sum_comm]
          have horth_sum : ∀ p ∈ Rset u₀ ×ˢ Cset v₀,
              ∑ j : Fin N, charExt χ j (p.1 - v₀) * star (charExt χ j ((lam : F) * (p.2 - u₀))) =
                if p.1 - v₀ = (lam : F) * (p.2 - u₀) ∧ p.1 - v₀ ≠ 0 then (N : ℂ) else 0 :=
            fun p _ ↦ sum_charExt_mul_star χ hχmul hχstar hχorth _ _
          rw [sum_congr rfl horth_sum]
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext ⟨va, ub⟩
          simp only [mem_filter, sub_ne_zero]
        rw [hsum, one_div, inv_mul_cancel_left₀ (by exact_mod_cast hNpos.ne')]
      have hadd := add_sum_erase (s := Finset.univ)
        (f := fun j : Fin N ↦ SR u₀ v₀ j * star (SC u₀ v₀ j) * star (χ j lam))
        (a := ⟨0, Fintype.card_pos⟩) (mem_univ _)
      rw [Complex.ofReal_sub, hfull, ← hadd, mul_add]
      have h0term : (1 / (N : ℂ)) * (SR u₀ v₀ ⟨0, Fintype.card_pos⟩ *
          star (SC u₀ v₀ ⟨0, Fintype.card_pos⟩) * star (χ ⟨0, Fintype.card_pos⟩ lam)) =
          (μIso ι A' x : ℂ) := by
        rw [hSR0, hSC0, hχ0, star_one, mul_one, RCLike.star_def, Complex.conj_ofReal]
        have hμeq : μIso ι A' x =
            ((rowOff ι A' x).card : ℝ) * ((colOff ι A' x).card : ℝ) / (N : ℝ) := by
          dsimp only [μIso]; rw [show (Fintype.card F : ℝ) - 1 = (N : ℝ) from hNR.symm]
        rw [hμeq]
        push_cast; ring
      rw [h0term]; ring
    -- Sum `‖diff(lam)‖ ^ 2` over `lam : Fˣ` and apply character orthogonality.
    have hcomplex :
        (∑ lam : Fˣ,
          (((((mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) - μIso ι A' x) ^ 2 : ℝ) : ℂ))) =
          ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
            ‖SR u₀ v₀ j‖ ^ 2 * ‖SC u₀ v₀ j‖ ^ 2 : ℝ) := by
      let c (j : Fin N) : ℂ := SR u₀ v₀ j * star (SC u₀ v₀ j)
      have hsq : ∀ lam : Fˣ,
          ((((mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) - μIso ι A' x) ^ 2 : ℝ) : ℂ) =
            (1 / (N : ℂ)) * (1 / (N : ℂ)) *
              ∑ j₁ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
                ∑ j₂ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
                  c j₁ * star (c j₂) * (star (χ j₁ lam) * χ j₂ lam) := fun lam ↦ by
        set d : ℝ := (mIso h2 hι A' x (nonIsoLineAt ι x lam) : ℝ) - μIso ι A' x
        have hd : ((d ^ 2 : ℝ) : ℂ) = (d : ℂ) * star (d : ℂ) := by
          rw [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
        rw [hd, hdiff_fourier lam, star_mul, star_sum]
        have hstarN : star (1 / (N : ℂ)) = 1 / (N : ℂ) := by
          rw [RCLike.star_def]; simp
        rw [hstarN, mul_comm (∑ x ∈ _, _) (1 / (N : ℂ))]
        have hprod :
            ((1 / (N : ℂ)) * ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, c j * star (χ j lam)) *
            ((1 / (N : ℂ)) * ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
              star (c j * star (χ j lam))) =
            (1 / (N : ℂ)) * (1 / (N : ℂ)) *
              ∑ j₁ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
                ∑ j₂ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
                  c j₁ * star (c j₂) * (star (χ j₁ lam) * χ j₂ lam) := by
          rw [mul_mul_mul_comm, sum_mul]
          congr 1
          refine sum_congr rfl fun j₁ _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun j₂ _ ↦ ?_
          rw [star_mul, star_star]; ring
        exact hprod
      simp_rw [hsq]
      rw [← mul_sum, sum_comm]
      have hinner : ∀ j₁ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          ∑ lam : Fˣ, ∑ j₂ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
            c j₁ * star (c j₂) * (star (χ j₁ lam) * χ j₂ lam) =
          (N : ℂ) * (c j₁ * star (c j₁)) := fun j₁ hj₁ ↦ by
        rw [sum_comm]
        have hstep : ∀ j₂ ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
            ∑ lam : Fˣ, c j₁ * star (c j₂) * (star (χ j₁ lam) * χ j₂ lam) =
              if j₁ = j₂ then (N : ℂ) * (c j₁ * star (c j₁)) else 0 := fun j₂ _ ↦ by
          rw [← mul_sum, hχdual j₁ j₂]
          by_cases heq : j₁ = j₂
          · subst heq; simp only [↓reduceIte]; change c j₁ * star (c j₁) * (N : ℂ) = _; ring
          · simp [heq]
        rw [sum_congr rfl hstep, sum_ite_eq]
        simp only [hj₁, ↓reduceIte]
      rw [sum_congr rfl hinner, ← mul_sum]
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have hcancel : (1 / (N : ℂ)) * (1 / (N : ℂ)) * ((N : ℂ) *
          ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, c j * star (c j)) =
          (1 / (N : ℂ)) * ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, c j * star (c j) := by
        field_simp [hNne]
      rw [hcancel]
      push_cast
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      have hnorm_mul : ∀ z : ℂ, z * star z = ((‖z‖ : ℂ) ^ 2) := fun z ↦ by
        rw [RCLike.star_def, Complex.mul_conj']
      calc c j * star (c j)
          = (SR u₀ v₀ j * star (SR u₀ v₀ j)) * (SC u₀ v₀ j * star (SC u₀ v₀ j)) := by
            simp only [c, star_mul, star_star]; ring
        _ = ((‖SR u₀ v₀ j‖ : ℂ) ^ 2) * ((‖SC u₀ v₀ j‖ : ℂ) ^ 2) := by
            rw [hnorm_mul, hnorm_mul]
    exact_mod_cast hcomplex
  -- Sum over `x : F × F` (re-indexed by `(u₀, v₀) = isoEquiv x`) and apply Cauchy–Schwarz.
  simp_rw [hparseval]
  rw [← mul_sum]
  let gIso : F × F → ℝ := fun p ↦
    ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ‖SR p.1 p.2 j‖ ^ 2 * ‖SC p.1 p.2 j‖ ^ 2
  have hcomp :
      (∑ x : F × F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        ‖SR (isoU ι x) (isoV ι x) j‖ ^ 2 * ‖SC (isoU ι x) (isoV ι x) j‖ ^ 2) =
      ∑ p : F × F, gIso p := (isoEquiv h2 hι).sum_comp gIso
  rw [hcomp]
  dsimp only [gIso]
  rw [← sum_product']
  let idx := (Finset.univ : Finset (F × F)) ×ˢ (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin N))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt idx
    (fun z ↦ ‖SR z.1.1 z.1.2 z.2‖ ^ 2) (fun z ↦ ‖SC z.1.1 z.1.2 z.2‖ ^ 2)
  have hSR4 : ∑ z ∈ idx, (‖SR z.1.1 z.1.2 z.2‖ ^ 2) ^ 2 ≤
      8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ) := by
    have hpow : ∀ z ∈ idx, (‖SR z.1.1 z.1.2 z.2‖ ^ 2) ^ 2 = ‖SR z.1.1 z.1.2 z.2‖ ^ 4 :=
      fun _ _ ↦ by ring
    rw [sum_congr rfl hpow]
    simp only [idx, sum_product, Fintype.sum_prod_type]
    have hswap1 :
        ∑ u₀ : F, ∑ v₀ : F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ‖SR u₀ v₀ j‖ ^ 4 =
        ∑ u₀ : F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ∑ v₀ : F, ‖SR u₀ v₀ j‖ ^ 4 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hswap1]
    calc ∑ u₀ : F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ∑ v₀ : F, ‖SR u₀ v₀ j‖ ^ 4
        ≤ ∑ u₀ : F, 8 * (q : ℝ) * (N : ℝ) * ((Rset u₀).card : ℝ) ^ 2 :=
          sum_le_sum fun u₀ _ ↦
            sum_nonprincipal_char_fourth_moment_le χ hχ0 hχmul hχstar hχorth (Rset u₀)
      _ = 8 * (q : ℝ) * (N : ℝ) * ∑ u₀ : F, ((Rset u₀).card : ℝ) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ 8 * (q : ℝ) * (N : ℝ) * ((K : ℝ) * (A'.card : ℝ)) := by
          gcongr
          have hnat : ∑ u₀ : F, (Rset u₀).card ^ 2 ≤ K * A'.card := by
            calc ∑ u₀ : F, (Rset u₀).card ^ 2
                = ∑ u₀ : F, (Rset u₀).card * (Rset u₀).card := sum_congr rfl fun _ _ ↦ sq _
              _ ≤ ∑ u₀ : F, K * (A'.filter fun a ↦ isoU ι a = u₀).card :=
                  sum_le_sum fun u₀ _ ↦ by
                    rw [hRcard u₀]; exact Nat.mul_le_mul_right _ (hU u₀)
              _ = K * ∑ u₀ : F, (A'.filter fun a ↦ isoU ι a = u₀).card := (mul_sum _ _ _).symm
              _ = K * A'.card := by
                  rw [← card_eq_sum_card_fiberwise (f := isoU ι) (fun _ _ ↦ mem_univ _)]
          exact_mod_cast hnat
      _ = 8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ) := by ring
  have hSC4 : ∑ z ∈ idx, (‖SC z.1.1 z.1.2 z.2‖ ^ 2) ^ 2 ≤
      8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ) := by
    have hpow : ∀ z ∈ idx, (‖SC z.1.1 z.1.2 z.2‖ ^ 2) ^ 2 = ‖SC z.1.1 z.1.2 z.2‖ ^ 4 :=
      fun _ _ ↦ by ring
    rw [sum_congr rfl hpow]
    simp only [idx, sum_product, Fintype.sum_prod_type]
    rw [sum_comm]
    have hswap1 :
        ∑ v₀ : F, ∑ u₀ : F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ‖SC u₀ v₀ j‖ ^ 4 =
        ∑ v₀ : F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ∑ u₀ : F, ‖SC u₀ v₀ j‖ ^ 4 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hswap1]
    calc ∑ v₀ : F, ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, ∑ u₀ : F, ‖SC u₀ v₀ j‖ ^ 4
        ≤ ∑ v₀ : F, 8 * (q : ℝ) * (N : ℝ) * ((Cset v₀).card : ℝ) ^ 2 :=
          sum_le_sum fun v₀ _ ↦
            sum_nonprincipal_char_fourth_moment_le χ hχ0 hχmul hχstar hχorth (Cset v₀)
      _ = 8 * (q : ℝ) * (N : ℝ) * ∑ v₀ : F, ((Cset v₀).card : ℝ) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ 8 * (q : ℝ) * (N : ℝ) * ((K : ℝ) * (A'.card : ℝ)) := by
          gcongr
          have hnat : ∑ v₀ : F, (Cset v₀).card ^ 2 ≤ K * A'.card := by
            calc ∑ v₀ : F, (Cset v₀).card ^ 2
                = ∑ v₀ : F, (Cset v₀).card * (Cset v₀).card := sum_congr rfl fun _ _ ↦ sq _
              _ ≤ ∑ v₀ : F, K * (A'.filter fun b ↦ isoV ι b = v₀).card :=
                  sum_le_sum fun v₀ _ ↦ by
                    rw [hCcard v₀]; exact Nat.mul_le_mul_right _ (hV v₀)
              _ = K * ∑ v₀ : F, (A'.filter fun b ↦ isoV ι b = v₀).card := (mul_sum _ _ _).symm
              _ = K * A'.card := by
                  rw [← card_eq_sum_card_fiberwise (f := isoV ι) (fun _ _ ↦ mem_univ _)]
          exact_mod_cast hnat
      _ = 8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ) := by ring
  have hB : 0 ≤ 8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ) := by positivity
  calc (1 / (N : ℝ)) * ∑ z ∈ idx, ‖SR z.1.1 z.1.2 z.2‖ ^ 2 * ‖SC z.1.1 z.1.2 z.2‖ ^ 2
      ≤ (1 / (N : ℝ)) *
          (Real.sqrt (∑ z ∈ idx, (‖SR z.1.1 z.1.2 z.2‖ ^ 2) ^ 2) *
           Real.sqrt (∑ z ∈ idx, (‖SC z.1.1 z.1.2 z.2‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (1 / (N : ℝ)) *
          (Real.sqrt (8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ)) *
           Real.sqrt (8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ))) := by
        gcongr
    _ = (1 / (N : ℝ)) * (8 * (q : ℝ) * (N : ℝ) * (K : ℝ) * (A'.card : ℝ)) := by
        rw [Real.mul_self_sqrt hB]
    _ = 8 * (q : ℝ) * (K : ℝ) * (A'.card : ℝ) := by
        field_simp [hNpos.ne']

end MultiplicativeFourthMoment

end PlanarDistance
