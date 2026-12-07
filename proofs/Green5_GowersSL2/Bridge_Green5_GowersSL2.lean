import PaperLib.GroupTheory.Finite.QuasirandomConvolution

/-!
# Bridge: `FormalConjectures/GreensOpenProblems/5.lean` (`green_5.variants.gowers_sl_two`)

Proves `Green5.green_5.variants.gowers_sl_two` (Gowers 2008: there exists $C > 0$ such that for
every prime $p$, every product-free subset $S \subseteq \mathrm{SL}_2(\mathbb{F}_p)$ satisfies
$|S| \le C |\mathrm{SL}_2(\mathbb{F}_p)|^{8/9}$) from
`PaperLib.Matrix.SpecialLinearGroup.mul_mul_eq_univ_of_ncard_gt` in
`google-deepmind/formal-papers` (`PaperLib.GroupTheory.Finite.QuasirandomConvolution`, rev `v4.36.0`).
-/

open scoped MatrixGroups Pointwise

/-- Verbatim `FormalConjectures` definition of `IsProductFree`. -/
def IsProductFree {M : Type*} [Mul M] (S : Set M) : Prop := Disjoint (S * S) S

local notation "SL₂" p => SL(2, ZMod p)

namespace Green5

private lemma card_sl2_le_cube (p : ℕ) [Fact p.Prime] :
    Fintype.card (SL₂ p) ≤ p ^ 3 := by
  classical
  let S₀ : Finset (SL₂ p) := Finset.univ.filter fun A ↦ A.1 0 0 = 0
  let S₁ : Finset (SL₂ p) := Finset.univ.filter fun A ↦ A.1 0 0 ≠ 0
  have hsplit : Fintype.card (SL₂ p) = S₀.card + S₁.card := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (fun A : SL₂ p ↦ A.1 0 0 = 0)]
  -- Bound `S₀.card ≤ p ^ 2` via `A ↦ (A.1 0 1, A.1 1 1)`.
  have hS₀_le : S₀.card ≤ p * p := by
    let φ₀ : (SL₂ p) → ZMod p × ZMod p := fun A ↦ (A.1 0 1, A.1 1 1)
    have hinj₀ : Set.InjOn φ₀ (S₀ : Set (SL₂ p)) := by
      intro A hA B hB hEq
      have hA0 : A.1 0 0 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hB0 : B.1 0 0 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      obtain ⟨h01, h11⟩ := Prod.mk.inj hEq
      have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact A.2
      have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact B.2
      rw [hA0, zero_mul, zero_sub] at hdetA
      rw [hB0, zero_mul, zero_sub] at hdetB
      have hne01 : A.1 0 1 ≠ 0 := by
        intro hz
        rw [hz, zero_mul, neg_zero] at hdetA
        exact zero_ne_one hdetA
      have h10 : A.1 1 0 = B.1 1 0 := by
        have hmul : A.1 0 1 * A.1 1 0 = A.1 0 1 * B.1 1 0 := by
          rw [h01] at hdetA ⊢
          exact neg_inj.mp (hdetA.trans hdetB.symm)
        exact mul_left_cancel₀ hne01 hmul
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    have hle := Finset.card_le_card_of_injOn φ₀ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj₀
    simpa [Fintype.card_prod, ZMod.card] using hle
  -- Bound `S₁.card ≤ (p - 1) * p * p` via `A ↦ (A.1 0 0, A.1 0 1, A.1 1 0)`.
  have hS₁_le : S₁.card ≤ (p - 1) * p * p := by
    let NZ : Finset (ZMod p) := Finset.univ.erase 0
    let T : Finset (ZMod p × ZMod p × ZMod p) := NZ ×ˢ (Finset.univ ×ˢ Finset.univ)
    let φ₁ : (SL₂ p) → ZMod p × ZMod p × ZMod p := fun A ↦ (A.1 0 0, A.1 0 1, A.1 1 0)
    have hmaps₁ : Set.MapsTo φ₁ (S₁ : Set (SL₂ p)) (T : Set (ZMod p × ZMod p × ZMod p)) := by
      intro A hA
      have hA0 : A.1 0 0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hA0, Finset.mem_univ _⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
    have hinj₁ : Set.InjOn φ₁ (S₁ : Set (SL₂ p)) := by
      intro A hA B hB hEq
      have hA0 : A.1 0 0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have h00 : A.1 0 0 = B.1 0 0 := (Prod.mk.inj hEq).1
      have h01 : A.1 0 1 = B.1 0 1 := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have h10 : A.1 1 0 = B.1 1 0 := (Prod.mk.inj (Prod.mk.inj hEq).2).2
      have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact A.2
      have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact B.2
      have h11 : A.1 1 1 = B.1 1 1 := by
        have hmul : A.1 0 0 * A.1 1 1 = A.1 0 0 * B.1 1 1 := by
          rw [h00, h01, h10] at hdetA
          have hAeq : B.1 0 0 * A.1 1 1 = 1 + B.1 0 1 * B.1 1 0 := eq_add_of_sub_eq hdetA
          have hBeq : B.1 0 0 * B.1 1 1 = 1 + B.1 0 1 * B.1 1 0 := eq_add_of_sub_eq hdetB
          rw [h00]
          exact hAeq.trans hBeq.symm
        exact mul_left_cancel₀ hA0 hmul
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    have hle := Finset.card_le_card_of_injOn φ₁ hmaps₁ hinj₁
    have hT_card : T.card = (p - 1) * p * p := by
      simp only [T, NZ, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
        Finset.card_univ, ZMod.card]
      ring
    rwa [hT_card] at hle
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hsum : p * p + (p - 1) * p * p = p ^ 3 := by
    zify [hp1]; ring
  omega

/--
For the largest product-free subsets of $\mathrm{SL}_2(\mathbb{F}_p)$ of order $n$, the
best-known upper bound is $O(n^{8/9})$, due to Gowers [Go08].
-/
theorem green_5.variants.gowers_sl_two :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime], ∀ S : Finset (SL₂ p),
      IsProductFree (S : Set (SL₂ p)) →
      (S.card : ℝ) ≤ C * (Fintype.card (SL₂ p) : ℝ) ^ ((8 : ℝ) / 9) := by
  refine ⟨3, by norm_num, fun p hp S hpf ↦ ?_⟩
  classical
  have hp_prime : p.Prime := Fact.out
  let N : ℝ := (Fintype.card (SL₂ p) : ℝ)
  have hN_pos : 0 < N := by
    have : 0 < Fintype.card (SL₂ p) := Fintype.card_pos_iff.mpr ⟨1⟩
    dsimp only [N]; exact_mod_cast this
  by_cases hp2 : p = 2
  · -- For `p = 2`, `N ≤ 2^3 = 8`, so `|S| ≤ N ≤ 3 * N^(8/9)` since `N ≤ 3^9`.
    have hN_le8 : N ≤ 8 := by
      have h1 : Fintype.card (SL₂ p) ≤ 8 := (card_sl2_le_cube p).trans (by rw [hp2]; norm_num)
      dsimp only [N]; exact_mod_cast h1
    have hS_le_N : (S.card : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast S.card_le_univ
    have hN_pow : N ^ ((1 : ℝ) / 9) ≤ 3 := by
      have h1 : (N ^ ((1 : ℝ) / 9)) ^ (9 : ℕ) ≤ (3 : ℝ) ^ (9 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 9 ≠ 0) (by norm_num) h1
    have hN_eq : N = N ^ ((1 : ℝ) / 9) * N ^ ((8 : ℝ) / 9) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    have hN_le : N ≤ 3 * N ^ ((8 : ℝ) / 9) := by
      calc N = N ^ ((1 : ℝ) / 9) * N ^ ((8 : ℝ) / 9) := hN_eq
        _ ≤ 3 * N ^ ((8 : ℝ) / 9) :=
            mul_le_mul_of_nonneg_right hN_pow (Real.rpow_nonneg hN_pos.le _)
    exact hS_le_N.trans hN_le
  · -- For odd primes `p ≥ 3`, apply Gowers's triple-product theorem for `SL(2, ZMod p)`.
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le; omega
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    let A : Set (SL₂ p) := (S : Set (SL₂ p))
    let Cset : Set (SL₂ p) := A⁻¹
    have hnot_univ : A * A * Cset ≠ Set.univ := by
      intro huniv
      have h1 : (1 : SL₂ p) ∈ A * A * Cset := huniv.symm ▸ Set.mem_univ 1
      obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp h1
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hu
      have hv_inv : v⁻¹ ∈ A := by
        simpa [Cset, Set.mem_inv] using hv
      have hxy : x * y = v⁻¹ := eq_inv_of_mul_eq_one_left huv
      have hmem_mul : v⁻¹ ∈ A * A := hxy ▸ Set.mul_mem_mul hx hy
      exact Set.disjoint_left.mp hpf hmem_mul hv_inv
    have hcard_le :
        (((Fintype.card (ZMod p) - 1) / 2 : ℕ) : ℝ) * A.ncard * A.ncard * Cset.ncard ≤ N ^ 3 := by
      by_contra hgt
      push Not at hgt
      exact hnot_univ (PaperLib.Matrix.SpecialLinearGroup.mul_mul_eq_univ_of_ncard_gt hgt)
    have hA_ncard : A.ncard = S.card := Set.ncard_coe_finset S
    have hC_ncard : Cset.ncard = S.card := by
      have heq : Cset = Inv.inv '' A := by
        ext x; simp [Cset, Set.mem_inv]
      rw [heq, Set.ncard_image_of_injective _ inv_injective, hA_ncard]
    rw [ZMod.card, hA_ncard, hC_ncard] at hcard_le
    -- Relate `d = (p - 1) / 2` to `N^(1/3)` via `N ≤ p^3` and `p ≤ 3 * ((p - 1) / 2)`.
    let d : ℝ := (((p - 1) / 2 : ℕ) : ℝ)
    have hd_ge : (p : ℝ) ≤ 3 * d := by
      obtain ⟨k, hk⟩ := hp_odd
      have hnat : p ≤ 3 * ((p - 1) / 2) := by omega
      dsimp only [d]; exact_mod_cast hnat
    have hN_le_d : N ≤ 27 * d ^ 3 := by
      have h1 : N ≤ (p : ℝ) ^ 3 := by dsimp only [N]; exact_mod_cast card_sl2_le_cube p
      have h2 : (p : ℝ) ^ 3 ≤ (3 * d) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hd_ge 3
      linarith [show (3 * d) ^ 3 = 27 * d ^ 3 by ring]
    have hN_cbrt : N ^ ((1 : ℝ) / 3) ≤ 3 * d := by
      have hpow : (N ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (3 * d) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
        linarith [show (3 * d) ^ 3 = 27 * d ^ 3 by ring]
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
    have hS3 : N ^ ((1 : ℝ) / 3) * (S.card : ℝ) ^ 3 ≤ 3 * N ^ 3 := by
      have h1 : d * (S.card : ℝ) ^ 3 ≤ N ^ 3 := by
        linarith [show d * (S.card : ℝ) * (S.card : ℝ) * (S.card : ℝ) = d * (S.card : ℝ) ^ 3 by ring]
      calc N ^ ((1 : ℝ) / 3) * (S.card : ℝ) ^ 3
          ≤ (3 * d) * (S.card : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hN_cbrt (pow_nonneg (Nat.cast_nonneg _) 3)
        _ = 3 * (d * (S.card : ℝ) ^ 3) := by ring
        _ ≤ 3 * N ^ 3 := by linarith
    have hS_pow3 : (S.card : ℝ) ^ (3 : ℕ) ≤ (3 * N ^ ((8 : ℝ) / 9)) ^ (3 : ℕ) := by
      have hN13_pos : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
      have hrew : N ^ ((1 : ℝ) / 3) * (3 * N ^ ((8 : ℝ) / 9)) ^ (3 : ℕ) = 27 * N ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (N ^ ((8 : ℝ) / 9)) 3, ← Real.rpow_mul hN_pos.le]
        have hmul : N ^ ((1 : ℝ) / 3) * (3 ^ 3 * N ^ ((8 : ℝ) / 9 * (3 : ℕ))) =
            27 * (N ^ ((1 : ℝ) / 3) * N ^ ((8 : ℝ) / 3)) := by
          norm_num; ring
        rw [hmul, ← Real.rpow_add hN_pos]
        norm_num
      have hle27 : 3 * N ^ 3 ≤ 27 * N ^ 3 := by
        have : 0 ≤ N ^ 3 := pow_nonneg hN_pos.le 3
        linarith
      exact le_of_mul_le_mul_left (by linarith : N ^ ((1 : ℝ) / 3) * (S.card : ℝ) ^ 3 ≤
        N ^ ((1 : ℝ) / 3) * (3 * N ^ ((8 : ℝ) / 9)) ^ 3) hN13_pos
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hS_pow3

end Green5

#print axioms Green5.green_5.variants.gowers_sl_two
