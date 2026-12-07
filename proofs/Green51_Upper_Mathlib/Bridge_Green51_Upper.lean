import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Density
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/GreensOpenProblems/51.lean` (`green_51.upper`)

Closes `Green51.green_51.upper` (**Green 2003**):
$$\exists \alpha \in (0, 1],\ \forall^\infty n,\ \mathrm{guaranteedMaxCosetDim}(n, \alpha) < n - \sqrt{n}.$$

Proof architecture (100% pure Mathlib):
1. **Coset Hamming-weight bound**: for any affine subspace $S = v_0 + W \subseteq \mathbb{F}_2^n$ of
   dimension $d$, induction on $d$ (picking a nonzero $u \in W$ with $u_{i_0} = 1$, adjusting $v_0$
   so $(v_1)_{i_0} = 1$, and recursing on $W \cap \ker(\mathrm{proj}_{i_0})$) yields $z \in S$
   with $\mathrm{hammingNorm}(z) \ge d$.
2. **Hamming ball $A_n = \{x \in \mathbb{F}_2^n \mid \mathrm{hammingNorm}(x) \le \lfloor n/2 \rfloor - \lfloor \sqrt{n} \rfloor\}$**:
   every $z \in A_n + A_n$ has $\mathrm{hammingNorm}(z) \le 2(\lfloor n/2 \rfloor - \lfloor \sqrt{n} \rfloor) < n - \sqrt{n}$,
   so $\mathrm{maxCosetDim}(\mathbb{F}_2, \mathbb{F}_2^n, A_n + A_n) < n - \sqrt{n}$.
3. **Constant positive density**: Chebyshev's variance identity
   $\sum_{k=0}^n \binom{n}{k} (2k - n)^2 = n 2^n$ gives $\binom{n}{\lfloor n/2 \rfloor} \ge 2^n / (3 \lfloor \sqrt{n} \rfloor)$,
   and elementary ratio comparison $\binom{n}{m - j} / \binom{n}{m} \ge e^{-40}$ for
   $j \le 2\lfloor \sqrt{n} \rfloor$ gives $|A_n| / 2^n \ge e^{-40} / 3$ for all $n \ge 400$.
-/

open Filter Real Finset
open scoped Pointwise

namespace BridgeGreen51

/-! ### Verbatim definitions from `FormalConjecturesForMathlib` and `GreensOpenProblems/51.lean` -/

abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

noncomputable def maxCosetDim (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Set V) : ℕ :=
  sSup { Module.finrank K S.direction | (S : AffineSubspace K V) (_h : (S : Set V) ⊆ A) }

namespace Green51

noncomputable def guaranteedMaxCosetDim (n : ℕ) (α : ℝ) : ℕ :=
  sInf { maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) | (A : Finset (𝔽₂ n)) (_h : (A.dens : ℝ) ≥ α) }

/-! ### Step 1: Every d-dimensional coset in 𝔽₂^n contains a vector of Hamming weight ≥ d -/

private lemma exists_mem_coset_card_nonzero_ge {n : ℕ} (T : Finset (Fin n)) :
    ∀ (d : ℕ) (W : Submodule (ZMod 2) (𝔽₂ n)),
      Module.finrank (ZMod 2) W = d →
      (∀ w ∈ W, ∀ i : Fin n, i ∉ T → w i = 0) →
      ∀ v₀ : 𝔽₂ n, ∃ w ∈ W, d ≤ (T.filter fun i => (v₀ + w) i ≠ 0).card := by
  intro d
  induction d generalizing T with
  | zero =>
    intro W _ _ v₀
    exact ⟨0, W.zero_mem, Nat.zero_le _⟩
  | succ k ih =>
    intro W hdim hsupp v₀
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu_ne (funext hall)
    have hi₀_T : i₀ ∈ T := by
      by_contra hnot
      exact hi₀ (hsupp u huW i₀ hnot)
    let φ : W →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i₀).comp W.subtype
    have hφ_surj : Function.Surjective φ := by
      intro c
      have hu1 : u i₀ = 1 := by
        generalize hEq : u i₀ = hv
        fin_cases hv
        · exact (hi₀ hEq).elim
        · rfl
      refine ⟨c • ⟨u, huW⟩, ?_⟩
      simp [φ, hu1]
    have hrk : Module.finrank (ZMod 2) (LinearMap.ker φ) + Module.finrank (ZMod 2) (ZMod 2) =
        Module.finrank (ZMod 2) W := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top] at h1
      omega
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = k := by
      have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
      omega
    let W' : Submodule (ZMod 2) (𝔽₂ n) := (LinearMap.ker φ).map W.subtype
    have hW'_dim : Module.finrank (ZMod 2) W' = k := by
      rw [Submodule.finrank_map_subtype_eq, hker_dim]
    have hW'_le : W' ≤ W := Submodule.map_subtype_le W _
    have hW'_i₀ : ∀ w' ∈ W', w' i₀ = 0 := by
      intro w' hw'
      rcases Submodule.mem_map.mp hw' with ⟨⟨x, hxW⟩, hxker, rfl⟩
      exact LinearMap.mem_ker.mp hxker
    have hW'_supp : ∀ w' ∈ W', ∀ i : Fin n, i ∉ T.erase i₀ → w' i = 0 := by
      intro w' hw' i hi
      by_cases hEq : i = i₀
      · subst hEq; exact hW'_i₀ w' hw'
      · exact hsupp w' (hW'_le hw') i (fun hT => hi (Finset.mem_erase.mpr ⟨hEq, hT⟩))
    let u₁ : 𝔽₂ n := if v₀ i₀ = 0 then u else 0
    have hu₁W : u₁ ∈ W := by
      dsimp only [u₁]
      split_ifs
      · exact huW
      · exact W.zero_mem
    have hv₁_ne : (v₀ + u₁) i₀ ≠ 0 := by
      dsimp only [u₁]
      split_ifs with hv0
      · simp [hv0, hi₀]
      · simp [hv0]
    obtain ⟨w', hw'W', hw'_card⟩ := ih (T.erase i₀) W' hW'_dim hW'_supp (v₀ + u₁)
    refine ⟨u₁ + w', W.add_mem hu₁W (hW'_le hw'W'), ?_⟩
    have hEq_vec : v₀ + (u₁ + w') = (v₀ + u₁) + w' := (add_assoc v₀ u₁ w').symm
    rw [hEq_vec]
    have hi₀_nz : ((v₀ + u₁) + w') i₀ ≠ 0 := by
      simpa [Pi.add_apply, hW'_i₀ w' hw'W'] using hv₁_ne
    have hsub : insert i₀ ((T.erase i₀).filter fun i => ((v₀ + u₁) + w') i ≠ 0) ⊆
        T.filter fun i => ((v₀ + u₁) + w') i ≠ 0 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨hi₀_T, hi₀_nz⟩
      · rw [Finset.mem_filter] at hi' ⊢
        exact ⟨Finset.mem_of_mem_erase hi'.1, hi'.2⟩
    have hnot_mem : i₀ ∉ (T.erase i₀).filter fun i => ((v₀ + u₁) + w') i ≠ 0 := by
      simp
    calc k + 1
        ≤ ((T.erase i₀).filter fun i => ((v₀ + u₁) + w') i ≠ 0).card + 1 := Nat.add_le_add_right hw'_card 1
      _ = (insert i₀ ((T.erase i₀).filter fun i => ((v₀ + u₁) + w') i ≠ 0)).card :=
            (Finset.card_insert_of_notMem hnot_mem).symm
      _ ≤ (T.filter fun i => ((v₀ + u₁) + w') i ≠ 0).card := Finset.card_le_card hsub

private lemma maxCosetDim_le_of_hammingNorm_le {n R : ℕ} {B : Set (𝔽₂ n)}
    (hB : ∀ z ∈ B, hammingNorm z ≤ R) :
    maxCosetDim (ZMod 2) (𝔽₂ n) B ≤ R := by
  unfold maxCosetDim
  apply csSup_le
  · exact ⟨0, ⊥, by simp, by simp⟩
  · rintro d ⟨S, hSB, rfl⟩
    rcases S.eq_bot_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · rw [AffineSubspace.direction_bot, finrank_bot]
      exact Nat.zero_le R
    · obtain ⟨w, hw, hcard⟩ := exists_mem_coset_card_nonzero_ge Finset.univ
        (Module.finrank (ZMod 2) S.direction) S.direction rfl (fun _ _ _ h => (h (Finset.mem_univ _)).elim) v₀
      have hmem : v₀ + w ∈ S := by
        simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hw hv₀
      have hle : hammingNorm (v₀ + w) ≤ R := hB (v₀ + w) (hSB hmem)
      have heq : (Finset.univ.filter fun i : Fin n => (v₀ + w) i ≠ 0).card = hammingNorm (v₀ + w) := rfl
      omega

/-! ### Step 2: Hamming ball sumset bound & binomial counting -/

private lemma card_hammingNorm_eq (n k : ℕ) :
    (Finset.univ.filter fun x : 𝔽₂ n => hammingNorm x = k).card = n.choose k := by
  have hbij : (Finset.univ.filter fun x : 𝔽₂ n => hammingNorm x = k).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij
      (fun (x : 𝔽₂ n) _ => Finset.univ.filter fun i => x i ≠ 0)
      ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx.2⟩
    · intro x _ y _ hEq
      ext i
      have hmem : i ∈ Finset.univ.filter (fun j => x j ≠ 0) ↔
          i ∈ Finset.univ.filter (fun j => y j ≠ 0) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h1 : x i = 0 ∨ x i = 1 := by
        generalize hxe : x i = hx'
        fin_cases hx'
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h2 : y i = 0 ∨ y i = 1 := by
        generalize hye : y i = hy'
        fin_cases hy'
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h1 with hx0 | hx1 <;> rcases h2 with hy0 | hy1
      · rw [hx0, hy0]
      · exfalso
        exact (hmem.mpr (by rw [hy1]; exact one_ne_zero)) hx0
      · exfalso
        exact (hmem.mp (by rw [hx1]; exact one_ne_zero)) hy0
      · rw [hx1, hy1]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => if i ∈ s then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (Finset.univ.filter fun i => (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0).card = k
        have hfeq : (Finset.univ.filter fun i => (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext i; simp
        rw [hfeq, hs.2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_choose_sq_diff (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2 =
      (n : ℝ) * (2 : ℝ) ^ n := by
  let sgn : ZMod 2 → ℝ := fun c => if c = 0 then -1 else 1
  have h1 : ∀ x : 𝔽₂ n, ∑ i : Fin n, sgn (x i) = 2 * (hammingNorm x : ℝ) - (n : ℝ) := by
    intro x
    have hsplit : ∑ i : Fin n, sgn (x i) =
        ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), sgn (x i) +
        ∑ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), sgn (x i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hpos : ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), sgn (x i) = (hammingNorm x : ℝ) := by
      have : ∀ i ∈ Finset.univ.filter (fun i => x i ≠ 0), sgn (x i) = 1 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [sgn, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    have hneg : ∑ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), sgn (x i) =
        -((n : ℝ) - (hammingNorm x : ℝ)) := by
      have : ∀ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), sgn (x i) = -1 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [sgn, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      have hcard_sum : (Finset.univ.filter fun i => x i ≠ 0).card +
          (Finset.univ.filter fun i => ¬ x i ≠ 0).card = n := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hcard_r : (hammingNorm x : ℝ) + ((Finset.univ.filter fun i => ¬ x i ≠ 0).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_sum
      linarith
    linarith
  have hsum_vec : ∑ x : 𝔽₂ n, (2 * (hammingNorm x : ℝ) - (n : ℝ)) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
    simp_rw [← h1]
    have hsq : ∀ x : 𝔽₂ n, (∑ i : Fin n, sgn (x i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, sgn (x i) * sgn (x j) := by
      intro x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n, ∑ x : 𝔽₂ n, ∑ j : Fin n, sgn (x i) * sgn (x j) = (2 : ℝ) ^ n := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin n, ∑ x : 𝔽₂ n, sgn (x i) * sgn (x j) =
          if i = j then (2 : ℝ) ^ n else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hsq1 : ∀ x : 𝔽₂ n, sgn (x i) * sgn (x i) = 1 := by
            intro x; dsimp only [sgn]; split_ifs <;> norm_num
          simp [hsq1, Fintype.card_pi, ZMod.card]
        · simp only [hij, ↓reduceIte]
          -- Involution flipping coordinate j negates the summand!
          let flip : 𝔽₂ n → 𝔽₂ n := fun x => Function.update x j (x j + 1)
          have hflip_inv : Function.Involutive flip := by
            intro x; ext k
            by_cases hk : k = j
            · subst hk
              simp only [flip, Function.update_self]
              have h2 : (1 : ZMod 2) + 1 = 0 := rfl
              rw [add_assoc, h2, add_zero]
            · simp [flip, hk]
          have hflip_neg : ∀ x : 𝔽₂ n, sgn ((flip x) i) * sgn ((flip x) j) = -(sgn (x i) * sgn (x j)) := by
            intro x
            have hfi : (flip x) i = x i := Function.update_of_ne hij _ _
            have hfj : (flip x) j = x j + 1 := Function.update_self j _ _
            rw [hfi, hfj]
            have hs : sgn (x j + 1) = -sgn (x j) := by
              have h2 : x j = 0 ∨ x j = 1 := by
                generalize hve : x j = hv
                fin_cases hv
                · exact Or.inl rfl
                · exact Or.inr rfl
              rcases h2 with h0 | h1
              · simp [sgn, h0]
              · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                simp [sgn, h1, h11]
            rw [hs]; ring
          have hsum_eq : ∑ x : 𝔽₂ n, sgn (x i) * sgn (x j) =
              ∑ x : 𝔽₂ n, sgn ((flip x) i) * sgn ((flip x) j) :=
            (Equiv.sum_comp hflip_inv.toPerm (fun x => sgn (x i) * sgn (x j))).symm
          simp_rw [hflip_neg, Finset.sum_neg_distrib] at hsum_eq
          linarith
      simp [hterm]
    simp [hinner]
  rw [← hsum_vec]
  have hpart : ∑ x : 𝔽₂ n, (2 * (hammingNorm x : ℝ) - (n : ℝ)) ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        ∑ x ∈ Finset.univ.filter (fun x : 𝔽₂ n => hammingNorm x = k),
          (2 * (hammingNorm x : ℝ) - (n : ℝ)) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : 𝔽₂ n => hammingNorm x)
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n))))]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : 𝔽₂ n => hammingNorm x = k),
      (2 * (hammingNorm x : ℝ) - (n : ℝ)) ^ 2 = (2 * (k : ℝ) - (n : ℝ)) ^ 2 := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_hammingNorm_eq]

private lemma middle_choose_lower {n : ℕ} (hn : 100 ≤ n) :
    (2 : ℝ) ^ n / (3 * (Nat.sqrt n : ℝ)) ≤ (n.choose (n / 2) : ℝ) := by
  let s := Nat.sqrt n
  let m := n / 2
  have hs10 : 10 ≤ s := by
    change 10 ≤ Nat.sqrt n
    rw [Nat.le_sqrt]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsq_le : s * s ≤ n := Nat.sqrt_le n
  have hsq_gt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  let M : Finset ℕ := Finset.Icc (m - s) (m + s + 1)
  have hM_sub : M ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    have : 2 * s < n := by nlinarith
    omega
  have hout_sq : ∀ k ∈ Finset.range (n + 1) \ M, (4 : ℝ) * (n : ℝ) ≤ (2 * (k : ℝ) - (n : ℝ)) ^ 2 := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
    have hnot : k < m - s ∨ m + s + 1 < k := by omega
    have hgt : 2 * (s + 1) ≤ |(2 * (k : ℤ) - (n : ℤ))| := by
      rcases hnot with hlt | hgt
      · have : 2 * (s + 1) ≤ (n : ℤ) - 2 * (k : ℤ) := by omega
        rw [abs_of_nonpos (by omega)]; omega
      · have : 2 * (s + 1) ≤ 2 * (k : ℤ) - (n : ℤ) := by omega
        rw [abs_of_nonneg (by omega)]; omega
    have hsq_int : 4 * (n : ℤ) ≤ (2 * (k : ℤ) - (n : ℤ)) ^ 2 := by
      have h1 : (2 * ((s : ℤ) + 1)) ^ 2 ≤ (2 * (k : ℤ) - (n : ℤ)) ^ 2 := by
        have h2 := sq_le_sq.mpr (show |2 * ((s : ℤ) + 1)| ≤ |2 * (k : ℤ) - (n : ℤ)| by
          rw [abs_of_nonneg (by omega)]; exact hgt)
        exact h2
      have h3 : (n : ℤ) < ((s : ℤ) + 1) ^ 2 := by exact_mod_cast (by nlinarith : n < (s + 1) ^ 2)
      nlinarith
    exact_mod_cast hsq_int
  have hout_sum : (4 : ℝ) * (n : ℝ) * ∑ k ∈ Finset.range (n + 1) \ M, (n.choose k : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ n := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (n + 1) \ M, (4 : ℝ) * (n : ℝ) * (n.choose k : ℝ)
        ≤ ∑ k ∈ Finset.range (n + 1) \ M, (n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := hout_sq k hk
          have hc : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          intro k _ _; positivity
      _ = (n : ℝ) * (2 : ℝ) ^ n := sum_choose_sq_diff n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hout_le : ∑ k ∈ Finset.range (n + 1) \ M, (n.choose k : ℝ) ≤ (2 : ℝ) ^ n / 4 := by
    nlinarith
  have htot : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hsplit : ∑ k ∈ M, (n.choose k : ℝ) + ∑ k ∈ Finset.range (n + 1) \ M, (n.choose k : ℝ) =
      (2 : ℝ) ^ n := by
    rw [add_comm, Finset.sum_sdiff hM_sub, htot]
  have hM_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ n ≤ ∑ k ∈ M, (n.choose k : ℝ) := by linarith
  have hM_le : ∑ k ∈ M, (n.choose k : ℝ) ≤ (M.card : ℝ) * (n.choose m : ℝ) := by
    calc ∑ k ∈ M, (n.choose k : ℝ)
        ≤ ∑ _k ∈ M, (n.choose m : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact_mod_cast Nat.choose_le_middle k n
      _ = (M.card : ℝ) * (n.choose m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hM_card : (M.card : ℝ) ≤ (9 / 4 : ℝ) * (s : ℝ) := by
    have h1 : M.card ≤ 2 * s + 2 := by
      simp only [M, Nat.card_Icc]
      omega
    have h2 : (M.card : ℝ) ≤ 2 * (s : ℝ) + 2 := by exact_mod_cast h1
    have hs10_r : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs10
    linarith
  have hchoose_nn : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma choose_shift_lower {n j : ℕ} (hn : 400 ≤ n) (hj : j ≤ 2 * Nat.sqrt n) :
    Real.exp (-40) * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 - j) : ℝ) := by
  let s := Nat.sqrt n
  let m := n / 2
  have hs20 : 20 ≤ s := by
    change 20 ≤ Nat.sqrt n; rw [Nat.le_sqrt]; omega
  have hsq_le : s * s ≤ n := Nat.sqrt_le n
  have hsq_gt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hstep : ∀ i < 2 * s,
      Real.exp (-(20 : ℝ) / (s : ℝ)) * (n.choose (m - i) : ℝ) ≤ (n.choose (m - (i + 1)) : ℝ) := by
    intro i hi
    have h4s_lt_n : 4 * s < n := by nlinarith
    have hmi_pos : 1 ≤ m - i := by omega
    have hmi_le : m - i ≤ n := by omega
    -- Identity: (m - i) * choose n (m - i) = (n - (m - i) + 1) * choose n (m - (i + 1))
    -- Wait: choose n (k + 1) * (k + 1) = choose n k * (n - k) for k = m - (i + 1).
    have hchoose_id : n.choose (m - i) * (m - i) = n.choose (m - (i + 1)) * (n - (m - (i + 1))) := by
      have hk : m - i = (m - (i + 1)) + 1 := by omega
      rw [hk]
      have := Nat.choose_succ_right_eq n (m - (i + 1))
      linarith
    have hchoose_r : (n.choose (m - i) : ℝ) * ((m - i : ℕ) : ℝ) =
        (n.choose (m - (i + 1)) : ℝ) * ((n - (m - (i + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hchoose_id
    have hden_pos : (0 : ℝ) < ((n - (m - (i + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - (m - (i + 1)) by omega)
    have hnum_ge : (1 - (10 : ℝ) / (s : ℝ)) * ((n - (m - (i + 1)) : ℕ) : ℝ) ≤ ((m - i : ℕ) : ℝ) := by
      have h1 : ((n - (m - (i + 1)) : ℕ) : ℝ) - ((m - i : ℕ) : ℝ) ≤ 4 * (s : ℝ) + 2 := by
        have hdiff' : n - (m - (i + 1)) ≤ (m - i) + (4 * s + 2) := by omega
        have : ((n - (m - (i + 1)) : ℕ) : ℝ) ≤ ((m - i : ℕ) : ℝ) + (4 * (s : ℝ) + 2) := by exact_mod_cast hdiff'
        linarith
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hden_ge_r : (s : ℝ) * (s : ℝ) / 2 ≤ ((n - (m - (i + 1)) : ℕ) : ℝ) := by
        have : s * s ≤ 2 * (n - (m - (i + 1))) := by omega
        have : (s : ℝ) * (s : ℝ) ≤ 2 * ((n - (m - (i + 1)) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h10 : (4 * (s : ℝ) + 2) ≤ (10 / (s : ℝ)) * ((n - (m - (i + 1)) : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
        have hs20_r : (20 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs20
        nlinarith
      have hsub : (1 - 10 / (s : ℝ)) * ((n - (m - (i + 1)) : ℕ) : ℝ) =
          ((n - (m - (i + 1)) : ℕ) : ℝ) - (10 / (s : ℝ)) * ((n - (m - (i + 1)) : ℕ) : ℝ) := by ring
      linarith
    have hexp_le : Real.exp (-(20 : ℝ) / (s : ℝ)) ≤ 1 - (10 : ℝ) / (s : ℝ) := by
      -- For u = 10 / s ∈ (0, 1/2]: exp (-2 u) ≤ 1 - u since exp (2 u) ≥ 1 + 2 u ≥ 1 / (1 - u).
      have hs20_r : (20 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs20
      have hu_pos : (0 : ℝ) < 10 / (s : ℝ) := by positivity
      have hu_half : 10 / (s : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h1mu : 0 < 1 - 10 / (s : ℝ) := by linarith
      have hexp2 : 1 + 2 * (10 / (s : ℝ)) ≤ Real.exp (2 * (10 / (s : ℝ))) := by
        linarith [Real.add_one_le_exp (2 * (10 / (s : ℝ)))]
      have hprod : 1 ≤ (1 - 10 / (s : ℝ)) * (1 + 2 * (10 / (s : ℝ))) := by nlinarith
      have hprod2 : 1 ≤ (1 - 10 / (s : ℝ)) * Real.exp (2 * (10 / (s : ℝ))) :=
        hprod.trans (mul_le_mul_of_nonneg_left hexp2 h1mu.le)
      have hneg : Real.exp (-(20 : ℝ) / (s : ℝ)) = (Real.exp (2 * (10 / (s : ℝ))))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
    have hmul : Real.exp (-(20 : ℝ) / (s : ℝ)) * ((n - (m - (i + 1)) : ℕ) : ℝ) ≤ ((m - i : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right hexp_le hden_pos.le).trans hnum_ge
    have hstep_r : Real.exp (-(20 : ℝ) / (s : ℝ)) * (n.choose (m - i) : ℝ) *
        ((n - (m - (i + 1)) : ℕ) : ℝ) ≤
        (n.choose (m - (i + 1)) : ℝ) * ((n - (m - (i + 1)) : ℕ) : ℝ) := by
      calc Real.exp (-(20 : ℝ) / (s : ℝ)) * (n.choose (m - i) : ℝ) * ((n - (m - (i + 1)) : ℕ) : ℝ)
          = (n.choose (m - i) : ℝ) * (Real.exp (-(20 : ℝ) / (s : ℝ)) * ((n - (m - (i + 1)) : ℕ) : ℝ)) := by ring
        _ ≤ (n.choose (m - i) : ℝ) * ((m - i : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
        _ = (n.choose (m - (i + 1)) : ℝ) * ((n - (m - (i + 1)) : ℕ) : ℝ) := hchoose_r
    exact le_of_mul_le_mul_right hstep_r hden_pos
  have hind : ∀ r ≤ 2 * s,
      Real.exp (-(20 : ℝ) * (r : ℝ) / (s : ℝ)) * (n.choose m : ℝ) ≤ (n.choose (m - r) : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := hstep r (by omega)
      have h2 := ih (by omega)
      have hexp_mul : Real.exp (-(20 : ℝ) * ((r + 1 : ℕ) : ℝ) / (s : ℝ)) =
          Real.exp (-(20 : ℝ) / (s : ℝ)) * Real.exp (-(20 : ℝ) * (r : ℝ) / (s : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1
  have hmain := hind j hj
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hj_r : (j : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hj
  have hexp_le : Real.exp (-40) ≤ Real.exp (-(20 : ℝ) * (j : ℝ) / (s : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hs_pos]
    linarith
  exact (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)).trans hmain

theorem green_51.upper :
    ∃ α > 0, α ≤ 1 ∧ ∀ᶠ (n : ℕ) in atTop, (guaranteedMaxCosetDim n α : ℝ) < (n : ℝ) - sqrt n := by
  refine ⟨Real.exp (-40) / 3, by positivity, ?_, ?_⟩
  · have : Real.exp (-40) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  filter_upwards [eventually_ge_atTop 400] with n hn
  let s := Nat.sqrt n
  let m := n / 2
  let r := m - s
  have hs20 : 20 ≤ s := by
    change 20 ≤ Nat.sqrt n; rw [Nat.le_sqrt]; omega
  have hsq_le : s * s ≤ n := Nat.sqrt_le n
  have hsq_gt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  let A : Finset (𝔽₂ n) := Finset.univ.filter fun x => hammingNorm x ≤ r
  -- Show A has density ≥ exp (-40) / 3.
  have hA_card : Real.exp (-40) / 3 * (2 : ℝ) ^ n ≤ (A.card : ℝ) := by
    have hA_ge_sum : ∑ k ∈ Finset.Icc (m - 2 * s) (m - s), (n.choose k : ℝ) ≤ (A.card : ℝ) := by
      have hcard_eq : (A.card : ℝ) = ∑ k ∈ Finset.range (r + 1), (n.choose k : ℝ) := by
        have hnat : A.card = ∑ k ∈ Finset.range (r + 1), n.choose k := by
          have hfib : A.card = ∑ k ∈ Finset.range (r + 1),
              (A.filter fun x => hammingNorm x = k).card :=
            Finset.card_eq_sum_card_fiberwise fun x hx =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
          rw [hfib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← card_hammingNorm_eq n k]
          congr 1; ext x
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨fun h => h.2, fun h => ⟨h.le.trans hkr, h⟩⟩
        exact_mod_cast hnat
      rw [hcard_eq]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k _ _; positivity
    have hterm : ∀ k ∈ Finset.Icc (m - 2 * s) (m - s),
        Real.exp (-40) * ((2 : ℝ) ^ n / (3 * (s : ℝ))) ≤ (n.choose k : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let j := m - k
      have hj : j ≤ 2 * s := by omega
      have hkj : m - j = k := by omega
      have h1 := choose_shift_lower hn hj
      rw [hkj] at h1
      have h2 := middle_choose_lower (by omega : 100 ≤ n)
      exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1
    have hcard_Icc : (s : ℝ) ≤ ((Finset.Icc (m - 2 * s) (m - s)).card : ℝ) := by
      have h4s_lt_n : 4 * s < n := by nlinarith
      have : s ≤ (Finset.Icc (m - 2 * s) (m - s)).card := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    calc Real.exp (-40) / 3 * (2 : ℝ) ^ n
        = (s : ℝ) * (Real.exp (-40) * ((2 : ℝ) ^ n / (3 * (s : ℝ)))) := by
            field_simp [hs_pos.ne']
      _ ≤ ((Finset.Icc (m - 2 * s) (m - s)).card : ℝ) *
            (Real.exp (-40) * ((2 : ℝ) ^ n / (3 * (s : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = ∑ _k ∈ Finset.Icc (m - 2 * s) (m - s),
            Real.exp (-40) * ((2 : ℝ) ^ n / (3 * (s : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc (m - 2 * s) (m - s), (n.choose k : ℝ) :=
            Finset.sum_le_sum hterm
      _ ≤ (A.card : ℝ) := hA_ge_sum
  have hA_dens : (A.dens : ℝ) ≥ Real.exp (-40) / 3 := by
    rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
    have hcard_univ : (Fintype.card (𝔽₂ n) : ℝ) = (2 : ℝ) ^ n := by
      simp [𝔽₂, 𝔽, Fintype.card_pi, ZMod.card]
    rw [hcard_univ, ge_iff_le, le_div_iff₀ (by positivity)]
    exact hA_card
  -- Every z ∈ A + A has hammingNorm z ≤ 2 * r.
  have hsum_ham : ∀ z ∈ ((A + A : Finset (𝔽₂ n)) : Set (𝔽₂ n)), hammingNorm z ≤ 2 * r := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_add] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have hxr : hammingNorm x ≤ r := (Finset.mem_filter.mp hx).2
    have hyr : hammingNorm y ≤ r := (Finset.mem_filter.mp hy).2
    have htri : hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
      have hsub : (Finset.univ.filter fun i : Fin n => (x + y) i ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin n => x i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n => y i ≠ 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
        by_contra hnot
        push Not at hnot
        exact hi (by simp [hnot.1, hnot.2])
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hcoset_le : maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) ≤ 2 * r :=
    maxCosetDim_le_of_hammingNorm_le hsum_ham
  have hguar_le : guaranteedMaxCosetDim n (Real.exp (-40) / 3) ≤ 2 * r := by
    unfold guaranteedMaxCosetDim
    have hmem : maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) ∈
        { maxCosetDim (ZMod 2) (𝔽₂ n) ↑(B + B) | (B : Finset (𝔽₂ n)) (_h : (B.dens : ℝ) ≥ Real.exp (-40) / 3) } :=
      ⟨A, hA_dens, rfl⟩
    exact (Nat.sInf_le hmem).trans hcoset_le
  have h2r_lt : (2 * r : ℝ) < (n : ℝ) - sqrt n := by
    have hm_ge : n ≤ 2 * m + 1 := by omega
    have hs_le_m : s ≤ m := by nlinarith
    have h1 : 2 * r + 2 * s ≤ n := by omega
    have h1_r : (2 * r : ℝ) + 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have hsqrt_lt : sqrt n < 2 * (s : ℝ) := by
      have hsq : (n : ℝ) < (2 * (s : ℝ)) ^ 2 := by
        have : n < 4 * (s * s) := by nlinarith
        have : (n : ℝ) < 4 * ((s : ℝ) * (s : ℝ)) := by exact_mod_cast this
        nlinarith
      calc sqrt n < sqrt ((2 * (s : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hsq
        _ = 2 * (s : ℝ) := Real.sqrt_sq (by positivity)
    linarith
  have hguar_r : (guaranteedMaxCosetDim n (Real.exp (-40) / 3) : ℝ) ≤ (2 * r : ℝ) := by
    exact_mod_cast hguar_le
  linarith

end Green51

end BridgeGreen51

#print axioms BridgeGreen51.Green51.green_51.upper
