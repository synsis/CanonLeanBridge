import Mathlib.Combinatorics.Schnirelmann
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Bridge: Plünnecke's Theorem on Schnirelmann Density (`Erdos35.erdos_35.variants.plunnecke`)

Proves `Erdos35.erdos_35.variants.plunnecke` from `FormalConjectures/ErdosProblems/35.lean`
(Plünnecke 1970, [Pl70]): if `B ⊆ ℕ` is an additive basis of order `k` with `0 ∈ B` and
`A ⊆ ℕ` has positive Schnirelmann density `α = schnirelmannDensity A > 0`, then
`α ^ (1 - 1 / k) ≤ schnirelmannDensity (A + B)`.

Proof method (truncated Petridis minimal-doubling induction + strong induction on `N`):
- Fix `N ≥ 1`, let `A_N = (Ioc 0 N).filter (· ∈ A)` and `B_N = (Icc 0 N).filter (· ∈ B)`.
- Choose nonempty `X ⊆ A_N` minimizing the truncated expansion ratio
  `L = #((X + B_N) ∩ Ioc 0 N) / #X` (so `1 ≤ L ≤ #((A_N + B_N) ∩ Ioc 0 N) / #A_N`).
- By Petridis's submodularity induction on `C : Finset ℕ`,
  `#((X + C + B_N) ∩ Ioc 0 N) ≤ L * #((X + C) ∩ Ioc 0 N)`, hence by induction on `m`,
  `#((X + m • B_N) ∩ Ioc 0 N) ≤ L ^ m * #X`.
- Setting `x₀ = X.min' hXne` and `M = x₀ - 1 < N`, since `B` is an additive basis of order `k`,
  `Icc x₀ N ⊆ (X + k • B_N) ∩ Ioc 0 N`, giving `N - M ≤ L ^ k * #X`.
- If `L ≥ α ^ (-(k : ℝ)⁻¹)`, minimality of `L` yields `#((A + B) ∩ Ioc 0 N) ≥ L * #A_N ≥ α ^ (1 - 1/k) * N`.
- Otherwise `L ≤ α ^ (-(k : ℝ)⁻¹)`, so `L ^ (1 - k) ≥ α ^ (1 - 1/k)`; combining strong induction
  on `M < N` with the disjoint subset `(X + B_N) ∩ Ioc 0 N ⊆ Ioc M N` yields
  `#((A + B) ∩ Ioc 0 N) ≥ α ^ (1 - 1/k) * M + L * #X ≥ α ^ (1 - 1/k) * M + L ^ (1 - k) * (N - M) ≥ α ^ (1 - 1/k) * N`.
-/

open Pointwise Finset

namespace Set
variable {M : Type*} [CommMonoid M] {A : Set M} {n : ℕ}

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/Additive/Basis.lean`.
A set `A : Set M` is a multiplicative basis of order `n` if any element `a : M`
can be expressed as a product of `n` elements lying in `A`. -/
@[to_additive
/-- A set `A : Set M` is an additive basis of order `n` if for any element
`a : M`, it can be expressed as a sum of `n` elements lying in `A`. -/]
def IsMulBasisOfOrder (A : Set M) (n : ℕ) : Prop := ∀ a, a ∈ A ^ n

end Set

namespace Erdos35

private lemma card_sdiff_add_insert_inter_Ioc (N : ℕ) (X C : Finset ℕ)
    (hX : X ⊆ Ioc 0 N) (c : ℕ) :
    let T := X.filter (fun x ↦ N < x + c ∨ x + c ∈ X + C)
    #((X + insert c C) ∩ Ioc 0 N) = #((X + C) ∩ Ioc 0 N) + #(X \ T) := by
  intro T
  have hsub : (X + C) ∩ Finset.Ioc 0 N ⊆ (X + insert c C) ∩ Finset.Ioc 0 N :=
    Finset.inter_subset_inter_right (Finset.add_subset_add_left (Finset.subset_insert c C))
  have hsdiff : ((X + insert c C) ∩ Ioc 0 N) \ ((X + C) ∩ Ioc 0 N) = (X \ T).image (· + c) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image, T, Finset.mem_filter,
      not_and, not_or, not_lt]
    constructor
    · rintro ⟨⟨hz_add, hz_ioc⟩, hz_not⟩
      have hz_notC : z ∉ X + C := fun h ↦ hz_not h hz_ioc
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz_add
      rcases Finset.mem_insert.mp hy with rfl | hyC
      · refine ⟨x, ⟨hx, fun _ ↦ ⟨(Finset.mem_Ioc.mp hz_ioc).2, hz_notC⟩⟩, rfl⟩
      · exact (hz_notC (Finset.mem_add.mpr ⟨x, hx, y, hyC, rfl⟩)).elim
    · rintro ⟨x, ⟨hx, hnotT⟩, rfl⟩
      obtain ⟨hle, hnotXC⟩ := hnotT hx
      have hx_pos : 0 < x := (Finset.mem_Ioc.mp (hX hx)).1
      refine ⟨⟨Finset.mem_add.mpr ⟨x, hx, c, Finset.mem_insert_self c C, rfl⟩,
        Finset.mem_Ioc.mpr ⟨by omega, hle⟩⟩, fun h _ ↦ hnotXC h⟩
  have hcard_sdiff : #(((X + insert c C) ∩ Ioc 0 N) \ ((X + C) ∩ Ioc 0 N)) = #(X \ T) := by
    rw [hsdiff, Finset.card_image_of_injective _ (add_left_injective c)]
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  omega

private lemma card_sdiff_add_insert_add_inter_Ioc_le (N : ℕ) (X B C : Finset ℕ)
    (hX : X ⊆ Ioc 0 N) (c : ℕ) :
    let T := X.filter (fun x ↦ N < x + c ∨ x + c ∈ X + C)
    #((X + insert c C + B) ∩ Ioc 0 N) - #((X + C + B) ∩ Ioc 0 N) ≤
      #((X + B) ∩ Ioc 0 N) - #((T + B) ∩ Ioc 0 N) := by
  intro T
  have hsub1 : (X + C + B) ∩ Finset.Ioc 0 N ⊆ (X + insert c C + B) ∩ Finset.Ioc 0 N :=
    Finset.inter_subset_inter_right
      (Finset.add_subset_add_right (Finset.add_subset_add_left (Finset.subset_insert c C)))
  have hsub2 : (T + B) ∩ Finset.Ioc 0 N ⊆ (X + B) ∩ Finset.Ioc 0 N :=
    Finset.inter_subset_inter_right (Finset.add_subset_add_right (Finset.filter_subset _ _))
  rw [← Finset.card_sdiff_of_subset hsub1, ← Finset.card_sdiff_of_subset hsub2]
  have himg : ((X + insert c C + B) ∩ Ioc 0 N) \ ((X + C + B) ∩ Ioc 0 N) ⊆
      (((X + B) ∩ Ioc 0 N) \ ((T + B) ∩ Ioc 0 N)).image (· + c) := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hz
    rcases hz with ⟨⟨hz_add, hz_ioc⟩, hz_not⟩
    have hz_notCB : z ∉ X + C + B := fun h ↦ hz_not ⟨h, hz_ioc⟩
    obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp hz_add
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
    rcases Finset.mem_insert.mp hy with hy_eq | hyC
    · rw [hy_eq] at hz_ioc hz_notCB ⊢
      refine Finset.mem_image.mpr ⟨x + b, ?_, by omega⟩
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      have hx_pos : 0 < x := (Finset.mem_Ioc.mp (hX hx)).1
      have hz_le : x + c + b ≤ N := (Finset.mem_Ioc.mp hz_ioc).2
      have hxb_ioc : x + b ∈ Ioc 0 N := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      refine ⟨⟨Finset.mem_add.mpr ⟨x, hx, b, hb, rfl⟩, hxb_ioc⟩, ?_⟩
      rintro ⟨hTB, -⟩
      obtain ⟨t, ht, b', hb', htb'⟩ := Finset.mem_add.mp hTB
      have ht_prop := (Finset.mem_filter.mp ht).2
      rcases ht_prop with hgt | hXC
      · omega
      · apply hz_notCB
        have heq : x + c + b = (t + c) + b' := by omega
        rw [heq]
        exact Finset.mem_add.mpr ⟨t + c, hXC, b', hb', rfl⟩
    · exact (hz_notCB (Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hyC, rfl⟩,
        b, hb, rfl⟩)).elim
  calc #(((X + insert c C + B) ∩ Ioc 0 N) \ ((X + C + B) ∩ Ioc 0 N))
      ≤ #((((X + B) ∩ Ioc 0 N) \ ((T + B) ∩ Ioc 0 N)).image (· + c)) := Finset.card_le_card himg
    _ = #(((X + B) ∩ Ioc 0 N) \ ((T + B) ∩ Ioc 0 N)) :=
      Finset.card_image_of_injective _ (add_left_injective c)

private lemma petridis_truncated_step (N : ℕ) (X B : Finset ℕ) (hX : X ⊆ Ioc 0 N) {L : ℝ}
    (hmin : ∀ T ⊆ X, (#((X + B) ∩ Ioc 0 N) : ℝ) - (#((T + B) ∩ Ioc 0 N) : ℝ) ≤
      L * (#(X \ T) : ℝ))
    (C : Finset ℕ) :
    (#((X + C + B) ∩ Ioc 0 N) : ℝ) ≤ L * (#((X + C) ∩ Ioc 0 N) : ℝ) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C _ ih =>
    set T := X.filter (fun x ↦ N < x + c ∨ x + c ∈ X + C)
    have hTsub : T ⊆ X := Finset.filter_subset _ _
    have hcard_eq := card_sdiff_add_insert_inter_Ioc N X C hX c
    have hcard_le := card_sdiff_add_insert_add_inter_Ioc_le N X B C hX c
    have hsub1 : (X + C + B) ∩ Finset.Ioc 0 N ⊆ (X + insert c C + B) ∩ Finset.Ioc 0 N :=
      Finset.inter_subset_inter_right
        (Finset.add_subset_add_right (Finset.add_subset_add_left (Finset.subset_insert c C)))
    have hsub2 : (T + B) ∩ Finset.Ioc 0 N ⊆ (X + B) ∩ Finset.Ioc 0 N :=
      Finset.inter_subset_inter_right (Finset.add_subset_add_right hTsub)
    have hle1 : #((X + C + B) ∩ Ioc 0 N) ≤ #((X + insert c C + B) ∩ Ioc 0 N) :=
      Finset.card_le_card hsub1
    have hle2 : #((T + B) ∩ Ioc 0 N) ≤ #((X + B) ∩ Ioc 0 N) := Finset.card_le_card hsub2
    have hdiff_real : (#((X + insert c C + B) ∩ Ioc 0 N) : ℝ) -
        (#((X + C + B) ∩ Ioc 0 N) : ℝ) ≤
        (#((X + B) ∩ Ioc 0 N) : ℝ) - (#((T + B) ∩ Ioc 0 N) : ℝ) := by
      have hcast : ((#((X + insert c C + B) ∩ Ioc 0 N) - #((X + C + B) ∩ Ioc 0 N) : ℕ) : ℝ) ≤
          ((#((X + B) ∩ Ioc 0 N) - #((T + B) ∩ Ioc 0 N) : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rwa [Nat.cast_sub hle1, Nat.cast_sub hle2] at hcast
    have hminT : (#((X + B) ∩ Ioc 0 N) : ℝ) - (#((T + B) ∩ Ioc 0 N) : ℝ) ≤
        L * (#(X \ T) : ℝ) := hmin T hTsub
    have hcard_eq_real : (#((X + insert c C) ∩ Ioc 0 N) : ℝ) =
        (#((X + C) ∩ Ioc 0 N) : ℝ) + (#(X \ T) : ℝ) := by exact_mod_cast hcard_eq
    rw [hcard_eq_real, mul_add]
    linarith

private lemma petridis_truncated_nsmul (N : ℕ) (X B : Finset ℕ) (hX : X ⊆ Ioc 0 N) {L : ℝ}
    (hL : 0 ≤ L)
    (hmin : ∀ T ⊆ X, (#((X + B) ∩ Ioc 0 N) : ℝ) - (#((T + B) ∩ Ioc 0 N) : ℝ) ≤
      L * (#(X \ T) : ℝ)) :
    ∀ m : ℕ, (#((X + m • B) ∩ Ioc 0 N) : ℝ) ≤ L ^ m * (#X : ℝ)
  | 0 => by
    have h0 : (X + (0 : ℕ) • B) ∩ Ioc 0 N = X := by
      rw [zero_nsmul, add_zero]
      exact Finset.inter_eq_left.mpr hX
    rw [h0, pow_zero, one_mul]
  | m + 1 => by
    have hsucc : (m + 1) • B = m • B + B := succ_nsmul B m
    rw [hsucc, ← add_assoc, pow_succ']
    calc (#((X + m • B + B) ∩ Ioc 0 N) : ℝ)
        ≤ L * (#((X + m • B) ∩ Ioc 0 N) : ℝ) := petridis_truncated_step N X B hX hmin (m • B)
      _ ≤ L * (L ^ m * (#X : ℝ)) := by
          gcongr
          exact petridis_truncated_nsmul N X B hX hL hmin m
      _ = L * L ^ m * (#X : ℝ) := by ring

private lemma mem_nsmul_filter_Icc {B : Set ℕ} [DecidablePred (· ∈ B)] {k N n : ℕ}
    (hB : B.IsAddBasisOfOrder k) (hn : n ≤ N) :
    n ∈ k • ((Finset.Icc 0 N).filter (· ∈ B)) := by
  have hmem : n ∈ k • B := hB n
  clear hB
  induction k generalizing n with
  | zero =>
    rw [zero_nsmul, Set.mem_zero] at hmem
    subst hmem
    rw [zero_nsmul]
    exact Finset.mem_zero.mpr rfl
  | succ k ih =>
    rw [succ_nsmul] at hmem ⊢
    obtain ⟨u, hu, b, hb, rfl⟩ := Set.mem_add.mp hmem
    exact Finset.mem_add.mpr ⟨u, ih (by omega) hu, b,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩, rfl⟩

private lemma k_pos_of_isAddBasisOfOrder {B : Set ℕ} {k : ℕ} (hB : B.IsAddBasisOfOrder k) :
    0 < k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  have h1 : (1 : ℕ) ∈ (0 : ℕ) • B := hB 1
  rw [zero_nsmul, Set.mem_zero] at h1
  omega

open scoped Classical in
/--
Plünnecke [Pl70] proved that if $B\subseteq\mathbb{N}$ is an additive basis of order $k$ with
$0\in B$ then $d_S(A+B)\geq d_s(A)^{1-1/k}$ for every $A\subseteq\mathbb{N}$ with $d_s(A)>0$.
-/
theorem erdos_35.variants.plunnecke (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B) (hB : B.IsAddBasisOfOrder k)
    (A : Set ℕ) (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  set α : ℝ := schnirelmannDensity A
  have hα_pos : 0 < α := hA
  have hα_le_one : α ≤ 1 := schnirelmannDensity_le_one
  have hk_pos : 0 < k := k_pos_of_isAddBasisOfOrder hB
  have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hmain : ∀ N : ℕ, α ^ (1 - (k : ℝ)⁻¹) * (N : ℝ) ≤
      (#{a ∈ Ioc 0 N | a ∈ A + B} : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      let A_N : Finset ℕ := (Finset.Ioc 0 N).filter (· ∈ A)
      let B_N : Finset ℕ := (Finset.Icc 0 N).filter (· ∈ B)
      have hAN_sub : A_N ⊆ Ioc 0 N := Finset.filter_subset _ _
      have hAN_card : α * (N : ℝ) ≤ (#A_N : ℝ) := schnirelmannDensity_mul_le_card_filter
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have hAN_ne : A_N.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have : (#A_N : ℝ) = 0 := by simp [h]
        nlinarith [mul_pos hα_pos hN_pos]
      have h0BN : 0 ∈ B_N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, h0⟩
      have hAB_sub : (A_N + B_N) ∩ Ioc 0 N ⊆ {a ∈ Ioc 0 N | a ∈ A + B} := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hz_add, hz_ioc⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz_add
        exact Finset.mem_filter.mpr ⟨hz_ioc,
          Set.mem_add.mpr ⟨a, (Finset.mem_filter.mp ha).2, b, (Finset.mem_filter.mp hb).2, rfl⟩⟩
      let Sset : Finset (Finset ℕ) := A_N.powerset.erase ∅
      have hAN_mem_S : A_N ∈ Sset :=
        Finset.mem_erase_of_ne_of_mem hAN_ne.ne_empty (Finset.mem_powerset_self A_N)
      obtain ⟨X, hX_mem, hX_min⟩ :=
        Finset.exists_min_image Sset (fun S ↦ (#((S + B_N) ∩ Ioc 0 N) : ℝ) / (#S : ℝ))
          ⟨A_N, hAN_mem_S⟩
      rw [Finset.mem_erase, Finset.mem_powerset, ← Finset.nonempty_iff_ne_empty] at hX_mem
      obtain ⟨hX_ne, hX_sub_AN⟩ := hX_mem
      have hX_sub_Ioc : X ⊆ Ioc 0 N := hX_sub_AN.trans hAN_sub
      have hX_pos : (0 : ℝ) < #X := by exact_mod_cast hX_ne.card_pos
      set L : ℝ := (#((X + B_N) ∩ Ioc 0 N) : ℝ) / (#X : ℝ)
      have hX_sub_XB : X ⊆ (X + B_N) ∩ Ioc 0 N := fun x hx ↦
        Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨x, hx, 0, h0BN, add_zero x⟩, hX_sub_Ioc hx⟩
      have hL_ge_one : 1 ≤ L := by
        rw [one_le_div hX_pos]
        exact_mod_cast Finset.card_le_card hX_sub_XB
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
      have hL_le_AN : L ≤ (#((A_N + B_N) ∩ Ioc 0 N) : ℝ) / (#A_N : ℝ) :=
        hX_min A_N hAN_mem_S
      have hmin_diff : ∀ T ⊆ X, (#((X + B_N) ∩ Ioc 0 N) : ℝ) - (#((T + B_N) ∩ Ioc 0 N) : ℝ) ≤
          L * (#(X \ T) : ℝ) := by
        intro T hTX
        have hXB_eq : (#((X + B_N) ∩ Ioc 0 N) : ℝ) = L * (#X : ℝ) := by
          dsimp only [L]
          exact (div_mul_cancel₀ _ hX_pos.ne').symm
        have hTB_ge : L * (#T : ℝ) ≤ (#((T + B_N) ∩ Ioc 0 N) : ℝ) := by
          rcases T.eq_empty_or_nonempty with rfl | hTne
          · simp
          · have hT_mem : T ∈ Sset :=
              Finset.mem_erase_of_ne_of_mem hTne.ne_empty
                (Finset.mem_powerset.mpr (hTX.trans hX_sub_AN))
            have hT_pos : (0 : ℝ) < #T := by exact_mod_cast hTne.card_pos
            exact (le_div_iff₀ hT_pos).mp (hX_min T hT_mem)
        have hcard_sdiff : (#(X \ T) : ℝ) = (#X : ℝ) - (#T : ℝ) := by
          have := Finset.card_sdiff_of_subset hTX
          have hle : #T ≤ #X := Finset.card_le_card hTX
          rw [this, Nat.cast_sub hle]
        rw [hXB_eq, hcard_sdiff]
        linarith
      by_cases hL_cmp : α ^ (-(k : ℝ)⁻¹) ≤ L
      · have hAN_pos : (0 : ℝ) < #A_N := by exact_mod_cast hAN_ne.card_pos
        have h1 : L * (#A_N : ℝ) ≤ (#((A_N + B_N) ∩ Ioc 0 N) : ℝ) :=
          (le_div_iff₀ hAN_pos).mp hL_le_AN
        have h2 : (#((A_N + B_N) ∩ Ioc 0 N) : ℝ) ≤ (#{a ∈ Ioc 0 N | a ∈ A + B} : ℝ) := by
          exact_mod_cast Finset.card_le_card hAB_sub
        have hpow : α ^ (1 - (k : ℝ)⁻¹) = α ^ (-(k : ℝ)⁻¹) * α := by
          rw [sub_eq_add_neg, Real.rpow_add hα_pos, Real.rpow_one, mul_comm]
        calc α ^ (1 - (k : ℝ)⁻¹) * (N : ℝ)
            = α ^ (-(k : ℝ)⁻¹) * (α * (N : ℝ)) := by rw [hpow, mul_assoc]
          _ ≤ L * (#A_N : ℝ) := by gcongr
          _ ≤ (#((A_N + B_N) ∩ Ioc 0 N) : ℝ) := h1
          _ ≤ (#{a ∈ Ioc 0 N | a ∈ A + B} : ℝ) := h2
      · push Not at hL_cmp
        have hpet : (#((X + k • B_N) ∩ Ioc 0 N) : ℝ) ≤ L ^ k * (#X : ℝ) :=
          petridis_truncated_nsmul N X B_N hX_sub_Ioc hL_pos.le hmin_diff k
        let x₀ : ℕ := X.min' hX_ne
        have hx₀_mem : x₀ ∈ X := Finset.min'_mem X hX_ne
        have hx₀_ioc : x₀ ∈ Ioc 0 N := hX_sub_Ioc hx₀_mem
        have hx₀_pos : 0 < x₀ := (Finset.mem_Ioc.mp hx₀_ioc).1
        have hx₀_le : x₀ ≤ N := (Finset.mem_Ioc.mp hx₀_ioc).2
        let M : ℕ := x₀ - 1
        have hM_lt : M < N := by omega
        have hIcc_sub : Finset.Icc x₀ N ⊆ (X + k • B_N) ∩ Finset.Ioc 0 N := by
          intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hx₀n, hnN⟩
          refine Finset.mem_inter.mpr ⟨?_, Finset.mem_Ioc.mpr ⟨by omega, hnN⟩⟩
          have hdiff : n - x₀ ∈ k • B_N := mem_nsmul_filter_Icc hB (by omega)
          exact Finset.mem_add.mpr ⟨x₀, hx₀_mem, n - x₀, hdiff, by omega⟩
        have hNM_le_card : N - M ≤ #((X + k • B_N) ∩ Finset.Ioc 0 N) := by
          have hcardIcc : #(Finset.Icc x₀ N) = N - M := by
            rw [Nat.card_Icc]
            omega
          rw [← hcardIcc]
          exact Finset.card_le_card hIcc_sub
        have hNM_le_LkX : ((N - M : ℕ) : ℝ) ≤ L ^ k * (#X : ℝ) :=
          le_trans (by exact_mod_cast hNM_le_card) hpet
        have hX_lb : ((N - M : ℕ) : ℝ) / L ^ k ≤ (#X : ℝ) :=
          (div_le_iff₀ (pow_pos hL_pos k)).mpr (by linarith)
        have hXB_eq : (#((X + B_N) ∩ Ioc 0 N) : ℝ) = L * (#X : ℝ) := by
          dsimp only [L]
          exact (div_mul_cancel₀ _ hX_pos.ne').symm
        have hdisj : Disjoint {a ∈ Ioc 0 M | a ∈ A + B} ((X + B_N) ∩ Ioc 0 N) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzM : z ≤ M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz1).1).2
          obtain ⟨x, hx, b, -, rfl⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hz2).1
          have hx₀_le_x : x₀ ≤ x := Finset.min'_le X x hx
          omega
        have hunion_sub : {a ∈ Ioc 0 M | a ∈ A + B} ∪ ((X + B_N) ∩ Ioc 0 N) ⊆
            {a ∈ Ioc 0 N | a ∈ A + B} := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases Finset.mem_filter.mp hz1 with ⟨hz_ioc, hzAB⟩
            rcases Finset.mem_Ioc.mp hz_ioc with ⟨hz0, hzM⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hz0, by omega⟩, hzAB⟩
          · exact hAB_sub (Finset.inter_subset_inter_right
              (Finset.add_subset_add_right hX_sub_AN) hz2)
        have hcard_split :
            (#{a ∈ Ioc 0 M | a ∈ A + B} : ℝ) + (#((X + B_N) ∩ Ioc 0 N) : ℝ) ≤
              (#{a ∈ Ioc 0 N | a ∈ A + B} : ℝ) := by
          have := Finset.card_le_card hunion_sub
          rw [Finset.card_union_of_disjoint hdisj] at this
          exact_mod_cast this
        have hIH : α ^ (1 - (k : ℝ)⁻¹) * (M : ℝ) ≤ (#{a ∈ Ioc 0 M | a ∈ A + B} : ℝ) :=
          ih M hM_lt
        have hL_pow_bound : α ^ (1 - (k : ℝ)⁻¹) ≤ L / L ^ k := by
          have hLk : L / L ^ k = L ^ ((1 : ℝ) - (k : ℝ)) := by
            rw [Real.rpow_sub hL_pos, Real.rpow_one, Real.rpow_natCast]
          rw [hLk]
          have hexp_nonpos : (1 : ℝ) - (k : ℝ) ≤ 0 := by
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
            linarith
          have hstep : (α ^ (-(k : ℝ)⁻¹)) ^ ((1 : ℝ) - (k : ℝ)) ≤ L ^ ((1 : ℝ) - (k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hL_pos hL_cmp.le hexp_nonpos
          have hsimp : (α ^ (-(k : ℝ)⁻¹)) ^ ((1 : ℝ) - (k : ℝ)) = α ^ (1 - (k : ℝ)⁻¹) := by
            rw [← Real.rpow_mul hα_pos.le]
            congr 1
            rw [mul_sub, mul_one, neg_mul, inv_mul_cancel₀ hk_real_pos.ne']
            ring
          rwa [hsimp] at hstep
        have hLX_lb : α ^ (1 - (k : ℝ)⁻¹) * ((N - M : ℕ) : ℝ) ≤ L * (#X : ℝ) := by
          calc α ^ (1 - (k : ℝ)⁻¹) * ((N - M : ℕ) : ℝ)
              ≤ (L / L ^ k) * ((N - M : ℕ) : ℝ) := by gcongr
            _ = L * (((N - M : ℕ) : ℝ) / L ^ k) := by ring
            _ ≤ L * (#X : ℝ) := mul_le_mul_of_nonneg_left hX_lb hL_pos.le
        have hN_split : (N : ℝ) = (M : ℝ) + ((N - M : ℕ) : ℝ) := by
          rw [Nat.cast_sub hM_lt.le]
          ring
        calc α ^ (1 - (k : ℝ)⁻¹) * (N : ℝ)
            = α ^ (1 - (k : ℝ)⁻¹) * (M : ℝ) + α ^ (1 - (k : ℝ)⁻¹) * ((N - M : ℕ) : ℝ) := by
                rw [hN_split]; ring
          _ ≤ (#{a ∈ Ioc 0 M | a ∈ A + B} : ℝ) + L * (#X : ℝ) := add_le_add hIH hLX_lb
          _ = (#{a ∈ Ioc 0 M | a ∈ A + B} : ℝ) + (#((X + B_N) ∩ Ioc 0 N) : ℝ) := by rw [hXB_eq]
          _ ≤ (#{a ∈ Ioc 0 N | a ∈ A + B} : ℝ) := hcard_split
  unfold schnirelmannDensity
  refine le_ciInf fun ⟨N, hN⟩ ↦ ?_
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  exact (le_div_iff₀ hN_pos).mpr (hmain N)

end Erdos35

#print axioms Erdos35.erdos_35.variants.plunnecke
