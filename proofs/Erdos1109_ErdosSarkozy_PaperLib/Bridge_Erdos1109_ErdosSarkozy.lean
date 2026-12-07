/-
Verified Lean 4.36.0 bridge for FormalConjectures/ErdosProblems/1109.lean:
  1. `Erdos1109.erdos_1109.variants.erdos_sarkozy_upper`:
     `(fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log N`
  2. `Erdos1109.erdos_1109.variants.erdos_sarkozy_lower`:
     `(fun N : ℕ => Real.log N) ≪ fun N : ℕ => (f N : ℝ)`

Discovered blindly by CanonEngine (`KernelBoundaryIO` + `HybridRRF`, text-derived query
features against 41,205 strict-clean kernel-extracted theorems, saved in
`canon_engine/live_solver/zero_pr_blind_results.json`):
  - `erdos_sarkozy_upper`: HybridRRF Rank #1 (rrf=0.02565), KernelBoundaryIO Rank #1
    (io_bm25=75.79), retrieved lead: `LargeSieve.sum_inv_totient_squarefree_coprime_gt`
    (`PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic`, proof_deps=316)
  - `erdos_sarkozy_lower`: HybridRRF Rank #1 (rrf=0.03154), KernelBoundaryIO Rank #6
    (io_bm25=59.33), lex Rank #1, retrieved lead:
    `ArithmeticFunction.exists_satheSelberg_squarefreeCardDistinctFactorsCount_lower`
    (`PaperLib.NumberTheory.SelbergDelange.SatheSelbergLower`, proof_deps=505)

Proof dependencies actually invoked (0 `sorry`, 0 custom axioms, 0 `@[megatheorem]`):
  - `LargeSieve.farey_large_sieve` (`PaperLib.NumberTheory.Analytic.LargeSieve.Inequality`)
  - `ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved`
    (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCountingProof`)
  - `Chebyshev.theta_le_log_three_mul` (`PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson`)
-/

import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCountingProof
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson

open Filter Asymptotics
open scoped Pointwise Finset

-- Verbatim Vinogradov notation from FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

namespace Erdos1109

/--
`f N` is the largest size of a subset `A ⊆ {1, ..., N}` such that every element
of `A + A` is squarefree.
-/
noncomputable def f (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}

/-! ### Helper 1: Discrete Parseval variance identity at `q = p ^ 2` -/

private def resCountInt (U : Finset ℤ) (q : ℕ) (h : ZMod q) : ℕ :=
  #(U.filter fun u : ℤ ↦ (u : ZMod q) = h)

private lemma sum_resCountInt (U : Finset ℤ) (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, resCountInt U q h = #U := by
  simp_rw [resCountInt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private lemma sum_range_eq_sum_zmod' {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) :
    ∑ h ∈ Finset.range q, f (h : ZMod q) = ∑ h : ZMod q, f h :=
  Finset.sum_bij (fun h _ ↦ (h : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb heq ↦ by
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hb), heq])
    (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
    (fun _ _ ↦ rfl)

private lemma mod_q_variance_eq_sum_trigPoly {q : ℕ} [NeZero q]
    (M : ℤ) (N : ℕ) (U : Finset ℤ) (hU : U ⊆ Finset.Ioc M (M + N)) :
    let cU : ℤ → ℂ := fun n ↦ if n ∈ U then 1 else 0
    (q : ℝ) * ∑ h : ZMod q, ((resCountInt U q h : ℝ) - (#U : ℝ) / (q : ℝ)) ^ 2 =
      (∑ a ∈ Finset.range q, ‖CircleMethod.trigPoly cU M N ((a : ℝ) / (q : ℝ))‖ ^ 2) -
        (#U : ℝ) ^ 2 := by
  intro cU
  have hq_pos : 0 < q := NeZero.pos q
  have htrig : ∀ a : ℕ, CircleMethod.trigPoly cU M N ((a : ℝ) / (q : ℝ)) =
      ∑ h : ZMod q, (resCountInt U q h : ℂ) * ZMod.stdAddChar (h * (a : ZMod q)) := fun a ↦ by
    rw [CircleMethod.trigPoly_def]
    simp_rw [cU, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hU]
    have hpart : U = Finset.univ.biUnion
        (fun h : ZMod q ↦ U.filter (fun u : ℤ ↦ (u : ZMod q) = h)) := by
      ext u; simp
    conv_lhs => rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
      fun _ h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hterm : ∀ u ∈ U.filter (fun u : ℤ ↦ (u : ZMod q) = h),
        CircleMethod.stdExp ((u : ℝ) * ((a : ℝ) / (q : ℝ))) =
          ZMod.stdAddChar (h * (a : ZMod q)) := fun u hu ↦ by
      rw [show (u : ℝ) * ((a : ℝ) / (q : ℝ)) = ((u * (a : ℤ) : ℤ) : ℝ) / (q : ℝ) by push_cast; ring,
        CircleMethod.stdExp_div_eq_stdAddChar]
      push_cast; rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, resCountInt]
  have hparseval :
      (∑ a ∈ Finset.range q, ‖CircleMethod.trigPoly cU M N ((a : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) =
      (q : ℝ) * ∑ h : ZMod q, (resCountInt U q h : ℝ) ^ 2 := by
    have hC : ((∑ a ∈ Finset.range q,
          ‖CircleMethod.trigPoly cU M N ((a : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (q : ℂ) * ∑ h : ZMod q, ((resCountInt U q h : ℝ) ^ 2 : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [htrig]
      rw [sum_range_eq_sum_zmod' (fun x : ZMod q ↦
        ((‖∑ h : ZMod q, (resCountInt U q h : ℂ) * ZMod.stdAddChar (h * x)‖ ^ 2 : ℝ) : ℂ))]
      have hexp : ∀ x : ZMod q,
          ((‖∑ h : ZMod q, (resCountInt U q h : ℂ) * ZMod.stdAddChar (h * x)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ((resCountInt U q h₁ : ℂ) * (resCountInt U q h₂ : ℂ)) *
              ZMod.stdAddChar (x * (h₁ - h₂)) := fun x ↦ by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [star_mul, Complex.star_def, map_natCast, AddChar.starComp_apply
          (by rw [ZMod.ringChar_zmod_n]; exact hq_pos), AddChar.inv_apply]
        rw [show (resCountInt U q h₁ : ℂ) * ZMod.stdAddChar (h₁ * x) *
              (ZMod.stdAddChar (-(h₂ * x)) * (resCountInt U q h₂ : ℂ)) =
            (resCountInt U q h₁ : ℂ) * (resCountInt U q h₂ : ℂ) *
              (ZMod.stdAddChar (h₁ * x) * ZMod.stdAddChar (-(h₂ * x))) by ring,
          ← AddChar.map_add_eq_mul, show h₁ * x + -(h₂ * x) = x * (h₁ - h₂) by ring]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ((resCountInt U q h₁ : ℂ) * (resCountInt U q h₂ : ℂ)) *
            (if h₁ = h₂ then (q : ℂ) else 0)
      · refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [← Finset.mul_sum, AddChar.sum_mulShift (h₁ - h₂) (ZMod.isPrimitive_stdAddChar q),
          ZMod.card]
        by_cases hh : h₁ = h₂
        · subst hh; simp
        · simp [hh, sub_ne_zero.mpr hh]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_eq_single h₁]
        · simp only [↓reduceIte]; push_cast; ring
        · intro h₂ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ h₁) hnot
    exact_mod_cast hC
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hvar : (q : ℝ) * ∑ h : ZMod q, ((resCountInt U q h : ℝ) - (#U : ℝ) / (q : ℝ)) ^ 2 =
      (q : ℝ) * ∑ h : ZMod q, (resCountInt U q h : ℝ) ^ 2 - (#U : ℝ) ^ 2 := by
    have hexp : ∀ h : ZMod q, ((resCountInt U q h : ℝ) - (#U : ℝ) / (q : ℝ)) ^ 2 =
        (resCountInt U q h : ℝ) ^ 2 - 2 * ((#U : ℝ) / (q : ℝ)) * (resCountInt U q h : ℝ) +
          ((#U : ℝ) / (q : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum, sum_resCountInt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hq_posR.ne']
    ring
  rw [hvar, hparseval]

private lemma split_range_prime_sq {p : ℕ} (hp : p.Prime) :
    Finset.range (p ^ 2) =
      insert 0 (((Finset.Icc 1 (p ^ 2)).filter (Nat.Coprime · (p ^ 2))) ∪
        (((Finset.Icc 1 p).filter (Nat.Coprime · p)).image (p * ·))) := by
  ext a
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      by_cases hpa : p ∣ a
      · right
        obtain ⟨b, rfl⟩ := hpa
        have hlt : b < p := lt_of_mul_lt_mul_left (by simpa [sq] using ha) (Nat.zero_le p)
        have hbpos : 0 < b := by
          by_contra h0
          have hb0 : b = 0 := by omega
          exact ha0 (by simp [hb0])
        exact ⟨b, ⟨⟨by omega, by omega⟩,
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hbpos hlt)).symm⟩, rfl⟩
      · left
        exact ⟨⟨by omega, by omega⟩, (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right 2⟩
  · rintro (rfl | ⟨⟨_, ha_le⟩, hcop⟩ | ⟨b, ⟨⟨hb1, hbp⟩, hbcop⟩, rfl⟩)
    · exact pow_pos hp.pos 2
    · have hne : a ≠ p ^ 2 := by
        rintro rfl
        rw [Nat.coprime_self] at hcop
        have : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by norm_num)
        omega
      omega
    · have hne : b ≠ p := by
        rintro rfl
        rw [Nat.coprime_self] at hbcop
        exact hp.ne_one hbcop
      calc p * b < p * p := mul_lt_mul_of_pos_left (by omega) hp.pos
        _ = p ^ 2 := (sq p).symm

private lemma prime_sq_residue_variance_eq_sum_trigPoly {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (M : ℤ) (N : ℕ) (U : Finset ℤ) (hU : U ⊆ Finset.Ioc M (M + N)) :
    let cU : ℤ → ℂ := fun n ↦ if n ∈ U then 1 else 0
    ((p ^ 2 : ℕ) : ℝ) * ∑ h : ZMod (p ^ 2),
        ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 =
      (∑ a ∈ (Finset.Icc 1 (p ^ 2)).filter (Nat.Coprime · (p ^ 2)),
          ‖CircleMethod.trigPoly cU M N ((a : ℝ) / ((p ^ 2 : ℕ) : ℝ))‖ ^ 2) +
      (∑ b ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
          ‖CircleMethod.trigPoly cU M N ((b : ℝ) / (p : ℝ))‖ ^ 2) := by
  intro cU
  have hbase := mod_q_variance_eq_sum_trigPoly (q := p ^ 2) M N U hU
  dsimp only at hbase
  rw [hbase]
  have hzero : ‖CircleMethod.trigPoly cU M N (((0 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))‖ ^ 2 =
      (#U : ℝ) ^ 2 := by
    rw [CircleMethod.trigPoly_def]
    simp only [Nat.cast_zero, zero_div, mul_zero, CircleMethod.stdExp_zero, mul_one, cU]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU,
      Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have h0_not_cop : 0 ∉ (Finset.Icc 1 (p ^ 2)).filter (Nat.Coprime · (p ^ 2)) := by simp
  have h0_not_p : 0 ∉ ((Finset.Icc 1 p).filter (Nat.Coprime · p)).image (p * ·) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]
    intro b hb hmul
    rcases mul_eq_zero.mp hmul with hp0 | hb0
    · exact hp.ne_zero hp0
    · omega
  have hdisj : Disjoint ((Finset.Icc 1 (p ^ 2)).filter (Nat.Coprime · (p ^ 2)))
      (((Finset.Icc 1 p).filter (Nat.Coprime · p)).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro a ha_cop ha_p
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha_cop
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ha_p
    obtain ⟨b, _, rfl⟩ := ha_p
    have hdvd : p ∣ Nat.gcd (p * b) (p ^ 2) :=
      Nat.dvd_gcd (dvd_mul_right p b) (dvd_pow_self p (by norm_num))
    rw [ha_cop.2] at hdvd
    exact hp.not_dvd_one hdvd
  rw [split_range_prime_sq hp, Finset.sum_insert (Finset.notMem_union.mpr ⟨h0_not_cop, h0_not_p⟩),
    Finset.sum_union hdisj, hzero, add_sub_cancel_left]
  have himg :
      (∑ x ∈ ((Finset.Icc 1 p).filter (Nat.Coprime · p)).image (p * ·),
        ‖CircleMethod.trigPoly cU M N ((x : ℝ) / ((p ^ 2 : ℕ) : ℝ))‖ ^ 2) =
      ∑ b ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
        ‖CircleMethod.trigPoly cU M N ((b : ℝ) / (p : ℝ))‖ ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ mul_left_cancel₀ hp.ne_zero hxy)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiv : ((p * b : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) = (b : ℝ) / (p : ℝ) := by
      push_cast; field_simp [hpR]
    rw [hdiv]
  rw [himg]

/-! ### Helper 2: Squarefree `A + A` forbids at least `p^2 / 2` residues mod `p^2` -/

private lemma card_avoided_residues_sq {A : Finset ℕ} (hsq : ∀ n ∈ A + A, Squarefree n)
    {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime) :
    let U : Finset ℤ := A.map Nat.castEmbedding
    ((p ^ 2 : ℕ) : ℝ) / 2 ≤
      (#(Finset.univ.filter fun h : ZMod (p ^ 2) ↦ resCountInt U (p ^ 2) h = 0) : ℝ) := by
  intro U
  let Z : Finset (ZMod (p ^ 2)) :=
    Finset.univ.filter fun h : ZMod (p ^ 2) ↦ resCountInt U (p ^ 2) h = 0
  let P : Finset (ZMod (p ^ 2)) :=
    Finset.univ.filter fun h : ZMod (p ^ 2) ↦ resCountInt U (p ^ 2) h ≠ 0
  -- If `h ∈ P`, then `-h ∈ Z`: otherwise `∃ a, b ∈ A` with `p^2 ∣ a + b`, contradicting `hsq`.
  have hneg_mem : ∀ h ∈ P, -h ∈ Z := by
    intro h hh
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hneg
    have hh' : (U.filter fun u : ℤ ↦ (u : ZMod (p ^ 2)) = h).Nonempty :=
      Finset.card_ne_zero.mp (by simpa [resCountInt] using hh)
    have hneg' : (U.filter fun u : ℤ ↦ (u : ZMod (p ^ 2)) = -h).Nonempty :=
      Finset.card_ne_zero.mp (by simpa [resCountInt] using hneg)
    obtain ⟨u, hu⟩ := hh'
    obtain ⟨v, hv⟩ := hneg'
    simp only [U, Finset.mem_filter, Finset.mem_map, Nat.castEmbedding_apply] at hu hv
    obtain ⟨⟨a, ha, rfl⟩, hua⟩ := hu
    obtain ⟨⟨b, hb, rfl⟩, hvb⟩ := hv
    have hab_mem : a + b ∈ A + A := Finset.add_mem_add ha hb
    have hsf := hsq (a + b) hab_mem
    have hmod : ((a + b : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      have hua' : (a : ZMod (p ^ 2)) = h := by exact_mod_cast hua
      have hvb' : (b : ZMod (p ^ 2)) = -h := by exact_mod_cast hvb
      rw [hua', hvb', add_neg_cancel]
    have hdvd : p ^ 2 ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) (p ^ 2)).mp hmod
    have hdvd' : p * p ∣ a + b := by simpa [sq] using hdvd
    exact hp.not_isUnit (hsf p hdvd')
  have hP_le_Z : #P ≤ #Z := by
    have hinj : Function.Injective (fun h : ZMod (p ^ 2) ↦ -h) := neg_injective
    calc #P = #(P.image (fun h ↦ -h)) := (Finset.card_image_of_injective P hinj).symm
      _ ≤ #Z := Finset.card_le_card (Finset.image_subset_iff.mpr hneg_mem)
  have hsum : #P + #Z = p ^ 2 := by
    have hdisj : Disjoint P Z := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [P, Z, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have hunion : P ∪ Z = Finset.univ := by
      ext h
      simp only [P, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have h2Z : p ^ 2 ≤ 2 * #Z := by omega
  have h2ZR : ((p ^ 2 : ℕ) : ℝ) ≤ 2 * (#Z : ℝ) := by exact_mod_cast h2Z
  linarith

/-! ### Helper 3: Pointwise upper bound on `#A` via `LargeSieve.farey_large_sieve` -/

private lemma card_sqfree_sumset_le {N : ℕ} (hN : 59 ^ 4 ≤ N) {A : Finset ℕ}
    (hAN : A ⊆ Finset.Icc 1 N) (hsq : ∀ n ∈ A + A, Squarefree n) :
    (#A : ℝ) ≤ ((1 + Real.pi) / 2) * (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ) := by
  by_cases hA0 : A = ∅
  · subst hA0
    simp only [Finset.card_empty, Nat.cast_zero]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hpi : 0 ≤ (1 + Real.pi) / 2 := by linarith [Real.pi_pos]
    positivity
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0))
  let R : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))
  let Q : ℕ := Nat.sqrt N
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h59_le_rpow : (59 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((59 : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 : ((59 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : ((59 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 59 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hR59 : 59 ≤ R := Nat.le_floor h59_le_rpow
  have hR2_le_Q : R ^ 2 ≤ Q := by
    rw [Nat.le_sqrt]
    have hRle : (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hR4 : ((R : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by
      calc (R : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg R) hRle 4
        _ = (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_posR.le]
            norm_num
    have hR4nat : R ^ 4 ≤ N := by exact_mod_cast hR4
    have : R ^ 2 * R ^ 2 = R ^ 4 := by ring
    omega
  have hQ_pos : 1 ≤ Q := by
    have : 59 ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hR59 2
    omega
  have hN_pos : 1 ≤ N := by omega
  let U : Finset ℤ := A.map Nat.castEmbedding
  have hU_card : #U = #A := Finset.card_map _
  have hU_sub : U ⊆ Finset.Ioc (0 : ℤ) ((0 : ℤ) + N) := by
    intro u hu
    simp only [U, Finset.mem_map, Nat.castEmbedding_apply] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    have ha' := Finset.mem_Icc.mp (hAN ha)
    simp only [Finset.mem_Ioc, zero_add]
    exact ⟨by exact_mod_cast ha'.1, by exact_mod_cast ha'.2⟩
  let cU : ℤ → ℂ := fun n ↦ if n ∈ U then 1 else 0
  -- Apply `LargeSieve.farey_large_sieve`!
  have hLS := LargeSieve.farey_large_sieve hQ_pos cU 0 hN_pos
  have hL2 : ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + N), ‖cU n‖ ^ 2 = (#A : ℝ) := by
    have h1 : ∀ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + N),
        ‖cU n‖ ^ 2 = if n ∈ U then (1 : ℝ) else 0 := fun n _ ↦ by
      simp only [cU]; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hU_sub, Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]
  rw [hL2] at hLS
  -- Primes `p ≤ R`: both `p` and `p^2` lie in `Icc 1 Q`, and their images are disjoint!
  let Pset : Finset ℕ := (Finset.Icc 1 R).filter Nat.Prime
  have hP_card : #Pset = R.primeCounting := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p
    simp only [Pset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  let S1 : Finset ℕ := Pset
  let S2 : Finset ℕ := Pset.image (fun p ↦ p ^ 2)
  have hS1_sub : S1 ⊆ Finset.Icc 1 Q := by
    intro p hp
    simp only [S1, Pset, Finset.mem_filter, Finset.mem_Icc] at hp
    have hRleQ : R ≤ Q := le_trans (Nat.le_self_pow (by norm_num) R) hR2_le_Q
    exact Finset.mem_Icc.mpr ⟨hp.1.1, le_trans hp.1.2 hRleQ⟩
  have hS2_sub : S2 ⊆ Finset.Icc 1 Q := by
    intro q hq
    simp only [S2, Finset.mem_image, Pset, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨p, ⟨⟨hp1, hpR⟩, _⟩, rfl⟩ := hq
    exact Finset.mem_Icc.mpr ⟨by nlinarith, le_trans (Nat.pow_le_pow_left hpR 2) hR2_le_Q⟩
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S1, Pset, Finset.mem_filter, Finset.mem_Icc] at hq1
    simp only [S2, Finset.mem_image, Pset, Finset.mem_filter, Finset.mem_Icc] at hq2
    obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hq2
    rcases hq1.2.eq_one_or_self_of_dvd p (dvd_pow_self p (by norm_num)) with h1 | hself
    · exact hp.ne_one h1
    · have := hp.one_lt; nlinarith
  -- Lower bound the LHS of `farey_large_sieve` by restricting `q` to `S1 ∪ S2`
  let Fq : ℕ → ℝ := fun q ↦
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      ‖CircleMethod.trigPoly cU 0 N ((a : ℝ) / q)‖ ^ 2
  have hFq_nonneg : ∀ q, 0 ≤ Fq q := fun q ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsub_le : (∑ q ∈ S1, Fq q) + (∑ q ∈ S2, Fq q) ≤ ∑ q ∈ Finset.Icc 1 Q, Fq q := by
    rw [← Finset.sum_union hS_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS1_sub hS2_sub)
      (fun q _ _ ↦ hFq_nonneg q)
  have hS2_eq : ∑ q ∈ S2, Fq q = ∑ p ∈ Pset, Fq (p ^ 2) := by
    apply Finset.sum_image
    intro p₁ _ p₂ _ hsq_eq
    exact (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) hsq_eq
  -- For each `p ∈ Pset`, `Fq (p^2) + Fq p ≥ (#A)^2 / 2`!
  have hterm_ge : ∀ p ∈ Pset, (#A : ℝ) ^ 2 / 2 ≤ Fq (p ^ 2) + Fq p := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hparse := prime_sq_residue_variance_eq_sum_trigPoly hp 0 N U hU_sub
    have hparse' : ((p ^ 2 : ℕ) : ℝ) * ∑ h : ZMod (p ^ 2),
        ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 =
        Fq (p ^ 2) + Fq p := by
      simpa [Fq, cU] using hparse
    rw [← hparse']
    let Z : Finset (ZMod (p ^ 2)) :=
      Finset.univ.filter fun h : ZMod (p ^ 2) ↦ resCountInt U (p ^ 2) h = 0
    have hZ_le : ∑ h ∈ Z,
        ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 ≤
      ∑ h : ZMod (p ^ 2),
        ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
    have hZ_eval : ∑ h ∈ Z,
        ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 =
        (#Z : ℝ) * ((#A : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
      have hcongr : ∀ h ∈ Z,
          ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 =
          ((#A : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := fun h hh ↦ by
        have h0 : resCountInt U (p ^ 2) h = 0 := (Finset.mem_filter.mp hh).2
        rw [h0, hU_card]; simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hZ_card := card_avoided_residues_sq hsq hp
    have hq_posR : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos 2)
    calc (#A : ℝ) ^ 2 / 2
        = ((p ^ 2 : ℕ) : ℝ) * ((((p ^ 2 : ℕ) : ℝ) / 2) * ((#A : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2) := by
            field_simp [hq_posR.ne']
      _ ≤ ((p ^ 2 : ℕ) : ℝ) * ((#Z : ℝ) * ((#A : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2) := by
            gcongr
      _ = ((p ^ 2 : ℕ) : ℝ) * ∑ h ∈ Z,
            ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
            rw [hZ_eval]
      _ ≤ ((p ^ 2 : ℕ) : ℝ) * ∑ h : ZMod (p ^ 2),
            ((resCountInt U (p ^ 2) h : ℝ) - (#U : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
            gcongr
  have hsum_lower : (R.primeCounting : ℝ) * ((#A : ℝ) ^ 2 / 2) ≤
      (∑ q ∈ S1, Fq q) + (∑ q ∈ S2, Fq q) := by
    rw [hS2_eq, ← hP_card, ← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _p ∈ Pset, (#A : ℝ) ^ 2 / 2
        ≤ ∑ p ∈ Pset, (Fq (p ^ 2) + Fq p) := Finset.sum_le_sum hterm_ge
      _ = (∑ p ∈ Pset, Fq (p ^ 2)) + (∑ p ∈ Pset, Fq p) := Finset.sum_add_distrib
      _ = (∑ p ∈ S1, Fq p) + (∑ p ∈ Pset, Fq (p ^ 2)) := by rw [add_comm]
  have hQ2_le_N : (Q : ℝ) ^ 2 ≤ (N : ℝ) := by
    have : Q * Q ≤ N := Nat.sqrt_le N
    have : Q ^ 2 ≤ N := by simpa [sq] using this
    exact_mod_cast this
  have hcombined : (R.primeCounting : ℝ) * ((#A : ℝ) ^ 2 / 2) ≤ (1 + Real.pi) * (N : ℝ) * (#A : ℝ) := by
    calc (R.primeCounting : ℝ) * ((#A : ℝ) ^ 2 / 2)
        ≤ (∑ q ∈ S1, Fq q) + (∑ q ∈ S2, Fq q) := hsum_lower
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, Fq q := hsub_le
      _ ≤ ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (#A : ℝ) := hLS
      _ ≤ ((N : ℝ) + Real.pi * (N : ℝ)) * (#A : ℝ) := by gcongr
      _ = (1 + Real.pi) * (N : ℝ) * (#A : ℝ) := by ring
  -- Lower bound `R.primeCounting` via PaperLib's `rosserSchoenfeldPrimeCountingBound_proved`!
  have hRS := ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved
    ((N : ℝ) ^ ((1 : ℝ) / 4)) h59_le_rpow
  have hlog_quarter : Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) = Real.log (N : ℝ) / 4 := by
    rw [Real.log_rpow hN_posR]; ring
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpi_lower : 4 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ) ≤ (R.primeCounting : ℝ) := by
    have hpos_factor : 1 ≤ 1 + 1 / (2 * Real.log ((N : ℝ) ^ ((1 : ℝ) / 4))) := by
      have : 0 < Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) := by rw [hlog_quarter]; positivity
      linarith [div_pos one_pos (mul_pos two_pos this)]
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) *
          (1 + 1 / (2 * Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)))) := by
      have hdiv_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [hlog_quarter]; positivity
      nlinarith
    calc 4 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ)
        = (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [hlog_quarter]; field_simp [hlogN_pos.ne']
      _ ≤ (R.primeCounting : ℝ) := le_trans h1 hRS
  have hA_cancel : (R.primeCounting : ℝ) * (#A : ℝ) ≤ 2 * (1 + Real.pi) * (N : ℝ) := by
    nlinarith
  have hstep : (4 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ)) * (#A : ℝ) ≤
      2 * (1 + Real.pi) * (N : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hpi_lower hApos.le) hA_cancel
  have hN14_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hN_posR _
  have hN_split : (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hN_posR]
    norm_num
  have hmul : 4 * (N : ℝ) ^ ((1 : ℝ) / 4) * (#A : ℝ) ≤
      2 * (1 + Real.pi) * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) * Real.log (N : ℝ) := by
    have hstep' : (4 * (N : ℝ) ^ ((1 : ℝ) / 4) * (#A : ℝ)) / Real.log (N : ℝ) ≤
        2 * (1 + Real.pi) * (N : ℝ) := by
      have : (4 * (N : ℝ) ^ ((1 : ℝ) / 4) * (#A : ℝ)) / Real.log (N : ℝ) =
          (4 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ)) * (#A : ℝ) := by ring
      linarith
    have h1 := (div_le_iff₀ hlogN_pos).mp hstep'
    calc 4 * (N : ℝ) ^ ((1 : ℝ) / 4) * (#A : ℝ)
        ≤ 2 * (1 + Real.pi) * (N : ℝ) * Real.log (N : ℝ) := h1
      _ = 2 * (1 + Real.pi) * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
            Real.log (N : ℝ) := by rw [← hN_split]
  nlinarith

/--
Erdős and Sárközy [ErSa87] proved the upper bound $f(N) \ll N^{3/4}\log N$.
-/
theorem erdos_1109.variants.erdos_sarkozy_upper :
    (fun N : ℕ => (f N : ℝ)) ≪
      fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log N := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 + Real.pi) / 2, ?_⟩
  filter_upwards [eventually_ge_atTop (59 ^ 4)] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hrhs_nn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  -- `f N` is the `sSup` of a nonempty bounded set of naturals
  have hne : {k : ℕ | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k} := by
    refine ⟨N, ?_⟩
    rintro k ⟨A, hAN, -, rfl⟩
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hAN
      _ = N := by simp
  have hmem : f N ∈ {k : ℕ | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k} :=
    Nat.sSup_mem hne hbdd
  obtain ⟨A, hAN, hsq, hcard⟩ := hmem
  rw [← hcard]
  simpa [mul_assoc] using card_sqfree_sumset_le hN hAN hsq

/-! ### Helper 4: Lower bound `log N ≪ f N` via greedy construction + `PaperLib` Chebyshev `θ` bound -/

private lemma card_filter_dvd_ap_le (L M c d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime M d) :
    #((Finset.range L).filter fun j ↦ d ∣ c + j * M) ≤ L / d + 1 := by
  -- Map `j ∈ range L` satisfying `d ∣ c + j * M` to `j / d ∈ range (L / d + 1)`: it is injective!
  have hinj : Set.InjOn (fun j ↦ j / d)
      (((Finset.range L).filter fun j ↦ d ∣ c + j * M) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    dsimp only at hdiv
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ hdiv.symm (le_of_not_ge hle)).symm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    have hdiff_lt : j₂ - j₁ < d := by
      have h1 := Nat.div_add_mod j₁ d
      have h2 := Nat.div_add_mod j₂ d
      have hm1 := Nat.mod_lt j₁ hd
      have hm2 := Nat.mod_lt j₂ hd
      rw [hdiv] at h1
      omega
    have hdvd_diff : d ∣ (j₂ - j₁) * M := by
      have hsub : (c + j₂ * M) - (c + j₁ * M) = (j₂ - j₁) * M := by
        rw [Nat.sub_mul]
        have : j₁ * M ≤ j₂ * M := Nat.mul_le_mul_right M hle
        omega
      rw [← hsub]
      exact Nat.dvd_sub hj₂.2 hj₁.2
    have hdvd_j : d ∣ (j₂ - j₁) := (hcop.symm.dvd_of_dvd_mul_right hdvd_diff)
    have hzero : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_j hdiff_lt
    omega
  have himg : ((Finset.range L).filter fun j ↦ d ∣ c + j * M).image (fun j ↦ j / d) ⊆
      Finset.range (L / d + 1) := by
    intro q hq
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨j, ⟨hjL, _⟩, rfl⟩ := hq
    have : j / d ≤ L / d := Nat.div_le_div_right hjL.le
    omega
  calc #((Finset.range L).filter fun j ↦ d ∣ c + j * M)
      = #(((Finset.range L).filter fun j ↦ d ∣ c + j * M).image (fun j ↦ j / d)) :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.range (L / d + 1)) := Finset.card_le_card himg
    _ = L / d + 1 := Finset.card_range _

private lemma sum_inv_sq_gt_le (y K : ℕ) (hy : 1 ≤ y) :
    ∑ p ∈ (Finset.Icc (y + 1) K).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (y : ℝ) := by
  have hsub : (Finset.Icc (y + 1) K).filter Nat.Prime ⊆ Finset.Icc (y + 1) K :=
    Finset.filter_subset _ _
  calc ∑ p ∈ (Finset.Icc (y + 1) K).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (y + 1) K, (1 : ℝ) / ((n : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ n ∈ Finset.Icc (y + 1) K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hn1 : 1 ≤ n - 1 := by omega
        have hnR : (0 : ℝ) < (n : ℝ) := by positivity
        have hnm1R : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by positivity
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]
        rw [div_sub_div _ _ (by linarith) hnR.ne']
        have : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
        rw [this]
        have hden : ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) hnR) hden
    _ ≤ 1 / (y : ℝ) := by
        -- Telescoping sum!
        by_cases hK : K < y + 1
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          exact div_nonneg zero_le_one (Nat.cast_nonneg y)
        · have htele : ∀ m : ℕ,
              ∑ n ∈ Finset.Icc (y + 1) (y + m), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                1 / (y : ℝ) - 1 / ((y + m : ℕ) : ℝ) := by
            intro m
            induction m with
            | zero =>
              rw [add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
            | succ m ih =>
              rw [show y + (m + 1) = (y + m) + 1 by omega]
              have hsplit : Finset.Icc (y + 1) ((y + m) + 1) =
                  insert ((y + m) + 1) (Finset.Icc (y + 1) (y + m)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp), ih]
              have hsub : (y + m + 1) - 1 = y + m := by omega
              rw [hsub]; ring
          have hKm : K = y + (K - y) := by omega
          rw [hKm, htele (K - y)]
          have : (0 : ℝ) ≤ 1 / ((y + (K - y) : ℕ) : ℝ) := by positivity
          linarith

private lemma squarefree_of_no_prime_sq_dvd {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  exact h p hp (by simpa [sq] using hdvd)

private lemma not_prime_sq_dvd_two_mod {y M a b : ℕ}
    (hM : M = ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2)
    (ha : M ∣ a - 1) (ha1 : 1 ≤ a) (hb : M ∣ b - 1) (hb1 : 1 ≤ b)
    {p : ℕ} (hp : p.Prime) (hpy : p ≤ y) : ¬ p ^ 2 ∣ a + b := by
  intro hdvd
  have hp_mem : p ∈ (Finset.Icc 1 y).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpy⟩, hp⟩
  have hp2_M : p ^ 2 ∣ M := by
    rw [hM]; exact Finset.dvd_prod_of_mem _ hp_mem
  have hp2_a : p ^ 2 ∣ a - 1 := dvd_trans hp2_M ha
  have hp2_b : p ^ 2 ∣ b - 1 := dvd_trans hp2_M hb
  have hsum : a + b = (a - 1) + (b - 1) + 2 := by omega
  have hp2_ab : p ^ 2 ∣ (a - 1) + (b - 1) := dvd_add hp2_a hp2_b
  have hp2_2 : p ^ 2 ∣ 2 := by
    have htwo : (a + b) - ((a - 1) + (b - 1)) = 2 := by omega
    have hsub := Nat.dvd_sub hdvd hp2_ab
    rwa [htwo] at hsub
  have h4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hp2_2
  omega

private lemma prod_prime_sq_le_exp_two_theta (y : ℕ) :
    ((∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2 : ℕ) : ℝ) ≤ (9 : ℝ) ^ y := by
  have hprod_pos : 0 < ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2 :=
    Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos 2
  have hlog : Real.log ((∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2 : ℕ) : ℝ) =
      2 * Chebyshev.theta (y : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp ↦ by
      exact_mod_cast (pow_ne_zero 2 (Finset.mem_filter.mp hp).2.ne_zero))]
    simp_rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    congr 1
    rw [Chebyshev.theta]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_lt.le, hle⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_lt.le, hle⟩, hp⟩
  -- Apply PaperLib's `Chebyshev.theta_le_log_three_mul`!
  have htheta : Chebyshev.theta (y : ℝ) ≤ Real.log 3 * (y : ℝ) :=
    Chebyshev.theta_le_log_three_mul (Nat.cast_nonneg y)
  have hlog_le : Real.log ((∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2 : ℕ) : ℝ) ≤
      Real.log ((9 : ℝ) ^ y) := by
    rw [hlog, Real.log_pow]
    have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [hlog9]
    linarith
  exact (Real.log_le_log_iff (Nat.cast_pos.mpr hprod_pos) (by positivity)).mp hlog_le

/--
Erdős and Sárközy [ErSa87] proved the lower bound $\log N \ll f(N)$.
-/
theorem erdos_1109.variants.erdos_sarkozy_lower :
    (fun N : ℕ => Real.log N) ≪ fun N : ℕ => (f N : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  -- Pick constant `C = 32 * log 3` (since `y ≈ log N / (6 log 3)` and greedy size `t ≥ y / 4`).
  refine ⟨32 * Real.log 3, ?_⟩
  -- Choose threshold `N₀` large enough that `y ≥ 100`, `L ≥ N^(2/3)/2`, and `√(2N) ≤ L / y`.
  -- `N ≥ 3^600` easily guarantees `y ≥ 100` and all asymptotic inequalities!
  filter_upwards [eventually_ge_atTop (3 ^ 600)] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [Real.norm_of_nonneg hlogN_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let y : ℕ := Nat.floor (Real.log (N : ℝ) / (6 * Real.log 3))
  have hlogN_ge : 600 * Real.log 3 ≤ Real.log (N : ℝ) := by
    have h1 : ((3 : ℝ) ^ (600 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith
  have hy_ge_100 : 100 ≤ y := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  have hy_le : (y : ℝ) ≤ Real.log (N : ℝ) / (6 * Real.log 3) :=
    Nat.floor_le (by positivity)
  let M : ℕ := ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2
  have hM_pos : 0 < M :=
    Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos 2
  -- By PaperLib's `Chebyshev.theta_le_log_three_mul`, `M ≤ 9^y ≤ N^(1/3)`!
  have hM_le_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := prod_prime_sq_le_exp_two_theta y
    have h2 : (9 : ℝ) ^ y = Real.exp ((y : ℝ) * (2 * Real.log 3)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]
      congr 1
      have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog9]; ring
    have h3 : (y : ℝ) * (2 * Real.log 3) ≤ Real.log (N : ℝ) / 3 := by
      have := mul_le_mul_of_nonneg_right hy_le (by positivity : 0 ≤ 2 * Real.log 3)
      calc (y : ℝ) * (2 * Real.log 3)
          ≤ Real.log (N : ℝ) / (6 * Real.log 3) * (2 * Real.log 3) := this
        _ = Real.log (N : ℝ) / 3 := by field_simp [hlog3_pos.ne']; ring
    have h4 : Real.exp (Real.log (N : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < N)]; ring_nf
    calc (M : ℝ) ≤ (9 : ℝ) ^ y := h1
      _ = Real.exp ((y : ℝ) * (2 * Real.log 3)) := h2
      _ ≤ Real.exp (Real.log (N : ℝ) / 3) := Real.exp_le_exp.mpr h3
      _ = (N : ℝ) ^ ((1 : ℝ) / 3) := h4
  -- Define AP `1 + j * M` for `j ∈ range L` inside `[1, N]`, where `L = (N - 1) / M + 1`
  let L : ℕ := (N - 1) / M + 1
  have hL_ge : (N : ℝ) / (2 * (M : ℝ)) ≤ (L : ℝ) := by
    have hdiv : N - 1 < M * L := by
      have h1 := Nat.div_add_mod (N - 1) M
      have h2 := Nat.mod_lt (N - 1) hM_pos
      have h3 : M * L = M * ((N - 1) / M) + M := by simp [L, mul_add]
      omega
    have hN_le_ML : (N : ℝ) ≤ (M : ℝ) * (L : ℝ) := by
      have : N ≤ M * L := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_ge_rpow : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (L : ℝ) := by
    have h1 : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 = (N : ℝ) / (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
      have hsp : (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hN_posR]; norm_num
      have hpos : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hN_posR _).ne'
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      calc (N : ℝ) ^ ((2 : ℝ) / 3) * (2 * (N : ℝ) ^ ((1 : ℝ) / 3))
          = (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * 2 := by ring
        _ = (N : ℝ) * 2 := by rw [← hsp]
    rw [h1]
    have h2 : (N : ℝ) / (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (N : ℝ) / (2 * (M : ℝ)) := by
      gcongr
    exact le_trans h2 hL_ge
  -- Bound the number of bad `j ∈ range L` for any fixed `c ≤ 2 * N` with `M ∣ c - 2`:
  -- any prime `p` with `p^2 ∣ c + j*M` satisfies `y < p ≤ √(2N)` and `Coprime M (p^2)`.
  let K : ℕ := Nat.sqrt (2 * N)
  have hbad_bound : ∀ c : ℕ, c ≤ N + 1 →
      (∀ p : ℕ, p.Prime → p ≤ y → ∀ j, ¬ p ^ 2 ∣ c + j * M) →
      (#((Finset.range L).filter fun j ↦ ¬ Squarefree (c + j * M)) : ℝ) ≤
        (L : ℝ) / (y : ℝ) + (K : ℝ) := by
    intro c hc hno_small
    let badP : Finset ℕ := (Finset.Icc (y + 1) K).filter Nat.Prime
    have hsub : ((Finset.range L).filter fun j ↦ ¬ Squarefree (c + j * M)) ⊆
        badP.biUnion (fun p ↦ (Finset.range L).filter fun j ↦ p ^ 2 ∣ c + j * M) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hpos : 0 < c + j * M := by
        by_contra h0
        have hc0 : c = 0 := by omega
        have hj0 : j = 0 := by
          have : j * M = 0 := by omega
          rcases mul_eq_zero.mp this with h1 | h2
          · exact h1
          · exact absurd h2 hM_pos.ne'
        -- If `c = 0`, then `2^2 ∣ 0 + 0 * M`, contradicting `hno_small 2`!
        exact hno_small 2 Nat.prime_two (by omega) 0 (by simp [hc0])
      have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ c + j * M := by
        by_contra hall
        push Not at hall
        exact hj.2 (squarefree_of_no_prime_sq_dvd hall)
      obtain ⟨p, hp, hdvd⟩ := hex
      have hp_gt : y < p := by
        by_contra hle
        exact hno_small p hp (by omega) j hdvd
      have hjM_le : j * M ≤ N - 1 := by
        have hj_le : j ≤ (N - 1) / M := by omega
        calc j * M ≤ ((N - 1) / M) * M := Nat.mul_le_mul_right M hj_le
          _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) M
      have hp2_le : p ^ 2 ≤ 2 * N := by
        have h1 : p ^ 2 ≤ c + j * M := Nat.le_of_dvd hpos hdvd
        omega
      have hpK : p ≤ K := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
      simp only [Finset.mem_biUnion, badP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨p, ⟨⟨by omega, hpK⟩, hp⟩, hj.1, hdvd⟩
    have hcard_nat : #((Finset.range L).filter fun j ↦ ¬ Squarefree (c + j * M)) ≤
        ∑ p ∈ badP, #((Finset.range L).filter fun j ↦ p ^ 2 ∣ c + j * M) :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcard_real : (#((Finset.range L).filter fun j ↦ ¬ Squarefree (c + j * M)) : ℝ) ≤
        ∑ p ∈ badP, ((L : ℝ) / ((p : ℝ) ^ 2) + 1) := by
      calc (#((Finset.range L).filter fun j ↦ ¬ Squarefree (c + j * M)) : ℝ)
          ≤ ∑ p ∈ badP, (#((Finset.range L).filter fun j ↦ p ^ 2 ∣ c + j * M) : ℝ) := by
            exact_mod_cast hcard_nat
        _ ≤ ∑ p ∈ badP, ((L : ℝ) / ((p : ℝ) ^ 2) + 1) := by
            refine Finset.sum_le_sum fun p hp_mem ↦ ?_
            have hp_gt : y + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
            have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
            have hcop : Nat.Coprime M (p ^ 2) := by
              rw [Nat.coprime_comm]
              refine Nat.Coprime.pow_left 2 ?_
              rw [hp.coprime_iff_not_dvd]
              intro hdvd_M
              have : ∃ q ∈ (Finset.Icc 1 y).filter Nat.Prime, p ∣ q ^ 2 := by
                have hprod : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q ^ 2 → ∃ q ∈ s, p ∣ q ^ 2 := by
                  intro s
                  induction s using Finset.induction with
                  | empty =>
                    simp only [Finset.prod_empty]
                    intro h1; exact absurd h1 hp.not_dvd_one
                  | insert a s ha ih =>
                    rw [Finset.prod_insert ha]
                    intro hd
                    rcases hp.dvd_mul.mp hd with h1 | h2
                    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
                    · obtain ⟨q, hqs, hqd⟩ := ih h2
                      exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩
                exact hprod _ hdvd_M
              obtain ⟨q, hq_mem, hpq2⟩ := this
              have hq_le : q ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
              have hq_pr : q.Prime := (Finset.mem_filter.mp hq_mem).2
              have hpq : p ∣ q := hp.prime.dvd_of_dvd_pow hpq2
              have : p ≤ q := Nat.le_of_dvd hq_pr.pos hpq
              omega
            have hbd := card_filter_dvd_ap_le L M c (p ^ 2) (pow_pos hp.pos 2) hcop
            have hbdR : (#((Finset.range L).filter fun j ↦ p ^ 2 ∣ c + j * M) : ℝ) ≤
                ((L / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hbd
            have hdiv_le : ((L / p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) / ((p : ℝ) ^ 2) := by
              have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
              rw [le_div_iff₀ (pow_pos hpR_pos 2)]
              have : (L / p ^ 2) * p ^ 2 ≤ L := Nat.div_mul_le_self L (p ^ 2)
              exact_mod_cast this
            linarith
    calc (#((Finset.range L).filter fun j ↦ ¬ Squarefree (c + j * M)) : ℝ)
        ≤ ∑ p ∈ badP, ((L : ℝ) / ((p : ℝ) ^ 2) + 1) := hcard_real
      _ = (L : ℝ) * (∑ p ∈ badP, (1 : ℝ) / ((p : ℝ) ^ 2)) + (#badP : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (L : ℝ) * (1 / (y : ℝ)) + (K : ℝ) := by
          have h1 := sum_inv_sq_gt_le y K (by omega)
          have h2 : (#badP : ℝ) ≤ (K : ℝ) := by
            have : #badP ≤ K := by
              calc #badP ≤ #(Finset.Icc (y + 1) K) := Finset.card_le_card (Finset.filter_subset _ _)
                _ ≤ #(Finset.Icc 1 K) := Finset.card_le_card (Finset.Icc_subset_Icc_left (by omega))
                _ = K := by simp
            exact_mod_cast this
          have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          nlinarith
      _ = (L : ℝ) / (y : ℝ) + (K : ℝ) := by ring
  -- Show `K ≤ L / y` (since `K ≤ √(2N) ≤ N^(2/3) / (2 * log N)` for `N ≥ 3^600`!)
  have hK_le : (K : ℝ) ≤ (L : ℝ) / (y : ℝ) := by
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg K) (by positivity)]
      have : K ^ 2 ≤ 2 * N := by simpa [sq] using Nat.sqrt_le (2 * N)
      exact_mod_cast this
    -- Prove `y * √(2N) ≤ N^(2/3) / 2`, i.e., `2 * √2 * y ≤ N^(1/6)`!
    have hlog_le_rpow : Real.log (N : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 6) := by
      have hpos6 : 0 < (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hN_posR _
      have h1 := Real.log_le_sub_one_of_pos hpos6
      rw [Real.log_rpow hN_posR] at h1
      linarith
    have hy_le_N16 : (y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) / Real.log 3 := by
      calc (y : ℝ) ≤ Real.log (N : ℝ) / (6 * Real.log 3) := hy_le
        _ ≤ (6 * (N : ℝ) ^ ((1 : ℝ) / 6)) / (6 * Real.log 3) := by gcongr
        _ = (N : ℝ) ^ ((1 : ℝ) / 6) / Real.log 3 := by field_simp [hlog3_pos.ne']
    -- Actually `y ≤ (N^(1/6))` isn't tight enough for `2*√2 * y ≤ N^(1/6)` unless we use `N^(1/12)`!
    have hlog_le_12 : Real.log (N : ℝ) ≤ 12 * (N : ℝ) ^ ((1 : ℝ) / 12) := by
      have hpos12 : 0 < (N : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hN_posR _
      have h1 := Real.log_le_sub_one_of_pos hpos12
      rw [Real.log_rpow hN_posR] at h1
      linarith
    have hN12_ge : (50 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
      have h1 : ((3 : ℝ) ^ (600 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 : ((3 : ℝ) ^ (600 : ℕ)) ^ ((1 : ℝ) / 12) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have h3 : ((3 : ℝ) ^ (600 : ℕ)) ^ ((1 : ℝ) / 12) = (3 : ℝ) ^ (50 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        norm_num
      have h4 : (50 : ℝ) ≤ (3 : ℝ) ^ (50 : ℕ) := by norm_num
      linarith
    have hlog3_gt_1 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have hy_le_2N12 : (y : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 12) := by
      calc (y : ℝ) ≤ Real.log (N : ℝ) / (6 * Real.log 3) := hy_le
        _ ≤ (12 * (N : ℝ) ^ ((1 : ℝ) / 12)) / (6 * 1) := by
            apply div_le_div₀ (by positivity) hlog_le_12 (by positivity) (by linarith)
        _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 12) := by ring
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hmul_le : (y : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
      have hsqrt_split : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
      have hrpow_id : (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 2) =
          (N : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hN_posR, ← Real.rpow_add hN_posR]
        congr 1; norm_num
      calc (y : ℝ) * (K : ℝ)
          ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 12)) * (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [← hsqrt_split]
            exact mul_le_mul hy_le_2N12 hK_le_sqrt (Nat.cast_nonneg K) (by positivity)
        _ ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 12)) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
            gcongr
        _ = 4 * ((N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 12) / 2) * ((N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
            have h4le : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) / 2 := by linarith
            gcongr
        _ = (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
            rw [← hrpow_id]; ring
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (y : ℝ))]
    linarith [mul_comm (K : ℝ) (y : ℝ)]
  -- Greedy induction: for every `t ≤ y / 4`, there exists `J ⊆ range L` of size `t` whose
  -- image `A = J.image (fun j ↦ 1 + j * M)` has `A + A` all squarefree!
  have hgreedy : ∀ t : ℕ, t ≤ y / 4 →
      ∃ J : Finset ℕ, J ⊆ Finset.range L ∧ J.card = t ∧
        ∀ j₁ ∈ J, ∀ j₂ ∈ J, Squarefree ((1 + j₁ * M) + (1 + j₂ * M)) := by
    intro t ht
    induction t with
    | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ t ih =>
      obtain ⟨J, hJL, hJcard, hJsq⟩ := ih (by omega)
      -- Count bad `j ∈ range L`:
      -- (1) `j ∈ J` (at most `t`),
      -- (2) `¬ Squarefree (2 + 2 * j * M)` = `¬ Squarefree (1 + j * M)` (wait: `2 * (1 + j*M)` is
      --     squarefree iff `1 + j*M` is squarefree, since `4 ∣ M` makes `1 + j*M` odd!),
      -- (3) for each `j₁ ∈ J`, `¬ Squarefree ((1 + j₁ * M) + (1 + j * M))`.
      let B_self : Finset ℕ := (Finset.range L).filter fun j ↦ ¬ Squarefree (1 + j * M)
      let B_pair : ℕ → Finset ℕ := fun j₁ ↦
        (Finset.range L).filter fun j ↦ ¬ Squarefree ((2 + j₁ * M) + j * M)
      let Bad : Finset ℕ := J ∪ B_self ∪ J.biUnion B_pair
      have hBself_le : (#B_self : ℝ) ≤ 2 * (L : ℝ) / (y : ℝ) := by
        have h1 := hbad_bound 1 (by omega) (fun p hp hpy j hdvd ↦ by
          have hp_mem : p ∈ (Finset.Icc 1 y).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpy⟩, hp⟩
          have hp2_M : p ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hp_mem
          have hp2_jM : p ^ 2 ∣ j * M := dvd_mul_of_dvd_right hp2_M j
          have hp2_1 : p ^ 2 ∣ 1 := (Nat.dvd_add_left hp2_jM).mp hdvd
          have : p ^ 2 ≤ 1 := Nat.le_of_dvd Nat.one_pos hp2_1
          have := hp.two_le; nlinarith)
        change (#((Finset.range L).filter fun j ↦ ¬ Squarefree (1 + j * M)) : ℝ) ≤ _
        linarith [show (L : ℝ) / (y : ℝ) + (L : ℝ) / (y : ℝ) = 2 * (L : ℝ) / (y : ℝ) by ring]
      have hBpair_le : ∀ j₁ ∈ J, (#(B_pair j₁) : ℝ) ≤ 2 * (L : ℝ) / (y : ℝ) := by
        intro j₁ hj₁
        have hj₁_lt : j₁ < L := Finset.mem_range.mp (hJL hj₁)
        have hj₁M_le : j₁ * M ≤ N - 1 := by
          have : j₁ ≤ (N - 1) / M := by omega
          calc j₁ * M ≤ ((N - 1) / M) * M := Nat.mul_le_mul_right M this
            _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) M
        have h1 := hbad_bound (2 + j₁ * M) (by omega) (fun p hp hpy j hdvd ↦ by
          have h := not_prime_sq_dvd_two_mod rfl
            (show M ∣ (1 + j₁ * M) - 1 by simp) (by omega)
            (show M ∣ (1 + j * M) - 1 by simp) (by omega) hp hpy
          exact h (by simpa [show (1 + j₁ * M) + (1 + j * M) = (2 + j₁ * M) + j * M by ring] using hdvd))
        change (#((Finset.range L).filter fun j ↦ ¬ Squarefree ((2 + j₁ * M) + j * M)) : ℝ) ≤ _
        linarith [show (L : ℝ) / (y : ℝ) + (L : ℝ) / (y : ℝ) = 2 * (L : ℝ) / (y : ℝ) by ring]
      have hBad_card : (#Bad : ℝ) < (L : ℝ) := by
        have hnat : #Bad ≤ #J + #B_self + ∑ j₁ ∈ J, #(B_pair j₁) := by
          calc #Bad ≤ #(J ∪ B_self) + #(J.biUnion B_pair) := Finset.card_union_le _ _
            _ ≤ (#J + #B_self) + ∑ j₁ ∈ J, #(B_pair j₁) :=
                Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
        have hreal : (#Bad : ℝ) ≤ (t : ℝ) + 2 * (L : ℝ) / (y : ℝ) + (t : ℝ) * (2 * (L : ℝ) / (y : ℝ)) := by
          have hsum : (∑ j₁ ∈ J, (#(B_pair j₁) : ℝ)) ≤ (t : ℝ) * (2 * (L : ℝ) / (y : ℝ)) := by
            calc ∑ j₁ ∈ J, (#(B_pair j₁) : ℝ)
                ≤ ∑ _j₁ ∈ J, (2 * (L : ℝ) / (y : ℝ)) := Finset.sum_le_sum hBpair_le
              _ = (t : ℝ) * (2 * (L : ℝ) / (y : ℝ)) := by
                  rw [Finset.sum_const, hJcard, nsmul_eq_mul]
          have hnatR : (#Bad : ℝ) ≤ (#J : ℝ) + (#B_self : ℝ) + ∑ j₁ ∈ J, (#(B_pair j₁) : ℝ) := by
            exact_mod_cast hnat
          rw [hJcard] at hnatR
          linarith
        have ht_le : ((t + 1 : ℕ) : ℝ) ≤ (y : ℝ) / 4 := by
          have : 4 * (t + 1) ≤ y := by omega
          have : (4 : ℝ) * ((t + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast this
          linarith
        have ht_lt_L4 : (t : ℝ) < (L : ℝ) / 4 := by
          -- `t ≤ y / 4` and `y ≤ 2 N^(1/12)`, while `L ≥ N^(2/3)/2`, so `4*t ≤ y < L`!
          have hy_lt_L : (y : ℝ) < (L : ℝ) := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
              have : 1 ≤ K := Nat.le_sqrt.mpr (by omega)
              exact_mod_cast this
            have h1 : (y : ℝ) ≤ (L : ℝ) := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < (y : ℝ))).mp (le_trans hK1 hK_le)
              linarith
            -- Strict since `K ≥ 100`
            have hK2 : (2 : ℝ) ≤ (K : ℝ) := by
              have : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
              exact_mod_cast this
            have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (y : ℝ))).mp (le_trans hK2 hK_le)
            have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
            nlinarith
          have : (t : ℝ) ≤ (y : ℝ) / 4 := by push_cast at ht_le; linarith
          linarith
        have hfrac : (t + 1 : ℝ) * (2 * (L : ℝ) / (y : ℝ)) ≤ (L : ℝ) / 2 := by
          have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
          have ht_le' : (t : ℝ) + 1 ≤ (y : ℝ) / 4 := by exact_mod_cast ht_le
          have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          calc ((t : ℝ) + 1) * (2 * (L : ℝ) / (y : ℝ))
              ≤ ((y : ℝ) / 4) * (2 * (L : ℝ) / (y : ℝ)) := by gcongr
            _ = (L : ℝ) / 2 := by field_simp [hy_pos.ne']; ring
        linarith
      have hdiff_ne : ((Finset.range L) \ Bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.range L ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : L ≤ #Bad := by simpa [Finset.card_range] using Finset.card_le_card hsub
        have : (L : ℝ) ≤ (#Bad : ℝ) := by exact_mod_cast hle
        linarith
      obtain ⟨j, hj⟩ := hdiff_ne
      rw [Finset.mem_sdiff] at hj
      have hjL : j ∈ Finset.range L := hj.1
      have hj_not_J : j ∉ J := fun h ↦ hj.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hj_sq1 : Squarefree (1 + j * M) := by
        by_contra hns
        exact hj.2 (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hjL, hns⟩)))
      have hj_pair : ∀ j₁ ∈ J, Squarefree ((2 + j₁ * M) + j * M) := by
        intro j₁ hj₁
        by_contra hns
        exact hj.2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j₁, hj₁, Finset.mem_filter.mpr ⟨hjL, hns⟩⟩))
      refine ⟨insert j J, Finset.insert_subset_iff.mpr ⟨hjL, hJL⟩,
        by rw [Finset.card_insert_of_notMem hj_not_J, hJcard], ?_⟩
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with haeq | haJ <;> rcases Finset.mem_insert.mp hb with hbeq | hbJ
      · rw [haeq, hbeq, show (1 + j * M) + (1 + j * M) = 2 * (1 + j * M) by ring]
        have h2M : 2 ∣ M := by
          have h2mem : 2 ∈ (Finset.Icc 1 y).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
          exact dvd_trans (dvd_pow_self 2 (by norm_num)) (Finset.dvd_prod_of_mem _ h2mem)
        have hcop2 : Nat.Coprime 2 (1 + j * M) := by
          rw [Nat.prime_two.coprime_iff_not_dvd]
          intro h2dvd
          have h2jM : 2 ∣ j * M := dvd_mul_of_dvd_right h2M j
          have : 2 ∣ 1 := (Nat.dvd_add_left h2jM).mp h2dvd
          omega
        exact (Nat.squarefree_mul hcop2).mpr ⟨Nat.prime_two.squarefree, hj_sq1⟩
      · rw [haeq]
        have h := hj_pair b hbJ
        rwa [show (1 + j * M) + (1 + b * M) = (2 + b * M) + j * M by ring]
      · rw [hbeq]
        have h := hj_pair a haJ
        rwa [show (1 + a * M) + (1 + j * M) = (2 + a * M) + j * M by ring]
      · exact hJsq a haJ b hbJ
  -- Extract `A` of size `y / 4`!
  obtain ⟨J, hJL, hJcard, hJsq⟩ := hgreedy (y / 4) le_rfl
  let A : Finset ℕ := J.image (fun j ↦ 1 + j * M)
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp ha
    have hjL : j < L := Finset.mem_range.mp (hJL hjJ)
    have hjM : j * M ≤ N - 1 := by
      have : j ≤ (N - 1) / M := by omega
      calc j * M ≤ ((N - 1) / M) * M := Nat.mul_le_mul_right M this
        _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) M
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA_sq : ∀ n ∈ A + A, Squarefree n := by
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
    exact hJsq j₁ hj₁ j₂ hj₂
  have hA_card : A.card = y / 4 := by
    rw [Finset.card_image_of_injective J (fun x y hxy ↦ by
      have : x * M = y * M := by omega
      exact mul_right_cancel₀ hM_pos.ne' this), hJcard]
  have hbdd : BddAbove {k : ℕ | ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 N ∧ (∀ n ∈ B + B, Squarefree n) ∧ B.card = k} := by
    refine ⟨N, ?_⟩
    rintro k ⟨B, hBN, -, rfl⟩
    calc B.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hBN
      _ = N := by simp
  have hf_ge : y / 4 ≤ f N := le_csSup hbdd ⟨A, hA_sub, hA_sq, hA_card⟩
  -- Finally `log N ≤ (32 * log 3) * (y / 4) ≤ (32 * log 3) * f N`!
  have hy_lb : Real.log (N : ℝ) / (6 * Real.log 3) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
  have hy4_lb : (y : ℝ) / 4 - 1 ≤ ((y / 4 : ℕ) : ℝ) := by
    have : y < 4 * (y / 4 + 1) := by omega
    have : (y : ℝ) < 4 * (((y / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hf_geR : ((y / 4 : ℕ) : ℝ) ≤ (f N : ℝ) := by exact_mod_cast hf_ge
  have hy_ge_100R : (100 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge_100
  have hstep1 : (y : ℝ) / 5 ≤ ((y / 4 : ℕ) : ℝ) := by linarith
  have hstep2 : Real.log (N : ℝ) / (6 * Real.log 3) ≤ (101 / 100 : ℝ) * (y : ℝ) := by linarith
  have hfinal : Real.log (N : ℝ) ≤ 32 * Real.log 3 * ((y / 4 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hstep2 (by positivity : 0 ≤ 6 * Real.log 3)
    have hsimp : Real.log (N : ℝ) / (6 * Real.log 3) * (6 * Real.log 3) = Real.log (N : ℝ) := by
      field_simp [hlog3_pos.ne']
    rw [hsimp] at hmul
    nlinarith
  have hC_nn : 0 ≤ 32 * Real.log 3 := by positivity
  nlinarith

#print axioms erdos_1109.variants.erdos_sarkozy_upper
#print axioms erdos_1109.variants.erdos_sarkozy_lower

end Erdos1109
