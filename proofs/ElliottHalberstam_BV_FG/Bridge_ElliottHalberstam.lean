import PaperLib.NumberTheory.Sieve.BombieriVinogradovLi
import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam
import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient

/-!
# Bridge: PaperLib (`BombieriVinogradovLi` + `ElliottHalberstam`) -> FormalConjectures/Wikipedia/ElliottHalberstamConjecture

This file reproduces verbatim all definitions and both unlinked `research solved` theorem statements
from `FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean` (0 open PRs!) and proves:
1. `ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov`
   (`@[category research solved, AMS 11]`, UNLINKED!) — **The Bombieri–Vinogradov Theorem**
2. `ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville`
   (`@[category research solved, AMS 11]`, UNLINKED!) — **Failure at `θ = 1` (Friedlander–Granville)**

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Filter Finset

-- ============================================================================
-- Verbatim helper from FormalConjecturesForMathlib/NumberTheory/PrimesInAP.lean
-- ============================================================================

def fcPrimeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

namespace ElliottHalberstamConjecture

-- ============================================================================
-- Verbatim definition from FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean
-- ============================================================================

noncomputable def E (x q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|

-- ============================================================================
-- Bridge lemmas between FormalConjectures and PaperLib
-- ============================================================================

private lemma fcPrimeCountingMod_eq_paperlib (x q : ℕ) (a : ZMod q) [NeZero q] :
    fcPrimeCountingMod x q a = Nat.primeCountingMod (x : ℝ) q (a.val : ℤ) := by
  unfold fcPrimeCountingMod
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpx, hp, hmod⟩
    refine ⟨⟨hp.pos, by omega⟩, hp, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [ZMod.natCast_zmod_val] using hmod
  · rintro ⟨⟨_, hpx⟩, hp, hmod⟩
    refine ⟨by omega, hp, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff] at hmod
    simpa [ZMod.natCast_zmod_val] using hmod

private lemma E_eq_maxPrimeCountingModError (x q : ℕ) (hq : 1 ≤ q) :
    E x q = Nat.maxPrimeCountingModError (x : ℝ) q := by
  have : NeZero q := ⟨by omega⟩
  rw [E, Nat.maxPrimeCountingModError_def, Nat.floor_natCast]
  have hne : Nonempty (ZMod q)ˣ := ⟨1⟩
  have hbdd : BddAbove (Set.range fun a : (ZMod q)ˣ =>
      |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    rw [fcPrimeCountingMod_eq_paperlib]
    have hcop : (a.val.val).Coprime q := (ZMod.isUnit_iff_coprime a.val.val q).mp <| by
      simp
    have hmem : a.val.val ∈ (Finset.range q).filter (·.Coprime q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.val.val_lt, hcop⟩
    have hle : Real.toNNReal |(Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
        (x.primeCounting : ℝ) / (q.totient : ℝ)| ≤
        ((Finset.range q).filter (·.Coprime q)).sup (fun r : ℕ =>
          Real.toNNReal |(Nat.primeCountingMod (x : ℝ) q (r : ℤ) : ℝ) -
            (x.primeCounting : ℝ) / (q.totient : ℝ)|) :=
      Finset.le_sup (f := fun r : ℕ =>
        Real.toNNReal |(Nat.primeCountingMod (x : ℝ) q (r : ℤ) : ℝ) -
          (x.primeCounting : ℝ) / (q.totient : ℝ)|) hmem
    have hcast : (Real.toNNReal |(Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
        (x.primeCounting : ℝ) / (q.totient : ℝ)| : ℝ) ≤ _ := NNReal.coe_le_coe.mpr hle
    rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcast
  · have hfilt_ne : ((Finset.range q).filter (·.Coprime q)).Nonempty := by
      rcases eq_or_lt_of_le hq with rfl | hq1
      · exact ⟨0, by decide⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq1, Nat.coprime_one_left q⟩⟩
    have hle_nn : (((Finset.range q).filter (·.Coprime q)).sup fun r : ℕ =>
        Real.toNNReal |(Nat.primeCountingMod (x : ℝ) q (r : ℤ) : ℝ) -
          (x.primeCounting : ℝ) / (q.totient : ℝ)|) ≤
        Real.toNNReal (⨆ a : (ZMod q)ˣ,
          |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|) := by
      refine Finset.sup_le fun r hr => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hr
      have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr.2
      obtain ⟨a, ha⟩ := hu
      have hval : a.val.val = r := by
        have h1 : (a : ZMod q) = (r : ZMod q) := ha
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hr.1]
      refine Real.toNNReal_le_toNNReal ?_
      have hterm : |(Nat.primeCountingMod (x : ℝ) q (r : ℤ) : ℝ) -
          (x.primeCounting : ℝ) / (q.totient : ℝ)| =
          |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)| := by
        rw [fcPrimeCountingMod_eq_paperlib, hval]
      rw [hterm]
      exact le_ciSup hbdd a
    have hsup_nn : 0 ≤ ⨆ a : (ZMod q)ˣ,
        |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)| :=
      le_ciSup_of_le hbdd (1 : (ZMod q)ˣ) (abs_nonneg _)
    calc
      ((((Finset.range q).filter (·.Coprime q)).sup fun r : ℕ =>
          Real.toNNReal |(Nat.primeCountingMod (x : ℝ) q (r : ℤ) : ℝ) -
            (x.primeCounting : ℝ) / (q.totient : ℝ)| : NNReal) : ℝ)
        ≤ (Real.toNNReal (⨆ a : (ZMod q)ˣ,
            |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|) : ℝ) :=
          NNReal.coe_le_coe.mpr hle_nn
      _ = ⨆ a : (ZMod q)ˣ,
            |(fcPrimeCountingMod x q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)| :=
          Real.coe_toNNReal _ hsup_nn

private lemma E_nonneg (x q : ℕ) (hq : 1 ≤ q) : 0 ≤ E x q := by
  rw [E_eq_maxPrimeCountingModError x q hq]
  exact Nat.maxPrimeCountingModError_nonneg (x : ℝ) q

private lemma E_one_right (x : ℕ) : E x 1 = 0 := by
  rw [E_eq_maxPrimeCountingModError x 1 le_rfl]
  exact Nat.maxPrimeCountingModError_one_right (x : ℝ)

private lemma maxPrimeCountingModError_eq_floor (x : ℝ) (_hx : 0 ≤ x) (q : ℕ) :
    Nat.maxPrimeCountingModError x q = Nat.maxPrimeCountingModError (⌊x⌋₊ : ℝ) q := by
  rw [Nat.maxPrimeCountingModError_def, Nat.maxPrimeCountingModError_def, Nat.floor_natCast]
  congr 1
  refine Finset.sup_congr rfl fun r _ => ?_
  have hpi : Nat.primeCountingMod x q (r : ℤ) = Nat.primeCountingMod (⌊x⌋₊ : ℝ) q (r : ℤ) := by
    rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast]
  rw [hpi]

private lemma primeCountingMod_one_eq_primeCounting (x : ℕ) :
    Nat.primeCountingMod (x : ℝ) 1 (0 : ℤ) = x.primeCounting := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Icc_one]
  congr 1
  ext p
  simp [Int.modEq_one]

private lemma E_le_liError_add (x q : ℕ) (hx : 2 ≤ x) (hq : 1 ≤ q) :
    E x q ≤ Nat.maxPrimeCountingLiModError (x : ℝ) q +
      Nat.maxPrimeCountingLiModError (x : ℝ) 1 / (q.totient : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  rw [E]
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h1 : |(x.primeCounting : ℝ) - TauCeti.Real.logIntegral (x : ℝ)| ≤
      Nat.maxPrimeCountingLiModError (x : ℝ) 1 := by
    have h := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
      hx2 le_rfl le_rfl (a := (0 : ℤ)) isCoprime_one_right
    simpa [primeCountingMod_one_eq_primeCounting, Nat.totient_one] using h
  refine ciSup_le fun a => ?_
  rw [fcPrimeCountingMod_eq_paperlib]
  have hcop : IsCoprime (a.val.val : ℤ) (q : ℤ) := by
    have hc : (a.val.val).Coprime q := (ZMod.isUnit_iff_coprime a.val.val q).mp <| by
      simp
    exact_mod_cast hc.isCoprime
  have hqerr := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
    hx2 le_rfl hq hcop
  have hsplit : (Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
      (x.primeCounting : ℝ) / (q.totient : ℝ) =
      ((Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
        TauCeti.Real.logIntegral (x : ℝ) / (q.totient : ℝ)) +
      ((TauCeti.Real.logIntegral (x : ℝ) - (x.primeCounting : ℝ)) / (q.totient : ℝ)) := by
    ring
  rw [hsplit]
  calc
    |((Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
        TauCeti.Real.logIntegral (x : ℝ) / (q.totient : ℝ)) +
      ((TauCeti.Real.logIntegral (x : ℝ) - (x.primeCounting : ℝ)) / (q.totient : ℝ))|
      ≤ |((Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
          TauCeti.Real.logIntegral (x : ℝ) / (q.totient : ℝ))| +
        |(TauCeti.Real.logIntegral (x : ℝ) - (x.primeCounting : ℝ)) / (q.totient : ℝ)| :=
          abs_add_le _ _
    _ = |((Nat.primeCountingMod (x : ℝ) q (a.val.val : ℤ) : ℝ) -
          TauCeti.Real.logIntegral (x : ℝ) / (q.totient : ℝ))| +
        |(x.primeCounting : ℝ) - TauCeti.Real.logIntegral (x : ℝ)| / (q.totient : ℝ) := by
          rw [abs_div, abs_of_pos htot_pos, abs_sub_comm (TauCeti.Real.logIntegral (x : ℝ))]
    _ ≤ Nat.maxPrimeCountingLiModError (x : ℝ) q +
        Nat.maxPrimeCountingLiModError (x : ℝ) 1 / (q.totient : ℝ) :=
          add_le_add hqerr (div_le_div_of_nonneg_right h1 htot_pos.le)

-- ============================================================================
-- Target theorems (verbatim signatures from FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean)
-- ============================================================================

theorem elliott_halberstam.variants.bombieri_vinogradov (θ : ℝ) (hθ : θ < 1 / 2) (A : ℝ)
    (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A := by
  by_cases hθ0 : θ ≤ 0
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hpow : (x : ℝ) ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hθ0
    have hfl : ⌊(x : ℝ) ^ θ⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one hpow
    have hzero : ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqmem := Finset.mem_Icc.mp hq
      have hq1 : q = 1 := by omega
      rw [hq1, E_one_right]
    rw [hzero]
    positivity
  · push Not at hθ0
    obtain ⟨B, hB, C₁, hC₁, hBV⟩ :=
      Nat.exists_sum_Icc_maxPrimeCountingLiModError_le (A + 1) (by linarith)
    have hδ : 0 < 1 / 2 - θ := by linarith
    have htend : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ B / (x : ℝ) ^ (1 / 2 - θ))
        atTop (nhds 0) := by
      have h0 := (isLittleO_log_rpow_rpow_atTop B hδ).tendsto_div_nhds_zero
      exact h0.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ x : ℕ in atTop,
        (Real.log (x : ℝ)) ^ B / (x : ℝ) ^ (1 / 2 - θ) ≤ 1 :=
      htend.eventually (Iic_mem_nhds zero_lt_one)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    let N := max N₀ 3
    let C_large : ℝ := 9 * C₁
    have hC_large_pos : 0 < C_large := by positivity
    -- Cleanly bound finite prefix `2 < x < N` without needing `S_small.Nonempty`
    let f_ratio : ℕ → ℝ := fun x =>
      (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q) * (Real.log (x : ℝ) ^ A / (x : ℝ))
    let C : ℝ := max C_large (1 + ∑ x ∈ Finset.Ioo 2 N, max (f_ratio x) 0)
    have hC_pos : 0 < C := lt_of_lt_of_le hC_large_pos (le_max_left _ _)
    refine ⟨C, hC_pos, fun x hx => ?_⟩
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 3 ≤ x)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
      have he : Real.exp 1 ≤ (x : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    by_cases hxN : N ≤ x
    · have hxN0 : N₀ ≤ x := le_trans (le_max_left _ _) hxN
      have hrat : (Real.log (x : ℝ)) ^ B / (x : ℝ) ^ (1 / 2 - θ) ≤ 1 := hN₀ x hxN0
      have hQ_le : (⌊(x : ℝ) ^ θ⌋₊ : ℝ) ≤ Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
        have hfl_le : (⌊(x : ℝ) ^ θ⌋₊ : ℝ) ≤ (x : ℝ) ^ θ :=
          Nat.floor_le (Real.rpow_nonneg hx_pos.le θ)
        have hpow_le : (x : ℝ) ^ θ ≤ Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
          rw [Real.sqrt_eq_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)]
          have hmul := (div_le_one (Real.rpow_pos_of_pos hx_pos (1 / 2 - θ))).mp hrat
          calc
            (x : ℝ) ^ θ * (Real.log (x : ℝ)) ^ B
                ≤ (x : ℝ) ^ θ * (x : ℝ) ^ (1 / 2 - θ) :=
                  mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hx_pos.le θ)
            _ = (x : ℝ) ^ (θ + (1 / 2 - θ)) := (Real.rpow_add hx_pos θ (1 / 2 - θ)).symm
            _ = (x : ℝ) ^ (1 / 2 : ℝ) := by ring_nf
        exact hfl_le.trans hpow_le
      set Q : ℕ := ⌊(x : ℝ) ^ θ⌋₊
      have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow (by linarith) hθ0.le)
      have hQ_le_x : (Q : ℝ) ≤ (x : ℝ) := by
        have h1 : (Q : ℝ) ≤ (x : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hx_pos.le θ)
        have h2 : (x : ℝ) ^ θ ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        simpa using h1.trans h2
      have hbv := hBV (x : ℝ) hx3 Q hQ_le
      have h1_le_sum : Nat.maxPrimeCountingLiModError (x : ℝ) 1 ≤
          ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError (x : ℝ) q :=
        Finset.single_le_sum (fun q _ => Nat.maxPrimeCountingLiModError_nonneg (x : ℝ) q)
          (Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩)
      have h1_bd : Nat.maxPrimeCountingLiModError (x : ℝ) 1 ≤
          C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 1) := h1_le_sum.trans hbv
      have hrec : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 8 * Real.log (x : ℝ) := by
        have hdef : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) =
            Nat.reciprocalTotientSum Q := by
          rw [Nat.reciprocalTotientSum_def]
        rw [hdef]
        have hle1 := Nat.reciprocalTotientSum_le hQ1
        have hlogQ : Real.log (Q : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_x
        linarith
      have hsum_le : ∑ q ∈ Finset.Icc 1 Q, E x q ≤
          (∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError (x : ℝ) q) +
          Nat.maxPrimeCountingLiModError (x : ℝ) 1 *
            (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) := by
        calc
          ∑ q ∈ Finset.Icc 1 Q, E x q
              ≤ ∑ q ∈ Finset.Icc 1 Q, (Nat.maxPrimeCountingLiModError (x : ℝ) q +
                  Nat.maxPrimeCountingLiModError (x : ℝ) 1 / (q.totient : ℝ)) :=
                Finset.sum_le_sum fun q hq => E_le_liError_add x q (by omega) (Finset.mem_Icc.mp hq).1
          _ = (∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError (x : ℝ) q) +
              ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError (x : ℝ) 1 *
                ((1 : ℝ) / (q.totient : ℝ)) := by
                rw [Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [← Finset.mul_sum]
      have hlogA1 : (Real.log (x : ℝ)) ^ (A + 1) = (Real.log (x : ℝ)) ^ A * Real.log (x : ℝ) := by
        rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have hterm1 : ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError (x : ℝ) q ≤
          C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        refine hbv.trans ?_
        rw [hlogA1]
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos A)
          (le_mul_of_one_le_right (Real.rpow_nonneg hlog_pos.le A) hlog_ge1)
      have hterm2 : Nat.maxPrimeCountingLiModError (x : ℝ) 1 *
          (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤
          8 * C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        have hnn_sum : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        calc
          Nat.maxPrimeCountingLiModError (x : ℝ) 1 *
              (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ))
              ≤ (C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 1)) * (8 * Real.log (x : ℝ)) :=
                mul_le_mul h1_bd hrec hnn_sum (by positivity)
          _ = 8 * C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
                rw [hlogA1]
                field_simp [hlog_pos.ne']
      have hCl : C_large * (x : ℝ) / (Real.log (x : ℝ)) ^ A ≤
          C * (x : ℝ) / (Real.log (x : ℝ)) ^ A :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le)
          (Real.rpow_nonneg hlog_pos.le A)
      have hcomb : C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ A +
          8 * C₁ * (x : ℝ) / (Real.log (x : ℝ)) ^ A =
          C_large * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        dsimp [C_large]; ring
      linarith [hsum_le, hterm1, hterm2, hCl, hcomb]
    · have hx_mem : x ∈ Finset.Ioo 2 N := Finset.mem_Ioo.mpr ⟨hx, by omega⟩
      have hfr_le : f_ratio x ≤ C := by
        have h1 : f_ratio x ≤ max (f_ratio x) 0 := le_max_left _ _
        have h2 : max (f_ratio x) 0 ≤ ∑ y ∈ Finset.Ioo 2 N, max (f_ratio y) 0 :=
          Finset.single_le_sum (fun _ _ => le_max_right _ _) hx_mem
        have h3 : 1 + ∑ y ∈ Finset.Ioo 2 N, max (f_ratio y) 0 ≤ C := le_max_right _ _
        linarith
      have hmul := mul_le_mul_of_nonneg_right hfr_le
        (div_nonneg hx_pos.le (Real.rpow_nonneg hlog_pos.le A))
      have hne : Real.log (x : ℝ) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlog_pos A).ne'
      have hlhs : f_ratio x * ((x : ℝ) / Real.log (x : ℝ) ^ A) =
          ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q := by
        dsimp [f_ratio]
        field_simp [hx_pos.ne', hne]
      have hrhs : C * ((x : ℝ) / Real.log (x : ℝ) ^ A) = C * (x : ℝ) / Real.log (x : ℝ) ^ A := by
        ring
      linarith

theorem elliott_halberstam.variants.friedlander_granville :
    ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 x, E x q ≤ C * x / Real.log x ^ A := by
  intro h
  apply Nat.not_hasPrimeDistributionLevel_one
  intro A hA
  obtain ⟨C, hC, hbd⟩ := h A hA
  let C' : ℝ := max (C * (2 : ℝ) ^ A) (4 * (Real.log 3) ^ A)
  have hC'_pos : 0 < C' :=
    lt_of_lt_of_le (mul_pos hC (Real.rpow_pos_of_pos zero_lt_two A)) (le_max_left _ _)
  refine ⟨C', hC'_pos, fun x hx => ?_⟩
  rw [Real.rpow_one]
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hx3 : x < 3
  · have hfl : ⌊x⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by linarith)]
      norm_num
      exact ⟨hx, hx3⟩
    rw [hfl]
    have hsum_le : ∑ q ∈ Finset.Icc 1 2, Nat.maxPrimeCountingModError x q ≤ 4 := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
        Nat.maxPrimeCountingModError_one_right, zero_add,
        maxPrimeCountingModError_eq_floor x (by linarith) 2, hfl]
      rw [← E_eq_maxPrimeCountingModError 2 2 (by decide), E]
      refine ciSup_le fun a => ?_
      have htot : (2 : ℕ).totient = 1 := by decide
      have hpi2 : Nat.primeCounting 2 = 1 := by decide
      have hmod_le : fcPrimeCountingMod 2 2 a ≤ 3 := by
        unfold fcPrimeCountingMod
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hmodR : (fcPrimeCountingMod 2 2 a : ℝ) ≤ 3 := by exact_mod_cast hmod_le
      have hnn : (0 : ℝ) ≤ (fcPrimeCountingMod 2 2 a : ℝ) := Nat.cast_nonneg _
      rw [htot, hpi2, Nat.cast_one, div_one, abs_le]
      constructor <;> linarith
    have hlog_le : Real.log x ≤ Real.log 3 := Real.log_le_log hx_pos hx3.le
    have hpow_le : (Real.log x) ^ A ≤ (Real.log 3) ^ A :=
      Real.rpow_le_rpow hlog_pos.le hlog_le hA.le
    have hC'2 : 4 * (Real.log 3) ^ A ≤ C' := le_max_right _ _
    have h4 : (4 : ℝ) ≤ C' * x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
      calc
        4 * (Real.log x) ^ A ≤ 4 * (Real.log 3) ^ A :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ C' := hC'2
        _ ≤ C' * x := le_mul_of_one_le_right hC'_pos.le (by linarith)
    exact hsum_le.trans h4
  · push Not at hx3
    set n : ℕ := ⌊x⌋₊
    have hn3 : 3 ≤ n := Nat.le_floor hx3
    have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log x ≤ 2 * Real.log (n : ℝ) := by
      have hx_le_sq : x ≤ (n : ℝ) ^ 2 := by
        have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        nlinarith
      calc
        Real.log x ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hx_pos hx_le_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have hpow_le : (Real.log x) ^ A ≤ (2 : ℝ) ^ A * (Real.log (n : ℝ)) ^ A := by
      calc
        (Real.log x) ^ A ≤ (2 * Real.log (n : ℝ)) ^ A :=
          Real.rpow_le_rpow hlog_pos.le hlog_le hA.le
        _ = (2 : ℝ) ^ A * (Real.log (n : ℝ)) ^ A :=
          Real.mul_rpow (by norm_num) hlogn_pos.le
    have hsum_eq : ∑ q ∈ Finset.Icc 1 n, Nat.maxPrimeCountingModError x q =
        ∑ q ∈ Finset.Icc 1 n, E n q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [maxPrimeCountingModError_eq_floor x hx_pos.le q,
        E_eq_maxPrimeCountingModError n q (Finset.mem_Icc.mp hq).1]
    rw [hsum_eq]
    have hmain := hbd n (by omega)
    have hC'1 : C * (2 : ℝ) ^ A ≤ C' := le_max_left _ _
    calc
      ∑ q ∈ Finset.Icc 1 n, E n q
          ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ A := hmain
      _ ≤ C * x / (Real.log (n : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le_x hC.le)
            (Real.rpow_nonneg hlogn_pos.le A)
      _ = (C * (2 : ℝ) ^ A) * x / ((2 : ℝ) ^ A * (Real.log (n : ℝ)) ^ A) := by
          have h2A : (2 : ℝ) ^ A ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two A).ne'
          field_simp [h2A]
      _ ≤ (C * (2 : ℝ) ^ A) * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos A) hpow_le
      _ ≤ C' * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC'1 hx_pos.le)
            (Real.rpow_nonneg hlog_pos.le A)

end ElliottHalberstamConjecture

#print axioms ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov
#print axioms ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville
