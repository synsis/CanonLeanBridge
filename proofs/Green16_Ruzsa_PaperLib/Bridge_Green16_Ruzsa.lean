import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bridge for `FormalConjectures/GreensOpenProblems/16.lean` (`green_16_lower_bound`)

Closes `Green16.green_16_lower_bound` (**Ruzsa 1993**, $f(N) \gg N^{1/2}$ for subsets of $[1, N]$
avoiding distinct solutions to $x + 3y = 2z + 2w$):
1. For any prime $p \equiv 5 \pmod{12}$, $3$ is a quadratic non-residue mod $p$ by quadratic
   reciprocity.
2. The modular parabola $A_p = \{1 + t + 4 p (t^2 \bmod p) \mid 0 \le t < p\} \subseteq [1, 4p^2]$
   has cardinality $p$ and is `SolutionFree`: any solution $x + 3y = 2z + 2w$ splits cleanly into
   $a + 3b = 2c + 2d$ and $a^2 + 3b^2 \equiv 2c^2 + 2d^2 \pmod p$, which implies
   $3(a - b)^2 \equiv (2(c - d))^2 \pmod p$ in $\mathbb{Z}/p\mathbb{Z}$, forcing $a = b$ and hence
   $x = y$.
3. `PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution.exists_bombieri_vinogradov_primeCountingMod`
   supplies a prime $p \equiv 5 \pmod{12}$ in $(\sqrt{N}/4, \sqrt{N}/2]$ for all sufficiently large
   $N$, yielding $f(N) \ge p > \frac{1}{4} N^{1/2}$.
-/

open Finset Real Filter Topology Asymptotics

namespace BridgeGreen16

/-! ### 1. Quadratic non-residuacity of 3 mod primes p ≡ 5 (mod 12) -/

private lemma not_isSquare_three_of_mod_twelve_eq_five {p : ℕ} (hp : p.Prime)
    (hmod : p % 12 = 5) : ¬ IsSquare (3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 := by omega
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3)
    hp4 (by decide : (3 : ℕ) ≠ 2)
  have hp3_mod : (p : ZMod 3) = 2 := by
    have h1 : p % 3 = 2 := by omega
    rw [← ZMod.natCast_mod, h1]
    norm_cast
  have hleg3 : legendreSym 3 (p : ℤ) = -1 := by
    have hcast : ((p : ℤ) : ZMod 3) = (2 : ZMod 3) := by simpa using hp3_mod
    have hsq : ¬ IsSquare (2 : ZMod 3) := by decide
    rw [legendreSym.eq_neg_one_iff]
    rwa [hcast]
  have hlegp : legendreSym p (3 : ℤ) = -1 := by
    simpa [hleg3] using hrec.symm
  rw [legendreSym.eq_neg_one_iff] at hlegp
  simpa using hlegp

/-! ### 2. Modular parabola construction avoiding x + 3y = 2z + 2w -/

private def parabolaMap (p t : ℕ) : ℕ := 1 + t + 4 * p * (t ^ 2 % p)

private lemma parabolaMap_inj {p : ℕ} (hp : 0 < p) {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : parabolaMap p a = parabolaMap p b) : a = b := by
  unfold parabolaMap at h
  have h1 : a + 4 * p * (a ^ 2 % p) = b + 4 * p * (b ^ 2 % p) := by omega
  have hmod := congrArg (· % (4 * p)) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a < 4 * p by omega),
    Nat.mod_eq_of_lt (show b < 4 * p by omega)] at hmod
  exact hmod

private lemma parabolaMap_mem_Icc {p N t : ℕ} (hp : 0 < p) (ht : t < p) (hN : 4 * p ^ 2 ≤ N) :
    parabolaMap p t ∈ Icc 1 N := by
  rw [mem_Icc]
  unfold parabolaMap
  have hmod : t ^ 2 % p < p := Nat.mod_lt _ hp
  have h1 : 4 * p * (t ^ 2 % p) ≤ 4 * p * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 4 * p * (p - 1) + 4 * p = 4 * p ^ 2 := by
    cases p with
    | zero => omega
    | succ q => simp only [Nat.add_sub_cancel]; ring
  have h3 : 1 + t + 4 * p * (t ^ 2 % p) ≤ 4 * p ^ 2 := by omega
  exact ⟨by omega, h3.trans hN⟩

/-! ### 3. Dyadic existence of primes p ≡ 5 (mod 12) via Bombieri–Vinogradov -/

private lemma logIntegral_sub_half_ge {x : ℝ} (hx : 4 ≤ x) :
    x / (2 * Real.log x) ≤ TauCeti.Real.logIntegral x - TauCeti.Real.logIntegral (x / 2) := by
  have hx2 : 2 ≤ x / 2 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 x) := by
    refine ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))
      fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1]))
  have hint1 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume 2 (x / 2) :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume (x / 2) x :=
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hsplit : TauCeti.Real.logIntegral x - TauCeti.Real.logIntegral (x / 2) =
      ∫ t in (x / 2)..x, (Real.log t)⁻¹ := by
    unfold TauCeti.Real.logIntegral
    have := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  rw [hsplit]
  have hconst : ∫ _t in (x / 2)..x, (Real.log x)⁻¹ = x / (2 * Real.log x) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hlogx_pos.ne']
    ring
  rw [← hconst]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2 ?_
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
  exact inv_anti₀ hlogt_pos (Real.log_le_log (by linarith) ht.2)

private lemma exists_prime_five_mod_twelve_dyadic :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p % 12 = 5 ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨B, hB, C, hC, hBV⟩ := Nat.exists_bombieri_vinogradov_primeCountingMod 2 (by norm_num)
  have hlog_sqrt : Tendsto (fun x : ℝ => Real.sqrt x / (Real.log x) ^ B) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ B / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ B / x ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    simp only [Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have h12 : ∀ᶠ x : ℝ in atTop, (12 : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B :=
    hlog_sqrt.eventually_ge_atTop 12
  have hlog_big : ∀ᶠ x : ℝ in atTop, 16 * C < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop (16 * C)
  filter_upwards [eventually_ge_atTop (4 : ℝ), h12, hlog_big] with x hx4 hx12 hxlog
  have hx2 : 2 ≤ x := by linarith
  have hxhalf2 : 2 ≤ x / 2 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hBV12 := hBV x hx2 12 hx12
  have h12_mem : (12 : ℕ) ∈ Finset.Icc 1 ⌊(12 : ℝ)⌋₊ := by
    rw [Finset.mem_Icc]
    have : ⌊(12 : ℝ)⌋₊ = 12 := by norm_num
    omega
  have herr_le : Nat.maxPrimeCountingLiModErrorInterval x 12 ≤ C * x / (Real.log x) ^ (2 : ℝ) := by
    have hsingle : Nat.maxPrimeCountingLiModErrorInterval x 12 ≤
        ∑ q ∈ Finset.Icc 1 ⌊(12 : ℝ)⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q :=
      Finset.single_le_sum (fun q _ => Nat.maxPrimeCountingLiModErrorInterval_nonneg x q) h12_mem
    exact hsingle.trans hBV12
  have hcop : IsCoprime (5 : ℤ) (12 : ℤ) := by decide
  have htot : (12 : ℕ).totient = 4 := by decide
  have hhi := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hx2 le_rfl (by omega : 1 ≤ 12) hcop
  have hlo := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hxhalf2 (by linarith : x / 2 ≤ x) (by omega : 1 ≤ 12) hcop
  rw [htot] at hhi hlo
  have hhi' : TauCeti.Real.logIntegral x / 4 - C * x / (Real.log x) ^ (2 : ℝ) ≤
      (Nat.primeCountingMod x 12 5 : ℝ) := by
    have := (abs_sub_le_iff.mp (hhi.trans herr_le)).2
    linarith
  have hlo' : (Nat.primeCountingMod (x / 2) 12 5 : ℝ) ≤
      TauCeti.Real.logIntegral (x / 2) / 4 + C * x / (Real.log x) ^ (2 : ℝ) := by
    have := (abs_sub_le_iff.mp (hlo.trans herr_le)).1
    linarith
  have hdiff_li := logIntegral_sub_half_ge hx4
  have hpow2 : (Real.log x) ^ (2 : ℝ) = Real.log x * Real.log x := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hstrict : (Nat.primeCountingMod (x / 2) 12 5 : ℝ) < (Nat.primeCountingMod x 12 5 : ℝ) := by
    have hdiff4 : x / (8 * Real.log x) ≤
        TauCeti.Real.logIntegral x / 4 - TauCeti.Real.logIntegral (x / 2) / 4 := by
      have : x / (8 * Real.log x) = (x / (2 * Real.log x)) / 4 := by ring
      linarith
    have h1 : 2 * C * x / (Real.log x) ^ (2 : ℝ) < x / (8 * Real.log x) := by
      rw [hpow2, div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < x * Real.log x := by positivity
      nlinarith
    have h2 : 2 * (C * x / (Real.log x) ^ (2 : ℝ)) = 2 * C * x / (Real.log x) ^ (2 : ℝ) := by ring
    linarith
  have hlt_nat : Nat.primeCountingMod (x / 2) 12 5 < Nat.primeCountingMod x 12 5 := by
    exact_mod_cast hstrict
  rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def] at hlt_nat
  have hsub : ((Finset.Icc 1 ⌊x / 2⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ 5 [ZMOD ((12 : ℕ) : ℤ)]) ⊆
      ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ 5 [ZMOD ((12 : ℕ) : ℤ)]) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by linarith))⟩, hp.2⟩
  have hsdiff_ne : (((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ 5 [ZMOD ((12 : ℕ) : ℤ)]) \
      ((Finset.Icc 1 ⌊x / 2⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ 5 [ZMOD ((12 : ℕ) : ℤ)])).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    omega
  obtain ⟨p, hp_mem⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hp_mem
  obtain ⟨⟨⟨hp1, hpx⟩, hp_prime, hp_zmod⟩, hp_not⟩ := hp_mem
  have hp_gt_floor : ⌊x / 2⌋₊ < p := by
    by_contra hle
    exact hp_not ⟨⟨hp1, by omega⟩, hp_prime, hp_zmod⟩
  have hp_gt : x / 2 < (p : ℝ) := (Nat.floor_lt (by linarith)).mp hp_gt_floor
  have hp_le : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hpx
  have hp_mod : p % 12 = 5 := by
    have hnat : p ≡ 5 [MOD 12] := Int.natCast_modEq_iff.mp hp_zmod
    simpa [Nat.ModEq] using hnat
  exact ⟨p, hp_prime, hp_mod, hp_gt, hp_le⟩

/-! ### Verbatim definitions and target theorem from `FormalConjectures/GreensOpenProblems/16.lean` -/

namespace Green16

def SolutionFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    [x, y, z, w].Nodup →
    x + 3 * y ≠ 2 * z + 2 * w

noncomputable def f (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ SolutionFree A ∧ A.card = k}

private lemma solutionFree_parabola {p : ℕ} (hp : p.Prime) (hmod : p % 12 = 5) :
    SolutionFree ((Finset.range p).image (parabolaMap p)) := by
  intro x hx y hy z hz w hw hnodup heq
  rw [Finset.mem_image] at hx hy hz hw
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨d, hd, rfl⟩ := hw
  rw [Finset.mem_range] at ha hb hc hd
  unfold parabolaMap at heq
  have hcomb : (a + 3 * b) + 4 * p * (a ^ 2 % p + 3 * (b ^ 2 % p)) =
      (2 * c + 2 * d) + 4 * p * (2 * (c ^ 2 % p) + 2 * (d ^ 2 % p)) := by
    linarith
  have hlin_lt1 : a + 3 * b < 4 * p := by omega
  have hlin_lt2 : 2 * c + 2 * d < 4 * p := by omega
  have hlin : a + 3 * b = 2 * c + 2 * d := by
    have h1 := congrArg (· % (4 * p)) hcomb
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlin_lt1,
      Nat.mod_eq_of_lt hlin_lt2] at h1
    exact h1
  have hquad_nat : a ^ 2 % p + 3 * (b ^ 2 % p) = 2 * (c ^ 2 % p) + 2 * (d ^ 2 % p) := by
    have hp0 : 0 < 4 * p := by have := hp.pos; omega
    have hmul : 4 * p * (a ^ 2 % p + 3 * (b ^ 2 % p)) =
        4 * p * (2 * (c ^ 2 % p) + 2 * (d ^ 2 % p)) := by omega
    exact Nat.eq_of_mul_eq_mul_left hp0 hmul
  have : Fact p.Prime := ⟨hp⟩
  let a' : ZMod p := a
  let b' : ZMod p := b
  let c' : ZMod p := c
  let d' : ZMod p := d
  have hlin_z : a' + 3 * b' = 2 * c' + 2 * d' := by
    have := congrArg (Nat.cast (R := ZMod p)) hlin
    simpa [a', b', c', d'] using this
  have hquad_z : a' ^ 2 + 3 * b' ^ 2 = 2 * c' ^ 2 + 2 * d' ^ 2 := by
    have := congrArg (Nat.cast (R := ZMod p)) hquad_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod, Nat.cast_pow] at this
    exact this
  have hsq_id : (3 : ZMod p) * (a' - b') ^ 2 = (2 * (c' - d')) ^ 2 := by
    have ha_eq : a' = 2 * c' + 2 * d' - 3 * b' := eq_sub_of_add_eq hlin_z
    have hzero : 4 * (a' ^ 2 + 3 * b' ^ 2 - 2 * c' ^ 2 - 2 * d' ^ 2) = 0 := by
      rw [show a' ^ 2 + 3 * b' ^ 2 - 2 * c' ^ 2 - 2 * d' ^ 2 = 0 by
        rw [hquad_z]; ring, mul_zero]
    rw [ha_eq] at hzero ⊢
    linear_combination hzero
  have hab_eq : a' = b' := by
    by_contra hne
    have hsub_ne : a' - b' ≠ 0 := sub_ne_zero.mpr hne
    have h3sq : IsSquare (3 : ZMod p) := by
      refine ⟨2 * (c' - d') / (a' - b'), ?_⟩
      rw [← sq, div_pow, ← hsq_id, mul_div_cancel_right₀ _ (pow_ne_zero 2 hsub_ne)]
    exact not_isSquare_three_of_mod_twelve_eq_five hp hmod h3sq
  have hab_nat : a = b := by
    have hval : a % p = b % p := by
      simpa [a', b', ZMod.val_natCast] using congrArg ZMod.val hab_eq
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  have hxy : parabolaMap p a = parabolaMap p b := by rw [hab_nat]
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
  exact hnodup.1.1 hxy

theorem green_16_lower_bound :
    Asymptotics.IsBigO Filter.atTop (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) (fun N : ℕ ↦ (f N : ℝ)) := by
  have hsqrt_atTop : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) / 4)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop)
  have hprimes := hsqrt_atTop.eventually exists_prime_five_mod_twelve_dyadic
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [hprimes] with N hp_ex
  obtain ⟨p, hp_prime, hp_mod, hp_gt, hp_le⟩ := hp_ex
  have h4p2 : 4 * p ^ 2 ≤ N := by
    have hsq : (p : ℝ) ^ 2 ≤ (N : ℝ) / 4 := by
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt ((N : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2
        _ = (N : ℝ) / 4 := Real.sq_sqrt (by positivity)
    have hreal : (4 * p ^ 2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hreal
  let A : Finset ℕ := (Finset.range p).image (parabolaMap p)
  have hA_sub : A ⊆ Icc 1 N := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact parabolaMap_mem_Icc hp_prime.pos (Finset.mem_range.mp ht) h4p2
  have hA_card : A.card = p := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range p
    · intro a ha b hb h
      exact parabolaMap_inj hp_prime.pos (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h
  have hA_sf : SolutionFree A := solutionFree_parabola hp_prime hp_mod
  have hbdd : BddAbove {k : ℕ | ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ SolutionFree B ∧ B.card = k} := by
    refine ⟨N, ?_⟩
    rintro k ⟨B, hBsub, -, rfl⟩
    exact (Finset.card_le_card hBsub).trans (by simp [Nat.card_Icc])
  have hp_le_f : p ≤ f N := le_csSup hbdd ⟨A, hA_sub, hA_sf, hA_card⟩
  have hN_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) = 2 * Real.sqrt ((N : ℝ) / 4) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (Nat.cast_nonneg N),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    Real.norm_of_nonneg (Nat.cast_nonneg (f N)), hN_sqrt]
  have hp_le_f_r : (p : ℝ) ≤ (f N : ℝ) := by exact_mod_cast hp_le_f
  linarith

end Green16

end BridgeGreen16

#print axioms BridgeGreen16.Green16.green_16_lower_bound
