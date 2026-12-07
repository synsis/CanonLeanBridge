import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bridge for `FormalConjectures/GreensOpenProblems/43.lean` (`green_43.variants.general_exponent_lt_half`)

Closes `Green43.green_43.variants.general_exponent_lt_half` (**Green [Gr24, Comments to Problem 43]**):
for every $0 < \alpha < 1/2$ and $\varepsilon > 0$, for all sufficiently large $N$ and every choice
of residues $a(p) \in \mathbb{Z}$,
$$\#\{n \in [1, N] : \exists p \in [N^\alpha, 2 N^\alpha) \text{ prime},\ p \mid (n - a(p))\} \ge N^{1 - \varepsilon}.$$

Proof architecture:
1. **Dyadic prime density**: from `PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution`
   (`Nat.exists_bombieri_vinogradov_primeCountingMod` at modulus $q = 1$), for large $X = N^\alpha$
   the prime set $P = \{p \text{ prime} \mid X \le p < 2X\}$ has $|P| \ge X / (4 \log(2X))$.
2. **Exact residue-class counts**: for any $m > 0$ and $r \in \mathbb{Z}$,
   $N/m - 1 \le \#\{n \in [1, N] : m \mid (n - r)\} \le N/m + 1$. For distinct primes $p \ne q$,
   if their residue classes intersect at $n_0$, every common element satisfies $pq \mid (n - n_0)$,
   bounding the pairwise overlap by $N / (pq) + 1$.
3. **Cauchy–Schwarz**: letting $w(n) = \#\{p \in P : p \mid (n - a(p))\}$ on $U = \mathrm{sievedSet}$,
   $M_1 = \sum_{n \in U} w(n) \ge |P| \cdot N / (4X)$ and
   $M_2 = \sum_{n \in U} w(n)^2 \le 7 |P|^2 (N / X^2) \log(2X)$ (using $N / X^2 = N^{1 - 2\alpha} \to \infty$),
   so $|U| \ge M_1^2 / M_2 \ge N / (112 \log(2X)) \ge N^{1 - \varepsilon}$.
-/

open Finset Real Filter Topology

namespace BridgeGreen43

/-! ### Verbatim definitions from `FormalConjectures/GreensOpenProblems/43.lean` -/

namespace Green43

open Classical in
noncomputable def sievedSet (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
  lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ (p : ℤ) ∣ ((n : ℤ) - a p)

noncomputable def sievedCard (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ) : ℕ :=
  (sievedSet N a lo hi).card

def SievedLowerBound (lo hi : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ, (N : ℝ) ^ (1 - ε) ≤ sievedCard N a (lo N) (hi N)

def SievedLowerBoundExp (α : ℝ) : Prop :=
  SievedLowerBound (fun N => (N : ℝ) ^ α) (fun N => 2 * (N : ℝ) ^ α)

/-! ### 1. Dyadic prime count lower bound on `[X, 2X)` -/

private lemma logIntegral_sub_ge {X : ℝ} (hX : 4 ≤ X) :
    X / (2 * Real.log (2 * X)) ≤
      TauCeti.Real.logIntegral (2 * X - 1) - TauCeti.Real.logIntegral X := by
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 (2 * X - 1)) := by
    refine ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))
      fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1]))
  have hint1 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume 2 X :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume X (2 * X - 1) :=
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hsplit : TauCeti.Real.logIntegral (2 * X - 1) - TauCeti.Real.logIntegral X =
      ∫ t in X..(2 * X - 1), (Real.log t)⁻¹ := by
    unfold TauCeti.Real.logIntegral
    have := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  rw [hsplit]
  have hconst : ∫ _t in X..(2 * X - 1), (Real.log (2 * X))⁻¹ = (X - 1) / Real.log (2 * X) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hlog_pos.ne']
    ring
  have hmono : (X - 1) / Real.log (2 * X) ≤ ∫ t in X..(2 * X - 1), (Real.log t)⁻¹ := by
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2 ?_
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact inv_anti₀ (Real.log_pos ht1) (Real.log_le_log (by linarith) (by linarith [ht.2]))
  have hhalf : X / (2 * Real.log (2 * X)) ≤ (X - 1) / Real.log (2 * X) := by
    rw [div_le_div_iff₀ (by positivity) hlog_pos]
    nlinarith
  exact hhalf.trans hmono

private lemma dyadic_primes_card_ge :
    ∀ᶠ X : ℝ in atTop,
      X / (4 * Real.log (2 * X)) ≤
        (((Finset.Icc 1 ⌊2 * X⌋₊).filter fun p : ℕ =>
          p.Prime ∧ X ≤ (p : ℝ) ∧ (p : ℝ) < 2 * X).card : ℝ) := by
  obtain ⟨B, hB, C, hC, hBV⟩ := Nat.exists_bombieri_vinogradov_primeCountingMod 2 (by norm_num)
  have hlog_sqrt : Tendsto (fun y : ℝ => Real.sqrt y / (Real.log y) ^ B) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => (Real.log y) ^ B / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    have hpos : ∀ᶠ y : ℝ in atTop, 0 < (Real.log y) ^ B / y ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
      have : 0 < Real.log y := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    simp only [Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have hy_tendsto : Tendsto (fun X : ℝ => 2 * X - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hQ1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.sqrt (2 * X - 1) / (Real.log (2 * X - 1)) ^ B :=
    hy_tendsto.eventually (hlog_sqrt.eventually_ge_atTop 1)
  have hlog_big : ∀ᶠ X : ℝ in atTop, 32 * C < Real.log (2 * X - 1) :=
    hy_tendsto.eventually (Real.tendsto_log_atTop.eventually_gt_atTop (32 * C))
  have hlog_ratio : ∀ᶠ X : ℝ in atTop, Real.log (2 * X) ≤ 2 * Real.log (2 * X - 1) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with X hX
    have h1 : 2 * X ≤ (2 * X - 1) ^ 2 := by nlinarith
    have h2 : Real.log (2 * X) ≤ Real.log ((2 * X - 1) ^ 2) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith
  filter_upwards [eventually_ge_atTop (4 : ℝ), hQ1, hlog_big, hlog_ratio] with X hX4 hQ1 hlogbig hlogr
  set y : ℝ := 2 * X - 1
  have hy2 : 2 ≤ y := by linarith
  have hX2 : 2 ≤ X := by linarith
  have hXy : X ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hBV1 := hBV y hy2 1 hQ1
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊ := by
    rw [Finset.mem_Icc]
    have : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    omega
  have herr_le : Nat.maxPrimeCountingLiModErrorInterval y 1 ≤ C * y / (Real.log y) ^ (2 : ℝ) :=
    (Finset.single_le_sum (fun q _ => Nat.maxPrimeCountingLiModErrorInterval_nonneg y q) h1_mem).trans hBV1
  have hcop : IsCoprime (0 : ℤ) (1 : ℤ) := isCoprime_one_right
  have hhi := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hy2 le_rfl le_rfl hcop
  have hlo := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hX2 hXy le_rfl hcop
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hhi hlo
  have hhi' : TauCeti.Real.logIntegral y - C * y / (Real.log y) ^ (2 : ℝ) ≤
      (Nat.primeCountingMod y 1 0 : ℝ) := by
    have := (abs_sub_le_iff.mp (hhi.trans herr_le)).2
    linarith
  have hlo' : (Nat.primeCountingMod X 1 0 : ℝ) ≤
      TauCeti.Real.logIntegral X + C * y / (Real.log y) ^ (2 : ℝ) := by
    have := (abs_sub_le_iff.mp (hlo.trans herr_le)).1
    linarith
  have hdiff_li : X / (2 * Real.log (2 * X)) ≤
      TauCeti.Real.logIntegral y - TauCeti.Real.logIntegral X := logIntegral_sub_ge hX4
  have hpow2 : (Real.log y) ^ (2 : ℝ) = Real.log y * Real.log y := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have herr_small : 2 * (C * y / (Real.log y) ^ (2 : ℝ)) ≤ X / (4 * Real.log (2 * X)) := by
    rw [show 2 * (C * y / (Real.log y) ^ (2 : ℝ)) = (2 * C * y) / (Real.log y * Real.log y) by
      rw [hpow2]; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hy_le : y ≤ 2 * X := by linarith
    have h1 : 2 * C * y * (4 * Real.log (2 * X)) ≤ 2 * C * (2 * X) * (4 * (2 * Real.log y)) := by
      have : 0 ≤ 2 * C * y := by positivity
      have : 0 ≤ 4 * Real.log (2 * X) := by positivity
      nlinarith
    have h2 : 2 * C * (2 * X) * (4 * (2 * Real.log y)) ≤ X * (Real.log y * Real.log y) := by
      have : 0 < X * Real.log y := by positivity
      nlinarith
    linarith
  have hdiff_pc : X / (4 * Real.log (2 * X)) ≤
      (Nat.primeCountingMod y 1 0 : ℝ) - (Nat.primeCountingMod X 1 0 : ℝ) := by
    have hhalf : X / (2 * Real.log (2 * X)) = 2 * (X / (4 * Real.log (2 * X))) := by ring
    linarith
  -- Relate primeCountingMod y 1 0 - primeCountingMod X 1 0 to our Finset P
  let S_hi := (Finset.Icc 1 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]
  let S_lo := (Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]
  let P := (Finset.Icc 1 ⌊2 * X⌋₊).filter fun p : ℕ => p.Prime ∧ X ≤ (p : ℝ) ∧ (p : ℝ) < 2 * X
  have hsub1 : S_lo ⊆ S_hi := by
    intro p hp
    simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hXy)⟩, hp.2⟩
  have hsub2 : S_hi \ S_lo ⊆ P := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    simp only [S_hi, S_lo, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hp_prime : p.Prime := hp.1.2.1
    have hp_le_y : p ≤ ⌊y⌋₊ := hp.1.1.2
    have hp_le_2X : p ≤ ⌊2 * X⌋₊ := hp_le_y.trans (Nat.floor_mono (by linarith))
    have hp_real_lt : (p : ℝ) < 2 * X := by
      have h1 : (p : ℝ) ≤ y := (Nat.cast_le.mpr hp_le_y).trans (Nat.floor_le (by linarith))
      linarith
    have hp_gt_floorX : ⌊X⌋₊ < p := by
      by_contra hle
      push Not at hle
      exact hp.2 ⟨⟨hp.1.1.1, hle⟩, hp.1.2⟩
    have hp_real_ge : X ≤ (p : ℝ) := by
      have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have h2 : (⌊X⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt_floorX
      linarith
    exact ⟨⟨hp.1.1.1, hp_le_2X⟩, hp_prime, hp_real_ge, hp_real_lt⟩
  have hcard_sdiff : (S_hi.card : ℝ) - (S_lo.card : ℝ) ≤ (P.card : ℝ) := by
    have hnat : S_hi.card - S_lo.card ≤ P.card := by
      rw [← Finset.card_sdiff_of_subset hsub1]
      exact Finset.card_le_card hsub2
    have hle : S_lo.card ≤ S_hi.card := Finset.card_le_card hsub1
    have hcast : ((S_hi.card - S_lo.card : ℕ) : ℝ) = (S_hi.card : ℝ) - (S_lo.card : ℝ) :=
      Nat.cast_sub hle
    rw [← hcast]
    exact_mod_cast hnat
  have hpc_hi : Nat.primeCountingMod y 1 0 = S_hi.card := Nat.primeCountingMod_def y 1 0
  have hpc_lo : Nat.primeCountingMod X 1 0 = S_lo.card := Nat.primeCountingMod_def X 1 0
  rw [hpc_hi, hpc_lo] at hdiff_pc
  exact hdiff_pc.trans hcard_sdiff

/-! ### 2. Residue class counting on `[1, N]` -/

private lemma card_residue_class_ge (N m : ℕ) (hm : 0 < m) (r : ℤ) :
    (N : ℝ) / (m : ℝ) - 1 ≤
      (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (m : ℤ) ∣ (n - r)).card : ℝ) := by
  have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  set r₀ : ℤ := ((r - 1) % (m : ℤ)) + 1
  have hr₀_ge : 1 ≤ r₀ := by
    have := Int.emod_nonneg (r - 1) (ne_of_gt hm_z)
    omega
  have hr₀_le : r₀ ≤ (m : ℤ) := by
    have := Int.emod_lt_of_pos (r - 1) hm_z
    omega
  have hr₀_dvd : (m : ℤ) ∣ (r₀ - r) := by
    have hdef : (r - 1) % (m : ℤ) = (r - 1) - (m : ℤ) * ((r - 1) / (m : ℤ)) := by
      have := Int.mul_ediv_add_emod (r - 1) (m : ℤ)
      linarith
    refine ⟨-((r - 1) / (m : ℤ)), ?_⟩
    dsimp only [r₀]
    linarith
  have hnat : N / m ≤ ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (m : ℤ) ∣ (n - r)).card := by
    let f : ℕ → ℤ := fun k => r₀ + (k : ℤ) * (m : ℤ)
    have hcard_range : (Finset.range (N / m)).card = N / m := Finset.card_range _
    rw [← hcard_range]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hkm : (k + 1) * m ≤ N := by
        have h1 : k + 1 ≤ N / m := hk
        exact (Nat.mul_le_mul_right m h1).trans (Nat.div_mul_le_self N m)
      have hkm_z : ((k : ℤ) + 1) * (m : ℤ) ≤ (N : ℤ) := by exact_mod_cast hkm
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rcases hr₀_dvd with ⟨t, ht⟩
      exact ⟨t + (k : ℤ), by dsimp only [f]; linarith⟩
    · intro k₁ _ k₂ _ heq
      dsimp only [f] at heq
      have h1 : ((k₁ : ℤ) - (k₂ : ℤ)) * (m : ℤ) = 0 := by linarith
      have h2 : (k₁ : ℤ) - (k₂ : ℤ) = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hm_z)
      omega
  have hdiv_r : (N : ℝ) / (m : ℝ) - 1 ≤ ((N / m : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlt : N < (N / m + 1) * m := by
      have := Nat.div_add_mod N m
      have := Nat.mod_lt N hm
      nlinarith
    have hlt_r : (N : ℝ) < (((N / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
    linarith
  exact hdiv_r.trans (by exact_mod_cast hnat)

private lemma card_residue_class_le (N m : ℕ) (hm : 0 < m) (r : ℤ) :
    (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (m : ℤ) ∣ (n - r)).card : ℝ) ≤
      (N : ℝ) / (m : ℝ) + 1 := by
  have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  set r₀ : ℤ := ((r - 1) % (m : ℤ)) + 1
  have hr₀_ge : 1 ≤ r₀ := by
    have := Int.emod_nonneg (r - 1) (ne_of_gt hm_z)
    omega
  have hr₀_le : r₀ ≤ (m : ℤ) := by
    have := Int.emod_lt_of_pos (r - 1) hm_z
    omega
  have hr₀_dvd : (m : ℤ) ∣ (r₀ - r) := by
    have hdef : (r - 1) % (m : ℤ) = (r - 1) - (m : ℤ) * ((r - 1) / (m : ℤ)) := by
      have := Int.mul_ediv_add_emod (r - 1) (m : ℤ)
      linarith
    refine ⟨-((r - 1) / (m : ℤ)), ?_⟩
    dsimp only [r₀]
    linarith
  have hnat : ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (m : ℤ) ∣ (n - r)).card ≤ N / m + 1 := by
    rw [← Finset.card_range (N / m + 1)]
    refine Finset.card_le_card_of_injOn (fun n => ((n - r₀) / (m : ℤ)).toNat) ?_ ?_
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      have hdvd : (m : ℤ) ∣ (n - r₀) := by
        have : n - r₀ = (n - r) - (r₀ - r) := by ring
        rw [this]
        exact dvd_sub hn.2 hr₀_dvd
      rcases hdvd with ⟨k, hk⟩
      have hk_nonneg : 0 ≤ k := by nlinarith
      have hk_mul : k * (m : ℤ) ≤ (N : ℤ) := by nlinarith
      have hdiv_eq : (n - r₀) / (m : ℤ) = k := by
        rw [hk, Int.mul_ediv_cancel_left k (ne_of_gt hm_z)]
      dsimp only
      rw [hdiv_eq]
      have hk_nat : k.toNat * m ≤ N := by
        have h1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
        have h2 : ((k.toNat * m : ℕ) : ℤ) ≤ (N : ℤ) := by push_cast; rw [h1]; exact hk_mul
        exact_mod_cast h2
      have hk_le : k.toNat ≤ N / m := (Nat.le_div_iff_mul_le hm).mpr hk_nat
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hdvd₁ : (m : ℤ) ∣ (n₁ - r₀) := by
        have : n₁ - r₀ = (n₁ - r) - (r₀ - r) := by ring
        rw [this]; exact dvd_sub hn₁.2 hr₀_dvd
      have hdvd₂ : (m : ℤ) ∣ (n₂ - r₀) := by
        have : n₂ - r₀ = (n₂ - r) - (r₀ - r) := by ring
        rw [this]; exact dvd_sub hn₂.2 hr₀_dvd
      rcases hdvd₁ with ⟨k₁, hk₁⟩
      rcases hdvd₂ with ⟨k₂, hk₂⟩
      have hk₁_nn : 0 ≤ k₁ := by nlinarith
      have hk₂_nn : 0 ≤ k₂ := by nlinarith
      have h1 : (n₁ - r₀) / (m : ℤ) = k₁ := by rw [hk₁, Int.mul_ediv_cancel_left k₁ (ne_of_gt hm_z)]
      have h2 : (n₂ - r₀) / (m : ℤ) = k₂ := by rw [hk₂, Int.mul_ediv_cancel_left k₂ (ne_of_gt hm_z)]
      dsimp only at heq
      rw [h1, h2] at heq
      have hk_eq : k₁ = k₂ := by
        have := congrArg (fun t : ℕ => (t : ℤ)) heq
        rwa [Int.toNat_of_nonneg hk₁_nn, Int.toNat_of_nonneg hk₂_nn] at this
      rw [hk_eq] at hk₁
      linarith
  have hdiv_r : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self N m
  have hnat_r : (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (m : ℤ) ∣ (n - r)).card : ℝ) ≤
      ((N / m : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
  linarith

private lemma card_inter_residue_classes_le {N p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (r₁ r₂ : ℤ) :
    ((((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (p : ℤ) ∣ (n - r₁)) ∩
      ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (q : ℤ) ∣ (n - r₂))).card : ℝ) ≤
      (N : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
  let S := ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (p : ℤ) ∣ (n - r₁)) ∩
           ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (q : ℤ) ∣ (n - r₂))
  by_cases hne : S.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hne
    have hn₀' : (p : ℤ) ∣ (n₀ - r₁) ∧ (q : ℤ) ∣ (n₀ - r₂) := by
      simp only [S, Finset.mem_inter, Finset.mem_filter] at hn₀
      exact ⟨hn₀.1.2, hn₀.2.2⟩
    have hsub : S ⊆ (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ((p * q : ℕ) : ℤ) ∣ (n - n₀) := by
      intro n hn
      simp only [S, Finset.mem_inter, Finset.mem_filter] at hn ⊢
      refine ⟨hn.1.1, ?_⟩
      have hdp : (p : ℤ) ∣ (n - n₀) := by
        have : n - n₀ = (n - r₁) - (n₀ - r₁) := by ring
        rw [this]; exact dvd_sub hn.1.2 hn₀'.1
      have hdq : (q : ℤ) ∣ (n - n₀) := by
        have : n - n₀ = (n - r₂) - (n₀ - r₂) := by ring
        rw [this]; exact dvd_sub hn.2.2 hn₀'.2
      have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
      simpa [Nat.cast_mul] using hcop.mul_dvd hdp hdq
    have hle : (S.card : ℝ) ≤
        (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ((p * q : ℕ) : ℤ) ∣ (n - n₀)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbd := card_residue_class_le N (p * q) (Nat.mul_pos hp.pos hq.pos) n₀
    simpa [Nat.cast_mul] using hle.trans hbd
  · change (S.card : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (q : ℝ)) + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### 3. Main Theorem: `green_43.variants.general_exponent_lt_half` -/

theorem green_43.variants.general_exponent_lt_half :
    ∀ α : ℝ, 0 < α → α < 1 / 2 → SievedLowerBoundExp α := by
  intro α hα0 hαhalf ε hε
  -- Asymptotics as N → ∞ for X = N^α
  have hX_atTop : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
  have hP_ev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ α / (4 * Real.log (2 * (N : ℝ) ^ α)) ≤
        (((Finset.Icc 1 ⌊2 * (N : ℝ) ^ α⌋₊).filter fun p : ℕ =>
          p.Prime ∧ (N : ℝ) ^ α ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (N : ℝ) ^ α).card : ℝ) :=
    hX_atTop.eventually dyadic_primes_card_ge
  have hX_ge4 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ α :=
    hX_atTop.eventually_ge_atTop 4
  have hN_div_2X : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hN_div_X2 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * α) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * α)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlog_beats : ∀ᶠ N : ℕ in atTop, 112 * Real.log (2 * (N : ℝ) ^ α) ≤ (N : ℝ) ^ ε := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have h2 : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ ε < 1 / 224 :=
      (tendsto_order.mp h1).2 (1 / 224) (by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h2,
      eventually_ge_atTop 4] with N hN hN4
    have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hNr_pos ε
    have hle1 : 2 * (N : ℝ) ^ α ≤ (N : ℝ) ^ (2 : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hα1 : (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      rw [Real.rpow_one] at hα1
      have hsq : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hsq]
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      nlinarith
    have hlog_le : Real.log (2 * (N : ℝ) ^ α) ≤ 2 * Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hle1
      rw [Real.log_rpow hNr_pos] at h
      exact h
    have h3 : 224 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ε := by
      rw [div_lt_iff₀ hNpow_pos] at hN
      linarith
    linarith
  filter_upwards [eventually_ge_atTop 4, hP_ev, hX_ge4, hN_div_2X, hN_div_X2, hlog_beats]
    with N hN4 hP_card hX4 hN2X hNX2 hlogN
  intro a
  set X : ℝ := (N : ℝ) ^ α
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX_pos : 0 < X := by linarith
  have hlog_ge1 : 1 ≤ Real.log (2 * X) := by
    have : Real.exp 1 ≤ 2 * X := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * X) := Real.log_le_log (Real.exp_pos 1) this
  have hlog_pos : 0 < Real.log (2 * X) := by linarith
  classical
  let P : Finset ℕ := (Finset.Icc 1 ⌊2 * X⌋₊).filter fun p : ℕ =>
    p.Prime ∧ X ≤ (p : ℝ) ∧ (p : ℝ) < 2 * X
  let U : Finset ℤ := sievedSet N a X (2 * X)
  let S : ℕ → Finset ℤ := fun p => (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (p : ℤ) ∣ (n - a p)
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hP_card
  have hS_sub_U : ∀ p ∈ P, S p ⊆ U := by
    intro p hp n hn
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [S, Finset.mem_filter] at hn
    simp only [U, sievedSet, Finset.mem_filter]
    exact ⟨hn.1, p, hp.2.1, hp.2.2.1, hp.2.2.2, hn.2⟩
  -- Weight function w(n) = #{p ∈ P | n ∈ S p}
  let w : ℤ → ℝ := fun n => ∑ p ∈ P, if n ∈ S p then (1 : ℝ) else 0
  -- First moment M₁ = ∑_{n ∈ U} w(n) = ∑_{p ∈ P} |S p|
  have hM1_eq : ∑ n ∈ U, w n = ∑ p ∈ P, ((S p).card : ℝ) := by
    simp only [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : U.filter (fun n => n ∈ S p) = S p := by
      ext n
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS_sub_U p hp h, h⟩⟩
    rw [hfilt]
  have hN_div_X_ge4 : 4 ≤ (N : ℝ) / X := by
    have h1 : (N : ℝ) / X = (N : ℝ) ^ (1 - α) := by
      rw [Real.rpow_sub hNr_pos, Real.rpow_one]
    rw [h1]; exact hN2X
  have hN_div_X2_ge1 : 1 ≤ (N : ℝ) / X ^ 2 := by
    have h1 : (N : ℝ) / X ^ 2 = (N : ℝ) ^ (1 - 2 * α) := by
      rw [Real.rpow_sub hNr_pos, Real.rpow_one]
      have hsq : X ^ 2 = (N : ℝ) ^ (2 * α) := by
        dsimp only [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr_pos.le]
        ring_nf
      rw [hsq]
    rw [h1]; exact hNX2
  have hM1_ge : (P.card : ℝ) * ((N : ℝ) / (4 * X)) ≤ ∑ n ∈ U, w n := by
    rw [hM1_eq]
    have hterm : ∀ p ∈ P, (N : ℝ) / (4 * X) ≤ ((S p).card : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hbd := card_residue_class_ge N p hp.2.1.pos (a p)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
      have hdiv : (N : ℝ) / (2 * X) ≤ (N : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_left hNr_pos.le hp_pos hp.2.2.2.le
      have hsub1 : (N : ℝ) / (4 * X) ≤ (N : ℝ) / (2 * X) - 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / (4 * X) := by
          have : (N : ℝ) / (4 * X) = ((N : ℝ) / X) / 4 := by ring
          linarith
        have h2 : (N : ℝ) / (2 * X) = 2 * ((N : ℝ) / (4 * X)) := by ring
        linarith
      linarith
    calc (P.card : ℝ) * ((N : ℝ) / (4 * X))
        = ∑ _p ∈ P, (N : ℝ) / (4 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, ((S p).card : ℝ) := Finset.sum_le_sum hterm
  -- Second moment M₂ = ∑_{n ∈ U} w(n)^2 = ∑_{p, q ∈ P} |S p ∩ S q|
  have hM2_eq : ∑ n ∈ U, (w n) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, (((S p ∩ S q).card : ℝ)) := by
    have hsq : ∀ n ∈ U, (w n) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, if n ∈ S p ∩ S q then (1 : ℝ) else 0 := by
      intro n _
      simp only [w, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : n ∈ S p <;> by_cases hq : n ∈ S q <;> simp [Finset.mem_inter, hp, hq]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : U.filter (fun n => n ∈ S p ∩ S q) = S p ∩ S q := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨hS_sub_U p hp h.1, h⟩⟩
    rw [hfilt]
  have hM2_le : ∑ n ∈ U, (w n) ^ 2 ≤
      (P.card : ℝ) * ((N : ℝ) / X + 1) + (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2 + 1) := by
    rw [hM2_eq]
    have hsplit : ∑ p ∈ P, ∑ q ∈ P, (((S p ∩ S q).card : ℝ)) =
        ∑ p ∈ P, ((S p).card : ℝ) + ∑ p ∈ P, ∑ q ∈ P.erase p, (((S p ∩ S q).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.add_sum_erase _ _ hp, Finset.inter_self]
    rw [hsplit]
    have hdiag : ∑ p ∈ P, ((S p).card : ℝ) ≤ (P.card : ℝ) * ((N : ℝ) / X + 1) := by
      calc ∑ p ∈ P, ((S p).card : ℝ)
          ≤ ∑ _p ∈ P, ((N : ℝ) / X + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
            have hbd := card_residue_class_le N p hp.2.1.pos (a p)
            have hdiv : (N : ℝ) / (p : ℝ) ≤ (N : ℝ) / X :=
              div_le_div_of_nonneg_left hNr_pos.le hX_pos hp.2.2.1
            linarith
        _ = (P.card : ℝ) * ((N : ℝ) / X + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hoff : ∑ p ∈ P, ∑ q ∈ P.erase p, (((S p ∩ S q).card : ℝ)) ≤
        (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2 + 1) := by
      have hterm : ∀ p ∈ P, ∀ q ∈ P.erase p,
          (((S p ∩ S q).card : ℝ)) ≤ (N : ℝ) / X ^ 2 + 1 := by
        intro p hp q hq
        have hpq : q ≠ p := (Finset.mem_erase.mp hq).1
        have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp hqP
        have hbd := card_inter_residue_classes_le (N := N) hp.2.1 hqP.2.1 hpq.symm (a p) (a q)
        have hX2_le : X ^ 2 ≤ (p : ℝ) * (q : ℝ) := by
          rw [sq]
          exact mul_le_mul hp.2.2.1 hqP.2.2.1 hX_pos.le (by linarith [hp.2.2.1])
        have hdiv : (N : ℝ) / ((p : ℝ) * (q : ℝ)) ≤ (N : ℝ) / X ^ 2 :=
          div_le_div_of_nonneg_left hNr_pos.le (by positivity) hX2_le
        linarith
      calc ∑ p ∈ P, ∑ q ∈ P.erase p, (((S p ∩ S q).card : ℝ))
          ≤ ∑ p ∈ P, ∑ _q ∈ P.erase p, ((N : ℝ) / X ^ 2 + 1) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
        _ ≤ ∑ _p ∈ P, (P.card : ℝ) * ((N : ℝ) / X ^ 2 + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : ((P.erase p).card : ℝ) ≤ (P.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset p P)
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2 + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  -- Simplify M₂ bound in terms of |P|^2 * (N / X^2) * log(2X)
  have hM2_clean : ∑ n ∈ U, (w n) ^ 2 ≤
      7 * (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by
    have hP_ge1 : (1 : ℝ) ≤ (P.card : ℝ) := by
      have : 1 ≤ P.card := Finset.card_pos.mpr (Finset.card_pos.mp (by
        by_contra h0
        have : P.card = 0 := by omega
        rw [this, Nat.cast_zero] at hP_pos
        linarith))
      exact_mod_cast this
    have h1 : (P.card : ℝ) * ((N : ℝ) / X) ≤
        4 * (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by
      have hmul : X ≤ 4 * (P.card : ℝ) * Real.log (2 * X) := by
        rw [div_le_iff₀ (by positivity)] at hP_card
        linarith
      have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (P.card : ℝ) * ((N : ℝ) / X ^ 2) by positivity)
      have hL : (P.card : ℝ) * ((N : ℝ) / X ^ 2) * X = (P.card : ℝ) * ((N : ℝ) / X) := by
        field_simp [hX_pos.ne']
      have hR : (P.card : ℝ) * ((N : ℝ) / X ^ 2) * (4 * (P.card : ℝ) * Real.log (2 * X)) =
          4 * (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by ring
      linarith
    have h2 : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by
      have : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by nlinarith
      have : 1 ≤ ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by nlinarith
      nlinarith
    have h3 : (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2 + 1) ≤
        2 * (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by
      have hsum : (N : ℝ) / X ^ 2 + 1 ≤ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X) := by nlinarith
      have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (P.card : ℝ) ^ 2 by positivity)
      linarith
    linarith
  -- Apply Cauchy–Schwarz: (∑_{n ∈ U} w n)^2 ≤ |U| * ∑_{n ∈ U} (w n)^2
  have hCS : (∑ n ∈ U, w n) ^ 2 ≤ (U.card : ℝ) * (∑ n ∈ U, (w n) ^ 2) := by
    have hnn : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, (w x - w y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexp : ∑ x ∈ U, ∑ y ∈ U, (w x - w y) ^ 2 =
        2 * ((U.card : ℝ) * (∑ x ∈ U, (w x) ^ 2) - (∑ x ∈ U, w x) ^ 2) := by
      have h1 : ∀ x ∈ U, ∑ y ∈ U, (w x - w y) ^ 2 =
          (U.card : ℝ) * (w x) ^ 2 - 2 * w x * (∑ y ∈ U, w y) + ∑ y ∈ U, (w y) ^ 2 := by
        intro x _
        calc ∑ y ∈ U, (w x - w y) ^ 2
            = ∑ y ∈ U, ((w x) ^ 2 - 2 * w x * w y + (w y) ^ 2) :=
              Finset.sum_congr rfl fun y _ => by ring
          _ = (∑ _y ∈ U, (w x) ^ 2) - (∑ y ∈ U, 2 * w x * w y) + ∑ y ∈ U, (w y) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (U.card : ℝ) * (w x) ^ 2 - 2 * w x * (∑ y ∈ U, w y) + ∑ y ∈ U, (w y) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ U, 2 * w x = 2 * ∑ x ∈ U, w x := (Finset.mul_sum U w 2).symm
      rw [h2]; ring
    linarith
  have hM1_sq : ((P.card : ℝ) * ((N : ℝ) / (4 * X))) ^ 2 ≤ (∑ n ∈ U, w n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM1_ge 2
  have hU_mul : ((P.card : ℝ) * ((N : ℝ) / (4 * X))) ^ 2 ≤
      (U.card : ℝ) * (7 * (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X)) :=
    hM1_sq.trans (hCS.trans (mul_le_mul_of_nonneg_left hM2_clean (Nat.cast_nonneg _)))
  have hU_ge : (N : ℝ) / (112 * Real.log (2 * X)) ≤ (U.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hrew : ((P.card : ℝ) * ((N : ℝ) / (4 * X))) ^ 2 * 16 =
        (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * (N : ℝ) := by
      field_simp [hX_pos.ne']
      ring
    have hrew2 : (U.card : ℝ) * (7 * (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * Real.log (2 * X)) * 16 =
        (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * ((U.card : ℝ) * (112 * Real.log (2 * X))) := by
      ring
    have hscaled : (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * (N : ℝ) ≤
        (P.card : ℝ) ^ 2 * ((N : ℝ) / X ^ 2) * ((U.card : ℝ) * (112 * Real.log (2 * X))) := by
      linarith
    exact le_of_mul_le_mul_left hscaled (by positivity)
  have hfinal : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) / (112 * Real.log (2 * X)) := by
    rw [Real.rpow_sub hNr_pos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hNr_pos.le (by positivity) hlogN
  exact hfinal.trans hU_ge

end Green43

end BridgeGreen43

#print axioms BridgeGreen43.Green43.green_43.variants.general_exponent_lt_half
