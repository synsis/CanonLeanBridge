import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Bridge: Prime Number Theorem Upper Bound for Prime Arithmetic Progressions (`Erdos200.erdos_200.variants.upper`)

Proves `Erdos200.erdos_200.variants.upper` from `FormalConjectures/ErdosProblems/200.lean`
(using verbatim `Set.IsAPOfLengthWith` and `Set.IsAPOfLength` from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`):
there exists `o : ℕ → ℝ` with `o =o[atTop] (1 : ℕ → ℝ)` such that for all `n : ℕ`,
`longestPrimeArithmeticProgressions n ≤ (1 + o n) * Real.log n`.

Proof method:
1. Any prime arithmetic progression `s ⊆ [1, n]` of length `k ≥ 2` has common difference `d > 0`.
2. Every prime `q ≤ k / 2` divides `d`, whence `Chebyshev.theta (k / 2) ≤ Real.log d`.
3. By the Prime Number Theorem (`Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log` from
   `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT`), for sufficiently large `k` we have
   `d ≥ exp (k / 4) ≥ k`, which forces EVERY prime `q < k` to divide `d`.
4. Therefore `Chebyshev.theta (k - 1) ≤ Real.log d ≤ Real.log n`; applying PNT a second time yields
   `k ≤ (1 + ε) * Real.log n` eventually for every `ε > 0`.
-/

section VerbatimAPDefs

variable {α : Type*} [AddCommMonoid α]

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end VerbatimAPDefs

open Filter Real

namespace Erdos200

/--
The length of the longest arithmetic progression of primes in $\{1,\ldots,n\}$.
-/
noncomputable def longestPrimeArithmeticProgressions (n : ℕ) : ℕ :=
  sSup {(k : ℕ) | ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength k ∧ ∀ m ∈ s, m.Prime}

private lemma ap_mem_of_lt {s : Set ℕ} {k a d : ℕ}
    (hs : s.IsAPOfLengthWith k a d) {i : ℕ} (hi : i < k) :
    a + i * d ∈ s := by
  rw [hs.2]
  exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

private lemma ap_d_pos_of_two_le {s : Set ℕ} {k a d : ℕ}
    (hs : s.IsAPOfLengthWith k a d) (hk : 2 ≤ k) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hsub : s ⊆ {a} := by
    intro x hx
    rw [hs.2] at hx
    rcases hx with ⟨i, -, rfl⟩
    simp
  have hcard : ENat.card s ≤ ENat.card ({a} : Set ℕ) := by
    rw [ENat.card_coe_set_eq, ENat.card_coe_set_eq]
    exact Set.encard_le_encard hsub
  rw [hs.1, ENat.card_coe_set_eq, Set.encard_singleton] at hcard
  have h2 : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  have h21 : (2 : ℕ∞) ≤ 1 := h2.trans hcard
  norm_num at h21

private lemma exists_lt_dvd_add_mul {q a d : ℕ} (hq : q.Prime) (hqd : ¬ q ∣ d) :
    ∃ i < q, q ∣ a + i * d := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime d hcop
  let i : ℕ := (-(a : ZMod q) * (u⁻¹ : (ZMod q)ˣ)).val
  refine ⟨i, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hi_cast : (i : ZMod q) = -(a : ZMod q) * (u⁻¹ : (ZMod q)ˣ) := ZMod.natCast_zmod_val _
  rw [hi_cast]
  have hu : ((u : (ZMod q)ˣ) : ZMod q) = (d : ZMod q) := ZMod.coe_unitOfCoprime d hcop
  rw [← hu, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]

private lemma prime_dvd_d_of_le_half {s : Set ℕ} {k a d : ℕ}
    (hs : s.IsAPOfLengthWith k a d) (hprime : ∀ m ∈ s, m.Prime) (hk : 2 ≤ k)
    {q : ℕ} (hq : q.Prime) (hqk : q ≤ k / 2) : q ∣ d := by
  by_contra hqd
  have hd : 0 < d := ap_d_pos_of_two_le hs hk
  obtain ⟨i, hiq, hdvd⟩ := exists_lt_dvd_add_mul hq hqd
  have hiqk : i + q < k := by omega
  have hmem : a + (i + q) * d ∈ s := ap_mem_of_lt hs hiqk
  have hp_mem : (a + (i + q) * d).Prime := hprime _ hmem
  have ha_prime : a.Prime := by
    have := ap_mem_of_lt hs (by omega : 0 < k)
    simpa using hprime _ this
  have hqdvd : q ∣ a + (i + q) * d := by
    have : a + (i + q) * d = (a + i * d) + q * d := by ring
    rw [this]
    exact dvd_add hdvd (dvd_mul_right q d)
  have hgt : q < a + (i + q) * d := by
    have ha2 : 2 ≤ a := ha_prime.two_le
    nlinarith
  rcases (Nat.dvd_prime hp_mem).mp hqdvd with h1 | heq
  · exact hq.ne_one h1
  · omega

private lemma prime_dvd_d_of_lt_of_k_le_d {s : Set ℕ} {k a d : ℕ}
    (hs : s.IsAPOfLengthWith k a d) (hprime : ∀ m ∈ s, m.Prime) (hkd : k ≤ d)
    {q : ℕ} (hq : q.Prime) (hqk : q < k) : q ∣ d := by
  by_contra hqd
  obtain ⟨i, hiq, hdvd⟩ := exists_lt_dvd_add_mul hq hqd
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [zero_mul, add_zero] at hdvd
    have ha_mem : a ∈ s := by simpa using ap_mem_of_lt hs (by omega : 0 < k)
    have ha_prime : a.Prime := hprime _ ha_mem
    have haq : q = a := (Nat.dvd_prime ha_prime).mp hdvd |>.resolve_left hq.ne_one
    have hmem : a + q * d ∈ s := ap_mem_of_lt hs hqk
    have hp_mem : (a + q * d).Prime := hprime _ hmem
    have hqdvd : q ∣ a + q * d := by rw [← haq]; exact dvd_add dvd_rfl (dvd_mul_right q d)
    have hgt : q < a + q * d := by nlinarith [hq.two_le]
    rcases (Nat.dvd_prime hp_mem).mp hqdvd with h1 | heq
    · exact hq.ne_one h1
    · omega
  · have hik : i < k := lt_trans hiq hqk
    have hmem : a + i * d ∈ s := ap_mem_of_lt hs hik
    have hp_mem : (a + i * d).Prime := hprime _ hmem
    have ha_prime : a.Prime := by
      have := ap_mem_of_lt hs (by omega : 0 < k)
      simpa using hprime _ this
    have hgt : q < a + i * d := by
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      nlinarith [ha_prime.two_le]
    rcases (Nat.dvd_prime hp_mem).mp hdvd with h1 | heq
    · exact hq.ne_one h1
    · omega

private lemma theta_nat_le_log_of_forall_prime_dvd {m d : ℕ} (hd : 0 < d)
    (hdvd : ∀ q, q.Prime → q ≤ m → q ∣ d) :
    Chebyshev.theta (m : ℝ) ≤ Real.log d := by
  let P : Finset ℕ := (Finset.Ioc 0 m).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p) ∣ d := by
    refine Finset.prod_primes_dvd d (fun p hp ↦ (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_prime⟩
    exact hdvd p hp_prime (Finset.mem_Ioc.mp hp_ioc).2
  have hprod_pos : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hprod_le : (∏ p ∈ P, p) ≤ d := Nat.le_of_dvd hd hprod_dvd
  have htheta : Chebyshev.theta (m : ℝ) = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [htheta]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)

private lemma theta_eventually_ge (δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (1 - δ) * x ≤ Chebyshev.theta x := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  have htend : Tendsto (fun x : ℝ ↦ C * Real.exp (-c * Real.sqrt (Real.log x))) atTop (nhds 0) := by
    have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hlog (max b 0 ^ 2)
      refine ⟨M, fun x hx ↦ ?_⟩
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt (hM x hx)
    have hmul : Tendsto (fun x : ℝ ↦ -c * Real.sqrt (Real.log x)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hsqrt
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log x))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.const_mul C
  have hev : ∀ᶠ x : ℝ in atTop, C * Real.exp (-c * Real.sqrt (Real.log x)) < δ :=
    htend.eventually (gt_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  refine ⟨max 2 X₁, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : X₁ ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hpnt x hx2
  have h2 := (hX₁ x hx1).le
  have h3 : x - Chebyshev.theta x ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have h1' : |x - Chebyshev.theta x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rwa [abs_sub_comm] at h1
    exact (le_abs_self _).trans h1'
  have h4 : C * x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ δ * x := by
    calc C * x * Real.exp (-c * Real.sqrt (Real.log x))
        = (C * Real.exp (-c * Real.sqrt (Real.log x))) * x := by ring
      _ ≤ δ * x := mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith

private lemma longest_le_of_le_one {n : ℕ} (hn : n ≤ 1) :
    longestPrimeArithmeticProgressions n = 0 := by
  unfold longestPrimeArithmeticProgressions
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro k ⟨s, hs_sub, ⟨a, d, hs⟩, hprime⟩
  have hs_empty : s = ∅ := by
    ext m
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hm
    have hm1 := hs_sub hm
    have hmp := hprime m hm
    have hm2 : 2 ≤ m := hmp.two_le
    rcases hm1 with ⟨-, hmn⟩
    omega
  have hcard := hs.1
  rw [hs_empty, ENat.card_coe_set_eq, Set.encard_empty] at hcard
  have hk0 : k = 0 := by exact_mod_cast hcard.symm
  omega

private lemma bddAbove_ap_set (n : ℕ) :
    BddAbove {(k : ℕ) | ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength k ∧ ∀ m ∈ s, m.Prime} := by
  refine ⟨n, ?_⟩
  rintro k ⟨s, hs_sub, ⟨a, d, hs⟩, -⟩
  have hle : ENat.card s ≤ ENat.card (Set.Icc 1 n) := by
    rw [ENat.card_coe_set_eq, ENat.card_coe_set_eq]
    exact Set.encard_le_encard hs_sub
  rw [hs.1] at hle
  have hcard_icc : ENat.card (Set.Icc 1 n) = n := by
    rw [← Finset.coe_Icc, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
    simp
  rw [hcard_icc] at hle
  exact_mod_cast hle

private lemma eventually_longest_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (longestPrimeArithmeticProgressions n : ℝ) ≤ (1 + ε) * Real.log n := by
  let δ : ℝ := min (1 / 2) (ε / (2 * (1 + ε)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (2 * (1 + ε)) := min_le_right _ _
  obtain ⟨X₀, hX₀_ge2, htheta⟩ := theta_eventually_ge δ hδ_pos
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max X₀ 128)
  have hK₀_ge : 128 < K₀ := by
    have : (128 : ℝ) < K₀ := lt_of_le_of_lt (le_max_right _ _) hK₀
    exact_mod_cast this
  have hK₀_X₀ : X₀ < K₀ := lt_of_le_of_lt (le_max_left _ _) hK₀
  have htend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, (2 * K₀ + 2 : ℝ) / (1 + ε) ≤ Real.log (n : ℝ) :=
    htend.eventually_ge_atTop _
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 / ε ≤ Real.log (n : ℝ) :=
    htend.eventually_ge_atTop _
  filter_upwards [hev1, hev2, Filter.eventually_ge_atTop 2] with n hn1 hn2 hn_ge2
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (2 * K₀ + 2 : ℝ) ≤ (1 + ε) * Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    have := (div_le_iff₀ hpos).mp hn1
    linarith
  have h2 : (1 : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hε).mp hn2
    linarith
  have hne : {(k : ℕ) | ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength k ∧ ∀ m ∈ s, m.Prime}.Nonempty :=
    ⟨0, ∅, Set.empty_subset _, ⟨0, 1, by simp [Set.IsAPOfLengthWith]⟩, fun _ h ↦ h.elim⟩
  have hmem := Nat.sSup_mem hne (bddAbove_ap_set n)
  set k := longestPrimeArithmeticProgressions n
  change ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength k ∧ ∀ m ∈ s, m.Prime at hmem
  rcases hmem with ⟨s, hs_sub, ⟨a, d, hs⟩, hprime⟩
  by_cases hk_small : k ≤ 2 * K₀ + 2
  · have : (k : ℝ) ≤ 2 * K₀ + 2 := by exact_mod_cast hk_small
    linarith
  · push Not at hk_small
    have hk_ge2 : 2 ≤ k := by omega
    have hd_pos : 0 < d := ap_d_pos_of_two_le hs hk_ge2
    have hhalf_ge : X₀ ≤ ((k / 2 : ℕ) : ℝ) := by
      have : K₀ ≤ k / 2 := by omega
      exact le_trans hK₀_X₀.le (by exact_mod_cast this)
    have htheta_half : (1 - δ) * ((k / 2 : ℕ) : ℝ) ≤ Real.log d :=
      le_trans (htheta _ hhalf_ge)
        (theta_nat_le_log_of_forall_prime_dvd hd_pos fun q hq hqk ↦
          prime_dvd_d_of_le_half hs hprime hk_ge2 hq hqk)
    have hlogd_ge : (k : ℝ) / 8 ≤ Real.log d := by
      have hhalf_real : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
        have : k ≤ 4 * (k / 2) := by omega
        have : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hk_le_d : k ≤ d := by
      have hd_real_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hexp : Real.exp ((k : ℝ) / 8) ≤ (d : ℝ) := by
        rw [← Real.exp_log hd_real_pos]
        exact Real.exp_le_exp.mpr hlogd_ge
      have hsq : ((k : ℝ) / 16) ^ 2 ≤ Real.exp ((k : ℝ) / 8) := by
        have h16 : (k : ℝ) / 16 ≤ Real.exp ((k : ℝ) / 16) := by
          linarith [Real.add_one_le_exp ((k : ℝ) / 16)]
        have hsq' : ((k : ℝ) / 16) ^ 2 ≤ (Real.exp ((k : ℝ) / 16)) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) / 16 by positivity]
        have heq : (Real.exp ((k : ℝ) / 16)) ^ 2 = Real.exp ((k : ℝ) / 8) := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
        rwa [heq] at hsq'
      have hk256 : (256 : ℝ) ≤ (k : ℝ) := by
        have : 256 ≤ k := by omega
        exact_mod_cast this
      have hkd_real : (k : ℝ) ≤ (d : ℝ) := by nlinarith
      exact_mod_cast hkd_real
    have hd_le_n : d ≤ n := by
      have hmem1 : a + 1 * d ∈ s := ap_mem_of_lt hs (by omega : 1 < k)
      have hle := (hs_sub hmem1).2
      omega
    have hk1_ge : X₀ ≤ ((k - 1 : ℕ) : ℝ) := by
      have : K₀ ≤ k - 1 := by omega
      exact le_trans hK₀_X₀.le (by exact_mod_cast this)
    have htheta_k1 : (1 - δ) * ((k - 1 : ℕ) : ℝ) ≤ Real.log n := by
      have hlog_dn : Real.log d ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast hd_pos) (by exact_mod_cast hd_le_n)
      refine le_trans (htheta _ hk1_ge) (le_trans ?_ hlog_dn)
      exact theta_nat_le_log_of_forall_prime_dvd hd_pos fun q hq hqk ↦
        prime_dvd_d_of_lt_of_k_le_d hs hprime hk_le_d hq (lt_of_le_of_lt hqk (by omega))
    have hprod_ge : 1 ≤ (1 + ε / 2) * (1 - δ) := by
      have h1e : 0 < 1 + ε := by linarith
      have hδ' : 2 * (1 + ε) * δ ≤ ε := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε))).mp hδ_le_eps
        linarith
      nlinarith
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (1 + ε / 2) * Real.log n := by
      have hmul := mul_le_mul_of_nonneg_left htheta_k1 (by positivity : (0 : ℝ) ≤ 1 + ε / 2)
      have hleft : ((k - 1 : ℕ) : ℝ) ≤ (1 + ε / 2) * ((1 - δ) * ((k - 1 : ℕ) : ℝ)) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hprod_ge
      exact le_trans hleft hmul
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    linarith

/--
It follows from the prime number theorem that such a progression has length $\leq(1+o(1))\log N$.
-/
theorem erdos_200.variants.upper : ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
    ∀ n, longestPrimeArithmeticProgressions n ≤ (1 + o n) * log n := by
  let o : ℕ → ℝ := fun n ↦
    if n ≤ 1 then 0 else max 0 ((longestPrimeArithmeticProgressions n : ℝ) / Real.log n - 1)
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_longest_le c hc, Filter.eventually_ge_atTop 2] with n hlen hn2
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ho_eq : o n = max 0 ((longestPrimeArithmeticProgressions n : ℝ) / Real.log n - 1) := by
      dsimp only [o]
      exact ite_eq_right (by omega)
    rw [ho_eq, Real.norm_of_nonneg (le_max_left _ _)]
    simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one]
    refine max_le hc.le ?_
    have hdiv : (longestPrimeArithmeticProgressions n : ℝ) / Real.log n ≤ 1 + c :=
      (div_le_iff₀ hlog_pos).mpr hlen
    linarith
  · intro n
    by_cases hn : n ≤ 1
    · rw [longest_le_of_le_one hn]
      have hlog0 : Real.log (n : ℝ) = 0 := by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
      simp [hlog0]
    · have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have ho_eq : o n = max 0 ((longestPrimeArithmeticProgressions n : ℝ) / Real.log n - 1) := by
        dsimp only [o]
        exact ite_eq_right hn
      rw [ho_eq]
      have hge : (longestPrimeArithmeticProgressions n : ℝ) / Real.log n ≤
          1 + max 0 ((longestPrimeArithmeticProgressions n : ℝ) / Real.log n - 1) := by
        have := le_max_right (0 : ℝ) ((longestPrimeArithmeticProgressions n : ℝ) / Real.log n - 1)
        linarith
      exact (div_le_iff₀ hlog_pos).mp hge

end Erdos200

#print axioms Erdos200.erdos_200.variants.upper
