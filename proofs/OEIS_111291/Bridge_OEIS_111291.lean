import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Formal proof of `OeisA111291.conjecture`

Proves that for all sufficiently large real $x$, the number of refactorable numbers $\le x$
(OEIS A033950 / A111291) is at least $x / (2 \log x)$ (Colton's asymptotic conjecture,
proved by Zelinsky 2002 / Spiro 1985).

## Proof idea
For any distinct odd primes $q < p$, the integer $128 \cdot q \cdot p = 2^7 q p$ has
$\tau(2^7 q p) = 8 \cdot 2 \cdot 2 = 32 \mid 128 \mid 128 q p$, so $128 q p$ is refactorable.
Using the divergence of $\sum_{p \text{ prime}} 1/p$ (`Nat.Primes.not_summable_one_div`),
we fix a finite set $S$ of odd primes with $\sum_{q \in S} 1/q > 128$ and set $B = \max S$.
The map $(q, p) \mapsto 128 q p$ is injective on $q \in S$, $p > B$ prime, and by the prime
number theorem (`Nat.isEquivalent_primeCounting`), for large $x$,
$$T(x) \ge \sum_{q \in S} \left(\pi\!\left(\lfloor x / (128 q) \rfloor\right) - (B + 1)\right)
  \ge \frac{3}{4} \left(\frac{1}{128} \sum_{q \in S} \frac{1}{q}\right) \frac{x}{\log x}
    - |S|(B + 1) \ge \frac{x}{2 \log x}.$$
-/

namespace Nat

/-- Verbatim from `FormalConjecturesForMathlib.NumberTheory.Refactorable`. -/
def IsRefactorable (n : ℕ) : Prop :=
  1 ≤ n ∧ n.divisors.card ∣ n

instance instDecidablePredIsRefactorable : DecidablePred IsRefactorable :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Nat

namespace OeisA111291

open Nat Finset Real Filter

/-- Verbatim from `FormalConjectures/OEIS/111291.lean`. -/
def countRefactorableNat (m : ℕ) : ℕ :=
  (Icc 1 m).filter IsRefactorable |>.card

/-- Verbatim from `FormalConjectures/OEIS/111291.lean`. -/
noncomputable def countRefactorable (x : ℝ) : ℕ :=
  if _hx : x ≥ 1 then
    countRefactorableNat (Int.toNat (floor x))
  else
    0

private lemma isRefactorable_128_mul_mul {q p : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p.Prime) (hqp : q < p) :
    IsRefactorable (128 * q * p) := by
  have hp2 : p ≠ 2 := by
    have := hq.two_le
    omega
  have hne : q ≠ p := Nat.ne_of_lt hqp
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have hqp_cop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne
  have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
  have h128_q : Nat.Coprime 128 q := by
    rw [h128]
    exact h2q.pow_left 7
  have h128_p : Nat.Coprime 128 p := by
    rw [h128]
    exact h2p.pow_left 7
  have h128q_p : Nat.Coprime (128 * q) p := h128_p.mul_left hqp_cop
  refine ⟨by have := hq.pos; have := hp.pos; nlinarith, ?_⟩
  rw [h128q_p.card_divisors_mul, h128_q.card_divisors_mul, h128,
    Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
    hq.divisors, hp.divisors]
  have hq1 : q ≠ 1 := hq.ne_one
  have hp1 : p ≠ 1 := hp.ne_one
  rw [Finset.card_pair hq1.symm, Finset.card_pair hp1.symm]
  have h32 : (7 + 1) * 2 * 2 = 32 := by norm_num
  rw [h32]
  exact ⟨4 * q * p, by ring⟩

private lemma exists_odd_primes_sum_gt (M : ℝ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2) ∧ M < ∑ q ∈ S, (1 / (q : ℝ)) := by
  have hnot : ¬ Summable (fun p : Nat.Primes ↦ (1 / (p : ℝ))) :=
    Nat.Primes.not_summable_one_div
  have h_unbdd : ∃ s : Finset Nat.Primes, M + 1 < ∑ p ∈ s, (1 / (p : ℝ)) := by
    by_contra! hle
    exact hnot (summable_of_sum_le (fun p => by positivity) hle)
  obtain ⟨s, hs⟩ := h_unbdd
  classical
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let s' : Finset Nat.Primes := s.erase p2
  have hs' : M < ∑ p ∈ s', (1 / (p : ℝ)) := by
    by_cases h2 : p2 ∈ s
    · have hadd := Finset.add_sum_erase s (fun p : Nat.Primes => (1 / (p : ℝ))) h2
      have hp2val : (1 / (p2 : ℝ)) = (1 / 2 : ℝ) := by norm_num [p2]
      linarith
    · have heq : s' = s := Finset.erase_eq_of_notMem h2
      rw [heq]
      linarith
  let toNat : Nat.Primes → ℕ := fun p => (p : ℕ)
  refine ⟨s'.image toNat, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    refine ⟨p.prop, ?_⟩
    intro h2
    have : p = p2 := Subtype.ext h2
    exact (Finset.mem_erase.mp hp).1 this
  · have hinj : Set.InjOn toNat (s' : Set Nat.Primes) :=
      fun a _ b _ hab => Subtype.ext hab
    rw [Finset.sum_image hinj]
    exact hs'

private lemma card_primes_Icc_ge (B N : ℕ) :
    Nat.primeCounting N ≤ ((Icc (B + 1) N).filter Nat.Prime).card + (B + 1) := by
  have hsub :
      (Finset.range (N + 1)).filter Nat.Prime ⊆
        (Icc (B + 1) N).filter Nat.Prime ∪ Finset.range (B + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hle : p < B + 1
    · exact Or.inr hle
    · exact Or.inl ⟨⟨by omega, by omega⟩, hp.2⟩
  have hcard := Finset.card_le_card hsub
  have hle := hcard.trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hle
  have hpi : ((Finset.range (N + 1)).filter Nat.Prime).card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  omega

private lemma countRefactorableNat_ge_sum (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (m : ℕ) :
    let B := S.sup id
    ∑ q ∈ S, ((Icc (B + 1) (m / (128 * q))).filter Nat.Prime).card ≤ countRefactorableNat m := by
  intro B
  let T : Finset (Σ _q : ℕ, ℕ) :=
    S.sigma (fun q => (Icc (B + 1) (m / (128 * q))).filter Nat.Prime)
  let f : (Σ _q : ℕ, ℕ) → ℕ := fun x => 128 * x.1 * x.2
  have hcardT : T.card = ∑ q ∈ S, ((Icc (B + 1) (m / (128 * q))).filter Nat.Prime).card := by
    simp [T, Finset.card_sigma]
  rw [← hcardT, countRefactorableNat]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨hqS, ⟨hpB, hpm⟩, hpPrime⟩
    rcases hS x.1 hqS with ⟨hqPrime, hq2⟩
    have hq_le_B : x.1 ≤ B := Finset.le_sup (f := id) hqS
    have hqp : x.1 < x.2 := by omega
    have href : IsRefactorable (128 * x.1 * x.2) :=
      isRefactorable_128_mul_mul hqPrime hq2 hpPrime hqp
    have hle_m : 128 * x.1 * x.2 ≤ m := by
      have h1 : (128 * x.1) * x.2 ≤ (128 * x.1) * (m / (128 * x.1)) :=
        Nat.mul_le_mul_left _ hpm
      exact h1.trans (Nat.mul_div_le m (128 * x.1))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, f]
    exact ⟨⟨href.1, hle_m⟩, href⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx hy
    rcases hx with ⟨hq1S, ⟨hp1B, _⟩, hp1⟩
    rcases hy with ⟨hq2S, ⟨hp2B, _⟩, hp2⟩
    rcases hS x.1 hq1S with ⟨hq1, _⟩
    rcases hS y.1 hq2S with ⟨hq2, _⟩
    have heq : x.1 * x.2 = y.1 * y.2 := by
      dsimp only [f] at hxy
      nlinarith
    have hdvd : x.2 ∣ y.1 * y.2 := ⟨x.1, by linarith⟩
    have hq2_le_B : y.1 ≤ B := Finset.le_sup (f := id) hq2S
    have hndvd : ¬ (x.2 ∣ y.1) := by
      intro h
      have hle := Nat.le_of_dvd hq2.pos h
      omega
    have hp12 : x.2 ∣ y.2 := (hp1.dvd_mul.mp hdvd).resolve_left hndvd
    have hp_eq : x.2 = y.2 := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hp12
    have hq_eq : x.1 = y.1 := by
      rw [hp_eq] at heq
      exact Nat.eq_of_mul_eq_mul_right hp2.pos heq
    cases x
    cases y
    simp only at hq_eq hp_eq
    subst hq_eq
    subst hp_eq
    rfl

private lemma eventually_primeCounting_ge :
    ∀ᶠ y : ℝ in atTop, (3 / 4 : ℝ) * (y / Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  have h1 : Tendsto (fun y : ℝ => (Nat.primeCounting ⌊y⌋₊ : ℝ) / (y / Real.log y)) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      exact ne_of_gt (div_pos (by linarith) (Real.log_pos hy)))).mp Nat.isEquivalent_primeCounting
  have h2 := h1.eventually (Ici_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))
  filter_upwards [h2, eventually_gt_atTop (1 : ℝ)] with y hy hy1
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hpos : 0 < y / Real.log y := div_pos (by linarith) hlog
  exact (le_div_iff₀ hpos).mp hy

private lemma eventually_primeCounting_scaled_ge (c : ℕ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      (3 / 4 : ℝ) * (1 / (c : ℝ)) * (x / Real.log x) ≤
        (Nat.primeCounting (⌊x⌋₊ / c) : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hdiv_tendsto : Tendsto (fun x : ℝ => x / (c : ℝ)) atTop atTop :=
    Tendsto.atTop_div_const hc_pos tendsto_id
  have h1 := hdiv_tendsto.eventually eventually_primeCounting_ge
  filter_upwards [h1, eventually_gt_atTop ((c : ℝ) * 2), eventually_ge_atTop (1 : ℝ)]
    with x hx hxc hx1
  have hfloor : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
    have hiff : ∀ k : ℕ, k ≤ ⌊x / (c : ℝ)⌋₊ ↔ k ≤ ⌊x⌋₊ / c := fun k => by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hc_pos, Nat.le_div_iff_mul_le hc,
        ← Nat.cast_mul, Nat.le_floor_iff (by linarith)]
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
  rw [← hfloor]
  have hx_div_gt : 1 < x / (c : ℝ) := by
    rw [one_lt_div hc_pos]
    linarith
  have hlog_div_pos : 0 < Real.log (x / (c : ℝ)) := Real.log_pos hx_div_gt
  have hx_gt1 : 1 < x := by
    have : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
    nlinarith
  have hlog_le : Real.log (x / (c : ℝ)) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    exact div_le_self (by linarith) (Nat.one_le_cast.mpr hc)
  have hstep : (x / (c : ℝ)) / Real.log x ≤ (x / (c : ℝ)) / Real.log (x / (c : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hlog_div_pos hlog_le
  have hmul : (3 / 4 : ℝ) * ((x / (c : ℝ)) / Real.log x) ≤
      (3 / 4 : ℝ) * ((x / (c : ℝ)) / Real.log (x / (c : ℝ))) :=
    mul_le_mul_of_nonneg_left hstep (by norm_num)
  have hrew : (3 / 4 : ℝ) * (1 / (c : ℝ)) * (x / Real.log x) =
      (3 / 4 : ℝ) * ((x / (c : ℝ)) / Real.log x) := by
    ring
  rw [hrew]
  exact hmul.trans hx

private lemma tendsto_div_log_atTop :
    Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  have hnhds : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos
  have hinv := Tendsto.inv_tendsto_nhdsGT_zero hnhds
  exact hinv.congr (fun x => by simp [Pi.inv_apply, inv_div])

/--
Simon Colton conjectures that the number of refactorable numbers less than $x$ is at least
$\frac{x}{2\log x}$. This is an asymptotic claim, so we state it for sufficiently large $x$.
-/
theorem conjecture : ∀ᶠ x in Filter.atTop,
    (countRefactorable x : ℝ) ≥ x / (2 * Real.log x) := by
  obtain ⟨S, hS, hSsum⟩ := exists_odd_primes_sum_gt 128
  let B : ℕ := S.sup id
  have h_each : ∀ q ∈ S, ∀ᶠ x : ℝ in atTop,
      (3 / 4 : ℝ) * (1 / ((128 * q : ℕ) : ℝ)) * (x / Real.log x) ≤
        (Nat.primeCounting (⌊x⌋₊ / (128 * q)) : ℝ) := by
    intro q hq
    exact eventually_primeCounting_scaled_ge (128 * q) (Nat.mul_pos (by norm_num) (hS q hq).1.pos)
  have h_all : ∀ᶠ x : ℝ in atTop, ∀ q ∈ S,
      (3 / 4 : ℝ) * (1 / ((128 * q : ℕ) : ℝ)) * (x / Real.log x) ≤
        (Nat.primeCounting (⌊x⌋₊ / (128 * q)) : ℝ) :=
    (Finset.eventually_all S).mpr h_each
  have h_big : ∀ᶠ x : ℝ in atTop,
      (4 : ℝ) * ((S.card : ℝ) * ((B + 1 : ℕ) : ℝ)) ≤ x / Real.log x :=
    tendsto_div_log_atTop.eventually_ge_atTop _
  filter_upwards [h_all, h_big, eventually_gt_atTop (1 : ℝ)] with x hx_all hx_big hx1
  have hge1 : x ≥ 1 := le_of_lt hx1
  have hcount_eq : countRefactorable x = countRefactorableNat ⌊x⌋₊ := by
    simp only [countRefactorable, hge1, ↓reduceDIte, Int.toNat_natCast]
  rw [hcount_eq]
  have hnat_bound := countRefactorableNat_ge_sum S hS ⌊x⌋₊
  have hreal_bound :
      (∑ q ∈ S, (((Icc (B + 1) (⌊x⌋₊ / (128 * q))).filter Nat.Prime).card : ℝ)) ≤
        (countRefactorableNat ⌊x⌋₊ : ℝ) := by
    exact_mod_cast hnat_bound
  have hsum_step :
      ∑ q ∈ S, ((3 / 4 : ℝ) * (1 / ((128 * q : ℕ) : ℝ)) * (x / Real.log x) - ((B + 1 : ℕ) : ℝ)) ≤
        ∑ q ∈ S, (((Icc (B + 1) (⌊x⌋₊ / (128 * q))).filter Nat.Prime).card : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    have hpi_le : (Nat.primeCounting (⌊x⌋₊ / (128 * q)) : ℝ) ≤
        (((Icc (B + 1) (⌊x⌋₊ / (128 * q))).filter Nat.Prime).card : ℝ) + ((B + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_primes_Icc_ge B (⌊x⌋₊ / (128 * q))
    have hxq := hx_all q hq
    linarith
  have hsum_eval :
      ∑ q ∈ S, ((3 / 4 : ℝ) * (1 / ((128 * q : ℕ) : ℝ)) * (x / Real.log x) - ((B + 1 : ℕ) : ℝ)) =
        (3 / 4 : ℝ) * (1 / 128 : ℝ) * (∑ q ∈ S, (1 / (q : ℝ))) * (x / Real.log x) -
          (S.card : ℝ) * ((B + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro q _
    push_cast
    ring
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hxlog_pos : 0 ≤ x / Real.log x := by positivity
  have hcoeff : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) * (1 / 128 : ℝ) * (∑ q ∈ S, (1 / (q : ℝ))) := by
    nlinarith
  have hfinal : x / (2 * Real.log x) ≤
      (3 / 4 : ℝ) * (1 / 128 : ℝ) * (∑ q ∈ S, (1 / (q : ℝ))) * (x / Real.log x) -
        (S.card : ℝ) * ((B + 1 : ℕ) : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (x / Real.log x) ≤
        (3 / 4 : ℝ) * (1 / 128 : ℝ) * (∑ q ∈ S, (1 / (q : ℝ))) * (x / Real.log x) :=
      mul_le_mul_of_nonneg_right hcoeff hxlog_pos
    have h2 : x / (2 * Real.log x) = (1 / 2 : ℝ) * (x / Real.log x) := by ring
    linarith
  exact hfinal.trans (hsum_eval ▸ hsum_step.trans hreal_bound)

end OeisA111291

#print axioms OeisA111291.conjecture
