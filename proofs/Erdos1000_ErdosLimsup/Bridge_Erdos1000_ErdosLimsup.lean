/-
Verified Lean 4.36.0 proof for FormalConjectures/ErdosProblems/1000.lean:
  1. `Erdos1000.erdos_1000.variants.limsup_eq_one`:
     `(n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0)
      (h : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0) :
      atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1`
  2. `Erdos1000.erdos_1000.variants.not_tendsto_zero`:
     `(n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) :
      ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0)`
  (Erdős [Er64b]: if `liminf φ_A(k)/n_k = 0`, then `limsup φ_A(k)/n_k = 1`, and in particular
  `φ_A(k)/n_k` cannot tend to `0`.)

Zero conflicting open PRs found via `gh pr list -R google-deepmind/formal-conjectures
--state open --search "Erdos1000" / "phiSeq" / "ErdosProblems/1000" / "limsup_eq_one" /
"not_tendsto_zero"` on 2026-12-07.
Self-contained Mathlib v4.36.0 proof (standard Lean axioms only).

Proof architecture:
  1. Elementary lower bound `(n k).totient ≤ phiSeq n k` (every `a < n k` coprime to `n k` maps
     to `m ∈ Icc 1 (n k)` with `gcd(m, n k) = 1`, so `n k / gcd(m, n k) = n k ∤ n j` for `j < k`).
  2. If `liminf φ_A(k)/n_k = 0`, then the set `P_all` of primes dividing at least one `n k` must
     be infinite; otherwise `φ(n k) / n k = ∏_{p ∣ n k} (1 - 1/p) ≥ ∏_{p ∈ P_all} (1 - 1/p) > 0`
     uniformly in `k`, contradicting `liminf = 0`.
  3. For any `ε > 0` and any `K₀ : ℕ`, since `P_all` is infinite while the primes dividing
     `n 0, ..., n (K₀ - 1)` and the primes `≤ 1 / ε` form finite sets, there exists a prime
     `p ∈ P_all` with `p > 1 / ε` and `∀ j < K₀, ¬ p ∣ n j`. Let `k` be the least index with
     `p ∣ n k`. Then `K₀ ≤ k` and `∀ j < k, ¬ p ∣ n j`. Every `m ∈ Icc 1 (n k)` with `¬ p ∣ m`
     has `p ∣ n k / gcd(m, n k)`, hence `(n k / gcd(m, n k)) ∤ n j` for all `j < k`. Thus
     `phiSeq n k ≥ n k - n k / p`, giving `phiSeq n k / n k ≥ 1 - 1 / p > 1 - ε`.
  4. Together with the trivial upper bound `phiSeq n k / n k ≤ 1`, this gives `limsup = 1`.
  5. `not_tendsto_zero` follows immediately: if `phiSeq n k / n k → 0`, then both `liminf = 0`
     and `limsup = 0`, contradicting `limsup = 1`.
-/

import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter Topology

namespace Erdos1000

/--
Given an infinite sequence of positive integers $A = \{n_1 < n_2 < \cdots\}$, `phiSeq n k` is
$\phi_A(k)$: the number of $1\leq m\leq n_k$ such that $\frac{m}{n_k}$ cannot be written as
$\frac{b}{n_j}$ for any integer $b$ and any $1\leq j<k$; equivalently,
$$
\frac{n_k}{(m,n_k)}\nmid n_j
$$
for all $1\leq j<k$.
-/
def phiSeq (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 (n k)).filter fun m => ∀ j < k, ¬ (n k / Nat.gcd m (n k)) ∣ n j).card

section Helpers

private lemma totient_le_phiSeq (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) (k : ℕ) :
    (n k).totient ≤ phiSeq n k := by
  rw [Nat.totient, phiSeq]
  apply Finset.card_le_card_of_injOn (fun a => if a = 0 then n k else a)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    have hgcd : Nat.gcd (if a = 0 then n k else a) (n k) = 1 := by
      by_cases h : a = 0
      · subst h
        have : n k = 1 := by simpa [Nat.coprime_zero_right] using ha2
        simp [this]
      · simp only [h, ↓reduceIte]
        rw [Nat.gcd_comm]; exact ha2
    have hpos : 0 < n k := lt_of_le_of_lt (Nat.zero_le a) ha1
    have hmem : 1 ≤ (if a = 0 then n k else a) ∧ (if a = 0 then n k else a) ≤ n k := by
      by_cases h : a = 0
      · subst h
        simp only [↓reduceIte]
        omega
      · simp only [h, ↓reduceIte]
        omega
    simp only [Finset.mem_Icc]
    refine ⟨hmem, ?_⟩
    intro j hj
    rw [hgcd, Nat.div_one]
    exact Nat.not_dvd_of_pos_of_lt (hn0.trans_le (hn.monotone (Nat.zero_le j))) (hn hj)
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    simp only at hab
    by_cases h1 : a = 0 <;> by_cases h2 : b = 0
    · simp [h1, h2]
    · have : n k = 1 := by simpa [h1, Nat.coprime_zero_right] using ha.2
      omega
    · have : n k = 1 := by simpa [h2, Nat.coprime_zero_right] using hb.2
      omega
    · simpa [h1, h2] using hab

private lemma phiSeq_le (n : ℕ → ℕ) (k : ℕ) : phiSeq n k ≤ n k := by
  unfold phiSeq
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma ratio_le_one (n : ℕ → ℕ) (k : ℕ) : (phiSeq n k : ℝ) / (n k : ℝ) ≤ 1 := by
  by_cases h0 : n k = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (phiSeq_le n k)

private lemma ratio_nonneg (n : ℕ → ℕ) (k : ℕ) : 0 ≤ (phiSeq n k : ℝ) / (n k : ℝ) := by
  positivity

private lemma totient_div_eq_prod (m : ℕ) (hm : 0 < m) :
    (m.totient : ℝ) / (m : ℝ) = ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 := Nat.totient_eq_mul_prod_factors m
  have hreal : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hq := congr_arg (fun x : ℚ => (x : ℝ)) h1
    push_cast at hq
    simpa [one_div] using hq
  rw [hreal, mul_div_cancel_left₀ _ hm0]

private lemma phiSeq_ge_of_first_prime {n : ℕ → ℕ} {k p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ n k) (hfirst : ∀ j < k, ¬ p ∣ n j) :
    n k - n k / p ≤ phiSeq n k := by
  let S : Finset ℕ := (Finset.Icc 1 (n k)).filter (fun m => ¬ p ∣ m)
  let M : Finset ℕ := (Finset.Icc 1 (n k)).filter (fun m => p ∣ m)
  have hsub : S ⊆ (Finset.Icc 1 (n k)).filter (fun m => ∀ j < k, ¬ (n k / Nat.gcd m (n k)) ∣ n j) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, fun j hj hdiv => ?_⟩
    -- Since p ∣ n k and ¬ p ∣ m, p does not divide gcd(m, n k), so p ∣ n k / gcd(m, n k).
    have hp_ndvd_g : ¬ p ∣ Nat.gcd m (n k) := fun hg => hm.2 (dvd_trans hg (Nat.gcd_dvd_left m (n k)))
    have hmul_eq : Nat.gcd m (n k) * (n k / Nat.gcd m (n k)) = n k :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m (n k))
    have hp_dvd_prod : p ∣ Nat.gcd m (n k) * (n k / Nat.gcd m (n k)) := hmul_eq.symm ▸ hdvd
    have hp_dvd_q : p ∣ n k / Nat.gcd m (n k) := (hp.dvd_mul.mp hp_dvd_prod).resolve_left hp_ndvd_g
    exact hfirst j hj (dvd_trans hp_dvd_q hdiv)
  have hM_card : M.card = n k / p := by
    have hMeq : M = (Finset.Icc 1 (n k / p)).image (fun r => r * p) := by
      ext m
      simp only [M, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, ⟨r, rfl⟩⟩
        refine ⟨r, ⟨?_, ?_⟩, mul_comm r p⟩
        · by_contra hr0
          have : r = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      · rintro ⟨r, ⟨hr1, hrle⟩, rfl⟩
        refine ⟨⟨by nlinarith [hp.pos], ?_⟩, dvd_mul_left p r⟩
        exact le_trans (Nat.mul_le_mul_right p hrle) (Nat.div_mul_le_self (n k) p)
    rw [hMeq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
    simp
  have hsplit : M.card + S.card = (Finset.Icc 1 (n k)).card :=
    Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (n k)) (p := fun m => p ∣ m)
  have hIcc_card : (Finset.Icc 1 (n k)).card = n k := by simp
  have hScard : n k - n k / p = S.card := by omega
  unfold phiSeq
  exact hScard ▸ Finset.card_le_card hsub

end Helpers

/--
In fact he proved that if $\liminf \frac{\phi_A(k)}{n_k}=0$ then
$\limsup \frac{\phi_A(k)}{n_k}=1$.
-/
theorem erdos_1000.variants.limsup_eq_one (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0)
    (h : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0) :
    atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1 := by
  classical
  let f : ℕ → ℝ := fun k => (phiSeq n k : ℝ) / (n k : ℝ)
  have hf_bdd_above : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (ratio_le_one n))⟩
  have hf_bdd_below : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (ratio_nonneg n))⟩
  have hf_cobdd_above : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le atTop (ratio_nonneg n)
  have hf_cobdd_below : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_le atTop (ratio_le_one n)
  -- Step 1: The set of all primes dividing some n k is infinite.
  let P_all : Set ℕ := {p : ℕ | p.Prime ∧ ∃ k, p ∣ n k}
  have hP_inf : P_all.Infinite := by
    intro hfin
    let Pfin : Finset ℕ := hfin.toFinset
    let c : ℝ := ∏ p ∈ Pfin, (1 - (1 : ℝ) / (p : ℝ))
    have hc_pos : 0 < c := by
      apply Finset.prod_pos
      intro p hp
      have hp_prime : p.Prime := (hfin.mem_toFinset.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hf_ge_c : ∀ k, c ≤ f k := by
      intro k
      have hnk_pos : 0 < n k := lt_of_lt_of_le hn0 (hn.monotone (Nat.zero_le k))
      have htot_le : ((n k).totient : ℝ) / (n k : ℝ) ≤ f k :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (totient_le_phiSeq n hn hn0 k))
          (Nat.cast_nonneg _)
      rw [totient_div_eq_prod (n k) hnk_pos] at htot_le
      have hsub : (n k).primeFactors ⊆ Pfin := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        exact hfin.mem_toFinset.mpr ⟨hp.1, k, hp.2.1⟩
      have hprod_le : c ≤ ∏ p ∈ (n k).primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
        dsimp only [c]
        rw [← Finset.prod_sdiff hsub]
        have hrest_le : ∏ p ∈ Pfin \ (n k).primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
          have haux : ∀ S : Finset ℕ, (∀ p ∈ S, (0 : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ) ∧ 1 - (1 : ℝ) / (p : ℝ) ≤ 1) →
              ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
            intro S
            induction S using Finset.cons_induction with
            | empty => intro _; simp
            | cons a s ha ih =>
              intro hs
              rw [Finset.prod_cons]
              have ha' := hs a (Finset.mem_cons_self a s)
              have hs' : 0 ≤ ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ)) :=
                Finset.prod_nonneg fun p hp => (hs p (Finset.mem_cons_of_mem hp)).1
              have hle := ih fun p hp => hs p (Finset.mem_cons_of_mem hp)
              nlinarith
          apply haux
          intro p hp
          have hp_prime : p.Prime := (hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          have h2 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          exact ⟨by linarith, by linarith⟩
        have hfac_nonneg : 0 ≤ ∏ p ∈ (n k).primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
          apply Finset.prod_nonneg
          intro p hp
          have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        nlinarith
      exact le_trans hprod_le htot_le
    have hliminf_ge : c ≤ atTop.liminf f :=
      le_liminf_of_le hf_cobdd_below (Filter.Eventually.of_forall hf_ge_c)
    change atTop.liminf f = 0 at h
    linarith
  -- Step 2: limsup f ≤ 1 and limsup f ≥ 1.
  apply le_antisymm
  · exact limsup_le_of_le hf_cobdd_above (Filter.Eventually.of_forall (ratio_le_one n))
  · apply le_of_forall_pos_le_add
    intro ε hε
    suffices h1 : 1 - ε ≤ atTop.limsup f by linarith
    refine le_limsup_of_frequently_le ?_ hf_bdd_above
    rw [Filter.frequently_atTop]
    intro K0
    -- Avoid finitely many primes dividing n j (j < K0) and primes ≤ ⌈1 / ε⌉₊
    let bad : Finset ℕ :=
      ((Finset.range K0).biUnion (fun j => (n j).primeFactors)) ∪ Finset.range (⌈1 / ε⌉₊ + 1)
    have hex_p : ∃ p ∈ P_all, p ∉ bad := by
      by_contra hnone
      push Not at hnone
      exact hP_inf (bad.finite_toSet.subset hnone)
    obtain ⟨p, ⟨hp_prime, hex_k⟩, hp_not_bad⟩ := hex_p
    let k : ℕ := Nat.find hex_k
    have hk_dvd : p ∣ n k := Nat.find_spec hex_k
    have hk_first : ∀ j < k, ¬ p ∣ n j := fun j hj => Nat.find_min hex_k hj
    have hk_ge : K0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hnk_ne : n k ≠ 0 := (lt_of_lt_of_le hn0 (hn.monotone (Nat.zero_le k))).ne'
      have hp_in : p ∈ bad := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hlt, Nat.mem_primeFactors.mpr ⟨hp_prime, hk_dvd, hnk_ne⟩⟩)
      exact hp_not_bad hp_in
    have hp_gt : 1 / ε < (p : ℝ) := by
      have hp_not_r : p ∉ Finset.range (⌈1 / ε⌉₊ + 1) :=
        fun hmem => hp_not_bad (Finset.mem_union_right _ hmem)
      rw [Finset.mem_range] at hp_not_r
      have h1 : ⌈1 / ε⌉₊ + 1 ≤ p := by omega
      have h2 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith
    have hinv_lt : (1 : ℝ) / (p : ℝ) < ε := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      rw [div_lt_iff₀ hp_pos]
      have := (div_lt_iff₀ hε).mp hp_gt
      linarith
    have hphi_ge : n k - n k / p ≤ phiSeq n k := phiSeq_ge_of_first_prime hp_prime hk_dvd hk_first
    have hnk_pos : 0 < n k := lt_of_lt_of_le hn0 (hn.monotone (Nat.zero_le k))
    have hnk_pos_r : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk_pos
    have hdiv_exact : ((n k / p : ℕ) : ℝ) = (n k : ℝ) / (p : ℝ) := by
      have hmul : (n k / p) * p = n k := Nat.div_mul_cancel hk_dvd
      have hmul_r : ((n k / p : ℕ) : ℝ) * (p : ℝ) = (n k : ℝ) := by exact_mod_cast hmul
      exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hp_prime.ne_zero) hmul_r
    have hsub_le : n k / p ≤ n k := Nat.div_le_self (n k) p
    have hphi_real : (n k : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) ≤ (phiSeq n k : ℝ) := by
      have hcast : ((n k - n k / p : ℕ) : ℝ) ≤ (phiSeq n k : ℝ) := Nat.cast_le.mpr hphi_ge
      rw [Nat.cast_sub hsub_le, hdiv_exact] at hcast
      linarith [show (n k : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) = (n k : ℝ) - (n k : ℝ) / (p : ℝ) by ring]
    have hfk_ge : 1 - (1 : ℝ) / (p : ℝ) ≤ f k := by
      dsimp only [f]
      rw [le_div_iff₀ hnk_pos_r]
      linarith
    exact ⟨k, hk_ge, by linarith⟩

/--
Erdős [Er64b] proved that the limit of $\frac{\phi_A(k)}{n_k}$ as $k\to \infty$ cannot be $0$.
-/
theorem erdos_1000.variants.not_tendsto_zero (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) :
    ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0) := by
  intro htend
  have hliminf : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0 :=
    htend.liminf_eq
  have hlimsup : atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0 :=
    htend.limsup_eq
  have hone := erdos_1000.variants.limsup_eq_one n hn hn0 hliminf
  linarith

end Erdos1000

#print axioms Erdos1000.erdos_1000.variants.limsup_eq_one
#print axioms Erdos1000.erdos_1000.variants.not_tendsto_zero
