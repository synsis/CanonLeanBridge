import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1184.lean`

Proves `Erdos1184.erdos_1184.variants.upper` (Erdős [Er76e, Theorem 3]):
for all $\alpha \in \mathbb{R}$, $k \ge 2$, and $n \in \mathbb{N}$ with $n \le k^\alpha - k$,
$$f(n, k) < k(\alpha - 1) + \frac{k}{\log k},$$
where $f(n, k) = \#\{1 \le i \le k \mid P(n + i) > k\}$.

Proof architecture:
- For each $i \in S = \{i \in \{1, \dots, k\} \mid P(n + i) > k\}$, $p_i = P(n + i)$ is a prime
  $> k$ dividing $n + i$.
- Hence $\prod_{i \in S} p_i$ divides $\prod_{i=1}^k (n + i) = k! \binom{n+k}{k}$ and is coprime
  to $k!$, so $\prod_{i \in S} p_i \mid \binom{n+k}{k}$, giving $k^{|S|} \le \binom{n+k}{k}$.
- Thus $k! \cdot k^{|S|} \le \prod_{i=1}^k (n + i) \le (n + k)^k \le k^{\alpha k}$.
- From the Taylor bound $1 + k^k / k! \le e^k$ ($k \ge 2$), we have $k^k < k! \cdot e^k$, so
  $k^{|S| + k} < k^{\alpha k} \cdot e^k$.
- Taking logarithms and dividing by $\log k > 0$ yields $|S| < k(\alpha - 1) + k / \log k$.
-/

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean
-- ============================================================================

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

end Nat

namespace Erdos1184

/-- $f(n,k)$ is the number of $1\le i\le k$ such that $P(n+i)>k$, where $P(m)$ is the largest
prime divisor of $m$ (`Nat.maxPrimeFac`). -/
def f (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac).card

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private lemma list_getLastI_mem (l : List ℕ) (h : l ≠ []) : l.getLastI ∈ l := by
  rw [List.getLastI_eq_getLast?_getD, List.getLast?_eq_some_getLast h, Option.getD_some]
  exact List.getLast_mem h

private lemma prime_not_dvd_factorial {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ¬ p ∣ k.factorial := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero]
    intro h
    have := Nat.le_of_dvd Nat.one_pos h
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1
      omega
    · exact ih (by omega) h2

private lemma maxPrimeFac_prime_and_dvd {m : ℕ} (hm : 2 ≤ m) :
    (m.maxPrimeFac).Prime ∧ m.maxPrimeFac ∣ m := by
  have hm1 : m ≠ 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactorsList ≠ [] := by
    intro hemp
    have hprod := Nat.prod_primeFactorsList hm0
    rw [hemp, List.prod_nil] at hprod
    omega
  have hmem : m.maxPrimeFac ∈ m.primeFactorsList := by
    simp only [Nat.maxPrimeFac, hm1, ite_false]
    exact list_getLastI_mem _ hne
  exact ⟨Nat.prime_of_mem_primeFactorsList hmem, Nat.dvd_of_mem_primeFactorsList hmem⟩

private lemma prod_Icc_eq_factorial_mul_choose (n k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (n + i) = k.factorial * (n + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hch : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + k + 1) * (n + k).choose k := by
      have h := Nat.add_one_mul_choose_eq (n + k) k
      simpa [Nat.add_assoc, Nat.mul_comm] using h.symm
    calc k.factorial * (n + k).choose k * (n + (k + 1))
        = k.factorial * ((n + k + 1) * (n + k).choose k) := by ring
      _ = k.factorial * ((k + 1) * (n + (k + 1)).choose (k + 1)) := by rw [← hch]
      _ = (k + 1).factorial * (n + (k + 1)).choose (k + 1) := by
          rw [Nat.factorial_succ]; ring

private lemma pow_lt_factorial_mul_exp {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ k < (k.factorial : ℝ) * Real.exp (k : ℝ) := by
  have hsum : ∑ m ∈ Finset.range (k + 1), (k : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (by positivity) (k + 1)
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_range]
    rcases hm with rfl | rfl <;> omega
  have h2 : ∑ m ∈ ({0, k} : Finset ℕ), (k : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ m ∈ Finset.range (k + 1), (k : ℝ) ^ m / (m.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  have hne : (0 : ℕ) ≠ k := by omega
  rw [Finset.sum_pair hne] at h2
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
  have hdiv : (k : ℝ) ^ k / (k.factorial : ℝ) < Real.exp (k : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  exact (div_lt_iff₀ hfac_pos).mp hdiv |> fun h => by linarith

-- ============================================================================
-- Main Theorem: `erdos_1184.variants.upper`
-- ============================================================================

/--
Erdős [Er76e, Theorem 3]: for $n\leq k^\alpha-k$
$$f(n,k)<k(\alpha-1)+\frac{k}{\log k}.$$
Erdős notes that this is trivial for $\alpha>2$. We take $k\geq 2$, so that $\log k>0$.
-/
theorem erdos_1184.variants.upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)
    (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :
    (f n k : ℝ) < k * (α - 1) + k / Real.log k := by
  let S : Finset ℕ := (Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac
  have hf_eq : f n k = S.card := rfl
  -- For each i ∈ S, p i = (n + i).maxPrimeFac is prime, > k, and divides n + i.
  have hp_prop : ∀ i ∈ S, ((n + i).maxPrimeFac).Prime ∧
      (n + i).maxPrimeFac ∣ n + i ∧ k < (n + i).maxPrimeFac := by
    intro i hi
    have hgt : k < (n + i).maxPrimeFac := (Finset.mem_filter.mp hi).2
    have hm_ge2 : 2 ≤ n + i := by
      by_contra hlt
      have hle1 : n + i = 0 ∨ n + i = 1 := by omega
      rcases hle1 with h0 | h1
      · rw [h0] at hgt
        simp [Nat.maxPrimeFac, List.getLastI] at hgt
      · rw [h1] at hgt
        simp [Nat.maxPrimeFac] at hgt
        omega
    obtain ⟨hprime, hdvd⟩ := maxPrimeFac_prime_and_dvd hm_ge2
    exact ⟨hprime, hdvd, hgt⟩
  -- Product of maxPrimeFac over S divides ∏ i ∈ Icc 1 k, (n + i) = k! * C(n+k, k).
  have hprod_dvd_full : ∏ i ∈ S, (n + i).maxPrimeFac ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := by
    have h1 : ∏ i ∈ S, (n + i).maxPrimeFac ∣ ∏ i ∈ S, (n + i) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i hi => (hp_prop i hi).2.1
    have h2 : ∏ i ∈ S, (n + i) ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    exact dvd_trans h1 h2
  -- Product of maxPrimeFac over S is coprime to k!.
  have hcop : Nat.Coprime (∏ i ∈ S, (n + i).maxPrimeFac) k.factorial := by
    refine Nat.Coprime.prod_left fun i hi => ?_
    obtain ⟨hprime, _, hgt⟩ := hp_prop i hi
    exact hprime.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial hprime hgt)
  -- Therefore ∏ i ∈ S, maxPrimeFac (n + i) divides C(n + k, k).
  have hprod_dvd_choose : ∏ i ∈ S, (n + i).maxPrimeFac ∣ (n + k).choose k := by
    rw [prod_Icc_eq_factorial_mul_choose] at hprod_dvd_full
    exact hcop.dvd_of_dvd_mul_left hprod_dvd_full
  have hchoose_pos : 0 < (n + k).choose k := Nat.choose_pos (Nat.le_add_left k n)
  have hprod_le_choose : ∏ i ∈ S, (n + i).maxPrimeFac ≤ (n + k).choose k :=
    Nat.le_of_dvd hchoose_pos hprod_dvd_choose
  -- Lower bound k ^ S.card ≤ ∏ i ∈ S, maxPrimeFac (n + i).
  have hpow_le_prod : k ^ S.card ≤ ∏ i ∈ S, (n + i).maxPrimeFac := by
    calc k ^ S.card = ∏ _i ∈ S, k := by rw [Finset.prod_const]
      _ ≤ ∏ i ∈ S, (n + i).maxPrimeFac :=
          Finset.prod_le_prod fun i hi => le_of_lt (hp_prop i hi).2.2
  -- Upper bound k! * k ^ S.card ≤ (n + k) ^ k.
  have hnat_bound : k.factorial * k ^ S.card ≤ (n + k) ^ k := by
    calc k.factorial * k ^ S.card
        ≤ k.factorial * (n + k).choose k :=
          Nat.mul_le_mul_left _ (le_trans hpow_le_prod hprod_le_choose)
      _ = ∏ i ∈ Finset.Icc 1 k, (n + i) := (prod_Icc_eq_factorial_mul_choose n k).symm
      _ ≤ ∏ _i ∈ Finset.Icc 1 k, (n + k) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
          omega
      _ = (n + k) ^ k := by rw [Finset.prod_const, Nat.card_Icc]; simp
  -- Move to ℝ and combine with k^k < k! * exp(k).
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hreal_bound : (k.factorial : ℝ) * (k : ℝ) ^ S.card ≤ (k : ℝ) ^ (α * (k : ℝ)) := by
    have h1 : (k.factorial : ℝ) * (k : ℝ) ^ S.card ≤ ((n : ℝ) + (k : ℝ)) ^ k := by
      exact_mod_cast hnat_bound
    have h2 : ((n : ℝ) + (k : ℝ)) ^ k ≤ ((k : ℝ) ^ α) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h3 : ((k : ℝ) ^ α) ^ k = (k : ℝ) ^ (α * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk_pos)]
    linarith
  have hexp_bound := pow_lt_factorial_mul_exp hk
  have hstrict : (k : ℝ) ^ (S.card + k) < (k : ℝ) ^ (α * (k : ℝ)) * Real.exp (k : ℝ) := by
    calc (k : ℝ) ^ (S.card + k)
        = (k : ℝ) ^ S.card * (k : ℝ) ^ k := pow_add _ _ _
      _ < (k : ℝ) ^ S.card * ((k.factorial : ℝ) * Real.exp (k : ℝ)) :=
          mul_lt_mul_of_pos_left hexp_bound (by positivity)
      _ = ((k.factorial : ℝ) * (k : ℝ) ^ S.card) * Real.exp (k : ℝ) := by ring
      _ ≤ (k : ℝ) ^ (α * (k : ℝ)) * Real.exp (k : ℝ) :=
          mul_le_mul_of_nonneg_right hreal_bound (le_of_lt (Real.exp_pos _))
  -- Take logarithms of both sides.
  have hlog := Real.log_lt_log (by positivity) hstrict
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow hk_pos, Real.log_exp] at hlog
  push_cast at hlog
  -- Solve for S.card < k * (α - 1) + k / log k.
  rw [hf_eq]
  have hdiff : (S.card : ℝ) * Real.log (k : ℝ) <
      (k : ℝ) * (α - 1) * Real.log (k : ℝ) + (k : ℝ) := by linarith
  have hdiv : (S.card : ℝ) < ((k : ℝ) * (α - 1) * Real.log (k : ℝ) + (k : ℝ)) / Real.log (k : ℝ) :=
    (lt_div_iff₀ hlogk_pos).mpr hdiff
  have hrew : ((k : ℝ) * (α - 1) * Real.log (k : ℝ) + (k : ℝ)) / Real.log (k : ℝ) =
      (k : ℝ) * (α - 1) + (k : ℝ) / Real.log (k : ℝ) := by
    field_simp [hlogk_pos.ne']
  linarith

end Erdos1184

#print axioms Erdos1184.erdos_1184.variants.upper
