import Mathlib

open Filter Asymptotics
open scoped Topology ArithmeticFunction.Moebius

namespace Erdos121

/-- $F_k(N)$ is the size of the largest $A\subseteq \{1,\ldots,N\}$ such that the product of no
$k$ many distinct elements of $A$ is a square. -/
noncomputable def F (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}

private lemma finsupp_finset_sum_apply {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx]

private lemma isSquare_iff_factorization_even {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨c, rfl⟩ p
    have hc : c ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul hc hc]
    simp [← two_mul]
  · intro heven
    let c : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
    refine ⟨c, ?_⟩
    have hc : c ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    apply Nat.eq_of_factorization_eq hn (mul_ne_zero hc hc)
    intro p
    rw [Nat.factorization_mul hc hc, Finsupp.add_apply]
    have hc_fac : c.factorization p = n.factorization p / 2 := by
      have hprod : c.factorization =
          ∑ q ∈ n.primeFactors, (n.factorization q / 2) • Finsupp.single q 1 := by
        dsimp only [c]
        rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hq).factorization]
      rw [hprod, finsupp_finset_sum_apply]
      by_cases hp : p ∈ n.primeFactors
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [Finsupp.single_eq_of_ne hqp.symm]
        · intro h
          exact absurd hp h
      · rw [Finset.sum_eq_zero]
        · rw [Finsupp.notMem_support_iff.mp (by simpa using hp)]
          simp
        · intro q hq
          have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
          simp [Finsupp.single_eq_of_ne hqp.symm]
    rw [hc_fac]
    obtain ⟨k, hk⟩ := heven p
    omega

private lemma squarefree_iff_factorization_le_one {n : ℕ} (hn : n ≠ 0) :
    Squarefree n ↔ ∀ p, n.factorization p ≤ 1 := by
  constructor
  · intro hsf p
    by_contra hlt
    push Not at hlt
    have hp_supp : p ∈ n.factorization.support := by
      rw [Finsupp.mem_support_iff]; omega
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp_supp)
    have hdvd : p ^ 2 ∣ n := by
      rw [hp.pow_dvd_iff_le_factorization hn]
      omega
    have hunit : IsUnit p := hsf p (by simpa [sq] using hdvd)
    exact hp.ne_one (Nat.isUnit_iff.mp hunit)
  · intro hle
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hpow : p ^ 2 ∣ n := by simpa [sq] using hdvd
    have h2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hpow
    have h1 := hle p
    omega

private noncomputable def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), p

private lemma sqfreePart_dvd (n : ℕ) : sqfreePart n ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [← Nat.factorization_le_iff_dvd (by
      rw [sqfreePart, Finset.prod_ne_zero_iff]
      intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero) hn]
    intro p
    have hfac : (sqfreePart n).factorization =
        ∑ q ∈ n.primeFactors.filter (fun q ↦ Odd (n.factorization q)), Finsupp.single q 1 := by
      rw [sqfreePart, Nat.factorization_prod (fun q hq ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization
    rw [hfac, finsupp_finset_sum_apply]
    by_cases hp : p ∈ n.primeFactors.filter (fun q ↦ Odd (n.factorization q))
    · rw [Finset.sum_eq_single p]
      · simp only [Finsupp.single_eq_same]
        have hmem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
        have hpos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hmem)
        omega
      · intro q _ hqp; simp [Finsupp.single_eq_of_ne hqp.symm]
      · intro h; exact absurd hp h
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro q hq
        have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
        simp [Finsupp.single_eq_of_ne hqp.symm]

private lemma sqfreePart_factorization (n p : ℕ) :
    (sqfreePart n).factorization p = if Odd (n.factorization p) then 1 else 0 := by
  have hfac : (sqfreePart n).factorization =
      ∑ q ∈ n.primeFactors.filter (fun q ↦ Odd (n.factorization q)), Finsupp.single q 1 := by
    rw [sqfreePart, Nat.factorization_prod (fun q hq ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization
  rw [hfac, finsupp_finset_sum_apply]
  by_cases hodd : Odd (n.factorization p)
  · have hp_ne : n.factorization p ≠ 0 := by
      intro h0; rw [h0] at hodd; exact Nat.not_odd_zero hodd
    have hp_mem : p ∈ n.primeFactors.filter (fun q ↦ Odd (n.factorization q)) := by
      rw [Finset.mem_filter]
      exact ⟨by simpa using Finsupp.mem_support_iff.mpr hp_ne, hodd⟩
    rw [Finset.sum_eq_single p]
    · simp [hodd]
    · intro q _ hqp; simp [Finsupp.single_eq_of_ne hqp.symm]
    · intro h; exact absurd hp_mem h
  · rw [Finset.sum_eq_zero]
    · simp [hodd]
    · intro q hq
      have hqp : q ≠ p := fun h ↦ hodd (h ▸ (Finset.mem_filter.mp hq).2)
      simp [Finsupp.single_eq_of_ne hqp.symm]

private lemma sqfreePart_squarefree (n : ℕ) : Squarefree (sqfreePart n) := by
  have hne : sqfreePart n ≠ 0 := by
    rw [sqfreePart, Finset.prod_ne_zero_iff]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  rw [squarefree_iff_factorization_le_one hne]
  intro p
  rw [sqfreePart_factorization]
  split_ifs <;> omega

private lemma F_two_eq_card_squarefree (N : ℕ) :
    F 2 N = ((Finset.Icc 1 N).filter Squarefree).card := by
  let S := {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ T ⊆ A, T.card = 2 → ¬ IsSquare (∏ n ∈ T, n)) ∧ A.card = m}
  have hmem : ((Finset.Icc 1 N).filter Squarefree).card ∈ S := by
    refine ⟨(Finset.Icc 1 N).filter Squarefree, Finset.filter_subset _ _, ?_, rfl⟩
    intro T hT hcard hsq
    rw [Finset.card_eq_two] at hcard
    obtain ⟨a, b, hab, rfl⟩ := hcard
    rw [Finset.prod_pair hab] at hsq
    have ha : a ∈ (Finset.Icc 1 N).filter Squarefree := hT (by simp)
    have hb : b ∈ (Finset.Icc 1 N).filter Squarefree := hT (by simp)
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have heven := (isSquare_iff_factorization_even (mul_ne_zero ha0 hb0)).mp hsq
    have hfa := (squarefree_iff_factorization_le_one ha0).mp ha.2
    have hfb := (squarefree_iff_factorization_le_one hb0).mp hb.2
    apply hab
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro p
    have h1 := heven p
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at h1
    have h2 := hfa p
    have h3 := hfb p
    obtain ⟨k, hk⟩ := h1
    omega
  have hub : ∀ m ∈ S, m ≤ ((Finset.Icc 1 N).filter Squarefree).card := by
    rintro m ⟨A, hAsub, hAnosq, rfl⟩
    refine Finset.card_le_card_of_injOn sqfreePart ?_ ?_
    · intro a ha
      have haI := Finset.mem_Icc.mp (hAsub ha)
      have ha0 : a ≠ 0 := by omega
      have hpos : 1 ≤ sqfreePart a := by
        have hne : sqfreePart a ≠ 0 := by
          rw [sqfreePart, Finset.prod_ne_zero_iff]
          intro p hp
          exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
        omega
      have hle : sqfreePart a ≤ a := Nat.le_of_dvd (by omega) (sqfreePart_dvd a)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpos, hle.trans haI.2⟩, sqfreePart_squarefree a⟩
    · intro a ha b hb heq
      by_contra hab
      have haI := Finset.mem_Icc.mp (hAsub ha)
      have hbI := Finset.mem_Icc.mp (hAsub hb)
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hsq : IsSquare (a * b) := by
        rw [isSquare_iff_factorization_even (mul_ne_zero ha0 hb0)]
        intro p
        rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
        have hpf := congrArg (fun x ↦ x.factorization p) heq
        simp only [sqfreePart_factorization] at hpf
        by_cases h1 : Odd (a.factorization p) <;> by_cases h2 : Odd (b.factorization p)
        · exact h1.add_odd h2
        · simp [h1, h2] at hpf
        · simp [h1, h2] at hpf
        · rw [Nat.not_odd_iff_even] at h1 h2
          exact h1.add h2
      have hT : ({a, b} : Finset ℕ) ⊆ A := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab
      have hcontra := hAnosq {a, b} hT hcard
      rw [Finset.prod_pair hab] at hcontra
      exact hcontra hsq
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

private lemma sum_moebius_divisors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hn' := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) h
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hn'
  rw [← hn', Nat.sum_divisorsAntidiagonal (f := fun d e ↦ μ d * ((if e = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hquot : n / d ≠ 0 := (Nat.div_pos hle hpos).ne'
  simp [hquot]

private lemma squarefree_indicator_eq_sum_moebius {m : ℕ} (hm : 1 ≤ m) :
    (if Squarefree m then (1 : ℤ) else 0) =
      ∑ d ∈ (Finset.Icc 1 m).filter (fun d ↦ d ^ 2 ∣ m), μ d := by
  have hm0 : m ≠ 0 := by omega
  let r : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hr0 : r ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hr_fac : ∀ p, r.factorization p = m.factorization p / 2 := by
    intro p
    have hprod : r.factorization =
        ∑ q ∈ m.primeFactors, (m.factorization q / 2) • Finsupp.single q 1 := by
      dsimp only [r]
      rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hq).factorization]
    rw [hprod, finsupp_finset_sum_apply]
    by_cases hp : p ∈ m.primeFactors
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Finsupp.single_eq_of_ne hqp.symm]
      · intro h; exact absurd hp h
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp (by simpa using hp)]; simp
      · intro q hq
        have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
        simp [Finsupp.single_eq_of_ne hqp.symm]
  have hdiv_eq : (Finset.Icc 1 m).filter (fun d ↦ d ^ 2 ∣ m) = r.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      have hd0 : d ≠ 0 := by omega
      refine ⟨?_, hr0⟩
      rw [← Nat.factorization_le_iff_dvd hd0 hr0]
      intro p
      rw [hr_fac p]
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hm0).mpr hdvd p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      omega
    · rintro ⟨hdvd, _⟩
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hr0 hdvd
      have hd2 : d ^ 2 ∣ m := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hm0]
        intro p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hle := (Nat.factorization_le_iff_dvd hd0 hr0).mpr hdvd p
        rw [hr_fac p] at hle
        omega
      have hdm : d ≤ m := by
        have h1 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
        exact h1.trans (Nat.le_of_dvd (by omega) hd2)
      exact ⟨⟨by omega, hdm⟩, hd2⟩
  rw [hdiv_eq]
  have hsf_iff : Squarefree m ↔ r = 1 := by
    rw [squarefree_iff_factorization_le_one hm0]
    constructor
    · intro hle
      apply Nat.eq_of_factorization_eq hr0 one_ne_zero
      intro p
      rw [hr_fac p, Nat.factorization_one, Finsupp.zero_apply]
      have := hle p
      omega
    · intro hr1 p
      have h0 : m.factorization p / 2 = 0 := by
        rw [← hr_fac p, hr1, Nat.factorization_one, Finsupp.zero_apply]
      omega
  have hmob : ∑ d ∈ r.divisors, μ d = if r = 1 then 1 else 0 := sum_moebius_divisors hr0
  simp [hmob, hsf_iff]

private lemma card_squarefree_eq_sum_moebius (N : ℕ) :
    (((Finset.Icc 1 N).filter Squarefree).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), μ d * ((N / d ^ 2 : ℕ) : ℤ) := by
  have h1 : (((Finset.Icc 1 N).filter Squarefree).card : ℤ) =
      ∑ m ∈ Finset.Icc 1 N, (if Squarefree m then (1 : ℤ) else 0) := by
    rw [Finset.sum_boole]
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 N, (if Squarefree m then (1 : ℤ) else 0) =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 (Nat.sqrt N)).filter (fun d ↦ d ^ 2 ∣ m), μ d := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [squarefree_indicator_eq_sum_moebius hm.1]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      have hd2 : d ^ 2 ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hd_le : d ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
      exact ⟨⟨hd1, hd_le⟩, hdvd⟩
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      have hd2 : d ^ 2 ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hdm : d ≤ m := (Nat.le_self_pow (by norm_num) d).trans hd2
      exact ⟨⟨hd1, hdm⟩, hdvd⟩
  rw [h2]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 N).filter (fun m ↦ d ^ 2 ∣ m)).card = N / d ^ 2 := by
    have hbij : ((Finset.Icc 1 N).filter (fun m ↦ d ^ 2 ∣ m)) =
        (Finset.Icc 1 (N / d ^ 2)).image (fun k ↦ d ^ 2 * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      have hd2pos : 0 < d ^ 2 := by have := hd.1; positivity
      constructor
      · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          push Not at hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hd2pos).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        have hkm : d ^ 2 * k ≤ N := by
          have := (Nat.le_div_iff_mul_le hd2pos).mp hkN
          linarith
        exact ⟨⟨by nlinarith, hkm⟩, ⟨k, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Nat.eq_of_mul_eq_mul_left (by have := hd.1; positivity : 0 < d ^ 2) hxy
  exact_mod_cast hcard

private lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma sum_Icc_one_div_sq_tail_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b < a + 1
  · have : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  · push Not at hab
    have hterm : ∀ j ∈ Finset.Icc (a + 1) b,
        (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hjm1.ne' hjpos.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htele : ∑ j ∈ Finset.Icc (a + 1) b, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      have hlen : b = a + (b - a) := by omega
      generalize hk : b - a = k at hlen hab
      subst hlen
      clear hterm hab hk
      induction k with
      | zero =>
        simp
      | succ k ih =>
        have hsplit : Finset.Icc (a + 1) (a + (k + 1)) =
            insert (a + k + 1) (Finset.Icc (a + 1) (a + k)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : a + k + 1 ∉ Finset.Icc (a + 1) (a + k) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert hnotmem, ih]
        have hsub : a + k + 1 - 1 = a + k := by omega
        rw [hsub]
        have hadd : a + (k + 1) = a + k + 1 := by omega
        rw [hadd]
        ring
    calc
      ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (j : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.Icc (a + 1) b, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htele
      _ ≤ 1 / (a : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith

private lemma tendsto_sum_one_div_sq :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := hasSum_zeta_two
  have h' : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h'.congr fun M ↦ ?_
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

private lemma sum_one_div_sq_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_Icc_one_div_sq_tail_le (a := 1) (b := M) le_rfl
    norm_num at htail ⊢
    linarith

private lemma tendsto_sum_moebius_div_sq :
    Tendsto (fun M : ℕ ↦ ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let S : ℕ → ℝ := fun M ↦ ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2
  let Z : ℕ → ℝ := fun M ↦ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2
  have hZ : Tendsto Z atTop (𝓝 (Real.pi ^ 2 / 6)) := tendsto_sum_one_div_sq
  -- Show S M * Z M → 1.
  have hSZ : Tendsto (fun M ↦ S M * Z M) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
    refine ⟨(K + 1) ^ 2, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := (Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K)).trans hM
    have hsqrt_pos : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by nlinarith)
    have hsqrt_gt : K + 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by nlinarith)
    -- Expand S M * Z M over (Icc 1 M) ×ˢ (Icc 1 M) and split into d * k ≤ M and M < d * k.
    let Q := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
    let Q₁ := Q.filter (fun p : ℕ × ℕ ↦ p.1 * p.2 ≤ M)
    let Q₂ := Q.filter (fun p : ℕ × ℕ ↦ ¬ p.1 * p.2 ≤ M)
    have hexpand : S M * Z M = ∑ p ∈ Q, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
      dsimp only [S, Z, Q]
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsplit : ∑ p ∈ Q, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
        (∑ p ∈ Q₁, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) +
        (∑ p ∈ Q₂, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hQ1 : ∑ p ∈ Q₁, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) = 1 := by
      have hgroup : ∑ p ∈ Q₁, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
          ∑ n ∈ Finset.Icc 1 M, ∑ p ∈ Q₁.filter (fun p ↦ p.1 * p.2 = n),
            (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro p hp
        simp only [Q₁, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨by nlinarith, hp.2⟩
      rw [hgroup]
      have hinner : ∀ n ∈ Finset.Icc 1 M,
          ∑ p ∈ Q₁.filter (fun p ↦ p.1 * p.2 = n),
            (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
          if n = 1 then 1 else 0 := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hbij : Q₁.filter (fun p ↦ p.1 * p.2 = n) =
            n.divisors.image (fun d ↦ (d, n / d)) := by
          ext ⟨d, k⟩
          simp only [Q₁, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_image, Nat.mem_divisors, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨⟨hd1, _⟩, ⟨hk1, _⟩⟩, _⟩, hdk⟩
            refine ⟨d, ⟨⟨k, hdk.symm⟩, by omega⟩, rfl, ?_⟩
            exact Nat.div_eq_of_eq_mul_right (by omega) hdk.symm
          · rintro ⟨d', ⟨hdvd, _⟩, rfl, rfl⟩
            have hdpos : 0 < d' := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hdk : d' * (n / d') = n := Nat.mul_div_cancel' hdvd
            have hdle : d' ≤ n := Nat.le_of_dvd (by omega) hdvd
            have hkpos : 1 ≤ n / d' := Nat.div_pos hdle hdpos
            have hkle : n / d' ≤ n := Nat.div_le_self n d'
            exact ⟨⟨⟨⟨hdpos, hdle.trans hn.2⟩, ⟨hkpos, hkle.trans hn.2⟩⟩, by omega⟩, hdk⟩
        rw [hbij, Finset.sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).1)]
        have hrewrite : ∑ d ∈ n.divisors, (μ d : ℝ) / ((d : ℝ) ^ 2 * ((n / d : ℕ) : ℝ) ^ 2) =
            (∑ d ∈ n.divisors, (μ d : ℝ)) / (n : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdk : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdk
          rw [← mul_pow, hcast]
        rw [hrewrite]
        have hmob : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 :=
          sum_moebius_divisors (by omega)
        have hmobR : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then (1 : ℝ) else 0 := by
          have := congrArg (Int.cast (R := ℝ)) hmob
          push_cast at this
          simpa using this
        rw [hmobR]
        split_ifs with h1
        · subst h1; norm_num
        · simp
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_ite_eq' (Finset.Icc 1 M) 1]
      simp [hM1]
    have hQ2 : |∑ p ∈ Q₂, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)| ≤
        4 / (Nat.sqrt M : ℝ) := by
      let R₁ := (Finset.Icc (Nat.sqrt M + 1) M) ×ˢ (Finset.Icc 1 M)
      let R₂ := (Finset.Icc 1 M) ×ˢ (Finset.Icc (Nat.sqrt M + 1) M)
      have hsub : Q₂ ⊆ R₁ ∪ R₂ := by
        intro ⟨d, k⟩ hp
        simp only [Q₂, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_le] at hp
        simp only [R₁, R₂, Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
        by_cases hd : Nat.sqrt M + 1 ≤ d
        · exact Or.inl ⟨⟨hd, hp.1.1.2⟩, hp.1.2⟩
        · push Not at hd
          have hk : Nat.sqrt M + 1 ≤ k := by
            by_contra hk'
            push Not at hk'
            have h1 : d ≤ Nat.sqrt M := by omega
            have h2 : k ≤ Nat.sqrt M := by omega
            have h3 : d * k ≤ Nat.sqrt M * Nat.sqrt M := Nat.mul_le_mul h1 h2
            have h4 : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
            omega
          exact Or.inr ⟨hp.1.1, ⟨hk, hp.1.2.2⟩⟩
      have hbound_abs : |∑ p ∈ Q₂, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)| ≤
          ∑ p ∈ Q₂, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 by positivity)]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (by positivity)
      have hbound_union : ∑ p ∈ Q₂, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤
          (∑ p ∈ R₁, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) +
          (∑ p ∈ R₂, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
        have hui := Finset.sum_union_inter (s₁ := R₁) (s₂ := R₂)
          (f := fun p : ℕ × ℕ ↦ (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))
        have hinter : 0 ≤ ∑ p ∈ R₁ ∩ R₂, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have hR1 : ∑ p ∈ R₁, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ 2 / (Nat.sqrt M : ℝ) := by
        dsimp only [R₁]
        rw [Finset.sum_product]
        have hfac : ∑ d ∈ Finset.Icc (Nat.sqrt M + 1) M, ∑ k ∈ Finset.Icc 1 M,
            (1 : ℝ) / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) =
            (∑ d ∈ Finset.Icc (Nat.sqrt M + 1) M, (1 : ℝ) / (d : ℝ) ^ 2) *
            (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfac]
        have h1 := sum_Icc_one_div_sq_tail_le (a := Nat.sqrt M) (b := M) hsqrt_pos
        have h2 := sum_one_div_sq_le_two M
        have hnn1 : 0 ≤ ∑ d ∈ Finset.Icc (Nat.sqrt M + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hnn2 : 0 ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        calc
          _ ≤ (1 / (Nat.sqrt M : ℝ)) * 2 := mul_le_mul h1 h2 hnn2 (by positivity)
          _ = 2 / (Nat.sqrt M : ℝ) := by ring
      have hR2 : ∑ p ∈ R₂, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ 2 / (Nat.sqrt M : ℝ) := by
        dsimp only [R₂]
        rw [Finset.sum_product]
        have hfac : ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (Nat.sqrt M + 1) M,
            (1 : ℝ) / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) =
            (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2) *
            (∑ k ∈ Finset.Icc (Nat.sqrt M + 1) M, (1 : ℝ) / (k : ℝ) ^ 2) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfac]
        have h1 := sum_one_div_sq_le_two M
        have h2 := sum_Icc_one_div_sq_tail_le (a := Nat.sqrt M) (b := M) hsqrt_pos
        have hnn2 : 0 ≤ ∑ k ∈ Finset.Icc (Nat.sqrt M + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        calc
          _ ≤ 2 * (1 / (Nat.sqrt M : ℝ)) := mul_le_mul h1 h2 hnn2 (by positivity)
          _ = 2 / (Nat.sqrt M : ℝ) := by ring
      calc
        |∑ p ∈ Q₂, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)|
          ≤ 2 / (Nat.sqrt M : ℝ) + 2 / (Nat.sqrt M : ℝ) := by linarith
        _ = 4 / (Nat.sqrt M : ℝ) := by ring
    rw [Real.dist_eq, hexpand, hsplit, hQ1, add_sub_cancel_left]
    have hsq_pos : (0 : ℝ) < Nat.sqrt M := by exact_mod_cast hsqrt_pos
    have hK_lt : 4 / (Nat.sqrt M : ℝ) < ε := by
      rw [div_lt_iff₀ hsq_pos]
      have h1 : 4 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      have h2 : (K : ℝ) < (Nat.sqrt M : ℝ) := by exact_mod_cast (by omega : K < Nat.sqrt M)
      nlinarith
    exact hQ2.trans_lt hK_lt
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hdiv := hSZ.div hZ hpi
  have hval : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hZpos : 0 < Z M := by
    dsimp only [Z]
    have h1 : (1 : ℝ) / (1 : ℝ) ^ 2 ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)
    linarith
  exact mul_div_cancel_right₀ (S M) hZpos.ne'

/-- Erdős, Sós, and Sárközy [ESS95] proved $F_2(N)=\left(\frac{6}{\pi^2}+o(1)\right)N$. -/
theorem erdos_121.variants.two :
    (fun N : ℕ => (F 2 N : ℝ)) ~[atTop] fun N : ℕ => 6 / Real.pi ^ 2 * N := by
  have hlim : Tendsto (fun N : ℕ ↦ (F 2 N : ℝ) / (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have hmain : Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2)
        atTop (𝓝 (6 / Real.pi ^ 2)) :=
      tendsto_sum_moebius_div_sq.comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sqrt_le_sqrt h) fun b ↦ ⟨b * b, by simp⟩)
    have herr : Tendsto (fun N : ℕ ↦ ((Nat.sqrt N : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ 1 / Real.sqrt N) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
        rw [div_le_div_iff₀ hNpos hsqrt_pos, one_mul]
        calc
          (Nat.sqrt N : ℝ) * Real.sqrt N ≤ Real.sqrt N * Real.sqrt N :=
            mul_le_mul_of_nonneg_right hsq hsqrt_pos.le
          _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      · exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Metric.tendsto_atTop] at hmain herr ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hmain (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := herr (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
    have h1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have h2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hdiff : |(F 2 N : ℝ) / (N : ℝ) -
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2| ≤
        (Nat.sqrt N : ℝ) / (N : ℝ) := by
      have hcard : (F 2 N : ℝ) = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
        rw [F_two_eq_card_squarefree]
        have := congrArg (Int.cast (R := ℝ)) (card_squarefree_eq_sum_moebius N)
        push_cast at this
        exact this
      rw [hcard, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            |(μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - (μ d : ℝ) / (d : ℝ) ^ 2|
          ≤ ∑ _d ∈ Finset.Icc 1 (Nat.sqrt N), (1 : ℝ) / (N : ℝ) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            rw [Finset.mem_Icc] at hd
            have hd2pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
              have : (0 : ℝ) < d := by exact_mod_cast hd.1
              positivity
            have hrewrite : (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - (μ d : ℝ) / (d : ℝ) ^ 2 =
                (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) / (N : ℝ) := by
              field_simp [hNpos.ne', hd2pos.ne']
            rw [hrewrite, abs_div, abs_mul, abs_of_pos hNpos]
            have hfloor_le : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
              rw [le_div_iff₀ hd2pos]
              exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
            have hfloor_ge : (N : ℝ) / (d : ℝ) ^ 2 - 1 ≤ ((N / d ^ 2 : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hd2pos]
              have hlt : N < (N / d ^ 2 + 1) * d ^ 2 := by
                have hd2nat : 0 < d ^ 2 := by have := hd.1; positivity
                have := Nat.lt_div_mul_add (a := N) (b := d ^ 2) hd2nat
                linarith
              have hltR : (N : ℝ) < (((N / d ^ 2 : ℕ) : ℝ) + 1) * (d : ℝ) ^ 2 := by
                exact_mod_cast hlt
              linarith
            have habs_frac : |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
            have hmul_le : |(μ d : ℝ)| * |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
              calc
                |(μ d : ℝ)| * |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2|
                  ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one d) habs_frac (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact div_le_div_of_nonneg_right hmul_le hNpos.le
        _ = (Nat.sqrt N : ℝ) / (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hsub : Nat.sqrt N + 1 - 1 = Nat.sqrt N := by omega
            rw [hsub]
            ring
    have hd1 := hN₁ N h1
    have hd2 := hN₂ N h2
    rw [Real.dist_eq] at hd1 hd2 ⊢
    rw [sub_zero, abs_of_nonneg (by positivity)] at hd2
    have htri : |(F 2 N : ℝ) / (N : ℝ) - 6 / Real.pi ^ 2| ≤
        |(F 2 N : ℝ) / (N : ℝ) - ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2| +
        |∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2| := by
      have := abs_add_le
        ((F 2 N : ℝ) / (N : ℝ) - ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2)
        (∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2)
      simpa using this
    linarith
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hpi : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have hdiv := hlim.div_const (6 / Real.pi ^ 2)
    rw [div_self hpi] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hNpos, hpi]
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    positivity

end Erdos121

#print axioms Erdos121.erdos_121.variants.two
