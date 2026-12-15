import OAI.NumberTheory.ABC.Main

/-!
# Unconditional discharge of Erdős Problem #936 (`two_pow_add_one` and `two_pow_sub_one`)

Cross-corpus hypergraph bridge from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
(`openai/math-dec12`, Lean 4.34.1) to the open conjectures
`Erdos936.erdos_936.variants.two_pow_add_one` and
`Erdos936.erdos_936.variants.two_pow_sub_one` in `google-deepmind/formal-conjectures`.
-/

namespace HyperLeanBridge.Erdos936

open Filter Nat OAI.NumberTheory.ABC

/-- Exact `FormalConjecturesForMathlib` definition of $k$-full natural numbers. -/
def Nat.Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Exact `FormalConjecturesForMathlib` definition of powerful ($2$-full) natural numbers. -/
abbrev Nat.Powerful : ℕ → Prop := Nat.Full 2

/-- Exact `FormalConjectures/ErdosProblems/936.lean` predicate. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ Nat.Powerful (a n))

lemma nat_prod_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)))
    (hdvd : ∀ x ∈ s, f x ∣ n) : (∏ x ∈ s, f x) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) :=
      hcop.mono (by simp)
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ x ∈ s, f x) ∣ n := ih hcop_s (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact hcop_a.mul_dvd_of_dvd_of_dvd h1 h2

lemma radical_pos_of_pos {n : ℕ} : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_dvd_self {n : ℕ} : radical n ∣ n := by
  unfold radical
  have hcop : (n.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  exact nat_prod_dvd_of_coprime hcop (fun p hp => Nat.dvd_of_mem_primeFactors hp)

lemma radical_le_of_primeFactors_subset {m n : ℕ} (hsub : m.primeFactors ⊆ n.primeFactors) :
    radical m ≤ radical n := by
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).one_le)

lemma radical_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ≤ radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have h1 : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  have hmul := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  calc
    ∏ p ∈ a.primeFactors ∪ b.primeFactors, id p
        ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, id p) *
            (∏ p ∈ a.primeFactors ∩ b.primeFactors, id p) := Nat.le_mul_of_pos_right _ h1
    _ = (∏ p ∈ a.primeFactors, id p) * (∏ p ∈ b.primeFactors, id p) := hmul

lemma radical_two_pow {n : ℕ} (hn : 1 ≤ n) : radical (2 ^ n) = 2 := by
  unfold radical
  rw [Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two]
  simp

lemma radical_sq_le_of_powerful {n : ℕ} (hn : 0 < n) (hp : Nat.Powerful n) :
    (radical n) ^ 2 ≤ n := by
  have hdvd : (radical n) ^ 2 ∣ n := by
    unfold radical
    rw [← Finset.prod_pow]
    have hcop : (n.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
      intro p hp' q hq' hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
        (Nat.prime_of_mem_primeFactors hq')).mpr hpq).pow 2 2
    exact nat_prod_dvd_of_coprime hcop (fun p hp' => hp p hp')
  exact Nat.le_of_dvd hn hdvd

lemma radical_real_le_rpow_half_of_powerful {n : ℕ} (hn : 0 < n) (hp : Nat.Powerful n) :
    (radical n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hsq : ((radical n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast radical_sq_le_of_powerful hn hp
  have hrad_nn : (0 : ℝ) ≤ radical n := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc
    (radical n : ℝ) = ((radical n : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (radical n : ℝ) 2, ← Real.rpow_mul hrad_nn]
      norm_num
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)

lemma pairwise_coprime_triple_one {b c : ℕ} (hbc : Nat.Coprime b c) :
    ({1, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_right _
  · exact absurd rfl hxy
  · exact hbc
  · exact Nat.coprime_one_right _
  · exact hbc.symm
  · exact absurd rfl hxy

lemma rpow_quarter_bound {c C : ℝ} (hc : 0 < c)
    (hlt : c < C * c ^ (3 / 4 : ℝ)) : c < C ^ 4 := by
  have h1 : c ^ (1 / 4 : ℝ) < C := by
    have hmul : c ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) < C * c ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hc]
      norm_num
      exact hlt
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hc _).le
  have h4 : (c ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < C ^ 4 :=
    pow_lt_pow_left₀ h1 (Real.rpow_pos_of_pos hc _).le (by norm_num)
  have hpow : (c ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = c := by
    rw [← Real.rpow_natCast (c ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hc.le]
    norm_num
  rwa [hpow] at h4

/-- Unconditional discharge of `Erdos936.erdos_936.variants.two_pow_add_one`:
$2^n + 1$ is powerful for only finitely many $n$. -/
theorem erdos_936_two_pow_add_one :
    EventuallyNotPowerful (2 ^ · + 1) := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (1 / 2 : ℝ) (by norm_num)
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let C : ℝ := K' * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hCpos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 4)
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn hpow => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hNle : N ≤ n := le_trans (le_max_left N 1) hn
  have h2pos : 0 < 2 ^ n := by positivity
  have hcpos : 0 < 2 ^ n + 1 := by omega
  have hcop : Nat.Coprime (2 ^ n) (2 ^ n + 1) := by
    simp [add_comm]
  have habc := hK 1 (2 ^ n) (2 ^ n + 1) Nat.one_pos h2pos hcpos
    (pairwise_coprime_triple_one hcop) (by omega)
  have hrad_le : (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ≤
      2 * (2 ^ n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : radical (1 * 2 ^ n * (2 ^ n + 1)) ≤ 2 * radical (2 ^ n + 1) := by
      rw [one_mul]
      calc
        radical (2 ^ n * (2 ^ n + 1)) ≤ radical (2 ^ n) * radical (2 ^ n + 1) :=
          radical_mul_le (by omega) (by omega)
        _ = 2 * radical (2 ^ n + 1) := by rw [radical_two_pow hn1]
    calc
      (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ≤ (2 * radical (2 ^ n + 1) : ℕ) := by
        exact_mod_cast h1
      _ = 2 * (radical (2 ^ n + 1) : ℝ) := by push_cast; rfl
      _ ≤ 2 * ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        gcongr
        exact radical_real_le_rpow_half_of_powerful hcpos hpow
      _ = 2 * (2 ^ n + 1 : ℝ) ^ (1 / 2 : ℝ) := by push_cast; rfl
  have hc_real_pos : (0 : ℝ) < (2 ^ n + 1 : ℝ) := by positivity
  have hlt : (2 ^ n + 1 : ℝ) < C * (2 ^ n + 1 : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : ((2 ^ n + 1 : ℕ) : ℝ) < K * (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ^ (3 / 2 : ℝ) := by
      have : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rwa [this] at habc
    have h2 : K * (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ^ (3 / 2 : ℝ) ≤
        K' * (2 * (2 ^ n + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) := by
      have hrnn : (0 : ℝ) ≤ radical (1 * 2 ^ n * (2 ^ n + 1)) := Nat.cast_nonneg _
      have hrpow_le : (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ^ (3 / 2 : ℝ) ≤
          (2 * (2 ^ n + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hrnn hrad_le (by norm_num)
      calc
        K * (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ^ (3 / 2 : ℝ)
            ≤ K' * (radical (1 * 2 ^ n * (2 ^ n + 1)) : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hrnn _)
        _ ≤ K' * (2 * (2 ^ n + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le hK'pos.le
    have h3 : K' * (2 * (2 ^ n + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        C * (2 ^ n + 1 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc_real_pos.le _),
        ← Real.rpow_mul hc_real_pos.le]
      have : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
      rw [this]
      dsimp only [C]
      ring
    have hcast : ((2 ^ n + 1 : ℕ) : ℝ) = (2 ^ n + 1 : ℝ) := by push_cast; rfl
    linarith [h1, h2, h3, hcast]
  have hc_lt : (2 ^ n + 1 : ℝ) < C ^ 4 := rpow_quarter_bound hc_real_pos hlt
  have hbig : (N : ℝ) ≤ (2 ^ n + 1 : ℝ) := by
    have hnat : N ≤ 2 ^ n + 1 := le_of_lt (calc N ≤ n := hNle
      _ < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ n + 1 := Nat.le_succ _)
    exact_mod_cast hnat
  linarith

/-- Unconditional discharge of `Erdos936.erdos_936.variants.two_pow_sub_one`:
$2^n - 1$ is powerful for only finitely many $n$. -/
theorem erdos_936_two_pow_sub_one :
    EventuallyNotPowerful (2 ^ · - 1) := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (1 / 2 : ℝ) (by norm_num)
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let C : ℝ := K' * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hCpos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 4)
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn hpow => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hNle : N ≤ n := le_trans (le_max_left N 2) hn
  have h2ge4 : 4 ≤ 2 ^ n := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
  have hbpos : 0 < 2 ^ n - 1 := by omega
  have hcpos : 0 < 2 ^ n := by omega
  have hcop : Nat.Coprime (2 ^ n - 1) (2 ^ n) := by
    have hadd : (2 ^ n - 1) + 1 = 2 ^ n := by omega
    rw [← hadd]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have habc := hK 1 (2 ^ n - 1) (2 ^ n) Nat.one_pos hbpos hcpos
    (pairwise_coprime_triple_one hcop) (by omega)
  have hrad_le : (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ≤
      2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : radical (1 * (2 ^ n - 1) * 2 ^ n) ≤ 2 * radical (2 ^ n - 1) := by
      rw [one_mul, mul_comm]
      calc
        radical (2 ^ n * (2 ^ n - 1)) ≤ radical (2 ^ n) * radical (2 ^ n - 1) :=
          radical_mul_le (by omega) (by omega)
        _ = 2 * radical (2 ^ n - 1) := by rw [radical_two_pow (by omega)]
    have hle_c : ((2 ^ n - 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ n) 1
    calc
      (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ≤ (2 * radical (2 ^ n - 1) : ℕ) := by
        exact_mod_cast h1
      _ = 2 * (radical (2 ^ n - 1) : ℝ) := by push_cast; rfl
      _ ≤ 2 * ((2 ^ n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        gcongr
        exact radical_real_le_rpow_half_of_powerful hbpos hpow
      _ ≤ 2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        gcongr
  have hc_real_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr hcpos
  have hlt : ((2 ^ n : ℕ) : ℝ) < C * ((2 ^ n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : ((2 ^ n : ℕ) : ℝ) < K * (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ^ (3 / 2 : ℝ) := by
      have : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rwa [this] at habc
    have h2 : K * (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ^ (3 / 2 : ℝ) ≤
        K' * (2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) := by
      have hrnn : (0 : ℝ) ≤ radical (1 * (2 ^ n - 1) * 2 ^ n) := Nat.cast_nonneg _
      have hrpow_le : (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ^ (3 / 2 : ℝ) ≤
          (2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hrnn hrad_le (by norm_num)
      calc
        K * (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ^ (3 / 2 : ℝ)
            ≤ K' * (radical (1 * (2 ^ n - 1) * 2 ^ n) : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hrnn _)
        _ ≤ K' * (2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le hK'pos.le
    have h3 : K' * (2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        C * ((2 ^ n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc_real_pos.le _),
        ← Real.rpow_mul hc_real_pos.le]
      have : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
      rw [this]
      dsimp only [C]
      ring
    linarith [h1, h2, h3]
  have hc_lt : ((2 ^ n : ℕ) : ℝ) < C ^ 4 := rpow_quarter_bound hc_real_pos hlt
  have hbig : (N : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    have hnat : N ≤ 2 ^ n := le_trans hNle (le_of_lt Nat.lt_two_pow_self)
    exact_mod_cast hnat
  linarith

end HyperLeanBridge.Erdos936
