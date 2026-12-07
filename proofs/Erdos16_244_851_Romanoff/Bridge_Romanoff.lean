import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2201_12783.OrderSeries
import Papers.arxiv_2201_12783.ShiftedPrimeSieve

/-!
# Bridge: Romanoff's Theorem for `ErdosProblems/16.lean`, `244.lean`, and `851.lean`

Proves three zero-PR `research solved` Romanoff theorems simultaneously:
1. `Erdos244.erdos_244.variants.Romanoff` (`FormalConjectures/ErdosProblems/244.lean`)
2. `Erdos851.erdos_851.variants.romanoff` (`FormalConjectures/ErdosProblems/851.lean`)
3. `Erdos16.erdos_16.variant.romanoff` (`FormalConjectures/ErdosProblems/16.lean`)

Builds directly on the two core analytic/number-theoretic pillars formalized in
`google-deepmind/formal-papers-2022 :: arxiv/2201.12783` (Yuchen Ding,
*On a problem of Romanoff type*, `arXiv:2201.12783v1`):
- `Papers.arxiv_2201_12783.shiftedPrimePairCount_le` (Selberg sieve upper bound for shifted
  prime pairs $\pi_2(x, h) \le 2^{12} \frac{x}{\log^2 x} \prod_{p \mid |h|} (1 + p^{-1})$),
- `Papers.arxiv_2201_12783.summable_inv_mul_mulOrderMod_rpow` (convergence of the Romanoff
  multiplicative-order series $\sum_{\gcd(d,g)=1} (d \cdot \operatorname{ord}_d(g))^{-1} < \infty$).
-/

open Filter Finset Nat Set
open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace RomanoffBridge

open Papers.arxiv_2201_12783

/-- The set of numbers of the form `p + g ^ k` with `p` an odd prime and `k ≥ 1`. -/
def oddPrimeAddPowSet (g : ℕ) : Set ℕ :=
  {n : ℕ | ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ∃ k : ℕ, 1 ≤ k ∧ n = p + g ^ k}

/-- If a prime `q` divides a finset product, it divides one of the factors. -/
private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) (T : Finset ℕ)
    (hdvd : q ∣ ∏ p ∈ T, p) : ∃ p ∈ T, q ∣ p := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact False.elim (hq.not_dvd_one hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨p, hp, hqp⟩ := ih hqs
      exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩

/-- For any finite set `S : Finset ℕ`, `1 ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹)`. -/
private lemma one_le_prod_one_add_inv (S : Finset ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : (1 : ℝ) ≤ 1 + (a : ℝ)⁻¹ := by
      linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) a)]
    exact one_le_mul_of_one_le_of_one_le ha1 ih

/-- For a finite set `S` of primes, the product map `T ↦ ∏ q ∈ T, q` on `S.powerset` is injective. -/
private lemma prod_injOn_powerset_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Set.InjOn (fun T : Finset ℕ ↦ ∏ q ∈ T, q) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  ext q
  have h1 : ∀ p ∈ T₁, p.Prime := fun p hp ↦ hS p (hT₁ hp)
  have h2 : ∀ p ∈ T₂, p.Prime := fun p hp ↦ hS p (hT₂ hp)
  constructor <;> intro hq
  · have hq_prime : q.Prime := h1 q hq
    have hdvd : q ∣ ∏ p ∈ T₂, p := heq ▸ Finset.dvd_prod_of_mem _ hq
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq_prime T₂ hdvd
    rwa [← ((h2 p hp).dvd_iff_eq hq_prime.ne_one).mp hqp]
  · have hq_prime : q.Prime := h2 q hq
    have hdvd : q ∣ ∏ p ∈ T₁, p := heq.symm ▸ Finset.dvd_prod_of_mem _ hq
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq_prime T₁ hdvd
    rwa [← ((h1 p hp).dvd_iff_eq hq_prime.ne_one).mp hqp]

/-- Expanding `∏_{p | n, p ∤ g} (1 + p⁻¹)` is bounded above by `∑_{d | n, Coprime d g} d⁻¹`. -/
private lemma prod_primeFactors_coprime_le_sum_divisors {g n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ∣ g), (1 + (p : ℝ)⁻¹)) ≤
      ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d g), (d : ℝ)⁻¹ := by
  set S : Finset ℕ := n.primeFactors.filter (fun p ↦ ¬ p ∣ g)
  have hS_prime : ∀ q ∈ S, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [Finset.prod_one_add]
  have hterm : ∀ T ∈ S.powerset, (∏ p ∈ T, (p : ℝ)⁻¹) = ((∏ p ∈ T, p : ℕ) : ℝ)⁻¹ := by
    intro T _
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) :=
    prod_injOn_powerset_primes hS_prime
  rw [← Finset.sum_image (f := fun d : ℕ ↦ (d : ℝ)⁻¹) (g := fun T : Finset ℕ ↦ ∏ p ∈ T, p)
    (fun T₁ hT₁ T₂ hT₂ h ↦ hinj hT₁ hT₂ h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  rw [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨?_, hn⟩, ?_⟩
  · have hT_pf : T ⊆ n.primeFactors := hTS.trans (Finset.filter_subset _ _)
    have hdvd_pf : (∏ p ∈ T, p) ∣ (∏ p ∈ n.primeFactors, p) :=
      Finset.prod_dvd_prod_of_subset T n.primeFactors id hT_pf
    exact hdvd_pf.trans (Nat.prod_primeFactors_dvd n)
  · refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ ?_
    have hpS := hTS hp
    have hp_prime : p.Prime := hS_prime p hpS
    have hp_ndvd : ¬ p ∣ g := (Finset.mem_filter.mp hpS).2
    exact hp_prime.coprime_iff_not_dvd.mpr hp_ndvd

/-- Separating prime factors dividing `g` from those coprime to `g`. -/
private lemma prod_primeFactors_mul_sub_le {g k₁ d : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d) :
    (∏ p ∈ (g ^ k₁ * (g ^ d - 1)).primeFactors, (1 + (p : ℝ)⁻¹)) ≤
      (∏ p ∈ g.primeFactors, (1 + (p : ℝ)⁻¹)) *
        ∑ m ∈ (g ^ d - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹ := by
  have hgd_pos : 1 < g ^ d := one_lt_pow₀ (by omega) (by omega)
  have hsub_ne : g ^ d - 1 ≠ 0 := by omega
  have hprod_ne : g ^ k₁ * (g ^ d - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) hsub_ne
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p ↦ p ∣ g)]
  have hleft : (∏ p ∈ (g ^ k₁ * (g ^ d - 1)).primeFactors.filter (fun p ↦ p ∣ g),
      (1 + (p : ℝ)⁻¹)) ≤ ∏ p ∈ g.primeFactors, (1 + (p : ℝ)⁻¹) := by
    have hsub : (g ^ k₁ * (g ^ d - 1)).primeFactors.filter (fun p ↦ p ∣ g) ⊆ g.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hpg⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp1, hpg, by omega⟩
    rw [← Finset.prod_sdiff hsub]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (one_le_prod_one_add_inv _)
  have hright : (∏ p ∈ (g ^ k₁ * (g ^ d - 1)).primeFactors.filter (fun p ↦ ¬ p ∣ g),
      (1 + (p : ℝ)⁻¹)) ≤ ∏ p ∈ (g ^ d - 1).primeFactors.filter (fun p ↦ ¬ p ∣ g),
      (1 + (p : ℝ)⁻¹) := by
    have hsub : (g ^ k₁ * (g ^ d - 1)).primeFactors.filter (fun p ↦ ¬ p ∣ g) ⊆
        (g ^ d - 1).primeFactors.filter (fun p ↦ ¬ p ∣ g) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hpng⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp1
      have hp_dvd : p ∣ g ^ k₁ * (g ^ d - 1) := Nat.dvd_of_mem_primeFactors hp1
      rcases hp_prime.dvd_mul.mp hp_dvd with h1 | h2
      · exact False.elim (hpng (hp_prime.dvd_of_dvd_pow h1))
      · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, h2, hsub_ne⟩, hpng⟩
    rw [← Finset.prod_sdiff hsub]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (one_le_prod_one_add_inv _)
  exact mul_le_mul hleft (hright.trans (prod_primeFactors_coprime_le_sum_divisors hsub_ne))
    (Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- If `m ≥ 1`, `Coprime m g`, and `m ∣ g ^ d - 1`, then `mulOrderMod g m ∣ d`. -/
private lemma mulOrderMod_dvd_of_dvd_pow_sub_one {g m d : ℕ} (hg : 2 ≤ g)
    (hdvd : m ∣ g ^ d - 1) :
    mulOrderMod (g : ℤ) m ∣ d := by
  rw [mulOrderMod]
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (g ^ d : ZMod m) = 1 := by
    have hge : 1 ≤ g ^ d := Nat.one_le_pow d g (by omega)
    have hmod : g ^ d ≡ 1 [MOD m] := (Nat.modEq_iff_dvd' hge).2 hdvd |>.symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa using h1

/-- Positivity of `mulOrderMod (g : ℤ) m` for `m ≥ 1` with `Nat.Coprime m g`. -/
private lemma mulOrderMod_pos_of_coprime {g m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m g) :
    0 < mulOrderMod (g : ℤ) m := by
  have : NeZero m := ⟨by omega⟩
  rw [mulOrderMod]
  have hu : IsUnit ((g : ℤ) : ZMod m) := by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime g m).mpr hcop.symm
  obtain ⟨k, hk0, hku⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite hu.unit)
  refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk0, ?_⟩)
  have hv := congrArg Units.val hku
  simpa [hu.unit_spec] using hv

/-- Count of multiples of `r > 0` in `Finset.Icc 1 L` is at most `L / r`. -/
private lemma card_filter_dvd_Icc_le (L r : ℕ) (hr : 0 < r) :
    ((Finset.Icc 1 L).filter (fun d ↦ r ∣ d)).card ≤ L / r := by
  have hsub : (Finset.Icc 1 L).filter (fun d ↦ r ∣ d) ⊆
      (Finset.Icc 1 (L / r)).image (fun q ↦ r * q) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, ⟨q, rfl⟩⟩
    rcases Finset.mem_Icc.mp hdI with ⟨h1, hL⟩
    refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hq0
      have hq : q = 0 := by omega
      subst hq; omega
    · exact (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hL)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Key Romanoff double sum bound:
`∑_{d=1}^L ∑_{m | g^d - 1, gcd(m,g)=1} m⁻¹ ≤ C_g * L`. -/
private lemma exists_romanoff_divisor_sum_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ L : ℕ,
      (∑ d ∈ Finset.Icc 1 L,
        ∑ m ∈ (g ^ d - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹) ≤ C * (L : ℝ) := by
  set f : ℕ → ℝ := fun m ↦
    if 1 ≤ m ∧ Nat.Coprime m g then ((m : ℝ) * (mulOrderMod (g : ℤ) m : ℝ))⁻¹ else 0
  have hf : Summable f := by
    refine (summable_inv_mul_mulOrderMod_rpow hg (α := 1) zero_lt_one).congr fun m ↦ ?_
    simp [f]
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by dsimp [f]; split_ifs <;> positivity
  have hf1 : f 1 = 1 := by
    have hord1 : mulOrderMod (g : ℤ) 1 = 1 := by
      rw [mulOrderMod, Subsingleton.elim ((g : ℤ) : ZMod 1) 1, orderOf_one]
    simp [f, hord1]
  have hC_pos : 0 < ∑' m : ℕ, f m := by
    have := hf.le_tsum 1 fun m _ ↦ hf_nn m
    linarith
  refine ⟨∑' m : ℕ, f m, hC_pos, fun L ↦ ?_⟩
  set U : Finset ℕ := (Finset.Icc 1 (g ^ L)).filter (fun m ↦ Nat.Coprime m g)
  have hswap :
      (∑ d ∈ Finset.Icc 1 L,
        ∑ m ∈ (g ^ d - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹) ≤
      ∑ m ∈ U, (m : ℝ)⁻¹ * (((Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1)).card : ℝ) := by
    have hinner : ∀ d ∈ Finset.Icc 1 L,
        (∑ m ∈ (g ^ d - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹) =
        ∑ m ∈ U, if m ∣ g ^ d - 1 then (m : ℝ)⁻¹ else 0 := by
      intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdL⟩
      have hgd_pos : 1 < g ^ d := one_lt_pow₀ (by omega) (by omega)
      have hsub_ne : g ^ d - 1 ≠ 0 := by omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext m
      simp only [U, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hcop⟩
        have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hm_le : m ≤ g ^ L := (Nat.le_of_dvd (by omega) hdvd).trans
          ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) hdL))
        exact ⟨⟨⟨hm_pos, hm_le⟩, hcop⟩, hdvd⟩
      · rintro ⟨⟨⟨_, _⟩, hcop⟩, hdvd⟩
        exact ⟨⟨hdvd, hsub_ne⟩, hcop⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hord_bound : ∀ m ∈ U,
      (m : ℝ)⁻¹ * (((Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1)).card : ℝ) ≤
        f m * (L : ℝ) := by
    intro m hmU
    rcases Finset.mem_filter.mp hmU with ⟨hmI, hcop⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hord_pos : 0 < mulOrderMod (g : ℤ) m := mulOrderMod_pos_of_coprime hm1 hcop
    have hcard_le : ((Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1)).card ≤
        L / mulOrderMod (g : ℤ) m := by
      have hsub : (Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1) ⊆
          (Finset.Icc 1 L).filter (fun d ↦ mulOrderMod (g : ℤ) m ∣ d) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hdvd⟩
        exact Finset.mem_filter.mpr ⟨hdI, mulOrderMod_dvd_of_dvd_pow_sub_one hg hdvd⟩
      exact (Finset.card_le_card hsub).trans (card_filter_dvd_Icc_le L _ hord_pos)
    have hdiv_le : ((L / mulOrderMod (g : ℤ) m : ℕ) : ℝ) ≤
        (L : ℝ) / (mulOrderMod (g : ℤ) m : ℝ) := Nat.cast_div_le
    have hcard_r : (((Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1)).card : ℝ) ≤
        (L : ℝ) / (mulOrderMod (g : ℤ) m : ℝ) :=
      (Nat.cast_le.mpr hcard_le).trans hdiv_le
    have hfm : f m = ((m : ℝ) * (mulOrderMod (g : ℤ) m : ℝ))⁻¹ := by
      simp [f, hm1, hcop]
    rw [hfm]
    calc (m : ℝ)⁻¹ * (((Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1)).card : ℝ)
        ≤ (m : ℝ)⁻¹ * ((L : ℝ) / (mulOrderMod (g : ℤ) m : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_r (by positivity)
      _ = ((m : ℝ) * (mulOrderMod (g : ℤ) m : ℝ))⁻¹ * (L : ℝ) := by
          rw [div_eq_mul_inv, mul_inv]; ring
  calc (∑ d ∈ Finset.Icc 1 L,
          ∑ m ∈ (g ^ d - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹)
      ≤ ∑ m ∈ U, (m : ℝ)⁻¹ * (((Finset.Icc 1 L).filter (fun d ↦ m ∣ g ^ d - 1)).card : ℝ) := hswap
    _ ≤ ∑ m ∈ U, f m * (L : ℝ) := Finset.sum_le_sum hord_bound
    _ = (∑ m ∈ U, f m) * (L : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' m : ℕ, f m) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (hf.sum_le_tsum U fun m _ ↦ hf_nn m) (Nat.cast_nonneg L)

/-- Main linear lower bound: for every integer base `g ≥ 2`, there exists `c > 0` such that
for all sufficiently large `N : ℕ`, `c * N ≤ ((oddPrimeAddPowSet g ∩ Iio N).ncard : ℝ)`. -/
theorem exists_linear_lower_oddPrimeAddPowSet {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ≤ ((oddPrimeAddPowSet g ∩ Set.Iio N).ncard : ℝ) := by
  obtain ⟨C_ord, hC_ord_pos, hord_sum⟩ := exists_romanoff_divisor_sum_le hg
  set Pg : ℝ := ∏ p ∈ g.primeFactors, (1 + (p : ℝ)⁻¹)
  have hPg_pos : 0 < Pg := Finset.prod_pos fun p hp ↦ by positivity
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- First moment constant c1 and second moment constant C2
  set c1 : ℝ := Real.log 2 / (16 * Real.log (g : ℝ))
  have hc1_pos : 0 < c1 := by positivity
  set C2 : ℝ := 4 * Real.log 4 / Real.log (g : ℝ) +
    (2 : ℝ) ^ 13 * Pg * C_ord / (Real.log (g : ℝ)) ^ 2 + 1
  have hC2_pos : 0 < C2 := by positivity
  refine ⟨c1 ^ 2 / C2, by positivity, ?_⟩
  -- Choose N large enough for Chebyshev + log inequalities
  have hev_M : ∀ᶠ N : ℕ in atTop,
      16 ≤ (N - 1) / 2 ∧
      (4 : ℝ) * Real.log (g : ℝ) ≤ Real.log (((N - 1) / 2 : ℕ) : ℝ) ∧
      (1 : ℝ) ≤ (Real.log 2 / 2) * (((N - 1) / 2 : ℕ) : ℝ) / Real.log (((N - 1) / 2 : ℕ) : ℝ) ∧
      Real.sqrt (((N - 1) / 2 : ℕ) : ℝ) ≤
        Real.log 4 * (((N - 1) / 2 : ℕ) : ℝ) / Real.log (((N - 1) / 2 : ℕ) : ℝ) := by
    have hM_tendsto : Tendsto (fun N : ℕ ↦ ((N - 1) / 2 : ℕ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * b + 1, fun N hN ↦ by omega⟩
    have h1 : ∀ᶠ M : ℕ in atTop, 16 ≤ M := eventually_ge_atTop 16
    have h2 : ∀ᶠ M : ℕ in atTop, 4 * Real.log (g : ℝ) ≤ Real.log (M : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h3 : ∀ᶠ M : ℕ in atTop,
        (1 : ℝ) ≤ (Real.log 2 / 2) * (M : ℝ) / Real.log (M : ℝ) := by
      have ht : Tendsto (fun M : ℕ ↦ (M : ℝ) / Real.log (M : ℝ)) atTop atTop := by
        have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
        have h0 : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨h.congr fun M ↦ by simp only [Function.comp_def, pow_one, one_mul, add_zero], ?_⟩
          filter_upwards [eventually_ge_atTop 3] with M hM
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
          exact div_pos (Real.log_pos hM1) hM_pos
        have hinv : Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ) / (M : ℝ))⁻¹) atTop atTop :=
          Filter.Tendsto.inv_tendsto_nhdsGT_zero h0
        exact hinv.congr fun M ↦ by simp
      have ht' := Tendsto.const_mul_atTop (by positivity : 0 < Real.log 2 / 2) ht
      filter_upwards [ht'.eventually_ge_atTop 1] with M hM
      simpa [mul_div_assoc] using hM
    have h4 : ∀ᶠ M : ℕ in atTop,
        Real.sqrt (M : ℝ) ≤ Real.log 4 * (M : ℝ) / Real.log (M : ℝ) := by
      have hlog_sqrt : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
        have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦ by
            have h1 : max 0 b ≤ Real.sqrt x := by
              rw [← Real.sqrt_sq (le_max_left 0 b)]
              exact Real.sqrt_le_sqrt hx
            exact (le_max_right 0 b).trans h1⟩
        have hcomp := hpow.comp hsqrt
        have h2 : Tendsto (fun x : ℝ ↦ 2 * ((Real.log (Real.sqrt x)) ^ 1 /
            (1 * Real.sqrt x + 0))) atTop (𝓝 (2 * 0)) := hcomp.const_mul 2
        rw [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [pow_one, one_mul, add_zero, Real.log_sqrt (by positivity)]
        ring
      have hnat := hlog_sqrt.comp tendsto_natCast_atTop_atTop
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      filter_upwards [hnat.eventually (gt_mem_nhds hlog4_pos), eventually_ge_atTop 3] with M hM hM3
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      rw [le_div_iff₀ hlogM_pos]
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      have hM' : Real.log (M : ℝ) < Real.log 4 * Real.sqrt (M : ℝ) :=
        (div_lt_iff₀ (Real.sqrt_pos.mpr hM_pos)).mp hM
      calc Real.sqrt (M : ℝ) * Real.log (M : ℝ)
          ≤ Real.sqrt (M : ℝ) * (Real.log 4 * Real.sqrt (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hM'.le (Real.sqrt_nonneg _)
        _ = Real.log 4 * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
        _ = Real.log 4 * (M : ℝ) := by rw [hsq]
    exact hM_tendsto.eventually (h1.and (h2.and (h3.and h4)))
  filter_upwards [hev_M] with N ⟨hM16, hlogM_ge, hpi_half, hsqrt_le⟩
  set M : ℕ := (N - 1) / 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hN_le : (N : ℝ) ≤ 3 * (M : ℝ) := by
    have : N ≤ 3 * M := by omega
    exact_mod_cast this
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M ≤ N)
  set PM : Finset ℕ := (Finset.Icc 3 M).filter Nat.Prime
  set L : ℕ := Nat.log g M
  set K : Finset ℕ := Finset.Icc 1 L
  -- Bounds on L
  have hL_le : (L : ℝ) ≤ Real.log (M : ℝ) / Real.log (g : ℝ) := by
    rw [le_div_iff₀ hlogg_pos]
    have hpow : g ^ L ≤ M := Nat.pow_log_le_self g (by omega)
    have hpow_r : ((g : ℝ) ^ L) ≤ (M : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpow_r
    rwa [Real.log_pow] at hlog
  have hL_ge : Real.log (M : ℝ) / (2 * Real.log (g : ℝ)) ≤ (L : ℝ) := by
    have hlt : M < g ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) M
    have hlt_r : (M : ℝ) < (g : ℝ) ^ (L + 1) := by exact_mod_cast hlt
    have hlog := Real.log_lt_log hM_pos hlt_r
    rw [Real.log_pow] at hlog
    have h1 : Real.log (M : ℝ) / Real.log (g : ℝ) - 1 ≤ (L : ℝ) := by
      have := (div_lt_iff₀ hlogg_pos).mpr hlog
      push_cast at this
      linarith
    have h2 : (1 : ℝ) ≤ Real.log (M : ℝ) / (2 * Real.log (g : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : Real.log (M : ℝ) / (2 * Real.log (g : ℝ)) =
        Real.log (M : ℝ) / Real.log (g : ℝ) - Real.log (M : ℝ) / (2 * Real.log (g : ℝ)) := by ring
    linarith
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) < (L : ℝ) := by
      have : (2 : ℝ) ≤ Real.log (M : ℝ) / (2 * Real.log (g : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have : 1 < L := by exact_mod_cast h1
    omega
  -- Bounds on PM.card
  have hPM_card_eq : PM.card + 1 = Nat.primeCounting M := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have h2 : 2 ∈ (Finset.range (M + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have hdisj : Disjoint PM {2} := by
      rw [Finset.disjoint_singleton_right]
      intro h
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
    have hunion : PM ∪ {2} = (Finset.range (M + 1)).filter Nat.Prime := by
      ext p
      simp only [PM, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton,
        Finset.mem_range]
      constructor
      · rintro (⟨⟨_, hpM⟩, hp⟩ | rfl)
        · exact ⟨by omega, hp⟩
        · exact ⟨by omega, Nat.prime_two⟩
      · rintro ⟨hpM, hp⟩
        rcases eq_or_lt_of_le hp.two_le with rfl | hgt
        · exact Or.inr rfl
        · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hPM_ge : (Real.log 2 / 2) * (M : ℝ) / Real.log (M : ℝ) ≤ (PM.card : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ M)
    have hcast : (PM.card : ℝ) + 1 = (Nat.primeCounting M : ℝ) := by exact_mod_cast hPM_card_eq
    have hsplit : (M : ℝ) * Real.log 2 / Real.log (M : ℝ) =
        2 * ((Real.log 2 / 2) * (M : ℝ) / Real.log (M : ℝ)) := by ring
    linarith
  have hPM_le : (PM.card : ℝ) ≤ 3 * Real.log 4 * (M : ℝ) / Real.log (M : ℝ) := by
    have hcheb := Chebyshev.pi_le_log4_mul_div (x := (M : ℝ)) (by exact_mod_cast (by omega : 1 < M))
    rw [Nat.floor_natCast, Real.log_sqrt hM_pos.le] at hcheb
    have hcast : (PM.card : ℝ) ≤ (Nat.primeCounting M : ℝ) := by
      have : PM.card ≤ Nat.primeCounting M := by omega
      exact_mod_cast this
    have hdiv2 : Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) =
        2 * Real.log 4 * (M : ℝ) / Real.log (M : ℝ) := by ring
    have hadd : 2 * Real.log 4 * (M : ℝ) / Real.log (M : ℝ) +
        Real.log 4 * (M : ℝ) / Real.log (M : ℝ) =
        3 * Real.log 4 * (M : ℝ) / Real.log (M : ℝ) := by ring
    rw [hdiv2] at hcheb
    linarith
  -- Representation count r(n) on Finset.range N
  let r : ℕ → ℕ := fun n ↦ ((PM ×ˢ K).filter fun pk ↦ pk.1 + g ^ pk.2 = n).card
  set T : Finset ℕ := (Finset.range N).filter fun n ↦ 0 < r n
  have hT_sub : (T : Set ℕ) ⊆ oddPrimeAddPowSet g ∩ Set.Iio N := by
    intro n hn
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnN, hrpos⟩
    obtain ⟨⟨p, k⟩, hpk⟩ := Finset.card_pos.mp hrpos
    rcases Finset.mem_filter.mp hpk with ⟨hmem, heq⟩
    rcases Finset.mem_product.mp hmem with ⟨hp, hk⟩
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
    refine ⟨⟨p, hpP, by have := (Finset.mem_Icc.mp hpI).1; omega, k,
      (Finset.mem_Icc.mp hk).1, heq.symm⟩, Finset.mem_range.mp hnN⟩
  have hT_le_ncard : T.card ≤ (oddPrimeAddPowSet g ∩ Set.Iio N).ncard := by
    rw [← Set.ncard_coe_finset T]
    exact Set.ncard_le_ncard hT_sub ((Set.finite_Iio N).subset Set.inter_subset_right)
  -- Every (p, k) ∈ PM ×ˢ K has p + g ^ k ∈ Finset.range N
  have hmaps : ∀ pk ∈ PM ×ˢ K, pk.1 + g ^ pk.2 ∈ Finset.range N := by
    intro ⟨p, k⟩ hpk
    rcases Finset.mem_product.mp hpk with ⟨hp, hk⟩
    have hpM : p ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
    have hgkM : g ^ k ≤ M := (Nat.pow_le_pow_right (by omega) hkL).trans
      (Nat.pow_log_le_self g (by omega))
    exact Finset.mem_range.mpr (by dsimp only; omega)
  -- First moment: ∑_{n ∈ T} r(n) = PM.card * L
  have hsum_r : (∑ n ∈ T, (r n : ℝ)) = (PM.card : ℝ) * (L : ℝ) := by
    have hnat : ∑ n ∈ T, r n = (PM ×ˢ K).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun pk : ℕ × ℕ ↦ pk.1 + g ^ pk.2)
        (s := PM ×ˢ K) (t := Finset.range N) hmaps
      rw [hfib]
      symm
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro n hn hnotT
      simp only [Finset.mem_filter, hn, true_and, not_lt, Nat.le_zero] at hnotT
      exact hnotT
    have hKcard : K.card = L := by simp [K]
    have hcard_prod : (PM ×ˢ K).card = PM.card * L := by rw [Finset.card_product, hKcard]
    rw [← Nat.cast_sum, hnat, hcard_prod, Nat.cast_mul]
  have hfirst : c1 * (N : ℝ) ≤ ∑ n ∈ T, (r n : ℝ) := by
    rw [hsum_r]
    calc c1 * (N : ℝ)
        ≤ c1 * (3 * (M : ℝ)) := mul_le_mul_of_nonneg_left hN_le hc1_pos.le
      _ ≤ (Real.log 2 / (4 * Real.log (g : ℝ))) * (M : ℝ) := by
          dsimp only [c1]
          have : 3 / 16 ≤ (1 : ℝ) / 4 := by norm_num
          have hpos : 0 ≤ Real.log 2 / Real.log (g : ℝ) * (M : ℝ) := by positivity
          calc Real.log 2 / (16 * Real.log (g : ℝ)) * (3 * (M : ℝ))
              = (3 / 16) * (Real.log 2 / Real.log (g : ℝ) * (M : ℝ)) := by ring
            _ ≤ (1 / 4) * (Real.log 2 / Real.log (g : ℝ) * (M : ℝ)) :=
                mul_le_mul_of_nonneg_right this hpos
            _ = Real.log 2 / (4 * Real.log (g : ℝ)) * (M : ℝ) := by ring
      _ = ((Real.log 2 / 2) * (M : ℝ) / Real.log (M : ℝ)) *
          (Real.log (M : ℝ) / (2 * Real.log (g : ℝ))) := by
          field_simp [hlogM_pos.ne', hlogg_pos.ne']
          ring
      _ ≤ (PM.card : ℝ) * (L : ℝ) :=
          mul_le_mul hPM_ge hL_ge (by positivity) (Nat.cast_nonneg _)
  -- Second moment: ∑_{n ∈ T} r(n)^2 ≤ C2 * N
  have hsecond : ∑ n ∈ T, (r n : ℝ) ^ 2 ≤ C2 * (N : ℝ) := by
    -- Express ∑_{n ∈ T} r(n)^2 as card of colliding pairs in (PM ×ˢ K) ×ˢ (PM ×ˢ K)
    set Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((PM ×ˢ K) ×ˢ (PM ×ˢ K)).filter fun x ↦ x.1.1 + g ^ x.1.2 = x.2.1 + g ^ x.2.2
    have hsq_eq : ∑ n ∈ T, (r n) ^ 2 = Q.card := by
      have hrange : ∑ n ∈ Finset.range N, (r n) ^ 2 = Q.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 + g ^ x.1.2)
          (s := Q) (t := Finset.range N) (fun x hx ↦
            hmaps x.1 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)
        rw [hfib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sq, ← Finset.card_product]
        congr 1
        ext ⟨a, b⟩
        simp only [Q, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨ha, han⟩, ⟨hb, hbn⟩⟩
          exact ⟨⟨⟨ha, hb⟩, han.trans hbn.symm⟩, han⟩
        · rintro ⟨⟨⟨ha, hb⟩, hab⟩, han⟩
          exact ⟨⟨ha, han⟩, ⟨hb, hab.symm.trans han⟩⟩
      rw [← hrange]
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro n hn hnotT
      simp only [Finset.mem_filter, hn, true_and, not_lt, Nat.le_zero] at hnotT
      simp [hnotT]
    -- Split Q into k1 = k2 (diagonal), k1 < k2, k2 < k1
    set Q_eq := Q.filter fun x ↦ x.1.2 = x.2.2
    set Q_lt := Q.filter fun x ↦ x.1.2 < x.2.2
    set Q_gt := Q.filter fun x ↦ x.2.2 < x.1.2
    have hQ_split : Q.card ≤ Q_eq.card + Q_lt.card + Q_gt.card := by
      have hsub : Q ⊆ Q_eq ∪ Q_lt ∪ Q_gt := by
        intro x hx
        rcases lt_trichotomy x.1.2 x.2.2 with hlt | heq | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, heq⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hgt⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hQ_gt_eq : Q_gt.card = Q_lt.card := by
      refine Finset.card_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxQ, hgt⟩
        rcases Finset.mem_filter.mp hxQ with ⟨hxP, heq⟩
        rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx2, hx1⟩, heq.symm⟩, hgt⟩
      · intro x _ y _ hxy
        exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyQ, hlt⟩
        rcases Finset.mem_filter.mp hyQ with ⟨hyP, heq⟩
        rcases Finset.mem_product.mp hyP with ⟨hy1, hy2⟩
        exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy2, hy1⟩, heq.symm⟩, hlt⟩, rfl⟩
    have hQ_eq_le : Q_eq.card ≤ PM.card * L := by
      have hsub : Q_eq ⊆ (PM ×ˢ K).image (fun pk ↦ (pk, pk)) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxQ, hk⟩
        rcases Finset.mem_filter.mp hxQ with ⟨hxP, heq⟩
        have hp : x.1.1 = x.2.1 := by rw [hk] at heq; omega
        have hx12 : x.1 = x.2 := Prod.ext hp hk
        exact Finset.mem_image.mpr ⟨x.1, (Finset.mem_product.mp hxP).1, Prod.ext rfl hx12⟩
      have hKcard : K.card = L := by simp [K]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        (by rw [Finset.card_product, hKcard]))
    -- Bound Q_lt via shiftedPrimePairCount
    set Pairs := (K ×ˢ K).filter fun kk ↦ kk.1 < kk.2
    have hQ_lt_le : Q_lt.card ≤
        ∑ kk ∈ Pairs, shiftedPrimePairCount (M : ℝ) ((g ^ kk.2 : ℤ) - (g ^ kk.1 : ℤ)) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ (x.1.2, x.2.2))
        (s := Q_lt) (t := Pairs) (fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxQ, hlt⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hxQ).1 with ⟨hx1, hx2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_product.mp hx1).2, (Finset.mem_product.mp hx2).2⟩, hlt⟩)
      rw [hfib]
      refine Finset.sum_le_sum fun kk _ ↦ ?_
      rw [shiftedPrimePairCount_def, Nat.floor_natCast]
      refine Finset.card_le_card_of_injOn (fun x ↦ (x.2.1, x.1.1)) ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxQlt, hkk⟩
        rcases Finset.mem_filter.mp hxQlt with ⟨hxQ, _⟩
        rcases Finset.mem_filter.mp hxQ with ⟨hxP, heq⟩
        rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
        rcases Finset.mem_filter.mp (Finset.mem_product.mp hx1).1 with ⟨hp1I, hp1P⟩
        rcases Finset.mem_filter.mp (Finset.mem_product.mp hx2).1 with ⟨hp2I, hp2P⟩
        have hkk' := Prod.mk.inj hkk
        have hk1 : x.1.2 = kk.1 := hkk'.1
        have hk2 : x.2.2 = kk.2 := hkk'.2
        have hp1_lo : 3 ≤ x.1.1 := (Finset.mem_Icc.mp hp1I).1
        have hp1_hi : x.1.1 ≤ M := (Finset.mem_Icc.mp hp1I).2
        have hp2_lo : 3 ≤ x.2.1 := (Finset.mem_Icc.mp hp2I).1
        have hp2_hi : x.2.1 ≤ M := (Finset.mem_Icc.mp hp2I).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, hp2_hi⟩,
           Finset.mem_Icc.mpr ⟨by dsimp only; omega, hp1_hi⟩⟩,
          hp2P, hp1P, ?_⟩
        dsimp only
        have heqz : (x.1.1 : ℤ) + (g : ℤ) ^ x.1.2 = (x.2.1 : ℤ) + (g : ℤ) ^ x.2.2 := by
          exact_mod_cast heq
        rw [hk1, hk2] at heqz
        linarith
      · intro x hx y hy hxy
        rcases Finset.mem_filter.mp hx with ⟨_, hkx⟩
        rcases Finset.mem_filter.mp hy with ⟨_, hky⟩
        dsimp only at hxy
        have hxy' := Prod.mk.inj hxy
        have hkx' := Prod.mk.inj hkx
        have hky' := Prod.mk.inj hky
        exact Prod.ext (Prod.ext hxy'.2 (hkx'.1.trans hky'.1.symm))
          (Prod.ext hxy'.1 (hkx'.2.trans hky'.2.symm))
    -- Apply shiftedPrimePairCount_le and bound the sum over Pairs
    have hQ_lt_r : (Q_lt.card : ℝ) ≤
        (2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * Pg * (L : ℝ) * (C_ord * (L : ℝ)) := by
      have h1 : (Q_lt.card : ℝ) ≤ ∑ kk ∈ Pairs,
          (2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) *
            (Pg * ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g),
              (m : ℝ)⁻¹) := by
        refine (Nat.cast_le.mpr hQ_lt_le).trans ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun kk hkk ↦ ?_
        rcases Finset.mem_filter.mp hkk with ⟨_, hlt⟩
        have hpow_lt : g ^ kk.1 < g ^ kk.2 := Nat.pow_lt_pow_right (by omega) hlt
        have hh_ne : ((g ^ kk.2 : ℤ) - (g ^ kk.1 : ℤ)) ≠ 0 := by
          have : (g ^ kk.1 : ℤ) < (g ^ kk.2 : ℤ) := by exact_mod_cast hpow_lt
          omega
        have hsieve := shiftedPrimePairCount_le hh_ne (x := (M : ℝ))
          (by exact_mod_cast (by omega : 3 ≤ M))
        have hnatAbs : ((g ^ kk.2 : ℤ) - (g ^ kk.1 : ℤ)).natAbs =
            g ^ kk.1 * (g ^ (kk.2 - kk.1) - 1) := by
          have hsub : g ^ kk.2 - g ^ kk.1 = g ^ kk.1 * (g ^ (kk.2 - kk.1) - 1) := by
            rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
          have hz : ((g ^ kk.2 : ℤ) - (g ^ kk.1 : ℤ)) = ((g ^ kk.2 - g ^ kk.1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub hpow_lt.le]
            push_cast
            rfl
          rw [hz, Int.natAbs_natCast, hsub]
        rw [hnatAbs] at hsieve
        exact hsieve.trans (mul_le_mul_of_nonneg_left
          (prod_primeFactors_mul_sub_le hg (by omega : 1 ≤ kk.2 - kk.1)) (by positivity))
      -- Bound ∑_{kk ∈ Pairs} ∑_{m | g^(kk.2 - kk.1) - 1} m⁻¹ ≤ L * ∑_{d ∈ Icc 1 L} ...
      have h2 : (∑ kk ∈ Pairs,
            ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹) ≤
          (L : ℝ) * (C_ord * (L : ℝ)) := by
        have hsub : Pairs ⊆ (K ×ˢ Finset.Icc 1 L).image (fun kd ↦ (kd.1, kd.1 + kd.2)) := by
          intro kk hkk
          rcases Finset.mem_filter.mp hkk with ⟨hmem, hlt⟩
          rcases Finset.mem_product.mp hmem with ⟨hk1, hk2⟩
          have hk2L : kk.2 ≤ L := (Finset.mem_Icc.mp hk2).2
          refine Finset.mem_image.mpr ⟨(kk.1, kk.2 - kk.1),
            Finset.mem_product.mpr ⟨hk1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            Prod.ext rfl (Nat.add_sub_of_le hlt.le)⟩
        have hsum_le : (∑ kk ∈ Pairs,
              ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹) ≤
            ∑ kd ∈ K ×ˢ Finset.Icc 1 L,
              ∑ m ∈ (g ^ kd.2 - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹ := by
          calc (∑ kk ∈ Pairs,
                ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹)
              ≤ ∑ kk ∈ (K ×ˢ Finset.Icc 1 L).image (fun kd ↦ (kd.1, kd.1 + kd.2)),
                ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            _ = ∑ kd ∈ K ×ˢ Finset.Icc 1 L,
                ∑ m ∈ (g ^ kd.2 - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹ := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun kd _ ↦ by simp
                · intro a _ b _ hab
                  dsimp only at hab
                  have hab' := Prod.mk.inj hab
                  exact Prod.ext hab'.1 (by omega)
        rw [Finset.sum_product] at hsum_le
        simp only [Finset.sum_const, K, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_le
        exact hsum_le.trans (mul_le_mul_of_nonneg_left (hord_sum L) (Nat.cast_nonneg L))
      calc (Q_lt.card : ℝ)
          ≤ ∑ kk ∈ Pairs, (2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * Pg *
              ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹ := by
            refine h1.trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring))
        _ = (2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * Pg *
              ∑ kk ∈ Pairs,
                ∑ m ∈ (g ^ (kk.2 - kk.1) - 1).divisors.filter (fun m ↦ Nat.Coprime m g), (m : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * Pg * ((L : ℝ) * (C_ord * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * Pg * (L : ℝ) * (C_ord * (L : ℝ)) := by
            ring
    -- Assemble diagonal + 2 * off-diagonal
    have hdiag_r : (Q_eq.card : ℝ) ≤ 4 * Real.log 4 / Real.log (g : ℝ) * (M : ℝ) := by
      have h1 : (Q_eq.card : ℝ) ≤ (PM.card : ℝ) * (L : ℝ) := by exact_mod_cast hQ_eq_le
      calc (Q_eq.card : ℝ)
          ≤ (3 * Real.log 4 * (M : ℝ) / Real.log (M : ℝ)) * (Real.log (M : ℝ) / Real.log (g : ℝ)) :=
            h1.trans (mul_le_mul hPM_le hL_le (Nat.cast_nonneg L) (by positivity))
        _ = 3 * Real.log 4 / Real.log (g : ℝ) * (M : ℝ) := by
            field_simp [hlogM_pos.ne', hlogg_pos.ne']
        _ ≤ 4 * Real.log 4 / Real.log (g : ℝ) * (M : ℝ) := by
            have hpos : 0 ≤ Real.log 4 / Real.log (g : ℝ) * (M : ℝ) := by positivity
            have hdiff : 4 * Real.log 4 / Real.log (g : ℝ) * (M : ℝ) -
                3 * Real.log 4 / Real.log (g : ℝ) * (M : ℝ) =
                Real.log 4 / Real.log (g : ℝ) * (M : ℝ) := by ring
            linarith
    have hoff_r : 2 * (Q_lt.card : ℝ) ≤
        (2 : ℝ) ^ 13 * Pg * C_ord / (Real.log (g : ℝ)) ^ 2 * (M : ℝ) := by
      have hLsq : (L : ℝ) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 / (Real.log (g : ℝ)) ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
      calc 2 * (Q_lt.card : ℝ)
          ≤ 2 * ((2 : ℝ) ^ 12 * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * Pg * (L : ℝ) *
              (C_ord * (L : ℝ))) := mul_le_mul_of_nonneg_left hQ_lt_r (by norm_num)
        _ = (2 : ℝ) ^ 13 * Pg * C_ord * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) * (L : ℝ) ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ 13 * Pg * C_ord * ((M : ℝ) / (Real.log (M : ℝ)) ^ 2) *
              ((Real.log (M : ℝ)) ^ 2 / (Real.log (g : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = (2 : ℝ) ^ 13 * Pg * C_ord / (Real.log (g : ℝ)) ^ 2 * (M : ℝ) := by
            field_simp [hlogM_pos.ne', hlogg_pos.ne']
    have hsum_sq_r : ∑ n ∈ T, (r n : ℝ) ^ 2 = (Q.card : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsq_eq
      simpa using this
    have hQ_r : (Q.card : ℝ) ≤ (Q_eq.card : ℝ) + 2 * (Q_lt.card : ℝ) := by
      have : Q.card ≤ Q_eq.card + 2 * Q_lt.card := by omega
      exact_mod_cast this
    rw [hsum_sq_r]
    calc (Q.card : ℝ)
        ≤ (Q_eq.card : ℝ) + 2 * (Q_lt.card : ℝ) := hQ_r
      _ ≤ 4 * Real.log 4 / Real.log (g : ℝ) * (M : ℝ) +
            (2 : ℝ) ^ 13 * Pg * C_ord / (Real.log (g : ℝ)) ^ 2 * (M : ℝ) := add_le_add hdiag_r hoff_r
      _ ≤ C2 * (M : ℝ) := by
            dsimp only [C2]
            linarith
      _ ≤ C2 * (N : ℝ) := mul_le_mul_of_nonneg_left hM_le_N hC2_pos.le
  -- Cauchy-Schwarz: (∑ r)^2 ≤ T.card * ∑ r^2
  have hcs : (∑ n ∈ T, (r n : ℝ)) ^ 2 ≤ (T.card : ℝ) * ∑ n ∈ T, (r n : ℝ) ^ 2 := by
    have h0 : 0 ≤ ∑ a ∈ T, ∑ b ∈ T, ((r a : ℝ) - (r b : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ a ∈ T, ∑ b ∈ T, ((r a : ℝ) - (r b : ℝ)) ^ 2 =
        2 * ((T.card : ℝ) * ∑ n ∈ T, (r n : ℝ) ^ 2 - (∑ n ∈ T, (r n : ℝ)) ^ 2) := by
      have hterm : ∀ a ∈ T, ∑ b ∈ T, ((r a : ℝ) - (r b : ℝ)) ^ 2 =
          (T.card : ℝ) * (r a : ℝ) ^ 2 - 2 * (r a : ℝ) * (∑ b ∈ T, (r b : ℝ)) +
            ∑ b ∈ T, (r b : ℝ) ^ 2 := by
        intro a _
        have h1 : ∑ b ∈ T, ((r a : ℝ) - (r b : ℝ)) ^ 2 =
            ∑ b ∈ T, ((r a : ℝ) ^ 2 - 2 * (r a : ℝ) * (r b : ℝ) + (r b : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq : (c1 * (N : ℝ)) ^ 2 ≤ (T.card : ℝ) * (C2 * (N : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hfirst 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)))
  have hT_bound : (c1 ^ 2 / C2) * (N : ℝ) ≤ (T.card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC2_pos]
    have hmul : c1 ^ 2 * (N : ℝ) * (N : ℝ) ≤ (T.card : ℝ) * C2 * (N : ℝ) := by
      calc c1 ^ 2 * (N : ℝ) * (N : ℝ) = (c1 * (N : ℝ)) ^ 2 := by ring
        _ ≤ (T.card : ℝ) * (C2 * (N : ℝ)) := hsq
        _ = (T.card : ℝ) * C2 * (N : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hN_pos
  exact hT_bound.trans (Nat.cast_le.mpr hT_le_ncard)

/-- Helper: linear lower bound on `((S ∩ Set.Iio N).ncard : ℝ)` implies `0 < S.lowerDensity`. -/
theorem lowerDensity_pos_of_linear_lower {S : Set ℕ}
    (h : ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ≤ ((S ∩ Set.Iio N).ncard : ℝ)) :
    0 < S.lowerDensity := by
  obtain ⟨c, hc, hev⟩ := h
  rw [Set.lowerDensity]
  have hpd : ∀ᶠ N : ℕ in atTop, c ≤ S.partialDensity Set.univ N := by
    filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have hcard : (Set.Iio N).ncard = N := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [hcard, le_div_iff₀ hN_pos]
    exact hN
  have hbdd' : IsBoundedUnder (· ≤ ·) atTop (fun b : ℕ ↦ S.partialDensity Set.univ b) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun b ↦ by
      simp only [Set.partialDensity]
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_right))⟩
  exact hc.trans_le (Filter.le_liminf_of_le hbdd'.isCoboundedUnder_ge hpd)

end RomanoffBridge

/-! ### Target 1: `FormalConjectures/ErdosProblems/244.lean` -/

namespace Erdos244

/-- Romanoff [Ro34] proved that the answer is yes if $C$ is an integer. -/
theorem erdos_244.variants.Romanoff {C : ℕ} (hC : 1 < C) :
    0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity := by
  apply RomanoffBridge.lowerDensity_pos_of_linear_lower
  obtain ⟨c, hc, hev⟩ := RomanoffBridge.exists_linear_lower_oddPrimeAddPowSet (g := C) hC
  refine ⟨c, hc, hev.mono fun N hN ↦ hN.trans (Nat.cast_le.mpr ?_)⟩
  refine Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
  rintro n ⟨p, hp, -, k, -, rfl⟩
  exact ⟨p, k, hp, by simp⟩

end Erdos244

/-! ### Target 2: `FormalConjectures/ErdosProblems/851.lean` -/

namespace Erdos851

/-- The set of integers of the form `2^k+p`, where `k ≥ 0` and `p` is prime. -/
def twoPowAddPrimeSet : Set ℕ := {(2 ^ k + p) | (k : ℕ) (p : ℕ) (_ : p.Prime)}

/--
The set of integers of the form `2^k+p` (where `p` is prime) has positive lower density.
-/
theorem erdos_851.variants.romanoff : 0 < Set.lowerDensity twoPowAddPrimeSet := by
  apply RomanoffBridge.lowerDensity_pos_of_linear_lower
  obtain ⟨c, hc, hev⟩ := RomanoffBridge.exists_linear_lower_oddPrimeAddPowSet (g := 2) (le_refl 2)
  refine ⟨c, hc, hev.mono fun N hN ↦ hN.trans (Nat.cast_le.mpr ?_)⟩
  refine Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
  rintro n ⟨p, hp, -, k, -, rfl⟩
  exact ⟨k, p, hp, add_comm _ _⟩

end Erdos851

/-! ### Target 3: `FormalConjectures/ErdosProblems/16.lean` -/

namespace Erdos16

/--
A set of natural numbers has positive lower density.
-/
def positive_lower_density (S : Set ℕ) : Prop :=
  open scoped Classical in
  0 < atTop.liminf (fun n : ℕ ↦ ((Nat.count (· ∈ S) n : ℝ) / (n : ℝ) : EReal))

/--
Romanoff [Ro34] showed that the set of odd integers of this form has positive density.
-/
theorem erdos_16.variant.romanoff :
    let S := { n : ℕ | Odd n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k + p }
    positive_lower_density S := by
  open scoped Classical in
  dsimp only [positive_lower_density]
  set S : Set ℕ := { n : ℕ | Odd n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k + p }
  have hsub : RomanoffBridge.oddPrimeAddPowSet 2 ⊆ S := by
    rintro n ⟨p, hp, hp2, k, hk1, rfl⟩
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have h2k_even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    refine ⟨?_, k, p, hp, add_comm _ _⟩
    rw [add_comm]
    exact h2k_even.add_odd hp_odd
  obtain ⟨c, hc, hev⟩ := RomanoffBridge.exists_linear_lower_oddPrimeAddPowSet (g := 2) (le_refl 2)
  have hge : ∀ᶠ n : ℕ in atTop,
      (c : EReal) ≤ ((@Nat.count (· ∈ S) (fun _ ↦ Classical.propDecidable _) n : ℝ) / (n : ℝ) : EReal) := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : c ≤ (@Nat.count (· ∈ S) (fun _ ↦ Classical.propDecidable _) n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hcount_eq : @Nat.count (· ∈ S) (fun _ ↦ Classical.propDecidable _) n = (S ∩ Set.Iio n).ncard := by
        rw [Nat.count_eq_card_filter_range]
        have hset : (S ∩ Set.Iio n) =
            ((@Finset.filter ℕ (· ∈ S) (fun _ ↦ Classical.propDecidable _) (Finset.range n) : Finset ℕ) : Set ℕ) := by
          ext x; simp [and_comm]
        rw [hset, Set.ncard_coe_finset]
      rw [hcount_eq]
      exact hn.trans (Nat.cast_le.mpr (Set.ncard_le_ncard
        (Set.inter_subset_inter_left _ hsub) ((Set.finite_Iio n).subset Set.inter_subset_right)))
    have hdiv : ((@Nat.count (· ∈ S) (fun _ ↦ Classical.propDecidable _) n : ℝ) / (n : ℝ) : EReal) =
        (((@Nat.count (· ∈ S) (fun _ ↦ Classical.propDecidable _) n : ℝ) / (n : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_div]
    rw [hdiv]
    exact EReal.coe_le_coe_iff.mpr hreal
  have hpos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  exact hpos.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hge)

end Erdos16

#print axioms Erdos244.erdos_244.variants.Romanoff
#print axioms Erdos851.erdos_851.variants.romanoff
#print axioms Erdos16.erdos_16.variant.romanoff
