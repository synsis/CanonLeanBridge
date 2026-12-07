import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import OAI.Combinatorics.Sunflower.FixedBase

/-!
# Certified Cross-Repo Bridge: Erdős Problem 535 Strong Sunflower Conjecture (`Erdos535.erdos_535.variants.sunflower_strong`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/535.lean`):
  - `Erdos535.erdos_535.variants.sunflower_strong` (`@[category research open, AMS 5 11]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/Sunflower/FixedBase.lean`):
  - `OAI.Combinatorics.Sunflower.fixedBase_words`
-/

namespace LeanHarvest.Erdos535SunflowerStrongBridge

open ArithmeticFunction
open scoped Finset BigOperators Omega

/-- Verbatim from `FormalConjectures/ErdosProblems/535.lean`. -/
def NoConstantPairwiseGcdCoprimeSubsets (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r →
    ¬ (∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1)

/-- Verbatim from `FormalConjectures/ErdosProblems/535.lean`. -/
def AllBigOmega (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, 1 ≤ a ∧ Ω a = k

/-- Number of ordered compositions of `k` into `s` positive parts is at most `2 ^ k`. -/
private lemma card_compositions_le_two_pow (k s : ℕ)
    (E : Finset (Fin s → ℕ))
    (hE : ∀ e ∈ E, (∀ j : Fin s, 1 ≤ e j) ∧ (∑ j : Fin s, e j) = k) :
    E.card ≤ 2 ^ k := by
  classical
  -- Map each composition `e` to the finset of prefix sums `(∑_{i ≤ j} e i) - 1 ∈ Fin k`.
  let prefixSum (e : Fin s → ℕ) (j : Fin s) : ℕ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin s => i ≤ j), e i
  have hprefix_pos : ∀ e ∈ E, ∀ j : Fin s, 1 ≤ prefixSum e j := by
    intro e he j
    have hmem : j ∈ Finset.univ.filter (fun i : Fin s => i ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    calc
      1 ≤ e j := (hE e he).1 j
      _ ≤ prefixSum e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hprefix_le : ∀ e ∈ E, ∀ j : Fin s, prefixSum e j ≤ k := by
    intro e he j
    calc
      prefixSum e j ≤ ∑ i : Fin s, e i :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = k := (hE e he).2
  have hprefix_strictMono : ∀ e ∈ E, StrictMono (prefixSum e) := by
    intro e he i j hij
    have hsub : Finset.univ.filter (fun t : Fin s => t ≤ i) ⊂
        Finset.univ.filter (fun t : Fin s => t ≤ j) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hij
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact le_trans ht hij.le
    have hlt : prefixSum e i < prefixSum e j := by
      have h1 := Finset.sum_sdiff hsub.subset (f := e)
      have hjmem : j ∈ (Finset.univ.filter (fun t : Fin s => t ≤ j)) \
          (Finset.univ.filter (fun t : Fin s => t ≤ i)) := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact ⟨le_rfl, hij⟩
      have hpos : 0 < ∑ t ∈ (Finset.univ.filter (fun t : Fin s => t ≤ j)) \
          (Finset.univ.filter (fun t : Fin s => t ≤ i)), e t :=
        lt_of_lt_of_le (by have := (hE e he).1 j; omega)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjmem)
      dsimp [prefixSum]
      omega
    exact hlt
  -- Map `e` to the finset `{ (prefixSum e j) - 1 | j : Fin s } ⊆ Fin k`.
  let toSet (e : Fin s → ℕ) : Finset (Fin k) :=
    if h : (∀ j : Fin s, 1 ≤ e j) ∧ (∑ j : Fin s, e j) = k then
      Finset.univ.image (fun j : Fin s =>
        ⟨prefixSum e j - 1, by
          have hp : 1 ≤ prefixSum e j := by
            have hmem : j ∈ Finset.univ.filter (fun i : Fin s => i ≤ j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
            exact le_trans (h.1 j) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
          have hle : prefixSum e j ≤ k := by
            calc
              prefixSum e j ≤ ∑ i : Fin s, e i :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              _ = k := h.2
          omega⟩)
    else ∅
  have hinj : Set.InjOn toSet (E : Set (Fin s → ℕ)) := by
    intro e₁ he₁ e₂ he₂ hEq
    have h1 := hE e₁ he₁
    have h2 := hE e₂ he₂
    -- First show `prefixSum e₁ = prefixSum e₂` by comparing sorted lists / cardinalities of `<` sets.
    have hset_eq : ∀ j : Fin s, prefixSum e₁ j = prefixSum e₂ j := by
      -- Two strictly monotone functions `f₁, f₂ : Fin s → ℕ` with identical range are equal.
      have hrange : Finset.univ.image (prefixSum e₁) = Finset.univ.image (prefixSum e₂) := by
        have hEq' : (toSet e₁).image (fun x : Fin k => x.1 + 1) =
            (toSet e₂).image (fun x : Fin k => x.1 + 1) := congrArg _ hEq
        have himg : ∀ e, (he : e ∈ E) →
            (toSet e).image (fun x : Fin k => x.1 + 1) = Finset.univ.image (prefixSum e) := by
          intro e he
          dsimp [toSet]
          rw [dite_eq_left (hE e he), Finset.image_image]
          refine Finset.image_congr ?_
          intro j _
          have hp := hprefix_pos e he j
          dsimp
          omega
        rw [himg e₁ he₁, himg e₂ he₂] at hEq'
        exact hEq'
      -- Now prove `prefixSum e₁ j = prefixSum e₂ j` for all `j` using strong induction on `j.1`.
      have hgen : ∀ n : ℕ, ∀ (j : Fin s), j.1 = n → prefixSum e₁ j = prefixSum e₂ j := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro j hj
          have hmem1 : prefixSum e₁ j ∈ Finset.univ.image (prefixSum e₂) := by
            rw [← hrange]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hmem1
          have hmem2 : prefixSum e₂ j ∈ Finset.univ.image (prefixSum e₁) := by
            rw [hrange]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hmem2
          -- If `j₂ < j`, then by IH `prefixSum e₁ j₂ = prefixSum e₂ j₂ = prefixSum e₁ j`,
          -- contradicting strict monotonicity of `prefixSum e₁`!
          have hge2 : j ≤ j₂ := by
            by_contra hlt
            push Not at hlt
            have heq := ih j₂.1 (by omega) j₂ rfl
            have hlt1 := hprefix_strictMono e₁ he₁ hlt
            omega
          have hge1 : j ≤ j₁ := by
            by_contra hlt
            push Not at hlt
            have heq := ih j₁.1 (by omega) j₁ rfl
            have hlt2 := hprefix_strictMono e₂ he₂ hlt
            omega
          have hle1 : prefixSum e₂ j ≤ prefixSum e₂ j₂ :=
            (hprefix_strictMono e₂ he₂).monotone hge2
          have hle2 : prefixSum e₁ j ≤ prefixSum e₁ j₁ :=
            (hprefix_strictMono e₁ he₁).monotone hge1
          omega
      intro j
      exact hgen j.1 j rfl
    -- Deduce `e₁ = e₂` from `prefixSum e₁ = prefixSum e₂`.
    funext j
    have hsplit : ∀ (e : Fin s → ℕ),
        prefixSum e j = e j + ∑ i ∈ Finset.univ.filter (fun i : Fin s => i < j), e i := by
      intro e
      dsimp [prefixSum]
      have hunion : Finset.univ.filter (fun i : Fin s => i ≤ j) =
          insert j (Finset.univ.filter (fun i : Fin s => i < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      have hnotmem : j ∉ Finset.univ.filter (fun i : Fin s => i < j) := by simp
      rw [hunion, Finset.sum_insert hnotmem]
    by_cases hj0 : j.1 = 0
    · have hlt_empty : Finset.univ.filter (fun i : Fin s => i < j) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hlt
        exact Nat.not_lt_zero i.1 (hj0 ▸ hlt)
      have h1' := hsplit e₁
      have h2' := hsplit e₂
      rw [hlt_empty, Finset.sum_empty, add_zero] at h1' h2'
      linarith [hset_eq j]
    · let jprev : Fin s := ⟨j.1 - 1, by omega⟩
      have hlt_eq : Finset.univ.filter (fun i : Fin s => i < j) =
          Finset.univ.filter (fun i : Fin s => i ≤ jprev) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, jprev]
        omega
      have h1' := hsplit e₁
      have h2' := hsplit e₂
      rw [hlt_eq] at h1' h2'
      have hcur := hset_eq j
      have hpr := hset_eq jprev
      dsimp [prefixSum] at hpr
      omega
  calc
    E.card = (E.image toSet).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_le_univ _
    _ = 2 ^ k := by simp

/-- Averaging over prime colorings `U → Fin s`: retains at least `s! / s^s` of `A_s`. -/
private lemma exists_rainbow_int_subfamily {s : ℕ} (hs : 0 < s)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a.primeFactors.card = s) :
    ∃ (c : ℕ → Fin s) (G : Finset ℕ), G ⊆ A ∧
      (∀ a ∈ G, Function.Bijective (fun p : a.primeFactors => c p)) ∧
      A.card * s.factorial ≤ G.card * s ^ s := by
  classical
  let U : Finset ℕ := A.biUnion Nat.primeFactors
  let extC (f : U → Fin s) (x : ℕ) : Fin s :=
    if h : x ∈ U then f ⟨x, h⟩ else ⟨0, hs⟩
  let Good (f : U → Fin s) (a : ℕ) : Prop :=
    Function.Bijective (fun p : a.primeFactors => extC f p)
  have hcard_good : ∀ a ∈ A,
      s.factorial * s ^ U.card ≤
        (Finset.univ.filter (fun f : U → Fin s => Good f a)).card * s ^ s := by
    intro a ha
    have hAU : a.primeFactors ⊆ U := Finset.subset_biUnion_of_mem Nat.primeFactors ha
    have hcarda : a.primeFactors.card = s := hA a ha
    let join : (a.primeFactors ≃ Fin s) × ((U \ a.primeFactors : Finset ℕ) → Fin s) →
        (U → Fin s) :=
      fun p u => if h : u.val ∈ a.primeFactors then p.1 ⟨u, h⟩
        else p.2 ⟨u, Finset.mem_sdiff.mpr ⟨u.property, h⟩⟩
    have hjoin (p) : Good (join p) a := by
      change Function.Bijective (fun x : a.primeFactors => extC (join p) x)
      convert p.1.bijective using 1
      funext x
      dsimp only [extC, join]
      rw [dite_eq_left (hAU x.property), dite_eq_left x.property]
    have hinj : Function.Injective join := by
      intro p q h
      apply Prod.ext
      · apply Equiv.ext
        intro x
        have he := congrFun h (⟨x, hAU x.property⟩ : U)
        dsimp only [join] at he
        rwa [dite_eq_left x.property, dite_eq_left x.property] at he
      · funext x
        obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp x.property
        have he := congrFun h (⟨x, hxU⟩ : U)
        dsimp only [join] at he
        rwa [dite_eq_right hxA, dite_eq_right hxA] at he
    have hcount := Fintype.card_le_of_injective
      (fun p => (⟨join p, hjoin p⟩ : {f // Good f a}))
      (fun _ _ h => hinj (congrArg Subtype.val h))
    have e : a.primeFactors ≃ Fin s := Fintype.equivFinOfCardEq (by simpa using hcarda)
    rw [Fintype.card_prod, Fintype.card_equiv e, Fintype.card_fun] at hcount
    simp only [Fintype.card_coe, hcarda, Fintype.card_fin] at hcount
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun f => Good f a)) (by simp)] at hcount
    have hsum : (U \ a.primeFactors).card + s = U.card :=
      hcarda ▸ Finset.card_sdiff_add_card_eq_card hAU
    calc
      s.factorial * s ^ U.card
          = (s.factorial * s ^ (U \ a.primeFactors).card) * s ^ s := by
            rw [← hsum, pow_add, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hcount
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨c, _, hc⟩ := (Finset.univ : Finset (U → Fin s)).exists_max_image
    (fun f => (A.filter (Good f)).card) Finset.univ_nonempty
  refine ⟨extC c, A.filter (Good c), Finset.filter_subset _ _, ?_, ?_⟩
  · exact fun _ ha => (Finset.mem_filter.mp ha).2
  · have hswap :
        ∑ a ∈ A, (Finset.univ.filter (fun f => Good f a)).card =
          ∑ f : U → Fin s, (A.filter (Good f)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have allColors : Fintype.card (U → Fin s) = s ^ U.card := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have htotal :
        A.card * (s.factorial * s ^ U.card) ≤
          (s ^ U.card * (A.filter (Good c)).card) * s ^ s := calc
      _ = ∑ _a ∈ A, s.factorial * s ^ U.card := by simp
      _ ≤ ∑ a ∈ A, (Finset.univ.filter (fun f => Good f a)).card * s ^ s :=
        Finset.sum_le_sum hcard_good
      _ = (∑ f : U → Fin s, (A.filter (Good f)).card) * s ^ s := by
        rw [← Finset.sum_mul, hswap]
      _ ≤ (∑ _f : U → Fin s, (A.filter (Good c)).card) * s ^ s :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum hc)
      _ = _ := by simp [allColors]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < s ^ U.card from Nat.pow_pos hs)
    simpa only [mul_left_comm, mul_assoc, mul_comm] using htotal

/-- Product of powers of disjoint prime sets are coprime. -/
private lemma coprime_prod_pow_of_disjoint {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (p₁ : ι₁ → ℕ) (p₂ : ι₂ → ℕ) (e₁ : ι₁ → ℕ) (e₂ : ι₂ → ℕ)
    (hp₁ : ∀ i ∈ s₁, (p₁ i).Prime) (hp₂ : ∀ j ∈ s₂, (p₂ j).Prime)
    (hdisj : ∀ i ∈ s₁, ∀ j ∈ s₂, p₁ i ≠ p₂ j) :
    Nat.Coprime (∏ i ∈ s₁, p₁ i ^ e₁ i) (∏ j ∈ s₂, p₂ j ^ e₂ j) := by
  refine Nat.Coprime.prod_left fun i hi => ?_
  refine Nat.Coprime.prod_right fun j hj => ?_
  exact ((Nat.coprime_primes (hp₁ i hi) (hp₂ j hj)).mpr (hdisj i hi j hj)).pow _ _

/-- Certified proof of `Erdos535.erdos_535.variants.sunflower_strong`. -/
theorem erdos_535_variants_sunflower_strong {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k := by
  classical
  obtain ⟨D, hD, hword⟩ := OAI.Combinatorics.Sunflower.fixedBase_words r hr
  refine ⟨(12 * D : ℝ), by positivity, ?_⟩
  intro k A hOmega hNoSub
  -- Handle `k = 0` directly: every `a ∈ A` has `1 ≤ a` and `Ω a = 0`, so `a = 1`.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub : A ⊆ {1} := by
      intro a ha
      obtain ⟨ha1, ha0⟩ := hOmega a ha
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
      have hpos : 0 < a.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) hpa
      have hmem : p ∈ a.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
      have hle : a.factorization p ≤ Ω a := by
        rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    have hcard : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  -- For `k ≥ 1`, every `a ∈ A` has `1 ≤ a.primeFactors.card ≤ k`.
  have hpf_bounds : ∀ a ∈ A, a.primeFactors.card ∈ Finset.Icc 1 k := by
    intro a ha
    obtain ⟨ha1, haΩ⟩ := hOmega a ha
    rw [Finset.mem_Icc]
    have hsum : ∑ p ∈ a.primeFactors, a.factorization p = k := by
      rw [← haΩ, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    have hge1 : ∀ p ∈ a.primeFactors, 1 ≤ a.factorization p := by
      intro p hp
      have hmem : p ∈ a.factorization.support := by rwa [Nat.support_factorization]
      have hne : a.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    have hle : a.primeFactors.card ≤ k := by
      calc
        a.primeFactors.card = ∑ _p ∈ a.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ a.primeFactors, a.factorization p := Finset.sum_le_sum hge1
        _ = k := hsum
    have hpos : 1 ≤ a.primeFactors.card := by
      by_contra h0
      have hemp : a.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hsum
      omega
    exact ⟨hpos, hle⟩
  -- Bound each fiber `A_s = { a ∈ A | a.primeFactors.card = s }` by `(6 * D) ^ k`.
  have hfiber_bound : ∀ s ∈ Finset.Icc 1 k,
      (A.filter (fun a => a.primeFactors.card = s)).card ≤ (6 * D) ^ k := by
    intro s hsIcc
    obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hsIcc
    set As := A.filter (fun a => a.primeFactors.card = s)
    have hAs_card : ∀ a ∈ As, a.primeFactors.card = s := fun a ha => (Finset.mem_filter.mp ha).2
    obtain ⟨c, G, hGsub, hGbij, hGcount⟩ := exists_rainbow_int_subfamily hs1 As hAs_card
    have hGA : G ⊆ A := hGsub.trans (Finset.filter_subset _ _)
    -- For each `a ∈ G`, `c` restricts to a bijection `a.primeFactors ≃ Fin s`.
    let equivOf (a : ℕ) (ha : a ∈ G) : a.primeFactors ≃ Fin s :=
      Equiv.ofBijective (fun p : a.primeFactors => c p) (hGbij a ha)
    let primeAt (a : ℕ) (j : Fin s) : ℕ :=
      if ha : a ∈ G then ((equivOf a ha).symm j).val else 1
    let expAt (a : ℕ) (j : Fin s) : ℕ := a.factorization (primeAt a j)
    have hprimeAt_mem : ∀ a (ha : a ∈ G) (j : Fin s), primeAt a j ∈ a.primeFactors := by
      intro a ha j
      dsimp [primeAt]
      rw [dite_eq_left ha]
      exact ((equivOf a ha).symm j).property
    have hprimeAt_color : ∀ a (ha : a ∈ G) (j : Fin s), c (primeAt a j) = j := by
      intro a ha j
      dsimp [primeAt]
      rw [dite_eq_left ha]
      exact (equivOf a ha).apply_symm_apply j
    have hprimeAt_prod : ∀ a (ha : a ∈ G),
        (∏ j : Fin s, (primeAt a j) ^ (expAt a j)) = a := by
      intro a ha
      have ha_ne0 : a ≠ 0 := by have := (hOmega a (hGA ha)).1; omega
      have hfac := Nat.prod_factorization_pow_eq_self ha_ne0
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [← hfac]
      refine Finset.prod_bij (fun j _ => primeAt a j) ?_ ?_ ?_ ?_
      · intro j _; exact hprimeAt_mem a ha j
      · intro j₁ _ j₂ _ hEq
        have := congrArg c hEq
        rwa [hprimeAt_color a ha j₁, hprimeAt_color a ha j₂] at this
      · intro p hp
        refine ⟨equivOf a ha ⟨p, hp⟩, Finset.mem_univ _, ?_⟩
        dsimp [primeAt]
        rw [dite_eq_left ha]
        simp
      · intro j _; rfl
    -- Bound the image of `expAt` on `G` by `2 ^ k`.
    let E : Finset (Fin s → ℕ) := G.image expAt
    have hE_card : E.card ≤ 2 ^ k := by
      refine card_compositions_le_two_pow k s E ?_
      intro e he
      obtain ⟨a, haG, rfl⟩ := Finset.mem_image.mp he
      constructor
      · intro j
        have hp : primeAt a j ∈ a.primeFactors := hprimeAt_mem a haG j
        have hmem : primeAt a j ∈ a.factorization.support := by
          rwa [Nat.support_factorization]
        have hne : a.factorization (primeAt a j) ≠ 0 := Finsupp.mem_support_iff.mp hmem
        dsimp [expAt]
        omega
      · have haΩ : Ω a = k := (hOmega a (hGA haG)).2
        rw [← haΩ, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
        refine Finset.sum_bij (fun j _ => primeAt a j) ?_ ?_ ?_ ?_
        · intro j _; exact hprimeAt_mem a haG j
        · intro j₁ _ j₂ _ hEq
          have := congrArg c hEq
          rwa [hprimeAt_color a haG j₁, hprimeAt_color a haG j₂] at this
        · intro p hp
          refine ⟨equivOf a haG ⟨p, hp⟩, Finset.mem_univ _, ?_⟩
          dsimp [primeAt]
          rw [dite_eq_left haG]
          simp
        · intro j _; rfl
    -- Bound each fixed-exponent slice `G_e = G.filter (fun a => expAt a = e)` by `D ^ k`.
    let U : Finset ℕ := G.biUnion Nat.primeFactors
    let decode (u : Fin U.card) : ℕ := (U.equivFin.symm u).val
    have hdecode_inj : Function.Injective decode :=
      Subtype.val_injective.comp U.equivFin.symm.injective
    have hslice_bound : ∀ e ∈ E, (G.filter (fun a => expAt a = e)).card ≤ D ^ k := by
      intro e _
      set Ge := G.filter (fun a => expAt a = e)
      -- Handle empty `Ge` cleanly before building `enc`.
      by_cases hGe_empty : Ge = ∅
      · rw [hGe_empty, Finset.card_empty]
        exact Nat.zero_le _
      obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGe_empty
      have ha₀G : a₀ ∈ G := (Finset.mem_filter.mp ha₀).1
      have hU_pos : 0 < U.card := by
        have hmem : primeAt a₀ ⟨0, hs1⟩ ∈ U :=
          Finset.mem_biUnion.mpr ⟨a₀, ha₀G, hprimeAt_mem a₀ ha₀G ⟨0, hs1⟩⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      let enc (a : ℕ) : Fin s → Fin U.card := fun j =>
        if ha : a ∈ G then
          U.equivFin ⟨primeAt a j, Finset.mem_biUnion.mpr ⟨a, ha, hprimeAt_mem a ha j⟩⟩
        else ⟨0, hU_pos⟩
      have hdec_enc : ∀ a ∈ G, ∀ j : Fin s, decode (enc a j) = primeAt a j := by
        intro a ha j
        simp [decode, enc, ha]
      have henc_inj : Set.InjOn enc (Ge : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ hEq
        have ha₁G : a₁ ∈ G := (Finset.mem_filter.mp ha₁).1
        have ha₂G : a₂ ∈ G := (Finset.mem_filter.mp ha₂).1
        have he₁ : expAt a₁ = e := (Finset.mem_filter.mp ha₁).2
        have he₂ : expAt a₂ = e := (Finset.mem_filter.mp ha₂).2
        rw [← hprimeAt_prod a₁ ha₁G, ← hprimeAt_prod a₂ ha₂G, he₁, he₂]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← hdec_enc a₁ ha₁G j, ← hdec_enc a₂ ha₂G j, hEq]
      let W : Finset (Fin s → Fin U.card) := Ge.image enc
      have hW_free : OAI.Combinatorics.Sunflower.WordFree r W := by
        intro w hw hadm
        by_contra hnc
        have hwi : Function.Injective w := hadm.injective_of_not_isConstant hnc
        have hlift : ∀ i : Fin r, ∃ a ∈ Ge, enc a = w i := by
          intro i
          exact Finset.mem_image.mp (hw i)
        choose a haGe haEnc using hlift
        have haG : ∀ i : Fin r, a i ∈ G := fun i => (Finset.mem_filter.mp (haGe i)).1
        have haExp : ∀ i : Fin r, expAt (a i) = e := fun i => (Finset.mem_filter.mp (haGe i)).2
        have ha_inj : Function.Injective a := by
          intro i j hij
          apply hwi
          rw [← haEnc i, ← haEnc j, hij]
        -- Build the `r`-subset `S = image a univ ⊆ A`.
        let S : Finset ℕ := Finset.univ.image a
        have hSA : S ⊆ A := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hGA (haG i)
        have hScard : S.card = r := by
          rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
        -- Split coordinates `Fin s` into constant (`Jconst`) vs injective (`Jvar`).
        let Jconst : Finset (Fin s) :=
          Finset.univ.filter (fun j => OAI.Combinatorics.Sunflower.IsConstant (fun i => w i j))
        let Jvar : Finset (Fin s) := Jconstᶜ
        have hprime_eq : ∀ i : Fin r, ∀ j : Fin s, primeAt (a i) j = decode (w i j) := by
          intro i j
          rw [← haEnc i, hdec_enc (a i) (haG i) j]
        have hprime_prime : ∀ i : Fin r, ∀ j : Fin s, (decode (w i j)).Prime := by
          intro i j
          rw [← hprime_eq i j]
          exact Nat.prime_of_mem_primeFactors (hprimeAt_mem (a i) (haG i) j)
        have hprime_color : ∀ i : Fin r, ∀ j : Fin s, c (decode (w i j)) = j := by
          intro i j
          rw [← hprime_eq i j]
          exact hprimeAt_color (a i) (haG i) j
        let i0 : Fin r := ⟨0, by omega⟩
        let d : ℕ := ∏ j ∈ Jconst, (decode (w i0 j)) ^ (e j)
        let b : Fin r → ℕ := fun i => ∏ j ∈ Jvar, (decode (w i j)) ^ (e j)
        have hd_pos : 0 < d := by
          refine Finset.prod_pos fun j _ => pow_pos (hprime_prime i0 j).pos _
        have ha_factor : ∀ i : Fin r, a i = d * b i := by
          intro i
          rw [← hprimeAt_prod (a i) (haG i), haExp i]
          have hpart : (∏ j : Fin s, (primeAt (a i) j) ^ (e j)) =
              (∏ j ∈ Jconst, (primeAt (a i) j) ^ (e j)) *
              (∏ j ∈ Jvar, (primeAt (a i) j) ^ (e j)) := by
            rw [← Finset.prod_mul_prod_compl Jconst]
          rw [hpart]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hconst : OAI.Combinatorics.Sunflower.IsConstant (fun t => w t j) :=
              (Finset.mem_filter.mp hj).2
            have hweq : w i j = w i0 j := hconst i i0
            rw [hprime_eq i j, hweq]
          · refine Finset.prod_congr rfl fun j _ => ?_
            rw [hprime_eq i j]
        have hcop_bd : ∀ i : Fin r, Nat.Coprime (b i) d := by
          intro i
          refine coprime_prod_pow_of_disjoint Jvar Jconst
            (fun j => decode (w i j)) (fun j => decode (w i0 j)) e e
            (fun j _ => hprime_prime i j) (fun j _ => hprime_prime i0 j) ?_
          intro j₁ hj₁ j₂ hj₂ hEq
          have hcEq := congrArg c hEq
          rw [hprime_color i j₁, hprime_color i0 j₂] at hcEq
          subst hcEq
          exact (Finset.mem_compl.mp hj₁) hj₂
        have hcop_bb : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → Nat.Coprime (b i₁) (b i₂) := by
          intro i₁ i₂ hne
          refine coprime_prod_pow_of_disjoint Jvar Jvar
            (fun j => decode (w i₁ j)) (fun j => decode (w i₂ j)) e e
            (fun j _ => hprime_prime i₁ j) (fun j _ => hprime_prime i₂ j) ?_
          intro j₁ hj₁ j₂ hj₂ hEq
          have hcEq := congrArg c hEq
          rw [hprime_color i₁ j₁, hprime_color i₂ j₂] at hcEq
          subst hcEq
          have hwEq : w i₁ j₁ = w i₂ j₁ := hdecode_inj hEq
          rcases hadm j₁ with hconst | hinj_j
          · exact (Finset.mem_compl.mp hj₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst⟩)
          · exact hne (hinj_j hwEq)
        -- Apply `hNoSub S hSA hScard` to obtain a contradiction!
        refine hNoSub S hSA hScard ⟨d, hd_pos, ?_, ?_⟩
        · intro x hx y hy hxy
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hy
          have hne : i₁ ≠ i₂ := fun h => hxy (congrArg a h)
          rw [ha_factor i₁, ha_factor i₂, Nat.gcd_mul_left,
            (hcop_bb i₁ i₂ hne).gcd_eq_one, mul_one]
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨b i, ha_factor i, (hcop_bd i).gcd_eq_one⟩
      have hW_card : W.card ≤ D ^ s := hword s U.card W hW_free
      have hGe_eq : Ge.card = W.card := (Finset.card_image_of_injOn henc_inj).symm
      calc
        Ge.card = W.card := hGe_eq
        _ ≤ D ^ s := hW_card
        _ ≤ D ^ k := Nat.pow_le_pow_right hD hsk
    -- Sum `Ge.card` over `e ∈ E` to bound `G.card ≤ (2 * D) ^ k`.
    have hG_le : G.card ≤ (2 * D) ^ k := by
      have hpart : G.card = ∑ e ∈ E, (G.filter (fun a => expAt a = e)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, E, Finset.mem_image]
          constructor
          · intro ha; exact ⟨expAt a, ⟨a, ha, rfl⟩, ha, rfl⟩
          · rintro ⟨_, _, ha, _⟩; exact ha
        · intro e₁ _ e₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      calc
        G.card = ∑ e ∈ E, (G.filter (fun a => expAt a = e)).card := hpart
        _ ≤ ∑ _e ∈ E, D ^ k := Finset.sum_le_sum hslice_bound
        _ = E.card * D ^ k := by simp
        _ ≤ 2 ^ k * D ^ k := Nat.mul_le_mul_right _ hE_card
        _ = (2 * D) ^ k := by rw [mul_pow]
    -- Combine with the rainbow averaging inequality and `s^s ≤ 3^s * s!`.
    apply Nat.le_of_mul_le_mul_right (c := s.factorial) _ (Nat.factorial_pos s)
    calc
      As.card * s.factorial ≤ G.card * s ^ s := hGcount
      _ ≤ (2 * D) ^ k * (3 ^ s * s.factorial) :=
        Nat.mul_le_mul hG_le (OAI.Combinatorics.Sunflower.pow_self_le_three_pow_mul_factorial s)
      _ ≤ (2 * D) ^ k * (3 ^ k * s.factorial) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hsk))
      _ = (6 * D) ^ k * s.factorial := by
        rw [← mul_assoc, ← mul_pow]
        ring
  -- Sum over `s ∈ Finset.Icc 1 k`.
  have hA_part : A.card = ∑ s ∈ Finset.Icc 1 k, (A.filter (fun a => a.primeFactors.card = s)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ha; exact ⟨a.primeFactors.card, hpf_bounds a ha, ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hA_nat : A.card ≤ (12 * D) ^ k := by
    have hk_le_two : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    calc
      A.card = ∑ s ∈ Finset.Icc 1 k, (A.filter (fun a => a.primeFactors.card = s)).card := hA_part
      _ ≤ ∑ _s ∈ Finset.Icc 1 k, (6 * D) ^ k := Finset.sum_le_sum hfiber_bound
      _ = (Finset.Icc 1 k).card * (6 * D) ^ k := by simp
      _ = k * (6 * D) ^ k := by simp
      _ ≤ 2 ^ k * (6 * D) ^ k := Nat.mul_le_mul_right _ hk_le_two
      _ = (12 * D) ^ k := by rw [← mul_pow]; ring
  exact_mod_cast hA_nat

end LeanHarvest.Erdos535SunflowerStrongBridge

#print axioms LeanHarvest.Erdos535SunflowerStrongBridge.erdos_535_variants_sunflower_strong
