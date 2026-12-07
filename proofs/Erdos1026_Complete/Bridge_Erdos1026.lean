import Mathlib

open Filter MeasureTheory

namespace Erdos1026

/--
The set of sums $\sum x_{i_r}$, where $x_{i_1},\ldots,x_{i_r}$ ranges over the monotonic
subsequences of the sequence $x_1,\ldots,x_n$.
-/
def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n), (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

/--
The set of constants $c$ such that, for all sequences of $n$ distinct positive real numbers
$x_1,\ldots,x_n$,
$$
\max\left(\sum x_{i_r}\right) > (c-o(1))\frac{1}{\sqrt{n}}\sum x_i
$$
(where the maximum is taken over all monotonic subsequences).
-/
def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
    (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x, (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

/-! ### Part 1: Hanani's monotone decomposition theorem (`erdos_1026.variants.hanani`) -/

private lemma partition_of_two_mul_card_le {n : ℕ} (x : Fin n → ℝ) :
    ∀ (m : ℕ) (S : Finset (Fin n)), 2 * S.card ≤ m * (m + 1) →
      ∃ (k : ℕ) (I : Fin k → Finset (Fin n)), k ≤ m ∧
        (∀ j, MonotoneOn x ↑(I j) ∨ AntitoneOn x ↑(I j)) ∧
        (Pairwise fun j l => Disjoint (I j) (I l)) ∧
        (Finset.univ : Finset (Fin k)).biUnion I = S := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hS
    have hcard : S.card = 0 := by omega
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨0, Fin.elim0, le_rfl, fun j => j.elim0, fun j => j.elim0, ?_⟩
    simp [hSe]
  | succ m ih =>
    intro S hS
    by_cases hbig : ∃ T : Finset (Fin n), T ⊆ S ∧ MonotoneOn x ↑T ∧ m + 1 ≤ T.card
    · rcases hbig with ⟨T, hTS, hTmono, hTcard⟩
      have hrem : 2 * (S \ T).card ≤ m * (m + 1) := by
        have hsdiff : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hTS
        have hTle : T.card ≤ S.card := Finset.card_le_card hTS
        have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        omega
      rcases ih (S \ T) hrem with ⟨k, I, hkm, hImono, hIdisj, hIunion⟩
      refine ⟨k + 1, Fin.cons T I, Nat.succ_le_succ hkm, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases (Or.inl hTmono) hImono j
      · intro j₁ j₂
        refine Fin.cases ?_ (fun j₁' => ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' => ?_) j₂ <;> intro hne
        · exact absurd rfl hne
        · simp only [Fin.cons_zero, Fin.cons_succ]
          have hsub : I j₂' ⊆ S \ T := by
            rw [← hIunion]
            exact Finset.subset_biUnion_of_mem I (Finset.mem_univ j₂')
          exact Finset.disjoint_left.mpr fun a haT haI => (Finset.mem_sdiff.mp (hsub haI)).2 haT
        · simp only [Fin.cons_zero, Fin.cons_succ]
          have hsub : I j₁' ⊆ S \ T := by
            rw [← hIunion]
            exact Finset.subset_biUnion_of_mem I (Finset.mem_univ j₁')
          exact Finset.disjoint_left.mpr fun a haI haT => (Finset.mem_sdiff.mp (hsub haI)).2 haT
        · simp only [Fin.cons_succ]
          exact hIdisj (fun h => hne (congrArg Fin.succ h))
      · ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.cases (fun h => hTS h) (fun j' h => ?_) j hj
          have : a ∈ S \ T := by
            rw [← hIunion]
            exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', h⟩
          exact (Finset.mem_sdiff.mp this).1
        · intro haS
          by_cases haT : a ∈ T
          · exact ⟨0, haT⟩
          · have haSD : a ∈ S \ T := Finset.mem_sdiff.mpr ⟨haS, haT⟩
            rw [← hIunion] at haSD
            rcases Finset.mem_biUnion.mp haSD with ⟨j', _, hj'⟩
            exact ⟨j'.succ, hj'⟩
    · push Not at hbig
      -- Every monotone subset of S has cardinality ≤ m.
      -- Partition S into m antitone subsets using length of longest increasing chain ending at i.
      let C : Fin n → Finset (Finset (Fin n)) := fun i =>
        S.powerset.filter (fun T => i ∈ T ∧ (∀ j ∈ T, j ≤ i) ∧ MonotoneOn x ↑T)
      let f : Fin n → ℕ := fun i => (C i).sup Finset.card
      have hsingle : ∀ i ∈ S, ({i} : Finset (Fin n)) ∈ C i := by
        intro i hi
        simp only [C, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton, forall_eq, le_refl, true_and]
        refine ⟨hi, ?_⟩
        intro a ha b hb _
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb]
      have hf_pos : ∀ i ∈ S, 1 ≤ f i := by
        intro i hi
        have hle : ({i} : Finset (Fin n)).card ≤ f i := Finset.le_sup (f := Finset.card) (hsingle i hi)
        rwa [Finset.card_singleton] at hle
      have hf_le : ∀ i ∈ S, f i ≤ m := by
        intro i _
        refine Finset.sup_le fun T hT => ?_
        have hT' := Finset.mem_filter.mp hT
        have hsub : T ⊆ S := Finset.mem_powerset.mp hT'.1
        have hmono : MonotoneOn x ↑T := hT'.2.2.2
        have hlt := hbig T hsub hmono
        omega
      let I : Fin m → Finset (Fin n) := fun c => S.filter (fun i => f i = c.1 + 1)
      refine ⟨m, I, Nat.le_succ m, ?_, ?_, ?_⟩
      · intro c
        right
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · by_contra hnot
          push Not at hnot
          have hCne : (C a).Nonempty := ⟨{a}, hsingle a ha'.1⟩
          obtain ⟨T, hTC, hTcard⟩ := Finset.exists_mem_eq_sup (C a) hCne Finset.card
          have hT' := Finset.mem_filter.mp hTC
          have hTsub : T ⊆ S := Finset.mem_powerset.mp hT'.1
          have haT : a ∈ T := hT'.2.1
          have hTle : ∀ j ∈ T, j ≤ a := hT'.2.2.1
          have hTmono : MonotoneOn x ↑T := hT'.2.2.2
          have hb_not : b ∉ T := fun hbT => not_lt_of_ge (hTle b hbT) hlt
          have hins : insert b T ∈ C b := by
            simp only [C, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.insert_subset_iff.mpr ⟨hb'.1, hTsub⟩, Finset.mem_insert_self b T, ?_, ?_⟩
            · intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hjT
              · exact le_rfl
              · exact le_trans (hTle j hjT) (le_of_lt hlt)
            · intro u hu v hv huv
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huT <;>
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvT
              · exact le_rfl
              · exact absurd (lt_of_le_of_lt huv (lt_of_le_of_lt (hTle v hvT) hlt)) (lt_irrefl u)
              · have hux : x u ≤ x a := hTmono huT haT (hTle u huT)
                exact le_trans hux (le_of_lt hnot)
              · exact hTmono huT hvT huv
          have hfb : (insert b T).card ≤ f b := Finset.le_sup (f := Finset.card) hins
          rw [Finset.card_insert_of_notMem hb_not] at hfb
          have hfa : f a = T.card := hTcard
          omega
      · intro c₁ c₂ hne
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        have h1 := (Finset.mem_filter.mp ha₁).2
        have h2 := (Finset.mem_filter.mp ha₂).2
        apply hne
        ext
        omega
      · ext a
        simp only [I, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, haS, _⟩
          exact haS
        · intro haS
          have h1 := hf_pos a haS
          have h2 := hf_le a haS
          exact ⟨⟨f a - 1, by omega⟩, haS, by dsimp; omega⟩

theorem erdos_1026.variants.hanani (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
      ∃ (m : ℕ) (I : Fin m → Finset (Fin n)),
        (∀ j, MonotoneOn x ↑(I j) ∨ AntitoneOn x ↑(I j)) ∧
        (Pairwise fun j k => Disjoint (I j) (I k)) ∧
        (Finset.univ : Finset (Fin m)).biUnion I = Finset.univ ∧
        (m : ℝ) ≤ (Real.sqrt 2 + ε) * Real.sqrt (n : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((1 / ε) ^ 2) + 1)] with n hn x hx
  let m₀ : ℕ := Nat.ceil (Real.sqrt (2 * (n : ℝ)))
  have h2n : 2 * n ≤ m₀ * (m₀ + 1) := by
    have hsq : Real.sqrt (2 * (n : ℝ)) ≤ (m₀ : ℝ) := Nat.le_ceil _
    have hsq2 : 2 * (n : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      calc 2 * (n : ℝ) = Real.sqrt (2 * (n : ℝ)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ ≤ (m₀ : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    have hcast : (2 * n : ℝ) ≤ (m₀ * (m₀ + 1) : ℝ) := by
      nlinarith
    exact_mod_cast hcast
  have hcard : 2 * (Finset.univ : Finset (Fin n)).card ≤ m₀ * (m₀ + 1) := by
    simpa [Finset.card_univ] using h2n
  rcases partition_of_two_mul_card_le x m₀ Finset.univ hcard with
    ⟨k, I, hkm₀, hmono, hdisj, hunion⟩
  refine ⟨k, I, hmono, hdisj, hunion, ?_⟩
  have hk_le : (k : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr hkm₀
  have hm₀_lt : (m₀ : ℝ) < Real.sqrt (2 * (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hsqrt_mul : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  have h1_le : (1 : ℝ) ≤ ε * Real.sqrt (n : ℝ) := by
    have hn_ge : (1 / ε) ^ 2 ≤ (n : ℝ) := by
      have h1 : (Nat.ceil ((1 / ε) ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hn)
      exact le_trans (Nat.le_ceil _) h1
    have hsq : 1 / ε ≤ Real.sqrt (n : ℝ) := by
      calc 1 / ε = Real.sqrt ((1 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_ge
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hε)
    rwa [mul_one_div_cancel (ne_of_gt hε)] at this
  linarith

/-! ### Part 2: Upper bound (`erdos_1026.variants.upper_bound`) -/

theorem erdos_1026.variants.upper_bound : 1 ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (c - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc ε hε)
  let k : ℕ := max N 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hk2_ge : N ≤ k ^ 2 := by
    have h1 : N ≤ k := le_max_left N 1
    have h2 : k ≤ k * k := Nat.le_mul_of_pos_right k hk_pos
    simpa [sq] using le_trans h1 h2
  let η : ℝ := (c - 1) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hk2_pos : (0 : ℝ) < (k ^ 2 : ℕ) := by positivity
  let δ : ℝ := η / (k ^ 2 : ℕ)
  have hδ : 0 < δ := div_pos hη hk2_pos
  let f : Fin (k ^ 2) → ℕ := fun i => (i.1 / k) * k + (k - 1 - i.1 % k)
  let x : Fin (k ^ 2) → ℝ := fun i => 1 + δ * (f i : ℝ)
  have hf_lt : ∀ i : Fin (k ^ 2), f i < k ^ 2 := by
    intro i
    have hdiv : i.1 / k < k := by
      have hi : i.1 < k * k := by simpa [sq] using i.2
      exact Nat.div_lt_of_lt_mul hi
    have hrem : k - 1 - i.1 % k < k := by omega
    have : (i.1 / k) * k + (k - 1 - i.1 % k) < (i.1 / k + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (i.1 / k + 1) * k ≤ k * k := Nat.mul_le_mul_right k hdiv
    simpa [f, sq] using lt_of_lt_of_le this hle
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hf_eq : f i = f j := by
      have h1 : δ * (f i : ℝ) = δ * (f j : ℝ) := by linarith
      have h2 : (f i : ℝ) = (f j : ℝ) := mul_left_cancel₀ (ne_of_gt hδ) h1
      exact_mod_cast h2
    have hrem_i : k - 1 - i.1 % k < k := by omega
    have hrem_j : k - 1 - j.1 % k < k := by omega
    have hdiv_eq : i.1 / k = j.1 / k := by
      have h1 := congrArg (· / k) hf_eq
      dsimp [f] at h1
      rw [Nat.mul_comm (i.1 / k) k, Nat.mul_comm (j.1 / k) k,
        Nat.mul_add_div hk_pos, Nat.mul_add_div hk_pos,
        Nat.div_eq_of_lt hrem_i, Nat.div_eq_of_lt hrem_j] at h1
      omega
    have hmod_eq : i.1 % k = j.1 % k := by
      have h1 := congrArg (· % k) hf_eq
      dsimp [f] at h1
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hrem_i, Nat.mod_eq_of_lt hrem_j] at h1
      have hi_mod : i.1 % k < k := Nat.mod_lt _ hk_pos
      have hj_mod : j.1 % k < k := Nat.mod_lt _ hk_pos
      omega
    ext
    have hi_eq := Nat.div_add_mod i.1 k
    have hj_eq := Nat.div_add_mod j.1 k
    nlinarith
  have hx_pos : ∀ i, 0 < x i := by
    intro i
    dsimp [x]
    have : (0 : ℝ) ≤ δ * (f i : ℝ) := by positivity
    linarith
  obtain ⟨S, ⟨I, hImono, rfl⟩, hS⟩ := hN (k ^ 2) hk2_ge x hx_inj hx_pos
  have hIcard : I.card ≤ k := by
    rcases hImono with hinc | hdec
    · -- In an increasing subsequence, i ↦ i.1 / k is injective into Finset.range k.
      have hmaps : Set.MapsTo (fun i : Fin (k ^ 2) => i.1 / k) (I : Set (Fin (k ^ 2)))
          (Finset.range k : Set ℕ) := by
        intro i _
        simp only [Finset.mem_coe, Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by simpa [sq] using i.2)
      have hinjOn : Set.InjOn (fun i : Fin (k ^ 2) => i.1 / k) (I : Set (Fin (k ^ 2))) := by
        intro i hi j hj hdiv
        dsimp only at hdiv
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this hj hi hdiv.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
        have hmod_lt : i.1 % k < j.1 % k := by
          have hi_eq := Nat.div_add_mod i.1 k
          have hj_eq := Nat.div_add_mod j.1 k
          have hlt' : i.1 < j.1 := hlt
          rw [hdiv] at hi_eq
          omega
        have hi_mod : i.1 % k < k := Nat.mod_lt _ hk_pos
        have hj_mod : j.1 % k < k := Nat.mod_lt _ hk_pos
        have hf_gt : f j < f i := by
          dsimp [f]; rw [hdiv]; omega
        have hx_gt : x j < x i := by
          dsimp [x]
          have : (f j : ℝ) < (f i : ℝ) := Nat.cast_lt.mpr hf_gt
          nlinarith
        exact not_lt_of_ge (hinc hi hj (le_of_lt hlt)) hx_gt
      have hle := Finset.card_le_card_of_injOn (fun i : Fin (k ^ 2) => i.1 / k) hmaps hinjOn
      simpa [Finset.card_range] using hle
    · -- In a decreasing subsequence, i ↦ i.1 % k is injective into Finset.range k.
      have hmaps : Set.MapsTo (fun i : Fin (k ^ 2) => i.1 % k) (I : Set (Fin (k ^ 2)))
          (Finset.range k : Set ℕ) := by
        intro i _
        simp only [Finset.mem_coe, Finset.mem_range]
        exact Nat.mod_lt _ hk_pos
      have hinjOn : Set.InjOn (fun i : Fin (k ^ 2) => i.1 % k) (I : Set (Fin (k ^ 2))) := by
        intro i hi j hj hmod
        dsimp only at hmod
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this hj hi hmod.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
        have hdiv_lt : i.1 / k < j.1 / k := by
          have hi_eq := Nat.div_add_mod i.1 k
          have hj_eq := Nat.div_add_mod j.1 k
          have hlt' : i.1 < j.1 := hlt
          nlinarith
        have hf_lt_ij : f i < f j := by
          dsimp [f]
          have h1 : k - 1 - i.1 % k < k := by omega
          have h2 : (i.1 / k + 1) * k ≤ (j.1 / k) * k := Nat.mul_le_mul_right k hdiv_lt
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        have hx_lt_ij : x i < x j := by
          dsimp [x]
          have : (f i : ℝ) < (f j : ℝ) := Nat.cast_lt.mpr hf_lt_ij
          nlinarith
        exact not_lt_of_ge (hdec hi hj (le_of_lt hlt)) hx_lt_ij
      have hle := Finset.card_le_card_of_injOn (fun i : Fin (k ^ 2) => i.1 % k) hmaps hinjOn
      simpa [Finset.card_range] using hle
  have hsum_I : ∑ i ∈ I, x i ≤ (k : ℝ) * (1 + η) := by
    have hle1 : ∑ i ∈ I, x i ≤ ∑ _i ∈ I, (1 + η) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [x, δ]
      have hfi : (f i : ℝ) ≤ (k ^ 2 : ℕ) := by exact_mod_cast le_of_lt (hf_lt i)
      have : η / (k ^ 2 : ℕ) * (f i : ℝ) ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk2_pos]
        nlinarith
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hle1
    have hIc : (I.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hIcard
    nlinarith
  have hsum_all : ((k : ℝ) ^ 2) ≤ ∑ i : Fin (k ^ 2), x i := by
    have hle1 : ∑ _i : Fin (k ^ 2), (1 : ℝ) ≤ ∑ i : Fin (k ^ 2), x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [x]
      have : (0 : ℝ) ≤ δ * (f i : ℝ) := by positivity
      linarith
    simpa [Finset.card_univ] using hle1
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [hsqrt] at hS
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hce_nonneg : 0 ≤ c - ε := by dsimp [ε]; linarith
  have hlower : (c - ε) * (k : ℝ) ≤ (c - ε) / (k : ℝ) * ∑ i : Fin (k ^ 2), x i := by
    have hmul : (c - ε) / (k : ℝ) * (k : ℝ) ^ 2 ≤ (c - ε) / (k : ℝ) * ∑ i : Fin (k ^ 2), x i :=
      mul_le_mul_of_nonneg_left hsum_all (div_nonneg hce_nonneg (le_of_lt hk_real_pos))
    have hsimp : (c - ε) / (k : ℝ) * (k : ℝ) ^ 2 = (c - ε) * (k : ℝ) := by
      field_simp
    linarith
  have hcomb : (c - ε) * (k : ℝ) ≤ (k : ℝ) * (1 + η) := le_trans hlower (le_trans hS hsum_I)
  have hfinal : c - ε ≤ 1 + η := by nlinarith
  dsimp [ε, η] at hfinal
  linarith

/-! ### Part 3: Weighted Erdős–Szekeres via disjoint squares (`erdos_1026`) -/

private lemma weighted_erdos_szekeres_exact {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hx' : ∀ i, 0 < x i) :
    ∃ S ∈ monotonicSubsequenceSums x, (1 / Real.sqrt (n : ℝ)) * (∑ i, x i) ≤ S := by
  classical
  let IncSets : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.powerset.filter (fun T => i ∈ T ∧ (∀ j ∈ T, j ≤ i) ∧ MonotoneOn x ↑T)
  let DecSets : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.powerset.filter (fun T => i ∈ T ∧ (∀ j ∈ T, j ≤ i) ∧ AntitoneOn x ↑T)
  have hIncSingle : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ IncSets i := by
    intro i
    simp only [IncSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton, forall_eq, le_refl]
    intro a ha b hb _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  have hDecSingle : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ DecSets i := by
    intro i
    simp only [DecSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton, forall_eq, le_refl]
    intro a ha b hb _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  have hIncNe : ∀ i : Fin n, ((IncSets i).image (fun T => ∑ t ∈ T, x t)).Nonempty :=
    fun i => ⟨x i, Finset.mem_image.mpr ⟨{i}, hIncSingle i, Finset.sum_singleton _ _⟩⟩
  have hDecNe : ∀ i : Fin n, ((DecSets i).image (fun T => ∑ t ∈ T, x t)).Nonempty :=
    fun i => ⟨x i, Finset.mem_image.mpr ⟨{i}, hDecSingle i, Finset.sum_singleton _ _⟩⟩
  let A : Fin n → ℝ := fun i => ((IncSets i).image (fun T => ∑ t ∈ T, x t)).max' (hIncNe i)
  let B : Fin n → ℝ := fun i => ((DecSets i).image (fun T => ∑ t ∈ T, x t)).max' (hDecNe i)
  have hx_le_A : ∀ i : Fin n, x i ≤ A i := by
    intro i
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨{i}, hIncSingle i, Finset.sum_singleton _ _⟩)
  have hx_le_B : ∀ i : Fin n, x i ≤ B i := by
    intro i
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨{i}, hDecSingle i, Finset.sum_singleton _ _⟩)
  have hA_mem : ∀ i : Fin n, A i ∈ monotonicSubsequenceSums x := by
    intro i
    have hmem := Finset.max'_mem _ (hIncNe i)
    rcases Finset.mem_image.mp hmem with ⟨T, hT, hsum⟩
    have hT' := Finset.mem_filter.mp hT
    exact ⟨T, Or.inl hT'.2.2.2, hsum⟩
  have hB_mem : ∀ i : Fin n, B i ∈ monotonicSubsequenceSums x := by
    intro i
    have hmem := Finset.max'_mem _ (hDecNe i)
    rcases Finset.mem_image.mp hmem with ⟨T, hT, hsum⟩
    have hT' := Finset.mem_filter.mp hT
    exact ⟨T, Or.inr hT'.2.2.2, hsum⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M_inc : ℝ := (Finset.univ.image A).max' (Finset.univ_nonempty.image A)
  let M_dec : ℝ := (Finset.univ.image B).max' (Finset.univ_nonempty.image B)
  have hA_le_M : ∀ i : Fin n, A i ≤ M_inc :=
    fun i => Finset.le_max' _ _ (Finset.mem_image_of_mem A (Finset.mem_univ i))
  have hB_le_M : ∀ i : Fin n, B i ≤ M_dec :=
    fun i => Finset.le_max' _ _ (Finset.mem_image_of_mem B (Finset.mem_univ i))
  have hM_inc_mem : M_inc ∈ monotonicSubsequenceSums x := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image A)) with ⟨i, _, hi⟩
    dsimp only [M_inc]
    rw [← hi]
    exact hA_mem i
  have hM_dec_mem : M_dec ∈ monotonicSubsequenceSums x := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image B)) with ⟨i, _, hi⟩
    dsimp only [M_dec]
    rw [← hi]
    exact hB_mem i
  have hM_inc_nonneg : 0 ≤ M_inc := by
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    linarith [hx' i, hx_le_A i, hA_le_M i]
  have hM_dec_nonneg : 0 ≤ M_dec := by
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    linarith [hx' i, hx_le_B i, hB_le_M i]
  -- Define disjoint open-closed squares R i = (A i - x i, A i] × (B i - x i, B i]
  let R : Fin n → Set (ℝ × ℝ) :=
    fun i => Set.Ioc (A i - x i) (A i) ×ˢ Set.Ioc (B i - x i) (B i)
  have hR_meas : ∀ i : Fin n, MeasurableSet (R i) :=
    fun i => measurableSet_Ioc.prod measurableSet_Ioc
  have hR_sub : ∀ i : Fin n, R i ⊆ Set.Ioc 0 M_inc ×ˢ Set.Ioc 0 M_dec := by
    intro i ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨by linarith [hx_le_A i], le_trans hu2 (hA_le_M i)⟩,
           ⟨by linarith [hx_le_B i], le_trans hv2 (hB_le_M i)⟩⟩
  have hR_disj : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hne
    wlog hlt : i < j generalizing i j
    · exact (this (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))).symm
    have hx_ne : x i ≠ x j := fun h => hne (hx h)
    rcases lt_or_gt_of_ne hx_ne with hxlt | hxgt
    · -- x i < x j ⇒ A i ≤ A j - x j
      rcases Finset.mem_image.mp (Finset.max'_mem _ (hIncNe i)) with ⟨T, hT, hTsum⟩
      have hT' := Finset.mem_filter.mp hT
      have hj_not : j ∉ T := fun hjT => not_lt_of_ge (hT'.2.2.1 j hjT) hlt
      have hins : insert j T ∈ IncSets j := by
        simp only [IncSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        refine ⟨Finset.mem_insert_self j T, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huT
          · exact le_rfl
          · exact le_trans (hT'.2.2.1 u huT) (le_of_lt hlt)
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huT <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvT
          · exact le_rfl
          · exact absurd (lt_of_le_of_lt huv (lt_of_le_of_lt (hT'.2.2.1 v hvT) hlt)) (lt_irrefl u)
          · exact le_trans (hT'.2.2.2 huT hT'.2.1 (hT'.2.2.1 u huT)) (le_of_lt hxlt)
          · exact hT'.2.2.2 huT hvT huv
      have hAj : ∑ t ∈ insert j T, x t ≤ A j :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun T => ∑ t ∈ T, x t) hins)
      rw [Finset.sum_insert hj_not, hTsum] at hAj
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨⟨_, hu2⟩, _⟩ ⟨⟨hu1', _⟩, _⟩
      linarith
    · -- x j < x i ⇒ B i ≤ B j - x j
      rcases Finset.mem_image.mp (Finset.max'_mem _ (hDecNe i)) with ⟨T, hT, hTsum⟩
      have hT' := Finset.mem_filter.mp hT
      have hj_not : j ∉ T := fun hjT => not_lt_of_ge (hT'.2.2.1 j hjT) hlt
      have hins : insert j T ∈ DecSets j := by
        simp only [DecSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        refine ⟨Finset.mem_insert_self j T, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huT
          · exact le_rfl
          · exact le_trans (hT'.2.2.1 u huT) (le_of_lt hlt)
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huT <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvT
          · exact le_rfl
          · exact absurd (lt_of_le_of_lt huv (lt_of_le_of_lt (hT'.2.2.1 v hvT) hlt)) (lt_irrefl u)
          · exact le_trans (le_of_lt hxgt) (hT'.2.2.2 huT hT'.2.1 (hT'.2.2.1 u huT))
          · exact hT'.2.2.2 huT hvT huv
      have hBj : ∑ t ∈ insert j T, x t ≤ B j :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun T => ∑ t ∈ T, x t) hins)
      rw [Finset.sum_insert hj_not, hTsum] at hBj
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨_, ⟨_, hv2⟩⟩ ⟨_, ⟨hv1', _⟩⟩
      linarith
  -- Compare 2D Lebesgue measures: ∑ x_i^2 ≤ M_inc * M_dec
  have hvol_R : ∀ i : Fin n, volume (R i) = ENNReal.ofReal (x i ^ 2) := by
    intro i
    dsimp [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    have h1 : A i - (A i - x i) = x i := by ring
    have h2 : B i - (B i - x i) = x i := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (le_of_lt (hx' i)), sq]
  have hvol_box : volume (Set.Ioc 0 M_inc ×ˢ Set.Ioc 0 M_dec) = ENNReal.ofReal (M_inc * M_dec) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      sub_zero, sub_zero, ← ENNReal.ofReal_mul hM_inc_nonneg]
  have hvol_le : ∑ i : Fin n, volume (R i) ≤ volume (Set.Ioc 0 M_inc ×ˢ Set.Ioc 0 M_dec) := by
    have hdisj_on : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) R :=
      fun i _ j _ hij => hR_disj hij
    rw [← MeasureTheory.measure_biUnion_finset hdisj_on (fun i _ => hR_meas i)]
    refine measure_mono ?_
    intro p hp
    simp only [Set.mem_iUnion] at hp
    rcases hp with ⟨i, _, hi⟩
    exact hR_sub i hi
  have hsum_sq_le : ∑ i : Fin n, x i ^ 2 ≤ M_inc * M_dec := by
    simp_rw [hvol_R] at hvol_le
    rw [hvol_box, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (x i))] at hvol_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_inc_nonneg hM_dec_nonneg)).mp hvol_le
  -- Apply Cauchy-Schwarz: (∑ x_i)^2 ≤ n * ∑ x_i^2 ≤ n * (max M_inc M_dec)^2
  let M : ℝ := max M_inc M_dec
  have hM_mem : M ∈ monotonicSubsequenceSums x := by
    dsimp [M]
    rcases le_total M_inc M_dec with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hM_nonneg : 0 ≤ M := le_trans hM_inc_nonneg (le_max_left _ _)
  have hM_sq : M_inc * M_dec ≤ M ^ 2 := by
    have h1 : M_inc ≤ M := le_max_left _ _
    have h2 : M_dec ≤ M := le_max_right _ _
    nlinarith
  have hCS : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x)
    simpa [Finset.card_univ] using this
  have hsq_bound : (∑ i : Fin n, x i) ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    have h1 : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * M ^ 2 :=
      le_trans hCS (mul_le_mul_of_nonneg_left (le_trans hsum_sq_le hM_sq) (Nat.cast_nonneg n))
    have h2 : (Real.sqrt (n : ℝ) * M) ^ 2 = (n : ℝ) * M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ => le_of_lt (hx' i)
  have hlin : ∑ i : Fin n, x i ≤ Real.sqrt (n : ℝ) * M := by
    have hprod_nonneg : 0 ≤ Real.sqrt (n : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM_nonneg
    nlinarith [sq_nonneg (Real.sqrt (n : ℝ) * M - ∑ i : Fin n, x i)]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  refine ⟨M, hM_mem, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hsqrt_pos]
  linarith

theorem erdos_1026 : IsGreatest admissibleConstants 1 := by
  refine ⟨?_, erdos_1026.variants.upper_bound⟩
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn x hx hx'
  obtain ⟨S, hSmem, hSbound⟩ := weighted_erdos_szekeres_exact hn x hx hx'
  refine ⟨S, hSmem, le_trans ?_ hSbound⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ => le_of_lt (hx' i)
  have hdiv_le : (1 - ε) / Real.sqrt (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right hdiv_le hsum_nonneg

end Erdos1026

#print axioms Erdos1026.erdos_1026
#print axioms Erdos1026.erdos_1026.variants.upper_bound
#print axioms Erdos1026.erdos_1026.variants.hanani
