import Mathlib

/-!
# Standalone Lean 4 Proofs of `Erdos441.erdos_441.variants.lower_bound` and `Erdos441.erdos_441.variants.erdos_upper_bound`

Targets:
- `FormalConjectures/ErdosProblems/441.lean#L97-L99` — `Erdos441.erdos_441.variants.lower_bound`
- `FormalConjectures/ErdosProblems/441.lean#L102-L104` — `Erdos441.erdos_441.variants.erdos_upper_bound`
(both `@[category research solved, AMS 11]`, 100% unlinked, 0 conflicting open PRs).

Proofs:
1. Lower bound ($\sqrt{(9/8) N} - C \le g(N)$): Erdős's construction `erdosConstruction N`
   has pairwise $\operatorname{lcm}(a, b) \le N$ and contains $[1, k] \cup \{2j : k/2 < j \le k\}$
   where $k = \lfloor \sqrt{N/2} \rfloor$, giving cardinality $\ge \frac{3}{2} k \ge \sqrt{\frac{9}{8}N} - 3$.
2. Upper bound ($g(N) \le \sqrt{4N} + C$): Erdős (1951). Split $A$ at $m = \lfloor\sqrt{N}\rfloor$.
   At most $m \le \sqrt{N}$ elements are $\le m$. For the elements $a_1 < \dots < a_r$ above $m$,
   $a_{i+1} - a_i \ge \gcd(a_i, a_{i+1}) = a_i a_{i+1} / \operatorname{lcm}(a_i, a_{i+1}) \ge a_i a_{i+1} / N$,
   so $\frac{1}{a_i} - \frac{1}{a_{i+1}} \ge \frac{1}{N}$; telescoping yields
   $\frac{r - 1}{N} < \frac{1}{a_1} < \frac{1}{\sqrt{N}}$, hence $r \le \sqrt{N} + 1$ and
   $|A| \le 2\sqrt{N} + 1 = \sqrt{4N} + 1$.
-/

namespace Erdos441

-- Verbatim definitions from `FormalConjectures/ErdosProblems/441.lean`
noncomputable def g (N : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k}

def erdosConstruction (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun a ↦ 2 * a ^ 2 ≤ N ∨ (2 ∣ a ∧ a ^ 2 ≤ 2 * N)

private lemma bddAbove_g_set (N : ℕ) :
    BddAbove {k | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k} := by
  refine ⟨N, ?_⟩
  rintro k ⟨A, hsub, _, rfl⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma nonempty_g_set (N : ℕ) :
    {k | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, fun _ ha => absurd ha (Finset.notMem_empty _), rfl⟩

private lemma erdosConstruction_lcm_le (N : ℕ) :
    ∀ a ∈ erdosConstruction N, ∀ b ∈ erdosConstruction N, Nat.lcm a b ≤ N := by
  intro a ha b hb
  simp only [erdosConstruction, Finset.mem_filter, Finset.mem_Icc] at ha hb
  rcases ha with ⟨⟨ha1, _⟩, ha_cond⟩
  rcases hb with ⟨⟨hb1, _⟩, hb_cond⟩
  have hlcm_le_mul : Nat.lcm a b ≤ a * b := by
    have hgcd_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    have hmul := Nat.gcd_mul_lcm a b
    nlinarith
  rcases ha_cond with ha_small | ⟨ha_even, ha_big⟩ <;>
    rcases hb_cond with hb_small | ⟨hb_even, hb_big⟩
  · have hsq : (a * b) ^ 2 ≤ N ^ 2 := by
      have : 4 * (a * b) ^ 2 = (2 * a ^ 2) * (2 * b ^ 2) := by ring
      nlinarith
    have hle : a * b ≤ N := by nlinarith
    exact hlcm_le_mul.trans hle
  · have hsq : (a * b) ^ 2 ≤ N ^ 2 := by
      have : 2 * (a * b) ^ 2 = (2 * a ^ 2) * b ^ 2 := by ring
      nlinarith
    have hle : a * b ≤ N := by nlinarith
    exact hlcm_le_mul.trans hle
  · have hsq : (a * b) ^ 2 ≤ N ^ 2 := by
      have : 2 * (a * b) ^ 2 = a ^ 2 * (2 * b ^ 2) := by ring
      nlinarith
    have hle : a * b ≤ N := by nlinarith
    exact hlcm_le_mul.trans hle
  · have h2dvd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha_even hb_even
    have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    have h2le : 2 ≤ Nat.gcd a b := Nat.le_of_dvd hgcd_pos h2dvd
    have hmul := Nat.gcd_mul_lcm a b
    have hsq : (a * b) ^ 2 ≤ (2 * N) ^ 2 := by
      have : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      nlinarith
    have hab_le : a * b ≤ 2 * N := by nlinarith
    nlinarith

theorem erdos_441.variants.lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N := by
  refine ⟨3, fun N => ?_⟩
  by_cases hN : N < 2
  · have hsq : Real.sqrt (9 / 8 * (N : ℝ)) ≤ 3 := by
      have hN1 : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
      have h1 : 9 / 8 * (N : ℝ) ≤ 9 := by linarith
      calc Real.sqrt (9 / 8 * (N : ℝ)) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt h1
        _ = 3 := by norm_num
    have hg0 : (0 : ℝ) ≤ (g N : ℝ) := Nat.cast_nonneg _
    linarith
  · have hN2 : 2 ≤ N := Nat.le_of_not_lt hN
    let k : ℕ := Nat.sqrt (N / 2)
    have hk1 : 1 ≤ k := by
      have : 1 ≤ N / 2 := by omega
      exact Nat.le_sqrt.mpr (by omega)
    have hk_sq : 2 * k ^ 2 ≤ N := by
      have h : k ^ 2 ≤ N / 2 := Nat.sqrt_le' (N / 2)
      omega
    have hk_gt : N / 2 < (k + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (N / 2)
    let S₁ : Finset ℕ := Finset.Icc 1 k
    let S₂ : Finset ℕ := (Finset.Icc (k / 2 + 1) k).image (fun j => 2 * j)
    have hS₁_sub : S₁ ⊆ erdosConstruction N := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      simp only [erdosConstruction, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ha.1, ?_⟩, Or.inl ?_⟩
      · nlinarith
      · nlinarith
    have hS₂_sub : S₂ ⊆ erdosConstruction N := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [Finset.mem_Icc] at hj
      simp only [erdosConstruction, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, Or.inr ⟨⟨j, rfl⟩, ?_⟩⟩
      · nlinarith
      · nlinarith
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [Finset.mem_Icc] at ha₁
      rw [Finset.mem_image] at ha₂
      obtain ⟨j, hj, rfl⟩ := ha₂
      rw [Finset.mem_Icc] at hj
      omega
    have hcard_ge : S₁.card + S₂.card ≤ (erdosConstruction N).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
    have hS₁_card : S₁.card = k := by simp [S₁]
    have hS₂_card : S₂.card = k - k / 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Icc]
      omega
    have hcard_g : (erdosConstruction N).card ≤ g N :=
      le_csSup (bddAbove_g_set N)
        ⟨erdosConstruction N, Finset.filter_subset _ _, erdosConstruction_lcm_le N, rfl⟩
    have hnat_lb : 3 * k ≤ 2 * g N := by omega
    have hreal_lb : (3 / 2 : ℝ) * (k : ℝ) ≤ (g N : ℝ) := by
      have h : (3 : ℝ) * (k : ℝ) ≤ 2 * (g N : ℝ) := by exact_mod_cast hnat_lb
      linarith
    have hk_real : Real.sqrt ((N : ℝ) / 2) < (k : ℝ) + 1 := by
      have hN_lt : (N : ℝ) / 2 < ((k : ℝ) + 1) ^ 2 := by
        have h1 : N < 2 * (k + 1) ^ 2 := by omega
        have h1R : (N : ℝ) < 2 * ((k : ℝ) + 1) ^ 2 := by exact_mod_cast h1
        linarith
      calc Real.sqrt ((N : ℝ) / 2)
          < Real.sqrt (((k : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hN_lt
        _ = (k : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hsqrt_eq : Real.sqrt (9 / 8 * (N : ℝ)) = (3 / 2 : ℝ) * Real.sqrt ((N : ℝ) / 2) := by
      have h1 : 9 / 8 * (N : ℝ) = (3 / 2 : ℝ) ^ 2 * ((N : ℝ) / 2) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith

theorem erdos_441.variants.erdos_upper_bound :
    ∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C := by
  refine ⟨1, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hg0 : g 0 = 0 := by
      unfold g
      refine Nat.eq_zero_of_le_zero (csSup_le (nonempty_g_set 0) ?_)
      rintro k ⟨A, hsub, _, rfl⟩
      have hA : A = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [hA]
    simp [hg0]
  · have hg_le : ∀ k ∈ {k | ∃ A : Finset ℕ,
        A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k},
        (k : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) + 1 := by
      rintro k ⟨A, hsub, hlcm, rfl⟩
      let m : ℕ := Nat.sqrt N
      let A₁ : Finset ℕ := A.filter (· ≤ m)
      let A₂ : Finset ℕ := A.filter (m < ·)
      have hA_card : A.card = A₁.card + A₂.card := by
        have h := Finset.card_filter_add_card_filter_not (s := A) (p := (· ≤ m))
        have heq : A.filter (fun a => ¬ a ≤ m) = A₂ := by
          ext a; simp [A₂]
        rw [← heq]
        exact h.symm
      have hA₁_le : (A₁.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hsub1 : A₁ ⊆ Finset.Icc 1 m := by
          intro a ha
          simp only [A₁, Finset.mem_filter] at ha
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub ha.1)).1, ha.2⟩
        have hc1 : A₁.card ≤ m := (Finset.card_le_card hsub1).trans (by simp)
        have hm_le : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have hmsq : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
          calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
            _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hmsq
        exact (by exact_mod_cast hc1 : (A₁.card : ℝ) ≤ (m : ℝ)).trans hm_le
      have hA₂_le : (A₂.card : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by
        set r := A₂.card with hr_def
        by_cases hr : r ≤ 1
        · have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
          linarith [Real.sqrt_nonneg (N : ℝ)]
        · have hr2 : 2 ≤ r := by omega
          let e : Fin r ↪o ℕ := A₂.orderEmbOfFin hr_def.symm
          have he_mem : ∀ i : Fin r, e i ∈ A₂ := fun i => A₂.orderEmbOfFin_mem hr_def.symm i
          have hstep : ∀ i : ℕ, (hi : i < r - 1) →
              (1 : ℝ) / (N : ℝ) ≤
                1 / (e ⟨i, by omega⟩ : ℝ) - 1 / (e ⟨i + 1, by omega⟩ : ℝ) := by
            intro i hi
            let a := e ⟨i, by omega⟩
            let b := e ⟨i + 1, by omega⟩
            have haA : a ∈ A := (Finset.mem_filter.mp (he_mem ⟨i, by omega⟩)).1
            have hbA : b ∈ A := (Finset.mem_filter.mp (he_mem ⟨i + 1, by omega⟩)).1
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub haA)).1
            have hab : a < b := e.strictMono (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, by omega⟩ from
              by simp [Fin.lt_def])
            have hdvd : Nat.gcd a b ∣ b - a :=
              Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
            have hgcd_le : Nat.gcd a b ≤ b - a := Nat.le_of_dvd (by omega) hdvd
            have hab_N : a * b ≤ (b - a) * N := by
              calc a * b = Nat.gcd a b * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
                _ ≤ (b - a) * N := Nat.mul_le_mul hgcd_le (hlcm a haA b hbA)
            have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
            have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
            have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN_pos
            have hsubR : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
            have hab_NR : (a : ℝ) * (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * (N : ℝ) := by
              rw [← hsubR]
              exact_mod_cast hab_N
            rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne', one_mul, mul_one,
              div_le_div_iff₀ hN_posR (mul_pos ha_pos hb_pos)]
            linarith
          let u : ℕ → ℝ := fun i => if hi : i < r then 1 / (e ⟨i, hi⟩ : ℝ) else 0
          have hsum_ge : ((r - 1 : ℕ) : ℝ) / (N : ℝ) ≤ u 0 - u (r - 1) := by
            have htele : ∑ i ∈ Finset.range (r - 1), (u i - u (i + 1)) = u 0 - u (r - 1) := by
              have h := Finset.sum_range_sub' u (r - 1)
              simpa using h
            rw [← htele]
            calc ((r - 1 : ℕ) : ℝ) / (N : ℝ)
                = ∑ _i ∈ Finset.range (r - 1), (1 : ℝ) / (N : ℝ) := by
                    simp [div_eq_mul_inv]
              _ ≤ ∑ i ∈ Finset.range (r - 1), (u i - u (i + 1)) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hi' : i < r - 1 := Finset.mem_range.mp hi
                    have hi1 : i < r := by omega
                    have hi2 : i + 1 < r := by omega
                    simpa [u, hi1, hi2] using hstep i hi'
          have hu_last : 0 ≤ u (r - 1) := by
            have hr1 : r - 1 < r := by omega
            simp only [u, hr1, ↓reduceDIte]
            positivity
          have hu_first : u 0 < 1 / Real.sqrt (N : ℝ) := by
            have hr0 : 0 < r := by omega
            simp only [u, hr0, ↓reduceDIte]
            have hm_lt : m < e ⟨0, hr0⟩ := (Finset.mem_filter.mp (he_mem ⟨0, hr0⟩)).2
            have hsqrt_lt : Real.sqrt (N : ℝ) < (e ⟨0, hr0⟩ : ℝ) := by
              have hN_lt : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
              have he_ge : m + 1 ≤ e ⟨0, hr0⟩ := by omega
              have hN_lt_e : (N : ℝ) < (e ⟨0, hr0⟩ : ℝ) ^ 2 := by
                have : N < (e ⟨0, hr0⟩) ^ 2 := lt_of_lt_of_le hN_lt (Nat.pow_le_pow_left he_ge 2)
                exact_mod_cast this
              calc Real.sqrt (N : ℝ) < Real.sqrt ((e ⟨0, hr0⟩ : ℝ) ^ 2) :=
                    Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hN_lt_e
                _ = (e ⟨0, hr0⟩ : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
            have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN_pos)
            exact one_div_lt_one_div_of_lt hs_pos hsqrt_lt
          have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN_pos
          have hlt : ((r - 1 : ℕ) : ℝ) / (N : ℝ) < 1 / Real.sqrt (N : ℝ) := by linarith
          rw [div_lt_div_iff₀ hN_posR (Real.sqrt_pos.mpr hN_posR), one_mul] at hlt
          have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub (by omega)
          rw [hr_sub] at hlt
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg N)
          have hlt2 : (r : ℝ) - 1 < Real.sqrt (N : ℝ) := by
            have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_posR
            nlinarith
          linarith
      have h4N : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hcardR : (A.card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by exact_mod_cast hA_card
      linarith
    -- Since the set is a nonempty bounded set of natural numbers, `g N` belongs to it.
    have hmem : g N ∈ {k | ∃ A : Finset ℕ,
        A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k} :=
      Nat.sSup_mem (nonempty_g_set N) (bddAbove_g_set N)
    exact hg_le (g N) hmem

end Erdos441

#print axioms Erdos441.erdos_441.variants.lower_bound
#print axioms Erdos441.erdos_441.variants.erdos_upper_bound
