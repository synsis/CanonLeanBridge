import Mathlib

/-!
# Standalone Lean 4 Proof of `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators`

Target: `FormalConjectures/Paper/VoronovskajaTypeFormula.lean#L439-L446`
(`VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators`,
`@[category research solved, AMS 26 40 47]`).

Proof: Classical Voronovskaja theorem (1932) for Bernstein operators ($\alpha = 1$).
1. At $\alpha = 1$, `bezierBernstein n 1 f x` reduces to $\sum_{k=0}^n f(k/n) p_{n,k}(x)$
   where $p_{n,k}(x) = \binom{n}{k} x^k (1-x)^{n-k}$.
2. Falling-factorial moments: $\sum_{k=0}^n (k)_r p_{n,k}(x) = (n)_r x^r$ for all $r, n \in \mathbb{N}$
   by a 10-line induction on $r$, giving exact 0th, 1st, 2nd, and 4th central moments:
   - $\sum p_{n,k}(x) = 1$,
   - $\sum (k - nx) p_{n,k}(x) = 0$,
   - $\sum (k - nx)^2 p_{n,k}(x) = n x(1 - x)$,
   - $\sum (k - nx)^4 p_{n,k}(x) = 3 n (n - 2) x^2 (1 - x)^2 + n x(1 - x) \le n^2$.
3. Second-order Lagrange Taylor remainder on $I = [0, 1]$ gives for every $t \in I$ a point $\xi$
   between $x$ and $t$ with
   $f(t) - f(x) - f'(x)(t - x) - \frac{1}{2} f''(x)(t - x)^2 = \frac{1}{2}(f''(\xi) - f''(x))(t - x)^2$.
4. Splitting the sum into $|k/n - x| < \delta$ (controlled by continuity of $f''$ and the 2nd moment)
   and $|k/n - x| \ge \delta$ (controlled by boundedness of $f''$ on compact $I$ and the 4th moment
   via Chebyshev/Markov) yields $n(B_n f(x) - f(x)) \to \frac{1}{2} x(1-x) f''(x)$.
-/

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

-- Verbatim definitions from `FormalConjectures/Paper/VoronovskajaTypeFormula.lean`
noncomputable def bernsteinTail (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc k n, bernsteinPolynomial ℝ n j

noncomputable def bezierBernstein (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    f (k / n) * ((bernsteinTail n k).eval x ^ α - (bernsteinTail n (k + 1)).eval x ^ α)

/-- Binomial weight `p_{n,k}(x) = (bernsteinPolynomial ℝ n k).eval x`. -/
private noncomputable def bWeight (n k : ℕ) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval x

private lemma bWeight_eq (n k : ℕ) (x : ℝ) :
    bWeight n k x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  simp [bWeight, bernsteinPolynomial]

private lemma bWeight_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ I) : 0 ≤ bWeight n k x := by
  rw [bWeight_eq]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

private lemma bezierBernstein_one_eq (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bezierBernstein n 1 f x = ∑ k ∈ Finset.range (n + 1), f (k / n) * bWeight n k x := by
  unfold bezierBernstein
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have htail : bernsteinTail n k = bernsteinPolynomial ℝ n k + bernsteinTail n (k + 1) := by
    rw [bernsteinTail, bernsteinTail, ← Finset.insert_Icc_add_one_left_eq_Icc hkn,
      Finset.sum_insert]
    simp
  rw [Real.rpow_one, Real.rpow_one, htail, eval_add]
  simp [bWeight]

private lemma sum_bWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bWeight n k x = 1 := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  simpa [bWeight, Polynomial.eval_finsetSum] using h

/-- Falling-factorial moment identity:
`∑_{k=0}^n (k.descFactorial r) * bWeight n k x = (n.descFactorial r) * x ^ r`. -/
private lemma sum_descFactorial_bWeight (r : ℕ) :
    ∀ (n : ℕ) (x : ℝ),
      ∑ k ∈ Finset.range (n + 1), (k.descFactorial r : ℝ) * bWeight n k x =
        (n.descFactorial r : ℝ) * x ^ r := by
  induction r with
  | zero =>
    intro n x
    simp [sum_bWeight]
  | succ r ih =>
    intro n x
    cases n with
    | zero =>
      simp [Nat.descFactorial_succ]
    | succ n =>
      have h0 : (0 : ℕ).descFactorial (r + 1) = 0 := by simp [Nat.descFactorial_succ]
      rw [Finset.sum_range_succ', h0, Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (((k + 1).descFactorial (r + 1) : ℕ) : ℝ) * bWeight (n + 1) (k + 1) x =
            ((n + 1 : ℕ) : ℝ) * x * ((k.descFactorial r : ℝ) * bWeight n k x) := by
        intro k _
        have hdf : (k + 1).descFactorial (r + 1) = (k + 1) * k.descFactorial r :=
          Nat.succ_descFactorial_succ k r
        have hch : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
          have := Nat.add_one_mul_choose_eq n k
          linarith
        rw [hdf, bWeight_eq, bWeight_eq, Nat.succ_sub_succ_eq_sub, pow_succ']
        have hchR : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
        push_cast
        calc ((k : ℝ) + 1) * (k.descFactorial r : ℝ) *
              (((n + 1).choose (k + 1) : ℝ) * (x * x ^ k) * (1 - x) ^ (n - k))
            = (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) *
                ((k.descFactorial r : ℝ) * x * x ^ k * (1 - x) ^ (n - k)) := by
              push_cast; ring
          _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
                ((k.descFactorial r : ℝ) * x * x ^ k * (1 - x) ^ (n - k)) := by rw [hchR]
          _ = ((n : ℝ) + 1) * x * ((k.descFactorial r : ℝ) *
                ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) := by
              push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih n x]
      have hdfn : (n + 1).descFactorial (r + 1) = (n + 1) * n.descFactorial r :=
        Nat.succ_descFactorial_succ n r
      rw [hdfn, pow_succ']
      push_cast
      ring

private lemma descFactorial_cast_one (k : ℕ) : (k.descFactorial 1 : ℝ) = (k : ℝ) := by
  simp

private lemma descFactorial_cast_two (k : ℕ) : (k.descFactorial 2 : ℝ) = (k : ℝ) * (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast; ring

private lemma descFactorial_cast_three (k : ℕ) :
    (k.descFactorial 3 : ℝ) = (k : ℝ) * (k - 1) * (k - 2) := by
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast; ring

private lemma descFactorial_cast_four (k : ℕ) :
    (k.descFactorial 4 : ℝ) = (k : ℝ) * (k - 1) * (k - 2) * (k - 3) := by
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
      Nat.descFactorial_one]
    push_cast; ring

private lemma sum_k_bWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bWeight n k x = (n : ℝ) * x := by
  simpa [descFactorial_cast_one] using sum_descFactorial_bWeight 1 n x

private lemma sum_k_sq_bWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * bWeight n k x =
      (n : ℝ) * (n - 1) * x ^ 2 + (n : ℝ) * x := by
  have h1 := sum_descFactorial_bWeight 1 n x
  have h2 := sum_descFactorial_bWeight 2 n x
  simp_rw [descFactorial_cast_one] at h1
  simp_rw [descFactorial_cast_two] at h2
  have hexp : ∀ k : ℕ, (k : ℝ) ^ 2 * bWeight n k x =
      (k : ℝ) * (k - 1) * bWeight n k x + (k : ℝ) * bWeight n k x := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib, h2, h1, pow_one]

private lemma sum_k_cube_bWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * bWeight n k x =
      (n : ℝ) * (n - 1) * (n - 2) * x ^ 3 + 3 * ((n : ℝ) * (n - 1) * x ^ 2) + (n : ℝ) * x := by
  have h1 := sum_descFactorial_bWeight 1 n x
  have h2 := sum_descFactorial_bWeight 2 n x
  have h3 := sum_descFactorial_bWeight 3 n x
  simp_rw [descFactorial_cast_one] at h1
  simp_rw [descFactorial_cast_two] at h2
  simp_rw [descFactorial_cast_three] at h3
  have hexp : ∀ k : ℕ, (k : ℝ) ^ 3 * bWeight n k x =
      (k : ℝ) * (k - 1) * (k - 2) * bWeight n k x +
      3 * ((k : ℝ) * (k - 1) * bWeight n k x) + (k : ℝ) * bWeight n k x := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h3, h2, h1, pow_one]

private lemma sum_k_pow4_bWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4 * bWeight n k x =
      (n : ℝ) * (n - 1) * (n - 2) * (n - 3) * x ^ 4 +
      6 * ((n : ℝ) * (n - 1) * (n - 2) * x ^ 3) +
      7 * ((n : ℝ) * (n - 1) * x ^ 2) + (n : ℝ) * x := by
  have h1 := sum_descFactorial_bWeight 1 n x
  have h2 := sum_descFactorial_bWeight 2 n x
  have h3 := sum_descFactorial_bWeight 3 n x
  have h4 := sum_descFactorial_bWeight 4 n x
  simp_rw [descFactorial_cast_one] at h1
  simp_rw [descFactorial_cast_two] at h2
  simp_rw [descFactorial_cast_three] at h3
  simp_rw [descFactorial_cast_four] at h4
  have hexp : ∀ k : ℕ, (k : ℝ) ^ 4 * bWeight n k x =
      (k : ℝ) * (k - 1) * (k - 2) * (k - 3) * bWeight n k x +
      6 * ((k : ℝ) * (k - 1) * (k - 2) * bWeight n k x) +
      7 * ((k : ℝ) * (k - 1) * bWeight n k x) + (k : ℝ) * bWeight n k x := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h3, h2, h1, pow_one]

private lemma moment1_centered {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) * bWeight n k x = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∀ k : ℕ, ((k : ℝ) / n - x) * bWeight n k x =
      (n : ℝ)⁻¹ * ((k : ℝ) * bWeight n k x) - x * bWeight n k x := fun k => by ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_k_bWeight, sum_bWeight]
  field_simp [hnR]
  ring

private lemma moment2_centered {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * bWeight n k x =
      x * (1 - x) / n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∀ k : ℕ, ((k : ℝ) / n - x) ^ 2 * bWeight n k x =
      ((n : ℝ) ^ 2)⁻¹ * ((k : ℝ) ^ 2 * bWeight n k x) -
      (2 * x / n) * ((k : ℝ) * bWeight n k x) + x ^ 2 * bWeight n k x := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_k_sq_bWeight, sum_k_bWeight, sum_bWeight]
  field_simp [hnR]
  ring

private lemma moment4_centered_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bWeight n k x ≤ 1 / (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ k : ℕ, ((k : ℝ) / n - x) ^ 4 * bWeight n k x =
      ((n : ℝ) ^ 4)⁻¹ * ((k : ℝ) ^ 4 * bWeight n k x) -
      (4 * x / (n : ℝ) ^ 3) * ((k : ℝ) ^ 3 * bWeight n k x) +
      (6 * x ^ 2 / (n : ℝ) ^ 2) * ((k : ℝ) ^ 2 * bWeight n k x) -
      (4 * x ^ 3 / (n : ℝ)) * ((k : ℝ) * bWeight n k x) +
      x ^ 4 * bWeight n k x := fun k => by ring
  have hval : ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bWeight n k x =
      (3 * (n : ℝ) * (n - 2) * (x * (1 - x)) ^ 2 + (n : ℝ) * (x * (1 - x))) / (n : ℝ) ^ 4 := by
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_k_pow4_bWeight, sum_k_cube_bWeight, sum_k_sq_bWeight, sum_k_bWeight, sum_bWeight]
    field_simp [hnR.ne']
    ring
  rw [hval]
  have hp_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hp_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : 3 * (n : ℝ) * (n - 2) * (x * (1 - x)) ^ 2 + (n : ℝ) * (x * (1 - x)) ≤ (n : ℝ) ^ 2 := by
    have hp2 : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by nlinarith
    have hterm1 : 3 * (n : ℝ) * (n - 2) * (x * (1 - x)) ^ 2 ≤ 3 * (n : ℝ) ^ 2 * (1 / 16) := by
      have : (n : ℝ) * (n - 2) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x * (1 - x))]
    have hterm2 : (n : ℝ) * (x * (1 - x)) ≤ (n : ℝ) ^ 2 * (1 / 4) := by nlinarith
    nlinarith
  rw [div_le_div_iff₀ (pow_pos hnR 4) (pow_pos hnR 2)]
  nlinarith [pow_pos hnR 2]

/-- Second-order Lagrange Taylor formula on `I = [0, 1]`. -/
private lemma taylor_second_order_on_I {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I)
    {x t : ℝ} (hx : x ∈ I) (ht : t ∈ I) :
    ∃ ξ ∈ I, |ξ - x| ≤ |t - x| ∧
      f t - f x - iteratedDerivWithin 1 f I x * (t - x) -
        (1 / 2) * iteratedDerivWithin 2 f I x * (t - x) ^ 2 =
        (1 / 2) * (iteratedDerivWithin 2 f I ξ - iteratedDerivWithin 2 f I x) * (t - x) ^ 2 := by
  by_cases htx : x = t
  · subst htx
    exact ⟨x, hx, by simp, by ring⟩
  · have huIcc_sub : Set.uIcc x t ⊆ I := Set.uIcc_subset_Icc hx ht
    have hmin_lt_max : min x t < max x t := by
      rcases lt_or_gt_of_ne htx with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    have hud_uIcc : UniqueDiffOn ℝ (Set.uIcc x t) := uniqueDiffOn_Icc hmin_lt_max
    have hud_I : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
    have hf_uIcc : ContDiffOn ℝ 2 f (Set.uIcc x t) := hf.mono huIcc_sub
    have hf1 : ContDiffOn ℝ 1 f (Set.uIcc x t) := hf_uIcc.of_le (by norm_num)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.uIcc x t)) (Set.uIoo x t) :=
      (hf_uIcc.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hud_uIcc).mono
        Set.Ioo_subset_Icc_self
    obtain ⟨ξ, hξ_uIoo, hrem⟩ := taylor_mean_remainder_lagrange htx hf1 hdiff
    have hξ_uIcc : ξ ∈ Set.uIcc x t := Set.Ioo_subset_Icc_self hξ_uIoo
    have hξ_I : ξ ∈ I := huIcc_sub hξ_uIcc
    have hdist : |ξ - x| ≤ |t - x| := by
      rw [Set.uIoo] at hξ_uIoo
      rcases lt_or_gt_of_ne htx with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hξ_uIoo
        rw [abs_of_pos (sub_pos.mpr hξ_uIoo.1), abs_of_pos (sub_pos.mpr h)]
        linarith [hξ_uIoo.2]
      · rw [min_eq_right h.le, max_eq_left h.le] at hξ_uIoo
        rw [abs_of_neg (sub_neg.mpr hξ_uIoo.2), abs_of_neg (sub_neg.mpr h)]
        linarith [hξ_uIoo.1]
    -- Identify `iteratedDerivWithin 1` and `iteratedDerivWithin 2` on `Set.uIcc x t` and `I`.
    have hf_diff_I : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
    have hf1_diff_I : DifferentiableOn ℝ (iteratedDerivWithin 1 f I) I :=
      hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hud_I
    have hid1_eq : Set.EqOn (iteratedDerivWithin 1 f (Set.uIcc x t)) (iteratedDerivWithin 1 f I)
        (Set.uIcc x t) := by
      intro y hy
      rw [iteratedDerivWithin_one, iteratedDerivWithin_one]
      exact derivWithin_subset huIcc_sub (hud_uIcc y hy) (hf_diff_I y (huIcc_sub hy))
    have hid1 : iteratedDerivWithin 1 f (Set.uIcc x t) x = iteratedDerivWithin 1 f I x :=
      hid1_eq Set.left_mem_uIcc
    have hid2 : iteratedDerivWithin 2 f (Set.uIcc x t) ξ = iteratedDerivWithin 2 f I ξ := by
      conv_lhs => rw [iteratedDerivWithin_succ]
      conv_rhs => rw [iteratedDerivWithin_succ]
      rw [derivWithin_congr hid1_eq (hid1_eq hξ_uIcc)]
      exact derivWithin_subset huIcc_sub (hud_uIcc ξ hξ_uIcc) (hf1_diff_I ξ hξ_I)
    have htay : taylorWithinEval f 1 (Set.uIcc x t) x t =
        f x + iteratedDerivWithin 1 f I x * (t - x) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hid1]
      simp [smul_eq_mul, mul_comm]
    rw [htay, hid2] at hrem
    refine ⟨ξ, hξ_I, hdist, ?_⟩
    have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [h2] at hrem
    linarith

theorem voronovskaja_theorem.bernstein_operators
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  intro f''
  have hud_I : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hf''_cont : ContinuousOn (iteratedDerivWithin 2 f I) I :=
    hf.continuousOn_iteratedDerivWithin le_rfl hud_I
  -- Boundedness of `f''` on the compact interval `I = [0, 1]`.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
  have hK_nonneg : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Continuity of `f''` within `I` at `x`.
  have hcont_at : ContinuousWithinAt (iteratedDerivWithin 2 f I) I x := hf''_cont x hx
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (ε / 2) (by linarith)
  -- Choose `N` large enough that `K / (δ^2 * N) < ε / 2` (and `N ≥ 1`).
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (K + 1) / (ε * δ ^ 2))
  refine ⟨max 1 N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hn0 : n ≠ 0 := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN₀_lt : 2 * (K + 1) / (ε * δ ^ 2) < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (le_max_right 1 N₀).trans hn)
  rw [Real.dist_eq, bezierBernstein_one_eq]
  -- Rewrite `n * (B_n f x - f x) - (1/2) * x * (1-x) * f''` using the Taylor remainder.
  have hmem_I : ∀ k ∈ Finset.range (n + 1), ((k : ℝ) / n) ∈ I := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    constructor
    · positivity
    · rw [div_le_one hnR_pos]; exact_mod_cast hkn
  have hex_rem : ∀ k : ℕ, k ∈ Finset.range (n + 1) →
      ∃ ξ ∈ I, |ξ - x| ≤ |(k : ℝ) / n - x| ∧
        f ((k : ℝ) / n) - f x - iteratedDerivWithin 1 f I x * ((k : ℝ) / n - x) -
          (1 / 2) * f'' * ((k : ℝ) / n - x) ^ 2 =
          (1 / 2) * (iteratedDerivWithin 2 f I ξ - f'') * ((k : ℝ) / n - x) ^ 2 :=
    fun k hk => taylor_second_order_on_I hf hx (hmem_I k hk)
  let r : ℕ → ℝ := fun k =>
    f ((k : ℝ) / n) - f x - iteratedDerivWithin 1 f I x * ((k : ℝ) / n - x) -
      (1 / 2) * f'' * ((k : ℝ) / n - x) ^ 2
  have hdiff_eq : (n : ℝ) * ((∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * bWeight n k x) - f x) -
      (1 / 2) * x * (1 - x) * f'' =
      (n : ℝ) * ∑ k ∈ Finset.range (n + 1), r k * bWeight n k x := by
    have hdecomp : ∀ k : ℕ, f ((k : ℝ) / n) * bWeight n k x =
        f x * bWeight n k x +
        iteratedDerivWithin 1 f I x * (((k : ℝ) / n - x) * bWeight n k x) +
        ((1 / 2) * f'') * (((k : ℝ) / n - x) ^ 2 * bWeight n k x) +
        r k * bWeight n k x := fun k => by simp only [r]; ring
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_bWeight, moment1_centered hn0, moment2_centered hn0]
    field_simp [hnR_pos.ne']
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos hnR_pos]
  -- Pointwise bound on `|r k|` for every `k ≤ n`:
  -- `|r k| ≤ (ε / 4) * ((k/n - x)^2) + (K / δ^2) * ((k/n - x)^4)`.
  have hr_bound : ∀ k ∈ Finset.range (n + 1),
      |r k| ≤ (ε / 4) * ((k : ℝ) / n - x) ^ 2 + (K / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by
    intro k hk
    obtain ⟨ξ, hξI, hξdist, hξeq⟩ := hex_rem k hk
    dsimp only [r]
    rw [hξeq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg ((k : ℝ) / n - x))]
    by_cases hlt : |(k : ℝ) / n - x| < δ
    · have hξlt : dist ξ x < δ := by rw [Real.dist_eq]; exact hξdist.trans_lt hlt
      have hfd : |iteratedDerivWithin 2 f I ξ - f''| < ε / 2 := by
        simpa [Real.dist_eq, f''] using hδ hξI hξlt
      have h1 : (1 / 2) * |iteratedDerivWithin 2 f I ξ - f''| * ((k : ℝ) / n - x) ^ 2 ≤
          (ε / 4) * ((k : ℝ) / n - x) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) / n - x)]
      have h2 : 0 ≤ (K / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by positivity
      linarith
    · have hge : δ ≤ |(k : ℝ) / n - x| := not_lt.mp hlt
      have hfd_le : |iteratedDerivWithin 2 f I ξ - f''| ≤ 2 * K := by
        have h1 : |iteratedDerivWithin 2 f I ξ| ≤ K := by simpa [Real.norm_eq_abs] using hK ξ hξI
        have h2 : |f''| ≤ K := by simpa [Real.norm_eq_abs, f''] using hK x hx
        calc |iteratedDerivWithin 2 f I ξ - f''|
            ≤ |iteratedDerivWithin 2 f I ξ| + |f''| := abs_sub _ _
          _ ≤ 2 * K := by linarith
      have hsq_le : δ ^ 2 ≤ ((k : ℝ) / n - x) ^ 2 := by
        rw [← sq_abs ((k : ℝ) / n - x)]
        exact pow_le_pow_left₀ hδ_pos.le hge 2
      have h1 : (1 / 2) * |iteratedDerivWithin 2 f I ξ - f''| * ((k : ℝ) / n - x) ^ 2 ≤
          (K / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by
        have hmul : K * ((k : ℝ) / n - x) ^ 2 ≤ (K / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
          have : ((k : ℝ) / n - x) ^ 2 * δ ^ 2 ≤ ((k : ℝ) / n - x) ^ 4 := by
            nlinarith [sq_nonneg ((k : ℝ) / n - x)]
          nlinarith
        nlinarith [sq_nonneg ((k : ℝ) / n - x)]
      have h2 : 0 ≤ (ε / 4) * ((k : ℝ) / n - x) ^ 2 := by positivity
      linarith
  have hsum_le : |∑ k ∈ Finset.range (n + 1), r k * bWeight n k x| ≤
      (ε / 4) * (x * (1 - x) / n) + (K / δ ^ 2) * (1 / (n : ℝ) ^ 2) := by
    calc |∑ k ∈ Finset.range (n + 1), r k * bWeight n k x|
        ≤ ∑ k ∈ Finset.range (n + 1), |r k * bWeight n k x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |r k| * bWeight n k x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bWeight_nonneg hx)]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((ε / 4) * (((k : ℝ) / n - x) ^ 2 * bWeight n k x) +
             (K / δ ^ 2) * (((k : ℝ) / n - x) ^ 4 * bWeight n k x)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact (mul_le_mul_of_nonneg_right (hr_bound k hk) (bWeight_nonneg hx)).trans_eq (by ring)
      _ = (ε / 4) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * bWeight n k x) +
          (K / δ ^ 2) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bWeight n k x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (ε / 4) * (x * (1 - x) / n) + (K / δ ^ 2) * (1 / (n : ℝ) ^ 2) := by
          rw [moment2_centered hn0]
          have h4 := moment4_centered_le hn1 hx
          have hKδ : 0 ≤ K / δ ^ 2 := by positivity
          nlinarith
  have hfinal : (n : ℝ) * |∑ k ∈ Finset.range (n + 1), r k * bWeight n k x| < ε := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le hnR_pos.le
    have hterm1 : (n : ℝ) * ((ε / 4) * (x * (1 - x) / n)) ≤ ε / 16 := by
      have hp : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have heq : (n : ℝ) * ((ε / 4) * (x * (1 - x) / n)) = (ε / 4) * (x * (1 - x)) := by
        field_simp [hnR_pos.ne']
      rw [heq]
      nlinarith
    have hterm2 : (n : ℝ) * ((K / δ ^ 2) * (1 / (n : ℝ) ^ 2)) < ε / 2 := by
      have heq : (n : ℝ) * ((K / δ ^ 2) * (1 / (n : ℝ) ^ 2)) = K / (δ ^ 2 * n) := by
        field_simp [hnR_pos.ne']
      rw [heq, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hN₀_lt
      nlinarith
    linarith
  exact hfinal

end VoronovskajaTypeFormula

#print axioms VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators
