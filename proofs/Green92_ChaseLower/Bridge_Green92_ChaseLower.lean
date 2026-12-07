import OAI.Probability.TraceReconstruction

/-!
# Certified Cross-Repo Bridge: Closure of `Green92.green_92.variants.chase_lower`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/GreensOpenProblems/92.lean`):
  - `Green92.trace`
  - `Green92.successProb`
  - `Green92.numTraces`
  - `Green92.green_92.variants.chase_lower` (`@[category research solved, AMS 60 68]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Probability/TraceReconstruction.lean`):
  - `OAI.TraceReconstruction.superpolynomial_sample_complexity`

Proof architecture:
1. Show the feasible budget set for `numTraces n` is nonempty for every `n : ℕ` via the full-length
   retention decoder (which succeeds whenever at least one of the `m` independent traces retains all
   `n` bits, with failure probability `(1 - 2^{-n})^m → 0`).
2. Embed any deterministic decoder `R : (Fin m → List Bool) → Fin n → Bool` as a randomized
   `OAI.TraceReconstruction.IsEstimator` `A z x := if R z = x then 1 else 0`, and prove via the
   bijection `Mask n ≃ Finset (Fin n)` that `reconstructionSuccess (1/2) A x = successProb R x`.
3. Deduce `sampleComplexity n (1/2) (9/10) ≤ (numTraces n : ℝ≥0∞)`.
4. Invoke `OAI.TraceReconstruction.superpolynomial_sample_complexity (1/2) _ (9/10) _ 2 _` to obtain
   eventually `(n : ℝ)^2 ≤ numTraces n`, which dominates `1 * n^(3/2) / (log n)^7` for all `n ≥ 3`.
-/

namespace LeanHarvest.Green92ChaseLowerBridge

open Filter Asymptotics
open scoped Classical ENNReal Topology

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/92.lean`. -/
def trace {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : List Bool :=
  ((List.finRange n).filter fun i ↦ decide (i ∈ S)).map x

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/92.lean`. -/
noncomputable def successProb {n m : ℕ} (R : (Fin m → List Bool) → Fin n → Bool)
    (x : Fin n → Bool) : ℝ :=
  (Finset.univ.filter fun (S : Fin m → Finset (Fin n)) ↦ R (fun j ↦ trace x (S j)) = x).card /
    (Fintype.card (Fin m → Finset (Fin n)) : ℝ)

/-- Verbatim definition from `FormalConjectures/GreensOpenProblems/92.lean`. -/
noncomputable def numTraces (n : ℕ) : ℕ :=
  sInf {m | ∃ R : (Fin m → List Bool) → Fin n → Bool,
    ∀ x, (9 / 10 : ℝ) ≤ successProb R x}

/-! ### Part 1: Nonemptiness of the feasible decoder set for `numTraces n` -/

private lemma trace_length_eq_card {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    (trace x S).length = S.card := by
  unfold trace
  rw [List.length_map]
  have hnodup : ((List.finRange n).filter fun i ↦ decide (i ∈ S)).Nodup :=
    (List.nodup_finRange n).filter _
  have htoFinset : ((List.finRange n).filter fun i ↦ decide (i ∈ S)).toFinset = S := by
    ext i
    simp
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset]

private lemma trace_eq_map_finRange_of_length_eq {n : ℕ} (x : Fin n → Bool)
    (S : Finset (Fin n)) (hlen : (trace x S).length = n) :
    trace x S = (List.finRange n).map x := by
  have hcard : S.card = n := by rwa [trace_length_eq_card] at hlen
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  subst hS
  unfold trace
  congr 1
  rw [List.filter_eq_self]
  intro i _
  simp

private lemma numTraces_set_nonempty (n : ℕ) :
    {m | ∃ R : (Fin m → List Bool) → Fin n → Bool,
      ∀ x, (9 / 10 : ℝ) ≤ successProb R x}.Nonempty := by
  let q : ℝ := ((2 ^ n - 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one h2n_pos]
    exact_mod_cast (by omega : 2 ^ n - 1 < 2 ^ n)
  have htend : Tendsto (fun m : ℕ => q ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
  have hev : ∀ᶠ m : ℕ in atTop, q ^ m < 1 / 10 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨m, hm⟩ := hev.exists
  let R : (Fin m → List Bool) → Fin n → Bool := fun z i =>
    if h : ∃ j : Fin m, (z j).length = n then
      (z h.choose)[i.val]'(by rw [h.choose_spec]; exact i.isLt)
    else false
  refine ⟨m, R, fun x => ?_⟩
  let bad : Finset (Fin m → Finset (Fin n)) :=
    Fintype.piFinset (fun _ : Fin m => Finset.univ.erase (Finset.univ : Finset (Fin n)))
  let good : Finset (Fin m → Finset (Fin n)) :=
    Finset.univ.filter fun S => R (fun j => trace x (S j)) = x
  have hsub : Finset.univ \ good ⊆ bad := by
    intro S hS
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, good, Finset.mem_filter] at hS
    by_contra hnotbad
    have hex : ∃ j : Fin m, S j = Finset.univ := by
      simp only [bad, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true,
        not_forall, not_not] at hnotbad
      exact hnotbad
    have hgood : R (fun j => trace x (S j)) = x := by
      funext i
      obtain ⟨j₀, hj₀⟩ := hex
      have hex_len : ∃ j : Fin m, (trace x (S j)).length = n :=
        ⟨j₀, by rw [trace_length_eq_card, hj₀, Finset.card_univ, Fintype.card_fin]⟩
      dsimp only [R]
      rw [dite_eq_left hex_len]
      have htr := trace_eq_map_finRange_of_length_eq x (S hex_len.choose) hex_len.choose_spec
      simp [htr]
    exact hS hgood
  have hcard_bad : bad.card = (2 ^ n - 1) ^ m := by
    simp only [bad, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have herase : (Finset.univ.erase (Finset.univ : Finset (Fin n))).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    rw [herase]
  have hcard_total : Fintype.card (Fin m → Finset (Fin n)) = (2 ^ n) ^ m := by
    simp [Fintype.card_finset, Fintype.card_fin]
  have hle_sum : Fintype.card (Fin m → Finset (Fin n)) ≤ good.card + bad.card := by
    have h1 : (Finset.univ \ good).card ≤ bad.card := Finset.card_le_card hsub
    have h2 : (Finset.univ \ good).card + good.card = (Finset.univ : Finset (Fin m → Finset (Fin n))).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    rw [Finset.card_univ] at h2
    omega
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → Finset (Fin n)) : ℝ) := by
    rw [hcard_total]; positivity
  have hq_eq : (bad.card : ℝ) / (Fintype.card (Fin m → Finset (Fin n)) : ℝ) = q ^ m := by
    rw [hcard_bad, hcard_total]
    dsimp only [q]
    push_cast
    rw [div_pow]
  have hreal_sum : (Fintype.card (Fin m → Finset (Fin n)) : ℝ) ≤ (good.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast hle_sum
  change (9 / 10 : ℝ) ≤ (good.card : ℝ) / (Fintype.card (Fin m → Finset (Fin n)) : ℝ)
  have hdiv : 1 - (bad.card : ℝ) / (Fintype.card (Fin m → Finset (Fin n)) : ℝ) ≤
      (good.card : ℝ) / (Fintype.card (Fin m → Finset (Fin n)) : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div htot_pos]
    linarith
  linarith [hdiv, hq_eq, hm]

/-! ### Part 2: Deterministic decoder embeds into `OAI.TraceReconstruction.SufficientBudget` -/

private def maskEquivFinset (n : ℕ) : OAI.TraceReconstruction.Mask n ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter fun i => a i = true
  invFun S := fun i => decide (i ∈ S)
  left_inv a := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

private lemma trace_maskEquivFinset {n : ℕ} (x : Fin n → Bool)
    (a : OAI.TraceReconstruction.Mask n) :
    trace x (maskEquivFinset n a) = OAI.TraceReconstruction.traceOfMask x a := by
  unfold trace OAI.TraceReconstruction.traceOfMask
  congr 2
  ext i
  simp [maskEquivFinset]

private lemma maskWeight_half {n : ℕ} (a : OAI.TraceReconstruction.Mask n) :
    OAI.TraceReconstruction.maskWeight (1 / 2 : ℝ) a = (1 / 2 : ℝ) ^ n := by
  unfold OAI.TraceReconstruction.maskWeight
  have hconst : ∀ i : Fin n, (if a i then (1 : ℝ) - 1 / 2 else 1 / 2) = 1 / 2 := by
    intro i
    cases a i <;> norm_num
  simp_rw [hconst]
  simp

private lemma prod_maskWeight_half {n m : ℕ} (a : Fin m → OAI.TraceReconstruction.Mask n) :
    (∏ j : Fin m, OAI.TraceReconstruction.maskWeight (1 / 2 : ℝ) (a j)) =
      (1 : ℝ) / (Fintype.card (Fin m → Finset (Fin n)) : ℝ) := by
  simp_rw [maskWeight_half]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Fin m → Finset (Fin n)) = (2 ^ n) ^ m := by
    simp [Fintype.card_finset, Fintype.card_fin]
  rw [hcard]
  push_cast
  rw [one_div_pow, one_div_pow]

private lemma sufficientBudget_of_decoder {n m : ℕ}
    (R : (Fin m → List Bool) → Fin n → Bool)
    (hR : ∀ x, (9 / 10 : ℝ) ≤ successProb R x) :
    OAI.TraceReconstruction.SufficientBudget n (1 / 2 : ℝ) (9 / 10 : ℝ) m := by
  let A : (Fin m → OAI.TraceReconstruction.Trace) → OAI.TraceReconstruction.Word n → ℝ :=
    fun z x => if R z = x then 1 else 0
  refine ⟨A, ?_, ?_⟩
  · constructor
    · intro z x
      dsimp only [A]
      split_ifs <;> norm_num
    · intro z
      dsimp only [A]
      simp
  · intro x
    have hEq : OAI.TraceReconstruction.reconstructionSuccess (1 / 2 : ℝ) A x = successProb R x := by
      unfold OAI.TraceReconstruction.reconstructionSuccess successProb
      simp_rw [prod_maskWeight_half]
      rw [← Finset.mul_sum]
      let e : (Fin m → OAI.TraceReconstruction.Mask n) ≃ (Fin m → Finset (Fin n)) :=
        Equiv.piCongrRight (fun _ => maskEquivFinset n)
      have hsum : (∑ a : Fin m → OAI.TraceReconstruction.Mask n,
          A (fun j => OAI.TraceReconstruction.traceOfMask x (a j)) x) =
          ((Finset.univ.filter fun (S : Fin m → Finset (Fin n)) ↦
            R (fun j ↦ trace x (S j)) = x).card : ℝ) := by
        rw [← Equiv.sum_comp e.symm]
        have hpt : ∀ S : Fin m → Finset (Fin n),
            A (fun j => OAI.TraceReconstruction.traceOfMask x ((e.symm S) j)) x =
              if R (fun j => trace x (S j)) = x then 1 else 0 := by
          intro S
          dsimp only [A]
          have htr : (fun j => OAI.TraceReconstruction.traceOfMask x ((e.symm S) j)) =
              (fun j => trace x (S j)) := by
            funext j
            have h1 := trace_maskEquivFinset x ((e.symm S) j)
            have h2 : maskEquivFinset n ((e.symm S) j) = S j :=
              (maskEquivFinset n).apply_symm_apply (S j)
            rw [h2] at h1
            exact h1.symm
          rw [htr]
        simp_rw [hpt]
        rw [Finset.sum_boole]
      rw [hsum, one_div_mul_eq_div]
    rw [hEq]
    exact hR x

private lemma sampleComplexity_le_numTraces (n : ℕ) :
    OAI.TraceReconstruction.sampleComplexity n (1 / 2 : ℝ) (9 / 10 : ℝ) ≤ (numTraces n : ℝ≥0∞) := by
  obtain ⟨R, hR⟩ := Nat.sInf_mem (numTraces_set_nonempty n)
  exact sInf_le ⟨numTraces n, sufficientBudget_of_decoder R hR, rfl⟩

/-! ### Part 3: Final Closure of `Green92.green_92.variants.chase_lower` -/

/-- Certified closure of `Green92.green_92.variants.chase_lower` (Chase 2021):
at least `c * n^(3/2) / (log n)^7` traces are required for large `n ≡ 3 (mod 4)`,
deduced from OpenAI's superpolynomial sample-complexity lower bound
`OAI.TraceReconstruction.superpolynomial_sample_complexity`. -/
theorem green_92_chase_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, n % 4 = 3 →
      c * (n : ℝ) ^ (3 / 2 : ℝ) / Real.log n ^ 7 ≤ numTraces n := by
  refine ⟨1, by norm_num, ?_⟩
  have htend := OAI.TraceReconstruction.superpolynomial_sample_complexity
    (1 / 2 : ℝ) (by norm_num) (9 / 10 : ℝ) (by norm_num) 2 (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ≥0∞) < OAI.TraceReconstruction.sampleComplexity n (1 / 2 : ℝ) (9 / 10 : ℝ) /
        ENNReal.ofReal ((n : ℝ) ^ (2 : ℝ)) :=
    htend.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ≥0∞) < ⊤))
  filter_upwards [hev1, Filter.eventually_ge_atTop 3] with n hgt hn3 _hmod
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hn_pos 2
  have hof_ne0 : ENNReal.ofReal ((n : ℝ) ^ (2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hsq_pos).ne'
  have hof_ne_top : ENNReal.ofReal ((n : ℝ) ^ (2 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle_sc : ENNReal.ofReal ((n : ℝ) ^ (2 : ℝ)) ≤
      OAI.TraceReconstruction.sampleComplexity n (1 / 2 : ℝ) (9 / 10 : ℝ) := by
    have h1 := (ENNReal.le_div_iff_mul_le (Or.inl hof_ne0) (Or.inl hof_ne_top)).mp hgt.le
    simpa using h1
  have hle_nt_enn : ENNReal.ofReal ((n : ℝ) ^ (2 : ℝ)) ≤ ENNReal.ofReal (numTraces n : ℝ) := by
    rw [ENNReal.ofReal_natCast]
    exact hle_sc.trans (sampleComplexity_le_numTraces n)
  have hsq_le_nt : (n : ℝ) ^ (2 : ℝ) ≤ (numTraces n : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hle_nt_enn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog7_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 7 := one_le_pow₀ hlog_ge1
  have hpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc 1 * (n : ℝ) ^ (3 / 2 : ℝ) / Real.log (n : ℝ) ^ 7
      = (n : ℝ) ^ (3 / 2 : ℝ) / Real.log (n : ℝ) ^ 7 := by ring
    _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) / 1 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by norm_num) hlog7_ge1
    _ = (n : ℝ) ^ (3 / 2 : ℝ) := div_one _
    _ ≤ (n : ℝ) ^ (2 : ℝ) := hpow_le
    _ ≤ (numTraces n : ℝ) := hsq_le_nt

#print axioms green_92_chase_lower

end LeanHarvest.Green92ChaseLowerBridge
