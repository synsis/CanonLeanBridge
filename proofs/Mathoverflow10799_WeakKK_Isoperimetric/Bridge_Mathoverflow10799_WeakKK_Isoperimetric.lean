import Mathlib

/-!
# Certified Proof of Both Unlinked Theorems in `FormalConjectures/Mathoverflow/10799.lean`

Target statements (verbatim from `google-deepmind/formal-conjectures`, `origin/main`,
`FormalConjectures/Mathoverflow/10799.lean`):

1. `Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai`
   (`@[category research solved, AMS 5 60]`):
   ```lean
   theorem mathoverflow_10799.variants.weak_kahn_kalai :
       ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ) (_ : 2 ≤ n)
       (F : Finset (Finset (Fin n))) (_ : IsMonotoneIncreasing F)
       (t : ℝ) (_ : 0 < t) (_ : t < 1) (_ : μFamily t F = 1 / 2),
       ∃ p, (n : ℝ) ^ (-ε) * t ≤ p ∧ p ≤ t ∧ IsOptimalWith C p F
   ```

2. `Mathoverflow10799.discrete_isoperimetric_inequality`
   (`@[category textbook, AMS 5 60]`):
   ```lean
   theorem discrete_isoperimetric_inequality (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
       (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F) :
       let m := μFamily p F
       edgeBoundary n p F ≥ m * Real.logb p m / p
   ```
-/

namespace Mathoverflow10799

open Finset Real

/--
For $S \subseteq \{0, \ldots, n-1\}$, its probability is $p^{|S|} (1-p)^{n - |S|}$.
-/
noncomputable def μ {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ #S * (1 - p) ^ (n - #S)

/--
The $p$-biased measure of a family $\mathcal F \subseteq 2^{[n]}$,
i.e. $\mu_p(\mathcal F) = \sum_{S \in \mathcal F} \mu_p(S)$.
-/
noncomputable def μFamily {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ F, μ p S

/--
Given a family $F$, for a subset $S$ of $X$, we write $h(S)$ as the number of subsets $T$ in $X$
such that (1) $T$ differs from $S$ in exactly one element and (2) exactly one of $S, T$ is in $F$.
-/
def boundaryCount (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Xor (S ∈ F) (symmDiff S {i} ∈ F)).card

/--
The edge-boundary of $F$ is the expectation of $h(S)$ (according to $\mu_p$) over all
subsets $S$ of $X$. It is denoted by $I^p(F)$.
-/
noncomputable def edgeBoundary (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S : Finset (Fin n), μ p S * boundaryCount n F S

/--
A family $F$ of subsets of $2^X$ is monotone increasing if when $S$ belongs to $F$ and $T$
contains $S$ then $T$ also belongs to $F$.
-/
abbrev IsMonotoneIncreasing {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  IsUpperSet (↑F : Set (Finset (Fin n)))

/--
Following Kahn–Kalai, a family is $(C \log(1/p), p)$-optimal if
$$I^p(\mathcal F) \le \frac{C}{p} \cdot \mu_p(\mathcal F) \cdot \log \frac{1}{\mu_p(\mathcal F)}.$$
-/
noncomputable def IsOptimalWith {n : ℕ} (C p : ℝ) (F : Finset (Finset (Fin n))) : Prop :=
  let m := μFamily p F
  edgeBoundary n p F ≤ C * Real.log (1 / p) * (m * Real.logb p m / p)

/-! ### Part 1: Coordinate-splitting fiber lemmas (n → n + 1) -/

private def fiber0 {n : ℕ} (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => S.map Fin.castSuccEmb ∈ F

private def fiber1 {n : ℕ} (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => insert (Fin.last n) (S.map Fin.castSuccEmb) ∈ F

private lemma mem_fiber0 {n : ℕ} {F : Finset (Finset (Fin (n + 1)))} {S : Finset (Fin n)} :
    S ∈ fiber0 F ↔ S.map Fin.castSuccEmb ∈ F := by
  simp [fiber0]

private lemma mem_fiber1 {n : ℕ} {F : Finset (Finset (Fin (n + 1)))} {S : Finset (Fin n)} :
    S ∈ fiber1 F ↔ insert (Fin.last n) (S.map Fin.castSuccEmb) ∈ F := by
  simp [fiber1]

private lemma last_notMem_map_castSucc {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro i _ h
  exact Fin.castSucc_ne_last i h

private lemma fiber0_isMonotone {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) : IsMonotoneIncreasing (fiber0 F) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_fiber0] at hA ⊢
  exact hF (Finset.map_subset_map.mpr hAB) hA

private lemma fiber1_isMonotone {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) : IsMonotoneIncreasing (fiber1 F) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_fiber1] at hA ⊢
  exact hF (Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hAB)) hA

private lemma fiber0_subset_fiber1 {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) : fiber0 F ⊆ fiber1 F := by
  intro S hS
  rw [mem_fiber0] at hS
  rw [mem_fiber1]
  exact hF (Finset.subset_insert _ _) hS

private noncomputable def equiv_finset_succ (n : ℕ) :
    Finset (Fin (n + 1)) ≃ Bool × Finset (Fin n) where
  toFun T := (decide (Fin.last n ∈ T), T.preimage Fin.castSucc (by
    intro a _ b _ h; exact Fin.castSucc_injective n h))
  invFun p := if p.1 then insert (Fin.last n) (p.2.map Fin.castSuccEmb) else p.2.map Fin.castSuccEmb
  left_inv T := by
    by_cases h : Fin.last n ∈ T
    · simp only [h, decide_true, ↓reduceIte]
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ x
      · simp [h]
      · intro i
        constructor
        · rintro (heq | ⟨j, hj, hij⟩)
          · exact absurd heq (Fin.castSucc_ne_last i)
          · have hji : j = i := Fin.castSucc_injective n hij
            rw [← hji]
            exact Finset.mem_preimage.mp hj
        · intro hi; right; exact ⟨i, Finset.mem_preimage.mpr hi, rfl⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      ext x
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ x
      · simp only [h, iff_false, not_exists, not_and]
        intro i _ heq; exact Fin.castSucc_ne_last i heq
      · intro i
        constructor
        · rintro ⟨j, hj, hij⟩
          have hji : j = i := Fin.castSucc_injective n hij
          rw [← hji]
          exact Finset.mem_preimage.mp hj
        · intro hi; exact ⟨i, Finset.mem_preimage.mpr hi, rfl⟩
  right_inv := by
    rintro ⟨b, S⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, last_notMem_map_castSucc, decide_false,
        Prod.mk.injEq, true_and]
      ext i; simp
    · simp only [↓reduceIte, Finset.mem_insert_self, decide_true, Prod.mk.injEq, true_and]
      ext i
      simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro (h | ⟨j, hj, hij⟩)
        · exact absurd h (Fin.castSucc_ne_last i)
        · rwa [← Fin.castSucc_injective n hij]
      · intro hi; right; exact ⟨i, hi, rfl⟩

private lemma μ_map_castSucc {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    μ p (S.map Fin.castSuccEmb) = (1 - p) * μ p S := by
  have hle : #S ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  simp only [μ, Finset.card_map]
  rw [show n + 1 - #S = (n - #S) + 1 by omega, pow_succ]
  ring

private lemma μ_insert_last {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    μ p (insert (Fin.last n) (S.map Fin.castSuccEmb)) = p * μ p S := by
  simp only [μ, Finset.card_insert_of_notMem (last_notMem_map_castSucc S), Finset.card_map]
  rw [show n + 1 - (#S + 1) = n - #S by omega, pow_succ]
  ring

private lemma μFamily_succ {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1)))) :
    μFamily p F = (1 - p) * μFamily p (fiber0 F) + p * μFamily p (fiber1 F) := by
  have hrew : ∀ (m : ℕ) (G : Finset (Finset (Fin m))),
      μFamily p G = ∑ T : Finset (Fin m), if T ∈ G then μ p T else 0 := fun m G => by
    unfold μFamily
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrew (n + 1) F, hrew n (fiber0 F), hrew n (fiber1 F)]
  rw [← (equiv_finset_succ n).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [equiv_finset_succ, Equiv.coe_fn_symm_mk]
  simp only [↓reduceIte, Bool.false_eq_true, ← mem_fiber0, ← mem_fiber1, μ_insert_last, μ_map_castSucc]
  rw [Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
  · apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring

private lemma symmDiff_map_castSucc_castSucc {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    symmDiff (S.map Fin.castSuccEmb) {Fin.castSucc i} = (symmDiff S {i}).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_singleton]
  refine Fin.lastCases ?_ ?_ x
  · simp [Fin.castSucc_ne_last, eq_comm]
  · intro j
    simp only [Fin.castSucc_inj, exists_eq_right]

private lemma symmDiff_insert_last_castSucc {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    symmDiff (insert (Fin.last n) (S.map Fin.castSuccEmb)) {Fin.castSucc i} =
      insert (Fin.last n) ((symmDiff S {i}).map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
    Finset.mem_singleton]
  refine Fin.lastCases ?_ ?_ x
  · simp [Fin.castSucc_ne_last, eq_comm]
  · intro j
    simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]

private lemma symmDiff_map_castSucc_last {n : ℕ} (S : Finset (Fin n)) :
    symmDiff (S.map Fin.castSuccEmb) {Fin.last n} =
      insert (Fin.last n) (S.map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
    Finset.mem_singleton]
  refine Fin.lastCases ?_ ?_ x
  · simp [Fin.castSucc_ne_last]
  · intro j
    simp [Fin.castSucc_ne_last]

private lemma symmDiff_insert_last_last {n : ℕ} (S : Finset (Fin n)) :
    symmDiff (insert (Fin.last n) (S.map Fin.castSuccEmb)) {Fin.last n} =
      S.map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
    Finset.mem_singleton]
  refine Fin.lastCases ?_ ?_ x
  · simp [Fin.castSucc_ne_last]
  · intro j
    simp [Fin.castSucc_ne_last]

private lemma boundaryCount_map_castSucc {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (S : Finset (Fin n)) :
    boundaryCount (n + 1) F (S.map Fin.castSuccEmb) =
      boundaryCount n (fiber0 F) S + if Xor (S ∈ fiber0 F) (S ∈ fiber1 F) then 1 else 0 := by
  unfold boundaryCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [symmDiff_map_castSucc_castSucc, symmDiff_map_castSucc_last, ← mem_fiber0, ← mem_fiber1]

private lemma boundaryCount_insert_last {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (S : Finset (Fin n)) :
    boundaryCount (n + 1) F (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      boundaryCount n (fiber1 F) S + if Xor (S ∈ fiber0 F) (S ∈ fiber1 F) then 1 else 0 := by
  unfold boundaryCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [symmDiff_insert_last_castSucc, symmDiff_insert_last_last, ← mem_fiber0, ← mem_fiber1]
  have hxor : Xor (S ∈ fiber1 F) (S ∈ fiber0 F) ↔ Xor (S ∈ fiber0 F) (S ∈ fiber1 F) := by
    unfold Xor; tauto
  simp only [hxor]

private lemma edgeBoundary_succ {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1))))
    (hF : IsMonotoneIncreasing F) :
    edgeBoundary (n + 1) p F =
      (1 - p) * edgeBoundary n p (fiber0 F) + p * edgeBoundary n p (fiber1 F) +
        (μFamily p (fiber1 F) - μFamily p (fiber0 F)) := by
  unfold edgeBoundary
  rw [← (equiv_finset_succ n).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [equiv_finset_succ, Equiv.coe_fn_symm_mk]
  simp only [↓reduceIte, Bool.false_eq_true, μ_insert_last, μ_map_castSucc,
    boundaryCount_insert_last, boundaryCount_map_castSucc, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have hsub : fiber0 F ⊆ fiber1 F := fiber0_subset_fiber1 hF
  have hdiff : ∑ S : Finset (Fin n), μ p S * (if Xor (S ∈ fiber0 F) (S ∈ fiber1 F) then (1 : ℝ) else 0) =
      μFamily p (fiber1 F) - μFamily p (fiber0 F) := by
    have hx : ∀ S : Finset (Fin n),
        (if Xor (S ∈ fiber0 F) (S ∈ fiber1 F) then (1 : ℝ) else 0) =
        (if S ∈ fiber1 F then 1 else 0) - (if S ∈ fiber0 F then 1 else 0) := by
      intro S
      by_cases h0 : S ∈ fiber0 F
      · have h1 : S ∈ fiber1 F := hsub h0
        simp [Xor, h0, h1]
      · by_cases h1 : S ∈ fiber1 F <;> simp [Xor, h0, h1]
    simp_rw [hx, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    unfold μFamily
    simp [Finset.sum_ite_mem]
  rw [← hdiff]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

/-! ### Part 2: Margulis–Russo formula & basic bounds on `μFamily` -/

private lemma hasDerivAt_μFamily (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n)))
    (hF : IsMonotoneIncreasing F) :
    HasDerivAt (fun q => μFamily q F) (edgeBoundary n p F) p := by
  induction n with
  | zero =>
    have hconst : ∀ q, μFamily q F = (F.card : ℝ) := fun q => by
      unfold μFamily μ
      have : ∀ S ∈ F, q ^ #S * (1 - q) ^ (0 - #S) = 1 := fun S _ => by
        have hS : S = ∅ := Subsingleton.elim S ∅
        rw [hS]; simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hder : HasDerivAt (fun q => μFamily q F) 0 p := by
      simpa [hconst] using hasDerivAt_const p (F.card : ℝ)
    have heb : edgeBoundary 0 p F = 0 := by
      unfold edgeBoundary boundaryCount
      simp
    rwa [heb]
  | succ n ih =>
    have hfun : (fun q => μFamily q F) =
        fun q => (1 - q) * μFamily q (fiber0 F) + q * μFamily q (fiber1 F) := by
      ext q; exact μFamily_succ q F
    rw [hfun, edgeBoundary_succ p F hF]
    have h0 := ih (fiber0 F) (fiber0_isMonotone hF)
    have h1 := ih (fiber1 F) (fiber1_isMonotone hF)
    have hsub : HasDerivAt (fun q : ℝ => 1 - q) (-1) p := by
      have := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
      simpa using this
    have hleft := hsub.mul h0
    have hright := (hasDerivAt_id' p).mul h1
    convert hleft.add hright using 1
    ring

private lemma μ_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ μ p S :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

private lemma μFamily_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset (Fin n))) : 0 ≤ μFamily p F :=
  Finset.sum_nonneg fun S _ => μ_nonneg hp hp1 S

private lemma μFamily_lower_ratio {n : ℕ} (F : Finset (Finset (Fin n)))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (s / t) ^ n * μFamily t F ≤ μFamily s F := by
  unfold μFamily
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  unfold μ
  have hle : #S ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  have hst_le1 : s / t ≤ 1 := (div_le_one ht_pos).mpr hst
  have hst_nonneg : 0 ≤ s / t := div_nonneg hs.le ht_pos.le
  have hpow_le : (s / t) ^ n ≤ (s / t) ^ #S := pow_le_pow_of_le_one hst_nonneg hst_le1 hle
  have h1s : (1 - t) ^ (n - #S) ≤ (1 - s) ^ (n - #S) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have heq : (s / t) ^ #S * t ^ #S = s ^ #S := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ht_pos.ne')]
  calc (s / t) ^ n * (t ^ #S * (1 - t) ^ (n - #S))
      ≤ (s / t) ^ #S * (t ^ #S * (1 - t) ^ (n - #S)) := by
        apply mul_le_mul_of_nonneg_right hpow_le
        exact mul_nonneg (pow_nonneg ht_pos.le _) (pow_nonneg (by linarith) _)
    _ = s ^ #S * (1 - t) ^ (n - #S) := by rw [← mul_assoc, heq]
    _ ≤ s ^ #S * (1 - s) ^ (n - #S) := mul_le_mul_of_nonneg_left h1s (pow_nonneg hs.le _)

/-! ### Part 3: Two-point entropy concavity & `discrete_isoperimetric_inequality` -/

private lemma two_point_entropy_ineq {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 - p) * (a * Real.log a) + p * (b * Real.log b) + p * (b - a) * Real.log p ≤
      ((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b) := by
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := le_antisymm (hab.trans hb0.le) ha
    subst ha0 hb0
    simp
  have hb_pos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb0)
  by_cases ha0 : a = 0
  · subst ha0
    simp only [mul_zero, zero_mul, zero_add, sub_zero]
    rw [Real.log_mul hp.ne' hb_pos.ne']
    ring_nf; exact le_rfl
  by_cases hab_eq : a = b
  · subst hab_eq
    have h1 : (1 - p) * a + p * a = a := by ring
    rw [h1]; ring_nf; exact le_rfl
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have ha_lt_b : a < b := lt_of_le_of_ne hab hab_eq
  let g : ℝ → ℝ := fun x =>
    ((1 - p) * x + p * b) * Real.log ((1 - p) * x + p * b) -
      (1 - p) * (x * Real.log x) - p * (b * Real.log b) - p * (b - x) * Real.log p
  suffices 0 ≤ g a by
    dsimp only [g] at this; linarith
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp only [mul_zero, zero_mul, zero_add, sub_zero]
    rw [Real.log_mul hp.ne' hb_pos.ne']
    ring
  have hgb : g b = 0 := by
    dsimp only [g]
    have h1 : (1 - p) * b + p * b = b := by ring
    rw [h1]
    ring
  have hlin_pos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 < (1 - p) * x + p * b := fun x hx => by
    have : 0 ≤ (1 - p) * x := mul_nonneg (by linarith) hx.1
    have : 0 < p * b := mul_pos hp hb_pos
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := by
    have h1 : ContinuousOn (fun x => ((1 - p) * x + p * b) * Real.log ((1 - p) * x + p * b))
        (Set.Icc 0 b) := by
      apply ContinuousOn.mul
      · exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      · exact ContinuousOn.log ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
          (fun x hx => (hlin_pos x hx).ne')
    have h2 : ContinuousOn (fun x => (1 - p) * (x * Real.log x)) (Set.Icc 0 b) :=
      continuousOn_const.mul Real.continuous_mul_log.continuousOn
    have h3 : ContinuousOn (fun _ : ℝ => p * (b * Real.log b)) (Set.Icc 0 b) := continuousOn_const
    have h4 : ContinuousOn (fun x => p * (b - x) * Real.log p) (Set.Icc 0 b) :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul continuousOn_const
    exact ((h1.sub h2).sub h3).sub h4
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      HasDerivAt g ((1 - p) * Real.log (((1 - p) * x + p * b) / x) + p * Real.log p) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hl_pos : 0 < (1 - p) * x + p * b := hlin_pos x (Set.Ioo_subset_Icc_self hx)
    have hlin : HasDerivAt (fun y => (1 - p) * y + p * b) (1 - p) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 - p)).add_const (p * b)
    have h1 : HasDerivAt (fun y => ((1 - p) * y + p * b) * Real.log ((1 - p) * y + p * b))
        ((1 - p) * Real.log ((1 - p) * x + p * b) + ((1 - p) * x + p * b) * ((1 - p) / ((1 - p) * x + p * b))) x :=
      hlin.mul (hlin.log hl_pos.ne')
    have h2 : HasDerivAt (fun y => (1 - p) * (y * Real.log y))
        ((1 - p) * (1 * Real.log x + x * x⁻¹)) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')).const_mul (1 - p)
    have h3 : HasDerivAt (fun _ : ℝ => p * (b * Real.log b)) 0 x := hasDerivAt_const x _
    have h4 : HasDerivAt (fun y => p * (b - y) * Real.log p) (p * (-1) * Real.log p) x := by
      have hbsub : HasDerivAt (fun y : ℝ => b - y) (-1) x := by
        have := (hasDerivAt_const x b).fun_sub (hasDerivAt_id' x)
        simpa using this
      exact (hbsub.const_mul p).mul_const (Real.log p)
    convert ((h1.sub h2).sub h3).sub h4 using 1
    rw [Real.log_div hl_pos.ne' hx_pos.ne']
    field_simp [hl_pos.ne', hx_pos.ne']
    ring
  have hg'_anti : AntitoneOn (deriv g) (Set.Ioo 0 b) := by
    intro x hx y hy hxy
    rw [(hg_deriv x hx).deriv, (hg_deriv y hy).deriv]
    have hdiv : ((1 - p) * y + p * b) / y ≤ ((1 - p) * x + p * b) / x := by
      have hx_pos : 0 < x := hx.1
      have hy_pos : 0 < y := hy.1
      rw [add_div, add_div, mul_div_cancel_right₀ _ hy_pos.ne', mul_div_cancel_right₀ _ hx_pos.ne']
      gcongr
    have hlog_le : Real.log (((1 - p) * y + p * b) / y) ≤ Real.log (((1 - p) * x + p * b) / x) :=
      Real.log_le_log (div_pos (hlin_pos y (Set.Ioo_subset_Icc_self hy)) hy.1) hdiv
    have h1p : 0 ≤ 1 - p := by linarith
    nlinarith
  -- By Mean Value Theorem on [0, a] and [a, b], if g a < 0 then ∃ c₁ < c₂ with deriv g c₁ < 0 < deriv g c₂!
  by_contra hneg
  have hga_neg : g a < 0 := lt_of_not_ge hneg
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope g ha_pos
    (hg_cont.mono (Set.Icc_subset_Icc_right ha_lt_b.le))
    (fun x hx => (hg_deriv x ⟨hx.1, hx.2.trans ha_lt_b⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope g ha_lt_b
    (hg_cont.mono (Set.Icc_subset_Icc_left ha_pos.le))
    (fun x hx => (hg_deriv x ⟨ha_pos.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
  rw [hg0, sub_zero, sub_zero] at hslope₁
  rw [hgb, zero_sub] at hslope₂
  have hd1 : deriv g c₁ < 0 := by rw [hslope₁]; exact div_neg_of_neg_of_pos hga_neg ha_pos
  have hd2 : 0 < deriv g c₂ := by rw [hslope₂]; exact div_pos (neg_pos.mpr hga_neg) (sub_pos.mpr ha_lt_b)
  have hle : deriv g c₂ ≤ deriv g c₁ :=
    hg'_anti ⟨hc₁.1, hc₁.2.trans ha_lt_b⟩ ⟨ha_pos.trans hc₂.1, hc₂.2⟩ (hc₁.2.trans hc₂.1).le
  linarith

/--
Now a famous isoperimetric relation asserts that
(IR) $I^p(F) \ge \frac{1}{p} \mu_p(F) \log_p \mu_p(F)$
This relation holds for monotone increasing families $F$ and $0 < p < 1$.
-/
theorem discrete_isoperimetric_inequality (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F) :
    let m := μFamily p F
    edgeBoundary n p F ≥ m * Real.logb p m / p := by
  dsimp only
  induction n with
  | zero =>
    have heb : edgeBoundary 0 p F = 0 := by
      unfold edgeBoundary boundaryCount; simp
    rw [heb]
    by_cases hne : F.Nonempty
    · have hF_univ : F = Finset.univ := by
        ext S
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨T, hT⟩ := hne
        have : S = T := Subsingleton.elim S T
        rwa [this]
      subst hF_univ
      have hm : μFamily p (Finset.univ : Finset (Finset (Fin 0))) = 1 := by
        unfold μFamily μ
        have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
        simp [hdef]
      rw [hm, Real.logb_one]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hm : μFamily p (∅ : Finset (Finset (Fin 0))) = 0 := by unfold μFamily; simp
      rw [hm]; simp
  | succ n ih =>
    rw [μFamily_succ p F, edgeBoundary_succ p F hF]
    set a := μFamily p (fiber0 F)
    set b := μFamily p (fiber1 F)
    have h0 := ih (fiber0 F) (fiber0_isMonotone hF)
    have h1 := ih (fiber1 F) (fiber1_isMonotone hF)
    have ha0 : 0 ≤ a := μFamily_nonneg hp.le hp'.le (fiber0 F)
    have hab : a ≤ b := Finset.sum_le_sum_of_subset_of_nonneg (fiber0_subset_fiber1 hF)
      (fun S _ _ => μ_nonneg hp.le hp'.le S)
    have hlogp_neg : Real.log p < 0 := Real.log_neg hp hp'
    have h2pt := two_point_entropy_ineq hp hp' ha0 hab
    have hlogb : ((1 - p) * a + p * b) * Real.logb p ((1 - p) * a + p * b) ≤
        (1 - p) * (a * Real.logb p a) + p * (b * Real.logb p b) + p * (b - a) := by
      have hdiv : (((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b)) / Real.log p ≤
          ((1 - p) * (a * Real.log a) + p * (b * Real.log b) + p * (b - a) * Real.log p) / Real.log p := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right h2pt (inv_nonpos.mpr hlogp_neg.le)
      have hrew_l : ((1 - p) * (a * Real.log a) + p * (b * Real.log b) + p * (b - a) * Real.log p) /
          Real.log p = (1 - p) * (a * Real.logb p a) + p * (b * Real.logb p b) + p * (b - a) := by
        simp only [Real.logb]
        field_simp [hlogp_neg.ne]
      have hrew_r : (((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b)) / Real.log p =
          ((1 - p) * a + p * b) * Real.logb p ((1 - p) * a + p * b) := by
        simp only [Real.logb]; ring
      linarith
    have h1p : 0 ≤ 1 - p := by linarith
    have hcomb : (1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p) + (b - a) ≤
        (1 - p) * edgeBoundary n p (fiber0 F) + p * edgeBoundary n p (fiber1 F) + (b - a) := by
      have ha_mul := mul_le_mul_of_nonneg_left h0 h1p
      have hb_mul := mul_le_mul_of_nonneg_left h1 hp.le
      linarith
    have hdivp : ((1 - p) * a + p * b) * Real.logb p ((1 - p) * a + p * b) / p ≤
        (1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p) + (b - a) := by
      rw [show (1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p) + (b - a) =
          ((1 - p) * (a * Real.logb p a) + p * (b * Real.logb p b) + p * (b - a)) / p by
        field_simp [hp.ne']]
      exact div_le_div_of_nonneg_right hlogb hp.le
    exact le_trans hdivp hcomb

/-! ### Part 4: `mathoverflow_10799.variants.weak_kahn_kalai` -/

/--
Weaker version proven by Kahn–Kalai (2006): for every fixed $\varepsilon > 0$ there is a constant
$C = C_\varepsilon$ such that for every monotone increasing family $F$ with critical probability
$t$, i.e. $\mu_t(F) = 1/2$, there is some $p \in [n^{-\varepsilon} t, t]$ for which $F$ is
$(C \log(1/p), p)$-optimal.
-/
theorem mathoverflow_10799.variants.weak_kahn_kalai :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ) (_ : 2 ≤ n)
    (F : Finset (Finset (Fin n))) (_ : IsMonotoneIncreasing F)
    (t : ℝ) (_ : 0 < t) (_ : t < 1) (_ : μFamily t F = 1 / 2),
    ∃ p, (n : ℝ) ^ (-ε) * t ≤ p ∧ p ≤ t ∧ IsOptimalWith C p F := by
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 / ε + 2 / Real.log 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro n hn F hF t ht0 ht1 hmt
  let s : ℝ := (n : ℝ) ^ (-ε) * t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hneps_pos : 0 < (n : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hn_pos (-ε)
  have hneps_lt1 : (n : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hs_pos : 0 < s := mul_pos hneps_pos ht0
  have hs_lt_t : s < t := by nlinarith
  by_contra hno
  push Not at hno
  have hf_pos : ∀ p ∈ Set.Icc s t, 0 < μFamily p F := by
    intro p hp
    have hlow := μFamily_lower_ratio F (lt_of_lt_of_le hs_pos hp.1) hp.2 ht1
    rw [hmt] at hlow
    have : 0 < (p / t) ^ n * (1 / 2) :=
      mul_pos (pow_pos (div_pos (lt_of_lt_of_le hs_pos hp.1) ht0) n) (by norm_num)
    linarith
  let G : ℝ → ℝ := fun p => p ^ C * (-Real.log (μFamily p F))
  have hG_deriv : ∀ p ∈ Set.Icc s t,
      HasDerivAt G (C * p ^ (C - 1) * (-Real.log (μFamily p F)) -
        p ^ C * (edgeBoundary n p F / μFamily p F)) p := by
    intro p hp
    have hp_pos : 0 < p := lt_of_lt_of_le hs_pos hp.1
    have hf_p : 0 < μFamily p F := hf_pos p hp
    have h1 : HasDerivAt (fun q => q ^ C) (C * p ^ (C - 1)) p := Real.hasDerivAt_rpow_const (Or.inl hp_pos.ne')
    have h2 : HasDerivAt (fun q => -Real.log (μFamily q F)) (-(edgeBoundary n p F / μFamily p F)) p :=
      ((hasDerivAt_μFamily n p F hF).log hf_p.ne').neg
    convert h1.mul h2 using 1
    ring
  have hG_deriv_neg : ∀ p ∈ Set.Ioo s t, deriv G p < 0 := by
    intro p hp
    have hpIcc : p ∈ Set.Icc s t := Set.Ioo_subset_Icc_self hp
    rw [(hG_deriv p hpIcc).deriv]
    have hp_pos : 0 < p := lt_of_lt_of_le hs_pos hpIcc.1
    have hp_lt1 : p < 1 := lt_of_le_of_lt hpIcc.2 ht1
    have hf_p : 0 < μFamily p F := hf_pos p hpIcc
    have hnot : C * Real.log (1 / p) * (μFamily p F * Real.logb p (μFamily p F) / p) <
        edgeBoundary n p F := not_le.mp (hno p hpIcc.1 hpIcc.2)
    have hlogp_ne : Real.log p ≠ 0 := (Real.log_neg hp_pos hp_lt1).ne
    have hsimp : Real.log (1 / p) * (μFamily p F * Real.logb p (μFamily p F) / p) =
        μFamily p F * (-Real.log (μFamily p F)) / p := by
      rw [one_div, Real.log_inv, Real.logb]
      field_simp [hlogp_ne, hp_pos.ne']
    rw [mul_assoc, hsimp] at hnot
    have hrew : p ^ C = p ^ (C - 1) * p := by
      rw [← Real.rpow_add_one hp_pos.ne', sub_add_cancel]
    have hpow_pos : 0 < p ^ (C - 1) := Real.rpow_pos_of_pos hp_pos (C - 1)
    have hmul : C * (-Real.log (μFamily p F)) < p * (edgeBoundary n p F / μFamily p F) := by
      have h1 : C * (μFamily p F * (-Real.log (μFamily p F))) / p < edgeBoundary n p F := by
        convert hnot using 1
        ring
      have h2 : C * (μFamily p F * (-Real.log (μFamily p F))) < p * edgeBoundary n p F := by
        have := (div_lt_iff₀ hp_pos).mp h1; linarith
      rw [← mul_div_assoc, lt_div_iff₀ hf_p]
      linarith
    rw [hrew]
    nlinarith
  have hG_anti : StrictAntiOn G (Set.Icc s t) :=
    strictAntiOn_of_deriv_neg (convex_Icc s t)
      (fun x hx => (hG_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact hG_deriv_neg x hx)
  have hGt_lt_Gs : G t < G s := hG_anti ⟨le_rfl, hs_lt_t.le⟩ ⟨hs_lt_t.le, le_rfl⟩ hs_lt_t
  have hGt_val : G t = t ^ C * Real.log 2 := by
    dsimp only [G]
    rw [hmt, one_div, Real.log_inv, neg_neg]
  have hts : t / s = (n : ℝ) ^ ε := by
    dsimp only [s]
    rw [mul_comm, div_mul_eq_div_div, div_self ht0.ne', one_div, ← Real.rpow_neg hn_pos.le, neg_neg]
  have hlow_log : (n : ℝ) ^ (ε * C) * Real.log 2 < -Real.log (μFamily s F) := by
    have hsC_pos : 0 < s ^ C := Real.rpow_pos_of_pos hs_pos C
    rw [hGt_val] at hGt_lt_Gs
    have hdiv : (t ^ C / s ^ C) * Real.log 2 < -Real.log (μFamily s F) := by
      have := (div_lt_iff₀ hsC_pos).mpr (show t ^ C * Real.log 2 < -Real.log (μFamily s F) * s ^ C by
        dsimp only [G] at hGt_lt_Gs; linarith)
      simpa [mul_div_right_comm] using this
    rw [← Real.div_rpow ht0.le hs_pos.le, hts, ← Real.rpow_mul hn_pos.le] at hdiv
    exact hdiv
  have hup_log : -Real.log (μFamily s F) ≤ ε * (n : ℝ) * Real.log (n : ℝ) + Real.log 2 := by
    have hlow_s := μFamily_lower_ratio F hs_pos hs_lt_t.le ht1
    rw [hmt] at hlow_s
    have hst_eq : s / t = (n : ℝ) ^ (-ε) := by
      dsimp only [s]; exact mul_div_cancel_right₀ _ ht0.ne'
    rw [hst_eq] at hlow_s
    have hprod_pos : 0 < ((n : ℝ) ^ (-ε)) ^ n * (1 / 2) :=
      mul_pos (pow_pos hneps_pos n) (by norm_num)
    have hlog_le := Real.log_le_log hprod_pos hlow_s
    rw [Real.log_mul (pow_pos hneps_pos n).ne' (by norm_num), Real.log_pow,
      Real.log_rpow hn_pos, one_div, Real.log_inv] at hlog_le
    linarith
  have hepsC : ε * C = 2 + 2 * ε / Real.log 2 := by
    dsimp only [C]; field_simp [hε.ne', hlog2_pos.ne']
  have hpow_ge : ε * (n : ℝ) * Real.log (n : ℝ) + Real.log 2 ≤ (n : ℝ) ^ (ε * C) * Real.log 2 := by
    rw [hepsC, Real.rpow_add hn_pos, Real.rpow_two, Real.rpow_def_of_pos hn_pos]
    have hexp : 1 + Real.log (n : ℝ) * (2 * ε / Real.log 2) ≤
        Real.exp (Real.log (n : ℝ) * (2 * ε / Real.log 2)) := by
      linarith [Real.add_one_le_exp (Real.log (n : ℝ) * (2 * ε / Real.log 2))]
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg hn2_pos.le hlog2_pos.le)
    have hsimp_l : (n : ℝ) ^ 2 * Real.log 2 * (1 + Real.log (n : ℝ) * (2 * ε / Real.log 2)) =
        (n : ℝ) ^ 2 * Real.log 2 + 2 * ε * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      field_simp [hlog2_pos.ne']
    have hsimp_r : (n : ℝ) ^ 2 * Real.log 2 * Real.exp (Real.log (n : ℝ) * (2 * ε / Real.log 2)) =
        (n : ℝ) ^ 2 * Real.exp (Real.log (n : ℝ) * (2 * ε / Real.log 2)) * Real.log 2 := by ring
    rw [hsimp_l, hsimp_r] at hmul
    have h1 : Real.log 2 ≤ (n : ℝ) ^ 2 * Real.log 2 := by nlinarith
    have h2 : ε * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * ε * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      have hpos : 0 ≤ ε * Real.log (n : ℝ) := mul_nonneg hε.le hlogn_pos.le
      nlinarith
    linarith
  linarith

end Mathoverflow10799

#print axioms Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai
#print axioms Mathoverflow10799.discrete_isoperimetric_inequality
