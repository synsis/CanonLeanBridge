import Mathlib

/-!
# Bridge: Erdős Problem 481 (`erdos_481`, Klarner 1982)

Proves `Erdos481.erdos_481` from `FormalConjectures/ErdosProblems/481.lean`:
given `a b : Fin r → ℕ` with `∀ i, 0 < a i` and `1 < ∑ i, (1 : ℝ) / a i`,
there exists `k : ℕ` such that `¬ ((T a b)^[k] [1]).Nodup`.

Proof outline (elementary multinomial pigeonhole):
1. `((T a b)^[k] [1])` is the list of all affine-word evaluations `evalWord a b w 1` over all
   words `w : Fin k → Fin r` (listed in lexicographic order of length `k`).
2. Group all words `w : Fin k → Fin r` by their letter-count composition `comp w : Fin r → ℕ`
   (`comp w i = #{j : Fin k | w j = i}`), which lies in the finite set `C_k` of functions
   `Fin r → Fin (k + 1)` (cardinality `(k + 1) ^ r`).
3. Summing `∏ j, (1 / a (w j))` over all `w : Fin k → Fin r` yields `S ^ k` where
   `S = ∑ i, (1 : ℝ) / a i > 1`. Since all words with the same composition `c` share the same
   weight `(∏ i, (a i : ℝ) ^ (c i))⁻¹`, pigeonhole over `C_k` yields a composition `c` whose
   fiber `W_c` satisfies `(#W_c : ℝ) ≥ (S ^ k / (k + 1) ^ r) * ∏ i, (a i : ℝ) ^ (c i)`.
4. Every word `w ∈ W_c` satisfies `evalWord a b w 1 ≤ (1 + k * B) * ∏ i, (a i) ^ (c i)`
   where `B = Finset.univ.sup b`.
5. Since `S > 1`, choosing `k` with `(k + 1) ^ r * (2 + k * B) < S ^ k` gives
   `#W_c > (1 + k * B) * ∏ i, (a i) ^ (c i) + 1`, so two distinct words in `W_c` evaluate to
   the same natural number, forcing `¬ ((T a b)^[k] [1]).Nodup`.

Axioms: strictly `[propext, Classical.choice, Quot.sound]`.
-/

open scoped Finset

namespace Erdos481

/-- Verbatim from `FormalConjectures/ErdosProblems/481.lean`. -/
def T {r : ℕ} (a b : Fin r → ℕ) (A : List ℕ) : List ℕ :=
  (List.finRange r).flatMap (fun i : Fin r => A.map (fun x : ℕ => a i * x + b i))

private def evalWord {r : ℕ} (a b : Fin r → ℕ) : ∀ {k : ℕ}, (Fin k → Fin r) → ℕ
  | 0, _ => 1
  | _ + 1, w => a (w 0) * evalWord a b (fun j ↦ w j.succ) + b (w 0)

private lemma nodup_T_iter_imp_injective {r : ℕ} (a b : Fin r → ℕ) :
    ∀ k : ℕ, ((T a b)^[k] [1]).Nodup → Function.Injective (evalWord a b (k := k)) := by
  -- First show `((T a b)^[k] [1])` has a permutation / bijection with `evalWord` on `Fin k → Fin r`
  have hmem_len : ∀ k : ℕ,
      ∃ L : List (Fin k → Fin r),
        L.Nodup ∧ (∀ w, w ∈ L) ∧ ((T a b)^[k] [1]) = L.map (evalWord a b) := by
    intro k
    induction k with
    | zero =>
        refine ⟨[Fin.elim0], by simp, fun w ↦ ?_, by simp [evalWord]⟩
        simp only [List.mem_singleton]
        ext i; exact Fin.elim0 i
    | succ k ih =>
        obtain ⟨L, hL_nodup, hL_mem, hL_eq⟩ := ih
        let consWord : Fin r → (Fin k → Fin r) → (Fin (k + 1) → Fin r) :=
          fun i w ↦ Fin.cons i w
        let L' : List (Fin (k + 1) → Fin r) :=
          (List.finRange r).flatMap fun i ↦ L.map (consWord i)
        refine ⟨L', ?_, ?_, ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun i _ ↦ hL_nodup.map fun w₁ w₂ h ↦ ?_, ?_⟩
          · funext j
            have := congrFun h j.succ
            simpa [consWord] using this
          · refine (List.nodup_finRange r).imp fun {i j} hij ↦ ?_
            intro w hw1 hw2
            rcases List.mem_map.mp hw1 with ⟨w₁, _, rfl⟩
            rcases List.mem_map.mp hw2 with ⟨w₂, _, heq⟩
            have h0 := congrFun heq 0
            simp only [consWord, Fin.cons_zero] at h0
            exact hij h0.symm
        · intro w
          rw [List.mem_flatMap]
          refine ⟨w 0, List.mem_finRange _, List.mem_map.mpr ⟨fun j ↦ w j.succ, hL_mem _, ?_⟩⟩
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [consWord]
          · intro j'; simp [consWord]
        · rw [Function.iterate_succ_apply', hL_eq, T]
          simp only [L', List.map_flatMap, List.map_map]
          congr 1
  intro k hnodup
  obtain ⟨L, hL_nodup, hL_mem, hL_eq⟩ := hmem_len k
  rw [hL_eq] at hnodup
  intro w₁ w₂ heq
  exact (List.nodup_map_iff_inj_on hL_nodup).mp hnodup w₁ (hL_mem w₁) w₂ (hL_mem w₂) heq

private lemma evalWord_le {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i) :
    ∀ {k : ℕ} (w : Fin k → Fin r),
      evalWord a b w ≤ (1 + k * Finset.univ.sup b) * ∏ j : Fin k, a (w j) := by
  intro k
  induction k with
  | zero =>
      intro w
      simp [evalWord]
  | succ k ih =>
      intro w
      set B : ℕ := Finset.univ.sup b
      set P : ℕ := ∏ j : Fin k, a (w j.succ)
      have hP_pos : 1 ≤ P := Finset.one_le_prod fun j _ ↦ ha (w j.succ)
      have ha0 : 1 ≤ a (w 0) := ha (w 0)
      have hb0 : b (w 0) ≤ B := Finset.le_sup (Finset.mem_univ (w 0))
      have hih := ih (fun j ↦ w j.succ)
      simp only [evalWord, Fin.prod_univ_succ]
      have h1 : a (w 0) * evalWord a b (fun j ↦ w j.succ) ≤
          a (w 0) * ((1 + k * B) * P) := Nat.mul_le_mul_left _ hih
      have h2 : b (w 0) ≤ a (w 0) * (B * P) := by
        calc
          b (w 0) ≤ B := hb0
          _ = 1 * (B * 1) := by ring
          _ ≤ a (w 0) * (B * P) :=
            Nat.mul_le_mul ha0 (Nat.mul_le_mul_left B hP_pos)
      calc
        a (w 0) * evalWord a b (fun j ↦ w j.succ) + b (w 0)
            ≤ a (w 0) * ((1 + k * B) * P) + a (w 0) * (B * P) := Nat.add_le_add h1 h2
        _ = (1 + (k + 1) * B) * (a (w 0) * P) := by ring

private lemma prod_word_eq_prod_comp {r k : ℕ} (a : Fin r → ℕ) (w : Fin k → Fin r) :
    ∏ j : Fin k, a (w j) = ∏ i : Fin r, (a i) ^ #(Finset.univ.filter fun j : Fin k ↦ w j = i) := by
  classical
  have hpart : (Finset.univ : Finset (Fin k)) =
      Finset.univ.biUnion (fun i : Fin r ↦ Finset.univ.filter fun j : Fin k ↦ w j = i) := by
    ext j; simp
  conv_lhs => rw [hpart]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc
      ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ w j = i), a (w j)
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin k ↦ w j = i), a i :=
            Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = (a i) ^ #(Finset.univ.filter fun j : Fin k ↦ w j = i) := Finset.prod_const _
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)

private lemma exists_large_pow_gt_poly {S : ℝ} (hS : 1 < S) (r B : ℕ) :
    ∃ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ r) * ((2 + k * B : ℕ) : ℝ) < S ^ k := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (r + 1)) / S ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (r + 1) hS
  have hC_pos : (0 : ℝ) < (2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ) := by positivity
  have hev := h1.eventually (gt_mem_nhds (inv_pos.mpr hC_pos))
  obtain ⟨k, hk1, hlt⟩ := (Filter.eventually_ge_atTop 1 |>.and hev).exists
  refine ⟨k, ?_⟩
  have hS_pos : (0 : ℝ) < S ^ k := by positivity
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hpoly1 : ((k + 1 : ℕ) : ℝ) ^ r ≤ (2 : ℝ) ^ r * (k : ℝ) ^ r := by
    rw [← mul_pow]
    gcongr
    push_cast; linarith
  have hpoly2 : ((2 + k * B : ℕ) : ℝ) ≤ ((2 + B : ℕ) : ℝ) * (k : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ (B : ℝ) := by positivity
    nlinarith
  have hprod : (((k + 1 : ℕ) : ℝ) ^ r) * ((2 + k * B : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ)) * (k : ℝ) ^ (r + 1) := by
    calc
      (((k + 1 : ℕ) : ℝ) ^ r) * ((2 + k * B : ℕ) : ℝ)
          ≤ ((2 : ℝ) ^ r * (k : ℝ) ^ r) * (((2 + B : ℕ) : ℝ) * (k : ℝ)) :=
            mul_le_mul hpoly1 hpoly2 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ)) * (k : ℝ) ^ (r + 1) := by
            rw [pow_succ]; ring
  have hlt2 : (k : ℝ) ^ (r + 1) < ((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ))⁻¹ * S ^ k :=
    (div_lt_iff₀ hS_pos).mp hlt
  have hlt3 : ((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ)) * (k : ℝ) ^ (r + 1) < S ^ k := by
    calc
      ((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ)) * (k : ℝ) ^ (r + 1)
          < ((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ)) * (((2 : ℝ) ^ r * ((2 + B : ℕ) : ℝ))⁻¹ * S ^ k) :=
            mul_lt_mul_of_pos_left hlt2 hC_pos
      _ = S ^ k := by rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
  exact lt_of_le_of_lt hprod hlt3

/--
Let $a_1,\ldots,a_r,b_1,\ldots,b_r\in \mathbb{N}$ such that $\sum_{i}\frac{1}{a_i}>1$.
If $A_1=(1)$ and $A_{i+1}=T(A_i)$, then some $A_k$ has repeated elements (Klarner 1982).
-/
theorem erdos_481 {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (hab : 1 < ∑ i, (1 : ℝ) / a i) :
    ∃ k, ¬ ((T a b)^[k] [1]).Nodup := by
  classical
  set S : ℝ := ∑ i : Fin r, (1 : ℝ) / (a i : ℝ)
  set B : ℕ := Finset.univ.sup b
  obtain ⟨k, hk_gt⟩ := exists_large_pow_gt_poly hab r B
  refine ⟨k, fun hnodup ↦ ?_⟩
  have hinj := nodup_T_iter_imp_injective a b k hnodup
  -- Map each word `w : Fin k → Fin r` to its composition `comp w : Fin r → Fin (k + 1)`
  let comp : (Fin k → Fin r) → (Fin r → Fin (k + 1)) := fun w i ↦
    ⟨#(Finset.univ.filter fun j : Fin k ↦ w j = i),
      Nat.lt_succ_of_le (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin k))⟩
  let Pcomp : (Fin r → Fin (k + 1)) → ℕ := fun c ↦ ∏ i : Fin r, (a i) ^ (c i : ℕ)
  -- Sum `1 / ∏ j, a (w j)` over all words `w : Fin k → Fin r` equals `S ^ k`
  have hsum_all :
      ∑ w : Fin k → Fin r, ((∏ j : Fin k, (a (w j) : ℝ))⁻¹) = S ^ k := by
    have h1 : S ^ k = ∏ _j : Fin k, ∑ i : Fin r, ((a i : ℝ)⁻¹) := by
      simp [S, one_div]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.prod_inv_distrib]
  -- Group by composition `c : Fin r → Fin (k + 1)`
  have hsum_fib :
      ∑ c : Fin r → Fin (k + 1),
        (#(Finset.univ.filter fun w : Fin k → Fin r ↦ comp w = c) : ℝ) / (Pcomp c : ℝ) = S ^ k := by
    rw [← hsum_all, ← Finset.sum_fiberwise_of_maps_to (g := comp)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcongr : ∀ w ∈ Finset.univ.filter (fun w : Fin k → Fin r ↦ comp w = c),
        (∏ j : Fin k, (a (w j) : ℝ))⁻¹ = (Pcomp c : ℝ)⁻¹ := fun w hw ↦ by
      have hcw : comp w = c := (Finset.mem_filter.mp hw).2
      have hprod : ∏ j : Fin k, a (w j) = Pcomp c := by
        rw [prod_word_eq_prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : (comp w i : ℕ) = (c i : ℕ) := congrArg (fun f ↦ (f i : ℕ)) hcw
        exact congrArg (a i ^ ·) hi
      have hprodR : ∏ j : Fin k, (a (w j) : ℝ) = (Pcomp c : ℝ) := by
        exact_mod_cast hprod
      rw [hprodR]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  -- If every fiber had `#W_c ≤ (1 + k * B) * Pcomp c + 1 ≤ (2 + k * B) * Pcomp c`, sum ≤ (k+1)^r * (2 + k * B)
  have hfib_ub : ∀ c : Fin r → Fin (k + 1),
      (#(Finset.univ.filter fun w : Fin k → Fin r ↦ comp w = c) : ℝ) / (Pcomp c : ℝ) ≤
        ((2 + k * B : ℕ) : ℝ) := by
    intro c
    let W := Finset.univ.filter fun w : Fin k → Fin r ↦ comp w = c
    have hP_pos : 1 ≤ Pcomp c := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (ha i)
    have hP_posR : (0 : ℝ) < (Pcomp c : ℝ) := by positivity
    have hmaps : Set.MapsTo (evalWord a b) (W : Set (Fin k → Fin r))
        (Finset.Icc 0 ((1 + k * B) * Pcomp c) : Set ℕ) := by
      intro w hw
      simp only [Finset.mem_coe, Finset.mem_Icc, Nat.zero_le, true_and]
      have hcw : comp w = c := (Finset.mem_filter.mp hw).2
      have hprod : ∏ j : Fin k, a (w j) = Pcomp c := by
        rw [prod_word_eq_prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : (comp w i : ℕ) = (c i : ℕ) := congrArg (fun f ↦ (f i : ℕ)) hcw
        exact congrArg (a i ^ ·) hi
      simpa [B, hprod] using evalWord_le a b ha w
    have hcard_le : #W ≤ #(Finset.Icc 0 ((1 + k * B) * Pcomp c)) :=
      Finset.card_le_card_of_injOn (evalWord a b) hmaps (hinj.injOn)
    have hicc : #(Finset.Icc 0 ((1 + k * B) * Pcomp c)) = (1 + k * B) * Pcomp c + 1 := by
      rw [Nat.card_Icc]; omega
    have hnat : #W ≤ (2 + k * B) * Pcomp c := by
      have : (1 + k * B) * Pcomp c + 1 ≤ (2 + k * B) * Pcomp c := by nlinarith
      omega
    rw [div_le_iff₀ hP_posR]
    exact_mod_cast hnat
  have hsum_le : S ^ k ≤ (((k + 1 : ℕ) : ℝ) ^ r) * ((2 + k * B : ℕ) : ℝ) := by
    rw [← hsum_fib]
    calc
      ∑ c : Fin r → Fin (k + 1),
          (#(Finset.univ.filter fun w : Fin k → Fin r ↦ comp w = c) : ℝ) / (Pcomp c : ℝ)
          ≤ ∑ _c : Fin r → Fin (k + 1), ((2 + k * B : ℕ) : ℝ) :=
            Finset.sum_le_sum fun c _ ↦ hfib_ub c
      _ = (Fintype.card (Fin r → Fin (k + 1)) : ℝ) * ((2 + k * B : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (((k + 1 : ℕ) : ℝ) ^ r) * ((2 + k * B : ℕ) : ℝ) := by
            simp [Fintype.card_pi]
  linarith

end Erdos481

#print axioms Erdos481.erdos_481
