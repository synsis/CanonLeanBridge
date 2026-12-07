import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pure-Mathlib Bridge for `FormalConjectures/GreensOpenProblems/27.lean` (`green_27.variants.previous_lower`)

Closes `Green27.green_27.variants.previous_lower` (**Straus 1976 [St76]**, $\log p \ll m(p)$ for
sets $A \subset \mathbb{Z}/p\mathbb{Z}$ with $|A| \ge 2$ and no unique sum):
1. **Hadamard's determinant inequality** (`sq_det_le_prod_row_sum_sq`): proved cleanly by induction
   via the Schur complement for symmetric positive semidefinite matrices $G = B B^\top$.
2. **Minimal-set linear system**: let $A = \{a_0, \dots, a_{k-1}\} \subset \mathbb{Z}/p\mathbb{Z}$
   be a minimal subset of size $k \ge 2$ with `HasNoUniqueRepresentation A`. For each pair
   $(i, j) \in \mathrm{Fin}\ k \times \mathrm{Fin}\ k$, pick $(r, s)$ with
   $a_i + a_j = a_r + a_s$ and $\{r, s\} \ne \{i, j\}$, giving an integer row $v_{i,j}$ with zero
   sum, $\sum_t (v_{i,j})_t^2 \le 8$, and $v_{i,j} \cdot a \equiv 0 \pmod p$.
3. **One-dimensional rational kernel**: any non-constant rational solution $y \in \mathbb{Q}^k$
   yields a proper subset $I_{\max} = \{t : y_t = \max y\}$ of size $\ge 2$ whose image in $A$ still
   has no unique sum, contradicting minimality of $A$.
4. **Determinant divisibility**: deleting column $0$ leaves rank $k - 1$ over $\mathbb{Q}$, so
   $k - 1$ linearly independent rows form a $(k - 1) \times (k - 1)$ integer matrix $B$ with
   $\det B \ne 0$ and $B (a_1 - a_0, \dots, a_{k-1} - a_0)^\top \equiv 0 \pmod p$. Multiplying by
   $B.\mathrm{adjugate}$ gives $p \mid \det B$, whence $p^2 \le (\det B)^2 \le 8^{k - 1} \le 9^k$
   and $\log p \le k \log 3$.
-/

open Asymptotics Filter Set Matrix

namespace BridgeGreen27Lower

/-! ### Verbatim definitions from `FormalConjecturesForMathlib` and `GreensOpenProblems/27.lean` -/

def allUniqueSums {α : Type*} [AddCommMonoid α] (A : Set α) : Set α :=
  { n | ∃ p : α × α, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ = n → (a₁ = p.1 ∧ a₂ = p.2) ∨ (a₁ = p.2 ∧ a₂ = p.1) }

def HasNoUniqueRepresentation {α : Type*} [AddCommMonoid α] (A : Finset α) : Prop :=
  allUniqueSums (A : Set α) = ∅

namespace Green27

noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

/-! ### 1. Hadamard's inequality via Schur complement for symmetric PSD matrices -/

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma psd_det_nonneg_and_le_prod_diag :
    ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
      G.IsSymm →
      (∀ x : Fin n → ℝ, 0 ≤ dotProduct x (G.mulVec x)) →
      0 ≤ G.det ∧ G.det ≤ ∏ i : Fin n, G i i := by
  intro n
  induction n with
  | zero =>
    intro G _ _
    simp
  | succ n ih =>
    intro G hsymm hpsd
    have hdiag_nn : ∀ i : Fin (n + 1), 0 ≤ G i i := by
      intro i
      have h := hpsd (Pi.single i 1)
      have hval : dotProduct (Pi.single i (1 : ℝ)) (G.mulVec (Pi.single i 1)) = G i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      linarith
    by_cases hG0 : G 0 0 = 0
    · -- Row 0 must be identically zero by Cauchy–Schwarz for PSD forms
      have hrow0 : ∀ j : Fin (n + 1), G 0 j = 0 := by
        intro j
        by_contra hne
        let t : ℝ := -(G j j + 1) / (2 * G 0 j)
        let x : Fin (n + 1) → ℝ := t • Pi.single 0 1 + Pi.single j 1
        have hx := hpsd x
        have hval : dotProduct x (G.mulVec x) =
            t ^ 2 * G 0 0 + 2 * t * G 0 j + G j j := by
          have hsym0j : G j 0 = G 0 j := by
            have := congrFun (congrFun hsymm.eq 0) j
            simpa [Matrix.transpose_apply] using this
          simp only [x, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, mul_ite, mul_zero]
          have hsum1 : ∀ a : Fin (n + 1),
              ∑ b : Fin (n + 1), G a b * ((if b = 0 then t * 1 else 0) + (if b = j then 1 else 0)) =
              t * G a 0 + G a j := by
            intro a
            have hite : ∀ b : Fin (n + 1),
                G a b * ((if b = 0 then t * 1 else 0) + (if b = j then 1 else 0)) =
                (if b = 0 then t * G a 0 else 0) + (if b = j then G a j else 0) := by
              intro b; split_ifs with h1 h2 <;> subst_vars <;> ring
            simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hmul : ∀ a : Fin (n + 1),
              ((if a = 0 then t * 1 else 0) + (if a = j then 1 else 0)) *
                (∑ b : Fin (n + 1), G a b * ((if b = 0 then t * 1 else 0) + (if b = j then 1 else 0))) =
              (if a = 0 then t * (t * G 0 0 + G 0 j) else 0) +
                (if a = j then (t * G j 0 + G j j) else 0) := by
            intro a
            rw [hsum1 a]
            split_ifs with h1 h2 <;> subst_vars <;> ring
          simp_rw [hmul]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym0j]
          ring
        rw [hval, hG0] at hx
        have hcalc : t ^ 2 * 0 + 2 * t * G 0 j + G j j = -1 := by
          dsimp only [t]
          field_simp [hne]
          ring
        linarith
      have hdet0 : G.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      rw [hdet0]
      exact ⟨le_rfl, Finset.prod_nonneg fun i _ => hdiag_nn i⟩
    · have hG0_pos : 0 < G 0 0 := lt_of_le_of_ne (hdiag_nn 0) (Ne.symm hG0)
      let c : Fin n → ℝ := fun i => G i.succ 0 / G 0 0
      -- Schur complement S
      let S : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0
      have hS_symm : S.IsSymm := by
        ext i j
        have h1 : G j.succ i.succ = G i.succ j.succ := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq i.succ) j.succ
        have h2 : G j.succ 0 = G 0 j.succ := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 0) j.succ
        have h3 : G 0 i.succ = G i.succ 0 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq i.succ) 0
        simp only [Matrix.transpose_apply, S, Matrix.of_apply, h1, h2, h3]
        ring
      have hS_psd : ∀ y : Fin n → ℝ, 0 ≤ dotProduct y (S.mulVec y) := by
        intro y
        let a : ℝ := -(∑ i : Fin n, G 0 i.succ * y i) / G 0 0
        let x : Fin (n + 1) → ℝ := Fin.cons a y
        have hx := hpsd x
        have heq : dotProduct x (G.mulVec x) = dotProduct y (S.mulVec y) := by
          have hsym0 : ∀ i : Fin n, G i.succ 0 = G 0 i.succ := fun i => by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 0) i.succ
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
          have hquad : a * (G 0 0 * a + ∑ j : Fin n, G 0 j.succ * y j) +
              ∑ i : Fin n, y i * (G i.succ 0 * a + ∑ j : Fin n, G i.succ j.succ * y j) =
              ∑ i : Fin n, y i * ∑ j : Fin n, S i j * y j := by
            set U : ℝ := ∑ i : Fin n, G 0 i.succ * y i
            have haU : G 0 0 * a = -U := by
              have ha_eq : a = -U / G 0 0 := rfl
              rw [ha_eq]; field_simp [hG0]
            have h1 : a * (G 0 0 * a + U) = 0 := by rw [haU]; ring
            have h2 : ∑ i : Fin n, y i * (G i.succ 0 * a + ∑ j : Fin n, G i.succ j.succ * y j) =
                a * U + ∑ i : Fin n, y i * ∑ j : Fin n, G i.succ j.succ * y j := by
              have hsplit : ∀ i : Fin n,
                  y i * (G i.succ 0 * a + ∑ j : Fin n, G i.succ j.succ * y j) =
                  a * (G 0 i.succ * y i) + y i * ∑ j : Fin n, G i.succ j.succ * y j := by
                intro i; rw [hsym0 i]; ring
              simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
              rfl
            have h3 : ∑ i : Fin n, y i * ∑ j : Fin n, S i j * y j =
                (∑ i : Fin n, y i * ∑ j : Fin n, G i.succ j.succ * y j) - U ^ 2 / G 0 0 := by
              have hrow : ∀ i : Fin n,
                  y i * ∑ j : Fin n, S i j * y j =
                  y i * ∑ j : Fin n, G i.succ j.succ * y j -
                    (G 0 i.succ * y i / G 0 0) * U := by
                intro i
                have hinner : ∑ j : Fin n, S i j * y j =
                    (∑ j : Fin n, G i.succ j.succ * y j) - (G 0 i.succ / G 0 0) * U := by
                  simp only [S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, hsym0 i]
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                rw [hinner]; ring
              simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul]
              congr 1
              have hUdiv : ∑ i : Fin n, G 0 i.succ * y i / G 0 0 = U / G 0 0 := by
                simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
                rfl
              rw [hUdiv]; ring
            rw [h1, zero_add, h2, h3]
            have ha_eq : a = -U / G 0 0 := rfl
            rw [ha_eq]
            field_simp [hG0]; ring
          exact hquad
        linarith
      let L' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j =>
          Fin.cases
            (Fin.cases 1 (fun _ => 0) j)
            (fun i' => Fin.cases (-c i') (fun j' => if i' = j' then 1 else 0) j)
            i
      have hL'_tri : L'.IsLowerTriangular := by
        intro i j hij
        change i < j at hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact (lt_irrefl 0 hij).elim
          · intro _; simp [L']
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact (not_lt_of_ge (Fin.zero_le _) hij).elim
          · intro hij
            have hne : i' ≠ j' := by
              intro heq; subst heq; exact lt_irrefl _ hij
            simp [L', hne]
      have hL'_det : L'.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L' hL'_tri]
        refine Finset.prod_eq_one fun i _ => ?_
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [L']
        · simp [L']
      let M := L' * G
      have hM_col0 : ∀ i : Fin n, M i.succ 0 = 0 := by
        intro i
        simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, L', Matrix.of_apply,
          Fin.cases_succ, Fin.cases_zero]
        have hsum : ∑ x : Fin n, (if i = x then (1 : ℝ) else 0) * G x.succ 0 = G i.succ 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum]
        dsimp only [c]; field_simp [hG0]; ring
      have hM_00 : M 0 0 = G 0 0 := by
        simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, L', Matrix.of_apply,
          Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      have hM_sub : M.submatrix Fin.succ Fin.succ = S := by
        ext i j
        simp only [Matrix.submatrix_apply, M, Matrix.mul_apply, Fin.sum_univ_succ, L',
          Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, S]
        have hsum : ∑ x : Fin n, (if i = x then (1 : ℝ) else 0) * G x.succ j.succ = G i.succ j.succ := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum]
        dsimp only [c]; ring
      have hdet_eq : G.det = G 0 0 * S.det := by
        have h1 : M.det = G.det := by rw [Matrix.det_mul, hL'_det, one_mul]
        rw [← h1, Matrix.det_succ_column_zero]
        rw [Fin.sum_univ_succ]
        have hrest : ∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) * M i.succ 0 *
            (M.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => by rw [hM_col0 i]; ring
        rw [hrest, add_zero, hM_00]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM_sub]
      obtain ⟨hS_nn, hS_le⟩ := ih S hS_symm hS_psd
      have hS_diag_nn : ∀ i : Fin n, 0 ≤ S i i := fun i => by
        have h := hS_psd (Pi.single i 1)
        have hval : dotProduct (Pi.single i (1 : ℝ)) (S.mulVec (Pi.single i 1)) = S i i := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        linarith
      have hS_diag_le : ∀ i : Fin n, S i i ≤ G i.succ i.succ := fun i => by
        have hsym0 : G 0 i.succ = G i.succ 0 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq i.succ) 0
        simp only [S, Matrix.of_apply, hsym0]
        have hsq : 0 ≤ G i.succ 0 * G i.succ 0 / G 0 0 := div_nonneg (mul_self_nonneg _) hG0_pos.le
        linarith
      have hprod_le : ∏ i : Fin n, S i i ≤ ∏ i : Fin n, G i.succ i.succ :=
        finset_prod_le_prod_of_nonneg Finset.univ (fun i _ => hS_diag_nn i) (fun i _ => hS_diag_le i)
      refine ⟨by rw [hdet_eq]; positivity, ?_⟩
      rw [hdet_eq, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left (hS_le.trans hprod_le) hG0_pos.le

/-- **Hadamard's determinant inequality**: `(det B)^2 ≤ ∏ i, ∑ j, (B i j)^2`. -/
private lemma sq_det_le_prod_row_sum_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    B.det ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, B i j ^ 2 := by
  let G : Matrix (Fin n) (Fin n) ℝ := B * Bᵀ
  have hsymm : G.IsSymm := by
    ext i j
    simp [G, Matrix.mul_apply, mul_comm]
  have hpsd : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (G.mulVec x) := by
    intro x
    have h1 : dotProduct x (G.mulVec x) = ∑ j : Fin n, (Bᵀ.mulVec x j) ^ 2 := by
      dsimp only [G]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hdetG : G.det = B.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hdiag : ∀ i : Fin n, G i i = ∑ j : Fin n, B i j ^ 2 := fun i => by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hle := (psd_det_nonneg_and_le_prod_diag n G hsymm hpsd).2
  simpa [hdetG, hdiag] using hle

/-! ### 2. Straus's theorem: `p ≤ 3^k` for any minimal `A ⊆ ZMod p` with no unique sum -/

private lemma card_ge_log_div_log_three {p : ℕ} (hp : p.Prime) (_hp3 : 3 ≤ p)
    (A : Finset (ZMod p)) (hA2 : 2 ≤ A.card) (hAno : HasNoUniqueRepresentation A) :
    Real.log (p : ℝ) / Real.log 3 ≤ (A.card : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Pass to a minimal subset M ⊆ ZMod p with 2 ≤ M.card and HasNoUniqueRepresentation M
  let P : ℕ → Prop := fun k => ∃ M : Finset (ZMod p), M.card = k ∧ 2 ≤ k ∧ HasNoUniqueRepresentation M
  have hP_ex : ∃ k, P k := ⟨A.card, A, rfl, hA2, hAno⟩
  classical
  let k : ℕ := Nat.find hP_ex
  obtain ⟨M, hM_card, hk2, hM_no⟩ := Nat.find_spec hP_ex
  have hk_le_A : k ≤ A.card := Nat.find_min' hP_ex ⟨A, rfl, hA2, hAno⟩
  have hM_min : ∀ B : Finset (ZMod p), B.card < k → 2 ≤ B.card → ¬ HasNoUniqueRepresentation B := by
    intro B hBk hB2 hBno
    exact Nat.find_min hP_ex hBk ⟨B, rfl, hB2, hBno⟩
  -- Enumerate M via an equivalence Fin k ≃ M
  let e : Fin k ≃ {x : ZMod p // x ∈ M} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM_card])).symm
  let a : Fin k → ZMod p := fun i => (e i).1
  have ha_mem : ∀ i : Fin k, a i ∈ M := fun i => (e i).2
  have ha_inj : Function.Injective a := fun i j hij => e.injective (Subtype.ext hij)
  -- For every (i, j) : Fin k × Fin k, pick another pair (r, s) with a i + a j = a r + a s
  have hpair : ∀ q : Fin k × Fin k, ∃ rs : Fin k × Fin k,
      a q.1 + a q.2 = a rs.1 + a rs.2 ∧
      ¬ ((rs.1 = q.1 ∧ rs.2 = q.2) ∨ (rs.1 = q.2 ∧ rs.2 = q.1)) := by
    intro ⟨i, j⟩
    have hnot : a i + a j ∉ allUniqueSums (M : Set (ZMod p)) := by
      rw [hM_no]; exact Set.notMem_empty _
    unfold allUniqueSums at hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_forall] at hnot
    have h1 := hnot (a i, a j) (ha_mem i) (ha_mem j) rfl
    obtain ⟨x, hxM, y, hyM, hxy, hne⟩ := h1
    let r : Fin k := e.symm ⟨x, hxM⟩
    let s : Fin k := e.symm ⟨y, hyM⟩
    have har : a r = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxM⟩)
    have has : a s = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyM⟩)
    refine ⟨(r, s), by rw [har, has, hxy], ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne (Or.inl ⟨har.symm, has.symm⟩)
    · exact hne (Or.inr ⟨har.symm, has.symm⟩)
  choose rs hrs_sum hrs_ne using hpair
  -- Define integer row vectors v q : Fin k → ℤ for each q : Fin k × Fin k
  let v : Fin k × Fin k → Fin k → ℤ := fun q t =>
    (if t = q.1 then 1 else 0) + (if t = q.2 then 1 else 0) -
    (if t = (rs q).1 then 1 else 0) - (if t = (rs q).2 then 1 else 0)
  have hv_sum0 : ∀ q : Fin k × Fin k, ∑ t : Fin k, v q t = 0 := by
    intro q
    simp only [v, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hv_mod : ∀ q : Fin k × Fin k, ∑ t : Fin k, (v q t : ZMod p) * a t = 0 := by
    intro q
    have hcast : ∀ t : Fin k, (v q t : ZMod p) * a t =
        (if t = q.1 then a t else 0) + (if t = q.2 then a t else 0) -
        (if t = (rs q).1 then a t else 0) - (if t = (rs q).2 then a t else 0) := by
      intro t
      simp only [v, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
        sub_mul, add_mul, ite_mul, one_mul, zero_mul]
    simp_rw [hcast]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrs_sum q]; ring
  have hv_sq_le8 : ∀ q : Fin k × Fin k, ∑ t : Fin k, ((v q t : ℝ)) ^ 2 ≤ 8 := by
    intro q
    have habs_le2 : ∀ t : Fin k, |(v q t : ℝ)| ≤ 2 := by
      intro t
      simp only [v, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
      split_ifs <;> norm_num
    have hsq_le : ∀ t : Fin k, ((v q t : ℝ)) ^ 2 ≤ 2 * |(v q t : ℝ)| := fun t => by
      have h1 : ((v q t : ℝ)) ^ 2 = |(v q t : ℝ)| * |(v q t : ℝ)| := by rw [← sq, sq_abs]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (habs_le2 t) (abs_nonneg _)
    have hL1 : ∑ t : Fin k, |(v q t : ℝ)| ≤ 4 := by
      have hpt : ∀ t : Fin k, |(v q t : ℝ)| ≤
          (if t = q.1 then (1 : ℝ) else 0) + (if t = q.2 then 1 else 0) +
          (if t = (rs q).1 then 1 else 0) + (if t = (rs q).2 then 1 else 0) := by
        intro t
        simp only [v, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
        split_ifs <;> norm_num
      calc ∑ t : Fin k, |(v q t : ℝ)|
          ≤ ∑ t : Fin k, ((if t = q.1 then (1 : ℝ) else 0) + (if t = q.2 then 1 else 0) +
              (if t = (rs q).1 then 1 else 0) + (if t = (rs q).2 then 1 else 0)) :=
            Finset.sum_le_sum fun t _ => hpt t
        _ = 4 := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            norm_num
    calc ∑ t : Fin k, ((v q t : ℝ)) ^ 2
        ≤ ∑ t : Fin k, 2 * |(v q t : ℝ)| := Finset.sum_le_sum fun t _ => hsq_le t
      _ = 2 * ∑ t : Fin k, |(v q t : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 := by linarith
  -- Any rational solution y : Fin k → ℚ to all equations v q · y = 0 must be constant!
  have hker_const : ∀ y : Fin k → ℚ,
      (∀ q : Fin k × Fin k, ∑ t : Fin k, (v q t : ℚ) * y t = 0) →
      ∀ i j : Fin k, y i = y j := by
    intro y hy
    have hy_eq : ∀ q : Fin k × Fin k, y q.1 + y q.2 = y (rs q).1 + y (rs q).2 := by
      intro q
      have h0 := hy q
      have hcast : ∀ t : Fin k, (v q t : ℚ) * y t =
          (if t = q.1 then y t else 0) + (if t = q.2 then y t else 0) -
          (if t = (rs q).1 then y t else 0) - (if t = (rs q).2 then y t else 0) := by
        intro t
        simp only [v, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
          sub_mul, add_mul, ite_mul, one_mul, zero_mul]
      simp only [hcast, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h0
      linarith
    have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ y hne_univ
    let Imax : Finset (Fin k) := Finset.univ.filter (fun t => y t = y i₀)
    have hImax_ne : Imax.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hImax_closed : ∀ i ∈ Imax, ∀ j ∈ Imax, (rs (i, j)).1 ∈ Imax ∧ (rs (i, j)).2 ∈ Imax := by
      intro i hi j hj
      have hyi : y i = y i₀ := (Finset.mem_filter.mp hi).2
      have hyj : y j = y i₀ := (Finset.mem_filter.mp hj).2
      have hle1 : y (rs (i, j)).1 ≤ y i₀ := hi₀_max _ (Finset.mem_univ _)
      have hle2 : y (rs (i, j)).2 ≤ y i₀ := hi₀_max _ (Finset.mem_univ _)
      have hsum := hy_eq (i, j)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
    have hImax_ge2 : 2 ≤ Imax.card := by
      have ⟨hr1, hr2⟩ := hImax_closed i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have hne := hrs_ne (i₀, i₀)
      have hex : ∃ j ∈ Imax, j ≠ i₀ := by
        by_cases h1 : (rs (i₀, i₀)).1 ≠ i₀
        · exact ⟨_, hr1, h1⟩
        · push Not at h1
          have h2 : (rs (i₀, i₀)).2 ≠ i₀ := fun h2 => hne (Or.inl ⟨h1, h2⟩)
          exact ⟨_, hr2, h2⟩
      obtain ⟨j, hj, hji⟩ := hex
      have hsub : ({i₀, j} : Finset (Fin k)) ⊆ Imax := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp hx']; exact hj
      have hpair_card : ({i₀, j} : Finset (Fin k)).card = 2 := Finset.card_pair hji.symm
      exact hpair_card ▸ Finset.card_le_card hsub
    have hB_no : HasNoUniqueRepresentation (Imax.image a) := by
      unfold HasNoUniqueRepresentation allUniqueSums
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨p₁, p₂⟩, hp₁, hp₂, hp_sum, huniq⟩
      rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      obtain ⟨i, hi, rfl⟩ := hp₁
      obtain ⟨j, hj, rfl⟩ := hp₂
      have ⟨hr1, hr2⟩ := hImax_closed i hi j hj
      have hsum' : a (rs (i, j)).1 + a (rs (i, j)).2 = z := by
        rw [← hrs_sum (i, j), hp_sum]
      have hu := huniq (a (rs (i, j)).1) (Finset.mem_coe.mpr (Finset.mem_image_of_mem a hr1))
        (a (rs (i, j)).2) (Finset.mem_coe.mpr (Finset.mem_image_of_mem a hr2)) hsum'
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hrs_ne (i, j) (Or.inl ⟨ha_inj h1, ha_inj h2⟩)
      · exact hrs_ne (i, j) (Or.inr ⟨ha_inj h1, ha_inj h2⟩)
    have hImax_eq_k : Imax.card = k := by
      by_contra hne
      have hle : Imax.card ≤ k := (Finset.card_le_univ Imax).trans_eq (Fintype.card_fin k)
      have hlt : (Imax.image a).card < k := by
        rw [Finset.card_image_of_injective Imax ha_inj]; omega
      have hge2 : 2 ≤ (Imax.image a).card := by
        rw [Finset.card_image_of_injective Imax ha_inj]; exact hImax_ge2
      exact hM_min (Imax.image a) hlt hge2 hB_no
    have hImax_univ : Imax = Finset.univ :=
      Finset.eq_univ_of_card Imax (by rw [hImax_eq_k, Fintype.card_fin])
    intro i j
    have hi : i ∈ Imax := by rw [hImax_univ]; exact Finset.mem_univ i
    have hj : j ∈ Imax := by rw [hImax_univ]; exact Finset.mem_univ j
    rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  -- Delete coordinate 0: k = m' + 1 with m' ≥ 1
  obtain ⟨m', hm'_eq⟩ : ∃ m' : ℕ, k = m' + 1 := ⟨k - 1, by omega⟩
  have hm'_pos : 0 < m' := by omega
  let eIdx : Fin (m' + 1) ≃ Fin k := finCongr hm'_eq.symm
  -- Truncated rows in ℚ^{m'} span all of ℚ^{m'}!
  let rowQ : Fin k × Fin k → (Fin m' → ℚ) := fun q t => (v q (eIdx t.succ) : ℚ)
  have hspan_top : Submodule.span ℚ (Set.range rowQ) = ⊤ := by
    by_contra hne_top
    let S : Submodule ℚ (Fin m' → ℚ) := Submodule.span ℚ (Set.range rowQ)
    have hlt_dim : Module.finrank ℚ S < Module.finrank ℚ (Fin m' → ℚ) :=
      Submodule.finrank_lt hne_top
    let T : (Fin m' → ℚ) →ₗ[ℚ] (Fin k × Fin k → ℚ) :=
      { toFun := fun z q => ∑ t : Fin m', rowQ q t * z t
        map_add' := fun z₁ z₂ => by
          ext q; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero T]
      intro z hz
      let y : Fin k → ℚ := fun i => Fin.cases 0 z (eIdx.symm i)
      have hy : ∀ q : Fin k × Fin k, ∑ t : Fin k, (v q t : ℚ) * y t = 0 := by
        intro q
        have hsum := (Fintype.sum_equiv eIdx.symm
          (fun t => (v q t : ℚ) * y t)
          (fun u => (v q (eIdx u) : ℚ) * Fin.cases 0 z u)
          fun t => by simp [y, eIdx.apply_symm_apply])
        rw [hsum, Fin.sum_univ_succ]
        simp only [Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ]
        exact congrFun hz q
      have hconst := hker_const y hy
      ext t
      have h0 : y (eIdx 0) = 0 := by simp [y]
      have ht : y (eIdx t.succ) = z t := by simp [y]
      rw [← ht, hconst (eIdx t.succ) (eIdx 0), h0]; rfl
    -- Since T is injective, the rank of the evaluation map into S.dual is full, wait:
    -- even simpler: T.dualMap is surjective, or directly S < ⊤ → ∃ z ≠ 0 orthogonal to S!
    -- Because ⟨w, z⟩ = ∑ t, w t * z t is a nondegenerate bilinear form on Fin m' → ℚ!
    let evalMap : (Fin m' → ℚ) →ₗ[ℚ] Module.Dual ℚ S :=
      { toFun := fun z =>
          { toFun := fun w => ∑ t : Fin m', w.1 t * z t
            map_add' := fun w₁ w₂ => by
              simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c w => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring }
        map_add' := fun z₁ z₂ => by
          ext w; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
            mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          ext w; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring }
    have hker_nontriv : LinearMap.ker evalMap ≠ ⊥ := by
      intro hbot
      have hrk := LinearMap.finrank_range_add_finrank_ker evalMap
      rw [hbot, finrank_bot, add_zero] at hrk
      have hle : Module.finrank ℚ (LinearMap.range evalMap) ≤ Module.finrank ℚ (Module.Dual ℚ S) :=
        Submodule.finrank_le _
      have hdual : Module.finrank ℚ (Module.Dual ℚ S) = Module.finrank ℚ S :=
        Subspace.dual_finrank_eq
      omega
    obtain ⟨z, hz_ker, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
    have hTz0 : T z = 0 := by
      ext q
      have hmem : rowQ q ∈ S := Submodule.subset_span ⟨q, rfl⟩
      have h0 : evalMap z ⟨rowQ q, hmem⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hz_ker]; rfl
      exact h0
    exact hz_ne (hT_inj (by rw [hTz0, map_zero]))
  -- Extract m' linearly independent rows forming an m' × m' integer matrix B with det B ≠ 0
  obtain ⟨s_idx, hs_sub, hs_span, hs_ind⟩ :=
    exists_linearIndependent ℚ (Set.range rowQ)
  rw [hspan_top] at hs_span
  let bQ : Module.Basis s_idx ℚ (Fin m' → ℚ) :=
    Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hs_fin : s_idx.Finite := (Set.finite_range rowQ).subset hs_sub
  let : Fintype s_idx := hs_fin.fintype
  have hcard_s : Fintype.card s_idx = m' := by
    have h1 := Module.finrank_eq_card_basis bQ
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact h1.symm
  let eS : Fin m' ≃ s_idx := (Fintype.equivFinOfCardEq hcard_s).symm
  have hpick : ∀ i : Fin m', ∃ q : Fin k × Fin k, rowQ q = (eS i).1 := fun i =>
    hs_sub (eS i).2
  choose qRow hqRow using hpick
  let B : Matrix (Fin m') (Fin m') ℤ := Matrix.of fun i j => v (qRow i) (eIdx j.succ)
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    let BQ : Matrix (Fin m') (Fin m') ℚ := B.map (Int.cast : ℤ → ℚ)
    have hBQ_det : BQ.det = 0 := by
      have hmap : ((B.det : ℤ) : ℚ) = BQ.det := RingHom.map_det (Int.castRingHom ℚ) B
      rw [← hmap, h0, Int.cast_zero]
    have hBQ_rows : ∀ i : Fin m', BQ i = bQ (eS i) := by
      intro i; ext j
      have hj := congrFun (hqRow i) j
      simpa [BQ, B, bQ, rowQ] using hj
    have hrows_ind : LinearIndependent ℚ BQ.row := by
      have hrow_eq : BQ.row = fun i : Fin m' => bQ (eS i) := funext hBQ_rows
      rw [hrow_eq]
      exact bQ.linearIndependent.comp eS eS.injective
    have hBQ_unit : IsUnit BQ := Matrix.linearIndependent_row_iff_isUnit.mp hrows_ind
    have hdet_unit : IsUnit BQ.det := (Matrix.isUnit_iff_isUnit_det BQ).mp hBQ_unit
    exact hdet_unit.ne_zero hBQ_det
  -- Now B * d ≡ 0 (mod p) where d j = a (eIdx j.succ) - a (eIdx 0)
  let d : Fin m' → ZMod p := fun j => a (eIdx j.succ) - a (eIdx 0)
  have hd_ne : d ⟨0, hm'_pos⟩ ≠ 0 := by
    intro h0
    have heq : a (eIdx (⟨0, hm'_pos⟩ : Fin m').succ) = a (eIdx 0) := sub_eq_zero.mp h0
    have hidx := eIdx.injective (ha_inj heq)
    exact Fin.succ_ne_zero _ hidx
  have hBd : (B.map (Int.cast : ℤ → ZMod p)).mulVec d = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B, Matrix.of_apply, Pi.zero_apply]
    have hfull : ∑ t : Fin (m' + 1), (v (qRow i) (eIdx t) : ZMod p) * (a (eIdx t) - a (eIdx 0)) = 0 := by
      have h1 : ∑ t : Fin (m' + 1), (v (qRow i) (eIdx t) : ZMod p) * (a (eIdx t) - a (eIdx 0)) =
          (∑ t : Fin k, (v (qRow i) t : ZMod p) * a t) -
          (∑ t : Fin k, (v (qRow i) t : ZMod p)) * a (eIdx 0) := by
        have hrew : ∑ t : Fin (m' + 1), (v (qRow i) (eIdx t) : ZMod p) * (a (eIdx t) - a (eIdx 0)) =
            ∑ t : Fin k, (v (qRow i) t : ZMod p) * (a t - a (eIdx 0)) :=
          Fintype.sum_equiv eIdx _ _ fun _ => rfl
        rw [hrew]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, hv_mod (qRow i)]
      have hsum_z : ∑ t : Fin k, (v (qRow i) t : ZMod p) = 0 := by
        rw [← Int.cast_sum, hv_sum0 (qRow i), Int.cast_zero]
      rw [hsum_z, zero_mul, sub_zero]
    rw [Fin.sum_univ_succ] at hfull
    simpa [d] using hfull
  have hdet_mod : ((B.det : ℤ) : ZMod p) = 0 := by
    let Bp : Matrix (Fin m') (Fin m') (ZMod p) := B.map (Int.cast : ℤ → ZMod p)
    have hmul : (Bp.adjugate * Bp).mulVec d = 0 := by
      rw [← Matrix.mulVec_mulVec, hBd, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have h0 := congrFun hmul ⟨0, hm'_pos⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hBp_det : Bp.det = 0 := (mul_eq_zero.mp h0).resolve_right hd_ne
    have hmap : ((B.det : ℤ) : ZMod p) = Bp.det := RingHom.map_det (Int.castRingHom (ZMod p)) B
    rw [hmap, hBp_det]
  have hp_dvd : (p : ℤ) ∣ B.det := (ZMod.intCast_zmod_eq_zero_iff_dvd B.det p).mp hdet_mod
  have hp_le_abs : (p : ℝ) ≤ |(B.det : ℝ)| := by
    obtain ⟨c, hc⟩ := hp_dvd
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, mul_zero] at hc; exact hB_det_ne hc
    have hc_ge1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc_ne
    have h1 : (p : ℤ) ≤ |B.det| := by
      rw [hc, abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
      nlinarith
    have h2 : ((p : ℤ) : ℝ) ≤ (|B.det| : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  let BR : Matrix (Fin m') (Fin m') ℝ := B.map (Int.cast : ℤ → ℝ)
  have hBR_det : BR.det = (B.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hhad := sq_det_le_prod_row_sum_sq BR
  have hrow_bd : ∀ i : Fin m', ∑ j : Fin m', BR i j ^ 2 ≤ 8 := fun i => by
    have hsub : ∑ j : Fin m', (v (qRow i) (eIdx j.succ) : ℝ) ^ 2 ≤
        ∑ t : Fin (m' + 1), (v (qRow i) (eIdx t) : ℝ) ^ 2 := by
      rw [Fin.sum_univ_succ]
      have : 0 ≤ (v (qRow i) (eIdx 0) : ℝ) ^ 2 := sq_nonneg _
      linarith
    have heq : ∑ t : Fin (m' + 1), (v (qRow i) (eIdx t) : ℝ) ^ 2 =
        ∑ t : Fin k, (v (qRow i) t : ℝ) ^ 2 :=
      Fintype.sum_equiv eIdx _ _ fun _ => rfl
    exact hsub.trans (heq ▸ hv_sq_le8 (qRow i))
  have hdet_sq_le : (B.det : ℝ) ^ 2 ≤ (8 : ℝ) ^ m' := by
    rw [← hBR_det]
    calc BR.det ^ 2
        ≤ ∏ i : Fin m', ∑ j : Fin m', BR i j ^ 2 := hhad
      _ ≤ ∏ _i : Fin m', (8 : ℝ) :=
          finset_prod_le_prod_of_nonneg Finset.univ
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
            (fun i _ => hrow_bd i)
      _ = (8 : ℝ) ^ m' := by simp
  have hp_le_3pow : (p : ℝ) ≤ (3 : ℝ) ^ k := by
    have hp_sq : (p : ℝ) ^ 2 ≤ ((3 : ℝ) ^ k) ^ 2 := by
      have h1 : (p : ℝ) ^ 2 ≤ (B.det : ℝ) ^ 2 :=
        calc (p : ℝ) ^ 2 ≤ |(B.det : ℝ)| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_abs 2
          _ = (B.det : ℝ) ^ 2 := sq_abs _
      have h2 : (8 : ℝ) ^ m' ≤ (9 : ℝ) ^ k := by
        have hm'k : m' ≤ k := by omega
        calc (8 : ℝ) ^ m' ≤ (9 : ℝ) ^ m' := pow_le_pow_left₀ (by norm_num) (by norm_num) m'
          _ ≤ (9 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm'k
      have h9 : (9 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      linarith
    nlinarith [show (0 : ℝ) ≤ (p : ℝ) by positivity, show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity]
  have hlog_le : Real.log (p : ℝ) ≤ (k : ℝ) * Real.log 3 := by
    have h1 := Real.log_le_log (by exact_mod_cast hp.pos) hp_le_3pow
    rwa [Real.log_pow] at h1
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk_r : (k : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hk_le_A
  rw [div_le_iff₀ hlog3_pos]
  nlinarith

/-! ### 3. Main Theorem: `green_27.variants.previous_lower` -/

theorem green_27.variants.previous_lower :
    (fun p ↦ Real.log (p : ℝ)) =O[primesAtTop] m := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.log 3, ?_⟩
  have hev : ∀ᶠ p : ℕ in primesAtTop, 3 ≤ p ∧ p.Prime := by
    rw [primesAtTop, Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 3] with p hp3 hp
    exact ⟨hp3, hp⟩
  filter_upwards [hev] with p ⟨hp3, hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  -- Show the set in `m p` is nonempty (witnessed by Finset.univ : Finset (ZMod p))
  have huniv_ne : ({ (A.card : ℝ) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) }).Nonempty := by
    refine ⟨((Finset.univ : Finset (ZMod p)).card : ℝ), Finset.univ, ?_, ?_, rfl⟩
    · rw [Finset.card_univ, ZMod.card]; omega
    · unfold HasNoUniqueRepresentation allUniqueSums
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨p₁, p₂⟩, _, _, hsum, huniq⟩
      -- Pick a third element x ∉ {p₁, p₂}; since p ≥ 3, such x exists, and x + (z - x) = z!
      have hex : ∃ x : ZMod p, x ≠ p₁ ∧ x ≠ p₂ := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ {p₁, p₂} := by
          intro x _
          by_cases h1 : x = p₁
          · subst h1; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x h1))
        have hcard := Finset.card_le_card hsub
        have h2 : ({p₁, p₂} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, ZMod.card] at hcard
        omega
      obtain ⟨x, hx1, hx2⟩ := hex
      have hu := huniq x (Finset.mem_coe.mpr (Finset.mem_univ x))
        (z - x) (Finset.mem_coe.mpr (Finset.mem_univ _)) (by abel)
      rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hx1 h1
      · exact hx2 h1
  have hm_ge : Real.log (p : ℝ) / Real.log 3 ≤ m p := by
    unfold m
    apply le_csInf huniv_ne
    rintro _ ⟨A, hA2, hAno, rfl⟩
    exact card_ge_log_div_log_three hp hp3 A hA2 hAno
  have hm_nn : 0 ≤ m p := le_trans (by positivity) hm_ge
  rw [Real.norm_of_nonneg hlogp_nn, Real.norm_of_nonneg hm_nn]
  rw [div_le_iff₀ hlog3_pos] at hm_ge
  linarith

end Green27

end BridgeGreen27Lower

#print axioms BridgeGreen27Lower.Green27.green_27.variants.previous_lower
