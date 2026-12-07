import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1129.lean`

Proves `Erdos1129.erdos_1129.variants.three_nodes` (Bernstein [Be31]):
for $n = 3$, the unique canonical minimiser of the Lebesgue constant on $[-1, 1]$ is
$(-1, 0, 1)$, and its Lebesgue constant is $\Lambda(-1, 0, 1) = 5 / 4$.

Proof architecture:
- For any 3-node set $a < b < c$ in $[-1, 1]$, set $u = b - a > 0$ and $v = c - b > 0$.
  Evaluating the Lebesgue function at the two midpoints $t_1 = (a + b) / 2$ and
  $t_2 = (b + c) / 2$ gives
  $$L_x(t_1) = 1 + \frac{u^2}{2(u + v)v}, \qquad L_x(t_2) = 1 + \frac{v^2}{2(u + v)u}.$$
- Since $2u^2 - (u+v)v = (u-v)(2u+v)$ and $2v^2 - (u+v)u = (v-u)(2v+u)$,
  $\max(L_x(t_1), L_x(t_2)) \ge 5 / 4$, with strict inequality whenever $u \ne v$.
- For $x_0 = ![-1, 0, 1]$, direct evaluation shows $L_{x_0}(t) = 5/4 - (|t| - 1/2)^2 \le 5/4$
  on $[-1, 1]$ with equality at $t = \pm 1/2$, so $\Lambda(x_0) = 5/4$.
- Hence $x_0$ is a canonical minimiser, and any canonical minimiser must have $x_0 = -1$, $x_2 = 1$,
  and $u = v$, forcing $x_1 = 0$.
-/

namespace Erdos1129

/-- A node set: $n$ points $-1\le x_1<\dots<x_n\le 1$, written as a strictly increasing map
`Fin n → ℝ` with values in $[-1,1]$. -/
def IsNodeSet {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

/-- The Lebesgue function $L_x(t)=\sum_k\lvert l_k(t)\rvert$ of the nodes `x`, where
$l_k(t)=\prod_{i\ne k}\frac{t-x_i}{x_k-x_i}$ is the Lagrange basis polynomial `Lagrange.basis`. -/
noncomputable def lebesgueFunction {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, |(Lagrange.basis Finset.univ x k).eval t|

/-- The Lebesgue constant $\Lambda(x)=\max_{t\in[-1,1]}L_x(t)$ of the nodes `x`. -/
noncomputable def lebesgueConstant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

/-- A canonical node set: a node set that contains both endpoints $x_1=-1$ and $x_n=1$. -/
def IsCanonical {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ (-1 : ℝ) ∈ Set.range x ∧ (1 : ℝ) ∈ Set.range x

/-- `x` is a minimiser: a node set whose Lebesgue constant is at most that of every node set in
$[-1,1]$ with $n$ nodes. -/
def IsMinimiser {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ y : Fin n → ℝ, IsNodeSet y → lebesgueConstant x ≤ lebesgueConstant y

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private lemma lebesgueFunction_eq {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    lebesgueFunction x t = ∑ k, |∏ i ∈ Finset.univ.erase k, (t - x i) / (x k - x i)| := by
  simp only [lebesgueFunction, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_inv_mul]

private lemma lebesgueFunction_continuous {n : ℕ} (x : Fin n → ℝ) :
    Continuous (lebesgueFunction x) := by
  unfold lebesgueFunction
  fun_prop

private lemma lebesgueFunction_bddAbove {n : ℕ} (x : Fin n → ℝ) :
    BddAbove (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image (lebesgueFunction_continuous x)).bddAbove

private lemma lebesgueFunction_le_lebesgueConstant {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction x t ≤ lebesgueConstant x :=
  le_csSup (lebesgueFunction_bddAbove x) ⟨t, ht, rfl⟩

private lemma lebesgueFunction_three (x : Fin 3 → ℝ) (t : ℝ) :
    lebesgueFunction x t =
      |((t - x 1) / (x 0 - x 1)) * ((t - x 2) / (x 0 - x 2))| +
      |((t - x 0) / (x 1 - x 0)) * ((t - x 2) / (x 1 - x 2))| +
      |((t - x 0) / (x 2 - x 0)) * ((t - x 1) / (x 2 - x 1))| := by
  rw [lebesgueFunction_eq, Fin.sum_univ_three]
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [h0, h1, h2]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]

private lemma lebesgueFunction_three_mid1 {x : Fin 3 → ℝ} (hx : StrictMono x) :
    lebesgueFunction x ((x 0 + x 1) / 2) =
      1 + (x 1 - x 0) ^ 2 / (2 * (x 2 - x 0) * (x 2 - x 1)) := by
  have h01 : x 0 < x 1 := hx (by decide : (0 : Fin 3) < 1)
  have h12 : x 1 < x 2 := hx (by decide : (1 : Fin 3) < 2)
  have h02 : x 0 < x 2 := lt_trans h01 h12
  rw [lebesgueFunction_three]
  set a := x 0
  set b := x 1
  set c := x 2
  set t := (a + b) / 2
  have ht_a : t - a = (b - a) / 2 := by dsimp [t]; ring
  have ht_b : t - b = -(b - a) / 2 := by dsimp [t]; ring
  have htc : t - c < 0 := by dsimp [t]; linarith
  have hterm0 : 0 ≤ ((t - b) / (a - b)) * ((t - c) / (a - c)) := by
    apply mul_nonneg
    · exact div_nonneg_of_nonpos (by rw [ht_b]; linarith) (by linarith)
    · exact div_nonneg_of_nonpos (le_of_lt htc) (by linarith)
  have hterm1 : 0 ≤ ((t - a) / (b - a)) * ((t - c) / (b - c)) := by
    apply mul_nonneg
    · exact div_nonneg (by rw [ht_a]; linarith) (by linarith)
    · exact div_nonneg_of_nonpos (le_of_lt htc) (by linarith)
  have hterm2 : ((t - a) / (c - a)) * ((t - b) / (c - b)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact div_nonneg (by rw [ht_a]; linarith) (by linarith)
    · exact div_nonpos_of_nonpos_of_nonneg (by rw [ht_b]; linarith) (by linarith)
  rw [abs_of_nonneg hterm0, abs_of_nonneg hterm1, abs_of_nonpos hterm2]
  have hab : a - b ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hac : a - c ≠ 0 := by linarith
  have hca : c - a ≠ 0 := by linarith
  have hbc : b - c ≠ 0 := by linarith
  have hcb : c - b ≠ 0 := by linarith
  dsimp [t]
  field_simp [hab, hba, hac, hca, hbc, hcb]
  ring

private lemma lebesgueFunction_three_mid2 {x : Fin 3 → ℝ} (hx : StrictMono x) :
    lebesgueFunction x ((x 1 + x 2) / 2) =
      1 + (x 2 - x 1) ^ 2 / (2 * (x 2 - x 0) * (x 1 - x 0)) := by
  have h01 : x 0 < x 1 := hx (by decide : (0 : Fin 3) < 1)
  have h12 : x 1 < x 2 := hx (by decide : (1 : Fin 3) < 2)
  have h02 : x 0 < x 2 := lt_trans h01 h12
  rw [lebesgueFunction_three]
  set a := x 0
  set b := x 1
  set c := x 2
  set t := (b + c) / 2
  have ht_b : t - b = (c - b) / 2 := by dsimp [t]; ring
  have ht_c : t - c = -(c - b) / 2 := by dsimp [t]; ring
  have hta : 0 < t - a := by dsimp [t]; linarith
  have hterm0 : ((t - b) / (a - b)) * ((t - c) / (a - c)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact div_nonpos_of_nonneg_of_nonpos (by rw [ht_b]; linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by rw [ht_c]; linarith) (by linarith)
  have hterm1 : 0 ≤ ((t - a) / (b - a)) * ((t - c) / (b - c)) := by
    apply mul_nonneg
    · exact div_nonneg (le_of_lt hta) (by linarith)
    · exact div_nonneg_of_nonpos (by rw [ht_c]; linarith) (by linarith)
  have hterm2 : 0 ≤ ((t - a) / (c - a)) * ((t - b) / (c - b)) := by
    apply mul_nonneg
    · exact div_nonneg (le_of_lt hta) (by linarith)
    · exact div_nonneg (by rw [ht_b]; linarith) (by linarith)
  rw [abs_of_nonpos hterm0, abs_of_nonneg hterm1, abs_of_nonneg hterm2]
  have hab : a - b ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hac : a - c ≠ 0 := by linarith
  have hca : c - a ≠ 0 := by linarith
  have hbc : b - c ≠ 0 := by linarith
  have hcb : c - b ≠ 0 := by linarith
  dsimp [t]
  field_simp [hab, hba, hac, hca, hbc, hcb]
  ring

private lemma lebesgueConstant_three_ge {x : Fin 3 → ℝ} (hx : IsNodeSet x) :
    5 / 4 ≤ lebesgueConstant x := by
  have h01 : x 0 < x 1 := hx.1 (by decide : (0 : Fin 3) < 1)
  have h12 : x 1 < x 2 := hx.1 (by decide : (1 : Fin 3) < 2)
  set u := x 1 - x 0
  set v := x 2 - x 1
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have h01' : 0 < x 1 - x 0 := by linarith
  have h12' : 0 < x 2 - x 1 := by linarith
  have h02' : 0 < x 2 - x 0 := by linarith
  have hmid1_mem : (x 0 + x 1) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 := hx.2 0; have h1 := hx.2 1
    exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  have hmid2_mem : (x 1 + x 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 := hx.2 1; have h2 := hx.2 2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rcases le_total v u with hvu | huv
  · have hle := lebesgueFunction_le_lebesgueConstant x hmid1_mem
    rw [lebesgueFunction_three_mid1 hx.1] at hle
    have hden : 0 < 2 * (x 2 - x 0) * (x 2 - x 1) := by positivity
    have hfrac : 1 / 4 ≤ u ^ 2 / (2 * (x 2 - x 0) * (x 2 - x 1)) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      have h20 : x 2 - x 0 = u + v := by dsimp [u, v]; ring
      rw [h20]
      nlinarith
    linarith
  · have hle := lebesgueFunction_le_lebesgueConstant x hmid2_mem
    rw [lebesgueFunction_three_mid2 hx.1] at hle
    have hden : 0 < 2 * (x 2 - x 0) * (x 1 - x 0) := by positivity
    have hfrac : 1 / 4 ≤ v ^ 2 / (2 * (x 2 - x 0) * (x 1 - x 0)) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      have h20 : x 2 - x 0 = u + v := by dsimp [u, v]; ring
      rw [h20]
      nlinarith
    linarith

private lemma lebesgueConstant_three_gt_of_ne {x : Fin 3 → ℝ} (hx : IsNodeSet x)
    (hne : x 1 - x 0 ≠ x 2 - x 1) :
    5 / 4 < lebesgueConstant x := by
  have h01 : x 0 < x 1 := hx.1 (by decide : (0 : Fin 3) < 1)
  have h12 : x 1 < x 2 := hx.1 (by decide : (1 : Fin 3) < 2)
  set u := x 1 - x 0
  set v := x 2 - x 1
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have h01' : 0 < x 1 - x 0 := by linarith
  have h12' : 0 < x 2 - x 1 := by linarith
  have h02' : 0 < x 2 - x 0 := by linarith
  have hmid1_mem : (x 0 + x 1) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 := hx.2 0; have h1 := hx.2 1
    exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  have hmid2_mem : (x 1 + x 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 := hx.2 1; have h2 := hx.2 2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := lebesgueFunction_le_lebesgueConstant x hmid2_mem
    rw [lebesgueFunction_three_mid2 hx.1] at hle
    have hden : 0 < 2 * (x 2 - x 0) * (x 1 - x 0) := by positivity
    have hfrac : 1 / 4 < v ^ 2 / (2 * (x 2 - x 0) * (x 1 - x 0)) := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      have h20 : x 2 - x 0 = u + v := by dsimp [u, v]; ring
      rw [h20]
      nlinarith
    linarith
  · have hle := lebesgueFunction_le_lebesgueConstant x hmid1_mem
    rw [lebesgueFunction_three_mid1 hx.1] at hle
    have hden : 0 < 2 * (x 2 - x 0) * (x 2 - x 1) := by positivity
    have hfrac : 1 / 4 < u ^ 2 / (2 * (x 2 - x 0) * (x 2 - x 1)) := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      have h20 : x 2 - x 0 = u + v := by dsimp [u, v]; ring
      rw [h20]
      nlinarith
    linarith

private lemma standard_three_isNodeSet : IsNodeSet (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i
    fin_cases i <;> simp

private lemma standard_three_isCanonical : IsCanonical (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) :=
  ⟨standard_three_isNodeSet, ⟨0, rfl⟩, ⟨2, rfl⟩⟩

private lemma lebesgueConstant_standard_three :
    lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  apply le_antisymm
  · rw [lebesgueConstant]
    apply csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩)
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [lebesgueFunction_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e0 : (t - 0) / (-1 - 0) * ((t - 1) / (-1 - 1)) = t * (t - 1) / 2 := by ring
    have e1 : (t - -1) / (0 - -1) * ((t - 1) / (0 - 1)) = 1 - t ^ 2 := by ring
    have e2 : (t - -1) / (1 - -1) * ((t - 0) / (1 - 0)) = t * (t + 1) / 2 := by ring
    rw [e0, e1, e2]
    rcases le_total t 0 with ht0 | ht0
    · have h0 : 0 ≤ t * (t - 1) / 2 := by nlinarith
      have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
      have h2 : t * (t + 1) / 2 ≤ 0 := by nlinarith
      rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos h2]
      nlinarith [sq_nonneg (t + 1 / 2)]
    · have h0 : t * (t - 1) / 2 ≤ 0 := by nlinarith
      have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
      have h2 : 0 ≤ t * (t + 1) / 2 := by nlinarith
      rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonneg h2]
      nlinarith [sq_nonneg (t - 1 / 2)]
  · exact lebesgueConstant_three_ge standard_three_isNodeSet

-- ============================================================================
-- Main Theorem: `erdos_1129.variants.three_nodes`
-- ============================================================================

/--
For $n=3$ the canonical minimiser is $-1,0,1$, with $\Lambda=\frac54$ (Bernstein [Be31], see
[RaVa15, Section 2]).
-/
theorem erdos_1129.variants.three_nodes :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  refine ⟨?_, lebesgueConstant_standard_three⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx_node, ⟨i_neg, hi_neg⟩, ⟨i_pos, hi_pos⟩⟩, ⟨_, hx_min⟩⟩
    have hx0 : x 0 = -1 := by
      have hle : x 0 ≤ x i_neg := hx_node.1.monotone (Fin.zero_le i_neg)
      have hge : -1 ≤ x 0 := (hx_node.2 0).1
      linarith
    have hx2 : x 2 = 1 := by
      have hle : x i_pos ≤ x 2 := hx_node.1.monotone (Fin.le_last i_pos)
      have hge : x 2 ≤ 1 := (hx_node.2 2).2
      linarith
    have hle54 : lebesgueConstant x ≤ 5 / 4 := by
      rw [← lebesgueConstant_standard_three]
      exact hx_min _ standard_three_isNodeSet
    have heq_diff : x 1 - x 0 = x 2 - x 1 := by
      by_contra hne
      have hgt := lebesgueConstant_three_gt_of_ne hx_node hne
      linarith
    have hx1 : x 1 = 0 := by linarith
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  · rintro rfl
    refine ⟨standard_three_isCanonical, standard_three_isNodeSet, fun y hy => ?_⟩
    rw [lebesgueConstant_standard_three]
    exact lebesgueConstant_three_ge hy

end Erdos1129

#print axioms Erdos1129.erdos_1129.variants.three_nodes
