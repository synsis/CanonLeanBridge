import Mathlib
import Papers.arxiv_2209_08509.Witnesses

/-!
# Bridge: Erdős Problem 785 — Danzer's Existence Theorem and Ruzsa's Lower Bound

Proves two zero-PR `research solved` theorems from `FormalConjectures/ErdosProblems/785.lean`:
1. `Erdos785.erdos_785.variants.danzer` (Danzer 1964: existence of exact additive complements)
2. `Erdos785.erdos_785.variants.ruzsa_lower_bound` (Ruzsa 2017, Theorem 1.2:
   $A(x)B(x) - x > (1 - o(1)) a^*(x) / A(x)$)

using `Papers.arxiv_2209_08509` from `google-deepmind/formal-papers-2022` (`arxiv/2209.08509`,
Jin-Hui Fang and Csaba Sándor, *Additive completition of thin sets*).
-/

open Filter Pointwise
open scoped Topology

/-- `A` and `B` are *additive complements* if `A + B` contains all large integers. -/
def IsAdditiveComplement (A B : Set ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, n ∈ A + B

namespace Erdos785

/-- The counting function $A(x)=\lvert A\cap [1,x]\rvert$. -/
noncomputable def counting (A : Set ℕ) (x : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 x).ncard

/-- The largest element of $A$ in $[1,x]$, that is $a^*(x)=\max A\cap [1,x]$
(equal to $0$ when there is no such element). -/
noncomputable def aStar (A : Set ℕ) (x : ℕ) : ℕ :=
  sSup (A ∩ Set.Icc 1 x)

/-- Two sets $A, B\subseteq \mathbb{N}$ are *exact additive complements* if $A+B$ contains all
large integers and $A(x)B(x)\sim x$. -/
def IsExactAdditiveComplement (A B : Set ℕ) : Prop :=
  IsAdditiveComplement A B ∧
    Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) / (x : ℝ)) atTop (𝓝 1)

private lemma inter_Icc_one_eq_inter_Iic {A : Set ℕ} (hA₀ : 0 ∉ A) (x : ℕ) :
    A ∩ Set.Icc 1 x = A ∩ Set.Iic x := by
  ext n
  constructor
  · rintro ⟨hnA, _, hnx⟩
    exact ⟨hnA, hnx⟩
  · rintro ⟨hnA, hnx⟩
    refine ⟨hnA, ?_, hnx⟩
    by_contra hlt
    have h0 : n = 0 := by omega
    exact hA₀ (h0 ▸ hnA)

private lemma counting_eq_natCount {A : Set ℕ} (hA₀ : 0 ∉ A) (x : ℕ) :
    counting A x = A.natCount x := by
  rw [counting, Set.natCount_def, inter_Icc_one_eq_inter_Iic hA₀]

private lemma aStar_eq_natMaxLe {A : Set ℕ} (hA₀ : 0 ∉ A) (x : ℕ) :
    aStar A x = A.natMaxLe x := by
  rw [aStar, Set.natMaxLe_def, inter_Icc_one_eq_inter_Iic hA₀]

private lemma isExactAdditiveComplement_iff_paper {A B : Set ℕ} (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) :
    IsExactAdditiveComplement A B ↔ A.IsExactAdditiveComplement B := by
  rw [IsExactAdditiveComplement, Set.isExactAdditiveComplement_iff_nat]
  refine and_congr Iff.rfl ?_
  have hfun : (fun x : ℕ => (counting A x * counting B x : ℝ) / (x : ℝ)) =
      (fun n : ℕ => (A.natCount n * B.natCount n : ℝ) / (n : ℝ)) := by
    funext n
    rw [counting_eq_natCount hA₀, counting_eq_natCount hB₀]
  rw [hfun]

private lemma tendsto_realCount_two_mul_of_natCount {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ)) atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => (A.natCount (2 * n) : ℝ) / (A.natCount n : ℝ)) atTop (𝓝 1) := by
    simpa only [counting_eq_natCount hA₀] using hsmall
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < (A.natCount n : ℝ) := by
    obtain ⟨a, ha⟩ := hA.nonempty
    refine Filter.eventually_atTop.mpr ⟨a, fun n hn ↦ ?_⟩
    have h1 : 1 ≤ A.natCount n := by
      rw [Set.natCount_def]
      have hfin : (A ∩ Set.Iic n).Finite := (Set.finite_Iic n).subset Set.inter_subset_right
      have hmem : a ∈ A ∩ Set.Iic n := ⟨ha, hn⟩
      exact Set.ncard_pos hfin |>.mpr ⟨a, hmem⟩
    exact_mod_cast h1
  have hstep : Tendsto (fun n : ℕ => (A.natCount (n + 1) : ℝ) / (A.natCount n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnat ?_ ?_
    · filter_upwards [hpos_ev] with n hn
      rw [one_le_div hn]
      exact_mod_cast A.natCount_mono (Nat.le_succ n)
    · filter_upwards [hpos_ev, Filter.eventually_ge_atTop 1] with n hn hn1
      exact div_le_div_of_nonneg_right (by exact_mod_cast A.natCount_mono (by omega)) hn.le
  have hnext : Tendsto (fun n : ℕ => (A.natCount (2 * (n + 1)) : ℝ) / (A.natCount (n + 1) : ℝ))
      atTop (𝓝 1) :=
    hnat.comp (tendsto_add_atTop_nat 1)
  have hprod : Tendsto (fun n : ℕ =>
      ((A.natCount (2 * (n + 1)) : ℝ) / (A.natCount (n + 1) : ℝ)) *
        ((A.natCount (n + 1) : ℝ) / (A.natCount n : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one] using hnext.mul hstep
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  have hupper : Tendsto (fun x : ℝ =>
      ((A.natCount (2 * (⌊x⌋₊ + 1)) : ℝ) / (A.natCount (⌊x⌋₊ + 1) : ℝ)) *
        ((A.natCount (⌊x⌋₊ + 1) : ℝ) / (A.natCount ⌊x⌋₊ : ℝ))) atTop (𝓝 1) :=
    hprod.comp hfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hfl.eventually hpos_ev, Filter.eventually_ge_atTop (1 : ℝ)] with x hpos hx1
    have hx0 : 0 ≤ x := by linarith
    rw [A.realCount_eq_natCount_floor (by linarith), A.realCount_eq_natCount_floor hx0]
    rw [one_le_div hpos]
    have hle : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    exact_mod_cast A.natCount_mono hle
  · filter_upwards [hfl.eventually hpos_ev, Filter.eventually_ge_atTop (1 : ℝ)] with x hpos hx1
    have hx0 : 0 ≤ x := by linarith
    rw [A.realCount_eq_natCount_floor (by linarith), A.realCount_eq_natCount_floor hx0]
    have hpos1 : 0 < (A.natCount (⌊x⌋₊ + 1) : ℝ) :=
      lt_of_lt_of_le hpos (by exact_mod_cast A.natCount_mono (Nat.le_succ _))
    have hcancel :
        ((A.natCount (2 * (⌊x⌋₊ + 1)) : ℝ) / (A.natCount (⌊x⌋₊ + 1) : ℝ)) *
          ((A.natCount (⌊x⌋₊ + 1) : ℝ) / (A.natCount ⌊x⌋₊ : ℝ)) =
        (A.natCount (2 * (⌊x⌋₊ + 1)) : ℝ) / (A.natCount ⌊x⌋₊ : ℝ) := by
      field_simp
    rw [hcancel]
    have hfl_le : ⌊2 * x⌋₊ ≤ 2 * (⌊x⌋₊ + 1) := by
      have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : 2 * x < ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ) := by push_cast; linarith
      exact (Nat.floor_lt (by linarith)).mpr h2 |>.le
    exact div_le_div_of_nonneg_right (by exact_mod_cast A.natCount_mono hfl_le) hpos.le

/--
Danzer [Da64] proved that exact additive complements exist (Hanani had earlier conjectured they
do not exist, as reported in [Er57] and [Er61]).
-/
theorem erdos_785.variants.danzer :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ IsExactAdditiveComplement A B := by
  have h1 := Papers.arxiv_2209_08509.fang_sandor_thm1_nonvacuity
  have h2 := Papers.arxiv_2209_08509.ruzsa_theoremC_nonvacuity
  have hA₀ : 0 ∉ Papers.arxiv_2209_08509.fangSandorA := fun h0 ↦ by
    have := h1.1 h0; simp at this
  have hB₀ : 0 ∉ Papers.arxiv_2209_08509.fangSandorB := fun h0 ↦ by
    have := h1.2.1 h0; simp at this
  have hBinf : Papers.arxiv_2209_08509.fangSandorB.Infinite :=
    h2.2.1.infinite_right_of_tendsto_realCount_two_mul h2.2.2
  refine ⟨Papers.arxiv_2209_08509.fangSandorA, Papers.arxiv_2209_08509.fangSandorB,
    h2.1, hBinf, hA₀, hB₀, (isExactAdditiveComplement_iff_paper hA₀ hB₀).mpr h2.2.1⟩

/--
Ruzsa [Ru17, Theorem 1.2] proves that, if $a^*(x)=\max A \cap [1,x]$, $A$ and $B$ satisfy the
conditions in the problem, and $A$ is the sparser set with $A(2x)/A(x) \to 1$ (which holds after
possibly swapping the roles of $A$ and $B$ by Narkiewicz's theorem), then
$$A(x)B(x)-x > (1-o(1))\frac{a^*(x)}{A(x)}.$$
-/
theorem erdos_785.variants.ruzsa_lower_bound (A B : Set ℕ) (hA : A.Infinite) (_hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      (1 - ε) * (aStar A x : ℝ) / (counting A x : ℝ)
        < (counting A x * counting B x : ℝ) - (x : ℝ) := by
  intro ε hε
  have hAB : A.IsExactAdditiveComplement B :=
    (isExactAdditiveComplement_iff_paper hA₀ hB₀).mp h
  have hdoub : Tendsto (fun x : ℝ => (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ)) atTop (𝓝 1) :=
    tendsto_realCount_two_mul_of_natCount hA hA₀ hsmall
  have hC := Papers.arxiv_2209_08509.ruzsa_theoremC_nat_eventually hA hAB hdoub ε hε
  filter_upwards [hC] with x hx
  rw [aStar_eq_natMaxLe hA₀, counting_eq_natCount hA₀, counting_eq_natCount hB₀, mul_div_assoc]
  linarith

end Erdos785

#print axioms Erdos785.erdos_785.variants.danzer
#print axioms Erdos785.erdos_785.variants.ruzsa_lower_bound
