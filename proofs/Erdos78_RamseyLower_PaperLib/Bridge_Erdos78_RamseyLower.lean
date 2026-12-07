import Mathlib
import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Bridge: Erdős Problem 78 (`erdos_78.variants.nonconstructive`) via `PaperLib`

Proves `Erdos78.erdos_78.variants.nonconstructive` from
`FormalConjectures/ErdosProblems/78.lean` via the clean `PaperLib` theorem
`SimpleGraph.two_pow_div_two_lt_cliqueRamsey` (Erdős 1947 probabilistic lower bound).

Axioms: strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SimpleGraph

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

private lemma edgeLabeling_labelGraph_one_eq_compl {N : ℕ}
    (L : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2)) :
    L.labelGraph 1 = (L.labelGraph 0)ᶜ := by
  ext u v
  rw [EdgeLabeling.labelGraph_adj, SimpleGraph.compl_adj, EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hadj, h1⟩
    have hne : u ≠ v := (⊤ : SimpleGraph (Fin N)).ne_of_adj hadj
    refine ⟨hne, ?_⟩
    rintro ⟨_, h0⟩
    have : (0 : Fin 2) = 1 := h0.symm.trans h1
    exact absurd this (by decide)
  · rintro ⟨hne, hnot0⟩
    have hadj : (⊤ : SimpleGraph (Fin N)).Adj u v := hne
    refine ⟨hadj, ?_⟩
    have hne0 : L ⟨s(u, v), hadj⟩ ≠ 0 := fun h0 ↦ hnot0 ⟨hadj, h0⟩
    rcases Fin.eq_zero_or_eq_succ (L ⟨s(u, v), hadj⟩) with h0 | ⟨j, hj⟩
    · exact absurd h0 hne0
    · fin_cases j
      exact hj

private lemma cliqueRamsey_eq_diagonalRamsey (k : ℕ) :
    SimpleGraph.cliqueRamsey k k = SimpleGraph.diagonalRamsey k := by
  classical
  have hset :
      {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k))} =
      {n : ℕ | ∀ (C : SimpleGraph (Fin n)),
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ} := by
    ext N
    simp only [Set.mem_ofPred_eq, SimpleGraph.isEdgeRamsey₂_iff]
    constructor
    · intro h C
      let L : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2) :=
        fun e ↦ if e.1 ∈ C.edgeSet then (0 : Fin 2) else 1
      have hL0 : L.labelGraph 0 = C := by
        ext u v
        rw [EdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨_, hval⟩
          by_contra hnot
          have hmem : s(u, v) ∉ C.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnot
          simp [L, hmem] at hval
        · intro huv
          have hne : u ≠ v := C.ne_of_adj huv
          have hmem : s(u, v) ∈ C.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using huv
          exact ⟨hne, by simp [L, hmem]⟩
      have hL1 : L.labelGraph 1 = Cᶜ := by
        rw [edgeLabeling_labelGraph_one_eq_compl L, hL0]
      rcases h L with h0 | h1
      · left; rwa [hL0] at h0
      · right; rwa [hL1] at h1
    · intro h L
      have hL1 : L.labelGraph 1 = (L.labelGraph 0)ᶜ :=
        edgeLabeling_labelGraph_one_eq_compl L
      rcases h (L.labelGraph 0) with h0 | h1
      · left; exact h0
      · right; rwa [hL1]
  rw [SimpleGraph.cliqueRamsey_def, SimpleGraph.edgeRamseyNumber₂_def,
      SimpleGraph.diagonalRamsey, SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey, hset]

end SimpleGraph

namespace Erdos78

open Filter Real

/--
Erdős [Er47] gave a simple probabilistic, non-constructive proof that $R(k) > C^k$ for some
constant $C > 1$. In fact $R(k) > 2^{k/2}$ for all $k \geq 3$.
-/
theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨(6 : ℝ) / 5, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  have hram : (2 ^ (k / 2) : ℕ) < SimpleGraph.diagonalRamsey k := by
    rw [← SimpleGraph.cliqueRamsey_eq_diagonalRamsey k]
    exact SimpleGraph.two_pow_div_two_lt_cliqueRamsey hk
  have hramR : ((2 : ℝ) ^ (k / 2)) < (SimpleGraph.diagonalRamsey k : ℝ) := by
    exact_mod_cast hram
  have hpow : ((6 : ℝ) / 5) ^ k ≤ (2 : ℝ) ^ (k / 2) := by
    set m : ℕ := k / 2
    set r : ℕ := k % 2
    have hm : 1 ≤ m := by omega
    have hr : r ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide))
    have hk_eq : k = 2 * m + r := by omega
    rw [hk_eq, pow_add, pow_mul]
    have hstep1 : (((6 : ℝ) / 5) ^ 2) ^ m = (((6 : ℝ) / 5) ^ 2) ^ (m - 1) * ((6 : ℝ) / 5) ^ 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hstep2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hstep1, hstep2, mul_assoc]
    have hbase : (((6 : ℝ) / 5) ^ 2) ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) := by
      gcongr
      norm_num
    have hrem : ((6 : ℝ) / 5) ^ 2 * ((6 : ℝ) / 5) ^ r ≤ 2 := by
      interval_cases r <;> norm_num
    exact mul_le_mul hbase hrem (by positivity) (by positivity)
  exact lt_of_le_of_lt hpow hramR

end Erdos78

#print axioms Erdos78.erdos_78.variants.nonconstructive
