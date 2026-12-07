import Mathlib
import Papers.arxiv_2106_11937.EuclideanKakeya

/-!
# Bridge: Two-Dimensional Kakeya Set Conjecture (`Davies 1971`)

Proves `Kakeya.kakeya_2d` from `FormalConjectures/Wikipedia/Kakeya.lean` using
`Papers.arxiv_2106_11937.dimH_eq_two_of_isEuclideanKakeyaSet` from
`google-deepmind/formal-papers-2021` (`arxiv/2106.11937`, Jiayin Liu, *On the dimension of Kakeya
sets in the first Heisenberg group*, Proc. Amer. Math. Soc. 2022, DOI `10.1090/proc/15914`).
-/

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open AffineMap MeasureTheory Metric

open scoped EuclideanGeometry

namespace Kakeya

/--
A set `S` in `ℝⁿ` is called a Kakeya set if it contains a unit line segment in every direction.
For simplicity, we omit the compactness assumption here.
For a discussion on the equivalence of definitions with and without compactness, see
[this paper](https://arxiv.org/pdf/2203.15731).
-/
def IsKakeya {n : ℕ} (S : Set (ℝ^n)) : Prop :=
  ∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S

/--
The **Kakeya set conjecture** in dimension `n`: the statement that every Kakeya set in `ℝⁿ` has
Hausdorff dimension `n`.
-/
def KakeyaSetConjectureDim (n : ℕ) : Prop :=
  ∀ S : Set (ℝ^n), IsKakeya S → dimH S = n

/--
The two-dimensional case, proved by Davies [Da71].

[Da71] Davies, R. O., _Some remarks on the Kakeya problem_. Math. Proc. Cambridge Philos. Soc. 69 (1971), no. 3, 417–421.
-/
theorem kakeya_2d : KakeyaSetConjectureDim 2 := by
  intro S hS
  apply Papers.arxiv_2106_11937.dimH_eq_two_of_isEuclideanKakeyaSet
  intro e he
  obtain ⟨a, ha⟩ := hS e he
  refine ⟨a, ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  apply ha
  refine ⟨t, ⟨ht0.le, ht1.le⟩, ?_⟩
  simp [lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

end Kakeya

#print axioms Kakeya.kakeya_2d
