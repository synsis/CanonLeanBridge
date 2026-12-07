import Papers.arxiv_2607_06073.TripleSumBound

open Set MeasureTheory

namespace Green3

/-- Suppose that $A \subset [0,1]$ is open and has measure greater than $\frac{1}{3}$. Is there a
solution to $xy = z$ with $x, y, z \in A$?

The answer is yes. [FGY26] prove that an open product-free subset of $(0,1)$ has measure strictly
less than $\frac{1}{3}$. -/
theorem green_3 :
    ∀ A : Set ℝ,
      IsOpen A → A ⊆ Icc 0 1 → volume A > 1/3 →
        ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z := by
  intro A hAo hA hvol
  have hA_Ioo : A ⊆ Ioo (0 : ℝ) 1 := by
    rw [← interior_Icc]
    exact interior_maximal hA hAo
  by_contra hno
  have hAmf : Set.IsMulFree A := fun x hx y hy hxy ↦ hno ⟨x, y, x * y, hx, hy, hxy, rfl⟩
  have hlt : volume A < 1 / 3 :=
    Papers.arxiv_2607_06073.volume_lt_one_third_of_isOpen_isMulFree hAo hA_Ioo hAmf
  exact not_lt_of_gt hvol hlt

end Green3

#print axioms Green3.green_3
