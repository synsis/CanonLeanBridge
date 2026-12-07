import PaperLib.Combinatorics.PlanarUnitDistanceDensity.Croft

/-!
# Bridge for `FormalConjectures/ErdosProblems/232.lean` (`croft_lower_bound`)

Closes `Erdos232.erdos_232.variants.croft_lower_bound` (**Croft 1967**, *Eureka* 30, 22–26):
$$0.22936 \le m_1$$
via `EuclideanGeometry.croft_le_m1BallReal` from
`PaperLib.Combinatorics.PlanarUnitDistanceDensity.Croft`.
-/

open Filter MeasureTheory

namespace BridgeErdos232

/-! ### Verbatim definitions from `FormalConjecturesForMathlib/Geometry/2d.lean`, `ErdosProblems/214.lean`, and `ErdosProblems/232.lean` -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace Erdos214

def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

end Erdos214

namespace Erdos232

noncomputable def ballDensity (A : Set ℝ²) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : ℝ²) R)).toReal

noncomputable def upperDensity (A : Set ℝ²) : ℝ :=
  limsup (ballDensity A) atTop

noncomputable def m₁ : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
    Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d}

/-- Croft (1967): the supremal upper density $m_1$ of measurable unit-distance-avoiding subsets of
$\mathbb{R}^2$ satisfies $0.22936 \le m_1$. -/
theorem erdos_232.variants.croft_lower_bound : 0.22936 ≤ m₁ := by
  have h := EuclideanGeometry.croft_le_m1BallReal
  have hm : m₁ = EuclideanGeometry.m1BallReal := rfl
  rw [hm]
  exact (by norm_num : (0.22936 : ℝ) ≤ (22936 : ℝ) / 100000).trans h

end Erdos232

end BridgeErdos232

#print axioms BridgeErdos232.Erdos232.erdos_232.variants.croft_lower_bound
