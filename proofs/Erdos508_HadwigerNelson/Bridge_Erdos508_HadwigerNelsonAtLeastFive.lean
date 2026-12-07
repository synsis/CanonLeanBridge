import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import OAI.Geometry.PlaneColoring.Five

/-!
# Certified Cross-Repo Bridge: Hadwiger–Nelson Lower Bound ≥ 5 (`Erdos508.HadwigerNelsonAtLeastFive`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/508.lean`):
  - `Erdos508.HadwigerNelsonAtLeastFive` (`@[category research solved, AMS 52]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Geometry/PlaneColoring/Five.lean`):
  - `OAI.EuclideanFiveColor.no_proper_five_coloring`
-/

namespace LeanHarvest.Erdos508HadwigerNelsonBridge

open SimpleGraph

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph.lean`. -/
def UnitDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph V where
  Adj x y := dist x y = 1
  symm := ⟨fun _ _ h => by rw [_root_.dist_comm]; exact h⟩

/-- Isometric embedding `ℂ → EuclideanSpace ℝ (Fin 2)` sending `z ↦ (z.re, z.im)`. -/
def complexToPlane (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

lemma dist_complexToPlane (x y : ℂ) :
    dist (complexToPlane x) (complexToPlane y) = ‖x - y‖ := by
  rw [PiLp.dist_eq_of_L2]
  simp only [complexToPlane, Fin.sum_univ_two, Real.dist_eq, Complex.norm_def,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, abs_mul_abs_self]
  rfl

lemma not_colorable_five :
    ¬ (UnitDistancePlaneGraph Set.univ).Colorable 5 := by
  rintro ⟨C⟩
  apply OAI.EuclideanFiveColor.no_proper_five_coloring
  refine ⟨fun z => C ⟨complexToPlane z, Set.mem_univ _⟩, ?_⟩
  intro x y hxy
  have hadj : (UnitDistancePlaneGraph Set.univ).Adj
      ⟨complexToPlane x, Set.mem_univ _⟩ ⟨complexToPlane y, Set.mem_univ _⟩ := by
    show dist (⟨complexToPlane x, Set.mem_univ _⟩ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      ⟨complexToPlane y, Set.mem_univ _⟩ = 1
    rw [Subtype.dist_eq, dist_complexToPlane, hxy]
  exact C.valid hadj

/-- `6 ≤ χ(ℝ²)` directly from `OAI.EuclideanFiveColor.no_proper_five_coloring`. -/
theorem HadwigerNelsonAtLeastSix :
    6 ≤ SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ) := by
  change ((6 : ℕ) : ℕ∞) ≤ SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ)
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  have hle : m ≤ 5 := by omega
  exact not_colorable_five (hm.mono hle)

/-- Certified proof of `Erdos508.HadwigerNelsonAtLeastFive`: `5 ≤ χ(ℝ²)`. -/
theorem HadwigerNelsonAtLeastFive :
    5 ≤ SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ) :=
  le_trans (by norm_num) HadwigerNelsonAtLeastSix

end LeanHarvest.Erdos508HadwigerNelsonBridge

#print axioms LeanHarvest.Erdos508HadwigerNelsonBridge.HadwigerNelsonAtLeastSix
#print axioms LeanHarvest.Erdos508HadwigerNelsonBridge.HadwigerNelsonAtLeastFive
