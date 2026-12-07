import OAI.Geometry.UnitDistances.Main

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos1085.erdos_1085.variants.upper_d2`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/1085.lean`,
`FormalConjecturesForMathlib/Geometry/Metric.lean`,
`FormalConjecturesForMathlib/Geometry/Euclidean.lean`):
  - `ℝ^ d` (`EuclideanSpace ℝ (Fin d)`)
  - `unitDistNum`
  - `Erdos1085.f`
  - `Erdos1085.erdos_1085.variants.upper_d2` (`@[category research solved, AMS 52]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Geometry/UnitDistances/Main.lean`):
  - `OAI.PlanarUnitDistances.main`: `∃ C β : ℝ, 0 < C ∧ 1 ≤ β ∧ β < 4 / 3 ∧ ∀ n, (u n : ℝ) ≤ C * n ^ β`

Proof architecture:
1. Show `unitDistNum s = OAI.PlanarUnitDistances.unitPairCount s` for every `s : Finset (ℝ^ 2)` via
   `p.out_eq : s(p.out.1, p.out.2) = p`.
2. Deduce `f 2 n ≤ OAI.PlanarUnitDistances.u n` via `ciSup_le'`.
3. Combine with `OAI.PlanarUnitDistances.main` (`β < 4/3`) and monotonicity of `rpow` for `n ≥ 1`
   to conclude `(fun n ↦ (f 2 n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (4/3 : ℝ))`.
-/

namespace LeanHarvest.Erdos1085UpperD2Bridge

open Filter Real
open scoped EuclideanGeometry Topology Finset Classical

/-- Verbatim notation from `FormalConjecturesForMathlib/Geometry/Euclidean.lean`. -/
scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- Verbatim definition from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

/-- Verbatim definition from `FormalConjectures/ErdosProblems/1085.lean`. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n), unitDistNum s

private lemma unitDistNum_eq_unitPairCount (s : Finset (ℝ^ 2)) :
    unitDistNum s = OAI.PlanarUnitDistances.unitPairCount s := by
  unfold unitDistNum OAI.PlanarUnitDistances.unitPairCount
  congr 1
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have h : OAI.PlanarUnitDistances.IsUnitPair p ↔ dist p.out.1 p.out.2 = 1 := by
    nth_rw 1 [← p.out_eq]
    exact OAI.PlanarUnitDistances.isUnitPair_mk p.out.1 p.out.2
  exact h.symm

private lemma f_two_le_u (n : ℕ) : f 2 n ≤ OAI.PlanarUnitDistances.u n := by
  unfold f
  apply ciSup_le'
  intro s
  apply ciSup_le'
  intro hs
  rw [unitDistNum_eq_unitPairCount, ← hs]
  exact OAI.PlanarUnitDistances.unitPairCount_le_u s

/-- Certified closure of `Erdos1085.erdos_1085.variants.upper_d2` (Spencer–Szemerédi–Trotter):
`f_2(n) = O(n^{4/3})`, deduced from OpenAI's stronger `O(n^β)` (`β < 4/3`) planar unit-distance
bound `OAI.PlanarUnitDistances.main`. -/
theorem erdos_1085_upper_d2 :
    (fun n ↦ (f 2 n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (4/3 : ℝ)) := by
  obtain ⟨C, β, hC, _hβ1, hβ43, hmain⟩ := OAI.PlanarUnitDistances.main
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (4/3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_nonneg]
  calc (f 2 n : ℝ)
      ≤ (OAI.PlanarUnitDistances.u n : ℝ) := by exact_mod_cast f_two_le_u n
    _ ≤ C * (n : ℝ) ^ β := hmain n
    _ ≤ C * (n : ℝ) ^ (4/3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hβ43.le) hC.le

#print axioms erdos_1085_upper_d2

end LeanHarvest.Erdos1085UpperD2Bridge
