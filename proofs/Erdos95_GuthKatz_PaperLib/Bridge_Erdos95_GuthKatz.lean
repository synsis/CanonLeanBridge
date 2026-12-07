import PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Verified Bridge: `FormalConjectures/ErdosProblems/95.lean` (`Erdos95.erdos_95.variants.guth_katz`) via `PaperLib`

Closes the unlinked `research solved` theorem `Erdos95.erdos_95.variants.guth_katz`
(Guth & Katz, *Ann. of Math.* 181 (2015), 155–190): for every finite planar point set
$P \subset \mathbb{R}^2$ with $|P| \ge 2$,
$$\sum_{u \in \text{distanceSet}(P)} f(u)^2 \le C \, |P|^3 \log |P|,$$
using `PaperLib.PlanarIncidence.PolynomialPartitionCore.sum_lineDegree_mul_sub_one_le` and
`distanceEnergy_le_cube_add_richPoints`.

- **Target**: `FormalConjectures/ErdosProblems/95.lean` (`@[category research solved, AMS 5 52]`,
  UNLINKED; live-verified ZERO open PRs cover `Erdos95`).
- **Upstream (`PaperLib`, Lean `v4.36.0`)**:
  `PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D` (100% axiom-clean).
- **Axioms**: strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `native_decide`.
-/

open Filter
open scoped Finset

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry

-- ============================================================================
-- Verbatim definitions from `FormalConjecturesForMathlib/Geometry/Metric.lean`
-- ============================================================================

section MetricDefs

variable {X : Type*} [MetricSpace X]

noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distanceMultiplicity (points : Finset X) (d : ℝ) : ℕ :=
  #(points.offDiag.filter fun (pair : X × X) => dist pair.1 pair.2 = d) / 2

end MetricDefs

namespace Erdos95

private lemma distanceSet_eq_distinctDistances (P : Finset ℝ²) :
    distanceSet P = P.distinctDistances := by
  classical
  unfold distanceSet
  exact (Finset.distinctDistances_eq_image_offDiag P).symm

private lemma distanceMultiplicity_le_distPairCount (P : Finset ℝ²) (r : ℝ) :
    distanceMultiplicity P r ≤ P.distPairCount r := by
  classical
  unfold distanceMultiplicity
  rw [Finset.distPairCount_def]
  have hEq :
      ((P.offDiag.filter fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = r : Finset _) : Set _) =
        {pq : ℝ² × ℝ² | pq.1 ∈ P ∧ pq.2 ∈ P ∧ pq.1 ≠ pq.2 ∧ dist pq.1 pq.2 = r} := by
    ext ⟨p, q⟩
    simp [Finset.mem_offDiag, and_assoc]
  rw [← hEq, Set.ncard_coe_finset]
  exact Nat.div_le_self _ 2

/-- Guth and Katz [GuKa15] proved the upper bound $\sum_i f(u_i)^2 \ll n^3\log n$. -/
theorem erdos_95.variants.guth_katz : ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℝ², 2 ≤ P.card →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      C * (P.card : ℝ) ^ 3 * Real.log P.card := by
  open PaperLib.PlanarIncidence.PolynomialPartitionCore in
  obtain ⟨C₀, hC₀_pos, hsum_bd⟩ := sum_lineDegree_mul_sub_one_le
  refine ⟨C₀ + 2, by linarith, fun P hP ↦ ?_⟩
  have hsum_le_energy :
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ (P.distanceEnergy 2 : ℝ) := by
    rw [distanceSet_eq_distinctDistances, Finset.distanceEnergy_def, Nat.cast_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Nat.cast_pow]
    have hle : (distanceMultiplicity P r : ℝ) ≤ (P.distPairCount r : ℝ) := by
      exact_mod_cast distanceMultiplicity_le_distPairCount P r
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  have hlog_lb : (1 / 2 : ℝ) ≤ Real.log (P.card : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hP))
  open PaperLib.PlanarIncidence.PolynomialPartitionCore in
  have hL_lines : ∀ ℓ ∈ elekesSharirLines P, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
    obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hℓ
    exact finrank_direction_elekesSharirLine p q
  open PaperLib.PlanarIncidence.PolynomialPartitionCore in
  have hE_nat : (P.distanceEnergy 2 : ℝ) ≤ (P.card : ℝ) ^ 3 +
      (∑ x ∈ intersectionPoints (elekesSharirLines P),
        lineDegree (elekesSharirLines P) x * (lineDegree (elekesSharirLines P) x - 1) : ℝ) := by
    have h1 : (P.distanceEnergy 2 : ℝ) ≤ ((P.card ^ 3 +
        ∑ x ∈ intersectionPoints (elekesSharirLines P),
          lineDegree (elekesSharirLines P) x *
            (lineDegree (elekesSharirLines P) x - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (distanceEnergy_le_cube_add_richPoints P)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sum] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : 2 ≤ lineDegree (elekesSharirLines P) x :=
      (mem_intersectionPoints_iff hL_lines).mp hx
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hP3_log : (P.card : ℝ) ^ 3 ≤ 2 * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by
    calc (P.card : ℝ) ^ 3 = 2 * (P.card : ℝ) ^ 3 * (1 / 2 : ℝ) := by ring
      _ ≤ 2 * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by gcongr
  have hsum := hsum_bd P hP
  calc ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2
      ≤ (P.distanceEnergy 2 : ℝ) := hsum_le_energy
    _ ≤ (P.card : ℝ) ^ 3 + C₀ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by
        linarith only [hE_nat, hsum]
    _ ≤ 2 * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) +
          C₀ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by linarith only [hP3_log]
    _ = (C₀ + 2) * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by ring

end Erdos95

#print axioms Erdos95.erdos_95.variants.guth_katz
