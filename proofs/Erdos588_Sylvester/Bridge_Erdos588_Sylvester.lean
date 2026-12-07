/-
Verified Lean 4 bridge for FormalConjectures/ErdosProblems/588.lean:
  1. `Erdos588.erdos_588.variants.sylvester`
  2. `Erdos588.erdos_588.variants.three_lower`
  3. `Erdos588.erdos_588.variants.three_not_isLittleO`

Upstream formalization:
  google-deepmind/formal-papers-2022 :: arxiv/2204.06101
  (Adrian Dumitrescu, "The Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101)
  Specifically `Papers.arxiv_2204_06101.deltoidArrangement_theorem` (Theorem 10,
  Rigby 1980 / Füredi–Palásti 1984 / Dumitrescu 2023).

Bridge proof:
  - Polar duality about an explicit avoiding point converts `deltoidArrangement n`
    (even `n ≥ 4`) into an `n`-point configuration in `ℝ²` with `NonCollinearFor 4`
    and at least `1 + n * (n - 3) / 6` three-point lines.
  - For odd `n ≥ 5`, adding one explicit generic point avoiding all lines determined
    by the `(n - 1)`-point configuration preserves `NonCollinearFor 4` and all
    existing three-point lines, giving `≥ 1 + (n - 1) * (n - 4) / 6` three-point lines.
  - Pair double-counting gives the matching upper bound `≤ n * (n - 1) / 6`, yielding
    `|f_3(n) - n^2 / 6| ≤ n` for all `n ≥ 5`, which immediately establishes
    `sylvester`, `three_lower`, and `three_not_isLittleO`.
-/

import Papers.arxiv_2204_06101.DeltoidConstruction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace EuclideanGeometry

scoped notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A line in the plane: an affine subspace of `ℝ²` whose direction is one-dimensional. -/
def IsLine (L : AffineSubspace ℝ ℝ²) : Prop :=
  Module.finrank ℝ L.direction = 1

/-- We say a subset `S` of points is non-collinear for `n` points
if it contains no `n` points that lie on the same line. -/
def NonCollinearFor {P : Type*} [MetricSpace P] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddTorsor V P] (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

/-- The set of lines in `ℝ²` containing exactly `k` points from a given set `S`. -/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

end EuclideanGeometry

open scoped EuclideanGeometry

namespace Erdos588

open EuclideanGeometry Filter Asymptotics

/--
`numLinesWithPointsMax k n` is $f_k(n)$: the maximum number of lines containing exactly $k$
points among all sets $S$ of $n$ points in $\mathbb{R}^2$ with no $k + 1$ points on a line.
-/
noncomputable def numLinesWithPointsMax (k n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)}

open scoped Classical in
private noncomputable def determinedLinesFinset (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

private lemma mem_determinedLinesFinset_iff {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLinesFinset s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLinesFinset, Finset.mem_image, Finset.mem_offDiag]
  aesop

private lemma line_pair_eq_of_isLine {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem
    (subset_affineSpan ℝ _ (Set.mem_insert a _)) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [direction_affineSpan, vectorSpan_pair, Submodule.span_singleton_le_iff_mem]
    exact AffineSubspace.vsub_mem_direction ha hb
  · rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
    exact hL.symm

private lemma isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

private lemma sin_half_sub_ne_zero_of_fin {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
      Papers.arxiv_2204_06101.deltoidAngle n j) / 2) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd : (Papers.arxiv_2204_06101.deltoidAngle n i -
      Papers.arxiv_2204_06101.deltoidAngle n j) / 2 =
      Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ) := by
    simp only [Papers.arxiv_2204_06101.deltoidAngle]
    ring
  rw [hd]
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hneg : Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ) < 0 := by
      apply div_neg_of_neg_of_pos _ hn_pos
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hlt
      nlinarith
    have hgt_pi : -Real.pi < Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      have h1 : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
      have h2 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt_pi)
  · have hpos : 0 < Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ) := by
      apply div_pos _ hn_pos
      have : (j.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr hgt
      nlinarith
    have hlt_pi : Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      have h2 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi)

private noncomputable def avoidingPoint (n : ℕ) : ℝ² :=
  !₂[2, 1 + ∑ i : Fin n,
    |(Real.sin (3 * Papers.arxiv_2204_06101.deltoidAngle n i / 2) -
      2 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2)) /
      Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2)|]

private lemma avoidingPoint_not_mem (n : ℕ) (i : Fin n) :
    avoidingPoint n ∉ Papers.arxiv_2204_06101.deltoidLine
      (Papers.arxiv_2204_06101.deltoidAngle n i) := by
  rw [Papers.arxiv_2204_06101.mem_deltoidLine_iff]
  set θ := Papers.arxiv_2204_06101.deltoidAngle n i
  set y := 1 + ∑ j : Fin n,
    |(Real.sin (3 * Papers.arxiv_2204_06101.deltoidAngle n j / 2) -
      2 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2)) /
      Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2)|
  have hq0 : (avoidingPoint n) 0 = 2 := by simp [avoidingPoint]
  have hq1 : (avoidingPoint n) 1 = y := by simp [avoidingPoint, y]
  rw [hq0, hq1]
  intro heq
  by_cases hc : Real.cos (θ / 2) = 0
  · rw [hc, mul_zero, add_zero] at heq
    have hsq1 : Real.sin (θ / 2) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2), show Real.cos (θ / 2) ^ 2 = 0 by rw [hc]; ring]
    have hsq3 : Real.sin (3 * θ / 2) ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq (3 * θ / 2), sq_nonneg (Real.cos (3 * θ / 2))]
    have h4 : (2 * Real.sin (θ / 2)) ^ 2 = 4 := by nlinarith
    rw [heq] at h4
    linarith
  · have hy_eq : y = (Real.sin (3 * θ / 2) - 2 * Real.sin (θ / 2)) / Real.cos (θ / 2) := by
      rw [eq_div_iff hc]
      linarith
    have hterm_le :
        |(Real.sin (3 * θ / 2) - 2 * Real.sin (θ / 2)) / Real.cos (θ / 2)| ≤
          ∑ j : Fin n,
            |(Real.sin (3 * Papers.arxiv_2204_06101.deltoidAngle n j / 2) -
              2 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2)) /
              Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2)| := by
      simpa [θ] using Finset.single_le_sum
        (f := fun j : Fin n =>
          |(Real.sin (3 * Papers.arxiv_2204_06101.deltoidAngle n j / 2) -
            2 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2)) /
            Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2)|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have habs : (Real.sin (3 * θ / 2) - 2 * Real.sin (θ / 2)) / Real.cos (θ / 2) ≤
        |(Real.sin (3 * θ / 2) - 2 * Real.sin (θ / 2)) / Real.cos (θ / 2)| := le_abs_self _
    linarith

private noncomputable def deltoidC (n : ℕ) (i : Fin n) : ℝ :=
  Real.sin (3 * Papers.arxiv_2204_06101.deltoidAngle n i / 2) -
    ((avoidingPoint n) 0 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) +
     (avoidingPoint n) 1 * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2))

private lemma deltoidC_ne_zero (n : ℕ) (i : Fin n) : deltoidC n i ≠ 0 := by
  intro h
  apply avoidingPoint_not_mem n i
  rw [Papers.arxiv_2204_06101.mem_deltoidLine_iff]
  unfold deltoidC at h
  linarith

private noncomputable def dualPoint (n : ℕ) (i : Fin n) : ℝ² :=
  !₂[Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i,
     Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i]

private lemma dualPoint_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (dualPoint n) := by
  intro i j hij
  by_contra hne
  have h0 : (dualPoint n i) 0 = (dualPoint n j) 0 := congrArg (fun p : ℝ² => p 0) hij
  have h1 : (dualPoint n i) 1 = (dualPoint n j) 1 := congrArg (fun p : ℝ² => p 1) hij
  simp only [dualPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hci : deltoidC n i ≠ 0 := deltoidC_ne_zero n i
  have hcj : deltoidC n j ≠ 0 := deltoidC_ne_zero n j
  have h0' : Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) * deltoidC n j =
      Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) * deltoidC n i :=
    (div_eq_div_iff hci hcj).mp h0
  have h1' : Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) * deltoidC n j =
      Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) * deltoidC n i :=
    (div_eq_div_iff hci hcj).mp h1
  have hsin_eq :
      Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
        Papers.arxiv_2204_06101.deltoidAngle n j) / 2) =
      Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) *
        Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) -
      Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) *
        Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) := by
    rw [show (Papers.arxiv_2204_06101.deltoidAngle n i -
        Papers.arxiv_2204_06101.deltoidAngle n j) / 2 =
        Papers.arxiv_2204_06101.deltoidAngle n i / 2 -
        Papers.arxiv_2204_06101.deltoidAngle n j / 2 by ring, Real.sin_sub]
  have hmul_zero :
      Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
        Papers.arxiv_2204_06101.deltoidAngle n j) / 2) * deltoidC n j = 0 := by
    rw [hsin_eq]
    linear_combination
      Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) * h0' -
      Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) * h1'
  exact sin_half_sub_ne_zero_of_fin hn hne ((mul_eq_zero.mp hmul_zero).resolve_right hcj)

private noncomputable def dualForm (q w : ℝ²) : ℝ² →ₗ[ℝ] ℝ where
  toFun u := (w 0 - q 0) * u 0 + (w 1 - q 1) * u 1
  map_add' u v := by simp; ring
  map_smul' r u := by simp; ring

private noncomputable def dualLine (q w : ℝ²) : AffineSubspace ℝ ℝ² :=
  let v0 := w 0 - q 0
  let v1 := w 1 - q 1
  let d := v0 ^ 2 + v1 ^ 2
  AffineSubspace.mk' (!₂[v0 / d, v1 / d]) (LinearMap.ker (dualForm q w))

private lemma dualLine_denom_pos {q w : ℝ²} (hw : w ≠ q) :
    0 < (w 0 - q 0) ^ 2 + (w 1 - q 1) ^ 2 := by
  have hcoord : w 0 - q 0 ≠ 0 ∨ w 1 - q 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    ext i
    fin_cases i
    · simp; linarith [h.1]
    · simp; linarith [h.2]
  rcases hcoord with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (w 1 - q 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (w 0 - q 0)]

private lemma mem_dualLine_iff {q w u : ℝ²} (hw : w ≠ q) :
    u ∈ dualLine q w ↔ (w 0 - q 0) * u 0 + (w 1 - q 1) * u 1 = 1 := by
  have hd : (w 0 - q 0) ^ 2 + (w 1 - q 1) ^ 2 ≠ 0 := (dualLine_denom_pos hw).ne'
  rw [dualLine, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
  simp only [dualForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hrhs :
      (w 0 - q 0) * ((w 0 - q 0) / ((w 0 - q 0) ^ 2 + (w 1 - q 1) ^ 2)) +
      (w 1 - q 1) * ((w 1 - q 1) / ((w 0 - q 0) ^ 2 + (w 1 - q 1) ^ 2)) = 1 := by
    field_simp [hd]
  rw [hrhs]

private lemma isLine_dualLine {q w : ℝ²} (hw : w ≠ q) : IsLine (dualLine q w) := by
  unfold IsLine
  rw [dualLine, AffineSubspace.direction_mk']
  have hsurj : Function.Surjective (dualForm q w) := by
    intro r
    set d := (w 0 - q 0) ^ 2 + (w 1 - q 1) ^ 2
    have hd : d ≠ 0 := (dualLine_denom_pos hw).ne'
    refine ⟨!₂[r * (w 0 - q 0) / d, r * (w 1 - q 1) / d], ?_⟩
    simp only [dualForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd]
    rfl
  have hrange : LinearMap.range (dualForm q w) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (dualForm q w)
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
  omega

private lemma dualPoint_mem_dualLine_iff {n : ℕ} {w : ℝ²} (hw : w ≠ avoidingPoint n) (i : Fin n) :
    dualPoint n i ∈ dualLine (avoidingPoint n) w ↔
      w ∈ Papers.arxiv_2204_06101.deltoidLine (Papers.arxiv_2204_06101.deltoidAngle n i) := by
  rw [mem_dualLine_iff hw, Papers.arxiv_2204_06101.mem_deltoidLine_iff]
  simp only [dualPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hc : deltoidC n i ≠ 0 := deltoidC_ne_zero n i
  constructor
  · intro h
    have hmul := congrArg (fun x => x * deltoidC n i) h
    have hsimp :
        ((w 0 - (avoidingPoint n) 0) *
            (Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i) +
          (w 1 - (avoidingPoint n) 1) *
            (Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i)) *
          deltoidC n i =
        (w 0 - (avoidingPoint n) 0) * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) +
        (w 1 - (avoidingPoint n) 1) * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) := by
      field_simp [hc]
    rw [hsimp, one_mul] at hmul
    unfold deltoidC at hmul
    linarith
  · intro h
    have hnum :
        (w 0 - (avoidingPoint n) 0) * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) +
        (w 1 - (avoidingPoint n) 1) * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) =
        deltoidC n i := by
      unfold deltoidC
      linarith
    have hdiv :
        (w 0 - (avoidingPoint n) 0) *
          (Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i) +
        (w 1 - (avoidingPoint n) 1) *
          (Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i) =
        ((w 0 - (avoidingPoint n) 0) * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) +
         (w 1 - (avoidingPoint n) 1) * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2)) /
          deltoidC n i := by ring
    rw [hdiv, hnum, div_self hc]

private lemma dualLine_inj {q w₁ w₂ : ℝ²} (hw₁ : w₁ ≠ q) (hw₂ : w₂ ≠ q)
    (heq : dualLine q w₁ = dualLine q w₂) : w₁ = w₂ := by
  set a₁ := w₁ 0 - q 0
  set b₁ := w₁ 1 - q 1
  set a₂ := w₂ 0 - q 0
  set b₂ := w₂ 1 - q 1
  set d := a₁ ^ 2 + b₁ ^ 2
  have hd_pos : 0 < d := dualLine_denom_pos hw₁
  have hd : d ≠ 0 := hd_pos.ne'
  let u₀ : ℝ² := !₂[a₁ / d, b₁ / d]
  let u₁ : ℝ² := !₂[a₁ / d - b₁, b₁ / d + a₁]
  have hu₀_1 : u₀ ∈ dualLine q w₁ := by
    rw [mem_dualLine_iff hw₁]
    simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change a₁ * (a₁ / d) + b₁ * (b₁ / d) = 1
    field_simp [hd]
    rfl
  have hu₁_1 : u₁ ∈ dualLine q w₁ := by
    rw [mem_dualLine_iff hw₁]
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change a₁ * (a₁ / d - b₁) + b₁ * (b₁ / d + a₁) = 1
    field_simp [hd]
    dsimp only [d]
    ring
  have hu₀_2 : u₀ ∈ dualLine q w₂ := heq ▸ hu₀_1
  have hu₁_2 : u₁ ∈ dualLine q w₂ := heq ▸ hu₁_1
  rw [mem_dualLine_iff hw₂] at hu₀_2 hu₁_2
  simp only [u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hu₀_2 hu₁_2
  have hdot : a₂ * a₁ + b₂ * b₁ = d := by
    have hmul := congrArg (fun x => x * d) hu₀_2
    have hsimp : (a₂ * (a₁ / d) + b₂ * (b₁ / d)) * d = a₂ * a₁ + b₂ * b₁ := by
      field_simp [hd]
    change (a₂ * (a₁ / d) + b₂ * (b₁ / d)) * d = 1 * d at hmul
    linarith
  have horth : -a₂ * b₁ + b₂ * a₁ = 0 := by
    change a₂ * (a₁ / d) + b₂ * (b₁ / d) = 1 at hu₀_2
    change a₂ * (a₁ / d - b₁) + b₂ * (b₁ / d + a₁) = 1 at hu₁_2
    linarith
  have ha_eq : a₂ = a₁ := by
    have h0 : (a₂ - a₁) * d = 0 := by
      dsimp only [d]
      linear_combination a₁ * hdot - b₁ * horth
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd)
  have hb_eq : b₂ = b₁ := by
    have h0 : (b₂ - b₁) * d = 0 := by
      dsimp only [d]
      linear_combination b₁ * hdot + a₁ * horth
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd)
  ext i
  fin_cases i
  · change w₁ 0 = w₂ 0; linarith
  · change w₁ 1 = w₂ 1; linarith

private noncomputable def dualFinset (n : ℕ) : Finset ℝ² :=
  Finset.univ.image (dualPoint n)

private lemma card_dualFinset {n : ℕ} (hn : 1 ≤ n) : (dualFinset n).card = n := by
  unfold dualFinset
  rw [Finset.card_image_of_injective _ (dualPoint_injective hn), Finset.card_fin]

open scoped Classical in
private lemma card_filter_dualFinset_le_three {n : ℕ} (hn : 4 ≤ n)
    (L : AffineSubspace ℝ ℝ²) (hL : IsLine L) :
    ((dualFinset n).filter fun p => p ∈ L).card ≤ 3 := by
  by_cases hne : ((dualFinset n).filter fun p => p ∈ L).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀L : u₀ ∈ L := (Finset.mem_filter.mp hu₀).2
    have hdir_pos : 0 < Module.finrank ℝ L.direction := by rw [hL]; omega
    obtain ⟨d, hd_mem, hd_ne⟩ : ∃ d ∈ L.direction, d ≠ 0 := by
      have hne_bot : L.direction ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdir_pos
        omega
      exact Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan_eq : Submodule.span ℝ {d} = L.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem)
      · rw [finrank_span_singleton hd_ne, hL]
    let v : ℝ² := !₂[-d 1, d 0]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hd_ne
      ext i
      fin_cases i
      · have h1 := congrArg (fun p : ℝ² => p 1) hv0
        simpa [v] using h1
      · have h0 := congrArg (fun p : ℝ² => p 0) hv0
        simpa [v] using h0
    set r : ℝ := v 0 * u₀ 0 + v 1 * u₀ 1
    have hL_eq : ∀ u ∈ L, v 0 * u 0 + v 1 * u 1 = r := by
      intro u hu
      have hsub : u -ᵥ u₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hu hu₀L
      rw [← hspan_eq, Submodule.mem_span_singleton] at hsub
      obtain ⟨t, ht⟩ := hsub
      have h0 : u 0 - u₀ 0 = t * d 0 := by
        have := congrArg (fun p : ℝ² => p 0) ht
        simpa [vsub_eq_sub] using this.symm
      have h1 : u 1 - u₀ 1 = t * d 1 := by
        have := congrArg (fun p : ℝ² => p 1) ht
        simpa [vsub_eq_sub] using this.symm
      have hv0 : v 0 = -d 1 := by simp [v]
      have hv1 : v 1 = d 0 := by simp [v]
      dsimp only [r]
      rw [hv0, hv1]
      linear_combination (-d 1) * h0 + d 0 * h1
    by_cases hr : r = 0
    · have hcard_le_one : ((dualFinset n).filter fun p => p ∈ L).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p₁ hp₁ p₂ hp₂
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1 with ⟨j, _, rfl⟩
        have heq₁ := hL_eq (dualPoint n i) (Finset.mem_filter.mp hp₁).2
        have heq₂ := hL_eq (dualPoint n j) (Finset.mem_filter.mp hp₂).2
        rw [hr] at heq₁ heq₂
        simp only [dualPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at heq₁ heq₂
        have hci : deltoidC n i ≠ 0 := deltoidC_ne_zero n i
        have hcj : deltoidC n j ≠ 0 := deltoidC_ne_zero n j
        have hi0 : v 0 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) +
            v 1 * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) = 0 := by
          have := congrArg (fun x => x * deltoidC n i) heq₁
          have hs :
              (v 0 * (Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i) +
               v 1 * (Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) / deltoidC n i)) *
                deltoidC n i =
              v 0 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) +
              v 1 * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) := by
            field_simp [hci]
          linarith
        have hj0 : v 0 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) +
            v 1 * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) = 0 := by
          have := congrArg (fun x => x * deltoidC n j) heq₂
          have hs :
              (v 0 * (Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) / deltoidC n j) +
               v 1 * (Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) / deltoidC n j)) *
                deltoidC n j =
              v 0 * Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) +
              v 1 * Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) := by
            field_simp [hcj]
          linarith
        have hsin_eq :
            Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
              Papers.arxiv_2204_06101.deltoidAngle n j) / 2) =
            Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) *
              Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) -
            Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) *
              Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) := by
          rw [show (Papers.arxiv_2204_06101.deltoidAngle n i -
              Papers.arxiv_2204_06101.deltoidAngle n j) / 2 =
              Papers.arxiv_2204_06101.deltoidAngle n i / 2 -
              Papers.arxiv_2204_06101.deltoidAngle n j / 2 by ring, Real.sin_sub]
        have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
          have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
            by_contra hc
            push Not at hc
            apply hv_ne
            ext k
            fin_cases k
            · exact hc.1
            · exact hc.2
          rcases hcoord with h0 | h1
          · exact ne_of_gt (by nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)])
          · exact ne_of_gt (by nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)])
        have hmul0 : Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
            Papers.arxiv_2204_06101.deltoidAngle n j) / 2) * v 0 = 0 := by
          rw [hsin_eq]
          linear_combination
            Real.cos (Papers.arxiv_2204_06101.deltoidAngle n j / 2) * hi0 -
            Real.cos (Papers.arxiv_2204_06101.deltoidAngle n i / 2) * hj0
        have hmul1 : Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
            Papers.arxiv_2204_06101.deltoidAngle n j) / 2) * v 1 = 0 := by
          rw [hsin_eq]
          linear_combination
            Real.sin (Papers.arxiv_2204_06101.deltoidAngle n i / 2) * hj0 -
            Real.sin (Papers.arxiv_2204_06101.deltoidAngle n j / 2) * hi0
        have hsin0 : Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
            Papers.arxiv_2204_06101.deltoidAngle n j) / 2) = 0 := by
          have hcomb : Real.sin ((Papers.arxiv_2204_06101.deltoidAngle n i -
              Papers.arxiv_2204_06101.deltoidAngle n j) / 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
            linear_combination v 0 * hmul0 + v 1 * hmul1
          exact (mul_eq_zero.mp hcomb).resolve_right hv_sq
        have hij : i = j := by
          by_contra hne
          exact sin_half_sub_ne_zero_of_fin (by omega) hne hsin0
        rw [hij]
      omega
    · let w : ℝ² := avoidingPoint n + (1 / r) • v
      have hw : w ≠ avoidingPoint n := by
        intro heq
        have hzero : (1 / r) • v = 0 := by
          have := congrArg (fun x => x - avoidingPoint n) heq
          simpa [w] using this
        rcases smul_eq_zero.mp hzero with h1 | h2
        · exact hr (by simpa using h1)
        · exact hv_ne h2
      have hsub : ((dualFinset n).filter fun p => p ∈ L) ⊆
          (Finset.univ.filter fun i : Fin n =>
            w ∈ Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n i)).image (dualPoint n) := by
        intro p hp
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨i, _, rfl⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [← dualPoint_mem_dualLine_iff hw i, mem_dualLine_iff hw]
        have heq := hL_eq (dualPoint n i) (Finset.mem_filter.mp hp).2
        have hw0 : w 0 - (avoidingPoint n) 0 = v 0 / r := by simp [w]; ring
        have hw1 : w 1 - (avoidingPoint n) 1 = v 1 / r := by simp [w]; ring
        rw [hw0, hw1]
        have hdiv : v 0 / r * (dualPoint n i) 0 + v 1 / r * (dualPoint n i) 1 =
            (v 0 * (dualPoint n i) 0 + v 1 * (dualPoint n i) 1) / r := by ring
        rw [hdiv, heq, div_self hr]
      have hcard_le :
          ((dualFinset n).filter fun p => p ∈ L).card ≤
            (Finset.univ.filter fun i : Fin n =>
              w ∈ Papers.arxiv_2204_06101.deltoidLine
                (Papers.arxiv_2204_06101.deltoidAngle n i)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_image_le
      let fLine : Fin n → Set ℝ² := fun i =>
        (Papers.arxiv_2204_06101.deltoidLine (Papers.arxiv_2204_06101.deltoidAngle n i) : Set ℝ²)
      have hfLine_inj : Function.Injective fLine := by
        intro i j hij
        by_contra hne
        have hline : Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n i) =
            Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n j) := SetLike.coe_injective hij
        exact sin_half_sub_ne_zero_of_fin (by omega) hne
          ((Papers.arxiv_2204_06101.deltoidLine_eq_iff_sin_half_sub_eq_zero _ _).mp hline)
      have hset_eq :
          {M ∈ Papers.arxiv_2204_06101.deltoidArrangement n | w ∈ M} =
            fLine '' {i : Fin n | w ∈ Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n i)} := by
        ext M
        simp only [Papers.arxiv_2204_06101.deltoidArrangement, Set.mem_ofPred_eq,
          Set.mem_range, Set.mem_image, fLine]
        constructor
        · rintro ⟨⟨i, rfl⟩, hwM⟩; exact ⟨i, hwM, rfl⟩
        · rintro ⟨i, hwM, rfl⟩; exact ⟨⟨i, rfl⟩, hwM⟩
      have hmul_eq :
          LineArrangement.multiplicity (Papers.arxiv_2204_06101.deltoidArrangement n) w =
            (Finset.univ.filter fun i : Fin n =>
              w ∈ Papers.arxiv_2204_06101.deltoidLine
                (Papers.arxiv_2204_06101.deltoidAngle n i)).card := by
        rw [LineArrangement.multiplicity_def, hset_eq,
          Set.ncard_image_of_injective _ hfLine_inj]
        have hcoe :
            ({i : Fin n | w ∈ Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n i)} : Set (Fin n)) =
            ((Finset.univ.filter fun i : Fin n =>
              w ∈ Papers.arxiv_2204_06101.deltoidLine
                (Papers.arxiv_2204_06101.deltoidAngle n i)) : Set (Fin n)) := by
          ext i; simp
        rw [hcoe, Set.ncard_coe_finset]
      have hle3 := Papers.arxiv_2204_06101.deltoidArrangement_multiplicity_le_three hn w
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

open scoped Classical in
private lemma card_three_lines_dualFinset_ge {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    1 + (n * (n - 3)) / 6 ≤
      ((determinedLinesFinset (dualFinset n)).filter fun L =>
        ((dualFinset n).filter fun p => p ∈ L).card = 3).card := by
  have hthm := Papers.arxiv_2204_06101.deltoidArrangement_theorem heven hn
  have h𝒜fin : (Papers.arxiv_2204_06101.deltoidArrangement n).Finite := hthm.1
  have h𝒜arr : LineArrangement.IsLineArrangement (Papers.arxiv_2204_06101.deltoidArrangement n) :=
    hthm.2.2.1
  have ht3 : LineArrangement.pointCountOfMultiplicity
      (Papers.arxiv_2204_06101.deltoidArrangement n) 3 = 1 + (n * (n - 3)) / 6 := hthm.2.2.2.2.2.1
  set V3 := LineArrangement.verticesOfMultiplicity
    (Papers.arxiv_2204_06101.deltoidArrangement n) 3
  have hV3_fin : V3.Finite :=
    (LineArrangement.finite_vertices h𝒜fin h𝒜arr).subset
      (LineArrangement.verticesOfMultiplicity_subset_vertices _ 3)
  let V3F : Finset ℝ² := hV3_fin.toFinset
  have hV3F_card : V3F.card = 1 + (n * (n - 3)) / 6 := by
    rw [← ht3, LineArrangement.pointCountOfMultiplicity_def, Set.ncard_eq_toFinset_card _ hV3_fin]
  have hV3_ne_q : ∀ w ∈ V3F, w ≠ avoidingPoint n := by
    intro w hw heq
    subst heq
    have hw_mem : avoidingPoint n ∈ V3 := hV3_fin.mem_toFinset.mp hw
    have hmul3 : LineArrangement.multiplicity
        (Papers.arxiv_2204_06101.deltoidArrangement n) (avoidingPoint n) = 3 :=
      (LineArrangement.mem_verticesOfMultiplicity_iff.mp hw_mem).2
    have hemp : {M ∈ Papers.arxiv_2204_06101.deltoidArrangement n | avoidingPoint n ∈ M} = ∅ := by
      ext M
      simp only [Papers.arxiv_2204_06101.deltoidArrangement, Set.mem_ofPred_eq, Set.mem_range,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨i, rfl⟩ hmem
      exact avoidingPoint_not_mem n i hmem
    rw [LineArrangement.multiplicity_def, hemp, Set.ncard_empty] at hmul3
    omega
  let fLine : Fin n → Set ℝ² := fun i =>
    (Papers.arxiv_2204_06101.deltoidLine (Papers.arxiv_2204_06101.deltoidAngle n i) : Set ℝ²)
  have hfLine_inj : Function.Injective fLine := by
    intro i j hij
    by_contra hne
    have hline : Papers.arxiv_2204_06101.deltoidLine
          (Papers.arxiv_2204_06101.deltoidAngle n i) =
        Papers.arxiv_2204_06101.deltoidLine
          (Papers.arxiv_2204_06101.deltoidAngle n j) := SetLike.coe_injective hij
    exact sin_half_sub_ne_zero_of_fin (by omega) hne
      ((Papers.arxiv_2204_06101.deltoidLine_eq_iff_sin_half_sub_eq_zero _ _).mp hline)
  have hmaps : ∀ w ∈ V3F,
      dualLine (avoidingPoint n) w ∈
        (determinedLinesFinset (dualFinset n)).filter fun L =>
          ((dualFinset n).filter fun p => p ∈ L).card = 3 := by
    intro w hw
    have hw_ne : w ≠ avoidingPoint n := hV3_ne_q w hw
    have hw_mem : w ∈ V3 := hV3_fin.mem_toFinset.mp hw
    have hmul3 : LineArrangement.multiplicity
        (Papers.arxiv_2204_06101.deltoidArrangement n) w = 3 :=
      (LineArrangement.mem_verticesOfMultiplicity_iff.mp hw_mem).2
    have hset_eq :
        {M ∈ Papers.arxiv_2204_06101.deltoidArrangement n | w ∈ M} =
          fLine '' {i : Fin n | w ∈ Papers.arxiv_2204_06101.deltoidLine
            (Papers.arxiv_2204_06101.deltoidAngle n i)} := by
      ext M
      simp only [Papers.arxiv_2204_06101.deltoidArrangement, Set.mem_ofPred_eq,
        Set.mem_range, Set.mem_image, fLine]
      constructor
      · rintro ⟨⟨i, rfl⟩, hwM⟩; exact ⟨i, hwM, rfl⟩
      · rintro ⟨i, hwM, rfl⟩; exact ⟨⟨i, rfl⟩, hwM⟩
    have hcard_idx :
        (Finset.univ.filter fun i : Fin n =>
          w ∈ Papers.arxiv_2204_06101.deltoidLine
            (Papers.arxiv_2204_06101.deltoidAngle n i)).card = 3 := by
      rw [← hmul3, LineArrangement.multiplicity_def, hset_eq,
        Set.ncard_image_of_injective _ hfLine_inj]
      have hcoe :
          ({i : Fin n | w ∈ Papers.arxiv_2204_06101.deltoidLine
            (Papers.arxiv_2204_06101.deltoidAngle n i)} : Set (Fin n)) =
          ((Finset.univ.filter fun i : Fin n =>
            w ∈ Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n i)) : Set (Fin n)) := by
        ext i; simp
      rw [hcoe, Set.ncard_coe_finset]
    have hfilter_eq :
        ((dualFinset n).filter fun p => p ∈ dualLine (avoidingPoint n) w) =
          (Finset.univ.filter fun i : Fin n =>
            w ∈ Papers.arxiv_2204_06101.deltoidLine
              (Papers.arxiv_2204_06101.deltoidAngle n i)).image (dualPoint n) := by
      ext p
      simp only [dualFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hpL⟩
        exact ⟨i, (dualPoint_mem_dualLine_iff hw_ne i).mp hpL, rfl⟩
      · rintro ⟨i, hwi, rfl⟩
        exact ⟨⟨i, rfl⟩, (dualPoint_mem_dualLine_iff hw_ne i).mpr hwi⟩
    have hcard3 : ((dualFinset n).filter fun p => p ∈ dualLine (avoidingPoint n) w).card = 3 := by
      rw [hfilter_eq, Finset.card_image_of_injective _ (dualPoint_injective (by omega)), hcard_idx]
    refine Finset.mem_filter.mpr ⟨?_, hcard3⟩
    rw [mem_determinedLinesFinset_iff]
    have h1lt : 1 < ((dualFinset n).filter fun p => p ∈ dualLine (avoidingPoint n) w).card := by
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab,
      line_pair_eq_of_isLine (isLine_dualLine hw_ne)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩
  have hinj : Set.InjOn (dualLine (avoidingPoint n)) (V3F : Set ℝ²) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact dualLine_inj (hV3_ne_q w₁ hw₁) (hV3_ne_q w₂ hw₂) heq
  rw [← hV3F_card]
  exact Finset.card_le_card_of_injOn (dualLine (avoidingPoint n)) hmaps hinj

open scoped Classical in
private lemma card_three_lines_le (s : Finset ℝ²) :
    6 * ((determinedLinesFinset s).filter fun L => (s.filter fun p => p ∈ L).card = 3).card ≤
      s.card * (s.card - 1) := by
  let T := (determinedLinesFinset s).filter fun L => (s.filter fun p => p ∈ L).card = 3
  have hsub : T.biUnion (fun L => (s.filter fun p => p ∈ L).offDiag) ⊆ s.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨L, _, hpqL⟩
    rcases Finset.mem_offDiag.mp hpqL with ⟨hp, hq, hne⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (s.filter fun p => p ∈ L).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_offDiag.mp hpq₁ with ⟨hp₁, hq₁, hpq_ne⟩
    rcases Finset.mem_offDiag.mp hpq₂ with ⟨hp₂, hq₂, _⟩
    have hL₁_det : L₁ ∈ determinedLinesFinset s := (Finset.mem_filter.mp hL₁).1
    have hL₂_det : L₂ ∈ determinedLinesFinset s := (Finset.mem_filter.mp hL₂).1
    obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := mem_determinedLinesFinset_iff.mp hL₁_det
    obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := mem_determinedLinesFinset_iff.mp hL₂_det
    have h1 := line_pair_eq_of_isLine (isLine_pair hab₁) (Finset.mem_filter.mp hp₁).2
      (Finset.mem_filter.mp hq₁).2 hpq_ne
    have h2 := line_pair_eq_of_isLine (isLine_pair hab₂) (Finset.mem_filter.mp hp₂).2
      (Finset.mem_filter.mp hq₂).2 hpq_ne
    exact hne (h1.symm.trans h2)
  have hcard_union :
      (T.biUnion fun L => (s.filter fun p => p ∈ L).offDiag).card = 6 * T.card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ L ∈ T, ((s.filter fun p => p ∈ L).offDiag).card = 6 := by
      intro L hL
      have h3 : (s.filter fun p => p ∈ L).card = 3 := (Finset.mem_filter.mp hL).2
      rw [Finset.offDiag_card, h3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (T.biUnion fun L => (s.filter fun p => p ∈ L).offDiag).card ≤ s.offDiag.card :=
    Finset.card_le_card hsub
  rw [hcard_union, Finset.offDiag_card] at hle
  have hsq : s.card * s.card - s.card = s.card * (s.card - 1) := by
    cases h : s.card with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  dsimp only [T] at hle
  omega

open scoped Classical in
/-- Bridge between `linesWithPointsFor 3 (s : Set ℝ²)` and `determinedLinesFinset s`. -/
private lemma linesWithPointsFor_three_eq_coe_finset (s : Finset ℝ²) :
    linesWithPointsFor 3 (s : Set ℝ²) =
      (((determinedLinesFinset s).filter fun L => (s.filter fun p => p ∈ L).card = 3) :
        Set (AffineSubspace ℝ ℝ²)) := by
  ext L
  simp only [linesWithPointsFor, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
    mem_determinedLinesFinset_iff]
  have hcard : ((L : Set ℝ²) ∩ (s : Set ℝ²)).ncard = (s.filter fun p => p ∈ L).card := by
    have hset : ((L : Set ℝ²) ∩ (s : Set ℝ²)) = ((s.filter fun p => p ∈ L) : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [hcard]
  constructor
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hc⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hc⟩
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hc⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hc⟩

open scoped Classical in
private lemma nonCollinearFor_four_of_forall_line_le_three (s : Finset ℝ²)
    (hle : ∀ L : AffineSubspace ℝ ℝ², IsLine L → (s.filter fun p => p ∈ L).card ≤ 3) :
    NonCollinearFor 4 (s : Set ℝ²) := by
  intro A hAs hAfin hAcard hcol
  have h1lt : 1 < hAfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card A hAfin]
    omega
  obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp h1lt
  have ha : a ∈ A := hAfin.mem_toFinset.mp haF
  have hb : b ∈ A := hAfin.mem_toFinset.mp hbF
  have hsubL : A ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    have hle_dir : vectorSpan ℝ A ≤ vectorSpan ℝ ({a, b} : Set ℝ²) := by
      have hfin1 : Module.finrank ℝ (vectorSpan ℝ A) ≤ 1 :=
        collinear_iff_finrank_le_one.mp hcol
      have hpair_le : vectorSpan ℝ ({a, b} : Set ℝ²) ≤ vectorSpan ℝ A :=
        vectorSpan_mono ℝ (Set.pair_subset ha hb)
      have hpair_fin : Module.finrank ℝ (vectorSpan ℝ ({a, b} : Set ℝ²)) = 1 := by
        rw [vectorSpan_pair]
        exact finrank_span_singleton (vsub_ne_zero.mpr hab)
      have heq := Submodule.eq_of_le_of_finrank_le hpair_le (by omega)
      exact heq.ge
    intro x hx
    have hxa : x -ᵥ a ∈ vectorSpan ℝ ({a, b} : Set ℝ²) :=
      hle_dir (vsub_mem_vectorSpan ℝ hx ha)
    have ha_mem : a ∈ line[ℝ, a, b] := subset_affineSpan ℝ _ (Set.mem_insert a _)
    rw [← direction_affineSpan] at hxa
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hxa ha_mem
  have hA_sub_filter : A ⊆ ((s.filter fun p => p ∈ line[ℝ, a, b]) : Set ℝ²) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hAs hx, hsubL hx⟩
  have hncard_le := Set.ncard_le_ncard hA_sub_filter (Finset.finite_toSet _)
  rw [hAcard, Set.ncard_coe_finset] at hncard_le
  have h3 := hle (line[ℝ, a, b]) (isLine_pair hab)
  omega

open scoped Classical in
/-- Generic point outside `s` and outside every line determined by two distinct points of `s`. -/
private lemma exists_generic_point (s : Finset ℝ²) :
    ∃ p₀ : ℝ², p₀ ∉ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → p₀ ∉ line[ℝ, a, b] := by
  let x₀ : ℝ := 1 + ∑ p ∈ s, |p 0|
  let F : ℝ² × ℝ² → ℝ := fun pq =>
    |pq.1 1 + (pq.2 1 - pq.1 1) / (pq.2 0 - pq.1 0) * (x₀ - pq.1 0)|
  let y₀ : ℝ := 1 + ∑ pq ∈ s.offDiag, F pq
  let p₀ : ℝ² := !₂[x₀, y₀]
  have hx₀_gt : ∀ a ∈ s, a 0 < x₀ := by
    intro a ha
    have h1 : |a 0| ≤ ∑ p ∈ s, |p 0| :=
      Finset.single_le_sum (f := fun p : ℝ² => |p 0|) (fun p _ => abs_nonneg (p 0)) ha
    have h2 : a 0 ≤ |a 0| := le_abs_self _
    dsimp only [x₀]
    linarith
  refine ⟨p₀, ?_, ?_⟩
  · intro hp₀
    have hgt := hx₀_gt p₀ hp₀
    have hp₀0 : p₀ 0 = x₀ := by simp [p₀]
    linarith
  · intro a ha b hb hab hp₀L
    have hsub : p₀ -ᵥ a ∈ (line[ℝ, a, b]).direction :=
      AffineSubspace.vsub_mem_direction hp₀L (subset_affineSpan ℝ _ (Set.mem_insert a _))
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hsub
    obtain ⟨t, ht⟩ := hsub
    have h0 : x₀ - a 0 = t * (a 0 - b 0) := by
      have := congrArg (fun p : ℝ² => p 0) ht
      simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        p₀, Matrix.cons_val_zero] at this
      linarith
    have h1 : y₀ - a 1 = t * (a 1 - b 1) := by
      have := congrArg (fun p : ℝ² => p 1) ht
      simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        p₀, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
    have hba0 : b 0 - a 0 ≠ 0 := by
      intro hzero
      have hab0 : a 0 - b 0 = 0 := by linarith
      rw [hab0, mul_zero] at h0
      have hgt := hx₀_gt a ha
      linarith
    have ht_eq : -t = (x₀ - a 0) / (b 0 - a 0) := by
      rw [eq_div_iff hba0]
      linarith
    have hy₀_eq : y₀ = a 1 + (b 1 - a 1) / (b 0 - a 0) * (x₀ - a 0) := by
      have h1' : y₀ - a 1 = (-t) * (b 1 - a 1) := by linarith
      rw [ht_eq] at h1'
      field_simp [hba0] at h1' ⊢
      linarith
    have hmem_off : (a, b) ∈ s.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    have hterm_le : F (a, b) ≤ ∑ pq ∈ s.offDiag, F pq :=
      Finset.single_le_sum (f := F) (fun pq _ => abs_nonneg _) hmem_off
    have habs : a 1 + (b 1 - a 1) / (b 0 - a 0) * (x₀ - a 0) ≤ F (a, b) := le_abs_self _
    dsimp only [y₀] at hy₀_eq
    linarith

/-- Upper bound `numLinesWithPointsMax 3 n ≤ n * (n - 1) / 6` for all `n`. -/
private lemma numLinesWithPointsMax_three_le (n : ℕ) :
    numLinesWithPointsMax 3 n ≤ n * (n - 1) / 6 := by
  classical
  unfold numLinesWithPointsMax
  apply csSup_le'
  rintro r ⟨S, hScard, hSfin, _, rfl⟩
  let s : Finset ℝ² := hSfin.toFinset
  have hs_coe : (s : Set ℝ²) = S := hSfin.coe_toFinset
  have hs_card : s.card = n := by
    rw [← hScard, Set.ncard_eq_toFinset_card S hSfin]
  rw [← hs_coe, linesWithPointsFor_three_eq_coe_finset s, Set.ncard_coe_finset]
  have hle := card_three_lines_le s
  rw [hs_card] at hle
  omega

/-- Lower bound `1 + (n - 1) * (n - 4) / 6 ≤ numLinesWithPointsMax 3 n` for all `n ≥ 5`. -/
private lemma numLinesWithPointsMax_three_ge {n : ℕ} (hn : 5 ≤ n) :
    1 + ((n - 1) * (n - 4)) / 6 ≤ numLinesWithPointsMax 3 n := by
  classical
  have hbdd : BddAbove {((linesWithPointsFor 3 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (3 + 1) S)} := by
    refine ⟨n * (n - 1) / 6, ?_⟩
    rintro r ⟨S, hScard, hSfin, _, rfl⟩
    let s : Finset ℝ² := hSfin.toFinset
    have hs_coe : (s : Set ℝ²) = S := hSfin.coe_toFinset
    have hs_card : s.card = n := by
      rw [← hScard, Set.ncard_eq_toFinset_card S hSfin]
    rw [← hs_coe, linesWithPointsFor_three_eq_coe_finset s, Set.ncard_coe_finset]
    have hle := card_three_lines_le s
    rw [hs_card] at hle
    omega
  by_cases heven : Even n
  · -- Even n ≥ 6: use dualFinset n directly
    let s := dualFinset n
    have hcard : (s : Set ℝ²).ncard = n := by
      rw [Set.ncard_coe_finset]
      exact card_dualFinset (by omega)
    have hnoncol : NonCollinearFor (3 + 1) (s : Set ℝ²) :=
      nonCollinearFor_four_of_forall_line_le_three s
        (fun L hL => card_filter_dualFinset_le_three (by omega) L hL)
    have hmem : (linesWithPointsFor 3 (s : Set ℝ²)).ncard ∈
        {((linesWithPointsFor 3 S).ncard) | (S : Set ℝ²)
          (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (3 + 1) S)} :=
      ⟨(s : Set ℝ²), hcard, Finset.finite_toSet s, hnoncol, rfl⟩
    have hge1 : 1 + (n * (n - 3)) / 6 ≤ (linesWithPointsFor 3 (s : Set ℝ²)).ncard := by
      rw [linesWithPointsFor_three_eq_coe_finset s, Set.ncard_coe_finset]
      exact card_three_lines_dualFinset_ge heven (by omega)
    have hmono : ((n - 1) * (n - 4)) / 6 ≤ (n * (n - 3)) / 6 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    exact le_trans (by omega) (le_trans hge1 (le_csSup hbdd hmem))
  · -- Odd n ≥ 5: let m = n - 1 (even, ≥ 4) and add one generic point p₀
    set m := n - 1
    have hm_even : Even m := by
      rw [Nat.not_even_iff_odd] at heven
      rcases heven with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hm4 : 4 ≤ m := by omega
    let s := dualFinset m
    obtain ⟨p₀, hp₀_not_mem, hp₀_not_line⟩ := exists_generic_point s
    let s' : Finset ℝ² := insert p₀ s
    have hs'_card : (s' : Set ℝ²).ncard = n := by
      rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hp₀_not_mem,
        card_dualFinset (by omega)]
      omega
    have hs'_le3 : ∀ L : AffineSubspace ℝ ℝ², IsLine L → (s'.filter fun p => p ∈ L).card ≤ 3 := by
      intro L hL
      by_cases hp₀L : p₀ ∈ L
      · have hsL_le1 : (s.filter fun p => p ∈ L).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          by_contra hab
          have hLeq := line_pair_eq_of_isLine hL (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).2 hab
          exact hp₀_not_line a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
            (hLeq.symm ▸ hp₀L)
        have hsub : (s'.filter fun p => p ∈ L) ⊆ insert p₀ (s.filter fun p => p ∈ L) := by
          intro p hp
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hp).1 with rfl | hps
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hps, (Finset.mem_filter.mp hp).2⟩)
        have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        omega
      · have hfilt : (s'.filter fun p => p ∈ L) = (s.filter fun p => p ∈ L) := by
          ext p
          simp only [s', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hps, hpL⟩
            · exact (hp₀L hpL).elim
            · exact ⟨hps, hpL⟩
          · rintro ⟨hps, hpL⟩
            exact ⟨Or.inr hps, hpL⟩
        rw [hfilt]
        exact card_filter_dualFinset_le_three hm4 L hL
    have hnoncol : NonCollinearFor (3 + 1) (s' : Set ℝ²) :=
      nonCollinearFor_four_of_forall_line_le_three s' hs'_le3
    have hmem : (linesWithPointsFor 3 (s' : Set ℝ²)).ncard ∈
        {((linesWithPointsFor 3 S).ncard) | (S : Set ℝ²)
          (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (3 + 1) S)} :=
      ⟨(s' : Set ℝ²), hs'_card, Finset.finite_toSet s', hnoncol, rfl⟩
    have hsub_lines :
        ((determinedLinesFinset s).filter fun L => (s.filter fun p => p ∈ L).card = 3) ⊆
        ((determinedLinesFinset s').filter fun L => (s'.filter fun p => p ∈ L).card = 3) := by
      intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLdet, hL3⟩
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_determinedLinesFinset_iff.mp hLdet
      have hp₀L : p₀ ∉ line[ℝ, a, b] := hp₀_not_line a ha b hb hab
      have hfilt : (s'.filter fun p => p ∈ line[ℝ, a, b]) = (s.filter fun p => p ∈ line[ℝ, a, b]) := by
        ext p
        simp only [s', Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hps, hpL⟩
          · exact (hp₀L hpL).elim
          · exact ⟨hps, hpL⟩
        · rintro ⟨hps, hpL⟩
          exact ⟨Or.inr hps, hpL⟩
      refine Finset.mem_filter.mpr ⟨?_, by rw [hfilt]; exact hL3⟩
      rw [mem_determinedLinesFinset_iff]
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, hab, rfl⟩
    have hge1 : 1 + (m * (m - 3)) / 6 ≤ (linesWithPointsFor 3 (s' : Set ℝ²)).ncard := by
      rw [linesWithPointsFor_three_eq_coe_finset s', Set.ncard_coe_finset]
      exact le_trans (card_three_lines_dualFinset_ge hm_even hm4) (Finset.card_le_card hsub_lines)
    have hm_sub : m - 3 = n - 4 := by omega
    rw [hm_sub] at hge1
    exact le_trans hge1 (le_csSup hbdd hmem)

private lemma abs_numLinesWithPointsMax_sub_le {n : ℕ} (hn : 5 ≤ n) :
    |(numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6| ≤ (n : ℝ) := by
  have hhi_nat := numLinesWithPointsMax_three_le n
  have hlo_nat := numLinesWithPointsMax_three_ge hn
  have hhi_real : (numLinesWithPointsMax 3 n : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by
    have h1 : 6 * numLinesWithPointsMax 3 n ≤ n * (n - 1) := by omega
    have h2 : (6 * numLinesWithPointsMax 3 n : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [h3] at h2
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hlo_real : (n : ℝ) ^ 2 / 6 - (n : ℝ) ≤ (numLinesWithPointsMax 3 n : ℝ) := by
    have h1 : (n - 1) * (n - 4) ≤ 6 * (1 + ((n - 1) * (n - 4)) / 6) := by omega
    have h2 : ((n - 1) * (n - 4) : ℕ) ≤ 6 * numLinesWithPointsMax 3 n := by omega
    have h3 : (((n - 1) * (n - 4) : ℕ) : ℝ) ≤ 6 * (numLinesWithPointsMax 3 n : ℝ) := by
      exact_mod_cast h2
    have h4 : (((n - 1) * (n - 4) : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 4) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
      norm_num
    rw [h4] at h3
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/--
Sylvester showed (see [BGS74]) that
$$f_3(n) = \frac{n^2}{6} + O(n).$$
-/
theorem erdos_588.variants.sylvester :
    (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨5, fun n hn => ?_⟩⟩
  calc ‖(numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6‖
      = |(numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6| := Real.norm_eq_abs _
    _ ≤ (n : ℝ) := abs_numLinesWithPointsMax_sub_le hn
    _ = 1 * ‖(n : ℝ)‖ := by rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]

/--
Burr, Grünbaum, and Sloane [BGS74] and Füredi and Palásti [FuPa84] gave constructions which
show that
$$f_3(n) \geq \left(\frac{1}{6} + o(1)\right) n^2.$$
-/
theorem erdos_588.variants.three_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (numLinesWithPointsMax 3 n : ℝ) := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max 5 ⌈1 / ε⌉₊, fun n hn => ?_⟩
  have hn5 : 5 ≤ n := le_trans (le_max_left _ _) hn
  have h1 : 1 / ε ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have h2 : 1 ≤ ε * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hε.le
    have hs : ε * (1 / ε) = 1 := by field_simp [hε.ne']
    linarith
  have habs := abs_numLinesWithPointsMax_sub_le hn5
  have hlo : (n : ℝ) ^ 2 / 6 - (n : ℝ) ≤ (numLinesWithPointsMax 3 n : ℝ) := by
    linarith [(abs_le.mp habs).1]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/--
The restriction to $k \geq 4$ in `Erdos588.erdos_588` is necessary: $f_3(n)$ is not $o(n^2)$.
This follows from `Erdos588.erdos_588.variants.sylvester`.
-/
theorem erdos_588.variants.three_not_isLittleO :
    ¬ (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro h
  have hsmall := (Asymptotics.isLittleO_iff.mp h) (show (0 : ℝ) < 1 / 24 by norm_num)
  have hbig := erdos_588.variants.three_lower (1 / 12) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hbig
  let n : ℕ := max 1 (max N₁ N₂)
  have hn1 : 1 ≤ n := le_max_left _ _
  have h1 := hN₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 := hN₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg _)] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hn1)
  nlinarith

end Erdos588

#print axioms Erdos588.erdos_588.variants.sylvester
#print axioms Erdos588.erdos_588.variants.three_lower
#print axioms Erdos588.erdos_588.variants.three_not_isLittleO
