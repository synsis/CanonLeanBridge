/-
Verified Lean 4 bridge for FormalConjectures/ErdosProblems/211.lean
(`Erdos211.erdos_211.variants.sharpness`, Burr–Grünbaum–Sloane 1974 / Füredi–Palásti 1984).

Upstream formalization:
  google-deepmind/formal-papers-2022 :: arxiv/2204.06101
  (Adrian Dumitrescu, "The Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101)
  Specifically `Papers.arxiv_2204_06101.deltoidArrangement_theorem` (Theorem 10,
  Rigby 1980 / Füredi–Palásti 1984 / Dumitrescu 2023).

Bridge proof:
  Dualizes the `n`-line deltoid arrangement (`n = 2 * (i + 2)`) via polar duality
  about a point `q ∈ ℝ²` avoiding all `n` deltoid lines, producing a `Finset ℝ²`
  of cardinality `n` with at most `3` points on any line and at least
  `1 + n * (n - 3) / 6` (and at most `n * (n - 1) / 6`) three-point lines.
-/

import Papers.arxiv_2204_06101.DeltoidConstruction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace EuclideanGeometry

scoped notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A line in the plane: an affine subspace of `ℝ²` whose direction is one-dimensional. -/
def IsLine (L : AffineSubspace ℝ ℝ²) : Prop :=
  Module.finrank ℝ L.direction = 1

end EuclideanGeometry

open scoped EuclideanGeometry

namespace Erdos211

open EuclideanGeometry Filter
open scoped Topology

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

private lemma mem_determinedLines_iff {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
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

/-- Explicit point `q ∈ ℝ²` avoiding all `n` deltoid lines. -/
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

/-- Polar dual point of the `i`-th deltoid line with respect to `avoidingPoint n`. -/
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
  classical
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
    · -- Line through origin: meets dualFinset n in at most 1 point!
      have hcard_le_one : ((dualFinset n).filter fun p => p ∈ L).card ≤ 1 := by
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
    · -- Line not through origin: dual to w = avoidingPoint n + (1 / r) • v
      let w : ℝ² := avoidingPoint n + (1 / r) • v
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
        have hw0 : w 0 - (avoidingPoint n) 0 = v 0 / r := by
          simp [w]; ring
        have hw1 : w 1 - (avoidingPoint n) 1 = v 1 / r := by
          simp [w]; ring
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
      -- Connect this finset card to LineArrangement.multiplicity (deltoidArrangement n) w ≤ 3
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
        · rintro ⟨⟨i, rfl⟩, hwM⟩
          exact ⟨i, hwM, rfl⟩
        · rintro ⟨i, hwM, rfl⟩
          exact ⟨⟨i, rfl⟩, hwM⟩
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
      ((determinedLines (dualFinset n)).filter fun L =>
        ((dualFinset n).filter fun p => p ∈ L).card = 3).card := by
  classical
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
        (determinedLines (dualFinset n)).filter fun L =>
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
    rw [mem_determinedLines_iff]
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
    6 * ((determinedLines s).filter fun L => (s.filter fun p => p ∈ L).card = 3).card ≤
      s.card * (s.card - 1) := by
  classical
  let T := (determinedLines s).filter fun L => (s.filter fun p => p ∈ L).card = 3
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
    have hL₁_det : L₁ ∈ determinedLines s := (Finset.mem_filter.mp hL₁).1
    have hL₂_det : L₂ ∈ determinedLines s := (Finset.mem_filter.mp hL₂).1
    obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := mem_determinedLines_iff.mp hL₁_det
    obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := mem_determinedLines_iff.mp hL₂_det
    have hisL₁ : IsLine (line[ℝ, a₁, b₁]) := by
      unfold IsLine
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hab₁)
    have hisL₂ : IsLine (line[ℝ, a₂, b₂]) := by
      unfold IsLine
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hab₂)
    have h1 := line_pair_eq_of_isLine hisL₁ (Finset.mem_filter.mp hp₁).2
      (Finset.mem_filter.mp hq₁).2 hpq_ne
    have h2 := line_pair_eq_of_isLine hisL₂ (Finset.mem_filter.mp hp₂).2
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
/-- There are arbitrarily large configurations with no four collinear points and
$\sim n^2/6$ three-point lines, constructed by Burr, Grünbaum, and Sloane [BGS74]
and Füredi and Palásti [FuPa84]. The index need not equal the number of points. -/
theorem erdos_211.variants.sharpness :
  ∃ s : ℕ → Finset ℝ²,
    Tendsto (fun i => (s i).card) atTop atTop ∧
    (∀ (i : ℕ) (L : AffineSubspace ℝ ℝ²), IsLine L →
      ((s i).filter fun p => p ∈ L).card ≤ 3) ∧
    Tendsto (fun i =>
      (((determinedLines (s i)).filter fun L => ((s i).filter fun p => p ∈ L).card = 3).card : ℝ) /
        ((s i).card : ℝ) ^ 2) atTop (nhds (1 / 6 : ℝ)) := by
  refine ⟨fun i => dualFinset (2 * (i + 2)), ?_, ?_, ?_⟩
  · -- (s i).card = 2 * (i + 2) → ∞
    have hcard : (fun i => (dualFinset (2 * (i + 2))).card) = fun i => 2 * (i + 2) := by
      ext i
      exact card_dualFinset (by omega)
    rw [hcard]
    exact tendsto_atTop_mono (fun i => by omega : ∀ i, i ≤ 2 * (i + 2)) tendsto_id
  · -- Every line meets s i in at most 3 points
    intro i L hL
    exact card_filter_dualFinset_le_three (n := 2 * (i + 2)) (by omega) L hL
  · -- Squeeze ratio between (n*(n-3)/6)/n^2 and (n*(n-1)/6)/n^2 → 1/6
    let f : ℕ → ℝ := fun i =>
      (((determinedLines (dualFinset (2 * (i + 2)))).filter fun L =>
        ((dualFinset (2 * (i + 2))).filter fun p => p ∈ L).card = 3).card : ℝ) /
        ((dualFinset (2 * (i + 2))).card : ℝ) ^ 2
    let lo : ℕ → ℝ := fun i =>
      let n : ℝ := (2 * (i + 2) : ℕ)
      (1 / 6 : ℝ) - 1 / (2 * n)
    let hi : ℕ → ℝ := fun i => (1 / 6 : ℝ)
    have hlo_le : ∀ i : ℕ, lo i ≤ f i := by
      intro i
      dsimp only [lo, f]
      set m : ℕ := 2 * (i + 2)
      have hm4 : 4 ≤ m := by omega
      have hcard : (dualFinset m).card = m := card_dualFinset (by omega)
      rw [hcard]
      have hge := card_three_lines_dualFinset_ge ⟨i + 2, by omega⟩ hm4
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hdiv : ((m * (m - 3) : ℕ) : ℝ) / 6 ≤ ((1 + (m * (m - 3)) / 6 : ℕ) : ℝ) := by
        have hnat : m * (m - 3) ≤ 6 * (1 + m * (m - 3) / 6) := by omega
        have hcast : ((m * (m - 3) : ℕ) : ℝ) ≤ 6 * ((1 + m * (m - 3) / 6 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hsub : ((m * (m - 3) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 3) := by
        have h3 : 3 ≤ m := by omega
        rw [Nat.cast_mul, Nat.cast_sub h3]
        norm_num
      have hge_real : ((1 + m * (m - 3) / 6 : ℕ) : ℝ) ≤
          (((determinedLines (dualFinset m)).filter fun L =>
            ((dualFinset m).filter fun p => p ∈ L).card = 3).card : ℝ) := by
        exact_mod_cast hge
      have hnum : (m : ℝ) * ((m : ℝ) - 3) / 6 ≤
          (((determinedLines (dualFinset m)).filter fun L =>
            ((dualFinset m).filter fun p => p ∈ L).card = 3).card : ℝ) := by
        linarith
      rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
      have hlhs : ((1 / 6 : ℝ) - 1 / (2 * (m : ℝ))) * (m : ℝ) ^ 2 =
          (m : ℝ) * ((m : ℝ) - 3) / 6 := by
        field_simp [hm_pos.ne']
        ring
      linarith
    have hhi_le : ∀ i : ℕ, f i ≤ hi i := by
      intro i
      dsimp only [f, hi]
      set m : ℕ := 2 * (i + 2)
      have hcard : (dualFinset m).card = m := card_dualFinset (by omega)
      rw [hcard]
      have hle := card_three_lines_le (dualFinset m)
      rw [hcard] at hle
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hle_real : 6 * (((determinedLines (dualFinset m)).filter fun L =>
          ((dualFinset m).filter fun p => p ∈ L).card = 3).card : ℝ) ≤
          (m : ℝ) * ((m : ℝ) - 1) := by
        have h1 : 1 ≤ m := by omega
        have hc : (6 * ((determinedLines (dualFinset m)).filter fun L =>
            ((dualFinset m).filter fun p => p ∈ L).card = 3).card : ℝ) ≤
            ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_mul, Nat.cast_sub h1] at hc
        simpa using hc
      rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
      nlinarith
    have hlo_tendsto : Tendsto lo atTop (nhds (1 / 6 : ℝ)) := by
      have hinv : Tendsto (fun i : ℕ => 1 / (2 * ((2 * (i + 2) : ℕ) : ℝ))) atTop (nhds 0) := by
        have hnat : Tendsto (fun i : ℕ => 2 * ((2 * (i + 2) : ℕ) : ℝ)) atTop atTop := by
          refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
          push_cast
          linarith
        exact tendsto_const_nhds.div_atTop hnat
      simpa [lo] using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto tendsto_const_nhds hlo_le hhi_le

end Erdos211

#print axioms Erdos211.erdos_211.variants.sharpness
