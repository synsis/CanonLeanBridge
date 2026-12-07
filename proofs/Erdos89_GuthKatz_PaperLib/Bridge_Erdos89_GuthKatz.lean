import PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D
import PaperLib.NumberTheory.SumTwoSquares.LandauSieve

/-!
# Bridge for `FormalConjectures/ErdosProblems/89.lean`

Closes **both** unlinked `research solved` theorems in `FormalConjectures/ErdosProblems/89.lean`
with zero custom axioms and zero `@[megatheorem]` dependencies:

1. `Erdos89.erdos_89.variants.n_dvd_log_n` (**Guth–Katz 2015**, *Ann. of Math.* 181, 155–190):
   $$(n / \log n) = O(\text{minimalDistinctDistances}(\mathbb{R}^2, n))$$
   via `PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distinctDistances_core`.
2. `Erdos89.erdos_89.variants.grid_upper_bound` (**Erdős 1946 / Landau 1908**):
   $$\text{minimalDistinctDistances}(\mathbb{R}^2, n) = O(n / \sqrt{\log n})$$
   via `Nat.exists_sumTwoSqCount_le` applied to an $n$-point subset of the
   $(\lfloor\sqrt{n}\rfloor + 1) \times (\lfloor\sqrt{n}\rfloor + 1)$ integer lattice in $\mathbb{R}^2$.
-/

open Filter
open scoped Finset

namespace BridgeErdos89

/-! ### Verbatim definitions from `FormalConjecturesForMathlib/Geometry/{2d,Metric}.lean` -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry

section MetricDefs

variable {X : Type*} [MetricSpace X]

noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)

variable (X) in
noncomputable def minimalDistinctDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ points : Finset X, #points = n ∧ distinctDistances points = m}

end MetricDefs

/-! ### Helper lemmas -/

private noncomputable def gridPt (ab : ℕ × ℕ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(ab.1 : ℝ), (ab.2 : ℝ)]

private lemma gridPt_injective : Function.Injective gridPt := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h' : ![(a₁ : ℝ), (b₁ : ℝ)] = ![(a₂ : ℝ), (b₂ : ℝ)] :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective h
  have h0 : (a₁ : ℝ) = (a₂ : ℝ) := congrFun h' 0
  have h1 : (b₁ : ℝ) = (b₂ : ℝ) := congrFun h' 1
  exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)

private lemma dist_gridPt_sq (p q : ℕ × ℕ) :
    (dist (gridPt p) (gridPt q)) ^ 2 =
      (((Int.natAbs ((p.1 : ℤ) - q.1)) ^ 2 + (Int.natAbs ((p.2 : ℤ) - q.2)) ^ 2 : ℕ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  have hp0 : gridPt p 0 = (p.1 : ℝ) := by simp [gridPt]
  have hp1 : gridPt p 1 = (p.2 : ℝ) := by simp [gridPt]
  have hq0 : gridPt q 0 = (q.1 : ℝ) := by simp [gridPt]
  have hq1 : gridPt q 1 = (q.2 : ℝ) := by simp [gridPt]
  rw [hp0, hp1, hq0, hq1, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hnat : ∀ a b : ℕ, ((a : ℝ) - (b : ℝ)) ^ 2 = (((Int.natAbs ((a : ℤ) - b)) ^ 2 : ℕ) : ℝ) := by
    intro a b
    rw [Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), ← Int.cast_pow, Int.natAbs_sq]
    push_cast
    ring
  rw [hnat p.1 q.1, hnat p.2 q.2]
  push_cast
  ring

private lemma exists_finset_card_plane (n : ℕ) : ∃ P : Finset ℝ², #P = n := by
  refine ⟨(Finset.range n).image (fun k => gridPt (k, 0)), ?_⟩
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro a b h
    exact (Prod.mk.inj (gridPt_injective h)).1

private lemma distinctDistances_eq_paperLib (P : Finset ℝ²) :
    distinctDistances P = P.distinctDistances.card := by
  classical
  unfold distinctDistances distanceSet
  rw [Finset.distinctDistances_eq_image_offDiag]

private lemma exists_grid_subset_distinctDistances_le (n : ℕ) :
    ∃ P : Finset ℝ², #P = n ∧ distinctDistances P ≤ Nat.sumTwoSqCount (2 * n : ℝ) := by
  classical
  let s := Nat.sqrt n + 1
  let G : Finset ℝ² := ((Finset.range s) ×ˢ (Finset.range s)).image gridPt
  have hG_card : n ≤ #G := by
    rw [Finset.card_image_of_injective _ gridPt_injective, Finset.card_product,
      Finset.card_range]
    exact le_of_lt (Nat.lt_succ_sqrt n)
  obtain ⟨P, hPG, hPcard⟩ := Finset.exists_subset_card_eq hG_card
  refine ⟨P, hPcard, ?_⟩
  have hsub : distanceSet P ⊆
      ((Finset.Icc 1 ⌊(2 * n : ℝ)⌋₊).filter Nat.IsSumTwoSq).image (fun m : ℕ => Real.sqrt (m : ℝ)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_offDiag.mp hxy with ⟨hxP, hyP, hne⟩
    rcases Finset.mem_image.mp (hPG hxP) with ⟨p, hpG, rfl⟩
    rcases Finset.mem_image.mp (hPG hyP) with ⟨q, hqG, rfl⟩
    have hpq : p ≠ q := fun h => hne (by rw [h])
    rcases Finset.mem_product.mp hpG with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hqG with ⟨hq1, hq2⟩
    rw [Finset.mem_range] at hp1 hp2 hq1 hq2
    let dx : ℕ := Int.natAbs ((p.1 : ℤ) - q.1)
    let dy : ℕ := Int.natAbs ((p.2 : ℤ) - q.2)
    let m : ℕ := dx ^ 2 + dy ^ 2
    have hdx_le : dx ≤ Nat.sqrt n := by
      have : p.1 ≤ Nat.sqrt n ∧ q.1 ≤ Nat.sqrt n := ⟨by omega, by omega⟩
      dsimp only [dx]; omega
    have hdy_le : dy ≤ Nat.sqrt n := by
      have : p.2 ≤ Nat.sqrt n ∧ q.2 ≤ Nat.sqrt n := ⟨by omega, by omega⟩
      dsimp only [dy]; omega
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      dsimp only [m] at hm0
      have hdx0 : dx = 0 := by nlinarith
      have hdy0 : dy = 0 := by nlinarith
      have hp1q1 : p.1 = q.1 := by dsimp only [dx] at hdx0; omega
      have hp2q2 : p.2 = q.2 := by dsimp only [dy] at hdy0; omega
      exact hpq (Prod.ext hp1q1 hp2q2)
    have hsq_le : (Nat.sqrt n) ^ 2 ≤ n := by
      rw [sq]; exact Nat.sqrt_le n
    have hm_le : m ≤ 2 * n := by
      have h1 : dx ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hdx_le 2
      have h2 : dy ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hdy_le 2
      dsimp only [m]; omega
    have hfl : ⌊(2 * n : ℝ)⌋₊ = 2 * n := by
      have : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hdist_eq : Real.sqrt (m : ℝ) = dist (gridPt p) (gridPt q) := by
      have hsq := dist_gridPt_sq p q
      rw [← hsq, Real.sqrt_sq dist_nonneg]
    refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, ?_⟩, ⟨dx, dy, rfl⟩⟩, hdist_eq⟩
    rw [hfl]
    exact hm_le
  calc distinctDistances P
      = #(distanceSet P) := rfl
    _ ≤ #(((Finset.Icc 1 ⌊(2 * n : ℝ)⌋₊).filter Nat.IsSumTwoSq).image (fun m : ℕ => Real.sqrt (m : ℝ))) :=
        Finset.card_le_card hsub
    _ ≤ #((Finset.Icc 1 ⌊(2 * n : ℝ)⌋₊).filter Nat.IsSumTwoSq) := Finset.card_image_le
    _ = Nat.sumTwoSqCount (2 * n : ℝ) := rfl

/-! ### Target theorems (statements verbatim from `FormalConjectures/ErdosProblems/89.lean`) -/

namespace Erdos89

/-- Guth and Katz (2015): every set of $n$ points in $\mathbb{R}^2$ determines $\gg n / \log n$
distinct distances. -/
theorem erdos_89.variants.n_dvd_log_n :
    (fun (n : ℕ) => n / (n : ℝ).log) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ)) := by
  obtain ⟨c, hc_pos, hgk⟩ :=
    PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distinctDistances_core
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  have hne : {m : ℕ | ∃ points : Finset ℝ², #points = n ∧ distinctDistances points = m}.Nonempty := by
    obtain ⟨P, hP⟩ := exists_finset_card_plane n
    exact ⟨distinctDistances P, P, hP, rfl⟩
  obtain ⟨P, hPcard, hPdist⟩ := Nat.sInf_mem hne
  have hP2 : 2 ≤ P.card := by simpa [hPcard] using hn
  have hbd := hgk P hP2
  rw [← distinctDistances_eq_paperLib P, hPcard, hPdist] at hbd
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdiv_nonneg : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg hdiv_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hmul : c * ((n : ℝ) / Real.log (n : ℝ)) ≤ (minimalDistinctDistances ℝ² n : ℝ) := by
    simpa [mul_div_assoc, minimalDistinctDistances] using hbd
  calc (n : ℝ) / Real.log (n : ℝ)
      = c⁻¹ * (c * ((n : ℝ) / Real.log (n : ℝ))) := by
        rw [inv_mul_cancel_left₀ hc_pos.ne']
    _ ≤ c⁻¹ * (minimalDistinctDistances ℝ² n : ℝ) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)

/-- Erdős (1946) / Landau (1908): subsets of the square grid determine $O(n / \sqrt{\log n})$
distinct distances. -/
theorem erdos_89.variants.grid_upper_bound :
    (fun n => (minimalDistinctDistances ℝ² n : ℝ)) =O[atTop]
      (fun (n : ℕ) => n / (n : ℝ).log.sqrt) := by
  obtain ⟨C, hC_pos, hlandau⟩ := Nat.exists_sumTwoSqCount_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C, eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  obtain ⟨P, hPcard, hPdist⟩ := exists_grid_subset_distinctDistances_le n
  have hmin_le : minimalDistinctDistances ℝ² n ≤ Nat.sumTwoSqCount (2 * n : ℝ) := by
    have h1 : minimalDistinctDistances ℝ² n ≤ distinctDistances P :=
      Nat.sInf_le ⟨P, hPcard, rfl⟩
    exact h1.trans hPdist
  have h2n_ge : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 ≤ 2 * n by omega)
  have hlandau_n := hlandau (2 * n : ℝ) h2n_ge
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (2 * (n : ℝ))) :=
    Real.sqrt_le_sqrt hlog_le
  have hrhs_nonneg : 0 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  calc (minimalDistinctDistances ℝ² n : ℝ)
      ≤ (Nat.sumTwoSqCount (2 * n : ℝ) : ℝ) := by exact_mod_cast hmin_le
    _ ≤ C * (2 * (n : ℝ)) / Real.sqrt (Real.log (2 * (n : ℝ))) := hlandau_n
    _ ≤ C * (2 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    _ = 2 * C * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring

end Erdos89

end BridgeErdos89

#print axioms BridgeErdos89.Erdos89.erdos_89.variants.n_dvd_log_n
#print axioms BridgeErdos89.Erdos89.erdos_89.variants.grid_upper_bound
