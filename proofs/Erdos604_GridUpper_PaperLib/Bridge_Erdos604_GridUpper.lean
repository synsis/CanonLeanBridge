import PaperLib.NumberTheory.SumTwoSquares.LandauSieve

/-!
# Bridge for `FormalConjectures/ErdosProblems/604.lean` (`grid_upper_bound`)

Closes `Erdos604.erdos_604.variants.grid_upper_bound` (**Erdős 1946 / Landau 1908**):
$$\text{pinnedDistinctDistances}(n) = O(n / \sqrt{\log n})$$
via `Nat.exists_sumTwoSqCount_le` applied to an $n$-point subset of the
$(\lfloor\sqrt{n}\rfloor + 1) \times (\lfloor\sqrt{n}\rfloor + 1)$ integer lattice in $\mathbb{R}^2$,
using the elementary bound $\max_{x \in A} d_A(x) \le \#\text{distanceSet}(A)$.
-/

open Filter
open scoped Finset

namespace BridgeErdos604

/-! ### Verbatim definitions from `FormalConjecturesForMathlib/Geometry/{2d,Metric}.lean` and `ErdosProblems/604.lean` -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry

section MetricDefs

variable {X : Type*} [MetricSpace X]

noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)

open Classical in
noncomputable def distinctDistancesFrom (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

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

private lemma distinctDistancesFrom_le_distinctDistances {X : Type*} [MetricSpace X]
    (A : Finset X) {x : X} (hx : x ∈ A) :
    distinctDistancesFrom A x ≤ distinctDistances A := by
  classical
  unfold distinctDistancesFrom distinctDistances distanceSet
  refine Finset.card_le_card fun d hd => ?_
  rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
  rcases Finset.mem_erase.mp hy with ⟨hyx, hyA⟩
  exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_offDiag.mpr ⟨hyA, hx, hyx⟩, rfl⟩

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

/-! ### Target theorem (statement verbatim from `FormalConjectures/ErdosProblems/604.lean`) -/

namespace Erdos604

noncomputable def pinnedDistinctDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Finset ℝ², #A = n ∧ A.sup (distinctDistancesFrom A) = m}

/-- Erdős (1946) / Landau (1908): subsets of the square grid have every point determining
$O(n / \sqrt{\log n})$ distinct distances to the remaining points. -/
theorem erdos_604.variants.grid_upper_bound :
    (fun n => (pinnedDistinctDistances n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt) := by
  obtain ⟨C, hC_pos, hlandau⟩ := Nat.exists_sumTwoSqCount_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C, eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  obtain ⟨P, hPcard, hPdist⟩ := exists_grid_subset_distinctDistances_le n
  have hsup_le : P.sup (distinctDistancesFrom P) ≤ distinctDistances P :=
    Finset.sup_le fun x hx => distinctDistancesFrom_le_distinctDistances P hx
  have hpin_le : pinnedDistinctDistances n ≤ Nat.sumTwoSqCount (2 * n : ℝ) := by
    have h1 : pinnedDistinctDistances n ≤ P.sup (distinctDistancesFrom P) :=
      Nat.sInf_le ⟨P, hPcard, rfl⟩
    exact (h1.trans hsup_le).trans hPdist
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
  calc (pinnedDistinctDistances n : ℝ)
      ≤ (Nat.sumTwoSqCount (2 * n : ℝ) : ℝ) := by exact_mod_cast hpin_le
    _ ≤ C * (2 * (n : ℝ)) / Real.sqrt (Real.log (2 * (n : ℝ))) := hlandau_n
    _ ≤ C * (2 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    _ = 2 * C * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring

end Erdos604

end BridgeErdos604

#print axioms BridgeErdos604.Erdos604.erdos_604.variants.grid_upper_bound
