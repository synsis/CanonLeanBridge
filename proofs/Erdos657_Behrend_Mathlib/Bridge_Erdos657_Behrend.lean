import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridge for `FormalConjectures/ErdosProblems/657.lean` (`dim_one_upper`)

Closes `Erdos657.erdos_657.variants.dim_one_upper` (**Behrend 1946 / Dumitrescu 2008**):
$$\exists C > 0,\; \forall^\infty n \in \mathbb{N},\; \exists A \subset \mathbb{R},\;
  |A| = n \wedge \mathrm{IsIsoscelesFree}(A) \wedge
  \mathrm{distinctDistances}(A) \le n \cdot 2^{C\sqrt{\log n}}$$
purely from Mathlib's `Behrend.roth_lower_bound` (`Mathlib.Combinatorics.Additive.AP.Three.Behrend`).
-/

open Filter
open scoped Finset

namespace BridgeErdos657

/-! ### Verbatim definitions from `FormalConjecturesForMathlib` -/

protected def Set.Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

def Set.IsIsoscelesFree {α : Type*} [Dist α] (A : Set α) : Prop :=
  BridgeErdos657.Set.Triplewise A fun x y z ↦ ¬ IsIsosceles x y z

noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  #(distanceSet points)

/-! ### Helper lemmas -/

private lemma isIsoscelesFree_of_threeAPFree {S : Finset ℕ} (hS : ThreeAPFree (S : Set ℕ)) :
    BridgeErdos657.Set.IsIsoscelesFree ((S.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) := by
  intro x hx y hy z hz hxy hyz hxz hiso
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨c, hc, rfl⟩
  have hab : a ≠ b := fun h => hxy (by rw [h])
  have hbc : b ≠ c := fun h => hyz (by rw [h])
  have hac : a ≠ c := fun h => hxz (by rw [h])
  have hcase : ∀ {u v w : ℕ}, u ∈ S → v ∈ S → w ∈ S → u ≠ w → u ≠ v →
      dist (u : ℝ) (v : ℝ) = dist (v : ℝ) (w : ℝ) → False := by
    intro u v w hu hv hw huw huv hdist
    rw [Real.dist_eq, Real.dist_eq] at hdist
    rcases abs_eq_abs.mp hdist with h1 | h2
    · have hnat : u + w = v + v := by
        have : ((u + w : ℕ) : ℝ) = ((v + v : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_injective this
      exact huv (hS hu hv hw hnat)
    · have hnat : u = w := by
        have : (u : ℝ) = (w : ℝ) := by linarith
        exact Nat.cast_injective this
      exact huw hnat
  rcases hiso with h1 | h2 | h3
  · exact hcase ha hb hc hac hab h1
  · exact hcase hb hc ha hab.symm hbc h2
  · exact hcase hc ha hb hbc.symm hac.symm h3

private lemma distinctDistances_image_range_le {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    distinctDistances (S.image (Nat.cast : ℕ → ℝ)) ≤ N := by
  classical
  have hsub : distanceSet (S.image (Nat.cast : ℕ → ℝ)) ⊆
      (Finset.range N).image (Nat.cast : ℕ → ℝ) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, _⟩
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have haN : a < N := Finset.mem_range.mp (hS ha)
    have hbN : b < N := Finset.mem_range.mp (hS hb)
    let k : ℕ := Int.natAbs ((a : ℤ) - b)
    have hkN : k < N := by dsimp only [k]; omega
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkN, ?_⟩
    rw [Real.dist_eq]
    dsimp only [k]
    rcases le_total a b with hab | hba
    · have hk_eq : Int.natAbs ((a : ℤ) - b) = b - a := by omega
      rw [hk_eq, Nat.cast_sub hab, abs_of_nonpos (by linarith [show (a : ℝ) ≤ b by exact_mod_cast hab])]
      ring
    · have hk_eq : Int.natAbs ((a : ℤ) - b) = a - b := by omega
      rw [hk_eq, Nat.cast_sub hba, abs_of_nonneg (by linarith [show (b : ℝ) ≤ a by exact_mod_cast hba])]
  calc distinctDistances (S.image (Nat.cast : ℕ → ℝ))
      = #(distanceSet (S.image (Nat.cast : ℕ → ℝ))) := rfl
    _ ≤ #((Finset.range N).image (Nat.cast : ℕ → ℝ)) := Finset.card_le_card hsub
    _ ≤ #(Finset.range N) := Finset.card_image_le
    _ = N := Finset.card_range N

/-! ### Target theorem (statement verbatim from `FormalConjectures/ErdosProblems/657.lean`) -/

namespace Erdos657

/-- Behrend (1946) / Dumitrescu (2008): there exists $C > 0$ such that for all sufficiently large
$n$, there is an isosceles-free (3-AP-free) set of $n$ real numbers determining at most
$n \cdot 2^{C\sqrt{\log n}}$ distinct distances. -/
theorem erdos_657.variants.dim_one_upper :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset ℝ, A.card = n ∧ BridgeErdos657.Set.IsIsoscelesFree (A : Set ℝ) ∧
        (distinctDistances A : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * √(Real.log n)) := by
  classical
  refine ⟨17, by norm_num, eventually_atTop.mpr ⟨2 ^ 16, fun n hn => ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (9 : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : Real.log ((2 : ℝ) ^ 16) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hsqrt_ge : (3 : ℝ) ≤ √(Real.log (n : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h8sqrt_le : 8 * √(Real.log (n : ℝ)) + 1 ≤ 3 * Real.log (n : ℝ) := by
    have hsq : √(Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith
  let X : ℝ := (n : ℝ) * Real.exp (8 * √(Real.log (n : ℝ)))
  let N : ℕ := ⌈X⌉₊
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hexp1 : (1 : ℝ) ≤ Real.exp (8 * √(Real.log (n : ℝ))) :=
      Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le hn1 hexp1
  have hX_le_N : X ≤ (N : ℝ) := Nat.le_ceil X
  have hN_le_2X : (N : ℝ) ≤ 2 * X := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    linarith
  have hN_le_pow4 : (N : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : 2 * X ≤ (n : ℝ) * Real.exp (8 * √(Real.log (n : ℝ)) + 1) := by
      dsimp only [X]
      rw [Real.exp_add]
      have hexp_pos : 0 < Real.exp (8 * √(Real.log (n : ℝ))) := Real.exp_pos _
      nlinarith
    have h2 : (n : ℝ) * Real.exp (8 * √(Real.log (n : ℝ)) + 1) ≤ (n : ℝ) * Real.exp (3 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h8sqrt_le) hn_pos.le
    have h3 : (n : ℝ) * Real.exp (3 * Real.log (n : ℝ)) = (n : ℝ) ^ 4 := by
      rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
      ring
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    calc Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ 4) := Real.log_le_log hN_pos hN_le_pow4
      _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have h4sqrt_le : 4 * √(Real.log (N : ℝ)) ≤ 8 * √(Real.log (n : ℝ)) := by
    have h1 : √(Real.log (N : ℝ)) ≤ √(4 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hlogN_le
    have h2 : √(4 * Real.log (n : ℝ)) = 2 * √(Real.log (n : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hroth : n ≤ rothNumberNat N := by
    have hbeh : (N : ℝ) * Real.exp (-4 * √(Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
      Behrend.roth_lower_bound
    have hn_le_beh : (n : ℝ) ≤ (N : ℝ) * Real.exp (-4 * √(Real.log (N : ℝ))) := by
      have hexp_le : Real.exp (-8 * √(Real.log (n : ℝ))) ≤ Real.exp (-4 * √(Real.log (N : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      calc (n : ℝ)
          = X * Real.exp (-8 * √(Real.log (n : ℝ))) := by
            dsimp only [X]
            rw [mul_assoc, ← Real.exp_add]
            simp
        _ ≤ (N : ℝ) * Real.exp (-8 * √(Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hX_le_N (Real.exp_pos _).le
        _ ≤ (N : ℝ) * Real.exp (-4 * √(Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by linarith)
    exact_mod_cast hn_le_beh.trans hbeh
  obtain ⟨S, hSsub, hScard, hSfree⟩ := rothNumberNat_spec N
  obtain ⟨A₀, hA₀S, hA₀card⟩ := Finset.exists_subset_card_eq (hScard ▸ hroth)
  let A : Finset ℝ := A₀.image (Nat.cast : ℕ → ℝ)
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, hA₀card]
  · exact isIsoscelesFree_of_threeAPFree (hSfree.mono (Finset.coe_subset.mpr hA₀S))
  · have hdist_le : (distinctDistances A : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast distinctDistances_image_range_le (hA₀S.trans hSsub)
    have hexp_le_pow2 : Real.exp (8 * √(Real.log (n : ℝ))) ≤ (2 : ℝ) ^ (16 * √(Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have : (8 : ℝ) ≤ Real.log 2 * 16 := by linarith
      have hspos : 0 ≤ √(Real.log (n : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have h2_le_pow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (√(Real.log (n : ℝ))) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (distinctDistances A : ℝ)
        ≤ (N : ℝ) := hdist_le
      _ ≤ 2 * X := hN_le_2X
      _ = (n : ℝ) * (2 * Real.exp (8 * √(Real.log (n : ℝ)))) := by dsimp only [X]; ring
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ (√(Real.log (n : ℝ))) * (2 : ℝ) ^ (16 * √(Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2_le_pow2 hexp_le_pow2 (Real.exp_pos _).le (by positivity)) hn_pos.le
      _ = (n : ℝ) * (2 : ℝ) ^ (17 * √(Real.log (n : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring

end Erdos657

end BridgeErdos657

#print axioms BridgeErdos657.Erdos657.erdos_657.variants.dim_one_upper
