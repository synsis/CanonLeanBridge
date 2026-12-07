import PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D

/-!
# Verified Bridge: `FormalConjectures/ErdosProblems/100.lean`
(`Erdos100.erdos_100.variants.guth_katz` and `Erdos100.erdos_100.variants.kanold`) via `PaperLib`

Closes both unlinked `research solved` theorems in `FormalConjectures/ErdosProblems/100.lean`
using `PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D`
(`guth_katz_distinctDistances_core`, Guth & Katz, *Ann. of Math.* 181 (2015), 155–190):

1. `Erdos100.erdos_100.variants.guth_katz`: if $A \subset \mathbb{R}^2$ has $|A| = n$ and any two
   distinct distances differ by at least $1$, then $\operatorname{diam}(A) \ge C n / \log n$.
2. `Erdos100.erdos_100.variants.kanold`: under the same hypothesis, eventually
   $\operatorname{diam}(A) \ge n^{3/4}$.

- **Target**: `FormalConjectures/ErdosProblems/100.lean` (`@[category research solved, AMS 52]`,
  UNLINKED; live-verified ZERO open PRs cover `Erdos100`).
- **Upstream (`PaperLib`, Lean `v4.36.0`)**:
  `PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D` (100% axiom-clean).
- **Axioms**: strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `native_decide`.
-/

open Set Metric Filter Real

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace Erdos100

/-- Verbatim definition from `FormalConjectures/ErdosProblems/100.lean`.
If two distances in `A` differ, they differ by at least 1. -/
def DistancesSeparated (A : Finset ℝ²) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ →
    |dist p₁ q₁ - dist p₂ q₂| ≥ 1

/-- If all distinct distances of `A` are `1`-separated, then the number of distinct nonzero
distances of `A` is at most `diam (A : Set ℝ²)`. -/
private lemma card_distinctDistances_le_diam (A : Finset ℝ²) (hsep : DistancesSeparated A) :
    (A.distinctDistances.card : ℝ) ≤ diam (A : Set ℝ²) := by
  classical
  have hmem : ∀ d ∈ A.distinctDistances, ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q = d := by
    intro d hd
    rw [Finset.distinctDistances_eq_image_offDiag] at hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact ⟨p, hp, q, hq, hne, rfl⟩
  have hge1 : ∀ d ∈ A.distinctDistances, (1 : ℝ) ≤ d := by
    intro d hd
    obtain ⟨p, hp, q, hq, hne, rfl⟩ := hmem d hd
    have hpos : 0 < dist p q := dist_pos.mpr hne
    have hne0 : dist p q ≠ dist p p := by rw [dist_self]; exact hpos.ne'
    have h1 := hsep p q p p hp hq hp hp hne0
    rw [dist_self, sub_zero, abs_of_pos hpos] at h1
    exact h1
  have hle_diam : ∀ d ∈ A.distinctDistances, d ≤ diam (A : Set ℝ²) := by
    intro d hd
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hmem d hd
    exact Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded hp hq
  -- Floor is injective on `A.distinctDistances` since distinct elements are `1`-separated
  have hinj : Set.InjOn (fun d : ℝ ↦ ⌊d⌋₊) (A.distinctDistances : Set ℝ) := by
    intro d₁ hd₁ d₂ hd₂ hfl
    by_contra hne
    obtain ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩ := hmem d₁ hd₁
    obtain ⟨p₂, hp₂, q₂, hq₂, _, rfl⟩ := hmem d₂ hd₂
    have h1 : 1 ≤ |dist p₁ q₁ - dist p₂ q₂| := hsep p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hne
    have hl1 : (⌊dist p₁ q₁⌋₊ : ℝ) ≤ dist p₁ q₁ := Nat.floor_le dist_nonneg
    have hu1 : dist p₁ q₁ < (⌊dist p₁ q₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl2 : (⌊dist p₂ q₂⌋₊ : ℝ) ≤ dist p₂ q₂ := Nat.floor_le dist_nonneg
    have hu2 : dist p₂ q₂ < (⌊dist p₂ q₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hflR : (⌊dist p₁ q₁⌋₊ : ℝ) = (⌊dist p₂ q₂⌋₊ : ℝ) := by exact_mod_cast hfl
    have habs : |dist p₁ q₁ - dist p₂ q₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : A.distinctDistances.image (fun d : ℝ ↦ ⌊d⌋₊) ⊆
      Finset.Icc 1 ⌊diam (A : Set ℝ²)⌋₊ := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact (Nat.le_floor_iff (by linarith [hge1 d hd])).mpr (by exact_mod_cast hge1 d hd)
    · exact Nat.floor_mono (hle_diam d hd)
  have hcard_nat : A.distinctDistances.card ≤ ⌊diam (A : Set ℝ²)⌋₊ := by
    calc A.distinctDistances.card
        = (A.distinctDistances.image (fun d : ℝ ↦ ⌊d⌋₊)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊diam (A : Set ℝ²)⌋₊).card := Finset.card_le_card hsub
      _ = ⌊diam (A : Set ℝ²)⌋₊ := by simp
  calc (A.distinctDistances.card : ℝ)
      ≤ (⌊diam (A : Set ℝ²)⌋₊ : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ diam (A : Set ℝ²) := Nat.floor_le Metric.diam_nonneg

/-- From [GuKa15]: diameter $\gg n / \log n$. -/
theorem erdos_100.variants.guth_katz :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ A : Finset ℝ²,
      A.card = n →
      DistancesSeparated A →
      diam (A : Set ℝ²) ≥ C * n / log n := by
  obtain ⟨c, hc_pos, hgk⟩ :=
    PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distinctDistances_core
  refine ⟨c, hc_pos, eventually_atTop.mpr ⟨2, fun n hn A hcard hsep ↦ ?_⟩⟩
  have hA2 : 2 ≤ A.card := by omega
  have h1 := hgk A hA2
  rw [hcard] at h1
  exact h1.trans (card_distinctDistances_le_diam A hsep)

/-- From [Kanold]: diameter $\geq n^{3/4}$. -/
theorem erdos_100.variants.kanold :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ A : Finset ℝ²,
      A.card = n →
      DistancesSeparated A →
      diam (A : Set ℝ²) ≥ (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨c, hc_pos, hgk⟩ := erdos_100.variants.guth_katz
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound hc_pos
    have hnat : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ c * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hnat, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.norm_of_nonneg (Real.log_nonneg hn_ge1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
    exact hn
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hgk, hlog, eventually_ge_atTop (2 : ℕ)] with n hgk_n hlog_n hn2 A hcard hsep
  have hd := hgk_n A hcard hsep
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hcmp : (n : ℝ) ^ (3 / 4 : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    calc (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (c * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_n (Real.rpow_nonneg hn_pos.le _)
      _ = c * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = c * (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          norm_num
  exact hcmp.trans hd

end Erdos100

#print axioms Erdos100.erdos_100.variants.guth_katz
#print axioms Erdos100.erdos_100.variants.kanold
