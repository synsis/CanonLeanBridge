import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Geometry.PinnedDistances.Pins

/-!
# Certified Cross-Repo Bridge: Katz–Tardos Pinned Distance Bound (`Erdos604.erdos_604.variants.katz_tardos`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/604.lean`):
  - `Erdos604.erdos_604.variants.katz_tardos` (`@[category research solved, AMS 52]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Geometry/PinnedDistances/Pins.lean` & `Main.lean`):
  - `OAI.WeakPinned.exists_pin_eventually` (derived directly from `OAI.WeakPinned.main`)
-/

namespace LeanHarvest.Erdos604KatzTardosBridge

open Filter
open scoped Finset

open Classical in
/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def distinctDistancesFrom {X : Type*} [MetricSpace X]
    (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

/-- Verbatim from `FormalConjectures/ErdosProblems/604.lean`. -/
noncomputable def pinnedDistinctDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
    #A = n ∧ A.sup (distinctDistancesFrom A) = m}

/-- Bridge to the weak pinned planar distance theorem (`Erdos604.erdos_604`). -/
theorem erdos_604_weak_pinned :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - ε) ≤ (pinnedDistinctDistances n : ℝ) := by
  intro ε hε
  filter_upwards [OAI.WeakPinned.exists_pin_eventually ε hε] with n hn
  have hne : {m : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      #A = n ∧ A.sup (distinctDistancesFrom A) = m}.Nonempty := by
    obtain ⟨A, hA⟩ := Finset.exists_card_eq (α := EuclideanSpace ℝ (Fin 2)) n
    exact ⟨A.sup (distinctDistancesFrom A), A, hA, rfl⟩
  obtain ⟨A, hAcard, hAsup⟩ := Nat.sInf_mem hne
  obtain ⟨x, hxA, hdist⟩ := hn A hAcard
  have hle_nat : (OAI.WeakPinned.distances A x).card ≤ pinnedDistinctDistances n := by
    have hdist_eq : (OAI.WeakPinned.distances A x).card = distinctDistancesFrom A x := by
      unfold OAI.WeakPinned.distances distinctDistancesFrom
      congr 1
      ext r
      simp
    unfold pinnedDistinctDistances
    rw [← hAsup, hdist_eq]
    exact Finset.le_sup (f := distinctDistancesFrom A) hxA
  have hle : ((OAI.WeakPinned.distances A x).card : ℝ) ≤ (pinnedDistinctDistances n : ℝ) :=
    Nat.cast_le.mpr hle_nat
  rw [hAcard] at hdist
  exact hdist.trans hle

lemma katz_tardos_const_lt_one :
    (48 - 14 * Real.exp 1) / (55 - 16 * Real.exp 1) < 1 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hden : 0 < 55 - 16 * Real.exp 1 := by linarith
  rw [div_lt_one hden]
  linarith

/-- Certified proof of `Erdos604.erdos_604.variants.katz_tardos`. -/
theorem erdos_604_variants_katz_tardos :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((48 - 14 * Real.exp 1) / (55 - 16 * Real.exp 1) - ε) ≤
        (pinnedDistinctDistances n : ℝ) := by
  intro ε hε
  let c : ℝ := (48 - 14 * Real.exp 1) / (55 - 16 * Real.exp 1)
  have hc : c < 1 := katz_tardos_const_lt_one
  have hδ : 0 < 1 - c := sub_pos.mpr hc
  filter_upwards [erdos_604_weak_pinned (1 - c) hδ, eventually_ge_atTop 1] with n hn hn1
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ (c - ε) ≤ (n : ℝ) ^ (1 - (1 - c)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith)
  exact hpow.trans hn

end LeanHarvest.Erdos604KatzTardosBridge

#print axioms LeanHarvest.Erdos604KatzTardosBridge.erdos_604_weak_pinned
#print axioms LeanHarvest.Erdos604KatzTardosBridge.erdos_604_variants_katz_tardos
