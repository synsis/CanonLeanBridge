import Papers.arxiv_2607_27197.MainTheorem
import Papers.arxiv_2607_27197.IterationProposition
import Papers.arxiv_2607_27197.Phi0CriticalPoints

/-!
# Bridge: google-deepmind/formal-papers-2026 (`arxiv/2607.27197`) -> FormalConjectures/Arxiv/2607.27197/MaxwellConjecture

This file reproduces verbatim all definitions and target theorem statements from
`FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean` and proves all four unlinked
`research solved` theorems plus the main disproof `maxwell_conjecture : ¬ Conjecture`:
- `Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse` (`[category research solved]`, UNLINKED)
- `Arxiv.«2607.27197».maxwell_conjecture` (`¬ Conjecture`)
- `Arxiv.«2607.27197».maxwell_conjecture.counterexample` (`[category research solved]`, UNLINKED)
- `Arxiv.«2607.27197».maxwell_conjecture.phiZero_critical_points` (`[category research solved]`, UNLINKED)
- `Arxiv.«2607.27197».maxwell_conjecture.iterated` (`[category research solved]`, UNLINKED)

Every proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Arxiv.«2607.27197»

open scoped Gradient

-- ============================================================================
-- Verbatim definitions from FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean
-- ============================================================================

noncomputable def potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => ∑ j, q j / dist x (a j)

def HasNondegenerateHessianAt (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0

def equilibria {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∉ Set.range a ∧ ∇ (potential q a) x = 0}

def nondegenerateEquilibria {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ equilibria q a | HasNondegenerateHessianAt (potential q a) x}

def Conjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    (equilibria q a).encard ≤ ((n - 1) ^ 2 : ℕ)

noncomputable def counterexamplePositions (ε : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[-1/2, Real.sqrt 3 / 2, 0], !₂[-1/2, -(Real.sqrt 3 / 2), 0],
    !₂[0, 0, ε], !₂[0, 0, -ε]]

noncomputable def counterexampleCharges (ε : ℝ) : Fin 5 → ℝ :=
  ![1, 1, 1, 3 / 4 * ε ^ 3 - 5 / 32 * ε ^ 5, 3 / 4 * ε ^ 3 - 5 / 32 * ε ^ 5]

noncomputable def phiZero (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let x := p.ofLp 0
  let y := p.ofLp 1
  let z := p.ofLp 2
  let r2 := x ^ 2 + y ^ 2
  5 / 32 * (r2 - 2 * z ^ 2) + 15 / 8 * (x ^ 3 - 3 * x * y ^ 2) +
    3 / 16 * (3 * r2 ^ 2 - 24 * r2 * z ^ 2 + 8 * z ^ 4)

-- ============================================================================
-- Bridge lemmas between FormalConjectures and Papers.arxiv_2607_27197
-- ============================================================================

private lemma potential_eq_coulombPotential {n : ℕ} (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    potential q a = Papers.arxiv_2607_27197.coulombPotential a q := by
  ext x
  simp [potential, Papers.arxiv_2607_27197.coulombPotential, dist_eq_norm]

private lemma counterexamplePositions_eq_fiveChargePos (ε : ℝ) :
    counterexamplePositions ε = Papers.arxiv_2607_27197.fiveChargePos ε := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [counterexamplePositions, Papers.arxiv_2607_27197.fiveChargePos,
      Papers.arxiv_2607_27197.triVertex, Papers.arxiv_2607_27197.axialPoint,
      Papers.arxiv_2607_27197.vec3] <;> ring

private lemma counterexampleCharges_eq_fiveChargeVec (ε : ℝ) :
    counterexampleCharges ε = Papers.arxiv_2607_27197.fiveChargeVec ε := by
  ext i
  fin_cases i <;>
    simp [counterexampleCharges, Papers.arxiv_2607_27197.fiveChargeVec,
      Papers.arxiv_2607_27197.chargeStrength]

private lemma phiZero_eq_phi0 : phiZero = Papers.arxiv_2607_27197.phi0 := by
  ext p
  simp only [phiZero, Papers.arxiv_2607_27197.phi0, Papers.arxiv_2607_27197.harmonicH2,
    Papers.arxiv_2607_27197.harmonicH3, Papers.arxiv_2607_27197.harmonicH4]

private lemma hasNondegenerateHessianAt_of_isNondegenerateCriticalPoint
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : TauCeti.IsNondegenerateCriticalPoint V x) :
    HasNondegenerateHessianAt V x := by
  intro v hv
  have hsep := h.separatingLeft
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ V) x a b = fderiv ℝ (fderiv ℝ V) x b a :=
    h.contDiffAt.isSymmSndFDerivAt (by simp)
  by_contra hall
  push Not at hall
  apply hv
  apply hsep v
  intro w
  have hw := hall w
  rw [iteratedFDeriv_two_apply] at hw
  simpa [ContinuousLinearMap.toBilinForm_apply, hsymm v w] using hw

private lemma equilibria_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    equilibria q a =
      {x ∈ (Set.range a)ᶜ | fderiv ℝ (Papers.arxiv_2607_27197.coulombPotential a q) x = 0} := by
  ext x
  simp only [equilibria, Set.mem_ofPred_eq, Set.mem_compl_iff, potential_eq_coulombPotential,
    TauCeti.gradient_eq_zero_iff]

-- ============================================================================
-- Target theorems (verbatim signatures from FormalConjectures)
-- ============================================================================

theorem maxwell_conjecture.counterexample_morse :
    ∃ (q : Fin 5 → ℝ) (a : Fin 5 → EuclideanSpace ℝ (Fin 3)), Function.Injective a ∧
      (∀ j, 0 < q j) ∧
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
      (equilibria q a).Finite ∧ 24 ≤ (equilibria q a).encard := by
  obtain ⟨a, q, hinj, hpos, hmorse, hfin, _, h24⟩ :=
    Papers.arxiv_2607_27197.maxwell_conjecture_counterexample
  refine ⟨q, a, hinj, hpos, ?_, ?_, ?_⟩
  · intro x hx
    rw [equilibria_eq] at hx
    rw [potential_eq_coulombPotential]
    exact hasNondegenerateHessianAt_of_isNondegenerateCriticalPoint
      ((TauCeti.hasNondegenerateCriticalPointsOn_iff.mp hmorse) hx.1 hx.2)
  · rwa [equilibria_eq]
  · rw [equilibria_eq, ← hfin.cast_ncard_eq]
    exact_mod_cast h24

theorem maxwell_conjecture : ¬ Conjecture := by
  intro h
  obtain ⟨q, a, hinj, hpos, hnd, _, h24⟩ := maxwell_conjecture.counterexample_morse
  have hb := h 5 (by norm_num) q a hinj (fun j => (hpos j).ne') hnd
  have : (24 : ℕ∞) ≤ ((5 - 1) ^ 2 : ℕ) := le_trans h24 hb
  norm_num at this

theorem maxwell_conjecture.counterexample :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      24 ≤ (nondegenerateEquilibria (counterexampleCharges ε)
        (counterexamplePositions ε)).encard := by
  obtain ⟨ε₀, hε₀, hmain⟩ := Papers.arxiv_2607_27197.theorem_one_part1
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨_, pts, hinj, havoid, hnd⟩ := hmain ε hε.1 hε.2
  have hsub : Set.range pts ⊆
      nondegenerateEquilibria (counterexampleCharges ε) (counterexamplePositions ε) := by
    rintro _ ⟨k, rfl⟩
    have hpot : potential (counterexampleCharges ε) (counterexamplePositions ε) =
        Papers.arxiv_2607_27197.fiveChargePotential ε := by
      rw [potential_eq_coulombPotential, counterexamplePositions_eq_fiveChargePos,
        counterexampleCharges_eq_fiveChargeVec]
      rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [counterexamplePositions_eq_fiveChargePos]
      exact havoid k
    · rw [hpot, TauCeti.gradient_eq_zero_iff]
      exact (hnd k).fderiv_eq_zero
    · rw [hpot]
      exact hasNondegenerateHessianAt_of_isNondegenerateCriticalPoint (hnd k)
  calc
    (24 : ℕ∞) = (Set.range pts).encard := by
      rw [← (Set.finite_range pts).cast_ncard_eq, Set.ncard_range_of_injective hinj, Nat.card_fin]
      norm_num
    _ ≤ (nondegenerateEquilibria (counterexampleCharges ε)
          (counterexamplePositions ε)).encard := Set.encard_le_encard hsub

theorem maxwell_conjecture.phiZero_critical_points :
    {p : EuclideanSpace ℝ (Fin 3) | ∇ phiZero p = 0}.encard = 21 ∧
      ∀ p, ∇ phiZero p = 0 → HasNondegenerateHessianAt phiZero p := by
  have hset : {p : EuclideanSpace ℝ (Fin 3) | ∇ phiZero p = 0} =
      {X : Papers.arxiv_2607_27197.R3 | fderiv ℝ Papers.arxiv_2607_27197.phi0 X = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, phiZero_eq_phi0, TauCeti.gradient_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rw [hset, ← Papers.arxiv_2607_27197.phi0_criticalPoints_finite.cast_ncard_eq,
      Papers.arxiv_2607_27197.phi0_criticalPoints_ncard]
    norm_num
  · intro p hp
    rw [phiZero_eq_phi0] at hp ⊢
    have hfd : fderiv ℝ Papers.arxiv_2607_27197.phi0 p = 0 :=
      TauCeti.gradient_eq_zero_iff.mp hp
    exact hasNondegenerateHessianAt_of_isNondegenerateCriticalPoint
      ((TauCeti.hasNondegenerateCriticalPointsOn_iff.mp
        Papers.arxiv_2607_27197.phi0_hasNondegenerateCriticalPoints) (Set.mem_univ p) hfd)

theorem maxwell_conjecture.iterated (m : ℕ) :
    ∃ (q : Fin (3 + 2 * m) → ℝ) (a : Fin (3 + 2 * m) → EuclideanSpace ℝ (Fin 3)),
      Function.Injective a ∧ (∀ j, 0 < q j) ∧
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
      (equilibria q a).Finite ∧ 4 + 20 * m ≤ (equilibria q a).encard := by
  obtain ⟨a, q, hinj, hpos, hmorse, hfin, hcard⟩ := Papers.arxiv_2607_27197.proposition_one m
  refine ⟨q, a, hinj, hpos, ?_, ?_, ?_⟩
  · intro x hx
    rw [equilibria_eq] at hx
    rw [potential_eq_coulombPotential]
    exact hasNondegenerateHessianAt_of_isNondegenerateCriticalPoint
      ((TauCeti.hasNondegenerateCriticalPointsOn_iff.mp hmorse) hx.1 hx.2)
  · rwa [equilibria_eq]
  · rw [equilibria_eq, ← hfin.cast_ncard_eq]
    exact_mod_cast hcard

end Arxiv.«2607.27197»

#print axioms Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse
#print axioms Arxiv.«2607.27197».maxwell_conjecture
#print axioms Arxiv.«2607.27197».maxwell_conjecture.counterexample
#print axioms Arxiv.«2607.27197».maxwell_conjecture.phiZero_critical_points
#print axioms Arxiv.«2607.27197».maxwell_conjecture.iterated
