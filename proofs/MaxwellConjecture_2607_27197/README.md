# Verified Bridge: `google-deepmind/formal-papers-2026` (`arxiv/2607.27197`) → `FormalConjectures/Arxiv/2607.27197/MaxwellConjecture`

## Target Statements Closed
- **FormalConjectures File**: `FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean` (`namespace Arxiv.«2607.27197»`)
- **ALL 4 UNLINKED `research solved` Theorems Closed (0 open PRs)**:
  1. `Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse` (`@[category research solved, AMS 31 78]`) — Morse 5-charge positive counterexample with finitely many critical points, all non-degenerate, and `≥ 24` critical points.
  2. `Arxiv.«2607.27197».maxwell_conjecture.counterexample` (`@[category research solved, AMS 31 78]`) — Theorem 1 explicit 5-charge family (`ε ∈ (0, ε₀)`) admitting `≥ 24` non-degenerate critical points.
  3. `Arxiv.«2607.27197».maxwell_conjecture.phiZero_critical_points` (`@[category research solved, AMS 31 78]`) — Lemma 2: limiting harmonic polynomial `Φ₀` has exactly `21` critical points, all non-degenerate.
  4. `Arxiv.«2607.27197».maxwell_conjecture.iterated` (`@[category research solved, AMS 31 78]`) — Proposition 1: for all `m : ℕ`, `3 + 2m` positive point charges with finitely many critical points, all non-degenerate, and `≥ 4 + 20m` in number.
- **Plus Main Disproof**:
  5. `Arxiv.«2607.27197».maxwell_conjecture` (`¬ Conjecture`, proved directly from `counterexample_morse`).

## Upstream Proof Source
- **Repository**: `https://github.com/google-deepmind/formal-papers-2026` (`arxiv/2607.27197`, Lean `v4.36.0`, `TauCeti` + `Mathlib`)
- **Paper**: Philip Arathoon, Gavin Ball, Matthew D. Kvalheim, *The Maxwell Conjecture is False* (`arXiv:2607.27197v1`, 2026)
- **Upstream Declarations**:
  - `Papers.arxiv_2607_27197.maxwell_conjecture_counterexample` (`MainTheorem.lean`)
  - `Papers.arxiv_2607_27197.theorem_one_part1` (`MainTheorem.lean`)
  - `Papers.arxiv_2607_27197.phi0_criticalPoints_ncard`, `phi0_criticalPoints_finite`, `phi0_hasNondegenerateCriticalPoints` (`Phi0CriticalPoints.lean`)
  - `Papers.arxiv_2607_27197.proposition_one` (`IterationProposition.lean`)
- **Audit**: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 megatheorem axioms.

## Bridge Architecture & Our Contribution
```
Papers.arxiv_2607_27197 (MainTheorem / Phi0CriticalPoints / IterationProposition)
  │
  ├─ potential_eq_coulombPotential         (dist x (a j) = ‖x - a j‖)
  ├─ counterexamplePositions_eq_fiveChargePos & counterexampleCharges_eq_fiveChargeVec
  ├─ phiZero_eq_phi0
  ├─ equilibria_eq                         (∇ V x = 0 ↔ fderiv ℝ V x = 0 via TauCeti.gradient_eq_zero_iff)
  └─ hasNondegenerateHessianAt_of_isNondegenerateCriticalPoint
       (TauCeti.IsNondegenerateCriticalPoint.separatingLeft + ContDiffAt.isSymmSndFDerivAt + iteratedFDeriv_two_apply)
  │
  ├──▶ Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse ──▶ maxwell_conjecture (¬ Conjecture)
  ├──▶ Arxiv.«2607.27197».maxwell_conjecture.counterexample
  ├──▶ Arxiv.«2607.27197».maxwell_conjecture.phiZero_critical_points
  └──▶ Arxiv.«2607.27197».maxwell_conjecture.iterated
```

## Kernel Verification
- **Command**: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_MaxwellConjecture.lean`
- **Exit Code**: `0` (zero warnings)
- **Exact `#print axioms` Output**:
```
'Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«2607.27197».maxwell_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«2607.27197».maxwell_conjecture.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«2607.27197».maxwell_conjecture.phiZero_critical_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arxiv.«2607.27197».maxwell_conjecture.iterated' depends on axioms: [propext, Classical.choice, Quot.sound]
```
