# Verified Bridge: `google-deepmind/formal-papers-2026` (`arxiv/2604.15305`) → `FormalConjectures/ErdosProblems/670`

## Target Statements Closed
- **FormalConjectures File**: `FormalConjectures/ErdosProblems/670.lean` (`namespace Erdos670`)
- **UNLINKED `research solved` Theorem Closed (0 open PRs)**:
  1. `Erdos670.erdos_670.variants.uniform_in_dim` (`@[category research solved, question, AMS 52]`):
     Disproof of the dimension-uniform variant of Erdős's separated-distance diameter conjecture.
- **Also Verified Verbatim**:
  2. `Erdos670.erdos_670.variants.ho` (`@[category research solved, AMS 52]`):
     Infinitely many `n` with `n`-point `1`-separated configurations in `ℝ^{n² - n}` of diameter `≤ (1 - 1/π² + ε) n²`.

## Upstream Proof Source
- **Repository**: `https://github.com/google-deepmind/formal-papers-2026` (`arxiv/2604.15305`, Lean `v4.36.0`, `PaperLib` + `TauCeti` + `Mathlib`)
- **Paper**: Boon Suan Ho, *Counterexamples to a dimension-free variant of Erdős's diameter conjecture for separated distances* (`arXiv:2604.15305v2`, 2026)
- **Upstream Declarations**:
  - `Papers.arxiv_2604_15305.not_dimensionFreeErdosDiameterConjecture` (`MainTheorem.lean`)
  - `Papers.arxiv_2604_15305.main_theorem` (`MainTheorem.lean`)
- **Audit**: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 megatheorem axioms.

## Bridge Architecture & Our Contribution
```
Papers.arxiv_2604_15305.{main_theorem, not_dimensionFreeErdosDiameterConjecture}
  │
  └─ hasSeparatedDistances_iff_isSeparatedDistances  (Sym2.eq_iff)
  │
  ├──▶ Erdos670.erdos_670.variants.uniform_in_dim    (UNLINKED disproof)
  └──▶ Erdos670.erdos_670.variants.ho                (explicit (1 - 1/π² + ε) n² upper bound)
```

## Kernel Verification
- **Command**: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos670.lean`
- **Exit Code**: `0` (zero warnings)
- **Exact `#print axioms` Output**:
```
'Erdos670.erdos_670.variants.uniform_in_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos670.erdos_670.variants.ho' depends on axioms: [propext, Classical.choice, Quot.sound]
```
