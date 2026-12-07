# Erdős Problem 1119 — Wetzel's Problem & the Continuum Hypothesis (`Erdős 1964`)

## Target FormalConjectures Statements

- **File**: `FormalConjectures/ErdosProblems/1119.lean`
- **Theorems** (2 zero-PR `@[category research solved, AMS 3 30]` variants):
  1. `Erdos1119.erdos_1119.variants.erdos_wetzel`: $\aleph_1 < \mathfrak{c} \implies$ every Wetzel family of entire functions is countable
  2. `Erdos1119.erdos_1119.variants.erdos_wetzel_ch`: $\mathfrak{c} = \aleph_1 \implies$ there exists an uncountable Wetzel family of entire functions
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "ErdosProblems/1119"` returned `[]` (**0 open PRs**).

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2022` (`main`)
- **Paper Directory**: `arxiv/2205.03159` (Lawrence C. Paulson, *Wetzel: Formalisation of an Undecidable Problem Linked to the Continuum Hypothesis*, `arXiv:2205.03159`)
- **Upstream Theorems**:
  - `Papers.arxiv_2205_03159.erdos_wetzel_nonCH` (`Papers/arxiv_2205_03159/NonCH.lean`)
  - `Papers.arxiv_2205_03159.erdos_wetzel_CH` (`Papers/arxiv_2205_03159/CH.lean`)
  - `Papers.arxiv_2205_03159.isWetzel_iff_differentiable` (`Papers/arxiv_2205_03159/Defs.lean`)

## Bridge Construction

- **Bridge File**: `Bridge_Erdos1119_Wetzel.lean`
- **Verbatim Compatibility**: Matches both universe-polymorphic theorem signatures of `Erdos1119.erdos_1119.variants.erdos_wetzel` and `Erdos1119.erdos_1119.variants.erdos_wetzel_ch` verbatim from `FormalConjectures/ErdosProblems/1119.lean`.
- **Proof Summary**: Uses `Cardinal.lift_lt` / `Cardinal.lift_inj` (with `Cardinal.lift_aleph` and `Cardinal.lift_continuum`) to transport the universe-polymorphic hypotheses `ℵ_ 1 < 𝔠` and `𝔠 = ℵ_ 1` down to universe `0`, converts between `Differentiable ℂ` and `Papers.arxiv_2205_03159.IsWetzel` via `isWetzel_iff_differentiable`, and invokes `erdos_wetzel_nonCH` and `erdos_wetzel_CH`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2205_03159.CH` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'Erdos1119.erdos_1119.variants.erdos_wetzel' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos1119.erdos_1119.variants.erdos_wetzel_ch' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
