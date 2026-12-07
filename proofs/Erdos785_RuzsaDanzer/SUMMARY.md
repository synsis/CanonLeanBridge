# Erdős Problem 785 — Danzer's Existence Theorem & Ruzsa's Lower Bound

## Target FormalConjectures Statements

- **File**: `FormalConjectures/ErdosProblems/785.lean`
- **Theorems** (2 zero-PR `@[category research solved, AMS 11]` variants):
  1. `Erdos785.erdos_785.variants.danzer` (Danzer 1964: existence of infinite positive-integer exact additive complements)
  2. `Erdos785.erdos_785.variants.ruzsa_lower_bound` (Ruzsa 2017, Theorem 1.2: $A(x)B(x) - x > (1 - o(1)) a^*(x) / A(x)$)
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "ErdosProblems/785"` returned only `#9335` (`erdos_785.variants.chen_conjecture`, 7 additions / 2 deletions). **0 open PRs** on `variants.danzer` and `variants.ruzsa_lower_bound`.

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2022` (`main`)
- **Paper Directory**: `arxiv/2209.08509` (Jin-Hui Fang and Csaba Sándor, *Additive completition of thin sets*, `arXiv:2209.08509v1`)
- **Upstream Theorems**:
  - `Papers.arxiv_2209_08509.fang_sandor_thm1_nonvacuity` & `Papers.arxiv_2209_08509.ruzsa_theoremC_nonvacuity` (`Papers/arxiv_2209_08509/Witnesses.lean`)
  - `Papers.arxiv_2209_08509.ruzsa_theoremC_nat_eventually` (`Papers/arxiv_2209_08509/RuzsaTheoremC.lean`)

## Bridge Construction

- **Bridge File**: `Bridge_Erdos785_RuzsaDanzer.lean`
- **Verbatim Compatibility**: Copies `IsAdditiveComplement`, `Erdos785.counting`, `Erdos785.aStar`, `Erdos785.IsExactAdditiveComplement`, and both theorem signatures verbatim from `FormalConjecturesForMathlib/NumberTheory/AdditiveComplement.lean` and `FormalConjectures/ErdosProblems/785.lean`.
- **Proof Summary**:
  - When `0 ∉ A`, `A ∩ Set.Icc 1 x = A ∩ Set.Iic x`, identifying `counting A x = A.natCount x`, `aStar A x = A.natMaxLe x`, and `Erdos785.IsExactAdditiveComplement A B ↔ A.IsExactAdditiveComplement B` (via `Set.isExactAdditiveComplement_iff_nat`).
  - For `danzer`: `(fangSandorA, fangSandorB)` are subsets of `Set.Ici 1` (hence exclude `0`), both infinite (`fangSandorA` directly, `fangSandorB` via `infinite_right_of_tendsto_realCount_two_mul`), and form an exact additive complement.
  - For `ruzsa_lower_bound`: squeezes `A.realCount (2 * x) / A.realCount x → 1` between `1` and `(A.natCount (2 * (⌊x⌋₊ + 1)) / A.natCount (⌊x⌋₊ + 1)) * (A.natCount (⌊x⌋₊ + 1) / A.natCount ⌊x⌋₊)` from `A.natCount (2 * n) / A.natCount n → 1`, then applies `ruzsa_theoremC_nat_eventually` (whose `+ 1` yields strict `<`).

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2209_08509.Witnesses` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'Erdos785.erdos_785.variants.danzer' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos785.erdos_785.variants.ruzsa_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
