# Erdos456_Linnik — Linnik's Theorem (Erdős Problem 456 Variant)

## Target
- **File**: `FormalConjectures/ErdosProblems/456.lean`
- **Theorem**: `Erdos456.erdos_456.variants.linniks_theorem` (`@[category research solved, AMS 11]`)
- **Open PRs**: 0 (verified via live `gh pr list --state open --search` for both `ErdosProblems/456` and `linnik`)

## Upstream Source
- **Repository**: `https://github.com/google-deepmind/formal-papers.git` (`rev = "v4.36.0"`, package `PaperLib`)
- **Module**: `PaperLib.NumberTheory.ClassFieldHecke.Linnik.Theorem`
- **Theorem**: `Nat.exists_prime_modEq_le_rpow_of_two_le` (unconditional full proof of Linnik's theorem via zero-density estimates, Deuring–Heilbronn phenomenon, and Hecke analytic methods; 0 custom axioms, 0 megatheorems)

## Bridge Summary
- Bridges `PaperLib`'s `Nat.exists_prime_modEq_le_rpow_of_two_le` directly to `Erdos456.erdos_456.variants.linniks_theorem`:
  - Extracts absolute constants `c > 0`, `L > 0` such that for every `n ≥ 2` and `a` coprime to `n`, there exists a prime `p ≡ a [MOD n]` with `(p : ℝ) ≤ c * (n : ℝ) ^ L`.
  - Sets `p (n : ℕ) := Nat.find ...` (verbatim definition from `FormalConjectures/ErdosProblems/456.lean`), and for `a = 1`, obtains `p n ≤ q` where `q ≡ 1 [MOD n]` is prime with `(q : ℝ) ≤ c * (n : ℝ) ^ L`, yielding `(p n : ℝ) ≤ c * (n : ℝ) ^ L` for all `n ≥ 2` (and hence `Filter.Eventually` as `n → ∞`).

## Verification
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Lean kernel check on `Bridge_Erdos456_Linnik.lean` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`
- **Result**: Exit `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `megatheorem`, 0 `native_decide`
- **Axioms**:
  ```
  'Erdos456.erdos_456.variants.linniks_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
