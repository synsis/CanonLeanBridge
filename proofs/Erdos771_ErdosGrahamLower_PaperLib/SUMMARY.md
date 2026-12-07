# Bridge Summary: `Erdos771_ErdosGrahamLower_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/771.lean`
- **Open-PR Check (2026-12-07)**: Zero matching open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "771"`, `--search "IsAdmissible"`, `--search "erdos_graham_lower"`, and `--search "Erdos771"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Erdos771.erdos_771.variants.erdos_graham_lower` (`@[category research solved, AMS 11]`):
    `∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 / 2 - ε) * ((n : ℝ) / Real.log n) ≤ f n`
- **Verbatim definitions reproduced**: `Erdos771.IsAdmissible`, `Erdos771.f`.

## Blind `CanonEngine` Retrieval Lead (`zero_pr_blind_results.json` #48, 41,205 strict-clean corpus)
- Text-derived query features from `FormalConjectures/ErdosProblems/771.lean` ranked `Nat.rosser_nth_prime_lower_bound` (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof`, `proof_deps = 458`) at `HybridRRF` **Rank #1** (`rrf = 0.02455`, `io_rank = 20`, `io_bm25 = 22.46`, `lex_rank = 23`), directly surfacing `PaperLib.NumberTheory.ExplicitPrimeAbundancy.*`.

## Proof Dependency Actually Invoked (Clean `PaperLib`, standard Lean axioms only)
- `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld` (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound`, index `proof_deps = 436`, clean).

## Bridge Architecture
- For `1 / 2 ≤ ε`, the bound is non-positive and immediate. For `0 < ε < 1 / 2`, set `δ = ε / 2` so `1 / (2 + δ) > 1 / 2 - ε / 2`.
- For sufficiently large `n` and `x = (2 + δ) * Real.log n`, `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld` gives `Chebyshev.theta x ≥ x * (1 - 1 / (2 * Real.log x)) > 2 * Real.log n = Real.log (n ^ 2)`.
- Set `k = ⌈(1 / 2 - ε) * (n / Real.log n)⌉₊ ≤ ⌊n / x⌋₊ ≤ n`. Given any `m ≥ 1`:
  - If `n ^ 2 < m`, any `k`-element subset of `Icc 1 n` has all subset sums at most `∑_{a ∈ Icc 1 n} a ≤ n ^ 2 < m`.
  - If `m ≤ n ^ 2`, then `∏_{p ≤ x} p = exp(Chebyshev.theta x) > n ^ 2 ≥ m`, so some prime `p ≤ x` does not divide `m`. The `n / p ≥ k` multiples `{j * p | 1 ≤ j ≤ n / p} ⊆ Icc 1 n` have all subset sums divisible by `p`, hence never equal to `m`.
- Thus `IsAdmissible n k`, yielding `(1 / 2 - ε) * (n / Real.log n) ≤ k ≤ f n`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, see `verify.log`)
- **File**: `Bridge_Erdos771_ErdosGrahamLower.lean`
- **SHA256**: `4334563410e18577ccff74c0ce1990fcd8ad023624e629dc6e5ccaa891ad1b03`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos771_ErdosGrahamLower_PaperLib"`, `[[lean_lib]] name = "Bridge_Erdos771_ErdosGrahamLower"`, remote `PaperLib` at `rev = "v4.36.0"`).
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (full transcript with expanded colon-separated `resolved_lean_path` in `verify.log`).
```
'Erdos771.erdos_771.variants.erdos_graham_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```
