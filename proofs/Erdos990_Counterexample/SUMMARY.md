# Bridge Summary: `Erdos990_Counterexample`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/990.lean`
- **Open-PR Check (2026-12-07)**: Zero matching open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "990"`, `"rootArgCount"`, `"APSSV26b"`, `"Erdos990"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Erdos990.erdos_990.variants.counterexample` (`@[category research solved, AMS 12 30]`):
    `∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧ ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1`
- **Verbatim definitions reproduced**: `Erdos990.rootArgCount`, `Erdos990.M`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **Small cases**: `n = 1` uses `f = 1`, `x = 1` (`M 1 = 1 < 3`); `n = 2` uses `f = X - C 1`, `x = 1` (`M (X - C 1) = 2 < 3`).
- **General case `n = m + 1 ≥ 3`**:
  - Pick lacunary exponents `d 0 = 0`, `d j = B ^ j` for `1 ≤ j < m` with `B = 50 * m`, and `d m = D = K * B ^ (m - 1)` where `K ≥ 50` satisfies `(2 * D) ^ m ≤ (50 / 49) ^ K`.
  - Define Lagrange weights `a j = (∏_{i ≠ j} (d j - d i))⁻¹` and scale `r = (2 * |a 0| / |a m|) ^ (1 / D)` so `g(X) = ∑ j, a j * (r X) ^ (d j)` has `‖g.coeff 0‖ = |a 0|` and `‖g.leadingCoeff‖ = 2 * |a 0|`.
  - **Exact root multiplicity `m = n - 1` at `x = r⁻¹ > 0`**: Via Lagrange interpolation (`Lagrange.eq_interpolate`) applied to `descPochhammer ℝ k`, the Taylor coefficients `(taylor (r⁻¹) g).coeff k` vanish for all `k < m` and equal `r ^ m / m! ≠ 0` at `k = m`.
  - **Upper bound `M g < 3`**: For `1 ≤ j < m`, splitting `∏_{i ≠ j} d_i / |d_j - d_i|` into `i > j` (bounded by `(50/49)` via Bernoulli's inequality) and `i < j` (empty for `j = 1`, bounded by `1 / (B - 1)` for `j ≥ 2`), together with `D / (D - d_j) ≤ 50 / 49` and `r ^ (d_j) ≤ 50 / 49`, yields `M g ≤ (3 + 6/5) / √2 = 4.2 / √2 < 3`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos990_Counterexample.lean`
- **SHA256**: `7623e552f6612e03a81933bb0b2086aba62cf98d6456054a7676a06db97f8f3e`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos990_Counterexample"`, `[[lean_lib]] name = "Bridge_Erdos990_Counterexample"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), zero local paths.
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (`verify.log`).
```
'Erdos990.erdos_990.variants.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```
