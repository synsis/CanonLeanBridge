# Bridge Summary: `Erdos973_LeOne`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/973.lean`
- **Open-PR Check (2026-12-07)**: Zero matching open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "973"`, `"le_one"`, `"m2_bounds"`, `"Turan"`, `"Erdos973"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Erdos973.erdos_973.variants.le_one` (`@[category research solved, AMS 11]`):
    `∃ C : ℝ, C > 1 ∧ ∀ n : ℕ, n ≥ 2 → ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧ (∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < C ^ (-(n : ℝ)))`
- **Verbatim definitions reproduced**: none (`973.lean` defines no local symbols).

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
We establish the theorem with explicit constant `C = 1001 / 1000 > 1`:
- **Truncated exponential polynomial & Newton power-sum identities**: For `E_m(X) = ∑_{j=0}^m X^j / j!` (`m ≥ 2`), let `w₁` be a complex root of `E_m` of minimum modulus and set `u_i = w₁ / r_i` over the `m` roots `r_1, ..., r_m` of `E_m` (reindexed so `z_1 = 1`, padded with `0` if `n = m + 1`). Using the formal power series identity `(S + C w₁) * P = C (w₁^{m+1} / m!) * X^m` where `P(X) = ∏ (1 - u_i X) = E_m(w₁ X)`, coefficient extraction yields `∑ u_i^k = 0` for `2 ≤ k ≤ m`, `∑ u_i^{m+1} = w₁^{m+1} / m!`, and `∑ u_i^{m+2} = -w₁^{m+2} / m!`.
- **Real IVT root localization (zero complex analysis)**:
  - For all `n ≥ 19`, let `m` be the odd integer in `{n - 1, n}` (`m ≥ 19`). Pairing consecutive terms of the alternating tail of `exp(-m/3)` gives `E_m(-m/3) ≤ exp(-m/3) - (2/3) * (m/3)^{m+1} / (m+1)!`. Combining an elementary upper Stirling bound `k! ≤ 3 √k (k/e)^k` (proved via `2t ≤ log((1+t)/(1-t))`) with `15 √(m+1) < (63/50)^m` gives `E_m(-m/3) < 0`, hence a real root `w₀ ∈ (-m/3, 0)` by `intermediate_value_Icc`, bounding `‖w₁‖ ≤ m / 3`.
  - Mathlib's `Stirling.le_factorial_stirling` gives `2 √m (m/e)^m ≤ m!`, yielding `(m/3)^{m+2} / m! < (1001/1000)^{-(m+1)}` for all `m ≥ 19`.
- **Small `n` (`2 ≤ n ≤ 18`)**:
  - `13 ≤ n ≤ 18`: `E_13`, `E_15`, `E_17` with IVT at `-112/25`, `-51/10`, `-57/10`.
  - `2 ≤ n ≤ 12`: three explicit Gaussian-rational witnesses (covering `2..4`, `5..8`, and `9..12` via conjugate pairs padded with zeros).

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos973_LeOne.lean`
- **SHA256**: `7d9ef33cbcb961dd7ae451c7451ff37dd31bf1f4b6f2275f1a145d2e882dfb86`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos973_LeOne"`, `[[lean_lib]] name = "Bridge_Erdos973_LeOne"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), zero local paths.
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (`verify.log`).
```
'Erdos973.erdos_973.variants.le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```
