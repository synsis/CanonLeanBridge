# Bridge Summary: `Erdos889_V0Gt1`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/889.lean`
- **Open-PR Check (2026-12-07)**: Zero matching open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "889"` and `"v0_gt_1"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Erdos889.erdos_889.variants.v0_gt_1` (`@[category research solved, AMS 11]`):
    `∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n`
- **Verbatim definitions reproduced**: `Erdos889.v`, `Erdos889.v₀`, `Erdos889.v_l`, `Erdos889.V`, `Erdos889.V_l`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **Immediate cases**: If `ω(n) ≥ 2`, `v n 0 ≥ 2`; if `ω(n + 1) ≥ 2`, `gcd(n, n + 1) = 1` gives `v n 1 ≥ 2`.
- **Prime-power reduction**: Otherwise both `n = p^a` and `n + 1 = q^b` are prime powers (`a, b ≥ 1`), and parity forces `p = 2` or `q = 2`.
- **Key congruence lemma**: For every odd `m ≥ 5`, `ω(2^m + 1) ≥ 2`. Indeed `3 ∣ 2^m + 1`, and if `2^m + 1 = 3^c`, then `16 ∣ 2^m = 3^c - 1` implies `4 ∣ c` (since `3^c % 16 = 1 ↔ 4 ∣ c`), whence `5 ∣ 3^4 - 1 ∣ 2^m`, contradiction.
- **Case `n = 2^a` (`a ≥ 5` since `n ∉ {1, 2, 4, 8, 16}`)**: Odd `a` contradicts `ω(n + 1) ≤ 1`; even `a ≥ 6` has odd `a - 1 ≥ 5`, so `n + 2 = 2 * (2^(a-1) + 1)` contributes all `≥ 2` odd prime factors of `2^(a-1) + 1` (none dividing `2^a` or `2^a + 1`), giving `v n 2 ≥ 2`.
- **Case `n + 1 = 2^b` (`b ≥ 4` since `n ∉ {0, 1, 3, 7}`)**: Even `b = 2r` (`r ≥ 2`) factors `n = (2^r - 1)(2^r + 1)` into coprime factors `≥ 3`, contradicting `ω(n) ≤ 1`; odd `b ≥ 5` gives `n + 2 = 2^b + 1` with `≥ 2` odd prime factors (none dividing `2^b - 1` or `2^b`), giving `v n 2 ≥ 2`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos889_V0Gt1.lean`
- **SHA256**: `01acaee7c5860ac5da9a05a20ad2779c1c283c3cc70c3de9fe8f1cb4bec9378a`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos889_V0Gt1"`, `[[lean_lib]] name = "Bridge_Erdos889_V0Gt1"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), zero local paths.
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (`verify.log`).
```
'Erdos889.erdos_889.variants.v0_gt_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```
