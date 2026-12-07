# Bridge Summary: `Erdos1000_ErdosLimsup`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/1000.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "Erdos1000"`, `--search "phiSeq"`, `--search "ErdosProblems/1000"`, `--search "limsup_eq_one"`, and `--search "not_tendsto_zero"`.
- **Theorems closed** (2 unlinked `@[category research solved]` theorems):
  1. `Erdos1000.erdos_1000.variants.limsup_eq_one` (`@[category research solved, AMS 11]`):
     `(n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) (h : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0) : atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1`
  2. `Erdos1000.erdos_1000.variants.not_tendsto_zero` (`@[category research solved, AMS 11]`):
     `(n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) : ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0)`
- **Verbatim definitions reproduced**: `Erdos1000.phiSeq`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **Totient lower bound**: `(n k).totient ≤ phiSeq n k` for every `k`.
- **Infinitely many prime divisors**: If only finitely many primes `Pfin` divided terms of `n`, then `(phiSeq n k : ℝ) / (n k : ℝ) ≥ ∏_{p ∈ Pfin} (1 - 1 / p) > 0` for all `k`, contradicting `liminf = 0`.
- **First-appearance prime bound**: For any `ε > 0` and `K₀ : ℕ`, choose a prime `p > 1 / ε` dividing some `n m` but no `n j` with `j < K₀`, and let `k` be the least index with `p ∣ n k`. Then `K₀ ≤ k` and every `m ∈ Icc 1 (n k)` not divisible by `p` satisfies `p ∣ n k / gcd(m, n k)`, hence `(n k / gcd(m, n k)) ∤ n j` for all `j < k`. Thus `phiSeq n k ≥ n k - n k / p`, giving `(phiSeq n k : ℝ) / (n k : ℝ) ≥ 1 - 1 / p > 1 - ε`. Combined with `phiSeq n k / n k ≤ 1`, this gives `limsup = 1`.
- **Immediate corollary**: If `(phiSeq n k : ℝ) / (n k : ℝ) → 0`, then both `liminf = 0` and `limsup = 0`, contradicting `limsup = 1`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos1000_ErdosLimsup.lean`
- **SHA256**: `fed1d13a25934ac3826bc5b52460a63e70d73485a3fd80b033c4b4c34638f3d0`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos1000_ErdosLimsup"`, `[[lean_lib]] name = "Bridge_Erdos1000_ErdosLimsup"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`).
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (compiled strictly against expanded Mathlib-only `LEAN_PATH`; full transcript in `verify.log`).
```
'Erdos1000.erdos_1000.variants.limsup_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1000.erdos_1000.variants.not_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
