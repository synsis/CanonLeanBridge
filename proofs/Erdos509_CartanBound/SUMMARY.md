# Bridge Summary: `Erdos509_CartanBound`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/509.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "ErdosProblems/509"`, `--search "509"`, `--search "BoundedDiscCover"`, and `--search "Cartan_bound"`.
- **Theorems closed** (1 unlinked `@[category research solved]` theorem):
  1. `Erdos509.erdos_509.variants.Cartan_bound` (`@[category research solved, question, AMS 30]`):
     `∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 → ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} (2*rexp 1) ι)`
- **Verbatim definitions reproduced**: `Erdos509.BoundedDiscCover`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **Splitting over `ℂ`**: Using `IsAlgClosed.splits` and `Polynomial.Splits.eval_eq_prod_roots_of_monic`, write `f.eval z = ∏ j : Fin n, (z - a j)` where `n = f.natDegree ≥ 1`.
- **Cartan's greedy disc extraction (`cartan_greedy_extract`)**: Setting `r = e / n`, inductively extract discs `closedBall c (k * r)` maximizing `k ≤ |S|` with at least `k` remaining roots inside, remove those `k` roots (`|T| = k` by maximality), and record the doubled disc `closedBall c (2 * k * r)`. The extracted multiplicities sum to `n`, giving total radius `∑ 2 k (e / n) = 2 e`.
- **Lower bound outside the cover**: For any `z` outside the doubled discs, every `p ≥ 1` satisfies `#{j | dist z (a j) ≤ p * (e / n)} < p` (otherwise the first extracted cluster meeting that ball has `k ≥ p`, putting `z` within `p r + k r ≤ 2 k r` of its center). Sorting `j ↦ dist z (a j)` via `Tuple.sort` gives `d (σ i) > (i + 1) * (e / n)` for every `i : Fin n`, so `‖f.eval z‖ > n! * (e / n) ^ n ≥ 1` (using `n ^ n / n! ≤ exp n` from `Real.sum_le_exp_of_nonneg`).

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos509_CartanBound.lean`
- **SHA256**: `67025f0c976ce2cfbe176bc440579796f8e3c74778f494b5bb08e4cc5423efa3`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos509_CartanBound"`, `[[lean_lib]] name = "Bridge_Erdos509_CartanBound"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`).
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (compiled strictly against Mathlib-only `LEAN_PATH`; full transcript in `verify.log`).
```
'Erdos509.erdos_509.variants.Cartan_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
