# Bridge Summary: `Erdos1109_ErdosSarkozy_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/1109.lean`
- **Open-PR Check (2026-12-07)**: Zero matching open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "1109"` (and zero matches in `canon_engine/live_solver/open_prs.json` snapshot of 1,000 open PRs).
- **Theorems closed** (2 unlinked `@[category research solved]` theorems):
  1. `Erdos1109.erdos_1109.variants.erdos_sarkozy_upper` (`@[category research solved, AMS 5 11]`):
     `(fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log N`
  2. `Erdos1109.erdos_1109.variants.erdos_sarkozy_lower` (`@[category research solved, AMS 5 11]`):
     `(fun N : ℕ => Real.log N) ≪ fun N : ℕ => (f N : ℝ)`
- **Verbatim definitions reproduced**: `Erdos1109.f`, Vinogradov notation `≪` (`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`).

## Blind `CanonEngine` Retrieval Leads (Text-Derived Query Features vs. Kernel-Extracted Clean Corpus)
- **Original zero-PR discovery run** (`canon_engine/live_solver/zero_pr_blind_results.json`, 41,205 strict-clean kernel-extracted corpus theorems; query features derived from `FormalConjectures/ErdosProblems/1109.lean` source text because these targets are outside `blind_targets_v436.jsonl`):
  - `erdos_1109.variants.erdos_sarkozy_upper`: `HybridRRF` **Rank #1** (`rrf = 0.02565`), `KernelBoundaryIO` **Rank #1** (`io_bm25 = 75.79`, `lex_rank = 48`) -> retrieved lead `LargeSieve.sum_inv_totient_squarefree_coprime_gt` (`PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic`, `proof_deps = 316`, clean).
  - `erdos_1109.variants.erdos_sarkozy_lower`: `HybridRRF` **Rank #1** (`rrf = 0.03154`), `KernelBoundaryIO` **Rank #6** (`io_bm25 = 59.33`, `lex_rank = 1`) -> retrieved lead `ArithmeticFunction.exists_satheSelberg_squarefreeCardDistinctFactorsCount_lower` (`PaperLib.NumberTheory.SelbergDelange.SatheSelbergLower`, `proof_deps = 505`, clean); `KernelBoundaryIO` Rank #1 on the same query is `LargeSieve.sum_inv_totient_squarefree_coprime_gt` (`io_bm25 = 75.79`, `HybridRRF` Rank #2).
- **Re-scored diagnostic snapshot** (`canon_engine/live_solver/green_retrieval_diagnostics.json`, after `unified_index_v434_v436.json` expanded to 64,710 strict-clean theorems): `LargeSieve.sum_inv_totient_squarefree_coprime_gt` remains `KernelBoundaryIO` **Rank #1** (`io_bm25 = 78.63`) for both `upper` (`HybridRRF` Rank #2, `rrf = 0.02532`) and `lower` (`HybridRRF` Rank #3, `rrf = 0.01639`, with `SatheSelbergLower` at `HybridRRF` Rank #1, `rrf = 0.02991`).

## Proof Dependencies Actually Invoked (Clean `PaperLib`, 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`)
- `LargeSieve.farey_large_sieve` (`PaperLib.NumberTheory.Analytic.LargeSieve.Inequality`, index `proof_deps = 122`)
- `ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved` (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCountingProof`, index `proof_deps = 438`)
- `Chebyshev.theta_le_log_three_mul` (`PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson`, index `proof_deps = 5`)

## Bridge Architecture
- **Upper bound (`f(N) ≪ N^{3/4} log N`)**: For every prime `p ≤ ⌊N^{1/4}⌋`, `A + A` squarefree forbids `h` and `-h` from both occurring in `A (mod p^2)`, forcing at least `p^2 / 2` empty residue classes mod `p^2`. Discrete Parseval mod `p^2` splits the variance into the `q = p^2` and `q = p` Farey terms; summing over primes `p ≤ ⌊N^{1/4}⌋` and invoking `LargeSieve.farey_large_sieve` at `Q = ⌊√N⌋` together with `rosserSchoenfeldPrimeCountingBound_proved` yields `#A ≤ ((1 + π)/2) N^{3/4} log N`.
- **Lower bound (`log N ≪ f(N)`)**: Take `M = ∏_{p ≤ y} p^2` with `y = ⌊log N / (6 log 3)⌋`. By `Chebyshev.theta_le_log_three_mul`, `M ≤ 9^y ≤ N^{1/3}`, leaving `L ≥ N^{2/3}/2` elements in the progression `1 + j M ≤ N` where no prime `p ≤ y` can divide `(1 + j₁ M) + (1 + j₂ M) ≡ 2 (mod M)` twice. Greedy selection over `j ∈ range L` avoiding prime squares `y < p ≤ √(2N)` produces `A ⊆ Icc 1 N` of size `⌊y / 4⌋ ≫ log N` with `A + A` squarefree.

## Verification (`leanprover/lean4:v4.36.0`, see `verify.log`)
- **File**: `Bridge_Erdos1109_ErdosSarkozy.lean`
- **SHA256**: `560153008d627da1d7ad8ef158f593091b91f5860d7b77f2dc6e5f5972eb8d1a`
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (full transcript recorded in `verify.log`).
```
'Erdos1109.erdos_1109.variants.erdos_sarkozy_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1109.erdos_1109.variants.erdos_sarkozy_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```
