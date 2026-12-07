# OEIS_206911

- **FormalConjectures Target:** `FormalConjectures/OEIS/206911.lean`
- **Declarations (2 `research solved` theorems — completes 100% of the file!):**
  1. `OeisA206911.conjecture_1`:
     ```lean
     theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3
     ```
  2. `OeisA206911.conjecture_2`:
     ```lean
     theorem conjecture_2 :
         ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
           Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l)
     ```
- **Live Open PR Check (proxy unset):** 0 open PRs on `google-deepmind/formal-conjectures` across `206911`, `A206911`, `OeisA206911`, `count3`.
- **Lean / Mathlib:** `leanprover/lean4:v4.36.0`, pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Proof Overview:**
  1. From two elementary derivative inequalities on `(0, 1)` (`(1 - t) * exp (2 * t) < 1 + t` and `log ((1 + t) / (1 - t)) < 2 * t / (1 - t^2)`), we establish for all `n ≥ 1`:
     - `H_n ≥ log (n + 1) + (1 - log 2)` (`exp H_n ≥ (e / 2) * (n + 1)`), yielding `exp H_{n+1} - exp H_n > e / 2 > 1`;
     - `upperSeq n := H_n - log (n + 1/2)` is strictly decreasing (`exp H_n ≤ (2e / 3) * (n + 1/2)`) and `exp (1 / (n + 1)) - 1 < 1 / (n + 1/2)`, yielding `exp H_{n+1} - exp H_n < 2e / 3 < 2`.
     Hence `⌊exp H_{n+1} - 1⌋ - ⌊exp H_n - 1⌋ ∈ {1, 2}`, proving `diff n = 2 ∨ diff n = 3` (`conjecture_1`).
  2. `lowerSeq n := H_n - log n - 1 / (2 * n)` is strictly increasing and bounded above by `upperSeq n`, converging to `γ := ⨆ k, lowerSeq (k + 1)` with `lowerSeq 8 ≤ γ ≤ upperSeq 8`. Explicit Taylor bounds at `n = 8` (`Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.sum_le_exp_of_nonneg`, `Real.exp_bound`) certify `16 / 9 < exp γ < 41 / 23`, hence `3.5 < (exp γ - 1) / (2 - exp γ) < 3.6`.
  3. From `count2 N + count3 N = N`, `2 * count2 N + 3 * count3 N = a (N + 1) - 2`, and `(a (N + 1) - 2) / N → 1 + exp γ`, we obtain `count3 N / count2 N → (exp γ - 1) / (2 - exp γ)` (`conjecture_2`).
- **Verification:**
  - `lake env lean -j 4 Bridge_OEIS_206911.lean` → exit code `0`, ZERO warnings.
  - `#print axioms` → `[propext, Classical.choice, Quot.sound]` for BOTH theorems.
  - 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
