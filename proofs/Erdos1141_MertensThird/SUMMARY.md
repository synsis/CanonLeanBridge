# Erdos1141_MertensThird — Verified Lean 4 Proof

## Target (`FormalConjectures`)
- **File:** `FormalConjectures/ErdosProblems/1141.lean`
- **Declaration (verbatim, UNLINKED `sorry`, `@[category research solved, AMS 11]`):**
  - `Erdos1141.erdos_1141.variants.mertens_third`:
    ```lean
    theorem erdos_1141.variants.mertens_third (n : ℕ) (hn : 3 ≤ n) :
        1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))
    ```
- **Live Open PR Check (proxy unset):** 0 conflicting open PRs (only PR #8278 exists for `ErdosProblems/1141`, which adds a variant about `1722` and does not touch `mertens_third`).

## Proof Summary & Dependency
- **Bridge file:** `Bridge_Erdos1141_MertensThird.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Upstream dependency:** `PaperLib` (`v4.36.0`, commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`) — specifically `PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens` (`ArithmeticFunction.mertensFirstSum_le_log`: $\sum_{p \le m} \frac{\log p}{p} \le \log m$ for $m \ge 2$).
- **Method:**
  1. Direct verification for $3 \le n \le 17$ over the primes $\{2,3,5,7,11,13,17\}$ using `Real.log_two_gt_d9` and `Real.log_three_gt_d9`.
  2. For $n \ge 18$, split the Euler product at $17$:
     - Bound $-\log(1 - 1/p) = \log(p/(p-1)) \le 1/p + (1/(p-1) - 1/p)$ and telescope the tail $\le 1/17$.
     - Apply discrete Abel summation to `ArithmeticFunction.mertensFirstSum` together with $1 - \frac{\log m}{\log(m+1)} \le \log(\log(m+1)) - \log(\log m)$ to bound $\sum_{18 \le p \le n} 1/p \le 1 - S(17)/\log 18 + \log\log n - \log\log 18$.
     - Combine with explicit rational bounds on $\log p$ ($p \le 17$) to conclude $-\log \prod_{p \le n} (1 - 1/p) \le \log 3 + \log(\log n)$.

## Kernel Verification
- Command: `lake env lean -j 4 Bridge_Erdos1141_MertensThird.lean`
- Result: Exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, zero `@[megatheorem]`, zero custom axioms.
- `#print axioms Erdos1141.erdos_1141.variants.mertens_third`:
  `[propext, Classical.choice, Quot.sound]`
