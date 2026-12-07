# Erdos588_Sylvester — Sylvester's $f_3(n) = n^2/6 + O(n)$ Orchard Bounds (3 Theorems)

## Target
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/588.lean`
- **Theorems** (all 3 `@[category research solved, AMS 52]`):
  1. `Erdos588.erdos_588.variants.sylvester`: `(fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop] (fun n : ℕ ↦ (n : ℝ))`
  2. `Erdos588.erdos_588.variants.three_lower`: `∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (numLinesWithPointsMax 3 n : ℝ)`
  3. `Erdos588.erdos_588.variants.three_not_isLittleO`: `¬ (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)`
- **Open PR check**: Verified **0 open PRs** on `google-deepmind/formal-conjectures` (`--search "ErdosProblems/588"`, `--search "erdos_588"`, and checked all 1,673 open PRs via GraphQL).

## Upstream Formalization
- **Repository**: `google-deepmind/formal-papers-2022` (`arxiv/2204.06101`)
- **Paper**: Adrian Dumitrescu, *The Dirac–Goodman–Pollack Conjecture* (`arXiv:2204.06101`, *Discrete & Computational Geometry* 2023)
- **Key imported theorem**: `Papers.arxiv_2204_06101.deltoidArrangement_theorem` (Theorem 10, Rigby 1980 / Füredi–Palásti 1984 / Dumitrescu 2023).

## Bridge Proof Summary
In `Bridge_Erdos588_Sylvester.lean`:
1. Dualize `deltoidArrangement n` (even $n \ge 4$) via polar duality about `avoidingPoint n` to obtain `dualFinset n : Finset ℝ²` of size $n$ with `NonCollinearFor 4` and at least $1 + \lfloor n(n-3)/6\rfloor$ three-point lines.
2. For odd $n \ge 5$, take $m = n - 1 \ge 4$ (even) and insert one explicit generic point `p₀` avoiding `dualFinset m` and all lines determined by pairs of points in `dualFinset m`, preserving `NonCollinearFor 4` and all existing three-point lines, giving $\ge 1 + \lfloor(n-1)(n-4)/6\rfloor$.
3. Pair double-counting gives the matching upper bound `numLinesWithPointsMax 3 n ≤ n * (n - 1) / 6` for all $n$.
4. Together these prove `|(numLinesWithPointsMax 3 n : ℝ) - n^2 / 6| ≤ n` for all $n \ge 5$, from which `sylvester`, `three_lower`, and `three_not_isLittleO` follow immediately.

## Verification
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: `LEAN_PATH=... lean Bridge_Erdos588_Sylvester.lean` → exit code `0`, **0 warnings**, **0 errors**, **0 `sorry`**.
- **Axioms**:
  - `Erdos588.erdos_588.variants.sylvester`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos588.erdos_588.variants.three_lower`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos588.erdos_588.variants.three_not_isLittleO`: `[propext, Classical.choice, Quot.sound]`
