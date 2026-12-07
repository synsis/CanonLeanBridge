# Erdos627_ChromaticCliqueRatio

## Target
- **File:** `FormalConjectures/ErdosProblems/627.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Live open PRs:** 0 conflicting open PRs on `google-deepmind/formal-conjectures`
- **Theorems proved (5 × 100% unlinked `@[category research solved]`):**
  1. `Erdos627.erdos_627.variants.lower` (`#L87-L90`) — Erdős (1967) lower bound `(1/4 - ε) * (n / (log₂ n)^2) ≤ maxChromaticCliqueRatio n`
  2. `Erdos627.erdos_627.variants.upper` (`#L99-L102`) — Erdős (1967) / Araujo–Filipe–Miyazaki (2025) upper bound `maxChromaticCliqueRatio n ≤ (4 + ε) * (n / (log₂ n)^2)`
  3. `Erdos627.erdos_627.variants.theta` (`#L77-L80`) — `maxChromaticCliqueRatio n =Θ[atTop] (n / (log₂ n)^2)`
  4. `Erdos627.erdos_627.variants.limit_bounds` (`#L109-L112`) — If the normalized limit `L` exists, then `1/4 ≤ L ∧ L ≤ 4`
  5. `Erdos627.erdos_627.variants.conditional` (`#L134-L139`) — Araujo–Filipe–Miyazaki (2025, Theorem 1.2): under `R(s, t) ≤ R(k)` for `s * t ≤ k^2` and `log₂ R(k) / k → ℓ`, `maxChromaticCliqueRatio n / (n / (log₂ n)^2) → ℓ^2`

## Proof Architecture (Pure Mathlib `v4.36.0`, ~1950 lines)
- **Definitions:** Verbatim copies of `SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey`, `SimpleGraph.diagonalRamsey` (from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`) and `Erdos627.maxChromaticCliqueRatio` (from `FormalConjectures/ErdosProblems/627.lean`).
- **Part 1 (Graph Helpers & Greedy Peeling):** `completeGraph_isContained_iff`, `card_le_chromaticNumber_mul_indep`, and greedy independent-set peeling `chromaticNumber_mul_le_of_peeling` (`χ(G) * t ≤ n + m₀ * t`).
- **Part 2 (Erdős–Szekeres & Entropy Bound):** Self-contained proof of `classicalRamsey k l ≤ (k + l - 2).choose (k - 1)`, calculus proof of `1 + w^2 ≤ 2^w` (`w ∈ [0, 1]`) and `(1 + r) log(1 + r) - r log r ≤ 2 (log 2) √r` (`r > 0`), yielding `((s + t).choose s : ℝ) ≤ 2 ^ (2 * √(s * t))` and `classicalRamsey s t ≤ 2 ^ (2 * √(s * t))`.
- **Part 3 (Exact Finite Mask Counting & `lower`):** `exists_ramsey_graph` proves by exact counting over `nonDiagSym2 n → Bool` that `2 * n.choose k < 2 ^ (k.choose 2)` implies existence of a graph on `Fin n` with no `k`-clique and no `k`-independent set. Choosing `k = ⌊2 log₂ n⌋ + 2` proves `erdos_627.variants.lower` and also yields `2 ^ ((k - 1) / 2) ≤ diagonalRamsey k` (`k ≥ 4`).
- **Part 4 (Master Upper Bound `upper_of_ramsey_exp_bound`):** Proves in 5 exhaustive regimes on `ω = G.cliqueNum` that if `R(s, t) ≤ 2 ^ (C * √(s * t))` for `s, t ≥ S₀`, then `f(n) ≤ (C^2 + ε) * (n / (log₂ n)^2)` eventually.
- **Part 5 (All 5 Theorems):**
  - `upper` instantiates `upper_of_ramsey_exp_bound` at `C = 2`.
  - `theta` and `limit_bounds` follow directly from `lower` and `upper`.
  - `conditional` proves `1/2 ≤ ℓ` from `two_pow_le_diagonalRamsey`, derives the upper bound via `upper_of_ramsey_exp_bound` at `C = ℓ + δ` using `hR` at `k = ⌈√(st)⌉`, and derives the lower bound by taking the least `k` with `n < R(k, k)` so a Ramsey-extremal graph on `n` vertices has `ω, α ≤ k - 1`, giving `f(n) ≥ n / (k - 1)^2` while `R(k - 1, k - 1) ≤ n` gives `log₂ n ≥ (ℓ - δ)(k - 1)`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (pure Mathlib `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`)
- Command: `lake env lean Bridge_Erdos627.lean` -> `EXIT=0`, 0 warnings, 0 errors
- Axioms (`#print axioms`):
  - `Erdos627.erdos_627.variants.lower`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos627.erdos_627.variants.upper`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos627.erdos_627.variants.theta`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos627.erdos_627.variants.limit_bounds`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos627.erdos_627.variants.conditional`: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero local paths in `lakefile.toml`/`lake-manifest.json`.
