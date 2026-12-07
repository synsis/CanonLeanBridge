# Erdos1026_Complete — Pure-Mathlib Lean 4 Proofs (3 Unlinked `research solved` Theorems)

## Target File
- `FormalConjectures/ErdosProblems/1026.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)

## Proved Theorems (ALL 100% unlinked, ZERO conflicting open PRs — live PR `#8293` only touches `erdos_1026.variants.lower_bound`)
1. **`Erdos1026.erdos_1026`** (`#L94`, **MAIN THEOREM**):
   `IsGreatest admissibleConstants 1`
2. **`Erdos1026.erdos_1026.variants.upper_bound`** (`#L101`):
   `1 ∈ upperBounds admissibleConstants`
3. **`Erdos1026.erdos_1026.variants.hanani`** (`#L117`):
   Every injective sequence of length `n` partitions into at most `(√2 + ε)√n` monotone/antitone subsequences.

## Proof Method (Pure Mathlib, Lean `v4.36.0`)
- **`erdos_1026.variants.hanani`**: Exact triangular induction `2 * |S| ≤ m(m+1)` — either extract a monotone subsequence of length `≥ m+1` and recurse on `m`, or partition `S` into `m` antitone level sets by longest-increasing-chain length `f(i) ∈ {1,…,m}`. Taking `m₀ = ⌈√(2n)⌉` gives `m ≤ √(2n) + 1 ≤ (√2 + ε)√n`.
- **`erdos_1026.variants.upper_bound`**: Perturbed `k × k` decreasing-block construction `x(q k + r) = 1 + δ(q k + (k - 1 - r))` on `Fin (k^2)` where every monotone/antitone subsequence has cardinality `≤ k`, forcing `c ≤ 1`.
- **`erdos_1026`**: Weighted Erdős–Szekeres via pairwise disjoint 2D squares `R_i = (A_i - x_i, A_i] × (B_i - x_i, B_i] ⊆ (0, M_inc] × (0, M_dec]`, yielding `∑ x_i^2 ≤ M_inc · M_dec ≤ M^2` by Lebesgue measure and `(∑ x_i)^2 ≤ n ∑ x_i^2 ≤ n M^2` by Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`), hence `M ≥ (1/√n) ∑ x_i` for every `n ≥ 1`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0`, pure Mathlib (no external packages).
- Command: `lake env lean Bridge_Erdos1026.lean` → exit code `0`, zero errors/warnings.
- Audit: `0 sorry`, `0 axiom`, `0 native_decide`, `0 @[megatheorem]`.
- `#print axioms`:
  - `Erdos1026.erdos_1026`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos1026.erdos_1026.variants.upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos1026.erdos_1026.variants.hanani`: `[propext, Classical.choice, Quot.sound]`
