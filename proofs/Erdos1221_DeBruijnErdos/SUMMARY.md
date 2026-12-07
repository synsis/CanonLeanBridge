# Erdos1221_DeBruijnErdos — Pure-Mathlib Lean 4 Proofs (3 Unlinked `research solved` Theorems)

## Target File
- `FormalConjectures/ErdosProblems/1221.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)

## Proved Theorems (ALL 3 are 100% unlinked `sorry`, ZERO conflicting open PRs — live PR `#8393` ONLY touches `erdos_1221.variants.r_one`)
1. **`Erdos1221.erdos_1221.variants.bigLambda_ge`** (`#L194`):
   `ENNReal.ofReal (1 / Real.log (1 + 1 / (r : ℝ))) ≤ bigLambda r` (for `1 ≤ r`)
2. **`Erdos1221.erdos_1221.variants.smallLambda_le`** (`#L204`):
   `smallLambda r ≤ ENNReal.ofReal ((r : ℝ) / ((r : ℝ) + 1) * (1 / Real.log (1 + 1 / (r : ℝ))))` (for `1 ≤ r`)
3. **`Erdos1221.erdos_1221.variants.mu_ge`** (`#L214`):
   `ENNReal.ofReal (1 + 1 / (r : ℝ)) ≤ mu r` (for `1 ≤ r`)

## Proof Method (de Bruijn–Erdős 1949, §§1, 3–5, Pure Mathlib `v4.36.0`)
- **`one_step_spans`**: When inserting the `(n+1)`-th distinct point mod 1 (`n ≥ r ≥ 1`), the sorted-order periodic lift `lift : ℕ → ℕ` (induced by `Fin.succAbove p`) satisfies `unrolled a (n + 1) (lift k) = unrolled a n k`, `lift (k + n) = lift k + (n + 1)`, and `lift (k + r) ∈ {lift k + r, lift k + r + 1}`. A telescoping sum shows that exactly `n - r` of the `n` `r`-spans survive unchanged, while the remaining `r` old `r`-spans have the same total length as the `r + 1` newly created `r`-spans. This yields both monotonicity `minSpan a (n + 1) r ≤ minSpan a n r` and the step inequality `(r + 1) * minSpan a (n + 1) r ≤ r * maxSpan a n r`.
- **`mu_ge`**: Any `c < 1 + 1/r` bounding `maxSpan / minSpan` eventually yields geometric contraction `minSpan a (N + k) r ≤ ρ^k minSpan a N r` with `ρ = (r / (r + 1)) c < 1`, contradicting `maxSpan a n r ≥ r / n`.
- **`bigLambda_ge`**: Tracks destruction times `kill : Fin (rq) → [rq, (r+1)q]` of initial `r`-spans (at most `r` destroyed per step), yielding `1 ≤ c ∑_{t=rq}^{(r+1)q - 1} 1/t ≤ c log(((r+1)q - 1)/(rq - 1)) → c log(1 + 1/r)`.
- **`smallLambda_le`**: Tracks birth times `birth : Fin ((r+1)q) → [rq, (r+1)q]` of final `r`-spans (at most `r + 1` born per step) and uses `minSpan_antitone`, yielding `(r + 1) c log(((r+1)q + 1)/(rq + 1)) ≤ (r + 1) c ∑_{t=rq+1}^{(r+1)q} 1/t ≤ r → (r + 1) c log(1 + 1/r) ≤ r`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0`, pure Mathlib (zero external dependencies).
- Command: `lake env lean Bridge_Erdos1221.lean` → exit code `0`, zero warnings/errors.
- Audit: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
- `#print axioms`:
  - `Erdos1221.erdos_1221.variants.bigLambda_ge`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos1221.erdos_1221.variants.smallLambda_le`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos1221.erdos_1221.variants.mu_ge`: `[propext, Classical.choice, Quot.sound]`
