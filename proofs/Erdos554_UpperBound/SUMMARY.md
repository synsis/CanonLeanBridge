# Erdos554_UpperBound — Pure-Mathlib Lean 4 Proof (`erdos_554.variants.upper_bound`)

## Target
- File: `FormalConjectures/ErdosProblems/554.lean#L95-L98` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- Theorem: `Erdos554.erdos_554.variants.upper_bound` (`@[category research solved, AMS 5]`, 100% unlinked `sorry`, ZERO conflicting open PRs — live PR `#8439` only proves a `test` theorem and PR `#9501` only proves `lower_bound`):
  ```lean
  theorem erdos_554.variants.upper_bound :
      ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
        multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2).factorial
  ```

## Proof Method (Bondy–Erdős 1973 / Erdős–Graham 1975, Pure Mathlib `v4.36.0`)
1. **`exists_low_deg_of_not_hasPathIn` & `sum_deg_le_of_not_hasPathIn`**: Any finite graph `H` avoiding a simple path on `m ≥ 2` vertices inside `S` has a vertex of degree `≤ m - 2` in `S` (the head of a maximum-length simple path in `S`), so by peeling induction `∑ u ∈ S, deg_S(u) ≤ 2(m - 2)|S|`.
2. **`cycleGraph_isContained_of_star_path`**: If `v ∉ S` is adjacent in `H` to all of `S`, and `S` contains a `2n`-vertex simple path in `H`, then `v` plus the path embeds `cycleGraph (2 * n + 1)` into `H`.
3. **`exists_cycle_of_card_ge`**: By backwards induction on the number `r = k - |F|` of remaining active colors (using `uSeq 0 = 1`, `uSeq (r + 1) = (r + 1) * uSeq r + 1`, with `uSeq r + 1 ≤ 3 * r!`), every `k`-coloring of `K_N` with `N ≥ 4 * k * n * uSeq k` contains a monochromatic `C_{2n+1}`.
4. Since `4 * k * n * uSeq k ≤ 12 * k * n * k! = 2n · (6k) · k! ≤ 2n · (k + 2)(k + 1) · k! = 2n(k + 2)!` for all `k ≥ 1`, `Nat.sInf_le` immediately yields `multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2)!`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0`, pure Mathlib (zero external dependencies).
- Command: `lake env lean Bridge_Erdos554_UpperBound.lean` → exit code `0`, zero errors/warnings.
- Audit: `0 sorry`, `0 axiom`, `0 native_decide`, `0 @[megatheorem]`.
- `#print axioms Erdos554.erdos_554.variants.upper_bound`: `[propext, Classical.choice, Quot.sound]`.
