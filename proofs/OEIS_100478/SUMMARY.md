# OEIS_100478 — Certified PaperLib Hypergraph Bridge for `OeisA100478.conjecture`

- **Target file**: `FormalConjectures/OEIS/100478.lean` (`origin/main`)
- **Theorem**: `OeisA100478.conjecture` (`@[category research solved, question, AMS 11]`)
- **Statement**:
  ```lean
  theorem conjecture :
    ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ),
    ∀ᶠ n in Filter.atTop, aGeneral v n = c
  ```
- **Hypergraph Hit**: `PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson :: Nat.primeCounting_le_125506_mul_div_log` (clean axiom tier, v4.36.0).
- **Method**:
  1. From `Nat.primeCounting_le_125506_mul_div_log` and `Real.exp_one_lt_d9`, we prove `5 * Nat.primeCounting N < N` for all `N ≥ 600`.
  2. Via a structurally recursive O(log n)-depth exact prime counter for `n ≤ 600`, we verify `x < π (5 * x)` on `[1, 65]`, `π (5 * x) < x` on `[73, 120]`, and exact values of `π` on `[330, 360]`.
  3. Five-step window contraction drives every positive initial 5-tuple into `[66, 72]^5`, where all `7^5 = 16,807` states reach a fixed constant tuple `(c, c, c, c, c)` with `c ∈ {66, 67, 68, 70, 71, 72}` within 14 steps (verified in pure kernel, 0 `native_decide`).
- **Verification**: Lean `v4.36.0` + `PaperLib` `v4.36.0`, exit code `0`, 0 warnings, 0 errors.
- **Axioms**: `[propext, Classical.choice, Quot.sound]`.
