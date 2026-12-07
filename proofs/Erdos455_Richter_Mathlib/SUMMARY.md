# Erdos455_Richter_Mathlib

- **Target file**: `FormalConjectures/ErdosProblems/455.lean`
- **Target theorem**: `Erdos455.erdos_455.variants.liminf` (`@[category research solved, AMS 11]`, Richter 1976 [Ri76])
- **Dependencies**: 100% pure Mathlib (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Verification**: `lake env lean -j 1 Bridge_Erdos455_Richter.lean` exited 0 with 0 warnings, 0 `sorry`, and `#print axioms Erdos455.erdos_455.variants.liminf` strictly `[propext, Classical.choice, Quot.sound]`.
- **Open PR overlap**: Verified 0 open PRs on `FormalConjectures/ErdosProblems/455.lean` and 0 duplicates in `staged_proofs/` or `CanonLeanBridge/proofs/`.

## Proof Outline
Let `d n = q (n + 1) - q n`. Since `q` is strictly increasing primes with monotone differences `d`, we have `q 2 ≥ 5` and `2 ∣ d n` for all `n ≥ 1`.
1. **Prime arithmetic progression bound**: Any run of `m` consecutive equal differences `d (a + j) = D` (`a ≥ 2`) gives `m + 1` primes `q a + j * D` (`0 ≤ j ≤ m`).
   - If `3 ∤ D`, since `q a ≥ 5 > 3`, residue coverage mod 3 forces `m ≤ 1`.
   - If `k ≥ 2` is the least index with `p_k ∤ D`, then all primes `< p_k` divide `D`, so the primorial `L_k ∣ D`. By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), `L_k > p_k` for all `k ≥ 2`, hence `D > p_k`, and residue coverage mod `p_k` forces `m ≤ p_k - 1`.
2. **Primorial telescoping & divisor counting**: For every even `D ≥ 2` with least non-dividing prime `p_k`, the fiber cardinality `#{i ∈ [2, N] | d i = D}` is bounded by `w D = 1_{2∣D} + 3 · 1_{6∣D} + ∑_{j ≥ 2} (p_{j+1} - p_j) · 1_{L_{j+1} ∣ D}`. Summing over `D ≤ X = d N` yields
   `(N - 1 : ℝ) ≤ X * (1/2 + 3/6 + 1/15 + 2/105 + ∑_{j ≥ 4} 1 / L_j) ≤ (23 / 21) * X`,
   using `p_{j+1} - p_j ≤ p_j` (Bertrand) and `L_{4+m} ≥ 210 * 2^m`.
3. **Quadratic growth & `ENNReal` liminf**: Thus `21 * (i - 1) ≤ 23 * d i` for all `i ≥ 2`. Summing over `i ∈ [2, n)` gives `21 * (n - 1) * (n - 2) ≤ 46 * q n`, hence `357 * n^2 ≤ 920 * q n` for all `n ≥ 20`. Therefore `liminf (q n / n^2) ≥ 357 / 920 ≈ 0.3880 > 0.352` in `ℝ≥0∞`.
