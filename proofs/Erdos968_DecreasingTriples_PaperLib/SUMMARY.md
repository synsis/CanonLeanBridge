# Bridge Summary: `Erdos968_DecreasingTriples_PaperLib` (Maynard 2015 Corollary)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/968.lean` (0 open PRs touching `infinite_decreasingTriples`; PR `#7621` only touches the two Erdős–Prachar companion theorems!)
- **Theorem closed**:
  - `Erdos968.erdos_968.variants.infinite_decreasingTriples` (`@[category research solved, question, AMS 11]`, lines 114–117):
    `{n : ℕ | u n > u (n + 1) ∧ u (n + 1) > u (n + 2)}.Infinite`
    where `u n := (n.nth Nat.Prime : ℝ) / (n + 1)`.
- **Verbatim definitions reproduced**: `Erdos968.u`.

## Upstream Proofs (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao`: `Nat.exists_bounded_prime_cluster (m := 3)`.
- Mathlib `v4.36.0`: `Chebyshev.eventually_primeCounting_le` (`Mathlib.NumberTheory.Chebyshev`).

## Bridge Architecture
- `Nat.exists_bounded_prime_cluster (m := 3)` yields `B` such that arbitrarily large intervals `[x, x + B]` contain at least 3 primes, giving infinitely many `n = Nat.count Nat.Prime x` with `p_{n+1} ≤ p_n + B`, `p_{n+2} ≤ p_{n+1} + B`, and `x ≤ p_n`.
- `Chebyshev.eventually_primeCounting_le` implies `(n + 2) * B < x ≤ p_n ≤ p_{n+1}` for all sufficiently large `x`, immediately yielding `u (n + 1) < u n` and `u (n + 2) < u (n + 1)`.

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos968_DecreasingTriples.lean
```
Result: **exit code 0, zero warnings**.
```
'Erdos968.erdos_968.variants.infinite_decreasingTriples' depends on axioms: [propext, Classical.choice, Quot.sound]
```
