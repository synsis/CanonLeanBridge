# OEIS_261876 — Verified Proof of `OeisA261876.conjecture_2`

- **Target file**: `FormalConjectures/OEIS/261876.lean` (`origin/main`)
- **Theorem**: `OeisA261876.conjecture_2` (`@[category research solved, AMS 11]`)
- **Statement**:
  ```lean
  theorem conjecture_2 :
      ¬ ∀ n : ℕ, (a n = 1 ↔ ∃ k : ℕ, ∃ m ∈ specialSet, n = 4 ^ k * m)
  ```
- **Method**: Pure kernel refutation at `n = 69383` (arXiv:2608.11941), where `(187, 147, 6, 113)` is proved to be the unique valid 4-square representation (`z ≥ 1`, `(5x^2 + 7y^2 + 9z^2)yz` a square) via mod-8 parity decomposition (`69383 ≡ 7 mod 8`), GMP `Nat` sum-of-two-squares bitmasks, chunked balanced BSTs, and a 30-modulus quadratic-nonresidue sieve (zero `native_decide`, zero `sorry`). Since `69383` is odd and not in `{1, 7, 23, 647, 863}`, `a 69383 = 1` contradicts the biconditional.
- **Verification**: Lean `v4.36.0` + Mathlib `v4.36.0`, exit code `0`, 0 warnings, 0 errors.
- **Axioms**: `[propext, Classical.choice, Quot.sound]`.
