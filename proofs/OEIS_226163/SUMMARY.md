# OEIS_226163

- **FormalConjectures Target:** `FormalConjectures/OEIS/226163.lean`
- **Declaration:** `OeisA226163.conjecture` (`research solved`, unlinked `sorry`)
- **Statement (verbatim):**
  ```lean
  theorem conjecture (n : ℕ) (hn : 2 ≤ n) :
      a n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3
  ```
- **Live Open PR Check (proxy unset):** 0 open PRs on `google-deepmind/formal-conjectures` across `226163`, `A226163`, `OeisA226163`, `legendreMatrix`.
- **Lean / Mathlib:** `leanprover/lean4:v4.36.0`, pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Proof Overview:**
  Let `p := Nat.nth Nat.Prime (n - 1)` (an odd prime for `n ≥ 2`), `m := (p - 1) / 2`, and `C := m!`. By Wilson's theorem, `(C : ZMod p)^2 = (-1)^(m + 1)`.
  1. **`p % 4 = 3` (`det_eq_zero_of_mod_four_eq_three`):** Here `m` is odd and `(C : ZMod p) ∈ {1, -1}`. Permuting the columns yields `A i j = χ(q i - ε j * q j)` where `q i = (i + 1)^2` enumerates the nonzero squares mod `p` and `∏ j, ε j = χ(C)^(m + 1) = 1`. Setting `P i j = χ(q i - q j)` (skew-symmetric), `N i j = χ(q i + q j)` (symmetric), and `X = P + N` over `ℚ`, we prove `P * N = N * P` (via multiplicative inversion on the quadratic-residue subgroup) and `Xᵀ * X = p • 1 - 2 • J` (via quadratic character shift orthogonality), so `X` is invertible and `2 • A = X * (1 - O)` where `O = X⁻¹ * Xᵀ * diag(ε)` is an odd-dimensional orthogonal matrix with `det O = 1`. Thus `det (1 - O) = -det (1 - O) = 0`, giving `(legendreMatrix p).det = 0`.
  2. **`p % 4 = 1` (`det_ne_zero_of_mod_four_eq_one`):** Here `m` is even and `(C : ZMod p)^2 = -1`. Reducing `legendreMatrix p` modulo `p` via Euler's criterion (`legendreSym.eq_pow`) and expanding `(x i + z j)^m` with `x i = (i + 1)^2` (`(x i)^m = 1`) and `z j = -C * (j + 1)` gives `M̄ = vandermonde x * diag(m.choose k) * W`. Reversing rows `1..m-1` and applying `Matrix.det_updateRow_add` + cyclic shift yields `det W = ± (1 - ∏ j, z j) * det (vandermonde z)` with `∏ j, z j = (-1)^(m/2) * C ≠ 1` (else `C^2 = 1`, contradicting `C^2 = -1` mod odd `p`). Hence `det M̄ ≠ 0` in `ZMod p`, so `(legendreMatrix p).det ≠ 0` in `ℤ`.
- **Verification:**
  - `lake env lean -j 4 Bridge_OEIS_226163.lean` → exit code `0`, ZERO warnings.
  - `#print axioms OeisA226163.conjecture` → `[propext, Classical.choice, Quot.sound]`.
  - 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
