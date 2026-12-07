# WeighingMatrix_Asymptotic

- **FormalConjectures Target:** `FormalConjectures/Wikipedia/WeighingMatrix.lean`
- **Declaration:** `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` (`research solved`, unlinked `sorry`)
- **Statement (verbatim):**
  ```lean
  theorem weighing_matrix_conjecture.variants.asymptotic (w : ℕ) :
      ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W
  ```
- **Live Open PR Check (proxy unset):** 0 open PRs on `google-deepmind/formal-conjectures` across `WeighingMatrix`, `weighing_matrix`, `IsWeighingMatrix`, `Eades`.
- **Lean / Mathlib:** `leanprover/lean4:v4.36.0`, pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Proof Overview (Eades 1976 / Geramita–Seberry Theorem 7.17):**
  1. **Binary skew-symmetric doubling (`exists_four_mul_pow_two_weighing`):** Constructs skew-symmetric weighing matrices `W(2^k, w)` for every `w : ℕ` via `2 × 2` block doubling (`2w` and `2w + 1`), yielding `W(4 * 2^r, w)` by 4-fold direct sum.
  2. **Odd-order normal weighing matrices with reversal involution (`exists_odd_goodWeighing_sq`):**
     - `p = 2`: explicit circulant `W(7, 4)`.
     - Odd primes `p`: negacyclic `W(p^2 + p + 1, p^2)` built from the trace + quadratic character on `GaloisField p 3` (proving nondegeneracy of the trace form, projective fiber bijection `(ZMod p)ˣ × Fin (p^2+p+1) ≃ (GaloisField p 3)ˣ`, and character-sum orthogonality).
     - General `a : ℕ`: strong induction via Kronecker product gives odd `m` and `GoodWeighing m (a^2)`.
  3. **Lagrange four-square theorem + Goethals–Seidel `4 × 4` array (`exists_odd_four_mul_weighing`):** Decomposes `w = a^2 + b^2 + c^2 + d^2`, lifts the 4 odd-order `GoodWeighing` matrices to commuting normal tensor factors on `Fin M` (`Odd M`) with joint reversal involution `R`, and assembles the Goethals–Seidel array to obtain `W(4 * M, w)` with `Odd M`.
  4. **Frobenius coin lemma + block-diagonal direct sum:** Since `Nat.Coprime (2^r) M`, every `m ≥ 2^r * M` writes as `m = c * 2^r + d * M`, giving `W(4 * m, w)` for all sufficiently large `m`.
- **Verification:**
  - `lake env lean -j 4 Bridge_WeighingMatrix_Asymptotic.lean` → exit code `0`, ZERO warnings.
  - `#print axioms WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` → `[propext, Classical.choice, Quot.sound]`.
  - 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
