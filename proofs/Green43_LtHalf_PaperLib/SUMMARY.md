# Green's Open Problem 43 — Sub-Half Exponent Variant (`green_43.variants.general_exponent_lt_half`)

## Target
- **File**: `FormalConjectures/GreensOpenProblems/43.lean`
- **Theorem**: `Green43.green_43.variants.general_exponent_lt_half` (unlinked `research solved`, 0 open PRs)
- **Statement**:
  ```lean
  theorem green_43.variants.general_exponent_lt_half :
      ∀ α : ℝ, 0 < α → α < 1 / 2 → SievedLowerBoundExp α
  ```
- **Reference**: Ben Green, *Open Problems* [Gr24, Comments to Problem 43].

## Proof Summary
1. **Dyadic prime count** (`dyadic_primes_card_ge`): Using `PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution` (`Nat.exists_bombieri_vinogradov_primeCountingMod` at modulus `q = 1`), the set `P` of primes in `[X, 2X)` satisfies `|P| ≥ X / (4 log(2X))` for all sufficiently large `X = N^α`.
2. **Residue class counts & pairwise overlap** (`card_residue_class_ge`, `card_residue_class_le`, `card_inter_residue_classes_le`): For any `m > 0` and `r : ℤ`, `N/m - 1 ≤ #{n ∈ [1, N] | m ∣ (n - r)} ≤ N/m + 1`. For distinct primes `p ≠ q`, any two common elements of their residue classes differ by a multiple of `pq`, bounding their intersection in `[1, N]` by `N / (pq) + 1`.
3. **Cauchy–Schwarz**: Letting `w(n) = #{p ∈ P | p ∣ (n - a p)}` on `U = sievedSet N a X (2X)`, we get `M₁ = ∑_{n ∈ U} w(n) ≥ |P| · N / (4X)` and `M₂ = ∑_{n ∈ U} w(n)^2 ≤ 7 |P|^2 (N / X^2) log(2X)` (using `N / X^2 = N^{1 - 2α} ≥ 1`). Cauchy–Schwarz gives `|U| ≥ M₁^2 / M₂ ≥ N / (112 log(2X)) ≥ N^{1 - ε}`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0`
- Upstream dependency: `PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution`
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Green43_LtHalf.lean`
- Result: Exit code `0`, `0` warnings, `0` `sorry`, `0` custom axioms.
- `#print axioms BridgeGreen43.Green43.green_43.variants.general_exponent_lt_half`:
  `[propext, Classical.choice, Quot.sound]`
