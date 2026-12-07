# Kaplansky's $u$-Invariant Problem — $u(F) \neq 5$ and $u(F) \neq 7$

## Targets (2 unlinked `research solved` theorems, 0 open PRs)
- **File**: `FormalConjectures/Paper/KaplanskyUInvariant.lean`
  (Note: open PR `#6956` only touches `u_invariant_values.variants.not_three`; `not_five` and `not_seven` have ZERO open PR overlap.)
- **Theorems**:
  1. `KaplanskyUInvariant.u_invariant_values.variants.not_five : ¬ IsUInvariant 5`
  2. `KaplanskyUInvariant.u_invariant_values.variants.not_seven : ¬ IsUInvariant 7`
- **References**:
  - Kneser (1953); Elman–Lam (1973); T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Proposition XI.6.8; Elman–Karpenko–Merkurjev (2008), Corollary 36.4.

## Proof Summary (100% Pure Mathlib)
1. **Diagonalization & Determinant Invariance** (`exists_diagonal_of_anisotropic`, `prod_eq_sq_mul_prod_of_isometryEquiv`): Every anisotropic form on `Fin n → F` (`char F ≠ 2`) diagonalizes to `weightedSumSquares F w` with all `w i ≠ 0`, and isometric diagonal forms have determinants differing by a nonzero square.
2. **Orthogonal Splitting & Hyperbolic Planes** (`split_represented`, `split_hyperbolic_of_isotropic`, `isometryEquiv_hyperbolic_scale`): Any represented nonzero scalar `a` splits off as `⟨a⟩ ⊥ Q'`, and any isotropic nondegenerate diagonal form splits off `⟨1, -1⟩`.
3. **Witt Cancellation** (`reflectionIso`, `witt_cancel_one`): Explicit reflections across `y - e₀` or `y + e₀` cancel `⟨a⟩` (`a ≠ 0`) from `⟨a⟩ ⊥ Q₁ ≃ ⟨a⟩ ⊥ Q₂`.
4. **2-Fold Pfister Forms & Quaternion Norm Multiplicativity** (`pfister2_scale_of_rep`, `pfister2_hyperbolic_of_isotropic`, `pfister2_scale_of_u_le_seven`, `four_dim_sq_det_iso_pfister2`): Explicit left quaternion multiplication gives `c • π ≃ π` whenever `π` represents `c ≠ 0` (and isotropic `π ≃ ⟨1, -1, 1, -1⟩`). Over any field with `u(F) ≤ 7`, `π ⊥ (-c)•π` is isotropic in dimension 8, forcing `c • π ≃ π` for all `c ≠ 0`.
5. **`¬ IsUInvariant 5`**: A 5-dim anisotropic `φ` with `u(F) = 5` represents `det φ`, yielding an anisotropic 5-dim `⟨e⟩ ⊥ π` (`π` 2-fold Pfister). The 6-dim form `π ⊥ ⟨e, e x⟩` is isotropic, and the 2-variable quaternion identity produces a nontrivial zero of `⟨e⟩ ⊥ π`.
6. **`¬ IsUInvariant 7`**: A 7-dim anisotropic `φ` with `u(F) = 7` represents `-det φ`, splitting as `φ ≃ ⟨-δ⟩ ⊥ ψ` with `ψ` 6-dim of determinant `-(s⁻¹)^2`. Then `ψ ⊥ ⟨t, -t⟩ ≃ q₁ ⊥ q₂` splits into two scaled 2-fold Pfister forms, giving `⟨1, -1⟩ ⊥ c • ψ ≃ ⟨1, -1⟩ ⊥ ψ` for `c = δ / ψ 0`. Witt cancellation yields `c • ψ ≃ ψ`, so `ψ` represents `δ`, contradicting `⟨-δ⟩ ⊥ ψ` anisotropic.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (100% pure Mathlib, zero external dependencies)
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_KaplanskyUInvariant_NotFiveSeven.lean`
- Result: Exit code `0`, `0` warnings, `0` `sorry`, `0` custom axioms.
- `#print axioms BridgeKaplanskyUInvariant.KaplanskyUInvariant.u_invariant_values.variants.not_five`:
  `[propext, Classical.choice, Quot.sound]`
- `#print axioms BridgeKaplanskyUInvariant.KaplanskyUInvariant.u_invariant_values.variants.not_seven`:
  `[propext, Classical.choice, Quot.sound]`
