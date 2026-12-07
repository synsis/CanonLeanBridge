# LamLitt_Eisenstein_Mathlib

## Target
- **File**: `FormalConjectures/LittProblems/1.lean`
- **Theorem closed**: `LamLitt.lam_litt.variants.eisenstein`
  `(f : PowerSeries ℚ) (hAlg : IsAlgebraic (Polynomial ℚ) f) : ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N`
- **Result**: Eisenstein's theorem (1852) — every formal power series `f ∈ ℚ[[X]]` algebraic over `ℚ[X]` has bounded denominators (`∃ N : ℕ`, all coefficients lie in `ℤ[1/N]`).
- **Open PR overlap**: Zero (verified live against `google-deepmind/formal-conjectures`).

## Proof Overview (100% Pure Mathlib)
1. Take a minimal-degree nonzero annihilating polynomial `P ∈ (ℚ[X])[Y]` (`P ≠ 0`, `P.aeval f = 0`, `deg P = d ≥ 1`). By characteristic zero and minimality, `g := P'.aeval f ≠ 0`.
2. Let `k` be the least index with `c := coeff k g ≠ 0`, and split `f = f₀ + X^{k+1} h` (`deg f₀ ≤ k`).
3. Binomial-Taylor expand `0 = P(f₀ + δ) = p₀ + p₁ δ + δ² R_tail` (`δ = X^{k+1} h`), noting `p₁ = P'(f₀)` agrees with `g` through degree `k`, so `p₁ = X^k u` with `u.coeff 0 = c ≠ 0`, and consequently `p₀ = X^{2k+1} r₀`.
4. Cancel `X^{2k+1}` via `PowerSeries.coeff_X_pow_mul` to obtain `r₀ + u * h + X * (h^2 * R_tail) = 0`.
5. Choose `N` clearing denominators of all coefficients of `f₀, r₀, u`, the finitely many Taylor-tail polynomials `B m j`, and `c.num.natAbs` (so `c⁻¹ ∈ ℤ[1/N]`).
6. Strong induction on `n` extracts `c * coeff n h ∈ ℤ[1/N]` from the `n`-th coefficient of `r₀ + u * h + X * (h^2 * R_tail) = 0`, hence `coeff n h ∈ ℤ[1/N]` for all `n`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- Command: `lake env lean -j 1 Bridge_LamLitt_Eisenstein.lean`
- Result: Exit code 0, 0 warnings, 0 `sorry`
- `#print axioms BridgeLamLittEisenstein.LamLitt.lam_litt.variants.eisenstein`: `[propext, Classical.choice, Quot.sound]`
