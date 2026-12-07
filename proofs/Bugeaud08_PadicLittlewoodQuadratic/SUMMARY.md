# Bugeaud08_PadicLittlewoodQuadratic

## Target
- **FormalConjectures file:** `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_8.lean`
- **Theorem:** `Bugeaud08.problem_10_8.variants.quadratic` (`@[category research solved, AMS 11]`, unlinked `sorry`)
- **Open PR check:** Verified `0` conflicting open PRs on `google-deepmind/formal-conjectures` across `Problem10_8`, `Bugeaud08`, `Bugeaud`, `Littlewood`, `padic_littlewood`, `dMT04`.

## Verification
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib (`v4.36.0`)
- **Bridge file:** `Bridge_Bugeaud08_PadicLittlewoodQuadratic.lean` (100% pure Mathlib, self-contained)
- **Kernel check:** `lake env lean -j 4 Bridge_Bugeaud08_PadicLittlewoodQuadratic.lean` → **exit code 0, 0 warnings, 0 `sorry`, 0 custom `axiom`**
- **`#print axioms`:** `[propext, Classical.choice, Quot.sound]`

## Proof Outline
1. From `(minpoly ℚ ξ).natDegree = 2`, clear denominators to obtain integers `A > 0, B, C` with `A ξ² + B ξ + C = 0` and discriminant `D = B² - 4 A C > 0` non-square in `ℤ`, giving `2 A ξ + B = s √D` (`s ∈ {±1}`).
2. Apply Pell's equation (`Pell.Solution₁.exists_pos_of_not_isSquare`) to obtain `(x₁, y₁)` with `x₁ > 1, y₁ > 0` and `x₁² - D y₁² = 1`, and define the linear recurrence `(xₙ, yₙ)` with `xₙ² - D yₙ² = 1` and `xₙ, yₙ > 0` (`n ≥ 1`).
3. For any `k : ℕ`, the unimodular matrix `M = [[x₁, D y₁], [y₁, x₁]]` over `ZMod (p ^ k)` lies in the finite group `(Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))ˣ`, so `M ^ r = 1` for `r = Fintype.card _ ≥ 1`. Hence `p ^ k ∣ yᵣ`.
4. Setting `q = 2 A yᵣ ≥ 1` gives `p ^ k ∣ q` (so `padicNorm p q ≤ p⁻ᵏ` via `padicNorm.dvd_iff_norm_le`) and `distToNearestInt (q * ξ) ≤ |xᵣ - yᵣ √D| ≤ 1 / yᵣ`, hence `q * |q|_p * ‖q ξ‖ ≤ 2 A · p⁻ᵏ → 0` as `k → ∞`, yielding `sInf S = 0`.
