# Green42_DimensionOne

## Target
- **FormalConjectures file:** `FormalConjectures/GreensOpenProblems/42.lean`
- **Theorem:** `Green42.green_42.variants.dimension_one` (`@[category research solved, AMS 51 52]`, unlinked `sorry` — Cohn–Elkies 2003, dimension 1)
- **Open PR check:** Verified `0` conflicting open PRs on `google-deepmind/formal-conjectures` across `Green42`, `CohnElkies`, `green_42`, `GreensOpenProblems/42` (PR #7718 only touches `green_42` in dimension 2).

## Verification
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib (`v4.36.0`)
- **Bridge file:** `Bridge_Green42_DimensionOne.lean` (100% pure Mathlib, self-contained)
- **Kernel check:** `lake env lean -j 4 Bridge_Green42_DimensionOne.lean` → **exit code 0, 0 warnings, 0 `sorry`, 0 custom `axiom`**
- **`#print axioms`:** `[propext, Classical.choice, Quot.sound]`

## Proof Outline
- Take the 1D radial tent function `f(x) = max 0 (1 - ‖x‖ / 2)` on `ℝ^1 = EuclideanSpace ℝ (Fin 1)`.
- Transport the Fourier transform `𝓕` from `ℝ^1` to `ℝ` via the linear isometry equivalence `realToR1 : ℝ ≃ₗᵢ[ℝ] ℝ^1` (`Real.fourier_comp_linearIsometry`).
- Compute `fHat f t = ∫ x in (-2)..2, (1 - |x| / 2) * cos (2 π x t 0)` explicitly via the Fundamental Theorem of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) with antiderivative `(1 - x / 2) * sin (ω x) / ω - cos (ω x) / (2 ω²)`, obtaining `fHat f t = 2` at `t 0 = 0` and `2 * (sin (2 π t 0) / (2 π t 0))²` for `t 0 ≠ 0`.
- Verify `CohnElkiesAdmissible` with `C = 9, δ = 1`, radial symmetry, support `‖x‖ ≤ 2`, nonnegativity `fHat f t ≥ 0`, and `f 0 / fHat f 0 = 1 / 2`.
