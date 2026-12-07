# Bugeaud61_KoksmaAlmostEvery

## Target
- **FormalConjectures file:** `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean`
- **Theorem:** `Bugeaud61.problem_10_61.variants.almost_every` (`@[category research solved, AMS 11 37]`, unlinked `sorry` — Koksma's 1935 metric equidistribution theorem)
- **Open PR check:** Verified `0` conflicting open PRs on `google-deepmind/formal-conjectures` across `Problem10_61`, `Bugeaud61`, `Koksma`, `Pisot`, `10_61`, `Bugeaud`.

## Verification
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib (`v4.36.0`)
- **Bridge file:** `Bridge_Bugeaud61_KoksmaAlmostEvery.lean` (100% pure Mathlib, self-contained)
- **Kernel check:** `lake env lean -j 4 Bridge_Bugeaud61_KoksmaAlmostEvery.lean` → **exit code 0, 0 warnings, 0 `sorry`, 0 custom `axiom`**
- **`#print axioms`:** `[propext, Classical.choice, Quot.sound]`

## Proof Outline
1. **Weyl's Criterion (`isEquidistributedModuloOne_of_weyl`):** From `span_fourier_closure_eq_top` on `C(AddCircle (1 : ℝ), ℂ)`, vanishing Cesàro means of `fourier h` (`h ≠ 0`) imply Cesàro convergence for all continuous `1`-periodic functions `f : C(AddCircle (1 : ℝ), ℝ)` to `∫ x in 0..1, f x`. Sandwiching `1_{[c, d]}` between continuous `AddCircle 1` tent functions built via `Metric.infDist` yields `IsEquidistributedModuloOne`.
2. **Koksma's $L^2$ Exponential Sum Bound (`koksma_L2_bound`):** Expanding `‖∑_{n < N} e(h ξ α^{n+1})‖²` on `[k, k+1]` (`k : ℤ`) and integrating each off-diagonal term via `integral_exp_mul_complex` gives `∫ ξ in Icc k (k+1), ‖S_N(ξ)‖² ≤ C / N`, where `C = 1 + (2 / (α - 1)) * ∑' m, m * α⁻¹ ^ m < ∞` (`summable_pow_mul_geometric_of_norm_lt_one`).
3. **Subsequence `j²` + Borel–Cantelli + Gap Filling:** Applying `lintegral_tsum` and `ae_lt_top` along `N_j = (j + 1)²` yields `S_{(j+1)²}(ξ) → 0` a.e. on `[k, k+1]`; gap filling (`N - j² ≤ 2 j` for `j = Nat.sqrt N`) upgrades to all `N`. Intersecting over `h ∈ ℤ \ {0}` (`ae_all_iff`) and taking the countable union over `k : ℤ` gives the a.e. statement on `ℝ`.
