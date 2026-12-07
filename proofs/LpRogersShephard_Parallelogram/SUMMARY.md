# LpRogersShephard_Parallelogram

## Target
- **FormalConjectures file:** `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean`
- **Theorem:** `Arxiv.«2607.03582».volume_lpSum_eq_of_isParallelogramAtOrigin` (`@[category research solved, AMS 52]`, unlinked `sorry`)
- **Open PR check:** Verified `0` open PRs on `google-deepmind/formal-conjectures` across all 5 queries (`LpRogersShephard`, `2607.03582`, `RogersShephard`, `lpSum`, `rsConstant`).

## Verification
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib (`v4.36.0`)
- **Bridge file:** `Bridge_LpRogersShephard_Parallelogram.lean` (100% pure Mathlib, self-contained)
- **Kernel check:** `lake env lean -j 4 Bridge_LpRogersShephard_Parallelogram.lean` → **exit code 0, 0 warnings, 0 `sorry`, 0 custom `axiom`**
- **`#print axioms`:** `[propext, Classical.choice, Quot.sound]`

## Proof Outline
1. **Linear equivariance (`GL(2, ℝ)`):** Map the unit square $K_0 = [0,1]^2$ onto $K = \operatorname{conv}\{0, a, b, a+b\}$ via the linear equivalence $T : \mathbb{R}^2 \simeq \mathbb{R}^2$ sending $(e_0, e_1) \mapsto (a, b)$. Using `LinearMap.adjoint`, prove $h_{T(S)}(u) = h_S(T^* u)$ and $K \oplus_p (-K) = T(K_0 \oplus_p (-K_0))$, reducing the identity via `Measure.addHaar_image_linearMap` to the unit square $K_0$.
2. **Exact 4-quadrant description of $K_0 \oplus_p (-K_0)$:** Compute $h_{K_0}(u) = \max(u_0, 0) + \max(u_1, 0)$ and $h_{-K_0}(u) = \max(-u_0, 0) + \max(-u_1, 0)$. By two-term Hölder (`Real.young_inequality_of_nonneg`) and dual testing at $(\pm a^{q-1}, \mp b^{q-1})$, prove $K_0 \oplus_p (-K_0)$ consists of $[0,1]^2$ in Quadrant I, $[-1,0]^2$ in Quadrant III, $\{(-x)^q + y^q \le 1\}$ in Quadrant II, and $\{x^q + (-y)^q \le 1\}$ in Quadrant IV.
3. **Tonelli volume:** Transport Lebesgue measure on `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ` via `PiLp.volume_preserving_toLp` and `volume_preserving_finTwoArrow`, remove measure-zero axes and boundary lines, and apply `Measure.prod_apply` + `ofReal_integral_eq_lintegral_ofReal`.
4. **Beta–Gamma evaluation:** Substitute $x = t^{1/q}$ via `integral_comp_rpow_Ioi_of_pos` and evaluate via `Complex.Gamma_mul_Gamma_eq_betaIntegral` and `Real.Gamma_add_one` to obtain $\operatorname{vol}(K_0 \oplus_p (-K_0)) = 2 \Gamma(1+1/q)^2 / \Gamma(1+2/q) + 2 = \operatorname{rsConstant}(q)$.
