# Bridge Summary: `Wikipedia_Transcendental_PaperLib` (Rivoal 2012 + $\Gamma(1/2)$)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/Wikipedia/Transcendental.lean` (0 open PRs touching either theorem!)
- **Theorems closed** (2 unlinked `research solved` theorems):
  1. `Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant` (`@[category research solved, AMS 11 33]`, lines 146–149):
     $$\text{Transcendental }\mathbb{Q}\;\gamma \;\lor\; \text{Transcendental }\mathbb{Q}\;\delta$$
     (**Rivoal's Theorem, 2012**, *Michigan Math. J.* 61(2), 239–254).
  2. `Transcendental.transcendental_gamma_one_div_two` (`@[category research solved, AMS 33]`, lines 170–172):
     $$\text{Transcendental }\mathbb{Q}\;\Gamma(1/2)$$
     (since $\Gamma(1/2) = \sqrt{\pi}$ and $\pi$ is transcendental by Lindemann's theorem).
- **Verbatim definitions**: `gompertzConstant := -exp 1 * ∫ (t : ℝ) in Set.Ioi 1, exp (-t) / t` from `FormalConjecturesForMathlib/Data/Real/Constants.lean` (note: PR `#9248` flips the sign of `gompertzConstant`; since `Transcendental ℚ (-x) ↔ Transcendental ℚ x`, the exact same proof applies under either sign with `a := ±gompertzConstant`).

## Upstream Proofs (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.NumberTheory.SiegelShidlovsky.Transcendence`:
  - `SiegelShidlovsky.transcendental_mul_exp_add_mul_expIntegral`: unconditional Siegel–Shidlovsky theorem for the rank-2 $E$-function system $(\exp(x), \operatorname{Ein}(-x))$ giving transcendence of every nontrivial $\overline{\mathbb{Q}}$-linear combination $a e^x + b \operatorname{Real.expIntegralSeries}(x)$ at any nonzero algebraic $x$.
- `TauCeti.NumberTheory.Transcendental.Lindemann.Corollaries`:
  - `TauCeti.transcendental_pi`: Lindemann's theorem (`Transcendental ℚ π`).
- Mathlib `v4.36.0`:
  - `Real.eulerMascheroniConstant_eq_neg_integral_log` (`Mathlib.NumberTheory.Harmonic.GammaDeriv`)
  - `Real.Gamma_one_half_eq` (`Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`)

## Bridge Architecture
```
  γ = -∫_0^∞ log(t) e^{-t} dt   (Mathlib: eulerMascheroniConstant_eq_neg_integral_log)
    = -∫_0^1 log(t) e^{-t} dt - ∫_1^∞ log(t) e^{-t} dt
    = ∫_0^1 (1 - e^{-t})/t dt - ∫_1^∞ e^{-t}/t dt          [IBP via FTC-2 on (0,1) and (1,∞)]
    = -Real.expIntegralSeries (-1) - (-δ · e^{-1})         [FTC-2 on Real.expIntegralSeries(-u)]
  ⟹  δ · e^{-1} + (-1) · Real.expIntegralSeries (-1) = γ
  ⟹  if both γ, δ algebraic over ℚ, contradicts SiegelShidlovsky.transcendental_mul_exp_add_mul_expIntegral
```
And for $\Gamma(1/2)$:
```
  Real.Gamma (1 / 2) = √π  ⟹  IsAlgebraic ℚ (√π) ⟹ IsAlgebraic ℚ π  ⟹  ⊥ (TauCeti.transcendental_pi)
```

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Wikipedia_Transcendental.lean
```
Result: **exit code 0, zero warnings**.
```
'Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Transcendental.transcendental_gamma_one_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```
