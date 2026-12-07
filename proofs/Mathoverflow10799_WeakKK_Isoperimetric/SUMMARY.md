# Mathoverflow10799_WeakKK_Isoperimetric — Certified Proofs of Both Remaining Theorems in `Mathoverflow/10799.lean`

- **Target file**: `FormalConjectures/Mathoverflow/10799.lean` (`origin/main`)
- **Theorems** (100% verbatim signatures):
  1. `Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai` (`@[category research solved, AMS 5 60]`)
  2. `Mathoverflow10799.discrete_isoperimetric_inequality` (`@[category textbook, AMS 5 60]`)
- **Method**: Pure Mathlib `v4.36.0` proofs via coordinate-splitting (`fiber0`, `fiber1`):
  - Exact Margulis–Russo identity `HasDerivAt (fun q => μFamily q F) (edgeBoundary n p F) p`.
  - Two-point entropy defect concavity (via Mean Value Theorem on `g` with antitone derivative) establishing `discrete_isoperimetric_inequality` (`I^p(F) ≥ (1/p) μ_p(F) log_p μ_p(F)`).
  - Differential-inequality proof of `weak_kahn_kalai` with explicit `C = 2 / ε + 2 / Real.log 2`, applying `strictAntiOn_of_deriv_neg` to `G(p) = p ^ C * (-Real.log (μFamily p F))` on `[n^(-ε) * t, t]` and comparing against `μFamily s F ≥ (s / t) ^ n * μFamily t F`.
- **Verification**: Lean `v4.36.0` + Mathlib `v4.36.0`, exit code `0`, 0 warnings, 0 errors.
- **Axioms**: `[propext, Classical.choice, Quot.sound]` for both theorems.
