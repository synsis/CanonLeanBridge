# MicroscopicWeighting — Verified Lean 4 Proofs (2 Theorems)

## Targets (`FormalConjectures`)
- **File:** `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`
- **Declarations (verbatim, BOTH UNLINKED `sorry`, `@[category research solved, AMS 15 51]`):**
  1. `Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting`:
     ```lean
     theorem hasFiniteConcentration_of_hasMicroscopicWeighting
         (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X)
     ```
  2. `Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit`:
     ```lean
     theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
         HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X)
     ```
- **Live Open PR Check (proxy unset):** 0 open PRs (`total_count: 0`).

## Proof Summary & Dependency
- **Bridge file:** `Bridge_MicroscopicWeighting.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Dependencies:** Pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), zero external paper dependencies.
- **Method:**
  1. Proves `t ↦ det (similarityMatrix X t)` is globally real-analytic (`AnalyticOnNhd ℝ _ Set.univ`) and converges to `det 1 = 1` as `t → +∞`, hence by the isolated-zeros theorem `IsUnit (similarityMatrix X t).det` holds eventually as `t → 0⁺`.
  2. For Theorem 3.1(3) (`hasFiniteConcentration_of_hasMicroscopicWeighting`): takes `t → 0⁺` in `Z(t) w(t) = 1` to obtain `∑ j, w j = 1`, and divides `Z(t) w(t) = 1` after subtracting `J w(t)` by `-t` to show `A(t) w(t)` is a constant vector whose limit `D w` is therefore constant.
  3. For Theorem 3.8 (`hasMicroscopicWeighting_iff_of_isUnit`): given `IsUnit D.det` and gauging `(g, c)`, deduces `c ≠ 0` and `D⁻¹ 1 = c⁻¹ • g`, defines `u(t) = A(t)⁻¹ 1` and `s(t) = ∑ i, u(t) i → c⁻¹ ≠ 0`, proves the exact identity `Z(t) ((s(t) - t)⁻¹ • u(t)) = 1`, and takes `t → 0⁺` to conclude `weighting X t → g`.

## Kernel Verification
- Command: `lake env lean -j 4 Bridge_MicroscopicWeighting.lean`
- Result: Exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, zero `@[megatheorem]`, zero custom axioms.
- `#print axioms` (both theorems): `[propext, Classical.choice, Quot.sound]`
