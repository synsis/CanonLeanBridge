# Bugeaud06_Boshernitzan

- **Target file**: `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean`
- **Target theorem**: `Bugeaud06.boshernitzan` (`@[category research solved, AMS 11]`)
- **Statement**: Given a real sequence `r : ℕ → ℝ` with `∀ n, 0 < r n`, `¬ BddAbove (Set.range r)`, and `Tendsto (fun n => r (n + 1) / r n) atTop (nhds 1)`,
  ```lean
  dimH {ξ : ℝ | ¬ Dense (Set.range fun n => (↑(ξ * r n) : AddCircle (1 : ℝ)))} = 0
  ```
- **Method**: Self-contained Lean `v4.36.0` / Mathlib proof of Boshernitzan's 1994 theorem via:
  1. Decomposing the exceptional set into countably many pieces `Piece (M, q, k)` avoiding a ball of radius `ε = 1/(k+4)` around `q` on `[-M-1, M+1]`.
  2. Proving the Fejér kernel upper bound `(1/d) ‖∑_{k<d} e(k x)‖² ≤ 1/(4 d ‖x‖_{ℝ/ℤ}²)` via Jordan's inequality (`2 |u| ≤ sin(π |u|)`).
  3. Proving discrete Parseval on `Fin P` (`P = 2 d L`) and combining with Cauchy–Schwarz to show that any subset `A ⊆ Fin P` avoiding a `δ`-ball for every shifted arithmetic frequency `j ∈ {1, ..., L}` satisfies `A.card ≤ 11 d³` (independent of `L`).
  4. Using sublacunarity (`r (n+1) / r n → 1` and unboundedness) to approximate `j / Δ` simultaneously for `j = 1, ..., L` on any small interval `[ξ₀, ξ₀ + Δ]`, yielding an iterated covering by `N₀ (11 d³)^t` intervals of length `Δ₀ / P^t`.
  5. Applying `MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum` and `dimH_le_of_hausdorffMeasure_ne_top` with `P = 2 d L` chosen so `11 d³ ≤ P^s` for any prescribed `s > 0`, concluding `dimH (Piece idx) = 0` and hence `dimH E = 0` by countable stability `dimH_iUnion`.
- **Toolchain**: `leanprover/lean4:v4.36.0` (pure Mathlib `v4.36.0`).
- **Verification**: Compiled cleanly with exit code `0`, `0` warnings, `0` errors, `0` `sorry`/`admit`/`native_decide`/custom axioms.
- **Axioms**: `'Bugeaud06.boshernitzan' depends on axioms: [propext, Classical.choice, Quot.sound]`.
