# Erdős Problem 94 (`erdos_94.variants.no_three_on_a_line`) — Verified Lean 4 Proof

## Target
- **File**: `FormalConjectures/ErdosProblems/94.lean`
- **Theorem**: `Erdos94.erdos_94.variants.no_three_on_a_line` (Lefmann–Thiele 1995)
- **Statement**:
  ```lean
  theorem erdos_94.variants.no_three_on_a_line : ∃ C > (0 : ℝ), ∀ P : Finset ℝ²,
      NonTrilinear (P : Set ℝ²) →
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ C * (P.card : ℝ) ^ 3
  ```

## Proof Architecture (Pure Mathlib)
- Surfaced via `CanonEngine` Phase 2 matching `ErdosProblems/94.lean` against `PaperLib.Geometry.Discrete.PolynomialPartitionCore`, yielding a completely self-contained pure-Mathlib proof with explicit constant `C = 1` (actually `3 / 4`):
  1. For any two distinct points `a ≠ b` in `ℝ²`, all points equidistant from `a` and `b` lie on their perpendicular bisector (a single line in `ℝ²`), so any three such points are collinear.
  2. By `NonTrilinear (P : Set ℝ²)`, at most `2` points `c ∈ P` satisfy `dist c a = dist c b`.
  3. Double counting `2 * distanceMultiplicity P u ≤ ∑ c ∈ P, d(c, u)` and Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) give `4 * ∑ u, f(u)^2 ≤ |P| * ∑ c ∈ P, ∑ u, d(c, u)^2`.
  4. Splitting pairs `(a, b) ∈ (P.erase c)²` with `dist c a = dist c b` into diagonal (`a = b`, at most `|P|`) and off-diagonal (`a ≠ b`, at most `2` equidistant centers `c ∈ P` per ordered pair `(a, b) ∈ P.offDiag`) yields `∑ c ∈ P, ∑ u, d(c, u)^2 ≤ 3 * |P|^2`, hence `∑ u, f(u)^2 ≤ (3 / 4) * |P|^3 ≤ 1 * |P|^3`.

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos94_NoThreeOnLine.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `megatheorem`
- `#print axioms Erdos94.erdos_94.variants.no_three_on_a_line`:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open`): zero competing PRs on `erdos_94`, `Erdos94`, `no_three_on_a_line`, or `Lefmann`.
