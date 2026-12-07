# Bridge Summary: `SierpinskiEgyptianFractionConjecture.sierpinski_counterexamples_hasDensity_zero` via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Wikipedia/SierpinskiEgyptianFractionConjecture.lean` (live-verified ZERO open PRs cover `SierpinskiEgyptianFractionConjecture`, `Webb`, or `sierpinski_counterexamples_hasDensity_zero`)
- **Definitions reproduced verbatim**:
  - `Set.partialDensity`, `Set.HasDensity` (from `FormalConjecturesForMathlib/Data/Set/Density.lean`)
  - `SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition` (from `FormalConjectures/Wikipedia/SierpinskiEgyptianFractionConjecture.lean`)
- **Unlinked `research solved` theorem closed (1 theorem)**:
  - `SierpinskiEgyptianFractionConjecture.sierpinski_counterexamples_hasDensity_zero` (`@[category research solved, AMS 11]`, UNLINKED):
    `{n : ℕ | ¬ HasSierpinskiDecomposition n}.HasDensity 0`.

## Upstream Formalization (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.NumberTheory.SumTwoSquares.LandauSieve` (`Nat.exists_sumTwoSqCount_le`: Landau's upper bound `B(x) ≤ C * x / √(log x)` for `x ≥ 2`, 100% axiom-clean, 0 `sorry`, 0 `@[megatheorem]`).
- `PaperLib.NumberTheory.SumTwoSquares.RepresentationCount` (`Nat.isSumTwoSq_iff_factorization`).

## Bridge Architecture
```text
5 / (4k - 1) = 1 / k + 1 / (4k - 1) + 1 / (k * (4k - 1))   [∀ k ≥ 1]
  + divisibility closure (d ∣ n ⇒ HasSierpinskiDecomposition d → HasSierpinskiDecomposition n)
  ⇒ every positive counterexample n ≥ 1 has NO prime factor p ≡ 3 (mod 4)
  ⇒ Nat.IsSumTwoSq n   [via Nat.isSumTwoSq_iff_factorization]
  ⇒ #{n < b | ¬ HasSierpinskiDecomposition n} ≤ 1 + Nat.sumTwoSqCount b
  ⇒ partialDensity b ≤ 1 / b + C / √(log b) → 0   [via PaperLib Nat.exists_sumTwoSqCount_le]
```

## Verification Result
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (zero warnings, zero errors, zero `sorry`, zero `native_decide`)
- **Exact `#print axioms` output**:
```text
'SierpinskiEgyptianFractionConjecture.sierpinski_counterexamples_hasDensity_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
