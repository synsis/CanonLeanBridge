# Bridge Summary: `Erdos5_GPY_PaperLib` (Small Prime Gaps: `0 ∈ limitPointSet`)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/5.lean` (0 open PRs touching `goldston_pintz_yildirim`; PR `#9419` only touches `westzynthius`!)
- **Theorem closed**:
  - `Erdos5.erdos_5.variants.goldston_pintz_yildirim` (`@[category research solved, AMS 11]`, lines 110–112):
    `(0 : ℝ) ∈ limitPointSet`, i.e., `0` is a limit point of `(p_{n+1} - p_n) / log n`.
- **Verbatim definitions reproduced**: `primeGap` (from `FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`), `Erdos5.normalizedGap`, `Erdos5.limitPointSet`.

## Upstream Proof (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao`:
  - `Nat.exists_bounded_prime_gap`: unconditional Maynard–Tao bounded prime gaps theorem (`∃ B ≥ 2, ∀ N, ∃ p q, N ≤ p ∧ p < q ∧ q ≤ p + B ∧ p.Prime ∧ q.Prime`) under strictly the 3 standard Lean axioms.

## Bridge Architecture
- Extracts infinitely many indices `n = Nat.count Nat.Prime p` with `primeGap n ≤ q - p ≤ B`.
- Since `B / log n → 0` and `0 ≤ normalizedGap n ≤ B / log n`, `normalizedGap n` visits every neighborhood of `0` frequently (`MapClusterPt 0 atTop normalizedGap`).

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos5_GPY.lean
```
Result: **exit code 0, zero warnings**.
```
'Erdos5.erdos_5.variants.goldston_pintz_yildirim' depends on axioms: [propext, Classical.choice, Quot.sound]
```
