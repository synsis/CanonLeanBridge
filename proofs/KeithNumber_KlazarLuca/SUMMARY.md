# Bridge Summary: `KeithNumber.klazar_luca_keith_counting_bound` (Klazar–Luca 2007, Theorem 1.2)

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Wikipedia/KeithNumber.lean` (live-verified ZERO open PRs cover `Keith` or `Klazar`)
- **Definitions reproduced verbatim**:
  - `KeithNumber.keithWindowStep`
  - `KeithNumber.IsKeithNumberBase`
  - `KeithNumber.IsKeithNumber`
- **Unlinked `research solved` theorem closed (1 theorem)**:
  - `KeithNumber.klazar_luca_keith_counting_bound` (`@[category research solved, AMS 11]`, UNLINKED):
    `∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x → ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤ C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ)))` (proved with explicit constant `C = 700`).

## Proof Architecture (Pure Mathlib `v4.36.0`)
1. **Linearization of the Keith recurrence**: `keithWindowStep^[m]` on a `k`-digit base-10 integer `N` with digits `d : Fin k → Fin 10` evaluates to `∑ i : Fin k, keithCoeff k hk m i * (d i).val`, with `keithCoeff k hk m i` monotone in `i`, shift identity `c(m + 1, 0) = c(m, k - 1)`, upper bound `c(m + 1, 0) ≤ 2 * c(m, 0)`, and 2-step doubling `2 * c(m, 0) ≤ c(m + 2, 0)`.
2. **Digit-sum bucketing for fixed digit length `k ≥ 2`**:
   - **Bucket A (`∑ d i < k`)**: Markov's inequality on `∑ d, (1/2) ^ (∑ d i) = (∑_{r < 10} 2^(-r))^k ≤ 2^k` bounds Bucket A by `4^k ≤ 10^k / √k`.
   - **Bucket B (`k ≤ ∑ d i ≤ 9k`)**: the coefficient bounds force `10^(k-1) ≤ 18 * k * c(m, 0)` and `k * c(m, 0) < 10^k`, confining `m` to an interval `Ico m₀ (m₀ + 16)` of at most `16` step counts.
3. **Sperner / Littlewood–Offord bound on `{0, ..., 9}^k`**: for each `(k, m)`, the coefficients `α i = c(m, i) - 10^(k - 1 - i)` are strictly increasing, so at least `k - 1` are nonzero. Splitting `d i = r i + 5 * b i` (`r i : Fin 5`, `b i : Bool`) turns each `(r, b_{z₀})` fiber into an antichain in `Finset {i : Fin k // i ≠ z₀}`, bounded via `IsAntichain.sperner` by `(k - 1).choose ((k - 1) / 2) ≤ 2^(k - 1) / √k`, giving at most `16 * 10^k / √k` solutions in Bucket B and `17 * 10^k / √k` total `k`-digit Keith numbers.
4. **Summation**: `∑_{k=2}^K 17 * 10^k / √k ≤ 34 * 10^K / √K ≤ 680 * x / √(log x) ≤ 700 * x / √(log x)`.

## Verification Result
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (zero warnings, zero errors, zero `sorry`, zero `native_decide`)
- **Exact `#print axioms` output**:
```text
'KeithNumber.klazar_luca_keith_counting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
