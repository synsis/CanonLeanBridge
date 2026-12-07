# Proof Summary: `Arxiv.«1609.08688».maximalLength_pow_eventually` (Gowers–Long 2021)

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean` (verified ZERO open PRs touching `maximalLength_pow_eventually`; PR `#7660` only touches `maximalLength_ge_of_isSquare` and `maximalLength_pow`, and PR `#9261` only touches `maximalLength_four`)
- **Unlinked `research solved` theorem closed**:
  - `Arxiv.«1609.08688».maximalLength_pow_eventually` (`@[category research solved, AMS 5]`, UNLINKED): if `1 < n` and `F n = n ^ e`, then for every `b < e`, eventually `m ^ b ≤ F m` as `m → ∞`.

## Proof Architecture (Pure Mathlib `v4.36.0`)
1. Prove `valid_length_le_sq` (`s.length ≤ n ^ 2`) via pigeonhole on `(s[k] 0, s[k] 1) ∈ Icc 1 n × Icc 1 n` to obtain `BddAbove` and existence of a maximal 2-increasing sequence of length `F n`.
2. Establish monotonicity (`n ≤ m → F n ≤ F m`) and supermultiplicativity (`F n * F m ≤ F (n * m)`) via the lexicographic block product `(a i - 1) * m + b i`, yielding `(F n) ^ k ≤ F (n ^ k)` by induction.
3. For `b ≤ 0`, `m ^ b ≤ 1 ≤ F m` for all `m ≥ 1`. For `0 < b < e`, set `K = ⌈b / (e - b)⌉₊`; for every `m ≥ n ^ K` with `k = Nat.log n m ≥ K`, we have `(k + 1) * b ≤ k * e` and hence `m ^ b ≤ (n ^ (k + 1)) ^ b ≤ (n ^ k) ^ e = (F n) ^ k ≤ F (n ^ k) ≤ F m`.

## Verification Result
- **Lean version**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (0 warnings, 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`)
- **Exact `#print axioms` output**:
```text
'Arxiv.«1609.08688».maximalLength_pow_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
```
