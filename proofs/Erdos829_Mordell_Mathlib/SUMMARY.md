# Erdos829_Mordell_Mathlib

## Target
- **File**: `FormalConjectures/ErdosProblems/829.lean`
- **Theorem closed**: `Erdos829.variants.mordell`
  `limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop = (⊤ : ℕ∞)`
- **Result**: Mordell's theorem — the number of representations of `n` as a sum of two cubes is unbounded (`limsup r_3(n) = ∞`).
- **Open PR overlap**: Zero (verified live against `google-deepmind/formal-conjectures`).

## Proof Overview (100% Pure Mathlib)
1. **Primitive tangent iteration on `a^3 + b^3 = 9 c^3`**: Starting from `(2, 1, 1)`, iterate
   `(a', b', c') = (±a (a^3 + 2 b^3), ∓b (2 a^3 + b^3), c |a^3 - b^3|)`.
2. **Coprimality & strict denominator growth**: Prove `a^3 + b^3 = 9 c^3`, `0 < c`, and `Int.gcd a b = 1` are preserved at every step (no prime, not even `3`, can divide both `a'` and `b'`). Hence `a_n ≠ 0`, `b_n ≠ 0`, `a_n ≠ b_n`, `2 * c_n ≤ c_{n+1}`, and `Int.gcd a_n c_n = 1`, so the rational ratios `a_n / c_n` are pairwise distinct.
3. **Infinitely many positive solutions**: For any mixed-sign step `(a_n, b_n)` with ratio `s_n = min(|a_n/b_n|, |b_n/a_n|) ∈ (0, 1)`, either `2 s_n^3 < 1` (yielding `a_{n+1} > 0 ∧ b_{n+1} > 0` immediately) or `2 s_n^3 > 1` (yielding `1 - s_{n+1} = (1 - s_n)(1 + s_n)^3 / (s_n (2 - s_n^3)) > 2 (1 - s_n)`). Thus mixed-sign runs must terminate, giving infinitely many `n` with `a_n > 0 ∧ b_n > 0`.
4. **Denominator clearing**: Given `K` and `N₀`, take `K + 1` distinct positive indices `n ∈ S` (`n ≥ N₀`), set `L = ∏_{n ∈ S} c_n` and `M = 9 L^3 ≥ N₀`. The `K + 1` pairs `((a_n · L/c_n)^3, (b_n · L/c_n)^3)` are pairwise distinct cube pairs summing to `M`, so `sumRep cubes M ≥ K + 1`, giving `limsup = ⊤`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- Command: `lake env lean -j 1 Bridge_Erdos829_Mordell.lean`
- Result: Exit code 0, 0 warnings, 0 `sorry`
- `#print axioms BridgeErdos829Mordell.Erdos829.variants.mordell`: `[propext, Classical.choice, Quot.sound]`
