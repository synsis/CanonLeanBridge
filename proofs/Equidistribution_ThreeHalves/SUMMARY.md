# Equidistribution_ThreeHalves — Certified Pure-Mathlib Proofs (2 Theorems)

- **FormalConjectures target:** `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`
- **Theorems proved (both verbatim, unlinked `sorry`, `@[category research solved, AMS 11]`):**
  1. `Equidistribution.isAccumulationPoint_three_halves_pow_infinite`:
     `{x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite`
  2. `Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow`:
     `¬ ∀ x : ℝ, Transcendental ℚ x → IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n)`
- **Live open PRs check:** 0 conflicting open PRs on `google-deepmind/formal-conjectures` (`three_halves`, `UniformDistribution`, `isAccumulationPoint_three_halves`).
- **Toolchain & Dependencies:** Lean `v4.36.0` + pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Kernel Verification:**
  - Command: `lake env lean -j 4 Bridge_Equidistribution_ThreeHalves.lean`
  - Result: **exit 0, 0 warnings, 0 errors, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`** (17s).
  - `#print axioms` for both theorems: `[propext, Classical.choice, Quot.sound]`.

## Proof Summaries
1. **`isAccumulationPoint_three_halves_pow_infinite` (Vijayaraghavan 1940):** Assuming the set of accumulation points `T` is finite, choose `δ > 0` strictly less than `1/5` of every nonzero `|2a - 3b - k|` over `a, b ∈ T`, `k ∈ [-5, 5]`. By compactness of `[0, 1]`, eventually every `f n = Int.fract ((3/2)^n)` lies within `δ` of some `a n ∈ T`. Since `2 f(n+1) - 3 f(n) ∈ [-5, 5] ∩ ℤ`, the gap condition forces `2 a(n+1) - 3 a(n) = 2 f(n+1) - 3 f(n)`, so `Δ(n+1) = (3/2) Δ(n)` for `Δ n = f n - a n`. Boundedness `|Δ(N+k)| < δ` forces `Δ N = 0`, placing the infinite injective sequence `{f(N+k)}` inside the finite set `T`, contradiction.
2. **`isEquidistributedModuloOne_transcendental_three_halves_pow`:** For `q = (3/2)^8 = 6561/256 > 25`, build a nested closed-interval Cantor family indexed by `s : ℕ → Bool` with `cantorStep s (j+1) = ⌈q * cantorStep s j⌉ + (if s j then 1 else 0)` and limit `cantorPoint s = ⨆ j, cantorLeft s j`. Prove `cantorPoint` is injective (hence uncountable range by Cantor diagonalization), while `{y : ℝ | IsAlgebraic ℚ y}` is countable, yielding a transcendental `cantorPoint s` with `Int.fract (cantorPoint s * (3/2)^(8*j)) ≤ 1/10` for all `j`. Along `n = 8 * N`, the fraction of indices hitting `[11/100, 1]` is `≤ 7/8 < 89/100`, contradicting `IsEquidistributedModuloOne`.
