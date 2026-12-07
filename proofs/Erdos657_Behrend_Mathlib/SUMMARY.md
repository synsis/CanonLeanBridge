# Staged Bridge: `Erdos657_Behrend_Mathlib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/657.lean` (**0 open PRs**)
- Definitions reproduced verbatim from `FormalConjecturesForMathlib/{Data/Set/Triplewise,Geometry/2d,Geometry/Metric}.lean`:
  - `Set.Triplewise`, `IsIsosceles`, `Set.IsIsoscelesFree`, `distanceSet`, `distinctDistances`
- Theorem closed (unlinked `research solved`):
  - `Erdos657.erdos_657.variants.dim_one_upper` (`ErdosProblems/657.lean#L107-L111`) — **Behrend (1946) / Dumitrescu (2008)**:
    ```lean
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset ℝ, A.card = n ∧ (A : Set ℝ).IsIsoscelesFree ∧
        (distinctDistances A : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * √(Real.log n))
    ```

## Upstream Dependency (**Pure Mathlib!** Lean `v4.36.0`, 0 `sorry`, 0 custom `axiom`, 0 external PaperLib deps)
- `Mathlib.Combinatorics.Additive.AP.Three.Behrend` (`Behrend.roth_lower_bound`, `rothNumberNat_spec`)

## Bridge Composition
- Choose `C = 17` and threshold `n ≥ 2 ^ 16`.
- Set `N := ⌈n * exp(8 * √(log n))⌉₊`. Using `log n ≥ 9`, verify `N ≤ n ^ 4`, hence `4 * √(log N) ≤ 8 * √(log n)`, so `Behrend.roth_lower_bound` yields `n ≤ rothNumberNat N`.
- Extract a 3-AP-free subset `S ⊆ range N` of size `rothNumberNat N` via `rothNumberNat_spec N`, take an `n`-element subset `A₀ ⊆ S`, and cast to `A := A₀.image (Nat.cast : ℕ → ℝ)`.
- Show `ThreeAPFree (A₀ : Set ℕ) → Set.IsIsoscelesFree (A : Set ℝ)` (in `ℝ`, `|u - v| = |v - w|` with `u ≠ w` forces `u + w = v + v`).
- Show `distinctDistances A ≤ N` (every pairwise distance `|a - b|` for `a, b ∈ range N` lies in `(range N).image Nat.cast`) and `N ≤ 2 * n * exp(8 * √(log n)) ≤ n * 2 ^ (17 * √(log n))`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos657_Behrend.lean` (exit code 0, zero warnings)
```text
'BridgeErdos657.Erdos657.erdos_657.variants.dim_one_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```
