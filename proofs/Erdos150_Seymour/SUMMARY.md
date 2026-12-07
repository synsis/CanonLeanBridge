# Erdos150_Seymour — Pure-Mathlib Lean 4 Proof (`erdos_150.variants.seymour`)

## Target
- File: `FormalConjectures/ErdosProblems/150.lean#L94` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- Theorem: `Erdos150.erdos_150.variants.seymour` (`@[category research solved, AMS 5]`, 100% unlinked `sorry`, ZERO conflicting open PRs):
  ```lean
  theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2)
  ```

## Proof Method (Seymour, Pure Mathlib `v4.36.0`)
- Construct `seymourGraph m` on `Fin (3 * m + 2)` consisting of terminals `vS = 0`, `vT = 1` joined by `m` internally disjoint paths of length `4` (`vS - vA k - vB k - vC k - vT`).
- For each `f : Fin m → Fin 3`, `cutSet m f` selects one internal vertex per path (`3^m` distinct subsets by `cutSet_injective`).
- Disconnection of `G - cutSet m f` is certified by an explicit 2-coloring `side f : Fin (3 * m + 2) → Bool` with `side f vS = true ≠ false = side f vT` that is invariant across every surviving edge.
- Minimality (`∀ S ⊂ cutSet m f, (G.induce Sᶜ).Preconnected`): any proper subset `S` misses some path `k₀`, leaving the full `s–t` path through `k₀` intact, while every surviving vertex reaches `s` or `t`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0`, pure Mathlib (zero external dependencies).
- Command: `lake env lean Bridge_Erdos150_Seymour.lean` → exit code `0`, zero warnings/errors.
- Audit: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
- `#print axioms Erdos150.erdos_150.variants.seymour`: `[propext, Classical.choice, Quot.sound]`.
