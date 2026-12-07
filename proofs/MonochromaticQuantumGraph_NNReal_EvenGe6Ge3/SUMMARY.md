# Proof Summary: `MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3` (Bogdanov's Theorem over `ℝ≥0`)

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` (verified ZERO open PRs touching `eqSystem_no_solution_nnreal_even_ge6_ge3`; PR `#8930` only proves `eqSystem4_no_solution_nnreal_ge4`)
- **Unlinked `research solved` theorem closed**:
  - `MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3` (`@[category research solved, AMS 5 14 81]`, UNLINKED): for every even `N ≥ 6` and `D ≥ 3`, there is no solution `W : WeightsN N D ℝ≥0` to `EqSystemN N D W`.

## Proof Architecture (Pure Mathlib `v4.36.0`)
1. **Nonnegative Matching Bridge**: Since weights lie in `ℝ≥0`, `pmSumN N D W (fun _ => c) = 1 ≠ 0` extracts a fixed-point-free involution `M_c` on `Fin N` with strictly positive edge weights along color `c`, while conversely any fixed-point-free involution `M` and non-constant coloring `ι` whose edges all come monochromatically from `{M₀, M₁, M₂}` forces `pmSumN N D W ι ≠ 0`, contradicting `EqSystemN N D W` (**Forbidden Principle**).
2. **Hamiltonian Cycle Conjugation (`exists_cycle_equiv`)**: By the Forbidden Principle, `M₀ ∪ M₁` has no proper nonempty closed subset, hence forms a single alternating Hamiltonian cycle of length `N`; we construct an explicit bijection `e : Fin N ≃ Fin N` conjugating `(M₀, M₁)` to the canonical alternating matchings `(stdM₀, stdM₁)`.
3. **Crossing-Chord Construction (`exists_mixed_of_std_cycle`)**: Pull `M₂` back to a fixed-point-free involution `σ` on the `N`-cycle:
   - *Case 1 (opposite-parity chord)*: If some chord `{u, σ u}` joins opposite parities, deleting `{u, σ u}` splits the cycle into two even-length arcs, each closed under one of `stdM₀, stdM₁`; since `N ≥ 6 > 2`, coloring `{u, σ u}` with color `2` and the arcs with `0`/`1` gives a non-constant mixed matching.
   - *Case 2 (all chords same-parity)*: Choose `u` minimizing clockwise chord length `distCW u (σ u) ≥ 2` and set `w = finNext u`, `z = σ w`. By minimality of `distCW u (σ u)` and parity, `z` lies strictly outside the arc `(u, σ u)`, so `u, w, σ u, z` appear in strict cyclic order. Deleting `{u, w, σ u, z}` leaves three even-length arcs closed under `stdM₀`/`stdM₁`; since `N ≥ 6 > 4`, coloring `{u, σ u}, {w, z}` with color `2` and the remaining arcs with `0`/`1` yields a non-constant mixed matching, contradiction.

## Verification Result
- **Lean version**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (0 warnings, 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`)
- **Exact `#print axioms` output**:
```text
'MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
