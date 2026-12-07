# Bridge Summary: `Erdos210.erdos_210.variants.csima_sawyer` (**The Csima–Sawyer $6n/13$ Ordinary Lines Theorem**) via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/ErdosProblems/210.lean` (verified ZERO open PRs touching `csima_sawyer`; PRs `#9284` and `#9309` only touch `variants.seven`, `parts.i`, `lower_bound`, and `parts.ii`)
- **Definitions reproduced verbatim**:
  - `ℝ²` (`EuclideanSpace ℝ (Fin 2)`)
  - `EuclideanGeometry.ordinaryLines` (from `FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean`)
  - `Erdos210.f`
- **Unlinked `research solved` theorem closed**:
  - `Erdos210.erdos_210.variants.csima_sawyer` (`@[category research solved, AMS 5 51]`, UNLINKED!) — **The Csima–Sawyer Theorem (1993)**: `∀ n : ℕ, 8 ≤ n → 6 * n ≤ 13 * f n`.

## Upstream Formalization (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CsimaSawyer` (`PaperLib.LineArrangement.six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le`)
- `PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Crossing` (`Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine`)
- Upstream audit: **0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`**.

## Bridge Architecture
```text
PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CsimaSawyer
  (six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le:
   6 * |𝒜| ≤ 13 * t_2(𝒜) for finite non-pencil crossing pseudoline arrangements with |𝒜| ≥ 8)
        │
        ▼  [Projective duality bridge:
            1. embedPt : ℝ² ↪ ℙ ℝ (Fin 3 → ℝ), p ↦ [p 0, p 1, 1]
            2. 𝒜 := Projectivization.orthogonalLine '' (embedPt '' s) is a crossing
               pseudoline arrangement of size |s| ≥ 8; noncollinearity of s ⇒ ¬ IsPencil 𝒜
            3. Each multiplicity-2 vertex q = [w] ∈ verticesOfMultiplicity 𝒜 2 determines a
               unique ordinary affine line line[ℝ, p₁, p₂] ∈ ordinaryLines s; injectivity
               follows from Projectivization.existsUnique_mem_orthogonalLine_inter, giving
               t_2(𝒜) ≤ (ordinaryLines s).card
            4. Take sInf over noncollinear configurations of size n ≥ 8]
Erdos210.erdos_210.variants.csima_sawyer : ∀ n : ℕ, 8 ≤ n → 6 * n ≤ 13 * f n
```

## Verification Result
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos210_CsimaSawyer.lean
```
- **Exit code**: `0` (zero warnings)
- **Exact `#print axioms` output**:
```text
'Erdos210.erdos_210.variants.csima_sawyer' depends on axioms: [propext, Classical.choice, Quot.sound]
```
