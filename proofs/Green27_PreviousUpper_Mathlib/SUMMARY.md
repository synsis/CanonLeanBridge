# Green's Open Problem 27 — `O(√p)` Upper Bound (`green_27.variants.previous_upper`)

## Target
- **File**: `FormalConjectures/GreensOpenProblems/27.lean`
- **Theorem**: `Green27.green_27.variants.previous_upper` (unlinked `research solved`, 0 open PRs)
- **Statement**:
  ```lean
  theorem green_27.variants.previous_upper :
    m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ))
  ```
- **Reference**: Benjamin Bedert, *On unique sums in Abelian groups*, Combinatorica 44 (2024) [Be23].

## Proof Summary (100% Pure Mathlib)
For every prime `p ≥ 11`, let `h = (p - 1) / 2` and `k = Nat.sqrt h + 1`:
1. Construct `S₁ ⊆ [0, h]` of size `≤ 4k` as the union of `{0..k-1}`, `{jk | jk ≤ h}`, `{h - i}`, and `{h - jk | jk ≤ h}`; every `n ≤ 2h` lies in `S₁ + S₁`, so its image `B₁ ⊆ ZMod p` satisfies `B₁ + B₁ = ZMod p`.
2. Let `B₂ = B₁ + (h + 1) ⊆ ZMod p`. Then `|B₂| ≤ 4k`, `B₂ + B₂ = ZMod p`, `B₁ ∩ B₂ ⊆ {0}`, and `-1 ∈ B₂`.
3. Put `A = B₁ ∪ B₂`. Then `2 ≤ |A| ≤ 8k ≤ 16 √p`, and `HasNoUniqueRepresentation A` holds (`0 = 0 + 0 = 1 + (-1)`, while every `z ≠ 0` has representations in `B₁ + B₁` and `B₂ + B₂` which are disjoint since `B₁ ∩ B₂ ⊆ {0}`).

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (100% pure Mathlib, zero external dependencies)
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Green27_PreviousUpper.lean`
- Result: Exit code `0`, `0` warnings, `0` `sorry`, `0` custom axioms.
- `#print axioms BridgeGreen27.Green27.green_27.variants.previous_upper`:
  `[propext, Classical.choice, Quot.sound]`
