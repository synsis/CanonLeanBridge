# Green's Open Problem 51 — Upper Bound (`green_51.upper`)

## Target
- **File**: `FormalConjectures/GreensOpenProblems/51.lean`
- **Theorem**: `Green51.green_51.upper` (unlinked `research solved`, 0 open PRs; `#9365`/`PALOMAR-2026-11-27-000030` only covers `green_51.one_half`)
- **Statement**:
  ```lean
  theorem green_51.upper :
      ∃ α > 0, α ≤ 1 ∧ ∀ᶠ (n : ℕ) in atTop, (guaranteedMaxCosetDim n α : ℝ) < (n : ℝ) - sqrt n
  ```
- **Reference**: Ben Green, *Restriction and Kakeya phenomena* (2003 course notes, [Gr13]).

## Proof Summary (100% Pure Mathlib)
1. **Coset Hamming-weight bound** (`exists_mem_coset_card_nonzero_ge` / `maxCosetDim_le_of_hammingNorm_le`): By induction on `d = Module.finrank (ZMod 2) W`, every `d`-dimensional affine subspace `v₀ + W ⊆ 𝔽₂ n` contains a vector of Hamming weight at least `d` (pick `u ∈ W` with `u i₀ = 1`, shift `v₀` so `(v₀ + u₁) i₀ = 1`, and recurse on `W ∩ ker(proj i₀)`).
2. **Hamming-ball sumset bound**: Take `A = {x : 𝔽₂ n | hammingNorm x ≤ ⌊n/2⌋ - ⌊√n⌋}` for `n ≥ 400`. Every `z ∈ A + A` satisfies `hammingNorm z ≤ 2(⌊n/2⌋ - ⌊√n⌋) < n - √n`, hence `maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) ≤ 2r < n - √n`.
3. **Positive constant density** (`α = Real.exp (-40) / 3`): Using the discrete variance identity `∑_{k=0}^n C(n, k) (2k - n)^2 = n 2^n` (via coordinate-flip involution on `𝔽₂ n`), Chebyshev's inequality yields `C(n, ⌊n/2⌋) ≥ 2^n / (3 ⌊√n⌋)`. Elementary binomial ratio bounds yield `C(n, m - j) ≥ exp(-40) C(n, m)` for all `j ≤ 2 ⌊√n⌋`, giving `A.dens ≥ exp(-40) / 3`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (100% pure Mathlib, zero external dependencies)
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Green51_Upper.lean`
- Result: Exit code `0`, `0` warnings, `0` `sorry`, `0` custom axioms.
- `#print axioms BridgeGreen51.Green51.green_51.upper`:
  `[propext, Classical.choice, Quot.sound]`
