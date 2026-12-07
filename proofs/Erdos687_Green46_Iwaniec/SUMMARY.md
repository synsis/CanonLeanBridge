# Erdos687_Green46_Iwaniec — Lean 4 Bridge Proof (`OAI.NumberTheory.Jacobsthal` → `Erdos687.iwaniec` & `Green46.upper`)

## Targets (2 unlinked `research solved` theorems across 2 files, ZERO conflicting open PRs)
1. **`FormalConjectures/ErdosProblems/687.lean#L198-L200`** (`Erdos687.erdos_687.variants.iwaniec`, `@[category research solved, AMS 11]`):
   ```lean
   theorem erdos_687.variants.iwaniec :
       (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ) ^ 2)
   ```
   *(Live open PRs `#9283` and `#7442` do NOT touch `erdos_687.variants.iwaniec`.)*
2. **`FormalConjectures/GreensOpenProblems/46.lean#L97-L99`** (`Green46.green_46.variants.upper`, `@[category research solved, AMS 11]`):
   ```lean
   theorem green_46.variants.upper :
       maxY ≪ bestUpper
   ```
   *(Live open PR `#9283` does NOT touch `green_46.variants.upper`.)*

## Upstream Source
- Dataset: `openai-math/lean` (`leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)
- Module: `OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound`
- Theorem: `OAI.Erdos970.Erdos970Final.erdos_970_quadratic : OAI.Erdos970.NumberTheoryLean.Targets.JacobsthalQuadratic`
- Transitive upstream dependencies built and verified (all 9,767 Lake build jobs passed with zero errors, using the official pinned revisions + Lean 4.34.1 compatibility patches from `openai-math/lean/lakefile.lean` & `patches/`):
  - `AbsorptionCutoff` @ `41c45c6d72e979419e46224bb7b4be5cee31f2b5` (+ `AbsorptionCutoff-lean4341.patch`)
  - `PrimeNumberTheoremAnd` @ `c39a751132c88b6e8080b74c74023fd95b3d8be0` (+ `PrimeNumberTheoremAnd-lean4341.patch`)
  - `StrongPNT` @ `2f5835c322314f55f1026ec2f139d704b7c45c69` (+ `StrongPNT-lean4341.patch`)

## Bridge Method
For any `x ≥ 2`, let `P = (Finset.range (x + 1)).filter Nat.Prime` and `n = ∏ p ∈ P, p`. Then `0 < n` and `n.primeFactors.card ≤ P.card ≤ x` (since `P ⊆ Icc 2 x`). From `erdos_970_quadratic` at `k = x`, obtain `m` with `IsJacobsthalBound x m` and `(m : ℝ) ≤ C * x^2`. For any `y` satisfying `Green46.IsCoveredByResidues x y` (with residues `a`), `Nat.chineseRemainderOfFinset` gives `z : ℕ` with `z ≡ a p [MOD p]` for all `p ∈ P`. Applying `IsJacobsthalBound x m` to `n` and `(1 : ℤ) - z` produces `i < m` such that `(1 - z + i).natAbs.Coprime n`, so `1 + i` lies in none of the classes `a p (mod p)` (`p ∈ P`), forcing `y < m`. Thus `Y x ≤ m` and `(Y x : ℝ) ≤ C * x^2` for all `x ≥ 2`, yielding both `Erdos687.erdos_687.variants.iwaniec` and `Green46.green_46.variants.upper`.

## Verification
- Full upstream build: `lake build OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound` → `Build completed successfully (9767 jobs).`
- Bridge check: `lake env lean Bridge_Erdos687_Green46_Iwaniec.lean` → exit code `0`, zero warnings/errors.
- Audit: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
- `#print axioms`:
  - `Erdos687.erdos_687.variants.iwaniec`: `[propext, Classical.choice, Quot.sound]`
  - `Green46.green_46.variants.upper`: `[propext, Classical.choice, Quot.sound]`
