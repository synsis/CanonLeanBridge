# Green27_PreviousLower_Mathlib

## Target
- **File**: `FormalConjectures/GreensOpenProblems/27.lean`
- **Theorem closed**: `Green27.green_27.variants.previous_lower` (`(fun p ↦ Real.log (p : ℝ)) =O[primesAtTop] m`)
- **Result**: Straus (1976) [St76] logarithmic lower bound `m(p) ≥ log_3(p)` for the smallest subset `A ⊆ ℤ/pℤ` (`|A| ≥ 2`) with no unique sum representation `x + y` (`x, y ∈ A`).
- **Open PR overlap**: Zero (designed to bundle cleanly with `Green27_PreviousUpper_Mathlib` into a single PR on `GreensOpenProblems/27.lean`).

## Proof Overview (100% Pure Mathlib)
1. **Hadamard's determinant inequality**: Proved self-contained via Schur-complement induction on symmetric positive semidefinite matrices `G = B * Bᵀ`, yielding `(det B)^2 ≤ ∏ᵢ (∑ⱼ Bᵢⱼ^2)`.
2. **Minimal counterexample linear system**: Pass to a minimal `M ⊆ ZMod p` (`|M| = k ≥ 2`) with `HasNoUniqueRepresentation M`. Each pair `(i, j)` gives another representation `(r, s)` with `{i, j} ≠ {r, s}`, producing an integer vector `v_{i,j} ∈ ℤ^k` with zero coordinate sum, `∑_t v_{i,j,t}^2 ≤ 8`, and `v_{i,j} · a ≡ 0 (mod p)`.
3. **One-dimensional rational kernel**: Any non-constant `y ∈ ℚ^k` satisfying `v_{i,j} · y = 0` for all `i, j` achieves its maximum on a proper subset `Imax` (`2 ≤ |Imax| < k`) closed under `(i, j) ↦ (r, s)`, contradicting minimality of `M`.
4. **Determinant divisibility & bound**: Dropping column `0` leaves rank `m' = k - 1` over `ℚ`, giving a nonsingular `m' × m'` integer matrix `B` (`det B ≠ 0`) with `B · d ≡ 0 (mod p)` for the nonzero vector `d_j = a_{j+1} - a_0`. Multiplying by `adjugate B` gives `p ∣ det B`, so `p^2 ≤ (det B)^2 ≤ 8^{k-1} ≤ 9^k = (3^k)^2`, hence `Real.log p / Real.log 3 ≤ A.card`.
5. **Filter & `IsBigO`**: For `p ≥ 3`, `Finset.univ : Finset (ZMod p)` witnesses nonemptiness of the set in `m p`, so `Real.log p / Real.log 3 ≤ m p`, giving `Real.log p = O(m p)` along `primesAtTop`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- Command: `lake env lean -j 1 Bridge_Green27_PreviousLower.lean`
- Result: Exit code 0, 0 warnings, 0 `sorry`
- `#print axioms BridgeGreen27Lower.Green27.green_27.variants.previous_lower`: `[propext, Classical.choice, Quot.sound]`
