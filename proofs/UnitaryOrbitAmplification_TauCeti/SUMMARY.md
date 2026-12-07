# Bridge Summary: `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two` & `variants.selfAdjoint` via `TauCeti`

## Discovery Provenance (`CanonEngine` Blind Query)
- Surfaced blindly by `CanonEngine` on `FormalConjectures/Paper/UnitaryOrbitAmplification.lean` (zero `PaperLib`/`TauCeti` imports during query extraction) as the **#2 highest-scoring unlinked `research solved` match** (`score = 429.3`, Rank #1 clean hit in `TauCeti`, `TauCeti.Analysis.Matrix.EuclideanLin` / `Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM`).

## Target Statements (`FormalConjectures`)
- **File**: `FormalConjectures/Paper/UnitaryOrbitAmplification.lean` (live-verified ZERO open PRs prove `order_two` or `selfAdjoint`; open PRs `#8995–#9225` only add separate statement variants)
- **Definitions & API reproduced verbatim**:
  - `UnitaryOrbitAmplification.orbitDist`, `orbitDist_le`, `amplify`, `amplify_injective`, `norm_amplify`, `orbitDist_amplify_le`
- **Unlinked `research solved` theorems closed (2 theorems)**:
  1. `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two` (`@[category research solved, AMS 15 47]`, UNLINKED) — **Marcoux & Zhang, *J. Funct. Anal.* 280 (2021), Theorem 5.3**: for every $k > 0$ and any two normal $2 \times 2$ complex matrices $A, B$, `orbitDist (amplify k A) (amplify k B) = orbitDist A B`.
  2. `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.selfAdjoint` (`@[category research solved, AMS 15 47]`, UNLINKED) — **Marcoux, Sarkowicz & Zhang, *arXiv:2508.13834* (2025), Corollary 3.5**: for every $n > 0, k > 0$ and any two self-adjoint $n \times n$ complex matrices $A, B$, `orbitDist (amplify k A) (amplify k B) = orbitDist A B`.

## Upstream Formalization (`TauCeti`, Lean `v4.36.0`)
- `TauCeti.Analysis.Matrix.EuclideanLin`:
  - `Matrix.inner_toEuclideanLin_toEuclideanLin`
  - `Matrix.re_inner_toEuclideanLin_diagonal_apply_self`
  - `Matrix.UnitaryGroup.toLinearIsometryEquiv` & `Matrix.UnitaryGroup.toLinearIsometryEquiv_apply`
  - `Matrix.toEuclideanCLM_apply_apply`
- Upstream audit: **0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`**.

## Bridge Architecture
```text
1. order_two (2×2 normal matrices):
   - Unitary diagonalization of 2×2 normal matrices A, B via eigenspace + orthogonal partner v₁.
   - For any unitary W on Fin 2 × Fin k, applying W.toLinearIsometryEquiv to standard basis vectors
     e_{(i, 0)} gives the 4 spectral-distance bounds min ‖a_i - b_0‖ ‖a_i - b_1‖ ≤ r (and dual).
   - Pure case analysis shows either the identity or swap matching has cost ≤ r  ⇒  orbitDist A B ≤ r.

2. selfAdjoint (n×n Hermitian matrices, all n > 0, k > 0):
   - Spectral theorem + Tuple.sort reduces A, B to monotone real diagonals α, β : Fin n → ℝ.
   - Weyl's eigenvalue inequality for amplified diagonals D_α vs Wᴴ D_β W: subspaces
     S₁ = span{e_{(j,r)} | i ≤ j} (dim (n - i)k) and S₂ = W⁻¹(span{e_{(j,r)} | j ≤ i}) (dim (i+1)k)
     have dim S₁ + dim S₂ = (n + 1)k > nk, yielding nonzero x ∈ S₁ ∩ S₂.
   - TauCeti.Analysis.Matrix.EuclideanLin quadratic-form identities give
     (α_i - β_i)‖x‖² ≤ Re⟪x, (D_α - Wᴴ D_β W) x⟫ ≤ ‖D_α - Wᴴ D_β W‖ · ‖x‖².
   - Symmetry gives |α_i - β_i| ≤ ‖D_α - Wᴴ D_β W‖  ⇒  orbitDist A B ≤ orbitDist (amplify k A) (amplify k B).
```

## Verification Result
Command:
```bash
LEAN_PATH="/dev/shm/fp_v4360_packages/PaperLib/.lake/build/lib/lean:/dev/shm/fp_v4360_packages/TauCeti/.lake/build/lib/lean:..." \
  /dev/shm/lean_v4360/bin/lean -j 1 Bridge_UnitaryOrbitAmplification_TauCeti.lean
```
- **Exit code**: `0` (zero warnings, zero errors, ~16s)
- **Exact `#print axioms` output**:
```text
'UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnitaryOrbitAmplification.unitary_orbit_amplification.variants.selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```
