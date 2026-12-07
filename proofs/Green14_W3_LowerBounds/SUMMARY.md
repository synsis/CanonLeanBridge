# Bridge Summary: `Green14_W3_LowerBounds`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/GreensOpenProblems/14.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs across all 18 targets via `gh pr list -R google-deepmind/formal-conjectures --state open` querying `"GreensOpenProblems/14"`, `"Green14"`, `"AKS14"`, `"W_3_21"`..`"W_3_39"`, `"mixedMonoAPGuaranteeSet"`, and `"van der Waerden"`. (Existing open PRs on file `14.lean` touch only `W_3_6`, `W_3_7`, `W_3_20_lower`, `W_3_21_eq`, and `green_14_variant_2r2`.)
- **Theorems closed** (18 unlinked `@[category research solved]` theorems):
  1. `Green14.W_3_21_lower : W 3 21 ≥ 416`
  2. `Green14.W_3_22_lower : W 3 22 ≥ 464`
  3. `Green14.W_3_23_lower : W 3 23 ≥ 516`
  4. `Green14.W_3_24_lower : W 3 24 ≥ 593`
  5. `Green14.W_3_25_lower : W 3 25 ≥ 656`
  6. `Green14.W_3_26_lower : W 3 26 ≥ 727`
  7. `Green14.W_3_27_lower : W 3 27 ≥ 770`
  8. `Green14.W_3_28_lower : W 3 28 ≥ 827`
  9. `Green14.W_3_29_lower : W 3 29 ≥ 868`
  10. `Green14.W_3_30_lower : W 3 30 ≥ 903`
  11. `Green14.W_3_31_lower : W 3 31 > 930`
  12. `Green14.W_3_32_lower : W 3 32 > 1006`
  13. `Green14.W_3_34_lower : W 3 34 > 1143`
  14. `Green14.W_3_35_lower : W 3 35 > 1204`
  15. `Green14.W_3_36_lower : W 3 36 > 1257`
  16. `Green14.W_3_37_lower : W 3 37 > 1338`
  17. `Green14.W_3_38_lower : W 3 38 > 1378`
  18. `Green14.W_3_39_lower : W 3 39 > 1418`
- **Verbatim definitions reproduced**: `Set.IsAPOfLengthWith`, `Set.IsAPOfLength` (from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), `Green14.mixedMonoAPGuaranteeSet`, `Green14.W` (from `FormalConjectures/GreensOpenProblems/14.lean`).

## Proof Architecture (Self-Contained Pure Mathlib v4.36.0; standard Lean axioms only)
1. **Van der Waerden's theorem (`vdw`, `mixedMonoAPGuaranteeSet_nonempty`)**: Self-contained Graham–Rothschild / Lukomskaya color-focused fan double induction proving that `mixedMonoAPGuaranteeSet k r` is nonempty for all `1 ≤ k, 1 ≤ r`, required for `le_csInf`.
2. **Bitmask AP-free kernel checker (`checkRed3Tree`, `apMask`, `checkBlueR`, `checkCert`, `W_lower_of_cert`)**:
   - Encodes each good 2-coloring of `{1, ..., L}` from Ahmed–Kullmann–Snevily [AKS14, Appendix A] (`arXiv:1102.5433`) as a single natural number bitmask `B` with complement `R = ((1 <<< L) - 1) ^^^ (B &&& ((1 <<< L) - 1))`.
   - Verifies no red 3-AP using a structurally recursive binary-tree checker (`checkRed3Tree`, depth 11) evaluating `R &&& (R >>> d) &&& (R >>> (2 * d)) == 0` for all `1 ≤ d ≤ (L - 1) / 2`.
   - Verifies no blue `r`-AP using `apMask B d (r - 1) B == 0` with early-exit on zero for all `1 ≤ d ≤ (L - 1) / (r - 1)`.
   - Every certificate is checked purely by kernel reduction (`rfl`) with zero non-standard axioms.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`)
- **File**: `Bridge_Green14_W3_LowerBounds.lean`
- **SHA256**: `61049df65b3ffb91ae8ff9b4c03cee43f3bb30d705502d765acb4353e5002c95`
- **Packaging**: Canonical remote `git` `lakefile.toml` (`name = "Green14_W3_LowerBounds"`, `[[lean_lib]] name = "Bridge_Green14_W3_LowerBounds"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), zero local paths.
- **Result**: **exit code 0, zero warnings**, verified in ~16s.
- **Axioms**: All 18 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
