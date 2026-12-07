# SmallCohenMacaulay_BigCM

- **Target**: `FormalConjectures/Wikipedia/SmallCohenMacaulayModules.lean :: SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay` (`@[category research solved, AMS 13]`, also in `FormalConjectures/Subsets/FC100SolvedSet2.lean`)
- **Open PR status**: Verified 0 open PRs on `google-deepmind/formal-conjectures` (`SmallCohenMacaulay`, `BigCohenMacaulay`).
- **Upstream source**: `google-deepmind/formal-papers` (`PaperLib`, rev `v4.36.0`), `PaperLib.RingTheory.BigCohenMacaulay.Andre` (`IsLocalRing.exists_isBalancedBigCohenMacaulay`).
- **Proof method**: Unconditional Lean 4 formalization of Hochster's (equal characteristic $0$ and $p$) and André's (mixed characteristic $(0, p)$ via perfectoid algebras, Cohen normalization, and Bartijn–Strooker balancing) Balanced Big Cohen–Macaulay Existence Theorem; bridged directly to the verbatim `FormalConjecturesForMathlib` `IsSystemOfParameters` and `IsBalancedBigCohenMacaulay` structures.
- **Verification**:
  - Toolchain: `leanprover/lean4:v4.36.0`
  - Exit code: `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `megatheorem`, 0 `native_decide`
  - `#print axioms SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay`: `[propext, Classical.choice, Quot.sound]`
