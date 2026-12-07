# Summary: `PaperLib.SimpleGraph.keusch_one_two_three` Discharge

- **Status**: Verified under Lean `v4.36.0` (standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **PR**: https://github.com/google-deepmind/formal-papers/pull/18 (`synsis/formal-papers:discharge-keusch-one-two-three` -> `google-deepmind/formal-papers:main`)
- **Verification commands passed**:
  - `lake build PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar` (exit 0, 0 warnings)
  - `lake exe module-system` (all 11 modules opt into module system)
  - `lake exe axioms` (989 declarations in `KeuschOneTwoThree.*` with 0 megatheorems; 1133 declarations across all 11 modules with only the untouched `zhu_one_five_choosable` megatheorem remaining)
  - `lake exe runLinter --no-build` (all 11 modules passed)
  - `lake exe kernel-check --forbid-new-axioms --baseline EdgeWeightingPillar ...` (declaration-lock & kernel audit passed against `upstream/main`)
  - `scripts/check_annotations.py --require-authorities` (0 errors)
