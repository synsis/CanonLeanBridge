# EuclideanRamseyCircle

- **Target:** `FormalConjectures/Paper/EuclideanRamseyCircle.lean#L34-L42` — `EuclideanRamseyCircle.at_most_five_circle_points_ramsey` (`@[category research solved, AMS 5 52]`, 100% unlinked, 0 open PRs; **1/1 COMPLETE FILE CLOSURE**).
- **Upstream:** `openai/math` (`OAI.Combinatorics.EuclideanRamsey.Circle` → `OAI.EuclideanRamsey.CircleConsequence.at_most_five_circle_points_ramsey`, `leanprover/lean4:v4.34.1`, audited 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `megatheorem`).
- **Bridge Summary:** Direct definitional bridge: `OAI.EuclideanRamsey.Space d` is `EuclideanSpace ℝ (Fin d)` and `OAI.EuclideanRamsey.Ramsey` unfolds definitionally to the exact statement of `EuclideanRamseyCircle.at_most_five_circle_points_ramsey`.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4341/bin:$PATH" lake env lean Bridge_EuclideanRamseyCircle.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms EuclideanRamseyCircle.at_most_five_circle_points_ramsey`: `[propext, Classical.choice, Quot.sound]`.
