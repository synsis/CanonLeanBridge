# Open_Erdos488_Disproof

- **Target**: `FormalConjectures/ErdosProblems/488.lean` :: `Erdos488.erdos_488` (disproved as `Erdos488.not_erdos_488`)
- **NOVELTY_STATUS**: `UNRECORDED_SOLVED`
  - Erdős Problem #488 is still tagged `@[category research open, question, AMS 5 11]` in `google-deepmind/formal-conjectures` with **0 open PRs**.
  - Prior disproof: Declan Gessel (2026) disproved Erdős #488 using 251-smooth numbers in a dyadic block (giving ratio ≥ 2.378).
  - Our contribution: an **independent, purely analytical, zero-`native_decide`, pure-Mathlib Lean 4 (`v4.36.0`) disproof** requiring zero large numerical enumeration.
- **Verification**:
  - Lean version: `leanprover/lean4:v4.36.0`
  - Pure Mathlib imports only (no `PaperLib`, no `FormalConjecturesUtil`, no `sorry`, no `native_decide`)
  - `lake env lean Bridge_Erdos488.lean`: exit code `0`, **0 errors, 0 warnings**
  - `#print axioms Erdos488.not_erdos_488`: strictly `[propext, Classical.choice, Quot.sound]`
- **Proof Architecture**:
  - Fix $M = 9$, $y = 16^M$, $P = \prod_{p \le y} p$, $S_y = \{s \ge 1 : \forall p \text{ prime}, p \mid s \to p \le y\}$.
  - Elementary telescoping Euler-product bound: $\frac{\phi(P)}{P} > \frac{1}{4 \cdot 4^M}$ (purely algebraic, no Mertens' theorem).
  - For each $j \ge 1$, set $A_j = S_y \cap [16^j, y \cdot 16^j]$ and $n_j = y \cdot 16^j$, so $B_j \cap [1, n_j] = A_j$.
  - Letting $m \to \infty$ under `erdos_488` and summing with weights $8^j$ via Tonelli in `ℝ≥0∞` yields $\frac{\phi(P)}{16 P} \Sigma \le 4 \cdot 8^{-M} \Sigma$ with $0 < \Sigma < \infty$.
  - Canceling $\Sigma$ gives $2^{-20} < \frac{\phi(P)}{P} \le 2^{-21}$, contradiction.
