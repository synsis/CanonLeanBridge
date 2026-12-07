# Erdos35_Plunnecke

- **Target**: `FormalConjectures/ErdosProblems/35.lean :: Erdos35.erdos_35.variants.plunnecke` (`@[category research solved, AMS 11]`)
- **Open PR status**: Verified 0 open PRs on `google-deepmind/formal-conjectures` (`"ErdosProblems/35" in:title`, `Erdos35`, `plunnecke`, `schnirelmann`).
- **Upstream source**: Pure Mathlib (`leanprover-community/mathlib4`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), self-contained truncated Petridis minimal-doubling proof of Plünnecke's 1970 theorem (`d_S(A + B) ≥ d_S(A)^{1 - 1/k}`).
- **Proof method**: Strong induction on $N$ via minimizing $L = \#((X + B_N) \cap (0, N]) / \#X$ over nonempty $X \subseteq A \cap (0, N]$, proving the truncated Petridis bound $\#((X + k \cdot B_N) \cap (0, N]) \le L^k \#X$, and splitting at $M = \min(X) - 1 < N$ when $L < \alpha^{-1/k}$.
- **Verification**:
  - Toolchain: `leanprover/lean4:v4.36.0`
  - Exit code: `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`
  - `#print axioms Erdos35.erdos_35.variants.plunnecke`: `[propext, Classical.choice, Quot.sound]`
