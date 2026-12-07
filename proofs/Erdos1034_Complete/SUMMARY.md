# Erdos1034_Complete — Verified Pure-Mathlib Lean 4 Proofs (4/4 Complete File Closure!)

- **Target file:** `FormalConjectures/ErdosProblems/1034.lean` (`SHA e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Targets closed (ALL 3 unlinked `@[category research solved]` `sorry` theorems in `1034.lean`, live-verified 0 open PRs; together with already-linked `erdos_1034`, this completes 4/4 of the file!):**
  1. `Erdos1034.erdos_1034.variants.lower_bound` (`#L72-L77`): Edwards (1977) / Khadžiivanov–Nikiforov (1979) book-of-size-$n/6$ lower bound $(1/6 - \varepsilon)n$.
  2. `Erdos1034.erdos_1034.variants.upper_bound` (`#L86-L91`): Ma–Tang (2025, Theorem 2.1) upper bound $(2 - \sqrt{5/2} + \varepsilon)n$.
  3. `Erdos1034.erdos_1034.variants.k4_free` (`#L101-L106`): Ma–Tang $K_4$-free upper bound $(2\sqrt{3} - 3 + \varepsilon)n$.
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Mathlib, zero external deps).
- **Proof file:** [Bridge_Erdos1034.lean](file:///project_c20250506/251105017/yl/agentic_rl/lean_harvest/staged_proofs/Erdos1034_Complete/Bridge_Erdos1034.lean)

## Proof Summary
1. **`erdos_1034.variants.lower_bound` (`edwards_book_gt_sixth`):**
   - Double-count directed edges inside $N(x)$ and $N(x)^c$ summed over all $x \in \text{Fin } n$:
     $$\sum_x \big(d_2(N(x)) + d_2(N(x)^c)\big) + 2 \sum_v d(v)^2 = n \cdot d_2(G) + 2 |K(G)|.$$
   - By Cauchy–Schwarz $n \sum_v d(v)^2 \ge d_2(G)^2$ and $2 d_2(G) = 4 e(G) > n^2$, we get $\sum_x (d_2(N(x)) + d_2(N(x)^c)) < 2 |K(G)|$, so some $x$ satisfies $n(d_2(A) + d_2(B)) < 2 |K(G)|$ for $A = N(x), B = A^c$.
   - Every ordered triangle $(u, v, w) \in K(G)$ has at least one monochromatic directed edge in $(A, B)$, so $|K(G)| \le 3 |K_1| = 3 \sum_{(u,v) \in D(A) \cup D(B)} |N(u) \cap N(v)|$.
   - If every edge had $6 |N(u) \cap N(v)| \le n$, then $2 |K(G)| \le 6 |K_1| \le n(d_2(A) + d_2(B)) < 2 |K(G)|$, contradiction.
   - Hence some edge $uv$ satisfies $6 |N(u) \cap N(v)| > n$; picking $w \in N(u) \cap N(v)$ gives triangle $T = \{u, v, w\}$ and $Y = N(u) \cap N(v)$ with `JoinedToTwo G T Y` and $|Y| > n/6 \ge (1/6 - \varepsilon)n$.
2. **`erdos_1034.variants.upper_bound`:** Ma–Tang partition `Fin n = B ∪ S` + disjoint cliques of size $s$ in $B$.
3. **`erdos_1034.variants.k4_free`:** Deterministic symmetric regular circulant butterfly blow-up ($K_4$-free).

## Kernel Verification
- Command: `lake env lean Bridge_Erdos1034.lean` -> **EXIT=0**, 0 warnings, 0 errors.
- Audit: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
- `#print axioms`:
  - `Erdos1034.erdos_1034.variants.lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos1034.erdos_1034.variants.upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos1034.erdos_1034.variants.k4_free`: `[propext, Classical.choice, Quot.sound]`
