# Erdos554_LowerBound

- **Target:** `FormalConjectures/ErdosProblems/554.lean#L85-L88` — `Erdos554.erdos_554.variants.lower_bound` (`∀ n ≥ 1, ∀ k ≥ 1, n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1))`, `@[category research solved, AMS 5]`, 100% unlinked; live PR `#8439` only touches a `test` theorem for `C_5`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:**
  1. Proves multicolour clique Ramsey's theorem from scratch (`multicolour_clique_ramsey`) by strong induction on $\sum_i r_i$, establishing nonemptiness of the Ramsey set for `cycleGraph (2 * n + 1)`.
  2. Proves the Bondy–Erdős (1973) / Erdős–Graham (1975) doubling construction by induction on $k \ge 1$: for $k = 1$, $2n < 2n + 1$ forbids $C_{2n+1}$; for $k \to k + 1$, doubling a $C_{2n+1}$-free $k$-coloring of $K_{n 2^k}$ and coloring all cross-edges in the new color `Fin.last k` makes the new color bipartite (hence odd-cycle-free) while keeping all old colors disconnected across the two halves (hence $C_{2n+1}$-free since $C_{2n+1}$ is connected).
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Erdos554_LowerBound.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms Erdos554.erdos_554.variants.lower_bound`: `[propext, Classical.choice, Quot.sound]`.
