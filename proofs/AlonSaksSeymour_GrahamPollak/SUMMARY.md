# AlonSaksSeymour_GrahamPollak

- **Target:** `FormalConjectures/Wikipedia/AlonSaksSeymourConjecture.lean#L86-L88` — `AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak` (`@[category research solved, AMS 5]`, 100% unlinked, 0 open PRs).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Proves the Graham–Pollak theorem $\operatorname{bp}(K_n) = n - 1$:
  - Upper bound ($\le n - 1$): explicit star biclique partition $A_i = \{i\}$, $B_i = \{j \in \mathrm{Fin}\,n : i < j\}$ for $i \in \mathrm{Fin}(n - 1)$.
  - Lower bound ($\ge n - 1$): Tverberg's (1982) linear algebra proof — if $k < n - 1$, pick nonzero $x \in \mathbb{R}^n$ with $\sum_u x_u = 0$ and $\sum_{u \in A_i} x_u = 0$ for all $i \in \mathrm{Fin}\,k$; then $0 = (\sum_u x_u)^2 = \sum_u x_u^2 + 2 \sum_i (\sum_{u \in A_i} x_u)(\sum_{v \in B_i} x_v) = \sum_u x_u^2 > 0$, contradiction.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_GrahamPollak.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak`: `[propext, Classical.choice, Quot.sound]`.
