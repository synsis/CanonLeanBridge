# Sumner_Sharp

- **Target:** `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean#L97-L103` — `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp` (`@[category research solved, AMS 5]`, 100% unlinked, 0 open PRs).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** For every $n \ge 2$, constructs the out-star $D$ on $\mathrm{Fin}\,n$ (an orientation of the star tree $K_{1, n-1}$ whose center has out-degree $n - 1$) and the regular cyclic tournament $G$ on $\mathrm{Fin}(2n - 3)$ with arcs $u \to v \iff 1 \le (v + (2n-3) - u) \bmod (2n-3) \le n - 2$ (where every vertex has out-degree $n - 2$). Any injective digraph homomorphism $D \to G$ would embed $n - 1$ distinct out-neighbors of $0$ into the $(n - 2)$-element out-neighborhood of $f(0)$, contradiction.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Sumner_Sharp.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`: `[propext, Classical.choice, Quot.sound]`.
