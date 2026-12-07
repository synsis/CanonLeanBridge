# GyarfasSumner_Path

- **Target:** `FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean#L71-L74` — `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path` (`@[category research solved, AMS 5]`, 100% unlinked, 0 open PRs).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Implements Gyárfás's (1987) classic $\chi$-boundedness induction for $P_n$-free graphs: proves $\chi(G) \le f_n(\omega(G))$ where $f_n(0) = 0$ and $f_n(\omega + 1) = 1 + (n - 1) f_n(\omega)$. For each connected component, roots an induced path at a vertex $v_0$ and iteratively peels neighborhoods $B = N(v_{\text{last}}) \cap S$ (each $(\omega+1)$-clique-free, hence $f_n(\omega)$-colorable by outer IH) and extends the induced path via a boundary vertex $w \in B$ adjacent to each connected component $S'$ of $S \setminus B$, terminating in at most $n - 1$ steps because $G$ is $P_n$-free.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_GyarfasSumner_Path.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path`: `[propext, Classical.choice, Quot.sound]`.
