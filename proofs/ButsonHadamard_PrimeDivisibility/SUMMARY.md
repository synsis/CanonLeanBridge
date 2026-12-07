# ButsonHadamard_PrimeDivisibility

- **Target:** `FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean#L104-L108` — `ButsonHadamardMatrix.butson_prime_divisibility` (`@[category research solved, AMS 5 15]`, 100% unlinked, 0 open PRs; completes 2/2 `research solved` theorems in `ButsonHadamardMatrix.lean`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** From orthogonality of rows $0$ and $1$ of $M M^* = n I_n$ ($n \ge 2$), $\sum_{j : \mathrm{Fin}\,n} M_{0,j}\overline{M_{1,j}} = 0$, where each term equals $\zeta^{a_j}$ for $\zeta = \exp(2\pi i / p)$. Thus $P(X) = \sum_{r : \mathrm{Fin}\,p} c_r X^r \in \mathbb{Q}[X]$ vanishes at $\zeta$, so $\Phi_p(X) = \mathrm{minpoly}\,\mathbb{Q}\,\zeta = \sum_{r=0}^{p-1} X^r$ divides $P(X)$. Since $\deg P \le p - 1 = \deg \Phi_p$, $P = q \cdot \Phi_p$ for a constant $q \in \mathbb{Q}$, forcing $c_r = c_0$ for all $r$ and hence $n = \sum_r c_r = p \cdot c_0$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_ButsonPrimeDiv.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms ButsonHadamardMatrix.butson_prime_divisibility`: `[propext, Classical.choice, Quot.sound]`.
