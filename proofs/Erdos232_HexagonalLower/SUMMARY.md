# Erdos232_HexagonalLower

- **Target:** `FormalConjectures/ErdosProblems/232.lean#L105-L107` — `Erdos232.erdos_232.variants.hexagonal_lower_bound` (`Real.pi / (8 * Real.sqrt 3) ≤ m₁`, `@[category research solved, AMS 28 52]`, 100% unlinked, 0 open PRs).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Constructs the open union $A = \bigcup_{k \in \mathbb{Z}^2} B(T(k), 1/2)$ over the spacing-2 hexagonal lattice $T(m, n) = (2m + n, \sqrt{3} n)$. Every nonzero lattice vector satisfies $\|T(a, b)\|^2 = (2a + b)^2 + 3b^2 \ge 4$, so $A$ avoids distance $1$ (points in the same ball have distance $< 1$; points in distinct balls have distance $> 2 - 1/2 - 1/2 = 1$). The fundamental parallelograms $P_k = T(k + [0,1)^2)$ have area $|\det T| = 2\sqrt{3}$ and diameter $< 4$, so those with $B(T(k), 1/2) \subseteq B(0, R)$ cover $B(0, R - 5)$, yielding $\operatorname{ballDensity}\,A\,R \ge \frac{\pi}{8\sqrt{3}} ((R - 5)/R)^2 \to \frac{\pi}{8\sqrt{3}}$ and hence $\frac{\pi}{8\sqrt{3}} \le \operatorname{upperDensity}\,A \le m_1$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Erdos232_HexagonalLower.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms Erdos232.erdos_232.variants.hexagonal_lower_bound`: `[propext, Classical.choice, Quot.sound]`.
