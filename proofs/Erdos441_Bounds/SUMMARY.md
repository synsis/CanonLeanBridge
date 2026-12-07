# Erdos441_Bounds

- **Targets (2 theorems, both 100% unlinked `research solved`, 0 conflicting open PRs — live PR `#8490` only modifies `erdos_441`):**
  1. `FormalConjectures/ErdosProblems/441.lean#L97-L99` — `Erdos441.erdos_441.variants.lower_bound` (`∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N`)
  2. `FormalConjectures/ErdosProblems/441.lean#L102-L104` — `Erdos441.erdos_441.variants.erdos_upper_bound` (`∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C`)
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:**
  - `lower_bound` ($C = 3$): verifies `erdosConstruction N` satisfies pairwise $\operatorname{lcm}(a, b) \le N$ and contains the disjoint union $[1, k] \sqcup \{2j : k/2 < j \le k\}$ where $k = \lfloor \sqrt{N/2} \rfloor$, giving $|A| \ge \frac{3}{2} k \ge \sqrt{\frac{9}{8} N} - 3$.
  - `erdos_upper_bound` ($C = 1$): Erdős's (1951) proof — splits any admissible $A$ at $m = \lfloor\sqrt{N}\rfloor$. At most $m \le \sqrt{N}$ elements are $\le m$. Ordering the remaining $r$ elements $a_1 < \dots < a_r$, $a_{i+1} - a_i \ge \gcd(a_i, a_{i+1}) = a_i a_{i+1} / \operatorname{lcm}(a_i, a_{i+1}) \ge a_i a_{i+1} / N$ gives $\frac{1}{a_i} - \frac{1}{a_{i+1}} \ge \frac{1}{N}$; telescoping yields $\frac{r - 1}{N} < \frac{1}{a_1} < \frac{1}{\sqrt{N}}$, hence $r \le \sqrt{N} + 1$ and $|A| \le 2\sqrt{N} + 1 = \sqrt{4N} + 1$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Erdos441_Bounds.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms Erdos441.erdos_441.variants.lower_bound`: `[propext, Classical.choice, Quot.sound]`.
  - `#print axioms Erdos441.erdos_441.variants.erdos_upper_bound`: `[propext, Classical.choice, Quot.sound]`.
