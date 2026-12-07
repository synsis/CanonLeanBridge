# Bridge Summary: `Erdos1184` (`upper`, Pure Mathlib)

## Targets
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1184.lean`
- **Theorem closed (1)**:
  1. `Erdos1184.erdos_1184.variants.upper` (**Erdős [Er76e, Theorem 3] upper bound on consecutive integers with large greatest prime factor**):
     ```lean
     theorem erdos_1184.variants.upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)
         (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :
         (f n k : ℝ) < k * (α - 1) + k / Real.log k
     ```
- **Open PR overlap**: **ZERO** (PR `#8677` only adds a new `erdos_1184.variants.alpha_lt_two` theorem; verified via `gh pr diff 8677` that it does not touch `erdos_1184.variants.upper`).

## Dependencies
- **Pure Mathlib** (`leanprover/lean4:v4.36.0`, zero `PaperLib` / `TauCeti` imports).
- Verbatim definitions copied from `FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean` (`Nat.maxPrimeFac`) and `FormalConjectures/ErdosProblems/1184.lean` (`Erdos1184.f`).

## Proof Architecture
- Let $S = \{i \in \{1, \dots, k\} \mid P(n + i) > k\}$, so $f(n, k) = |S|$.
- For each $i \in S$, $p_i = P(n + i)$ is a prime $> k$ dividing $n + i$.
- Hence $\prod_{i \in S} p_i$ divides $\prod_{i=1}^k (n + i) = k! \binom{n+k}{k}$ and is coprime to $k!$, so $\prod_{i \in S} p_i \mid \binom{n+k}{k}$, yielding $k^{|S|} \le \binom{n+k}{k}$.
- Multiplying by $k!$ gives $k! \cdot k^{|S|} \le \prod_{i=1}^k (n + i) \le (n + k)^k \le k^{\alpha k}$.
- By the Taylor series bound $1 + k^k / k! \le e^k$ (for $k \ge 2$), $k^k < k! \cdot e^k$, whence
  $$k^{|S| + k} < (k! \cdot k^{|S|}) e^k \le k^{\alpha k} e^k.$$
- Taking logarithms and dividing by $\log k > 0$ gives $|S| < k(\alpha - 1) + k / \log k$.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos1184.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos1184.erdos_1184.variants.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
