# Voronovskaja_Bernstein

- **Target:** `FormalConjectures/Paper/VoronovskajaTypeFormula.lean#L439-L446` — `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators` (`@[category research solved, AMS 26 40 47]`, 100% unlinked, 0 conflicting open PRs; completes **2/2** `research solved` theorems = complete file closure of `Paper/VoronovskajaTypeFormula.lean`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Proves the classical Voronovskaja theorem (1932) for Bernstein operators ($\alpha = 1$):
  1. Telescopes `bezierBernstein n 1 f x` to $\sum_{k=0}^n f(k/n) p_{n,k}(x)$.
  2. Proves the falling-factorial moment identity $\sum_{k=0}^n (k)_r p_{n,k}(x) = (n)_r x^r$ by induction on $r$, deriving exact central moments $M_1 = 0$, $M_2 = x(1-x)/n$, and $M_4 \le 1/n^2$.
  3. Applies Mathlib's second-order Lagrange Taylor remainder (`taylor_mean_remainder_lagrange`) on $I = [0, 1]$ and splits $|k/n - x| < \delta$ (using continuity of $f''$ and $M_2$) vs. $|k/n - x| \ge \delta$ (using boundedness of $f''$ on compact $I$ and $M_4$) to conclude $n(B_{n,1} f(x) - f(x)) \to \frac{1}{2} x(1-x) f''(x)$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Voronovskaja_Bernstein.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators`: `[propext, Classical.choice, Quot.sound]`.
