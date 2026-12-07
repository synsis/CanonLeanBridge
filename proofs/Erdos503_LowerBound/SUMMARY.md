# Erdos503_LowerBound

- **Target:** `FormalConjectures/ErdosProblems/503.lean#L94-L97` — `Erdos503.erdos_503.variants.lower_bound` (`@[category research solved, AMS 51]`, unlinked, 0 open PRs; completes 4/4 of all `research solved` theorems in `ErdosProblems/503.lean`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Implements Alweiss's lower bound $\binom{n+1}{2}$ for isosceles sets in $\mathbb{R}^n$: maps all $\binom{n+1}{2}$ two-element subsets $U \subseteq \mathrm{Fin}(n+1)$ to $v(U)_k = \mathbf{1}_{k \in U} - \frac{2}{n+1}$ inside the $n$-dimensional hyperplane $\ker(\sum_k x_k) \simeq_{\ell^2} \mathbb{R}^n$ (handling $n=0$ with $\{0\}$). Every distinct pair has distance $\sqrt{2}$ or $2$, so by pigeonhole every triple is isosceles.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Erdos503_LowerBound.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms Erdos503.erdos_503.variants.lower_bound`: `[propext, Classical.choice, Quot.sound]`.
