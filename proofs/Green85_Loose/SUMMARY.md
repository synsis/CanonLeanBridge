# Green85_Loose

- **Target:** `FormalConjectures/GreensOpenProblems/85.lean#L60-L71` — `Green85.green_85_loose` (`@[category research solved, AMS 28 52]`, 100% unlinked; live PR `#9338` only touches `green_85`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Proves `green_85_loose` with explicit constant $c = 1/32$ for all $\alpha \in (0, 1/4)$. By Fubini and Cauchy–Schwarz, $\iint_{[0,1]^2} g(x_1, x_2)\,dx_1\,dx_2 = \int_0^1 f(y)^2\,dy \ge \alpha^2$, where $g(x_1, x_2) = \mu(\{y \in [0,1] : (x_1, y), (x_2, y) \in A\})$. Removing the diagonal strip $|x_1 - x_2| \le \alpha^2/4$ (integral $\le \alpha^2/2$) leaves $\iint_E g \ge \alpha^2/2$, whereas $\iint_E |x_1 - x_2|^{-1} \le 2\log(4/\alpha^2) < 6\log(1/\alpha)$. Thus some $(x_1, x_2) \in E$ satisfies $|x_1 - x_2| g(x_1, x_2) > \frac{\alpha^2}{16 \log(1/\alpha)}$, and the vertical fiber contains $y_1, y_2$ with $|y_1 - y_2| \ge g(x_1, x_2)/2$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Green85_Loose.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms Green85.green_85_loose`: `[propext, Classical.choice, Quot.sound]`.
