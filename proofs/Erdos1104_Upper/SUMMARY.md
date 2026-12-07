# Erdos1104_Upper — Davies–Illingworth Upper Bound on Chromatic Number of Triangle-Free Graphs

## Target
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1104.lean`
- **Theorem**: `Erdos1104.erdos_1104.variants.upper` (`@[category research solved, AMS 5]`)
- **Open PR check**: Verified **0 open PRs** on `google-deepmind/formal-conjectures` (`--search "1104"`, `--search "ErdosProblems/1104"`, `--search "triangleFreeMaxChromatic"`).
- **Statement**:
  $$\forall \varepsilon > 0,\ \forall^\infty n \in \mathbb{N},\quad f(n) \le (2 + \varepsilon)\sqrt{\frac{n}{\log n}},$$
  where $f(n) = \mathrm{triangleFreeMaxChromatic}(n)$ is the maximum chromatic number of a triangle-free graph on $n$ vertices.

## Upstream Formalization
- **Repository**: `google-deepmind/formal-papers-2021` (`arxiv/2111.06214`)
- **Paper**: Anders Martinsson, *A simplified proof of the Johansson-Molloy Theorem using the Rosenfeld counting method* (`arXiv:2111.06214`)
- **Key imported theorem**: `Papers.arxiv_2111_06214.johansson_molloy_colorable`
  (any finite triangle-free graph $G$ with $\Delta(G) \le \Delta$ and $\Delta \ge \Delta_0(\delta)$ is $\lceil(1 + \delta)\Delta / \log \Delta\rceil$-colorable).

## Bridge Proof Summary
In `Bridge_Erdos1104_Upper.lean`:
1. Given $\varepsilon > 0$, set $\delta = \varepsilon / 8$ and choose $N_0$ large enough that for all $x \ge N_0$, $\log x \ge \max(4, 1/\delta + 2)$, $\lfloor\sqrt{x \log x}\rfloor \ge \max(\sqrt{x}, \Delta_0(\delta))$, and $\delta \sqrt{x / \log x} \ge 1$.
2. By strong induction on $n$, prove that every triangle-free graph $G$ on `Fin n` is $k$-colorable for some $k \le \mathbf{1}_{n < N_0} N_0 + \mathbf{1}_{n \ge N_0}\bigl((2 + 4\delta)\sqrt{n / \log n} + N_0\bigr)$:
   - If $\Delta(G) \le \Delta := \lfloor\sqrt{n \log n}\rfloor$, apply `johansson_molloy_colorable` directly; since $\log \Delta \ge \frac12 \log n$, $\lceil(1 + \delta)\Delta / \log \Delta\rceil \le (2 + 2\delta)\sqrt{n / \log n} + 1 \le (2 + 4\delta)\sqrt{n / \log n} + N_0$.
   - Otherwise pick a vertex $v$ with $\deg(v) > \Delta$; since $G$ is triangle-free, $N(v)$ is an independent set of size $d \ge \sqrt{n \log n}$. Color $N(v)$ with one fresh color and apply the induction hypothesis to $G - N(v)$ on $m = n - d < n$ vertices. When $m \ge N_0$, the Mean Value Theorem on $g(t) = \sqrt{t / \log t}$ over $[m, n]$ yields $(2 + 4\delta)(g(n) - g(m)) \ge (1 + 2\delta)(1 - 1/\log c) \cdot d / \sqrt{c \log c} \ge 1$.
3. Take `sSup` over all triangle-free graphs on `Fin n` and absorb the additive constant $N_0 \le (\varepsilon/2)\sqrt{n/\log n}$ for $n \ge N_1$.

## Verification
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: `LEAN_PATH=... lean Bridge_Erdos1104_Upper.lean` → exit code `0`, **0 warnings**, **0 errors**, **0 `sorry`**.
- **Axioms (`#print axioms Erdos1104.erdos_1104.variants.upper`)**:
  `[propext, Classical.choice, Quot.sound]`
