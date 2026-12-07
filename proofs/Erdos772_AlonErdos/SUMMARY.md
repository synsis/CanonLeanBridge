# Erdos772_AlonErdos — Alon–Erdős $H_k(n) \gg_k n^{2/3}$ Sidon Subset Bound

## Target
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/772.lean`
- **Theorem**: `Erdos772.erdos_772.variants.alon_erdos` (`@[category research solved, AMS 5 11]`)
- **Open PR check**: Verified **0 open PRs** on `google-deepmind/formal-conjectures` (`--search "erdos_772"`, `--search "ErdosProblems/772"`, and checked all 1,673 open PRs via GraphQL).
- **Statement**: For every $k \ge 1$, there exists $c > 0$ such that eventually $c \cdot n^{2/3} \le H_k(n)$, where $H_k(n)$ is the largest $r$ such that every $A \subseteq \mathbb{N}$ of size $n$ with $\|1_A * 1_A\|_\infty \le k$ contains a Sidon subset of size at least $r$.

## Upstream Formalization
- **Repository**: `google-deepmind/formal-papers-2021` (`arxiv/2103.13066`)
- **Paper**: Oliver Roche-Newton and Audie Warren, *Additive and multiplicative Sidon sets* (`arXiv:2103.13066v1`)
- **Key imported theorem**: `Papers.arxiv_2103_13066.maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy`
  (for every nonempty finite $A \subseteq \mathbb{R}$, $\frac{3}{8} |A|^{4/3} / E_+(A)^{1/3} \le s_+(A)$).

## Bridge Proof Summary
In `Bridge_Erdos772_AlonErdos.lean`:
1. Given $A \subseteq \mathbb{N}$ with $|A| = n \ge 1$ and $\forall m,\, (1_A * 1_A)(m) \le k$, count additive quadruples in $A \times A \times A \times A$ fiberwise over $(a,b) \in A \times A$ to establish $E_+(A) \le k n^2$.
2. Cast $A$ injectively into $\mathbb{R}$ and invoke `maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy` to obtain a Sidon subset $S \subseteq A$ with $|S| \ge \frac{3}{8 k^{1/3}} n^{2/3}$.
3. Set $c = \frac{3}{8 k^{1/3}} > 0$ and take $r = \lceil c n^{2/3} \rceil \le n$ for all $n \ge 1$, concluding $c n^{2/3} \le r \le H_k(n)$.

## Verification
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: `LEAN_PATH=... lean Bridge_Erdos772_AlonErdos.lean` → exit code `0`, **0 warnings**, **0 errors**, **0 `sorry`**.
- **Axioms (`#print axioms Erdos772.erdos_772.variants.alon_erdos`)**:
  `[propext, Classical.choice, Quot.sound]`
