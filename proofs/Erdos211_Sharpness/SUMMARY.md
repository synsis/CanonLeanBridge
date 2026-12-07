# Erdos211_Sharpness — Burr–Grünbaum–Sloane / Füredi–Palásti Orchard Sharpness Construction

## Target
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/211.lean`
- **Theorem**: `Erdos211.erdos_211.variants.sharpness` (`@[category research solved, AMS 5 52]`)
- **Open PR check**: Verified **0 open PRs** on `google-deepmind/formal-conjectures` (`--search "erdos_211"`, and checked all 1,673 open PRs via GraphQL).
- **Statement**: There exists a sequence $s : \mathbb{N} \to \mathrm{Finset}\ \mathbb{R}^2$ with $|s(i)| \to \infty$, at most $3$ points of $s(i)$ on any line, and the ratio of $3$-point lines to $|s(i)|^2$ tending to $1/6$.

## Upstream Formalization
- **Repository**: `google-deepmind/formal-papers-2022` (`arxiv/2204.06101`)
- **Paper**: Adrian Dumitrescu, *The Dirac–Goodman–Pollack Conjecture* (`arXiv:2204.06101`, *Discrete & Computational Geometry* 2023)
- **Key imported theorem**: `Papers.arxiv_2204_06101.deltoidArrangement_theorem` (Theorem 10, Rigby 1980 / Füredi–Palásti 1984 / Dumitrescu 2023) — for every even $n \ge 4$, the $n$-line deltoid arrangement has every intersection point of multiplicity $\le 3$ and exactly $1 + \lfloor n(n-3)/6\rfloor$ triple points.

## Bridge Proof Summary
In `Bridge_Erdos211_Sharpness.lean`:
1. Construct an explicit point `avoidingPoint n` avoiding all $n$ lines of `deltoidArrangement n`.
2. Dualize each line $x \sin(\theta_i/2) + y \cos(\theta_i/2) = \sin(3\theta_i/2)$ via polar duality about `avoidingPoint n` to obtain `dualFinset n : Finset ℝ²` of cardinality $n$.
3. Prove every line in $\mathbb{R}^2$ meets `dualFinset n` in at most $3$ points (lines through the origin meet it in $\le 1$ point because the angles $\theta_i/2 \in [0,\pi)$ are strictly increasing; lines not through the origin dualize to points of multiplicity $\le 3$ in `deltoidArrangement n`).
4. Map the $1 + \lfloor n(n-3)/6\rfloor$ triple points injectively into $3$-point lines in `determinedLines (dualFinset n)`, combine with the pair-counting upper bound $6 t_3(s) \le |s|(|s|-1)$, and squeeze the ratio for $n = 2(i+2)$ to $1/6$.

## Verification
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: `LEAN_PATH=... lean Bridge_Erdos211_Sharpness.lean` → exit code `0`, **0 warnings**, **0 errors**, **0 `sorry`**.
- **Axioms (`#print axioms Erdos211.erdos_211.variants.sharpness`)**:
  `[propext, Classical.choice, Quot.sound]`
