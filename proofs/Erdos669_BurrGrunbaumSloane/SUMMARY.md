# Erdős Problem 669 — Burr–Grünbaum–Sloane Orchard Problem Bounds ($f_3$ & $F_3$)

## Target FormalConjectures Statements

- **File**: `FormalConjectures/ErdosProblems/669.lean`
- **Theorems** (2 zero-PR `@[category research solved, AMS 52]` variants):
  1. `Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly`: $(f_3(n) - n^2 / 6) = O(n)$
  2. `Erdos669.erdos_669.variants.burr_grunbaum_sloane_atLeast`: $(F_3(n) - n^2 / 6) = O(n)$
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "ErdosProblems/669"` returned only `#8828` (`upper_bound` and `limit_le`) and `#7678` (`k_two`). **0 open PRs** on `burr_grunbaum_sloane_exactly` and `burr_grunbaum_sloane_atLeast`.

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2022` (`main`)
- **Paper Directory**: `arxiv/2204.06101` (Adrian Dumitrescu, *The Dirac–Goodman–Pollack Conjecture*, `arXiv:2204.06101`)
- **Upstream Theorem**: `Papers.arxiv_2204_06101.deltoidArrangement_theorem` (`Papers/arxiv_2204_06101/DeltoidConstruction.lean`, Theorem 10)

## Bridge Construction

- **Bridge File**: `Bridge_Erdos669_BurrGrunbaumSloane.lean`
- **Verbatim Compatibility**: Copies `EuclideanGeometry.IsLine`, `EuclideanGeometry.linesWithPointsFor`, `Erdos669.linesWithAtLeastPointsFor`, `Erdos669.lineCountsAtLeast`, `Erdos669.lineCountsExactly`, `Erdos669.maxLinesAtLeast`, `Erdos669.maxLinesExactly`, and both theorem signatures verbatim from `FormalConjectures/ErdosProblems/669.lean`.
- **Proof Summary**:
  - Polar duality about an explicit avoiding point converts `deltoidArrangement n` (even $n \ge 4$) into an $n$-point set `dualFinset n` with at most 3 points per line and at least $1 + \lfloor n(n-3)/6\rfloor$ three-point lines.
  - For odd $n \ge 5$, inserting one explicit generic point avoiding all lines determined by `dualFinset (n - 1)` preserves every three-point line, yielding $1 + \lfloor (n-1)(n-4)/6\rfloor \le f_3(n) \le F_3(n)$.
  - Pair double-counting over `offDiag` gives $6 \cdot |\mathcal{L}_{\ge 3}(S)| \le n(n-1)$ for every $n$-point set $S$, so $F_3(n) \le \lfloor n(n-1)/6\rfloor$.
  - Together, $|f_3(n) - n^2/6| \le n$ and $|F_3(n) - n^2/6| \le n$ for all $n \ge 5$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2204_06101.DeltoidConstruction` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos669.erdos_669.variants.burr_grunbaum_sloane_atLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
