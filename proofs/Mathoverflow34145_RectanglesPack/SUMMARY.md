# MathOverflow 34145 — Packing $1/(n+1) \times 1/(n+2)$ Rectangles into Squares

## Target FormalConjectures Statements

- **File**: `FormalConjectures/Mathoverflow/34145.lean`
- **Theorems** (2 zero-PR `@[category research solved, AMS 51]` theorems):
  1. `Mathoverflow34145.rectangles_pack_square_133_div_132`: packing all $1/(n+1) \times 1/(n+2)$ rectangles into $[0, 133/132]^2$
  2. `Mathoverflow34145.rectangles_pack_square_501_div_500`: packing all $1/(n+1) \times 1/(n+2)$ rectangles into $[0, 501/500]^2$
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "rectangles_pack_square"` returned `[]`, and `--search "34145"` returned only `#6134` (Erdős Problem 106). **0 open PRs**.

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2022` (`main`)
- **Paper Directory**: `arxiv/2211.10356` (Mingliang Zhu and Antal Joós, *Packing $1.35 \cdot 10^{11}$ rectangles into a unit square*, `arXiv:2211.10356v1`)
- **Upstream Theorem**: `Papers.arxiv_2211_10356.pack_all_1000_unconditional` (`Papers/arxiv_2211_10356/AreaEstimate.lean`), which unconditionally packs all Meir–Moser rectangles into $[0, 1 + 1/1000]^2$.

## Bridge Construction

- **Bridge File**: `Bridge_Mathoverflow34145.lean`
- **Verbatim Compatibility**: Copies `Rectangle`, `rigidMotion`, `scale`, `unitSquare`, `Rectangle.toSet`, `Configuration`, `Configuration.IsPacking`, and both theorem signatures verbatim from `FormalConjectures/Mathoverflow/34145.lean`.
- **Proof Summary**: Converts the unconditional rotatable axis-parallel packing of `meirMoserWidth (n+1) = 1/(n+1)` by `meirMoserHeight (n+1) = 1/(n+2)` inside $[0, 1 + 1/1000]^2$ into a `Configuration` using `rotation = 0` for unrotated rectangles and `rotation = π / 2` with shifted origin `(x + h, y)` for $90^\circ$-rotated rectangles. Proves each rectangle maps onto the exact closed box `[x, x + w'] × [y, y + h'] ⊆ [0, S]^2` (for any $S \ge 1 + 1/1000$, in particular $S = 501/500$ and $S = 133/132$) with pairwise disjoint open interiors `(x, x + w') × (y, y + h')`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2211_10356.AreaEstimate` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'Mathoverflow34145.rectangles_pack_square_133_div_132' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Mathoverflow34145.rectangles_pack_square_501_div_500' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
