# Gyárfás–Sumner Conjecture for Trees of Radius Two (`Kierstead–Penrice 1994`)

## Target FormalConjectures Statement

- **File**: `FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean`
- **Theorem**: `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two` (`@[category research solved, AMS 5]`)
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "GyarfasSumner"` returned only `#9474` (`variants.path`, Gyárfás 1987). **0 open PRs** on `variants.radius_two`.

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2022` (`main`)
- **Paper Directory**: `arxiv/2202.05557` (Alex Scott and Paul Seymour, *Polynomial bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite graph*, `arXiv:2202.05557v1`, J. Combin. Theory Ser. B **164** (2024), 483–501)
- **Upstream Theorem**: `Papers.arxiv_2202_05557.kierstead` (`Papers/arxiv_2202_05557/Main.lean`)

## Bridge Construction

- **Bridge File**: `Bridge_GyarfasSumner_RadiusTwo.lean`
- **Verbatim Compatibility**: Copies `GyarfasSumnerConjecture.IsChiBoundedBy` and the exact signature of `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two` verbatim from `FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean`.
- **Proof Summary**: Since `T` is a tree (`hT.1.preconnected`), every vertex `w` is reachable from the center `c`, so `T.edist c w ≠ ⊤` and `T.edist c w = (T.dist c w : ℕ∞) ≤ 2`, giving `T.eccent c ≤ 2` and hence `T.radius ≤ 2`. Applying `Papers.arxiv_2202_05557.kierstead hT hrad_le` directly produces the χ-bounding function `f : ℕ → ℕ`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2202_05557.Main` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
