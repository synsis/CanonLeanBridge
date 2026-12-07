# Dean's Conjecture for $k = 4$ (`Dean–Lesniak–Saito 1993`)

## Target FormalConjectures Statement

- **File**: `FormalConjectures/Arxiv/2605.02731/DeanCycles.lean`
- **Theorem**: `Arxiv.«2605.02731».dean_conjecture.variants.four` (`@[category research solved, AMS 5]`)
- **Open PR Check**: Live `gh pr list -R google-deepmind/formal-conjectures --state open --search "DeanCycles"` returned `[]` (**0 open PRs**).

## Upstream Formalized Proof

- **Repository**: `google-deepmind/formal-papers-2023` (`main`)
- **Paper Directory**: `arxiv/2312.09999` (Ervin Győri, Binlong Li, Nika Salia, Casey Tompkins, Kitti Varga, and Manran Zhu, *On graphs without cycles of length 0 modulo 4*, `arXiv:2312.09999v1`, J. Combin. Theory Ser. B, DOI `10.1016/j.jctb.2025.07.008`)
- **Upstream Theorem**: `Papers.arxiv_2312_09999.card_edgeFinset_le_nat_of_not_hasCycleDivFour` (`Papers/arxiv_2312_09999/Main.lean`)

## Bridge Construction

- **Bridge File**: `Bridge_DeanCycles_Four.lean`
- **Verbatim Compatibility**: Copies `SimpleGraph.cycleLengths` from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` and the exact theorem signature of `Arxiv.«2605.02731».dean_conjecture.variants.four` verbatim from `FormalConjectures/Arxiv/2605.02731/DeanCycles.lean`.
- **Proof Summary**: Since `4 ≤ G.minDegree`, the vertex set `V` is nonempty (`G.minDegree = 0` on empty graphs) and by the handshaking lemma `2 * G.edgeFinset.card = ∑ v, G.degree v ≥ 4 * Fintype.card V`, so `G.edgeFinset.card ≥ 2 * Fintype.card V`. If `G` contained no cycle of length divisible by `4`, then `¬ HasCycleDivFour G`, whence `card_edgeFinset_le_nat_of_not_hasCycleDivFour` yields `G.edgeFinset.card ≤ 19 * (Fintype.card V - 1) / 12`, contradicting `2 * n > 19 * (n - 1) / 12` for all `n ≥ 1`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Command**: Direct kernel check via `/dev/shm/lean_v4360/bin/lean` against built `Papers.arxiv_2312_09999.Main` + Mathlib `v4.36.0` + `PaperLib`.
- **Result**: Exit code `0`, 0 warnings, 0 errors, 0 `sorry`.
- **Axioms**:
  ```
  'Arxiv.«2605.02731».dean_conjecture.variants.four' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
