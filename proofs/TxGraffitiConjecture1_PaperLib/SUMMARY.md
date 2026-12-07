# Bridge Summary: `Arxiv.«2507.17780».tx_graffiti_conjecture_1` (TxGraffiti Conjecture 1 — Gupta 2026) via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Arxiv/2507.17780/1.lean` (verified ZERO open PRs touching `tx_graffiti_conjecture_1` or `1.lean`; PRs `#7252`/`#7660` touch `2.lean`, `#7661`/`#8632` touch `3.lean`, `#8557` only touches `ForMathlib/AnnihilationNumber`)
- **Unlinked `research solved` theorem closed**:
  - `Arxiv.«2507.17780».tx_graffiti_conjecture_1` (`@[category research solved, AMS 5]`, UNLINKED) — **TxGraffiti Conjecture 1** (proved in arXiv:2606.29553): for every finite connected graph `G` with `2 ≤ G.maxDegree`, `(G.annihilationNumber + residue G : ℝ) / G.maxDegree ≤ G.indepNum`.

## Upstream Hypergraph Hits (`PaperLib`, Lean `v4.36.0`, 0 `sorry`/custom `axiom`/`@[megatheorem]`/`native_decide`)
- `PaperLib.Combinatorics.SimpleGraph.Residue :: PaperLib.SimpleGraph.residue_le_indepNum` (Favaron–Mahéo–Saclé: `G.residue ≤ G.indepNum`)
- `PaperLib.Combinatorics.SimpleGraph.Annihilation :: SimpleGraph.caroWeiSum_le_indepNum` (Caro–Wei: `G.caroWeiSum ≤ G.indepNum`)
- `PaperLib.Combinatorics.SimpleGraph.Annihilation :: SimpleGraph.Connected.annihilationNum_eq_indepNum_of_maxDegree_le_two` (`G.maxDegree ≤ 2 ⇒ G.annihilationNum = G.indepNum`)

## Proof Architecture
1. **Exact Definition Bridges**:
   - Prove `fcResidue_eq_paperLib_residue` (`residue G = SimpleGraph.residue G`) by strong induction on list length matching `residueAux` against `SimpleGraph.hhResidueList`.
   - Prove `annihilationNumber_eq_annihilationNum` (`G.annihilationNumber = G.annihilationNum`) by matching submultisets of `degreeMultiset G` to subfinsets of `Finset.univ`.
2. **Reduction via `PaperLib` bounds**: Using `residue G ≤ G.indepNum`, it suffices to prove `G.annihilationNum ≤ (Δ - 1) * G.indepNum`:
   - **`Δ = 2`**: Immediate from `Connected.annihilationNum_eq_indepNum_of_maxDegree_le_two`.
   - **`Δ = 3`**: Partition a realizing set `S` (`|S| = a`, `∑_{v∈S} d(v) ≤ m`) and `V` by degrees `{1, 2, 3}` (`s₁, s₂, s₃` and `n₁, n₂, n₃`). Taking the single nonnegative linear combination `4(s₁ ≤ n₁) + 2(s₂ ≤ n₂) + (2s₁ + 4s₂ + 6s₃ ≤ n₁ + 2n₂ + 3n₃)` gives `6a ≤ 5n₁ + 4n₂ + 3n₃ ≤ 6n₁ + 4n₂ + 3n₃ = 12 W`, hence `a ≤ 2 W ≤ 2 α`.
   - **`Δ ≥ 4`**: Combine Cauchy–Schwarz `n² ≤ (2m + n) W`, the complement bound `m ≤ (n - a) Δ`, and the exact sum-of-squares identity `(4Δa - (2Δ + 1)n)² + (4Δ² - 12Δ - 1)n² = 8Δ((Δ - 1)n² - a(2(n - a)Δ + n)) ≥ 0` to obtain `a ≤ (Δ - 1) W ≤ (Δ - 1) α`.

## Verification Result
- **Lean version**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (0 warnings, 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`)
- **Exact `#print axioms` output**:
```text
'Arxiv.«2507.17780».tx_graffiti_conjecture_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```
