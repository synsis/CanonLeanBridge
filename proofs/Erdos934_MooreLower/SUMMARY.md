# Erdős Problem 934 (`erdos_934.variants.lower_liminf` + `erdos_934.variants.lower_large_t`)

## Targets (2 Unlinked `research solved` Theorems)
- **File:** `FormalConjectures/ErdosProblems/934.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Open PR status:** 0 conflicting open PRs (open PR `#8261` only touches `erdos_934.variants.h_one`).
- **Theorems (verbatim):**
  1. `Erdos934.erdos_934.variants.lower_liminf` (`#L178-L182`, `@[category research solved, AMS 5]`):
     ```lean
     theorem erdos_934.variants.lower_liminf :
         ∀ t : ℕ, 2 ≤ t → ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
           (1 - ε) * (d : ℝ) ^ t ≤ (h t d : ℝ)
     ```
  2. `Erdos934.erdos_934.variants.lower_large_t` (`#L136-L140`, `@[category research solved, AMS 5]`):
     ```lean
     theorem erdos_934.variants.lower_large_t :
         ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
           ∃ᶠ d : ℕ in atTop, ((629 : ℝ) / 1000) ^ t * (d : ℝ) ^ t ≤ (h t d : ℝ)
     ```

## Upstream Proof
- **Repository:** `google-deepmind/formal-papers-2026` (SHA `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`)
- **Paper:** `arxiv/2608.03965` — Wouter Cames van Batenburg & Samuel Korsky, *Asymptotically attaining the Moore bound* (arXiv:2608.03965v1)
- **Key Upstream Theorems:**
  - `Papers/arxiv_2608_03965/MooreAsymptotics.lean#L936-L939` (`SimpleGraph.eventually_one_sub_mul_pow_le_lineDiamEdgeBound`)
  - `Papers/arxiv_2608_03965/ExtremalBounds.lean#L537-L606` (`card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le`, `isGreatest_maxEdgesDegLineDiam`)
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`.

## Bridge Composition
```
Exact line-graph diameter ↔ far-edges equivalence (for 1 ≤ t):
  ├─ ediam_lineGraph_le_of_not_hasFarEdges  (walk of length L < t in G ──▶ line-graph edist ≤ L + 1 ≤ t)
  │    ──▶ mooreBoundOdd (2 * d) t + 1 witnesses nonemptiness of the sInf set defining Erdos934.h t d
  ├─ not_hasFarEdges_of_ediam_lineGraph_le  (walk of length L ≤ t in L(G) ──▶ vertex edist ≤ L - 1 < t)
  │    ──▶ transferring extremal graph G of maxEdgesDegLineDiam t d to Fin (card V) via G.overFinIso
  └─ lineDiamEdgeBound_le_h : lineDiamEdgeBound t d ≤ Erdos934.h t d
        ├─ + eventually_one_sub_mul_pow_le_lineDiamEdgeBound ──▶ erdos_934.variants.lower_liminf
        └─ + (629/1000)^t ≤ 1/2 (for t ≥ 2) + Eventually.frequently ──▶ erdos_934.variants.lower_large_t
```

## Our Contribution
- Audited and built `google-deepmind/formal-papers-2026/arxiv/2608.03965` cleanly under `leanprover/lean4:v4.36.0`.
- Wrote `Bridge_Erdos934_MooreLower.lean` reproducing `HasFarEdges`, `h`, `erdos_934.variants.lower_liminf`, and `erdos_934.variants.lower_large_t` verbatim from `FormalConjectures/ErdosProblems/934.lean`.
- Proved the bidirectional walk-length correspondence between `G.lineGraph.ediam ≤ t` and `¬ HasFarEdges G t` (both directions required: `¬ HasFarEdges → ediam ≤ t` proves nonemptiness of the `ℕ`-`sInf` set via the Moore edge bound so `le_csInf` applies; `ediam ≤ t → ¬ HasFarEdges` transfers extremal graphs of `lineDiamEdgeBound t d` to `Fin (Fintype.card V)`), establishing `lineDiamEdgeBound t d ≤ h t d`, and deduced both `lower_liminf` and `lower_large_t`.

## Kernel Verification
- Command: `lake env lean Bridge_Erdos934_MooreLower.lean` (exit code 0, zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos934.erdos_934.variants.lower_liminf' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos934.erdos_934.variants.lower_large_t' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
