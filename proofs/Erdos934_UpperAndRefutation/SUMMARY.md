# Erdos934_UpperAndRefutation

## Target
- **File:** `FormalConjectures/ErdosProblems/934.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Live open PRs:** 0 conflicting open PRs on these theorems (open PR `#8261` only links `h_one`; open PR `#9459` only links `lower_liminf` and `lower_large_t`; `kmp_h_three_four` is already linked).
- **Theorems proved (2 × 100% unlinked `@[category research solved]`):**
  1. `Erdos934.erdos_934.variants.upper` (`#L128-L130`) — Cambie–Cames van Batenburg–de Joannis de Verclos–Kang [CCJK22, Theorem 6]: `∀ t d : ℕ, 1 ≤ t → 2 * h t d ≤ 3 * d ^ t + 2`
  2. `Erdos934.erdos_934.variants.ccjk_conjecture_false` (`#L159-L161`) — Kumar–Mohar–Pragada [KMP26, Conjecture 1.9 & Lemma 3.1]: `¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2`

## Proof Architecture (Pure Mathlib `v4.36.0`, ~1400 lines)
- **Definitions:** Verbatim copies of `Erdos934.HasFarEdges` and `Erdos934.h` from `FormalConjectures/ErdosProblems/934.lean`.
- **Part 1 (`SimpleGraph` distance & edge-counting helpers):** `edist_eq_one_iff_adj`, `edist_eq_succ_exists_adj`, weighted double counting `sum_edges_within` (yielding both `2 * |E(S)| = ∑ d_S` and the vertex-weighted fractional bound), and bipartite counting `card_edges_between`.
- **Part 2 (`erdos_934.variants.upper` — CCJK22 Theorem 6 without extremal surgery):**
  - Picks a maximum-degree vertex `v` of degree `j ≤ d`, handles `j = 0, 1` and `t = 1` directly, and for `j ≥ 2, t ≥ 2` builds BFS layers `bfsLayer G v m` and recursive shortest-path weights `layerWeight G v m x`.
  - Proves `card_reach_le_layerWeight` (`#{u ∈ N(v) : edist u x ≤ m - 1} ≤ w(m, x)`) and the horizontal-edge-aware recurrence `layerWeight_sum_step` (`W(m+1) + 2 H(m) ≤ (j - 1) W(m)`), eliminating the need for extremal graph modification.
  - On layer `t`, splits into `A_star = {a : w(t, a) ≥ j}` (bounded by degree `≤ j ≤ w(t, a)`) and `A_prime = {a : w(t, a) < j}` (no edges to layer `t+1`; every edge `{a₁, a₂}` inside `A_prime` satisfies `w(t, a₁) + w(t, a₂) ≥ j`), applies `ccjk_claim_two` (`((3/2)x - m)/(j - m) + ((3/2)y - n)/(j - n) ≥ 1`) with `sum_edges_within` to prove `2 * |E_top| ≤ 3 * W(t)`, and closes `2 * |E(G)| ≤ 3 * j^t ≤ 3 * d^t` via `ccjk_geom_bound`.
- **Part 3 (`erdos_934.variants.ccjk_conjecture_false` — Odd Graph `KG(7, 3)`):**
  - Constructs `oddGraph73` on `{s : Finset (Fin 7) // s.card = 3}` (35 vertices, 4-regular, 70 edges) and proves `¬ HasFarEdges oddGraph73 3` via the inclusion-exclusion contradiction: any pair at distance `≥ 3` must intersect in card `1`, forcing `|(u ∪ v) ∩ (w ∪ x)| = 4 < 6 + 6 - 7 = 5`.
  - Uses `two_mul_edges_le_three_mul_pow` to establish nonemptiness of the `sInf` set defining `h 3 4`, transports `oddGraph73` to `Fin 35` via `SimpleGraph.Iso` preserving degree/edges/`edist`, deduces `71 ≤ h 3 4`, and refutes `h 3 4 + 4^2 ≤ 4^3 + 4 + 2`.

## Verification
- Toolchain: `leanprover/lean4:v4.36.0` (pure Mathlib `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`)
- Command: `lake env lean Bridge_Erdos934.lean` -> `EXIT=0`, 0 warnings, 0 errors (~9s)
- Axioms (`#print axioms`):
  - `Erdos934.erdos_934.variants.upper`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos934.erdos_934.variants.ccjk_conjecture_false`: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero local paths in `lakefile.toml`/`lake-manifest.json`.
