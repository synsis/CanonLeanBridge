# WOWII_GraphConjecture6 — Certified Proof of `WrittenOnTheWallII.GraphConjecture6.conjecture6`

- **Target file**: `FormalConjectures/WrittenOnTheWallII/GraphConjecture6.lean` (`origin/main`)
- **Theorem**: `WrittenOnTheWallII.GraphConjecture6.conjecture6` (`@[category research solved, AMS 5]`)
- **Statement**:
  ```lean
  theorem conjecture6 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :
      1 + (Fintype.card α : ℝ) - matchingNumber G - α(G) ≤ Ls G
  ```
- **Method**: Pure Mathlib `v4.36.0` proof constructing a rooted bipartite dominating tree `T` on `D` with bipartition `(I, D \ I)` (`I` independent, every `u ∈ D \ I` paired with a child `child u ∈ I`) via two greedy growth rules. When `|D| = 1`, the star gives `Ls G ≥ n - 1` with `matchingNumber G ≥ 1, α(G) ≥ 1`. When `|D| ≥ 2`, a maximum-depth vertex `z ∈ D` lies in `I` and is a leaf of `T`: either `z` has no private neighbor outside `D` (so extending `T` by attaching `V \ D` to `D \ {z}` yields `≥ n - |D| + 1` leaves while `m + α ≥ |D|`), or `z` has a private neighbor `x ∉ D` (and strong induction on depth along the ancestor chain of `z` augments the canonical matching inside `D` to size `|D \ I| + 1` while `Ls G ≥ n - |D|`).
- **Verification**: Lean `v4.36.0` + Mathlib `v4.36.0`, exit code `0`, 0 warnings, 0 errors (4.6s).
- **Axioms**: `[propext, Classical.choice, Quot.sound]`.
