# Erdős Problem 620 (`Erdos620.erdos_620.variants.upper_mubayi_verstraete`)

## Target
- **File:** `FormalConjectures/ErdosProblems/620.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Theorem:** `Erdos620.erdos_620.variants.upper_mubayi_verstraete` (`#L145-L148`, `@[category research solved, AMS 5]`) — **100% unlinked, 0 conflicting open PRs** (open PR `#9329` only touches `erdos_620`).
- **Statement (verbatim):**
  ```lean
  theorem erdos_620.variants.upper_mubayi_verstraete :
      (fun n : ℕ => (f n : ℝ)) ≪ (fun n : ℕ => Real.sqrt n * Real.log n)
  ```

## Upstream Proof
- **Repository:** `google-deepmind/formal-papers-2024`
- **Paper:** `arxiv/2401.02548` — Dhruv Mubayi & Jacques Verstraëte, *On the order of Erdős–Rogers functions* (arXiv:2401.02548v2)
- **Key Upstream Theorem:** `Papers/arxiv_2401_02548/MainTheorem.lean#L849-L858`
  - `Papers.arxiv_2401_02548.erdosRogers_isBigO`: for `s ≥ 3`, `(fun n : ℕ ↦ (erdosRogers s n : ℝ)) =O[atTop] (fun n ↦ Real.sqrt n * Real.log n)`.
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`.

## Bridge Composition
```
For every n : ℕ and every K₄-free graph G : SimpleGraph (Fin n):
  ├─ f n ≤ triangleFreeNumber G  (by Nat.sInf_le)
  ├─ Finset.exists_mem_eq_sup ──▶ X : Finset (Fin n) with G.CliqueFreeOn X 3 and X.card = triangleFreeNumber G
  ├─ induce_cliqueFree_iff ──▶ (G.induce X).CliqueFree 3 ──▶ HasCliqueFreeSubgraph G 3 X.card
  ├─ hasCliqueFreeSubgraph_mono_right ──▶ HasCliqueFreeSubgraph G 3 (f n)
  └─ erdosRogers_le_iff ──▶ f n ≤ erdosRogers 3 n
        + erdosRogers_isBigO (le_refl 3) ──▶ (fun n => (f n : ℝ)) =O[atTop] (fun n => Real.sqrt n * Real.log n)
```

## Our Contribution
- Audited and built `google-deepmind/formal-papers-2024/arxiv/2401.02548` cleanly under `leanprover/lean4:v4.36.0`.
- Wrote `Bridge_Erdos620_Upper.lean` reproducing `triangleFreeNumber`, `f`, the `≪` notation (`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean#L25`), and `erdos_620.variants.upper_mubayi_verstraete` verbatim from `FormalConjectures/ErdosProblems/620.lean`.
- Proved `f_le_erdosRogers : ∀ n, f n ≤ erdosRogers 3 n` via `Finset.exists_mem_eq_sup` + `induce_cliqueFree_iff` + `erdosRogers_le_iff` and composed with `erdosRogers_isBigO (le_refl 3)`.

## Kernel Verification
- Command: `lake env lean Bridge_Erdos620_Upper.lean` (exit code 0, zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos620.erdos_620.variants.upper_mubayi_verstraete' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
