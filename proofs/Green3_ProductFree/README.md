# Green3 (`Green3.green_3`) — Product-Free Subsets of $(0, 1)$

## Target
- **File:** `FormalConjectures/GreensOpenProblems/3.lean` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Theorem:** `Green3.green_3` (`#L40-L45`, `@[category research solved, question, AMS 11]`) — **100% unlinked, 0 conflicting open PRs, 1/1 complete file closure**!
- **Statement (verbatim):**
  ```lean
  theorem green_3 :
      ∀ A : Set ℝ,
        IsOpen A → A ⊆ Icc 0 1 → volume A > 1/3 →
          ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z
  ```

## Upstream Proof
- **Repository:** `google-deepmind/formal-papers-2026` (SHA `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`)
- **Paper:** `arxiv/2607.06073` — Leonardo Franchi, W. T. Gowers, Fredy Yip, *Product-free subsets of $(0,1)$* (arXiv:2607.06073v1)
- **Key Upstream Theorem:** `Papers/arxiv_2607_06073/TripleSumBound.lean#L1101-L1112`
  - `Papers.arxiv_2607_06073.volume_lt_one_third_of_isOpen_isMulFree`: every open product-free subset `A ⊆ Ioo (0 : ℝ) 1` has `volume A < 1 / 3`.
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`.

## Bridge Composition
```
hAo : IsOpen A,  hA : A ⊆ Icc 0 1
  └─ interior_maximal + interior_Icc ──▶  hA_Ioo : A ⊆ Ioo (0 : ℝ) 1
by_contra hno : ¬ ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z
  └─▶ hAmf : Set.IsMulFree A
        └─ Papers.arxiv_2607_06073.volume_lt_one_third_of_isOpen_isMulFree hAo hA_Ioo hAmf
              ──▶ volume A < 1 / 3  (contradicts volume A > 1 / 3)
```

## Our Contribution
- Audited `google-deepmind/formal-papers-2026/arxiv/2607.06073` (11 Lean files + dependencies) and built cleanly under `leanprover/lean4:v4.36.0`.
- Wrote `Bridge_Green3.lean` reproducing `Green3.green_3` verbatim from `FormalConjectures/GreensOpenProblems/3.lean#L41-L45`, reducing `A ⊆ Icc 0 1` with `IsOpen A` to `A ⊆ Ioo 0 1` via `interior_maximal` + `interior_Icc`, bridging the existential product triple to `Set.IsMulFree A`, and discharging the contradiction against `volume A > 1 / 3`.

## Kernel Verification
- Command: `lake env lean Bridge_Green3.lean` (exit code 0, zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Green3.green_3' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
