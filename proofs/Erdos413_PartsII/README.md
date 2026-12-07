# Erdos413_PartsII — Certified Cross-Repo Bridge

## Target (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **File:** `FormalConjectures/ErdosProblems/413.lean` (lines 44–90)
- **Declaration:** `Erdos413.erdos_413.parts.ii` (`@[category research solved, question, AMS 11]`, **UNLINKED `sorry`**, zero `formal_proof` links, zero conflicting open PRs — open PR #8232 only touches the finite computation `largest Ω-barrier below 10^5 is 99840`).
- **Verbatim Target Statement:**
  ```lean
  def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
    ∀ m < n, (m : ℝ) + f m ≤ n

  theorem erdos_413.parts.ii :
      (∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite)
  ```

## Upstream Certified Proof (`google-deepmind/formal-papers-2026`)
- **Commit SHA:** `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`
- **Paper:** `arxiv/2604.15042` — `Papers/arxiv_2604_15042/MainTheorem.lean` (line 865)
- **Theorem:** `Papers.arxiv_2604_15042.main_theorem_minus_zero`
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.

## Composition Diagram
```
Papers.arxiv_2604_15042.main_theorem_minus_zero
  (∃ C > 0, {n | ∀ k < n, ω(n - k) ≤ Ω(n - k) ∧ Ω(n - k) ≤ C * log(k + 2)}.Infinite)
        │
        │ choose ε = 1 / (2 * C) > 0; for 0 < m < n, k := n - m ≥ 1:
        │ log(k + 2) ≤ (k + 2) - 1 = k + 1 ≤ 2k ⇒ ε * Ω(m) ≤ k = n - m
        ▼
LeanHarvest.Erdos413Bridge.erdos_413_parts_ii_bigOmega
  (∃ ε > 0, {n | IsBarrier (fun m => ε * Ω m) n}.Infinite)
        │
        │ ω(m) ≤ Ω(m) (via List.dedup_sublist)
        ▼
LeanHarvest.Erdos413Bridge.erdos_413_parts_ii
  (verbatim Erdos413.erdos_413.parts.ii)
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Erdos413_PartsII.lean` translating the logarithmic prime-factor upper bound `main_theorem_minus_zero` into infinitely many `ε`-barriers for both `Ω` (`erdos_413_parts_ii_bigOmega`) and `ω` (`erdos_413_parts_ii`), handling the `m = 0` boundary case and the `ω ≤ Ω` monotonicity cleanly with zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Erdos413_PartsII.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Erdos413Bridge.erdos_413_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos413Bridge.erdos_413_parts_ii_bigOmega' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
