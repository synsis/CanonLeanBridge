# Certified Closure: Graver–Yackel Upper Bound for Erdős Problem #920 (`Erdos920.erdos_920.variants.upper_bound`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos920.erdos_920.variants.upper_bound` (Graver–Yackel 1968) | `research solved, AMS 5` (unlinked `sorry`) | [`ErdosProblems/920.lean#L70-L72`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/920.lean#L70-L72) | `LeanHarvest.Erdos920UpperBoundBridge.erdos_920_upper_bound` |

Target definitions/notations reproduced byte-for-byte verbatim:
- `Erdos920.f : ℕ → ℕ → ℕ` — [`ErdosProblems/920.lean#L47-L48`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/920.lean#L47-L48)
- `≪` notation — [`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean#L25`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean#L25)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Combinatorics/CliqueFree/Main.lean::logarithmic_independence_bound
              (r = k + 1 ≥ 4, d ≥ 2, ℝ edge-count averageDegree)
  + [Mathlib] Real.geom_mean_le_arith_mean2_weighted, SimpleGraph.chromaticNumber_le_iff_colorable, csSup_le
  + [Ours]    chromaticNumber_le_of_hereditary_indep (universal weighted-AM-GM concave Lyapunov greedy coloring for p ∈ (0, 1))
  + [Ours]    cliqueFree_chromaticNumber_upper       (induction on k ≥ 3 balancing IH on K_k-free neighborhood vs logarithmic_independence_bound (k+1))
  + [Ours]    erdos_920_upper_bound                  (csSup_le + 1 ≤ log(log n) for n ≥ 21)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Erdos920.erdos_920.variants.upper_bound   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Core dense `K_r`-free independence bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/CliqueFree/Main.lean#L22-L27`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CliqueFree/Main.lean#L22-L27) (`OAI.CliqueFreeLog.logarithmic_independence_bound`) | Supplies `c₀ · (m / d) · log d ≤ indepNum` for `K_{k+1}`-free graphs (`k ≥ 3`) with `d ≥ 2` |
| Universal Lyapunov greedy coloring, `k`-induction & `sSup` closure | **This repo** ([`Bridge_Erdos920_UpperBound.lean`](./Bridge_Erdos920_UpperBound.lean)) | `chromaticNumber_le_of_hereditary_indep`, `cliqueFree_chromaticNumber_upper`, `erdos_920_upper_bound` | Proves `χ(G) ≤ C_k · (n / log n)^(1 - 1/(k-1))` by induction on `k ≥ 3` and closes Graver–Yackel's bound via `csSup_le` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The underlying dense `K_r`-free independence bound `logarithmic_independence_bound` (`OAI/Combinatorics/CliqueFree/`, 31 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Universal Weighted-AM-GM Lyapunov Greedy Coloring (`chromaticNumber_le_of_hereditary_indep`):** Proved for arbitrary `p ∈ (0, 1)` that hereditary `α(H) ≥ γ · |H|^(1-p) · (log |H|)^p` implies `χ(G) ≤ C · (n / log n)^p`.
  2. **Inductive `K_k`-Free Chromatic Bound (`cliqueFree_chromaticNumber_upper`):** Proved by induction on `k ≥ 3` that every `K_k`-free graph on `n ≥ 2` vertices satisfies `χ(G) ≤ C_k · (n / log n)^(1 - 1/(k-1))` by balancing the max-degree neighborhood IH against `logarithmic_independence_bound (k + 1)` with weights `((k-1)/k, 1/k)` canceling `d`.
  3. **Exact `sSup` & Asymptotic Closure (`erdos_920_upper_bound`):** Handled the `ENat` coercion inside `Erdos920.f` via `csSup_le` and closed `f k n ≪ (n * log (log n) / log n)^(1 - 1/(k-1))`.
  4. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos920UpperBoundBridge.erdos_920_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
