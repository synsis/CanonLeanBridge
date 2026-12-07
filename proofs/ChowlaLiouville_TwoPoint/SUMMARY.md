# Certified Closure: Two-Point Chowla Conjecture Variants (`ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.{averaged_two_point, logarithmic_two_point}`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `chowla_liouville_conjecture.variants.averaged_two_point` (Matomäki–Radziwiłł–Tao 2015) | `research solved, AMS 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean#L81-L87`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean#L81-L87) | `LeanHarvest.ChowlaLiouvilleTwoPointBridge.averaged_two_point` |
| `chowla_liouville_conjecture.variants.logarithmic_two_point` (Tao 2016) | `research solved, AMS 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean#L109-L116`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean#L109-L116) | `LeanHarvest.ChowlaLiouvilleTwoPointBridge.logarithmic_two_point` |

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean::OrdinaryTwoPointCorrelations.liouville_log_saving
              (∃ c > 0, ∀ a₁ a₂ b₁ b₂, 0 < a₁ → 0 < a₂ → a₁*b₂ ≠ a₂*b₁ →
                ∃ C > 0, ∀ X ≥ 3, ‖affineSum liouville liouville a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤ C * X / (log X)^c)
  + [Mathlib]     ArithmeticFunction.liouville, Complex.norm_real, Filter.eventually_all_finset,
                  Real.log_le_sub_one_of_pos
  + [Ours]        norm_affineSum_eq_abs_twoPointSum + tendsto_abs_twoPointSum_div
                  (specializes (a₁, a₂, b₁, b₂) = (1, 1, 0, a) ⇒ |S a N| / N → 0 for every a ≥ 1)
  + [Ours]        averaged_two_point        (finite intersection over h ∈ Icc 1 H for any H ≥ 1)
  + [Ours]        summation_by_parts + harmonic_tail_le_log + logarithmic_two_point
                  (exact Abel summation + ∑_{n=1}^{N-1} 1/(n+1) ≤ log N ⇒ (1 / log N) ∑_{n=1}^N λ(n)λ(n+a)/n → 0)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.{averaged_two_point, logarithmic_two_point}
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Unweighted two-point Liouville correlation with logarithmic saving | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean#L10-L16`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean#L10-L16) (`OAI.OrdinaryTwoPointCorrelations.liouville_log_saving`) | Supplies `‖affineSum liouville liouville a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤ C * X / (log X)^c` (`c > 0`) |
| Complex-to-real bridge, finite shift intersection & Abel summation | **This bridge** ([`Bridge_ChowlaLiouville_TwoPoint.lean`](./Bridge_ChowlaLiouville_TwoPoint.lean)) | `tendsto_abs_twoPointSum_div`, `averaged_two_point`, `summation_by_parts`, `harmonic_tail_le_log`, `logarithmic_two_point` | Deduces both `averaged_two_point` (MRT) and `logarithmic_two_point` (Tao) cleanly from `liouville_log_saving` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The deep analytic number theory proof of `OAI.OrdinaryTwoPointCorrelations.liouville_log_saving` (`OAI/NumberTheory/{TwoPointCorrelations,TwoPoint,Jacobsthal,EgyptianFractions}` + patched `PrimeNumberTheoremAnd`/`StrongPNT`, 1,559 files) is entirely authored by `openai/math` (with PNT/StrongPNT prerequisites).
- **Our Contribution:**
  1. **Unweighted Two-Point Limit (`tendsto_abs_twoPointSum_div`):** Specialized `liouville_log_saving` to `(a₁, a₂, b₁, b₂) = (1, 1, 0, a)`, identified the complex norm with the real `ArithmeticFunction.liouville` correlation sum, and deduced `|S a N| / N → 0` for every `a ≥ 1`.
  2. **Shift-Averaged Closure (`averaged_two_point`):** Intersected the finitely many eventual bounds `|S h N| / N < ε` over `h ∈ Finset.Icc 1 H` for any `H ≥ 1`.
  3. **Logarithmic-Average Closure via Abel Summation (`summation_by_parts`, `harmonic_tail_le_log`, `logarithmic_two_point`):** Proved exact summation by parts and `∑_{n=1}^{N-1} 1/(n + 1) ≤ log N` to transfer Cesàro `o(N)` cancellation to logarithmic-average convergence `(1 / log N) ∑_{n=1}^N λ(n)λ(n+a)/n → 0`, kernel-verified in Lean `v4.34.1` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `LEAN_PATH="/dev/shm/w2_s1_chowla_build/.lake/build/lib/lean:/dev/shm/mathlib4_v4341_packages/*/.lake/build/lib/lean" lean Bridge_ChowlaLiouville_TwoPoint.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.ChowlaLiouvilleTwoPointBridge.averaged_two_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LeanHarvest.ChowlaLiouvilleTwoPointBridge.logarithmic_two_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
