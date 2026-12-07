# Certified Closure: Chase's Trace Reconstruction Lower Bound (`Green92.green_92.variants.chase_lower`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Green92.green_92.variants.chase_lower` (Chase 2021) | `research solved, AMS 60 68` (unlinked `sorry`) | [`GreensOpenProblems/92.lean#L124-L127`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/92.lean#L124-L127) | `LeanHarvest.Green92ChaseLowerBridge.green_92_chase_lower` |

Target definitions reproduced byte-for-byte verbatim:
- `Green92.trace` — [`GreensOpenProblems/92.lean#L47-L48`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/92.lean#L47-L48)
- `Green92.successProb` — [`GreensOpenProblems/92.lean#L56-L59`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/92.lean#L56-L59)
- `Green92.numTraces` — [`GreensOpenProblems/92.lean#L69-L71`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/92.lean#L69-L71)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Probability/TraceReconstruction.lean::superpolynomial_sample_complexity
              (q = 1/2, s = 9/10, C = 2 ⇒ sampleComplexity n (1/2) (9/10) / n^2 → ∞)
  + [openai/math] OAI/Probability/TraceReconstruction/Model.lean::{SufficientBudget, sampleComplexity, maskWeight, traceOfMask}
  + [Ours]        numTraces_set_nonempty         (full-retention decoder certifies Nat.sInf_mem for numTraces n)
  + [Ours]        sufficientBudget_of_decoder    (Mask n ≃ Finset (Fin n) bijection & deterministic → randomized IsEstimator transport)
  + [Ours]        sampleComplexity_le_numTraces + green_92_chase_lower (n^2 ≤ numTraces n dominates n^(3/2) / (log n)^7)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Green92.green_92.variants.chase_lower   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Superpolynomial trace-reconstruction lower bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Probability/TraceReconstruction.lean#L378-L383`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/TraceReconstruction.lean#L378-L383) (`OAI.TraceReconstruction.superpolynomial_sample_complexity`) | Proves `sampleComplexity n q s / n^C → ⊤` for any `q ∈ (0, 1)`, `s ∈ (0, 1]`, `C > 0` (31-module self-contained slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Channel-law & decoder bridge + `sInf` nonemptiness | **This repo** ([`Bridge_Green92_ChaseLower.lean`](./Bridge_Green92_ChaseLower.lean)) | `numTraces_set_nonempty`, `maskEquivFinset`, `sufficientBudget_of_decoder`, `sampleComplexity_le_numTraces`, `green_92_chase_lower` | Certifies nonemptiness of `numTraces n`, transports deterministic `Finset`-mask decoders to `OAI.TraceReconstruction.SufficientBudget`, and derives Chase's `n^(3/2) / (log n)^7` lower bound |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of `superpolynomial_sample_complexity` (`OAI/Probability/TraceReconstruction/`, 31 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Feasible Budget Nonemptiness (`numTraces_set_nonempty`):** Constructed the full-length retention decoder and proved via `Fintype.piFinset` complement counting that its failure probability is at most `(1 - 2^{-n})^m → 0`, ensuring `Nat.sInf_mem` produces a genuine witness decoder at `m = numTraces n`.
  2. **Exact Channel & Estimator Equivalence (`sufficientBudget_of_decoder`):** Built the bijection `Mask n ≃ Finset (Fin n)` identifying `Green92.trace` with `OAI.TraceReconstruction.traceOfMask`, proved `maskWeight (1/2) a = 2^{-n}`, and established `reconstructionSuccess (1/2) A x = successProb R x`.
  3. **Closure of Chase's Lower Bound (`green_92_chase_lower`):** Applied `superpolynomial_sample_complexity` at `(1/2, 9/10, 2)` to obtain `n^2 ≤ numTraces n` dominating `1 * n^(3/2) / (log n)^7` (`n ≥ 3`).
  4. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Green92ChaseLowerBridge.green_92_chase_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
