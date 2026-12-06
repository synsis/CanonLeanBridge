# Certified Closure: Even-Length Barker Sequence Conjecture (`barker_conjecture.variants.even`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Arxiv.«2104.00502».barker_conjecture.variants.even` | `research solved, AMS 5 11 94` (unlinked `sorry`) | [`Arxiv/2104.00502/BarkerSequence.lean#L74-L77`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean#L74-L77) | `LeanHarvest.BarkerSequenceEvenBridge.barker_conjecture_variants_even` |

Target definitions reproduced byte-for-byte verbatim:
- `aperiodicAutocorrelation` — [`Arxiv/2104.00502/BarkerSequence.lean#L48-L49`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean#L48-L49)
- `IsBarkerSequence` — [`Arxiv/2104.00502/BarkerSequence.lean#L54-L56`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean#L54-L56)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/LinearAlgebra/Barker/Main.lean::even_length_eq_two_or_four
              (Fin n → ℤ indexed Finset.sum Barker formulation, via CirculantHadamard)
  + [openai/math] OAI/LinearAlgebra/CirculantHadamard/Main.lean::exists_iff_order_one_or_four
  + [Mathlib/Core] List.zipWith, List.drop, List.ofFn, List.sum_ofFn, Even
  + [Ours]        aperiodicAutocorrelation_eq_oai  (List.zipWith/drop sum = Finset.sum on Fin (n - k))
  + [Ours]        isBarker_of_isBarkerSequence     (List ℤ IsBarkerSequence → Fin n → ℤ OAI IsBarker)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Arxiv.«2104.00502».barker_conjecture.variants.even   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Core even-length Barker theorem (`Fin n → ℤ`) | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/LinearAlgebra/Barker/Main.lean#L64`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/Barker/Main.lean#L64) (`OAI.CirculantHadamard.Barker.even_length_eq_two_or_four`) | Proves `n = 2 ∨ n = 4` for `Fin n → ℤ` even Barker sequences via circulant Hadamard classification (73-file transitive slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Circulant Hadamard classification | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/LinearAlgebra/CirculantHadamard/Main.lean#L21`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/CirculantHadamard/Main.lean#L21) (`OAI.CirculantHadamard.exists_iff_order_one_or_four`) | Underlying classification of real circulant Hadamard matrices |
| Representation bridge (`List ℤ` ↔ `Fin n → ℤ`) | **This repo** ([`Bridge_BarkerSequenceEven.lean`](./Bridge_BarkerSequenceEven.lean)) | `aperiodicAutocorrelation_eq_oai`, `isBarker_of_isBarkerSequence`, `barker_conjecture_variants_even` | Proves exact equality between `List.zipWith (· * ·) a (a.drop k)` sums and `Fin (a.length - k)` indexed `Finset.sum` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire circulant Hadamard classification and `Fin n → ℤ` Barker proof (`OAI/LinearAlgebra/Barker/` and `OAI/LinearAlgebra/CirculantHadamard/`, 73 modules) are authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery:** Identified that `Arxiv/2104.00502/BarkerSequence.lean::barker_conjecture.variants.even` lacked a `formal_proof` link due to the `List ℤ` vs. `Fin n → ℤ` representation mismatch.
  2. **Representation Transport:** Proved `aperiodicAutocorrelation_eq_oai` and `isBarker_of_isBarkerSequence` linking FormalConjectures' `List.zipWith`/`List.drop` autocorrelation to OpenAI's `Fin`-indexed `Finset.sum`.
  3. **Independent Kernel & Axiom Certification:** Verified the byte-identical target statement in Lean `v4.34.1` with exit code 0, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (OpenAI's pinned environment; target definitions use only `List`, `ℤ`, `ℕ`, `Even`, identical across `v4.33.1` and `v4.34.1`)
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.BarkerSequenceEvenBridge.barker_conjecture_variants_even' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
