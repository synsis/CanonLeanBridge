# Certified Closure: Kaplansky Idempotent Conjecture in Characteristic Zero (`Kaplansky.idempotent_conjecture.variants.charZero`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Kaplansky.idempotent_conjecture.variants.charZero` | `research solved, AMS 16 20` (unlinked `sorry`, universe-polymorphic `u, v`) | [`Wikipedia/Kaplansky.lean#L97-L102`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/Kaplansky.lean#L97-L102) | `LeanHarvest.KaplanskyCharZeroIdempotentBridge.idempotent_conjecture_variants_charZero` |

*(Also proves `idempotent_conjecture_charZero_field`, bridging `Monoid.IsTorsionFree` and `IsIdempotentElem` for arbitrary characteristic-zero fields.)*

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/RingTheory/BassTrace/TorsionFree.lean::torsion_free_corollary
              (Bass trace = augmentation rank on K₀(ℂ[G]) + complex_idempotent + descend_idempotents)
  + [Ours]    idempotent_conjecture_variants_charZero  (universe-polymorphic u, v verbatim projection)
  + [Ours]    idempotent_conjecture_charZero_field     (Monoid.IsTorsionFree + IsIdempotentElem transport)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Kaplansky.idempotent_conjecture.variants.charZero   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Bass trace & characteristic-zero idempotent theorem | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/RingTheory/BassTrace/TorsionFree.lean#L50`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/RingTheory/BassTrace/TorsionFree.lean#L50) (`OAI.TorsionFreeBass.torsion_free_corollary`) | Proves that every idempotent in `R[G]` for a torsion-free group `G` and characteristic-zero integral domain `R` is `0` or `1` (73-module transitive slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Universe-polymorphic bridge & field specialization | **This repo** ([`Bridge_KaplanskyCharZeroIdempotent.lean`](./Bridge_KaplanskyCharZeroIdempotent.lean)) | `idempotent_conjecture_variants_charZero`, `idempotent_conjecture_charZero_field` | Closes the verbatim universe-polymorphic `Kaplansky.idempotent_conjecture.variants.charZero` declaration and bridges `Monoid.IsTorsionFree` / `IsIdempotentElem` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the Bass trace theorem and characteristic-zero idempotent descent (`OAI/RingTheory/BassTrace/`, 73 modules) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery:** Identified that `Kaplansky.idempotent_conjecture.variants.charZero` lacked a `formal_proof` link despite `OAI.TorsionFreeBass.torsion_free_corollary`.
  2. **Verbatim Bridge & Specialization:** Closed the universe-polymorphic target statement and bridged `Monoid.IsTorsionFree` / `IsIdempotentElem` in `Bridge_KaplanskyCharZeroIdempotent.lean`.
  3. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.KaplanskyCharZeroIdempotentBridge.idempotent_conjecture_variants_charZero' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.KaplanskyCharZeroIdempotentBridge.idempotent_conjecture_charZero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
