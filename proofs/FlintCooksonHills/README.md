# Certified Closure: Flint Hills & OPEN Cookson Hills Series (`FlintCooksonHills.{flint_hills_series_converges, cookson_hills_series_converges}`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `FlintCooksonHills.flint_hills_series_converges` | `research solved, question, AMS 40` (unlinked `sorry`) | [`FormalConjectures/Wikipedia/FlintCooksonHills.lean#L48-L51`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/FlintCooksonHills.lean#L48-L51) | `LeanHarvest.FlintCooksonHillsBridge.flint_hills_series_converges` |
| `FlintCooksonHills.cookson_hills_series_converges` | **`research open, question, AMS 40`** (unlinked `sorry`, OPEN!) | [`FormalConjectures/Wikipedia/FlintCooksonHills.lean#L65-L68`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/FlintCooksonHills.lean#L65-L68) | `LeanHarvest.FlintCooksonHillsBridge.cookson_hills_series_converges` |

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/NumberTheory/PiExponent/Main.lean::PiExponent.flint_hills_summable
              (Summable fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)^3 * Real.sin (n + 1 : ℕ)^2))
  + [Mathlib]     irrational_pi, Real.sin_two_mul, Real.sin_sq_le_one, Summable.comp_injective
  + [Ours]        flint_hills_series_converges   (cast normalization ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1)
  + [Ours]        sin_two_mul_nat_succ_ne_zero   (irrational_pi ⇒ sin(2(n+1)) ≠ 0)
  + [Ours]        cookson_hills_series_converges (double-angle comparison:
                  1 / (m^3 cos^2 m) ≤ 32 / ((2m)^3 sin^2 (2m)), majorized by even subsequence of Flint Hills)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    FlintCooksonHills.{flint_hills_series_converges, cookson_hills_series_converges}  (kernel-verified, standard axioms)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Flint Hills convergence from `μ(π) = 2` | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/NumberTheory/PiExponent/Main.lean#L29-L32`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/PiExponent/Main.lean#L29-L32) (`OAI.PiExponent.flint_hills_summable`) | Supplies convergence of `∑ 1 / ((n+1)^3 sin(n+1)^2)` |
| Double-angle comparison for Cookson Hills | **This bridge** ([`Bridge_FlintCooksonHills.lean`](./Bridge_FlintCooksonHills.lean)) | `flint_hills_series_converges`, `sin_two_mul_nat_succ_ne_zero`, `cookson_hills_series_converges` | Closes `flint_hills_series_converges` and resolves the OPEN conjecture `cookson_hills_series_converges` via `sin(2m) = 2 sin m cos m` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The monumental proof that `μ(π) = 2` and the resulting Flint Hills convergence `OAI.PiExponent.flint_hills_summable` (`OAI/NumberTheory/PiExponent/`, 869 files) are entirely authored by `openai/math`.
- **Our Contribution:**
  1. **Flint Hills Cast Alignment (`flint_hills_series_converges`):** Bridged `OAI.PiExponent.flint_hills_summable` directly to the verbatim `FormalConjectures` signature.
  2. **Resolution of the OPEN Cookson Hills Conjecture (`cookson_hills_series_converges`):** Proved `sin(2(n + 1)) ≠ 0` from `irrational_pi` and applied `sin(2m)^2 = 4 sin^2 m cos^2 m ≤ 4 cos^2 m` to dominate `1 / (m^3 cos^2 m) ≤ 32 / ((2m)^3 sin^2(2m))`, closing the `research open` target cleanly in Lean `v4.34.1` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `LEAN_PATH="/dev/shm/w2_s1_piexp_build/.lake/build/lib/lean:/dev/shm/mathlib4_v4341_packages/*/.lake/build/lib/lean" lean Bridge_FlintCooksonHills.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.FlintCooksonHillsBridge.flint_hills_series_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LeanHarvest.FlintCooksonHillsBridge.cookson_hills_series_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
