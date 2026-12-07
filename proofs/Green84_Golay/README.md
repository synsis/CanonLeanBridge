# Certified Proof: Refutation of Golay's Merit Factor Conjecture (`Green84.green_84.variants.golay`)

## 1. Target Problem Proved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Green84.green_84.variants.golay` | `research solved, AMS 5 42` (unlinked `sorry`) | [`GreensOpenProblems/84.lean#L135-L138`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/84.lean#L135-L138) | `LeanHarvest.Green84GolayBridge.green_84_variants_golay` |

Target definitions reproduced byte-for-byte verbatim:
- `additiveChar` (`e`) — [`FormalConjecturesForMathlib/Analysis/SpecialFunctions/AdditiveCharacter.lean#L24-L27`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Analysis/SpecialFunctions/AdditiveCharacter.lean#L24-L27)
- `Green84.IsSignOn` — [`GreensOpenProblems/84.lean#L48-L49`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/84.lean#L48-L49)
- `Green84.fourierSum` — [`GreensOpenProblems/84.lean#L55-L56`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/84.lean#L55-L56)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Analysis/Littlewood/Main.lean::main
              (∀ η > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∃ ε : Fin N → ℝ with IsRealSigning ε
               and ‖littlewoodValue ε z‖ ≤ (1 + η) √N for all ‖z‖ = 1)
  + [openai/math] OAI/Analysis/Littlewood/Model.lean::{littlewoodValue, IsRealSigning, MainStatement}
  + [Mathlib]     intervalIntegral.integral_mono_on, Complex.norm_exp_ofReal_mul_I, Complex.exp_nat_mul
  + [Ours]        fourierSum_eq_mul_littlewood   (fourierSum N f θ = e(θ) · littlewoodValue ε (e(θ)))
  + [Ours]        continuous_fourierSum          (continuity & interval integrability of ‖fourierSum‖⁴ on [0,1])
  + [Ours]        green_84_variants_golay        (choose η = min(1, c/16), N = max(N₀, 2), L∞ → L⁴ contradiction)
  ═══════════════════════════════════════════════════════════════════════════════════════════════════▶
    Green84.green_84.variants.golay   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Asymptotically minimal real Littlewood polynomials | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Analysis/Littlewood/Main.lean#L187`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/Littlewood/Main.lean#L187) (`OAI.AsymptoticallyMinimalLittlewood.main`) | Supplies real `±1` polynomials of all sufficiently large lengths `N` with sup-norm `≤ (1 + η) √N` on the unit circle (24-file self-contained slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Upstream polynomial & signing model | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Analysis/Littlewood/Model.lean#L8-L18`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/Littlewood/Model.lean#L8-L18) | Defines `littlewoodValue`, `IsRealSigning`, `MainStatement` on `Fin N → ℝ` |
| Interval integration & exponential character | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `intervalIntegral.integral_mono_on`, `Complex.norm_exp_ofReal_mul_I`, `Complex.exp_nat_mul` | Bounds `∫ θ in 0..1, ‖fourierSum N f θ‖ ^ 4` from the uniform L∞ bound on the unit circle |
| Cross-repo transport & Golay L⁴ contradiction | **This repo** ([`Bridge_Green84_Golay.lean`](./Bridge_Green84_Golay.lean)) | `fourierSum_eq_mul_littlewood`, `continuous_fourierSum`, `green_84_variants_golay` | Re-indexes `Fin N → ℝ` (`0..N-1`) to `ℕ → ℤ` (`Finset.Icc 1 N`), factors out unit-modulus `e(θ)`, and derives the L⁴ contradiction against any universal `c > 0` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of asymptotically minimal real Littlewood polynomials (`OAI/Analysis/Littlewood/`, 24 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery:** Connected the unlinked `sorry` theorem `Green84.green_84.variants.golay` to `OAI.AsymptoticallyMinimalLittlewood.main`.
  2. **Interface & Re-indexing Transport:** Converted `ε : Fin N → ℝ` (`0..N-1`) to `f : ℕ → ℤ` (`Finset.Icc 1 N`) and proved `fourierSum N f θ = e(θ) * littlewoodValue ε (e(θ))`.
  3. **L∞ → L⁴ Merit Factor Contradiction:** Chose `η = min 1 (c / 16)` with `(1 + η)^4 < 1 + c`, proved continuity/interval integrability of `‖fourierSum N f θ‖ ^ 4` on `[0, 1]`, and derived the strict inequality contradicting Golay's conjecture.
  4. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Green84GolayBridge.green_84_variants_golay' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
