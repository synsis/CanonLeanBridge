# FirstProof4_Deg23 — Certified Pure-Mathlib Proofs (2 Theorems)

- **FormalConjectures target:** `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`
- **Theorems proved (both verbatim, unlinked `sorry`, `@[category research solved, question, AMS 26]`):**
  1. `Arxiv.«2602.05192».four_2`: `∀ (p q : ℝ[X]), FourProp p q 2`
  2. `Arxiv.«2602.05192».four_3`: `∀ (p q : ℝ[X]), FourProp p q 3`
- **Live open PRs check:** 0 conflicting open PRs on `google-deepmind/formal-conjectures` (PR #8904 only proves `@[category test] finiteAdditiveConvolution_degree`).
- **Toolchain & Dependencies:** Lean `v4.36.0` + pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Kernel Verification:**
  - Command: `lake env lean -j 4 Bridge_FirstProof4_Deg23.lean`
  - Result: **exit 0, 0 warnings, 0 errors, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`** (26s).
  - `#print axioms` for both theorems: `[propext, Classical.choice, Quot.sound]`.

## Proof Summary
1. **`four_2`:** For monic real-rooted quadratics `p = (X - C a)(X - C b)` and `q = (X - C c)(X - C d)`, `p (⊞_2) q` factors explicitly as `(X - C (m + δ))(X - C (m - δ))` with `m = (a+b+c+d)/2` and `δ = √(((a-b)² + (c-d)²)/4)`. Since `1 / Φ ((X - C a)(X - C b)) = ENNReal.ofReal ((a - b)² / 2)`, exact equality holds: `1 / Φ (p (⊞_2) q) = 1 / Φ p + 1 / Φ q`.
2. **`four_3`:** Prove translation invariance `Φ (p.comp (X + C s)) = Φ p` and shift equivariance `(p.comp (X + C s)) (⊞_3) (q.comp (X + C t)) = (p (⊞_3) q).comp (X + C (s + t))`, reducing to centered cubics `p₀ = X³ - u₁ X + c₁`, `q₀ = X³ - u₂ X + c₂`, where `p₀ (⊞_3) q₀ = X³ - (u₁ + u₂) X + (c₁ + c₂)`. Derive the closed-form formula `1 / Φ (X³ - uX + c) = ENNReal.ofReal ((4u³ - 27c²) / (18u²))` for `u > 0`, prove real-rootedness when `4u³ - 27c² > 0` via three applications of `intermediate_value_Ioo` around `±√(u/3)`, and conclude via the explicit sum-of-squares identity
   `(4(u₁+u₂)³ - 27(c₁+c₂)²)/(18(u₁+u₂)²) - (4u₁³ - 27c₁²)/(18u₁²) - (4u₂³ - 27c₂²)/(18u₂²) = 3((c₁u₂² - c₂u₁²)² + 2u₁u₂(c₁²u₂² + c₂²u₁²)) / (2u₁²u₂²(u₁+u₂)²) ≥ 0`.
