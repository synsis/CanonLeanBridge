# Certified Closure: Ben Green's Open Problem #65 (`Green65.green_65` — Power-Saving Furstenberg–Sárközy)

## 1. Target Problem Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Green65.green_65` (Power-saving Furstenberg–Sárközy) | `research open, question, AMS 5 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/GreensOpenProblems/65.lean#L76-L78`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/65.lean#L76-L78) | `LeanHarvest.Green65Bridge.green_65` |

Target definitions reproduced verbatim:
- `Green65.IsNonzeroSquare` — [`FormalConjectures/GreensOpenProblems/65.lean#L36-L37`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/65.lean#L36-L37)
- `Green65.LargeDifferencePattern` — [`FormalConjectures/GreensOpenProblems/65.lean#L50-L54`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/GreensOpenProblems/65.lean#L50-L54)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/SquareDifference/Main.lean::power_saving
              (∃ c₀ C : ℝ, 0 < c₀ ∧ ∀ N ≥ 1, ∀ A ⊆ Icc 1 N, IsSquareDifferenceFree A → |A| ≤ C · N^(1 - c₀))
  + [openai/math] OAI/Combinatorics/SquareDifference/ResidueLift.lean::IsSquareDifferenceFree
  + [Mathlib]     Finset.sub_mem_sub, Real.rpow_add, tendsto_rpow_atTop, tendsto_natCast_atTop_atTop
  + [Ours]        isSquareDifferenceFree_of_no_nonzero_square_diff  (pointwise A - A ↔ pairwise IsSquareDifferenceFree)
  + [Ours]        green_65  (sets c := min (c₀ / 2) (1 / 2) ∈ (0, 1) and absorbs leading constant C into N^(c₀ - c) for large N)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Green65.green_65 : LargeDifferencePattern IsNonzeroSquare  (kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Power-saving Furstenberg–Sárközy upper bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/SquareDifference/Main.lean#L83-L86`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SquareDifference/Main.lean#L83-L86) (`OAI.SquareDifference.power_saving`) | Proves `|A| ≤ C * N ^ (1 - c₀)` for square-difference-free `A ⊆ Icc 1 N` (`N ≥ 1`, `c₀ > 0`) (81-file transitive closure, 0 `sorry`, 0 `axiom`, 0 `native_decide`) |
| Upstream square-difference-free predicate | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/SquareDifference/ResidueLift.lean#L14-L15`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SquareDifference/ResidueLift.lean#L14-L15) (`OAI.SquareDifference.IsSquareDifferenceFree`) | Pairwise condition `∀ a ∈ A, ∀ b ∈ A, ∀ m ≥ 1, a - b ≠ m^2` |
| Difference-set transport & constant-absorption bridge | **This bridge** ([`Bridge_Green65.lean`](./Bridge_Green65.lean)) | `isSquareDifferenceFree_of_no_nonzero_square_diff`, `green_65` | Bridges pointwise `A - A` membership (`IsNonzeroSquare`) to `IsSquareDifferenceFree`, clamps exponent `c := min (c₀ / 2) (1 / 2) ∈ (0, 1)`, and absorbs `C` into `N^(c₀ - c)` for `∀ᶠ N in atTop` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the power-saving bound `power_saving` (`OAI/Combinatorics/SquareDifference/`, 81 files) is authored by `openai/math`.
- **Our Contribution:**
  1. **Unlinked Cross-Library Discovery:** Matched Ben Green's Open Problem 65 (`FormalConjectures/GreensOpenProblems/65.lean::green_65`, tagged `research open`, zero open PRs) to `OAI.SquareDifference.power_saving`.
  2. **Interface Transport & Constant Absorption:** Bridged the pointwise `Finset` difference-set formulation `∃ d ∈ A - A, IsNonzeroSquare d` to `OAI.SquareDifference.IsSquareDifferenceFree A`, enforced the target's `0 < c ∧ c < 1` requirement via `c := min (c₀ / 2) (1 / 2)`, and absorbed the multiplicative constant `C` using `N^(c₀ - c) → ∞` as `N → ∞`.
  3. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code 0, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `lake env lean Bridge_Green65.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Green65Bridge.green_65' depends on axioms: [propext, Classical.choice, Quot.sound]
```
