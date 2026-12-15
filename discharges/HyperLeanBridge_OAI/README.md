# HyperLeanBridge_OAI — Cross-Corpus Formal Discharges of Open Conjectures

Kernel-verified Lean 4 (`leanprover/lean4:v4.34.1`) bridges connecting frontier theorems from `openai/math` (`OAI.NumberTheory.ABC.Main` and `OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis`) and `mathlib4` (`v4.34.1`) to four `@[category research open]` conjectures in `google-deepmind/formal-conjectures`.

## Discharged Open Conjectures

| File | Target in `google-deepmind/formal-conjectures` | Imported Frontier Node | Kernel Axioms (`#print axioms`) |
|---|---|---|---|
| `Erdos936.lean` | `Erdos936.erdos_936.variants.two_pow_add_one` ($2^n + 1$ eventually not powerful) | `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos936.lean` | `Erdos936.erdos_936.variants.two_pow_sub_one` ($2^n - 1$ eventually not powerful) | `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` | `[propext, Classical.choice, Quot.sound]` |
| `Pillai.lean` | `Catalan.pillais_conjecture` ($a x^n - b y^m = c$ finite solutions for $(m,n) \neq (2,2)$) | `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA114362.lean` | `OeisA114362.conjecture1` ($\operatorname{Re}(\zeta(2n)/\zeta(n)^2) \notin \mathbb{Q}$ for odd $n > 1$) | `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta` + Mathlib `riemannZeta_two_mul_nat` | `[propext, Classical.choice, Quot.sound]` |

## Verification Summary

- Toolchain: `leanprover/lean4:v4.34.1` with `mathlib4 @ v4.34.1` (zero additional external Lean packages required beyond `OAI` and `Mathlib`).
- Transitive OAI dependency footprints:
  - `OAI.NumberTheory.ABC.Main`: 507 OAI modules (0 external packages).
  - `OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis`: 705 OAI modules (0 external packages).
- Build: `lake build HyperLeanBridge.Erdos936 HyperLeanBridge.Pillai HyperLeanBridge.OeisA114362` — 0 errors, 0 warnings, 0 `sorry`.
- Axiom audit:
  ```text
  'HyperLeanBridge.Erdos936.erdos_936_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HyperLeanBridge.Erdos936.erdos_936_two_pow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HyperLeanBridge.Pillai.pillais_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HyperLeanBridge.OeisA114362.conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
