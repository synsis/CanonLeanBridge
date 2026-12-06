# Certified Refutation: Invariant Subspace Problem on Separable Hilbert Spaces (Universe 0)

## 1. Target Problem Refuted

The target statement is an unlinked `by sorry` open conjecture in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `InvariantSubspaceProblem.Invariant_subspace_problem` (`u = 0`) | `research open, AMS 47` | [`Wikipedia/InvariantSubspaceProblem.lean#L47-L51`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean#L47-L51) | `LeanHarvest.ISPBridge.refutation_FCISP0` (`¬ FCISP0`) |

Target structure reproduced verbatim:
- `ClosedInvariantSubspace` — [`Wikipedia/InvariantSubspaceProblem.lean#L35-L40`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean#L35-L40)

> **Scope Note:** Because the target is a positive universal conjecture and the upstream proof constructs a counterexample on $\ell^2(\mathbb{N}, \mathbb{C})$, this artifact certifies a **refutation** (`¬ FCISP0` at universe 0, refuting the universe-polymorphic universal claim by specialization), not a positive proof.

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[anthropics/formal-math] isp-hilbert-spaces/Solution.lean::Solution.not_ISP       (¬ Statement.ISP)
  + [anthropics/formal-math] isp-hilbert-spaces/Statement.lean::Statement.ISP     (existential submodule + ¬ FiniteDimensional)
  + [Mathlib]                Module.rank_lt_aleph0_iff + Cardinal.ofNat_lt_aleph0 (infinite-dim → cardinal rank ≥ 2)
  + [Ours]                   two_le_rank_of_not_finiteDimensional                 (rank-hypothesis transport)
  + [Ours]                   bridge_FCISP0_to_ISP                                 (ClosedInvariantSubspace ↔ existential Submodule)
  ═══════════════════════════════════════════════════════════════════════════════════▶
    refutation_FCISP0 : ¬ FCISP0   (kernel-verified refutation of FormalConjectures' ISP at u = 0)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Core counterexample refutation (`¬ Statement.ISP`) | [`anthropics/formal-math`](https://github.com/anthropics/formal-math) (`6bb031d7`) | [`isp-hilbert-spaces/Solution.lean#L22-L29`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L22-L29) (`Solution.not_ISP`) | Proves `¬ Statement.ISP` from the constructed operator on $\ell^2(\mathbb{N}, \mathbb{C})$ (`Minimal/Main.lean`) |
| Upstream ISP statement wrapper | [`anthropics/formal-math`](https://github.com/anthropics/formal-math) (`6bb031d7`) | [`isp-hilbert-spaces/Statement.lean#L27-L29`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Statement.lean#L27-L29) (`Statement.ISP`) | Defines `ISP` via existential `Submodule ℂ H` and `¬ FiniteDimensional ℂ H` |
| Cardinal rank characterization | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `Module.rank_lt_aleph0_iff`, `Cardinal.ofNat_lt_aleph0` | Converts `¬ FiniteDimensional ℂ H` to `(2 : Cardinal) ≤ Module.rank ℂ H` |
| Interface transport & refutation composition | **This repo** ([`Bridge_ISP_Refutation.lean`](./Bridge_ISP_Refutation.lean)) | `two_le_rank_of_not_finiteDimensional`, `bridge_FCISP0_to_ISP`, `refutation_FCISP0` | Transports `FCISP0` into `Statement.ISP` and composes with `Solution.not_ISP` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`anthropics/formal-math`, Apache-2.0):** The entire operator construction on $\ell^2(\mathbb{N}, \mathbb{C})$ and proof of `Solution.not_ISP` (`isp-hilbert-spaces/Minimal/`) are authored by `anthropics/formal-math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery:** Identified that `FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean` (still tagged `research open` with no link as of `2026-12-06`) is directly refuted by `Solution.not_ISP`, despite `Solution.not_ISP : ¬ ISP` being hidden behind a single opaque local wrapper `Statement.ISP` (completely invisible to surface-level lexical retrieval).
  2. **Dimension-Hypothesis Transport (`two_le_rank_of_not_finiteDimensional`):** Bridged Anthropic's `¬ FiniteDimensional ℂ H` hypothesis to `FormalConjectures`'s cardinal rank condition `(2 : Cardinal) ≤ Module.rank ℂ H`.
  3. **Structure-to-Existential & Invariance Transport (`bridge_FCISP0_to_ISP`):** Bridged `Nonempty (ClosedInvariantSubspace T)` (using `toSubspace.map T.toLinearMap ≤ toSubspace`) to Anthropic's existential submodule formulation (`∀ x ∈ M, T x ∈ M`) and composed with `Solution.not_ISP` to certify `¬ FCISP0`.
  4. **Independent Kernel & Axiom Certification:** Verified the closed refutation in Lean `v4.34.1` with zero `sorry`, zero custom axioms, and zero `native_decide`.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (Anthropic's pinned environment; target definitions ported verbatim from `formal-conjectures` `v4.33.1`)
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.ISPBridge.refutation_FCISP0' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```

`verify.sh` fetches the pinned `isp-hilbert-spaces` directory from `anthropics/formal-math` at SHA `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, downloads precompiled Mathlib `.olean` artifacts via `lake exe cache get`, builds `Solution`, and kernel-checks [`Bridge_ISP_Refutation.lean`](./Bridge_ISP_Refutation.lean).
