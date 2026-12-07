# Certified Proof: Katz–Tardos Pinned Distance Bound (`Erdos604.erdos_604.variants.katz_tardos`)

## 1. Target Problem Proved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos604.erdos_604.variants.katz_tardos` | `research solved, AMS 52` (unlinked `sorry`) | [`ErdosProblems/604.lean#L117-L121`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/604.lean#L117-L121) | `LeanHarvest.Erdos604KatzTardosBridge.erdos_604_variants_katz_tardos` |

Target definitions reproduced byte-for-byte verbatim:
- `distinctDistancesFrom` — [`FormalConjecturesForMathlib/Geometry/Metric.lean#L61-L62`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Geometry/Metric.lean#L61-L62)
- `Erdos604.pinnedDistinctDistances` — [`ErdosProblems/604.lean#L65-L66`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/604.lean#L65-L66)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Geometry/PinnedDistances/Main.lean::main + Pins.lean::exists_pin_eventually
              (∀ ε > 0, ∀ᶠ n in atTop, ∀ P : Finset Plane, P.card = n →
               ∃ x ∈ P, (P.card : ℝ) ^ (1 - ε) ≤ ((distances P x).card : ℝ))
  + [Mathlib] Nat.sInf_mem, Finset.exists_card_eq, Finset.le_sup,
              Real.exp_one_lt_d9, Real.rpow_le_rpow_of_exponent_le
  + [Ours]    erdos_604_weak_pinned          (OAI.WeakPinned.distances → distinctDistancesFrom → sInf)
  + [Ours]    katz_tardos_const_lt_one       ((48 - 14e)/(55 - 16e) < 1)
  + [Ours]    erdos_604_variants_katz_tardos (specializes δ = 1 - c > 0 via rpow monotonicity)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Erdos604.erdos_604.variants.katz_tardos   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Weak pinned planar distance theorem | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Geometry/PinnedDistances/Main.lean#L29`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/Main.lean#L29) & [`Pins.lean#L199`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/PinnedDistances/Pins.lean#L199) | Proves every large `n`-point planar set has a pin with `≥ n^(1 - ε)` distinct nonzero distances (48-file self-contained slice, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`) |
| Infimum, `e` bound & `rpow` monotonicity | [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`d13f23b7`) | `Nat.sInf_mem`, `Finset.exists_card_eq`, `Real.exp_one_lt_d9`, `Real.rpow_le_rpow_of_exponent_le` | Realizes `sInf` and certifies `(48 - 14e)/(55 - 16e) < 1` |
| Cross-repo transport & Katz–Tardos specialization | **This repo** ([`Bridge_Erdos604_KatzTardos.lean`](./Bridge_Erdos604_KatzTardos.lean)) | `erdos_604_weak_pinned`, `katz_tardos_const_lt_one`, `erdos_604_variants_katz_tardos` | Transports `exists_pin_eventually` to `pinnedDistinctDistances n` and derives the Katz–Tardos bound |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The entire proof of the weak pinned planar distance theorem (`OAI/Geometry/PinnedDistances/`, 48 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Unlinked Cross-Library Discovery:** Connected `Erdos604.erdos_604.variants.katz_tardos` to `OAI.WeakPinned.exists_pin_eventually`.
  2. **Interface Transport & Real-Analytic Bound:** Bridged `OAI.WeakPinned.distances` to `distinctDistancesFrom` and `sInf`-defined `pinnedDistinctDistances`, certified `(48 - 14e)/(55 - 16e) < 1`, and proved the Katz–Tardos bound.
  3. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos604KatzTardosBridge.erdos_604_weak_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos604KatzTardosBridge.erdos_604_variants_katz_tardos' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
