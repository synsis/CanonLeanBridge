# Certified Closure: Westzynthius's Large Prime Gaps Theorem (`CramerConjecture` & `Erdos5`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA (`e1528c85`) | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `CramerConjecture.cramer_conjecture.variants.westzynthius` | `research solved, AMS 11` (unlinked `sorry`) | [`FormalConjectures/Wikipedia/CramerConjecture.lean#L137-L140`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/CramerConjecture.lean#L137-L140) | `LeanHarvest.WestzynthiusBridge.cramer_westzynthius` |
| `Erdos5.erdos_5.variants.westzynthius` | `research solved, AMS 11` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/5.lean#L103-L105`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/5.lean#L103-L105) | `LeanHarvest.WestzynthiusBridge.erdos_5_westzynthius` |

Target definitions reproduced verbatim:
- `primeGap` — [`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean#L29`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean#L29)
- `normalizedGap` — [`FormalConjectures/ErdosProblems/5.lean#L59`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/5.lean#L59)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/NumberTheory/PrimeGaps/Main.lean::OAI.LargePrimeGaps.main
              (positive density c > 0 of 1-based indices m ∈ [1, N] with p_{m+1} - p_m > C · log p_m)
  + [Mathlib]     Nat.nth_strictMono, Real.log_le_log, strictMono_nat_of_lt_succ, Filter.tendsto_atTop_mono
  + [Ours]        oai_prime_succ_eq_nth   (1-based OAI.LargePrimeGaps.prime (k+1) = 0-based Nat.nth Nat.Prime k)
  + [Ours]        exists_large_gap_ge     (cardinality pigeonhole on Finset.Icc 1 K ⇒ arbitrarily large k ≥ K)
  + [Ours]        cramer_westzynthius     (frequently in Filter.atTop for all M : ℝ, handling M ≤ 0 via max M 1)
  + [Ours]        exists_normalizedGap_ge (k ≤ p_k ⇒ log k ≤ log p_k ⇒ C ≤ primeGap k / log k, no PNT needed)
  + [Ours]        erdos_5_westzynthius    (recursive StrictMono sequence tending to atTop)
  ═══════════════════════════════════════════════════════════════════════════════════════════════════════════▶
    CramerConjecture.cramer_conjecture.variants.westzynthius  &  Erdos5.erdos_5.variants.westzynthius
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Positive-density large prime gaps | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/NumberTheory/PrimeGaps/Main.lean#L161-L164`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/PrimeGaps/Main.lean#L161-L164) (`OAI.LargePrimeGaps.main`) | Supplies positive lower density of prime gaps exceeding `C · log p_m` |
| Off-by-one transport, cardinality extraction, `log k ≤ log p_k` bound & `StrictMono` sequence | **This bridge** ([`Bridge_Westzynthius.lean`](./Bridge_Westzynthius.lean)) | `oai_prime_succ_eq_nth`, `exists_large_gap_ge`, `cramer_westzynthius`, `exists_normalizedGap_ge`, `erdos_5_westzynthius` | Bridges 1-based density bound to both 0-based `Filter.atTop` frequency and `StrictMono` divergence to `+∞` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream credit:** The core positive-density large prime gap theorem `OAI.LargePrimeGaps.main` is entirely due to [`openai/math`](https://github.com/openai/math) (Apache-2.0, commit `231fff3d84657fd4e36282e32c099d048bbe6b68`).
- **Our contribution:** Cross-library discovery of two independent unlinked targets (`CramerConjecture` and `Erdos5`), 1-based ↔ 0-based prime index transport, pigeonhole extraction of arbitrarily large indices, elementary `log k ≤ log p_k` reduction avoiding the Prime Number Theorem, recursive `StrictMono` subsequence construction, and independent kernel + axiom verification.

---

## 4. Exact Kernel Certificate (`#print axioms`)

Verified in Lean `v4.34.1` (Mathlib `d13f23b7`), exit code `0`, zero warnings, zero errors:

```text
'LeanHarvest.WestzynthiusBridge.cramer_westzynthius' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.WestzynthiusBridge.erdos_5_westzynthius' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Reproducibility

```bash
./verify.sh
```
