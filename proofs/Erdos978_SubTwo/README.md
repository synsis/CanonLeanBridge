# Certified Closure: Browning's Power-Free Polynomial Variant for Erdős Problem #978 (`Erdos978.erdos_978.variants.sub_two`)

## 1. Target Problem Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos978.erdos_978.variants.sub_two` (Browning 2011) | `research solved, AMS 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/ErdosProblems/978.lean#L63-L66`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/978.lean#L63-L66) | `LeanHarvest.Erdos978SubTwoBridge.erdos_978_sub_two` |

Target definition reproduced verbatim:
- `Powerfree` — [`FormalConjecturesForMathlib/Algebra/Powerfree.lean#L28-L29`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Algebra/Powerfree.lean#L28-L29)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/NumberTheory/PowerFree/HighDegree.lean::QuarticPowerFree.density_ge_nine
              (Irreducible f_ℚ, 9 ≤ f.natDegree, LocallyAdmissible f (d - 2) ⇒ DensityStatement f (d - 2))
  + [Mathlib]     Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (Gauss's lemma),
                  Polynomial.sub_dvd_eval_sub, Nat.exists_prime_and_dvd
  + [Ours]        irreducible_map_rat                  (Irreducible f in ℤ[X] + deg > 0 ⇒ primitive ⇒ Irreducible f_ℚ)
  + [Ours]        locallyAdmissible_of_no_fixed_divisor (witness n reduces mod p^(d-2) ⇒ rho f (p^(d-2)) < p^(d-2))
  + [Ours]        powerfree_of_oai_powerFree           (OAI prime-power-free ⇒ FormalConjectures monoid Powerfree)
  + [Ours]        erdos_978_sub_two                    (positive density c > 0 + count - c·X = o(X) ⇒ Infinite)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Erdos978.erdos_978.variants.sub_two  (kernel-verified, zero sorry, standard axioms)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Positive-density theorem for degree `≥ 9` polynomials | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/NumberTheory/PowerFree/HighDegree.lean#L285-L288`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/PowerFree/HighDegree.lean#L285-L288) (`OAI.QuarticPowerFree.density_ge_nine`) | Supplies `DensityStatement f (f.natDegree - 2)` directly for `9 ≤ f.natDegree` (32-file closure) |
| Gauss-lemma primitivity, modular admissibility & `Powerfree` transport | **This bridge** ([`Bridge_Erdos978_SubTwo.lean`](./Bridge_Erdos978_SubTwo.lean)) | `irreducible_map_rat`, `locallyAdmissible_of_no_fixed_divisor`, `powerfree_of_oai_powerFree`, `erdos_978_sub_two` | Bridges `ℤ[X]` irreducibility, prime-power non-divisibility, and monoid `Powerfree` to `OAI.QuarticPowerFree.density_ge_nine` and deduces infinitude |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The deep analytic/algebraic number theory proof of `density_ge_nine` (`OAI/NumberTheory/PowerFree/`, 32-file closure of `HighDegree.lean`) is entirely authored by `openai/math`.
- **Our Contribution:**
  1. **Gauss-Lemma Bridge (`irreducible_map_rat`):** Proved that any irreducible polynomial `f ∈ ℤ[X]` of positive degree is primitive (`IsPrimitive`), hence irreducible over `ℚ[X]`, without needing the unstated `0 < f.leadingCoeff` or `f.natDegree ≠ 2^l` hypotheses.
  2. **Modular Admissibility & `Powerfree` Equivalence (`locallyAdmissible_of_no_fixed_divisor`, `powerfree_of_oai_powerFree`):** Reduced the `∀ p, p.Prime → ∃ n, ¬ p^(k-2) ∣ f(n)` hypothesis to `LocallyAdmissible f (k - 2)` via `Polynomial.sub_dvd_eval_sub`, and proved `OAI.QuarticPowerFree.PowerFree` implies `FormalConjectures`'s monoid `Powerfree`.
  3. **Infinitude Deduction & Kernel Certification (`erdos_978_sub_two`):** Derived infinitude directly from `0 < densityConstant` and the `o(X)` remainder estimate in `DensityStatement`, kernel-verified in Lean `v4.34.1` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `LEAN_PATH="/dev/shm/w2_s1_powerfree_build/.lake/build/lib/lean:/dev/shm/mathlib4_v4341_packages/*/.lake/build/lib/lean" lean Bridge_Erdos978_SubTwo.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos978SubTwoBridge.erdos_978_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```
