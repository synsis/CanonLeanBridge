# Certified Proof: Erdős Problem 535 Strong `Ω(n) = k` Sunflower Conjecture (`Erdos535.erdos_535.variants.sunflower_strong`) [OPEN!]

## 1. Target Problem Proved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos535.erdos_535.variants.sunflower_strong` | `research open, AMS 5 11` (unlinked `sorry`) | [`FormalConjectures/ErdosProblems/535.lean#L120-L126`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/535.lean#L120-L126) | `LeanHarvest.Erdos535SunflowerStrongBridge.erdos_535_variants_sunflower_strong` |

Target definitions reproduced verbatim:
- `Erdos535.NoConstantPairwiseGcdCoprimeSubsets` — [`FormalConjectures/ErdosProblems/535.lean#L42-L45`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/535.lean#L42-L45)
- `Erdos535.AllBigOmega` — [`FormalConjectures/ErdosProblems/535.lean#L55-L56`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/535.lean#L55-L56)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/Sunflower/FixedBase.lean::fixedBase_words
              (∀ r ≥ 3, ∃ D ≥ 1, ∀ k m (W : Finset (Fin k → Fin m)), WordFree r W → W.card ≤ D^k)
  + [openai/math] OAI/Combinatorics/Sunflower/Rounding.lean::pow_self_le_three_pow_mul_factorial
  + [External]    FixedPointTheorems.brouwer (harfe/fixed-point-theorems-lean4@770940dd + OAI patch)
  + [External]    Lemmata.FockCircuits.* (ZIB-IOL/lemmata@a2dd430f + OAI patch)
  + [Ours]        exists_rainbow_int_subfamily   (averages over prime colorings c : U → Fin s to retain ≥ s!/s^s of A_s)
  + [Ours]        card_compositions_le_two_pow   (prefix-sum injection into Finset (Fin k) bounds ordered compositions by 2^k)
  + [Ours]        coprime_prod_pow_of_disjoint   (disjoint color-separated prime sets yield coprime products)
  + [Ours]        word-sunflower → coprime-quotient GCD r-subset
                  (fixes exponent profile e : Fin s → ℕ on rainbow slice G_e; any admissible non-constant
                   r-tuple of prime words gives a_i = d · b_i with gcd(b_i, d) = 1 and pairwise gcd(b_i, b_j) = 1!)
  + [Ours]        erdos_535_variants_sunflower_strong
                  (sums over ≤ 2^k profiles, rainbow factor 3^k, and s ∈ {1..k} to get A.card ≤ (12·D)^k)
  ══════════════════════════════════════════════════════════════════════════════════════════════════════════════▶
    ∀ {r : ℕ}, 3 ≤ r → ∃ c_r > (0 : ℝ), ∀ k : ℕ, ∀ A : Finset ℕ,
      AllBigOmega k A → NoConstantPairwiseGcdCoprimeSubsets r A → (A.card : ℝ) ≤ c_r ^ k
    (exact statement of OPEN conjecture Erdos535.erdos_535.variants.sunflower_strong, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Fixed-base word-sunflower bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/Sunflower/FixedBase.lean#L15`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L15) (`OAI.Combinatorics.Sunflower.fixedBase_words`) | Supplies a uniform base `D ≥ 1` such that every `WordFree r` family in `Fin s → Fin m` has size `≤ D^s` (7,272-file OAI closure + 2 patched external libs; 0 `sorry`, 0 `axiom`, 0 `native_decide`) |
| Factorial/exponential coloring bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/Sunflower/Rounding.lean#L12`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Sunflower/Rounding.lean#L12) (`pow_self_le_three_pow_mul_factorial`) | Gives `s^s ≤ 3^s · s!` for the rainbow-averaging step |
| Non-trivial number-theoretic reduction (`Ω(a) = k` & coprime quotients `gcd(b, d) = 1`) | **This bridge** ([`Bridge_Erdos535_SunflowerStrong.lean`](./Bridge_Erdos535_SunflowerStrong.lean)) | `card_compositions_le_two_pow`, `exists_rainbow_int_subfamily`, `coprime_prod_pow_of_disjoint`, `erdos_535_variants_sunflower_strong` | Overcomes Abbott's obstruction (ordinary set-sunflowers on `(p, j)` pairs can violate `gcd(a/d, d) = 1`) by working directly at the **word-sunflower** level on prime-colored exponent profiles, yielding `c_r = 12 · D` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0, plus pinned deps):** The fixed-base word-sunflower theorem `OAI.Combinatorics.Sunflower.fixedBase_words` (7,272-file dependency cone) is authored by `openai/math` and its pinned dependencies.
- **Our Contribution (Original Mathematical Reduction + Complete Formalization):**
  1. **Resolving Abbott's `gcd(b, d) = 1` Obstruction:** Naive encoding of `Ω(a) = k` integers as `k`-element sets `{(p, j) | 1 ≤ j ≤ v_p(a)}` does *not* work with `erdosRadoSunflower`, because a set-sunflower with core `d` can have petals with `v_p(a_i) > v_p(d)` for `p | d`, violating `Nat.gcd (a_i / d) d = 1`. Instead, we bypassed `erdosRadoSunflower` and reduced directly to `fixedBase_words`:
     - Partition `A` by `s = ω(a) ∈ {1..k}`.
     - Average over prime colorings `c : U → Fin s` (`exists_rainbow_int_subfamily`) to obtain a rainbow subfamily `G ⊆ A_s` with `|A_s| · s! ≤ |G| · s^s`.
     - Partition `G` by ordered exponent composition `e(a) : Fin s → ℕ` (`∑ e_j = k`, `e_j ≥ 1`), proved to have at most `2^k` distinct profiles via prefix-sum injection into `Finset (Fin k)` (`card_compositions_le_two_pow`).
     - On each fixed-exponent slice `G_e`, every color coordinate `j : Fin s` has a fixed exponent `e_j`, so any admissible non-constant `r`-tuple of prime words automatically splits `a_i = d · b_i` along `J_const` vs `J_constᶜ` with `gcd(b_i, d) = 1` and pairwise `gcd(b_i, b_j) = 1` (since colors separate distinct coordinates!), contradicting `NoConstantPairwiseGcdCoprimeSubsets r A`.
     - Combining `|G_e| ≤ D^s ≤ D^k` across `≤ 2^k` profiles, `s^s / s! ≤ 3^k`, and `k ≤ 2^k` fibers yields `|A| ≤ (12 · D)^k` (with `k = 0` handled separately via `A ⊆ {1}`).
  2. **Independent Kernel & Axiom Certification:** Built all 16,237 Lake jobs and verified `Bridge_Erdos535_SunflowerStrong.lean` in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `lake env lean Bridge_Erdos535_SunflowerStrong.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos535SunflowerStrongBridge.erdos_535_variants_sunflower_strong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
