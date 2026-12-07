# Certified Closure: Lower Bound for $K_k$-Free Chromatic Number ($k \ge 5$) in Erdős Problem #920 (`Erdos920.erdos_920.variants.lower_bound_k_ge_5`)

## 1. Target Problem Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos920.erdos_920.variants.lower_bound_k_ge_5` | `research solved, AMS 5` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/ErdosProblems/920.lean#L97-L100`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/920.lean#L97-L100) | `LeanHarvest.Erdos920LowerBoundBridge.erdos_920_lower_bound_k_ge_5` |

Target definitions/notations reproduced verbatim:
- `≫` notation — [`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean#L24`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean#L24)
- `Erdos920.f` — [`FormalConjectures/ErdosProblems/920.lean#L47-L48`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/920.lean#L47-L48)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/Combinatorics/RamseyFive/Main.lean::SharpRamseyFive.main   (k = 5: R(5, t) ≥ t^4 / (log t)^(3+ε))
            + OAI/Combinatorics/SharpRamsey/Main.lean::SharpLogRamsey.main   (k ≥ 6: R(k, t) ≥ t^(k-1) / (log t)^(k-2+ε))
  + [Mathlib]     isLittleO_log_rpow_rpow_atTop, Nat.sInf_le, Finset.exists_subset_card_eq, le_csSup
  + [Ours]        exists_cliqueFree_indepNum_lt_of_ramsey  (unifies k = 5 and k ≥ 6 at ε = 1:
                  n < t^(k-1) / (log t)^(k-1) ⇒ ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ G.indepNum < t)
  + [Ours]        card_le_mul_indepNum_of_colorable + chromaticNumber_toNat_le_f
                  (color-class pigeonhole n ≤ χ(G) · α(G) and BddAbove-certified le_csSup ⇒ n / t ≤ f k n)
  + [Ours]        erdos_920_lower_bound_k_ge_5             (t = ⌈n^(1/(k-1)) (log n)^2⌉₊ gives explicit c = 2)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Erdos920.erdos_920.variants.lower_bound_k_ge_5  (kernel-verified for all k ≥ 5, standard axioms)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Sharp off-diagonal Ramsey lower bound for `k = 5` | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/RamseyFive/Main.lean#L27-L28`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/RamseyFive/Main.lean#L27-L28) (`OAI.SharpRamseyFive.main`) | Supplies `t^4 / (log t)^(3 + ε) ≤ ramsey 5 t` |
| Sharp off-diagonal Ramsey lower bound for `k ≥ 6` | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/SharpRamsey/Main.lean#L12-L13`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SharpRamsey/Main.lean#L12-L13) (`OAI.SharpLogRamsey.main`) | Supplies `t^(k - 1) / (log t)^(k - 2 + ε) ≤ ramsey k t` for all `k ≥ 6` |
| Unified `k ≥ 5` Ramsey-to-chromatic transfer | **This bridge** ([`Bridge_Erdos920_LowerBound.lean`](./Bridge_Erdos920_LowerBound.lean)) | `exists_cliqueFree_indepNum_lt_of_ramsey`, `chromaticNumber_toNat_le_f`, `erdos_920_lower_bound_k_ge_5` | Unifies `RamseyFive` (`k = 5`) and `SharpRamsey` (`k ≥ 6`), converts `n < ramsey k t` into `G.CliqueFree k ∧ G.indepNum < t`, and applies color-class pigeonhole at `t = ⌈n^(1/(k-1)) (log n)^2⌉₊` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The deep probabilistic/combinatorial off-diagonal Ramsey lower bounds `OAI.SharpRamseyFive.main` (`OAI/Combinatorics/RamseyFive/`, 482 files) and `OAI.SharpLogRamsey.main` (`OAI/Combinatorics/SharpRamsey/`, 408 files; 858 union files) are entirely authored by `openai/math`.
- **Our Contribution:**
  1. **Cross-Project Unification (`k = 5` + `k ≥ 6`):** Identified that `SharpRamsey.main` requires `6 ≤ s` while `RamseyFive.main` proves `s = 5`, and unified both distinct Ramsey definitions (`Gᶜ.IsNClique t B` vs `G.IsNIndepSet t B`) into a single witness theorem for all `k ≥ 5`.
  2. **Ramsey-to-Chromatic Transfer & Scale Inversion (`erdos_920_lower_bound_k_ge_5`):** Proved `G.chromaticNumber.toNat ≤ f k n` via `le_csSup`, applied color-class pigeonhole `n ≤ χ(G) · α(G)`, and inverted the Ramsey bound at `t = ⌈n^(1/(k-1)) (log n)^2⌉₊` to establish `f k n ≫ n^(1 - 1/(k-1)) / (log n)^2` with explicit `c = 2`, kernel-verified in Lean `v4.34.1` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `LEAN_PATH="/dev/shm/w2_s1_sharpramsey_build/.lake/build/lib/lean:/dev/shm/mathlib4_v4341_packages/*/.lake/build/lib/lean" lean Bridge_Erdos920_LowerBound.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos920LowerBoundBridge.erdos_920_lower_bound_k_ge_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
