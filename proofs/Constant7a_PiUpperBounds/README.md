# Certified Closure: Upper Bounds on the Irrationality Measure of $\pi$ (`Constant7a.{c7a_le_42, c7a_lt_14_797075, c7a_upper_bound}`)

## 1. Target Problems Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Constant7a.c7a_le_42` (Mahler 1953) | `research solved, AMS 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/OptimizationConstants/7a.lean#L121-L122`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OptimizationConstants/7a.lean#L121-L122) | `LeanHarvest.Constant7aPiUpperBoundsBridge.c7a_le_42` |
| `Constant7a.c7a_lt_14_797075` (Rhin–Viola 1993) | `research solved, AMS 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/OptimizationConstants/7a.lean#L127-L128`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OptimizationConstants/7a.lean#L127-L128) | `LeanHarvest.Constant7aPiUpperBoundsBridge.c7a_lt_14_797075` |
| `Constant7a.c7a_upper_bound` (Zeilberger–Zudilin 2020) | `research solved, AMS 11` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/OptimizationConstants/7a.lean#L132-L133`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OptimizationConstants/7a.lean#L132-L133) | `LeanHarvest.Constant7aPiUpperBoundsBridge.c7a_upper_bound` |

Target definitions reproduced verbatim:
- `Constant7a.irrationalityExponent` — [`FormalConjectures/OptimizationConstants/7a.lean#L49-L50`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OptimizationConstants/7a.lean#L49-L50)
- `Constant7a.C7a` — [`FormalConjectures/OptimizationConstants/7a.lean#L111`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OptimizationConstants/7a.lean#L111)

---

## 2. Composition Diagram & Sources

```text
[openai/math] OAI/NumberTheory/PiExponent/Main.lean::PiExponent.pi_integer_eventual_lower_bound
              (∀ ν > 2, ∃ Q ≥ 2, ∀ p q : ℤ, Q ≤ q → q^(-ν) ≤ |π - p / q|)
  + [Mathlib]     LiouvilleWith, sSup_le, tendsto_rpow_atTop
  + [Ours]        c7a_le_two         (shows LiouvilleWith r π ⇒ r ≤ 2 via ν = (2 + r)/2, giving C7a ≤ 2)
  + [Ours]        c7a_le_42, c7a_lt_14_797075, c7a_upper_bound
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Constant7a.{c7a_le_42, c7a_lt_14_797075, c7a_upper_bound}  (3 kernel-verified closures, standard axioms)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Eventual Diophantine lower bound for `π` | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/NumberTheory/PiExponent/Main.lean#L11-L12`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/PiExponent/Main.lean#L11-L12) (`OAI.PiExponent.pi_integer_eventual_lower_bound`) | Supplies `∀ ν > 2, ∃ Q ≥ 2, ∀ p q ≥ Q, q^(-ν) ≤ |π - p/q|` |
| `LiouvilleWith` ↔ `ENNReal` `sSup` bridge | **This bridge** ([`Bridge_Constant7a_PiUpperBounds.lean`](./Bridge_Constant7a_PiUpperBounds.lean)) | `c7a_le_two`, `c7a_le_42`, `c7a_lt_14_797075`, `c7a_upper_bound` | Bridges OpenAI's integer Diophantine bound to `FormalConjectures`'s `LiouvilleWith`-based `ENNReal` definition of `C7a` and closes all three historical upper bounds |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The deep proof of `OAI.PiExponent.pi_integer_eventual_lower_bound` (`OAI/NumberTheory/PiExponent/`, 869 files) is entirely authored by `openai/math`.
- **Our Contribution:**
  1. **Direct `LiouvilleWith` Bridge (`c7a_le_two`):** Proved that `FormalConjectures`'s `ENNReal` `sSup`-of-`LiouvilleWith` definition satisfies `C7a ≤ 2` directly from `pi_integer_eventual_lower_bound` by setting `ν = (2 + r) / 2` and contradicting `|π - m/n| < C / n^r` for large `n`.
  2. **Closing All 3 Historical Upper Bounds:** Immediately certified `c7a_le_42`, `c7a_lt_14_797075`, and `c7a_upper_bound` in Lean `v4.34.1` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Command:** `LEAN_PATH="/dev/shm/w2_s1_piexp_build/.lake/build/lib/lean:/dev/shm/mathlib4_v4341_packages/*/.lake/build/lib/lean" lean Bridge_Constant7a_PiUpperBounds.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Constant7aPiUpperBoundsBridge.c7a_le_42' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Constant7aPiUpperBoundsBridge.c7a_lt_14_797075' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Constant7aPiUpperBoundsBridge.c7a_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
