# Certified Closure: Bose–Chowla Lower Bound for Erdős Problem #241 (`Erdos241.erdos_241.variants.lower_bound`)

## 1. Target Problem Solved

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos241.erdos_241.variants.lower_bound` (Bose–Chowla 1962) | `research solved, AMS 5` (unlinked `sorry`, 0 open PRs) | [`FormalConjectures/ErdosProblems/241.lean#L73-L76`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/241.lean#L73-L76) | `LeanHarvest.Erdos241LowerBoundBridge.erdos_241_lower_bound` |

Target definition reproduced verbatim:
- `Erdos241.f` — [`FormalConjectures/ErdosProblems/241.lean#L47-L54`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/241.lean#L47-L54)

---

## 2. Composition Diagram & Sources

```text
[formal-papers-2021] arxiv/2104.12711::Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow
                     (h = 3: (1 : EReal) ≤ liminf (maxSidonCard 3 N / N^(1/3)))
  + [PaperLib]       Set.IsAddSidonOfOrder (PaperLib.Combinatorics.Additive.HigherSidon)
  + [Ours]           maxSidonCard_le_f       (transports integer B_r[1]-sets in {1..N} via Int.toNat
                     and Sym ℤ r lifting to prove maxSidonCard r N ≤ Erdos241.f N r)
  + [Ours]           erdos_241_lower_bound   (defines ε N := min 0 (f N 3 / N^(1/3) - 1), yielding
                     ε =o[atTop] 1 and (1 + ε N) * N^(1/3) ≤ f N 3 for all N ≥ 1)
  ═══════════════════════════════════════════════════════════════════════════════════════▶
    Erdos241.erdos_241.variants.lower_bound  (kernel-verified, zero sorry, standard axioms)
```

| Component | Source Repository | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Bose–Chowla asymptotic lower bound for `B_h`-sets | [`google-deepmind/formal-papers-2021`](https://github.com/google-deepmind/formal-papers-2021) (`arxiv/2104.12711`, Melvyn B. Nathanson) | [`Papers/arxiv_2104_12711/BoseChowla.lean`](https://github.com/google-deepmind/formal-papers-2021/blob/main/arxiv/2104.12711/Papers/arxiv_2104_12711/BoseChowla.lean) (`one_le_liminf_maxSidonCard_div_rpow`) | Supplies `(1 : EReal) ≤ liminf (maxSidonCard h N / N^(1/h))` for all `h ≥ 2` |
| `ℤ`-to-`ℕ` `B_r`-set transport & `o(1)` error conversion | **This bridge** ([`Bridge_Erdos241_LowerBound.lean`](./Bridge_Erdos241_LowerBound.lean)) | `maxSidonCard_le_f`, `erdos_241_lower_bound` | Bridges `maxSidonCard 3 N` (defined over `Finset ℤ` + `Sym ℤ 3`) to `Erdos241.f N 3` (defined over `Finset ℕ` + `Multiset ℕ`) and converts the `EReal` `liminf` into `∃ ε =o[atTop] 1` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`google-deepmind/formal-papers-2021`, Apache-2.0):** The formalization of Bose–Chowla's finite-field construction and prime-gap asymptotic `one_le_liminf_maxSidonCard_div_rpow` (`arxiv/2104.12711`, 5 files, built on `PaperLib`) is authored by `google-deepmind/formal-papers-2021`.
- **Our Contribution:**
  1. **Exact `B_r`-Set Definition Bridge (`maxSidonCard_le_f`):** Proved `maxSidonCard r N ≤ Erdos241.f N r` by projecting `Finset ℤ` subsets of `[1, N]` onto `Finset ℕ` via `Int.toNat` and lifting equal-sum `r`-element multisets back to `Sym ℤ r`.
  2. **Clean `liminf` → `1 + o(1)` Transfer (`erdos_241_lower_bound`):** Constructed `ε N := min 0 ((f N 3 : ℝ) / N^(1/3) - 1)` to satisfy both `ε =o[atTop] 1` (via `Filter.eventually_lt_of_lt_liminf`) and `(1 + ε N) * N^(1/3) ≤ f N 3` for all `N ≥ 1`, kernel-verified in Lean `v4.36.0` with zero warnings and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **Command:** `LEAN_PATH="/dev/shm/w4_s1_erdos241/.lake/build/lib/lean:/dev/shm/fp_v4360_packages/*/.lake/build/lib/lean" lean Bridge_Erdos241_LowerBound.lean` (exit code `0`, zero warnings/errors)
- **Exact `#print axioms` Output:**

```text
'LeanHarvest.Erdos241LowerBoundBridge.erdos_241_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
