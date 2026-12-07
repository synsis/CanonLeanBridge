# Certified Closure: Graver–Yackel Lower Bound for Erdős Problem #1013 (`Erdos1013.erdos_1013.variants.graver_yackel`)

## 1. Target Problem Solved

The target declaration is an unlinked `by sorry` theorem in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`:

| Target Declaration | Status Tag at Pinned SHA | Exact Source Link | Our Certified Theorem |
| :--- | :--- | :--- | :--- |
| `Erdos1013.erdos_1013.variants.graver_yackel` (Graver–Yackel 1968) | `research solved, AMS 5` (unlinked `sorry`) | [`ErdosProblems/1013.lean#L90-L93`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/1013.lean#L90-L93) | `LeanHarvest.Erdos1013GraverYackelBridge.erdos_1013_graver_yackel` |

Target definition reproduced byte-for-byte verbatim:
- `Erdos1013.h3 : ℕ → ℕ` — [`ErdosProblems/1013.lean#L44-L45`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/1013.lean#L44-L45)

---

## 2. Composition Sources (Which Lean Files Are Composed)

```text
[openai/math] OAI/Combinatorics/CliqueFree/Main.lean::logarithmic_independence_bound
              (r = 4, d ≥ 2, ℝ edge-count averageDegree)
  + [Mathlib] SimpleGraph.CliqueFree.mono, SimpleGraph.chromaticNumber_le_iff_colorable, Real.log / Real.sqrt
  + [Ours]    exists_triangleFree_chromaticNumber_eq (self-contained Mycielski construction certifying h3 k witness nonemptiness)
  + [Ours]    triangleFree_indepNum_lower            (all-density γ · √(m log m) ≤ G.indepNum for m ≥ 2)
  + [Ours]    triangleFree_chromaticNumber_upper     (two-phase Lyapunov greedy coloring Φ(m) = (2/β)√m ⇒ χ(G) ≤ C √(n / log n))
  + [Ours]    erdos_1013_graver_yackel               (sInf witness inversion ⇒ c · (log k / log(log k)) · k² ≤ h3 k)
  ═══════════════════════════════════════════════════════════════════════════════════════════════▶
    Erdos1013.erdos_1013.variants.graver_yackel   (byte-identical statement, kernel-verified)
```

| Component | Source Repository (Pinned SHA) | Exact File & Declaration | Role in Composition |
| :--- | :--- | :--- | :--- |
| Core dense `K_4`-free independence bound | [`openai/math`](https://github.com/openai/math) (`231fff3d`) | [`OAI/Combinatorics/CliqueFree/Main.lean#L22-L27`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CliqueFree/Main.lean#L22-L27) (`OAI.CliqueFreeLog.logarithmic_independence_bound`) | Supplies the logarithmic independence bound `c₀ · (m / d) · log d ≤ indepNum` for `K_4`-free (hence `K_3`-free) graphs with `d ≥ 2` |
| Mycielski construction, greedy Lyapunov coloring & inversion | **This repo** ([`Bridge_Erdos1013_GraverYackel.lean`](./Bridge_Erdos1013_GraverYackel.lean)) | `exists_triangleFree_chromaticNumber_eq`, `triangleFree_indepNum_lower`, `triangleFree_chromaticNumber_upper`, `erdos_1013_graver_yackel` | Certifies `h3 k` witness existence via Mycielski graphs, derives `χ(G) ≤ C √(n / log n)` via two-phase concave Lyapunov greedy coloring, and inverts on `h3 k` |

---

## 3. Our Contribution vs. Upstream Credit

- **Upstream Credit (`openai/math`, Apache-2.0):** The underlying dense `K_r`-free independence bound `logarithmic_independence_bound` (`OAI/Combinatorics/CliqueFree/`, 31 files) is authored by `openai/math`.
- **Our Contribution (`CanonLeanBridge`):**
  1. **Self-Contained Mycielski Construction (`exists_triangleFree_chromaticNumber_eq`):** Proved existence of triangle-free graphs with exact chromatic number `k` for all `k ≥ 2`, ensuring `Nat.sInf_mem` gives a genuine witness for `h3 k`.
  2. **All-Density Triangle-Free Independence Bound (`triangleFree_indepNum_lower`):** Combined `logarithmic_independence_bound 4`, neighborhood independence (`averageDegree G ≤ G.indepNum`), and `sparse_indepNum_ge` to obtain `γ · √(m · log m) ≤ G.indepNum` for all `m ≥ 2`.
  3. **Two-Phase Lyapunov Greedy Coloring & Inversion (`triangleFree_chromaticNumber_upper`, `erdos_1013_graver_yackel`):** Proved `χ(G) ≤ C · √(n / log n)` (`n ≥ 256`) and inverted on `n = h3 k` to close `erdos_1013.variants.graver_yackel`.
  4. **Independent Kernel & Axiom Certification:** Verified in Lean `v4.34.1` with exit code `0`, zero warnings/errors, and strictly standard axioms.

---

## 4. Verification Certificate

- **Lean Toolchain:** `leanprover/lean4:v4.34.1`
- **Mathlib Revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Kernel `#print axioms` Output:**
  ```text
  'LeanHarvest.Erdos1013GraverYackelBridge.erdos_1013_graver_yackel' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 5. How to Reproduce

```bash
./verify.sh
```
