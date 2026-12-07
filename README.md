# CanonLeanBridge

**Certified Cross-Library Proof Bridges for Formal Mathematics in Lean 4.**

`CanonLeanBridge` collects self-contained, Lean 4 kernel-verified interface transport proofs and refutations connecting independently formalized frontier proof libraries (such as [`openai/math`](https://github.com/openai/math) and [`anthropics/formal-math`](https://github.com/anthropics/formal-math)) with Mathlib lemmas to close or refute previously unlinked targets in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Every folder under `proofs/` explicitly documents:
1. **Exact Target(s):** Commit SHA, file/line links, and status tag in `formal-conjectures`.
2. **Exact Composition Sources:** Which specific external `.lean` files, theorems, and definitions are composed together.
3. **Our Contribution vs. Upstream Credit:** Clear separation between upstream mathematical proofs (credited with exact SHAs & Apache-2.0 licenses) and our cross-library discovery, definition/interface transport, missing edge-case proofs, derived variants, and independent kernel/axiom verification.
4. **Reproducible Kernel Certificate:** `#print axioms` strictly $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ (zero `sorryAx`, zero custom `axiom`, zero `native_decide`) plus one-command `./verify.sh`.

---

## Certified Proofs & Refutations

**Current certified count:** **4 problem families / 8 certified theorems** (`3 research open` + `5 research solved`, all kernel-verified in Lean `v4.34.1` with strictly `[propext, Classical.choice, Quot.sound]`).

| Folder | Target (`google-deepmind/formal-conjectures`, `e1528c85`) | Upstream Lean Source(s) Composed | What We Discovered & Added (Our Bridge Contribution) | Outcome & Axioms (`v4.34.1`) |
| :--- | :--- | :--- | :--- | :--- |
| [`proofs/BarkerSequenceEven`](./proofs/BarkerSequenceEven/) | [`Arxiv/2104.00502/BarkerSequence.lean#L74-L77`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean#L74-L77): `barker_conjecture.variants.even` (`research solved`, unlinked `sorry`) | [`openai/math` `Barker/Main.lean#L64`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/Barker/Main.lean#L64) + [`CirculantHadamard/Main.lean#L21`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/CirculantHadamard/Main.lean#L21) + Mathlib (`List.zipWith`, `List.ofFn`) | Discovered unlinked even-length Barker theorem; proved exact `List ℤ` (`zipWith`/`drop`) ↔ `Fin n → ℤ` (`Finset.sum`) representation equivalence ([PR #9405](https://github.com/google-deepmind/formal-conjectures/pull/9405)) | **Certified Closure (1 theorem)** · `[propext, Classical.choice, Quot.sound]` |
| [`proofs/Erdos802`](./proofs/Erdos802/) | [`ErdosProblems/802.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/802.lean): `erdos_802` (`research open`) + `.r_eq_three`, `.aeks`, `.shearer`, `.alon` (4 `research solved` `sorry` — 5/5 file closure) | [`openai/math` `CliqueFree/Main.lean#L22-L27`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CliqueFree/Main.lean#L22-L27) + [`Model.lean#L7-L9`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/CliqueFree/Model.lean#L7-L9) + Mathlib (`sum_degrees_eq_twice_card_edges`, `CliqueFree.mono`) | Discovered unlinked match; proved `ℚ` degree-sum ↔ `ℝ` edge-count `averageDegree` equivalence; proved missing `r < 4` & sparse `d < 2` (`n/8` independent set) regimes; proved local `(r-2)`-colorable → `CliqueFree r` reduction + all 4 classical variants | **Certified Closure (5 theorems)** · `[propext, Classical.choice, Quot.sound]` |
| [`proofs/Erdos174_GrahamRefutation`](./proofs/Erdos174_GrahamRefutation/) | [`ErdosProblems/174.lean#L97-L99`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/ErdosProblems/174.lean#L97-L99): `erdos_174.variants.graham` (`research open`) | [`openai/math` `SphericalRamsey/Main.lean#L23`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SphericalRamsey/Main.lean#L23) + [`Model.lean#L37-L62`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/SphericalRamsey/Model.lean#L37-L62) + Mathlib (`Congruent`, `Cospherical`) | Discovered unlinked open conjecture refutation; transported `Congruent ↔ Isometry`, `Metric.sphere → Cospherical`, `Set.range → Finite`; proved missing `d = 0` subsingleton case | **Certified Refutation (1 theorem)** · `[propext, Classical.choice, Quot.sound]` |
| [`proofs/ISP_Refutation`](./proofs/ISP_Refutation/) | [`Wikipedia/InvariantSubspaceProblem.lean#L35-L51`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean#L35-L51): `Invariant_subspace_problem` (`research open`, `u = 0`) | [`anthropics/formal-math` `isp-hilbert-spaces/Solution.lean#L22-L29`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L22-L29) + [`Statement.lean#L27-L29`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Statement.lean#L27-L29) + Mathlib (`Module.rank_lt_aleph0_iff`) | Discovered unlinked refutation hidden behind opaque wrapper `Statement.ISP`; bridged `¬ FiniteDimensional → 2 ≤ Module.rank` and `ClosedInvariantSubspace ↔` existential invariant `Submodule` to certify `¬ FCISP0` | **Certified Refutation (`u = 0`, 1 theorem)** · `[propext, Classical.choice, Quot.sound]` |

> **Environment Note:** All certificates above are kernel-checked in Lean `v4.34.1` (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), matching the pinned upstream proof environments, with target definitions and theorem statements reproduced verbatim from `google-deepmind/formal-conjectures` at SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7` (`v4.33.1`).

---

## Repository Layout

```text
CanonLeanBridge/
├── README.md                  # Master catalog, composition summary, and certificates
├── LICENSE                    # Apache-2.0
├── proofs/
│   ├── BarkerSequenceEven/        # Certified closure of even-length Barker sequences (barker_conjecture.variants.even)
│   ├── Erdos802/                  # Certified closure of Erdos #802 + 3 variants (AKS, AEKS, Shearer)
│   ├── Erdos174_GrahamRefutation/ # Certified refutation of Graham's open spherical Ramsey conjecture
│   └── ISP_Refutation/            # Certified refutation of Invariant_subspace_problem (universe 0)
└── scripts/
    └── audit_axioms.py        # Static & axiom allowlist audit script
```

## Verification & Audit

```bash
python3 scripts/audit_axioms.py
cd proofs/Erdos802 && ./verify.sh
cd proofs/ISP_Refutation && ./verify.sh
```

## Attribution & License

Licensed under [Apache-2.0](./LICENSE). Core upstream proofs remain copyright their respective authors under Apache-2.0 (`openai/math`, `anthropics/formal-math`) and target formal statements under Apache-2.0 (`google-deepmind/formal-conjectures`).
