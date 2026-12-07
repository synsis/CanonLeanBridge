# Green5_GowersSL2 — Verified Bridge Summary

## Target
- **File**: `FormalConjectures/GreensOpenProblems/5.lean`
- **Theorem**: `Green5.green_5.variants.gowers_sl_two` (`@[category research solved, AMS 5 20]`)
- **Statement**: There exists $C > 0$ such that for every prime $p$ and every product-free subset $S \subseteq \mathrm{SL}_2(\mathbb{F}_p)$, $|S| \le C \cdot |\mathrm{SL}_2(\mathbb{F}_p)|^{8/9}$.
- **Open PR Check**: 0 open PRs on `google-deepmind/formal-conjectures` (`gh pr list --state open --search` for `"gowers_sl_two"`, `"ProductFree"`, `"green_5"` confirmed zero competing PRs on `Green5.green_5.variants.gowers_sl_two`).

## Upstream Source
- **Repository**: `google-deepmind/formal-papers` (`PaperLib`, rev `v4.36.0`)
- **Imported Module**: `PaperLib.GroupTheory.Finite.QuasirandomConvolution`
- **Upstream Theorem Used**:
  - `PaperLib.Matrix.SpecialLinearGroup.mul_mul_eq_univ_of_ncard_gt`: for any finite field $k$ and $A, B, C \subseteq \mathrm{SL}_2(k)$ with $|\mathrm{SL}_2(k)|^3 < \lfloor(|k| - 1)/2\rfloor |A||B||C|$, one has $A \cdot B \cdot C = \mathrm{SL}_2(k)$ (via Gowers's convolution mixing inequality and Frobenius's representation bound $\mathrm{minDim}(\mathrm{SL}_2(k)) \ge \lfloor(|k|-1)/2\rfloor$).

## Bridge Proof Sketch
1. Prove the elementary cardinality bound $|\mathrm{SL}_2(\mathbb{F}_p)| \le p^3$ by splitting on whether the $(0,0)$-entry vanishes.
2. Take $C = 3$. For $p = 2$, $|\mathrm{SL}_2(\mathbb{F}_2)| \le 8 \le 3^9$, so $|S| \le N \le 3 N^{8/9}$.
3. For odd primes $p \ge 3$: if $S \subseteq \mathrm{SL}_2(\mathbb{F}_p)$ is product-free (`Disjoint (S * S) S`), then $1 \notin S \cdot S \cdot S^{-1}$, so $S \cdot S \cdot S^{-1} \ne \mathrm{Set.univ}$.
4. By the contrapositive of `mul_mul_eq_univ_of_ncard_gt`, $\lfloor(p - 1)/2\rfloor |S|^3 \le N^3$. Since $p \le 3 \lfloor(p - 1)/2\rfloor$ for odd $p \ge 3$ and $N \le p^3$, we get $N^{1/3} \le 3 \lfloor(p - 1)/2\rfloor$, hence $N^{1/3} |S|^3 \le 3 N^3 \le 27 N^3$, giving $|S| \le 3 N^{8/9}$.

## Verification
- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Kernel Check**: `exit code 0`, 0 errors, 0 warnings, 0 `sorry`.
- **Packaging**: Clean `lakefile.toml` with `name = "Green5_GowersSL2"`, `[[lean_lib]] name = "Bridge_Green5_GowersSL2"`, remote `git` `[[require]]` (`name = "PaperLib"`, `git = "https://github.com/google-deepmind/formal-papers.git"`, `rev = "v4.36.0"`), zero local paths.
- **Axioms**:
  ```
  'Green5.green_5.variants.gowers_sl_two' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
