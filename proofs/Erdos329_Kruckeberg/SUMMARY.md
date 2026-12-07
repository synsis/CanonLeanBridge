# Erdos329_Kruckeberg — Verified Bridge Summary

## Target
- **File**: `FormalConjectures/ErdosProblems/329.lean`
- **Theorem**: `Erdos329.erdos_329.variants.kruckeberg_1961` (`@[category research solved, AMS 5 11]`)
- **Statement**: There exists an infinite Sidon set $A \subseteq \mathbb{N}$ with exact normalized upper density $\limsup_{N \to \infty} |A \cap \{1, \dots, N\}| / \sqrt{N} = 1 / \sqrt{2}$.
- **Open PR Check**: 0 open PRs on `google-deepmind/formal-conjectures` (`gh pr list --state open --search "kruckeberg"` and `"Erdos329"` returned `[]`; PR `#8299` only covers `variants.lower_bound` and `exists_sidon_pos_density`; PR `#8909` only covers `exists_sidon_pos_density`; PR `#8280` only covers `liminf`).

## Upstream Source
- **Repository**: `google-deepmind/formal-papers-2021` (`arxiv/2104.12711`, rev `d4ca9d07245d647a7eda14468002f2cd8b870042`)
- **Paper**: Melvyn B. Nathanson, *The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`)
- **Imported Module**: `Papers.arxiv_2104_12711.BoseChowla`
- **Upstream Theorems Used**:
  - `Papers.arxiv_2104_12711.le_maxSidonCard_primePow_sub_two`
  - `Papers.arxiv_2104_12711.bddAbove_sidonCardSet`
  - `Papers.arxiv_2104_12711.maxSidonCard_def`

## Bridge Proof Sketch
1. **Recursive Krückeberg block construction**: Starting from $A_0 = \emptyset$, $M_0 = 0$, at stage $k + 1$ pick a prime $q_{k+1} \ge \max(2^{k+4}, (k+4)(M_k + 1)^2)$ and extract a Bose–Chowla Sidon set $S \subseteq \{1, \dots, q_{k+1}^2\}$ of size $q_{k+1}$ from `le_maxSidonCard_primePow_sub_two`.
2. **Difference-gap thinning**: For each $d \in \{1, \dots, M_k\}$, at most one element $s \in S$ satisfies $s + d \in S$ (by the Sidon property); removing at most $M_k$ elements produces $S' \subseteq S$ of size $\ge q_{k+1} - M_k$ whose distinct elements have pairwise separation $> M_k$.
3. **Shift and Sidon preservation**: Setting $L_{k+1} = q_{k+1}^2 + M_k$, $B_{k+1} = L_{k+1} + S'$, and $A_{k+1} = A_k \cup B_{k+1} \subseteq [1, 2q_{k+1}^2 + M_k]$ preserves `IsSidon` across all 16 cross-block cases; taking $A = \bigcup_k A_k$ yields an infinite Sidon set.
4. **Exact upper density $1/\sqrt{2}$**:
   - **Lower bound**: Along $N_k = M_{k+1} = 2q_{k+1}^2 + M_k$, $|A \cap [1, N_k]| / \sqrt{N_k} \ge (q_{k+1} - M_k) / \sqrt{2q_{k+1}^2 + M_k} \to 1/\sqrt{2}$.
   - **Upper bound**: In the gap $(M_k, L_{k+1}]$, $|A \cap [1, N]| \le M_{k-1} + q_k$ while $\sqrt{N} \ge \sqrt{2} q_k$; inside block $(L_{k+1}, M_{k+1}]$, writing $X = N - L_{k+1} \in [1, q_{k+1}^2]$, an Erdős–Turán sliding-window Cauchy–Schwarz bound (width $m = q_{k+1}\lfloor\sqrt{q_{k+1}}\rfloor + 1$) gives $|S' \cap [1, X]| \le \sqrt{X} + \sqrt{5 q_{k+1}\sqrt{q_{k+1}}}$, whence $|A \cap [1, N]| / \sqrt{N} \le \sqrt{X/(q_{k+1}^2 + X)} + o(1) \le 1/\sqrt{2} + o(1)$.

## Verification
- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Kernel Check**: `exit code 0`, 0 errors, 0 warnings, 0 `sorry`.
- **Packaging**: Clean `lakefile.toml` with `name = "Erdos329_Kruckeberg"`, `[[lean_lib]] name = "Bridge_Erdos329_Kruckeberg"`, remote `git` `[[require]]` (`arxiv-2104-12711` pinned to `d4ca9d07245d647a7eda14468002f2cd8b870042`), zero local paths.
- **Axioms**:
  ```
  'Erdos329.erdos_329.variants.kruckeberg_1961' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
