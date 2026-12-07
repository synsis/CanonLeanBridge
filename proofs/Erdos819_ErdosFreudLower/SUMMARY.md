# Erdos819_ErdosFreudLower — Verified Bridge Summary

## Target
- **File**: `FormalConjectures/ErdosProblems/819.lean`
- **Theorem**: `Erdos819.erdos_819.variants.erdos_freud_lower` (`@[category research solved, AMS 5 11]`)
- **Statement**: For every $\varepsilon > 0$ and all sufficiently large $N$, $(3/8 - \varepsilon) N \le f(N)$, where $f(N) = \max \{ |(A + A) \cap [1, N]| : A \subseteq \{1, \dots, N\},\ |A| = \lfloor \sqrt{N} \rfloor \}$.
- **Open PR Check**: 0 open PRs on `google-deepmind/formal-conjectures` (`gh pr list --state open --search "ErdosProblems/819"` and `"erdos_819"` both returned `[]`).

## Upstream Source
- **Repository**: `google-deepmind/formal-papers-2021` (`arxiv/2104.12711`)
- **Paper**: Melvyn B. Nathanson, *The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`)
- **Imported Module**: `Papers.arxiv_2104_12711.BoseChowla`
- **Upstream Theorems Used**:
  - `Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow` (with $h = 2$)
  - `Papers.arxiv_2104_12711.bddAbove_sidonCardSet`
  - `Papers.arxiv_2104_12711.maxSidonCard_def`

## Bridge Proof Sketch
1. For $M = \lfloor N / 4 \rfloor$, `one_le_liminf_maxSidonCard_div_rpow (h := 2)` yields a Sidon set $T_0 \subseteq \{1, \dots, M\}$ of size $\ge (1 - \delta) \sqrt{M}$ for all sufficiently large $N$; truncate $T \subseteq T_0$ to size $k = \min(|T_0|, \lfloor \sqrt{N} \rfloor / 2)$.
2. Construct two disjoint parity-separated copies inside $\{1, \dots, 2M\} \subseteq \{1, \dots, N\}$:
   - $S_1 = \{2s - 1 : s \in T\}$ (all odd),
   - $S_2 = \{2(M + 1 - s) : s \in T\}$ (all even).
3. Pad $S_1 \cup S_2$ (of size $2k \le \lfloor \sqrt{N} \rfloor$) to a set $A \subseteq \{1, \dots, N\}$ of exact cardinality $\lfloor \sqrt{N} \rfloor$.
4. Every element of $(S_1 + S_1) \cup (S_1 + S_2)$ lies in $(A + A) \cap [1, N]$, and $S_1 + S_1$ (all even) is disjoint from $S_1 + S_2$ (all odd).
5. Because $T$ is Sidon, $|S_1 + S_1| \ge |T^{\text{sym2}}| = \frac{k^2 + k}{2}$ and $|S_1 + S_2| \ge |T^{\text{offDiag}}| = k^2 - k$, giving $f(N) \ge \frac{3}{2} k^2 - \frac{k}{2} \ge (3/8 - \varepsilon) N$ for all sufficiently large $N$.

## Verification
- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Kernel Check**: `exit code 0`, 0 errors, 0 warnings, 0 `sorry`.
- **Axioms**:
  ```
  'Erdos819.erdos_819.variants.erdos_freud_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
