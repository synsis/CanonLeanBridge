# Erdos1051_RapidGrowth — Verified Bridge Summary

## Target
- **File**: `FormalConjectures/ErdosProblems/1051.lean`
- **Theorem**: `Erdos1051.erdos_1051.variants.rapid_growth` (`@[category research solved, AMS 11]`)
- **Statement**: If $a : \mathbb{N} \to \mathbb{Z}$ is strictly increasing and satisfies $a_{n+1} \ge C a_n^2$ for some constant $C > 0$ and all $n$, then $\sum_{n=0}^{\infty} \frac{1}{a_n a_{n+1}}$ is irrational.
- **Open PR Check**: 0 open PRs on `google-deepmind/formal-conjectures` (`gh pr list --state open --search "ErdosProblems/1051"`, `"erdos_1051"`, `"rapid_growth"` all returned `[]`).

## Upstream Source
- **Repository**: `google-deepmind/formal-papers-2021` (`arxiv/2101.05257`)
- **Paper**: Angeliki Koutsoukou-Argyraki, Wenda Li, and Lawrence C. Paulson, *Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL* (`arXiv:2101.05257v2`)
- **Imported Module**: `Papers.arxiv_2101_05257.ErdosStraus`
- **Upstream Theorems Used**:
  - `Papers.arxiv_2101_05257.erdos_straus_thm_2_1`
  - `Papers.arxiv_2101_05257.summable_div_prod_of_tendsto_zero`

## Bridge Proof Sketch
1. Since $a : \mathbb{N} \to \mathbb{Z}$ is strictly increasing, $a_n \to +\infty$, so we shift to $u_k = a_{N_0 + k}$ with $u_k \ge 2$ and $v_k = C u_k \ge 2$ for all $k$.
2. From $v_{k+1} \ge v_k^2$ and $v_0 \ge 2$, induction gives $v_k \ge 2^{2^k}$ and $\prod_{i < k} v_i \le v_k$.
3. Defining $\alpha_0 = u_0 u_1$, $\alpha_{m+1} = u_{m+2}$, $b_0 = 1$, $b_{m+1} = \prod_{i \le m} u_i$ rewrites the tail series $\sum_{k=0}^\infty \frac{1}{u_k u_{k+1}}$ identically as $\sum_{k=0}^\infty \frac{b_k}{\prod_{i \le k} \alpha_i}$ with $\alpha_k > 1$, $b_k > 0$, and $b_k / \alpha_k \to 0$ (hence $|b_k| / (\alpha_{k-1} \alpha_k) \to 0$).
4. Applying `erdos_straus_thm_2_1` shows rationality would yield $B > 0$ and eventually $c_k \in \mathbb{Z}$ with $c_k \alpha_k = c_{k+1} + B b_k$ and $|c_k| < \alpha_k / 2$; combined with $B b_k / \alpha_k \to 0$, this forces $c_k = 0$ eventually, contradicting $B b_k > 0$.
5. Adding the rational finite prefix $\sum_{i < N_0} \frac{1}{a_i a_{i+1}}$ preserves irrationality (`Irrational.ratCast_add`).

## Verification
- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Kernel Check**: `exit code 0`, 0 errors, 0 warnings, 0 `sorry`.
- **Axioms**:
  ```
  'Erdos1051.erdos_1051.variants.rapid_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
