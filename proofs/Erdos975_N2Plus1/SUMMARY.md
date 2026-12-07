# Erdos975_N2Plus1 — Formal Proofs of `Erdos975.erdos_975.variants.n2_plus_1_strong` and `Erdos975.erdos_975.variants.n2_plus_1`

## Target Theorems
Source: `FormalConjectures/ErdosProblems/975.lean` (lines 47–48, 100–109, namespace `Erdos975`)

1. `Erdos975.erdos_975.variants.n2_plus_1_strong`:
   ```lean
   theorem erdos_975.variants.n2_plus_1_strong :
       (fun x ↦ Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x) =O[atTop] id
   ```
2. `Erdos975.erdos_975.variants.n2_plus_1`:
   ```lean
   theorem erdos_975.variants.n2_plus_1 :
       ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum (X ^ 2 + 1) x / (x * log x)) atTop (𝓝 c)
   ```

Both targets are `@[category research solved, AMS 11]`, currently unlinked in `FormalConjectures/ErdosProblems/975.lean`, with zero conflicting open PRs on `google-deepmind/formal-conjectures` as of 2026-12-07.

## Proof Architecture (`Bridge_Erdos975_N2Plus1.lean`)
A completely self-contained Lean 4 / Mathlib v4.36.0 proof (no external `PaperLib` dependency; Mathlib-only `LEAN_PATH`):

1. **Exact Symmetry for Divisors of $n^2 + 1$**:
   - Since $n^2 + 1$ is never a perfect square for $n \ge 1$, the map $d \mapsto (n^2 + 1)/d$ pairs divisors $d \le n$ with divisors $d > n$, giving $\sigma_0(n^2 + 1) = 2 \cdot |\{d \in [1, n] : d \mid n^2 + 1\}|$ (`sigma_zero_sq_add_one`).
   - Reversing the double sum over $1 \le d \le n \le N = \lfloor x \rfloor_+$ reduces the sum to counting solutions of $n^2 + 1 \equiv 0 \pmod d$ in $[d, N]$.

2. **Root-Counting Function $\rho(d)$ and Möbius Inversion**:
   - Define $\rho(d) = |\{r \in [0, d) : d \mid r^2 + 1\}|$ and prove multiplicativity (`rho_mul_of_coprime`) via Chinese Remainder Theorem, plus exact prime-power evaluations via Hensel lifting (`rho_prime_pow_succ_of_odd`): $\rho(2) = 1$, $\rho(2^a) = 0$ for $a \ge 2$, $\rho(p^a) = 2$ for $p \equiv 1 \pmod 4$, and $\rho(p^a) = 0$ for $p \equiv 3 \pmod 4$.
   - Compare with the divisor-character sum $r_4(n) = \sum_{d \mid n} \chi_4(d)$ for the non-principal character $\chi_4 \pmod 4$, proving the square-convolution identity $\sum_{k^2 \mid n} \rho(n / k^2) = r_4(n)$ (`sqConvRho_eq_r4`) and inverting via Möbius inversion (`rho_eq_sum_moebius_r4`):
     $$\rho(n) = \sum_{k^2 \mid n} \mu(k)\, r_4(n / k^2).$$

3. **Analytic Evaluations & Explicit Error Bounds**:
   - Prove the Leibniz series $\sum_{k=0}^{n-1} (-1)^k/(2k+1) = \pi/4 + O(1/(2n+1))$ from $\int_0^1 (1 + t^2)^{-1}\,dt = \pi/4$, and $\sum_{k=1}^{\infty} \mu(k)/k^2 = 6/\pi^2$ from Mathlib's `LSeries_zeta_mul_Lseries_moebius` and `riemannZeta_two`.
   - Use Dirichlet's hyperbola / partial summation to show $\sum_{m \le M} r_4(m)/m = (\pi/4) \log M + O(1)$ with explicit uniform error bound (`abs_sum_r4_div_sub`), and combine via Möbius inversion to obtain
     $$\left|\sum_{d=1}^{N} \frac{\rho(d)}{d} - \frac{3}{2\pi} \log N\right| \le 45 \quad (N \ge 1)$$
     (`abs_sum_rho_div_sub`), together with $\sum_{d=1}^{N} \rho(d) \le \sum_{d=1}^{N} r_4(d) \le 4N$.
   - Splitting $[d, N]$ into full residue blocks of length $d$ yields
     $$\left|\text{Erdos975Sum}(X^2 + 1, x) - \frac{3}{\pi} x \log x\right| \le 130\, x \quad \text{for all } x \ge 3,$$
     establishing `erdos_975.variants.n2_plus_1_strong`.
   - Dividing by $x \log x$ immediately yields `erdos_975.variants.n2_plus_1` with $c = 3/\pi > 0$.

## Verification Summary
- Lean version: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- File: `Bridge_Erdos975_N2Plus1.lean` (`sha256: d99dfd0a0daaa166f3f0a002f7514a3f9f9cd5cec6a216a08e3c259a5481dcc7`)
- Compilation (`verify.log`): Mathlib-only `LEAN_PATH`, `exit_code: 0`, zero warnings.
- Axioms verified by `#print axioms`:
  - `Erdos975.erdos_975.variants.n2_plus_1_strong`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos975.erdos_975.variants.n2_plus_1`: `[propext, Classical.choice, Quot.sound]`
- Hygiene check: zero `sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, custom `axiom`, or local paths in `lakefile.toml`/`lake-manifest.json`.
