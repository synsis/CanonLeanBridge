# Erdos200_Upper

- **Target**: `FormalConjectures/ErdosProblems/200.lean :: Erdos200.erdos_200.variants.upper` (`@[category research solved, AMS 5 11]`)
- **Open PR status**: Verified 0 open PRs on `google-deepmind/formal-conjectures` (`"ErdosProblems/200" in:title`, `longestPrimeArithmetic`).
- **Upstream source**: `google-deepmind/formal-papers` (`PaperLib`, rev `v4.36.0`), `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT` (`Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`).
- **Proof method**: For any prime arithmetic progression of length $k \ge 2$ in $\{1, \dots, n\}$ with common difference $d > 0$, every prime $q \le k/2$ divides $d$, giving $\vartheta(k/2) \le \log d$. By PNT, for large $k$ this forces $d \ge \exp(k/8) \ge k$, which in turn forces every prime $q < k$ to divide $d$, yielding $\vartheta(k-1) \le \log d \le \log n$. Applying PNT again gives $k \le (1 + o(1)) \log n$.
- **Verification**:
  - Toolchain: `leanprover/lean4:v4.36.0`
  - Exit code: `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`
  - `#print axioms Erdos200.erdos_200.variants.upper`: `[propext, Classical.choice, Quot.sound]`
