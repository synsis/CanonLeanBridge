# Bridge Summary: `Green16.green_16_lower_bound` (Ruzsa 1993)

## Target
- **FormalConjectures file**: `FormalConjectures/GreensOpenProblems/16.lean`
- **Theorem closed**:
  - `Green16.green_16_lower_bound` (**Ruzsa 1993**, $f(N) \gg N^{1/2}$ for subsets of $[1, N]$ avoiding distinct solutions to $x + 3y = 2z + 2w$):
    ```lean
    (fun N ↦ (N : ℝ) ^ (1 / 2 : ℝ)) ≪ fun N ↦ (f N : ℝ)
    ```
- **Open PR overlap**: **ZERO**.

## Upstream Source (`google-deepmind/formal-papers` / `PaperLib`)
- `PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution` (`Nat.exists_bombieri_vinogradov_primeCountingMod`, `Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval`)
- Pure Mathlib quadratic reciprocity (`legendreSym.quadratic_reciprocity_one_mod_four`).

## Proof Architecture
1. **Quadratic non-residuacity**: for any prime $p \equiv 5 \pmod{12}$, quadratic reciprocity gives $\left(\frac{3}{p}\right) = \left(\frac{p}{3}\right) = \left(\frac{2}{3}\right) = -1$, so $3$ is not a square in $\mathbb{Z}/p\mathbb{Z}$.
2. **Modular parabola**: $A_p = \{1 + t + 4p(t^2 \bmod p) \mid 0 \le t < p\} \subseteq [1, 4p^2]$ has $|A_p| = p$ and is `SolutionFree`: any solution $x + 3y = 2z + 2w$ splits cleanly modulo $4p$ into $a + 3b = 2c + 2d$ and $a^2 + 3b^2 \equiv 2c^2 + 2d^2 \pmod p$, whence $3(a - b)^2 = (2(c - d))^2$ in $\mathbb{Z}/p\mathbb{Z}$, forcing $a = b$ and $x = y$.
3. **Dyadic primes $p \equiv 5 \pmod{12}$**: Bombieri–Vinogradov for `primeCountingMod` at $q = 12, a = 5$ together with $\mathrm{li}(x) - \mathrm{li}(x/2) \ge x / (2 \log x)$ yields a prime $p \equiv 5 \pmod{12}$ in $(\sqrt{N}/4, \sqrt{N}/2]$ for all sufficiently large $N$, giving $f(N) \ge p > \frac{1}{4} N^{1/2}$.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Green16_Ruzsa.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'BridgeGreen16.Green16.green_16_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
