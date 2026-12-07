# Erdos195_Leq5

- **Target**: `FormalConjectures/ErdosProblems/195.lean :: Erdos195.erdos_195.variants.leq_5_bound` (`@[category research solved, AMS 5]`: Geneson 2019 bound $k \le 5$ on monotone arithmetic progressions in permutations of $\mathbb{Z}$).
- **Open PR status**: Verified 0 open PRs on `google-deepmind/formal-conjectures` (`"ErdosProblems/195" in:title`, `HasMonotoneAP`, `Geneson`).
- **Upstream source**: Pure Mathlib (`leanprover-community/mathlib4`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), self-contained exponential-shell + bit-reversal permutation construction.
- **Proof method**: Partition $\mathbb{Z}$ into shells $C_0 = \{0\}$ and $C_m = \{x : 10^{m-1} \le |x| < 10^m\}$ ($m \ge 1$), order each shell via $(4m+2)$-bit reversal (which is monotone-3-AP-free by parity descent), encode both into an injective key `keyNat : ℤ → ℕ`, and enumerate `Set.range keyNat` via `Nat.nth` to get `f : ℕ ≃ ℤ`. Any monotone 6-term AP has nondecreasing shells with at most 2 elements per shell, and the triangle inequality forces 3 elements into one shell in both cases `m₂ = m₃` and `m₂ < m₃`.
- **Verification**:
  - Toolchain: `leanprover/lean4:v4.36.0`
  - Exit code: `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`
  - `#print axioms Erdos195.erdos_195.variants.leq_5_bound`: `[propext, Classical.choice, Quot.sound]`
