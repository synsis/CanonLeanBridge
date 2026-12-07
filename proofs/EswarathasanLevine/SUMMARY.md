# EswarathasanLevine — Verified Lean 4 Proof

## Target (`FormalConjectures`)
- **File:** `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`
- **Declaration (verbatim, UNLINKED `sorry`, `@[category research solved, AMS 11]`):**
  - `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`:
    ```lean
    theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
        ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p
    ```
- **Live Open PR Check (proxy unset):** 0 open PRs (`total_count: 0`).

## Proof Summary & Dependency
- **Bridge file:** `Bridge_EswarathasanLevine.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Dependencies:** Pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), zero external paper dependencies.
- **Method:**
  1. Proves Wolstenholme's theorem in $\mathbb{Z}_{(p)}$ for primes $p \ge 5$: pairing $k$ with $p - k$ yields $2 H_{p - 1} = p \sum_{k=1}^{p-1} \frac{1}{k(p - k)}$ and $\sum_{x \in (\mathbb{Z}/p\mathbb{Z})^\times} x^2 = 0$ (multiplying by $2^2 \not\equiv 1 \pmod p$), whence $H_{p - 1} \in p^2 \mathbb{Z}_{(p)}$.
  2. Proves each non-multiple block $B_m = \sum_{r=1}^{p-1} \frac{1}{mp + r}$ lies in $p \mathbb{Z}_{(p)}$ using $\sum_{x \in (\mathbb{Z}/p\mathbb{Z})^\times} x = 0$.
  3. Decomposes $H_{p^2 - 1} = \frac{1}{p} H_{p - 1} + \sum_{m=0}^{p-1} B_m$ and $H_{p^2 - p} = H_{p^2 - 1} - B_{p - 1}$ to conclude $p \mid (H_n).\text{num}$ for $n \in \{p - 1, p^2 - p, p^2 - 1\}$.

## Kernel Verification
- Command: `lake env lean -j 4 Bridge_EswarathasanLevine.lean`
- Result: Exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, zero `@[megatheorem]`, zero custom axioms.
- `#print axioms EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`:
  `[propext, Classical.choice, Quot.sound]`
