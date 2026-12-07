# Mersenne_Rotkiewicz — Verified Lean 4 Proof

## Target (`FormalConjectures`)
- **File:** `FormalConjectures/Wikipedia/Mersenne.lean`
- **Declaration (verbatim, UNLINKED `sorry`, `@[category research solved, AMS 11]`):**
  - `Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`:
    ```lean
    theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
        {n : ℕ | Squarefree (mersenne n)}.Infinite →
          {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite
    ```
- **Live Open PR Check (proxy unset):** 0 conflicting open PRs (PR #8251 only proves the textbook lemma `sq_dvd_mersenne_iff_isWieferichPrime`, not Rotkiewicz's `research solved` theorem).

## Proof Summary & Dependency
- **Bridge file:** `Bridge_Mersenne_Rotkiewicz.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Dependencies:** Pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), zero external paper dependencies.
- **Method:**
  1. Proves that if a prime $p$ divides $M_n = 2^n - 1$ and $p$ is a Wieferich prime ($p^2 \mid 2^{p-1} - 1$), then $p^2 \mid M_n$: letting $d = \operatorname{ord}_p(2)$, we have $d \mid n$ and $p - 1 = d k$ with $p \nmid k$, so lifting $2^d = 1 + p m$ modulo $p^2$ yields $p^2 \mid 2^d - 1 \mid 2^n - 1$.
  2. Deduces that every prime divisor of any squarefree $M_n$ is non-Wieferich.
  3. If the set $S$ of non-Wieferich primes were finite, then every squarefree $M_n$ would divide $\prod_{p \in S} p$, bounding $n \le M_n \le \prod_{p \in S} p$ and contradicting the infinitude of $\{n \mid \text{Squarefree}(M_n)\}$.

## Kernel Verification
- Command: `lake env lean -j 4 Bridge_Mersenne_Rotkiewicz.lean`
- Result: Exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, zero `@[megatheorem]`, zero custom axioms.
- `#print axioms Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`:
  `[propext, Classical.choice, Quot.sound]`
