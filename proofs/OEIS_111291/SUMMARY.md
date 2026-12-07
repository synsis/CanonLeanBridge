# OEIS_111291 (`FormalConjectures/OEIS/111291.lean`)

## Certified Target
- `OeisA111291.conjecture` (`FormalConjectures/OEIS/111291.lean`, lines 88–91):
  ```lean
  theorem conjecture : ∀ᶠ x in Filter.atTop,
      (countRefactorable x : ℝ) ≥ x / (2 * Real.log x)
  ```
- Status: **100% pure Mathlib `v4.36.0`**, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`, exit code `0`, ZERO warnings.
- Axioms (`#print axioms OeisA111291.conjecture`): `[propext, Classical.choice, Quot.sound]`.
- Live PR audit (proxy vars unset): PR `#7725` only updates the docstring / marks `colton_conjecture` informally solved (no `formal_proof` link); **0 competing formal-proof PRs** for `OeisA111291.conjecture`.

## Proof Summary
For any distinct odd primes $q < p$, the integer $128 q p = 2^7 q p$ has divisor count $\tau(2^7 q p) = 8 \cdot 2 \cdot 2 = 32 \mid 128 \mid 128 q p$, hence is refactorable (`Nat.IsRefactorable`). Using `Nat.Primes.not_summable_one_div`, we fix a finite set $S$ of odd primes with $\sum_{q \in S} 1/q > 128$ and set $B = \max S$. The map $(q, p) \mapsto 128 q p$ is injective on $q \in S$, $p \in [B+1, \lfloor x \rfloor / (128 q)]$ prime. Applying the prime number theorem (`Nat.isEquivalent_primeCounting`) to each $q \in S$ yields, for sufficiently large $x$,
$$T(x) \ge \sum_{q \in S} \left(\pi(\lfloor x / (128 q) \rfloor) - (B + 1)\right) \ge \frac{3}{4} \left(\frac{1}{128} \sum_{q \in S} \frac{1}{q}\right) \frac{x}{\log x} - |S|(B + 1) \ge \frac{x}{2 \log x}.$$
