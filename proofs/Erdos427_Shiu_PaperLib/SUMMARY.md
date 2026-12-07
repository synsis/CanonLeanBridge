# Bridge Summary: `Erdos427_Shiu_PaperLib` (Shiu's Theorem, 2000)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/427.lean` (0 open PRs!)
- **Theorem closed**:
  - `Erdos427.erdos_427.variants.shiu` (`@[category research solved, AMS 11]`, lines 63–65):
    **Shiu's Theorem (2000)**: for any `k ≥ 1`, `q ≥ 1`, and `gcd(a, q) = 1`, there exist infinitely many `m` such that the `k` consecutive primes `p_m, ..., p_{m+k-1}` are all congruent to `a` modulo `q`.
- **Verbatim definitions reproduced**: `Erdos427.ShiuTheorem`.

## Upstream Proof (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.NumberTheory.CongruentPrimes.Shiu`:
  - `Nat.frequently_nth_prime_add_modEq`: proves Shiu's theorem unconditionally under strictly the 3 standard Lean axioms via Maynard–Tao prime clusters in arithmetic progressions + Banks–Freiberg–Turnage-Butterbaugh composite CRT sieving.

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos427_Shiu.lean
```
Result: **exit code 0, zero warnings**.
```
'Erdos427.erdos_427.variants.shiu' depends on axioms: [propext, Classical.choice, Quot.sound]
```
