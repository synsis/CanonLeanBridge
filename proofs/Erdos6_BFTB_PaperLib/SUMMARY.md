# Bridge Summary: `Erdos6_BFTB_PaperLib` (Banks–Freiberg–Turnage-Butterbaugh 2015)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/6.lean` (0 open PRs touching either variant!)
- **Theorems closed** (2 unlinked `research solved` theorems):
  1. `Erdos6.erdos_6.variants.increasing` (`@[category research solved, AMS 11]`, lines 50–53):
     `∀ m, {n | ∀ i ∈ Finset.range m, primeGap (n + i) < primeGap (n + i + 1)}.Infinite`
  2. `Erdos6.erdos_6.variants.decreasing` (`@[category research solved, AMS 11]`, lines 63–66):
     `∀ m, {n | ∀ i ∈ Finset.range m, primeGap (n + i) > primeGap (n + i + 1)}.Infinite`
- **Verbatim definitions reproduced**: `primeGap` (from `FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`).

## Upstream Proofs (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters`: `Nat.maynard_tao_admissible_prime_clusters_modEq`.
- `PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift`: `Nat.exists_bftb_composite_sieve_modulus` (Banks–Freiberg–Turnage-Butterbaugh composite CRT sieve forcing all intermediate integers outside `x + H` to be composite).

## Bridge Architecture
- For any `K ≥ 2`, builds explicit `K!`-divisible prime-admissible `K`-tuples containing `0`:
  - `H_inc = {K! * (3^j - 1) | j < K}`: every 3-element subsequence `a < b < c` satisfies `b - a < c - b`.
  - `H_dec = {K! * (3^(K-1) - 3^(K-1-j)) | j < K}`: every 3-element subsequence `a < b < c` satisfies `c - b < b - a`.
- Applying BFTB composite sieving + Maynard–Tao progression clusters (`m + 2` primes in `x + H`) yields infinitely many blocks of `m + 2` consecutive primes whose shifts all lie in `H`, forcing `m` strictly increasing (resp. strictly decreasing) consecutive prime gaps.

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos6_BFTB.lean
```
Result: **exit code 0, zero warnings**.
```
'Erdos6.erdos_6.variants.increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos6.erdos_6.variants.decreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
```
