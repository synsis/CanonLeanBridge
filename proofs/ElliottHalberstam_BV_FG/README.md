# Bridge Summary: `ElliottHalberstamConjecture` (`Bombieri–Vinogradov` + `Friedlander–Granville`) via `PaperLib`

## Target Statements (`FormalConjectures`)
- **File**: `FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean` (0 open PRs on GitHub as of live check)
- **Definitions reproduced verbatim**:
  - `fcPrimeCountingMod` (from `FormalConjecturesForMathlib/NumberTheory/PrimesInAP.lean`)
  - `ElliottHalberstamConjecture.E`
- **Unlinked `research solved` theorems closed (2 / 2 solved variants in file!)**:
  1. `ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov` (`@[category research solved, AMS 11]`): **The Bombieri–Vinogradov Theorem** — for every $\theta < 1/2$ and $A > 0$, there exists $C > 0$ such that $\sum_{1 \le q \le \lfloor x^\theta \rfloor} E(x, q) \le C x / (\log x)^A$ for all $x > 2$.
  2. `ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville` (`@[category research solved, AMS 11]`): **Failure of Elliott–Halberstam at $\theta = 1$** (Friedlander–Granville 1989) — there exists $A > 0$ such that for all $C > 0$, there exists $x > 2$ with $\sum_{1 \le q \le x} E(x, q) > C x / (\log x)^A$.

## Upstream Formalizations (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.NumberTheory.Sieve.BombieriVinogradovLi` (`Nat.exists_sum_Icc_maxPrimeCountingLiModError_le`, `Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError`)
- `PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam` (`Nat.not_hasPrimeDistributionLevel_one`, `Nat.maxPrimeCountingModError_def`)
- `PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient` (`Nat.reciprocalTotientSum_le`)
- Upstream audit: **0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`**.

## Bridge Architecture
```text
PaperLib.NumberTheory.Sieve.BombieriVinogradovLi
  (Nat.exists_sum_Icc_maxPrimeCountingLiModError_le: logIntegral error up to √x/(log x)^B)
        + PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
          (∑_{q ≤ Q} 1/φ(q) ≤ 8 log x)
        │
        ▼  [E_le_liError_add: triangle inequality via π(x) - li(x) bounded by q=1 term;
            for θ < 1/2, (log x)^B / x^(1/2 - θ) → 0; absorb finite prefix 2 < x < N into C]
ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov

PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam
  (Nat.not_hasPrimeDistributionLevel_one: negation of real-variable level-1 distribution)
        │
        ▼  [E_eq_maxPrimeCountingModError + maxPrimeCountingModError_eq_floor:
            contradiction by specializing real x ≥ 3 to n = ⌊x⌋₊, bounding x/(log x)^A
            vs n/(log n)^A using n ≥ 3 and x ≤ 2n, and absorbing 2 ≤ x < 3 into C']
ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville
```

## Verification Result
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_ElliottHalberstam.lean
```
- **Exit code**: `0` (zero warnings, 13s)
- **Exact `#print axioms` output**:
```text
'ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
