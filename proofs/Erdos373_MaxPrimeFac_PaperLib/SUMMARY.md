# Erdős Problem 373 (`of_lower_bound` & `of_limit`) — Verified Lean 4 Bridge

## Targets
- **File**: `FormalConjectures/ErdosProblems/373.lean`
- **Theorems closed (2 unlinked `research solved` theorems)**:
  1. `Erdos373.erdos_373.variants.of_lower_bound`:
     `(H : ∀ᶠ n in Filter.atTop, 4 * (n : ℝ).log < (n * (n - 1 : ℕ)).maxPrimeFac) → S.Finite`
  2. `Erdos373.erdos_373.variants.of_limit`:
     `(H : Filter.atTop.Tendsto (fun n : ℕ => (n * (n + 1)).maxPrimeFac / (n : ℝ).log) Filter.atTop) → S.Finite`

## Proof Architecture (`PaperLib` Clean-Tier Bridge)
- Uses the clean `PaperLib` theorem `Nat.exists_prime_gt_and_le_add_rpow` (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes`, Heath-Brown/Huxley short-interval primes for `θ = 2 / 3 > 7 / 12`) to bound the prime-free gap `d = n - a₁ ≤ n^(2/3)` for any `(n, a₁ :: a₂ :: rest) ∈ S`.
- Uses Legendre's formula (`multiplicity_factorial` for `p = 2`) to show `v₂(n!) - v₂(a₁!) ≤ d + log n / log 2` and `log(m!) ≤ (11 / 10) * v₂(m!) * log a₂` for all `2 ≤ m ≤ a₂` (`a₂ ≥ 14400`).
- Runs a two-step bootstrap (`bootstrap_contradiction`): first bounding `d ≤ 20 * log n`, hence `a₂ ≤ 25 * log n`, and sharpening to `d ≤ (5 / 2) * log (log n)`.
- Since `p = (n * (n - 1)).maxPrimeFac > 4 * log n` divides `n! / a₁! = a₂! ⋯ aₖ!`, we have `a₂ ≥ p > 4 * log n`, giving `log(a₂!) ≥ a₂ * (log a₂ - 1) > 4 * log n * log (log n)` — contradicting `log(a₂!) ≤ d * log n ≤ (5 / 2) * log n * log (log n)`.
- Derives `S.Finite` from the uniform upper bound `n ≤ N₀` (and `2 ^ l.length ≤ n!`), and deduces `of_limit` from `of_lower_bound` in 15 lines.

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos373_MaxPrimeFac.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `megatheorem`
- `#print axioms` for both theorems:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open`): zero competing PRs on `ErdosProblems/373.lean`, `erdos_373`, or `Erdos373`.
