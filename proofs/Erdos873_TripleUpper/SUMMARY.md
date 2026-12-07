# Bridge Summary: `Erdos873_TripleUpper`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/873.lean`
- **Open-PR Check (2026-12-07)**: Zero matching open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "873"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Erdos873.erdos_873.variants.triple_upper_bound` (`@[category research solved, AMS 11]`):
    `∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), 0 < a 0 → StrictMono a → ∀ᶠ X : ℝ in Filter.atTop, (F a X 3 : EReal) ≤ (C * X ^ (1 / 3 : ℝ) * Real.log X).toEReal`
- **Verbatim definitions reproduced**: `Erdos873.F`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **Divisibility inequality**: For positive naturals `x, y, z`, `x * y * z ≤ Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z` via `Nat.gcd_mul_lcm` and `Nat.gcd (x * y) z ∣ Nat.gcd x z * Nat.gcd y z`.
- **Step ratio**: For strictly increasing positive integers `a_i < a_{i+1} < a_{i+2}` with `lcm(a_i, a_{i+1}, a_{i+2}) < X` (`X > 1`), bounding each pairwise gcd by the corresponding difference yields `(a_i : ℝ)^3 < X * ((a_{i+2} : ℝ) - (a_i : ℝ))^3`, hence `(1 + X ^ (-(1/3 : ℝ))) * (a_i : ℝ) < (a_{i+2} : ℝ)`.
- **Parity splitting**: The index set `I = {i | lcm(a_i, a_{i+1}, a_{i+2}) < X}` is finite (`I ⊆ range (⌈X⌉₊ + 1)`). Splitting `I` into even and odd indices ensures consecutive elements in each half differ by at least `2`, so `a` grows geometrically by `1 + X ^ (-(1/3 : ℝ))` along each half while staying below `X`. Using `u / 2 ≤ Real.log (1 + u)` for `u ∈ (0, 1]`, each half has size at most `1 + 2 * X ^ (1/3 : ℝ) * Real.log X`, yielding `F a X 3 ≤ 6 * X ^ (1/3 : ℝ) * Real.log X` for all `X ≥ 3` (`C = 6`).

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos873_TripleUpper.lean`
- **SHA256**: `a1400051ca2ef69e629b265e1ce84a5ba04110d636fb4c20a714da41568ab567`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos873_TripleUpper"`, `[[lean_lib]] name = "Bridge_Erdos873_TripleUpper"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`).
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (compiled strictly against expanded Mathlib-only `LEAN_PATH`; full transcript in `verify.log`).
```
'Erdos873.erdos_873.variants.triple_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
