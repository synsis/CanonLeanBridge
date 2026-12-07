# Bridge Summary: `Erdos667_RamseyBounds`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/667.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "667"`, `--search "Erdos667"`, `--search "ramsey_bounds"`, and `--search "LocallyDense"`.
- **Theorems closed** (1 unlinked `@[category research solved]` theorem — closes the last remaining unlinked solved theorem in `667.lean`):
  1. `Erdos667.erdos_667.variants.ramsey_bounds` (`@[category research solved, AMS 5]`):
     `(p : ℕ) (hp : 3 ≤ p) : 1 / ((p : ℝ) - 1) ≤ c p 1 ∧ c p 1 ≤ 2 / ((p : ℝ) + 1)`
- **Verbatim definitions reproduced**: `Erdos667.LocallyDense`, `Erdos667.H`, `Erdos667.c`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **Lower bound `1 / (p - 1) ≤ c p 1` (Erdős–Szekeres Ramsey upper bound)**:
  - Proved by strong induction on `s + t` that any graph on at least `(s + t - 2).choose (s - 1)` vertices contains either a `t`-clique or an `s`-independent set (`Gᶜ.CliqueFree s` fails).
  - Since `LocallyDense p 1 G ↔ Gᶜ.CliqueFree p`, setting `m = ⌊n ^ (1 / (p - 1))⌋₊ - p + 2` satisfies `(p + m - 2).choose (p - 1) ≤ n`, giving `H p 1 n ≥ m = (1 - o(1)) n ^ (1 / (p - 1))` and hence `liminf (log (H p 1 n) / log n) ≥ 1 / (p - 1)`.
- **Upper bound `c p 1 ≤ 2 / (p + 1)` (Spencer 1977 via Asymmetric Lovász Local Lemma)**:
  - Formalized the finite Bernoulli product space `(U.powerset, bernoulliWeight U q)` on `U = allEdges n`, proved exact subset/disjoint event probabilities and support-disjoint independence (`bernoulli_indep`), and proved the full **Asymmetric Lovász Local Lemma** (`asymmetric_lll`) by strong induction on event set cardinality.
  - For any `ε > 0`, choosing `δ = min (ε / 2) (1 / (2 (p + 1)))`, `α = 2 / (p + 1) + δ`, `q = n ^ (-α)`, `m = ⌈8 n ^ α log n⌉₊`, Type-A weights `xA = 2 q ^ C(p, 2)` (independent `p`-sets) and Type-B weights `xB = 1 / (8 n ^ m)` (`m`-cliques), both LLL conditions hold for all large `n` via `C(p, 2) - 1 = (p + 1)(p - 2) / 2`, yielding a `(p, 1)`-locally dense `m`-clique-free graph on `Fin n`, hence `H p 1 n ≤ m ≤ n ^ (2 / (p + 1) + ε)` and `c p 1 ≤ 2 / (p + 1)`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos667_RamseyBounds.lean`
- **SHA256**: `1cf540b9a4bf8e8653731359358064e2d21fa63a940deab135a2b657ebc54ca5`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos667_RamseyBounds"`, `[[lean_lib]] name = "Bridge_Erdos667_RamseyBounds"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`).
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (compiled strictly against Mathlib-only `LEAN_PATH`; full transcript in `verify.log`).
```
'Erdos667.erdos_667.variants.ramsey_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```
