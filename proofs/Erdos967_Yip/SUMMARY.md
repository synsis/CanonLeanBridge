# Bridge Summary: `Erdos967_Yip`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/967.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "967"`, `--search "yip"`, `--search "Ingham"`, and `--search "Erdos967"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `Erdos967.erdos_967.variants.yip` (`@[category research solved, AMS 11 30]`):
    `(t : ℝ) (ht : t ≠ 0) : ∃ a : ℕ → ℕ, StrictMono a ∧ 1 < a 0 ∧ Summable (fun k : ℕ => 1 / (a k : ℝ)) ∧ (1 + (∑' k, summand t (a k)) = 0)`
- **Verbatim definitions reproduced**: `Erdos967.summand`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; 0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`)
- **Conjugation reduction**: `summand (-t) n = starRingEnd ℂ (summand t n)` for all `n ≥ 1`, reducing to `t > 0`.
- **Disjoint divergent sectors**: `SPos t` (`t log n ∈ 2πm + [7π/6, 4π/3]`, giving `Re ≤ -1/(2n)` and `Im ≥ 1/(2n)`) and `SNeg t` (`t log n ∈ 2πm + [2π/3, 5π/6]`, giving `Re ≤ -1/(2n)` and `Im ≤ -1/(2n)`). Each sufficiently large logarithmic block (`m ≥ m₀`) contributes reciprocal sum at least `(1 - exp(-π/(6t))) / 2 > 0`, so both sets are infinite with divergent reciprocal sums.
- **Two-pointer greedy cone construction**: Iteratively advances pointers `(i, j)` into the strictly increasing enumerations `p` of `SPos t` and `q` of `SNeg t` to keep the remainder `r_k = -1 - ∑_{l < k} summand t (b_l)` inside `r_k.re < 0`, `|r_k.im| ≤ -r_k.re / 2`. Every step satisfies `1/b_l ≤ -2 (summand t (b_l)).re`, so `∑_{l < k} 1/b_l ≤ 2`. If `sup_k r_k.re < 0`, at least one pointer stops skipping indices past a threshold and covers a full tail of `p` or `q`, contradicting divergence. Thus `r_k → 0` and `∑' k, summand t (b k) = -1`.
- **Monotone re-indexing**: Enumerating `Set.range b` via `Nat.nth` yields `StrictMono a` with `1 < a 0`; absolute summability (`‖summand t (b k)‖ = 1 / b k`) preserves `Summable (fun k => 1 / (a k : ℝ))` and `1 + ∑' k, summand t (a k) = 0`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos967_Yip.lean`
- **SHA256**: `c837faf0cda4029078320be592f86c8fa29e0d52678c5841b942d273373babc0`
- **Packaging**: Clean remote `git` `lakefile.toml` requiring only `mathlib` (`rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`) with `[[lean_lib]] name = "Bridge_Erdos967_Yip"`.
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (compiled strictly against expanded Mathlib-only `LEAN_PATH`; full transcript in `verify.log`).
```
'Erdos967.erdos_967.variants.yip' depends on axioms: [propext, Classical.choice, Quot.sound]
```
