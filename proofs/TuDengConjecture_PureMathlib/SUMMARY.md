# Bridge Summary: `TuDengConjecture_PureMathlib`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/Paper/TuDengConjecture.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open` querying `"TuDeng"`, `"tu_deng"`, `"Tu-Deng"`, and `"binaryWeight"`.
- **Theorem closed** (1 unlinked `@[category research solved]` theorem):
  - `TuDengConjecture.tu_deng_conjecture`:
    `(k : ℕ) (hk : 2 ≤ k) (t : ZMod (2 ^ k - 1)) (ht : t ≠ 0) : {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) | p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1}.ncard ≤ 2 ^ (k - 1)`
- **Verbatim definition reproduced**: `TuDengConjecture.binaryWeight`.

## Proof Architecture (Self-Contained Pure Mathlib v4.36.0; standard Lean axioms only)
Follows the first-exit / directional-boundary proof of Liu–Luo–Xie (`arXiv:2608.05187v2`):
1. **Directional boundaries & tree identity**: Defines the subsequence ideal `DSet v`, directional boundaries `bdSet b v`, bivariate enumerators on `(ℕ × ℕ) →₀ ℤ`, and proves the boundary recurrences (`BPoly_snoc_*`) and tree identity `B_v^0 + B_v^1 = 1 + Λ I_v`.
2. **Cross-boundary factorization**: Proves `C_v = B_{0v}^1 + B_v^0 = 1 + Λ (I_v + H_v) + s_v` via the positive lift recurrence `(U_v, H_v)`.
3. **Lexicographic language model & deletion bound**: Proves `H_v` enumerates `ℋ(v) = {y ∈ ∂₁ D(v) | y <ₗₑₓ v}`, shows `ℒ(v) = D(v) ⊔ ℋ(v)` is closed under deleting any single `1`, deduces `b j_{a,b} ≤ (a + b) j_{a,b-1}` (`j_{m,m} ≤ 2 j_{m,m-1}`), and proves the strict negative half-plane mass bound `ΦNeg (C_v) ≤ 1/2` (handling both `z(v) ≤ o(v)` and `z(v) > o(v)` via `deg_Y J_v ≤ o(v)` and `j_{o+1, o} ≥ 1`).
4. **Cyclic rotation & first-exit fiber counting**: Proves multiplication by `2^r` in `ZMod (2^k - 1)` preserves `binaryWeight` and rotates any nonzero `t` to `toWord k t'.val = true :: false :: v`. Using the bitwise adder `runAdd` and active-choice extractor `activeWord`, proves by structural induction (`countAw_prefix`) that the fiber over each boundary word `w` has size `2^(k - w.length)`, yielding `S0.card + S1.card ≤ 2^(k - 1)`, and injects the Tu–Deng pair set into `S0 ⊕ S1` via `A = (2^k - 1) - p.1.val`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`)
- **File**: `Bridge_TuDengConjecture.lean`
- **SHA256**: `907bdf5e3c3a1fc32ecde8bcc3fcda4a3a13719365e9194786be2ee3b612f0f0`
- **Packaging**: Canonical remote `git` `lakefile.toml` (`name = "TuDengConjecture_PureMathlib"`, `[[lean_lib]] name = "Bridge_TuDengConjecture"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), zero local paths.
- **Result**: **exit code 0, zero warnings**, verified in ~7.4s.
```
'TuDengConjecture.tu_deng_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```
