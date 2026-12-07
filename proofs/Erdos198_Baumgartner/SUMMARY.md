# Erdős Problem 198 — Baumgartner's Strong Vector Space Partition Theorem

- **Target file**: `FormalConjectures/ErdosProblems/198.lean`
- **Target theorem**: `Erdos198.baumgartner_strong` (and its immediate corollary `Erdos198.baumgartner_headline`)
- **Bridge file**: `Bridge_Erdos198_Baumgartner.lean`
- **Lean toolchain**: `leanprover/lean4:v4.36.0` (pure Mathlib, zero external dependencies)
- **Axioms verified**: `[propext, Classical.choice, Quot.sound]` (exit code `0`, `0` warnings, `0` `sorry`)

## Mathematical Proof Summary

Given an arbitrary `ℚ`-vector space `V` (of any dimension, finite or uncountable) and any `k : ℕ`, fix a Hamel basis `b = Module.Basis.ofVectorSpace ℚ V` with a linear order on its index set `ι`. Every `v : V` has a canonical finite nonzero-coordinate profile
`profile v : Σ m : ℕ, Fin m → ℚ`
obtained by listing the coordinates of `b.repr v` on its finite support in increasing index order.

Along any infinite arithmetic progression `Y = {a + t • d | t : ℕ}` (`d ≠ 0`), for all `t` outside at most `|supp a ∪ supp d|` roots the support of `a + t • d` is constant (`F = supp a ∪ supp d`), and `profile (a + t • d)` traces an infinite arithmetic progression `a' + t • d'` in `ℚ^|F|` with `d' ≠ 0` and no identically zero coordinate.

Since the type `GoodAP` of all such coordinate-profile progressions across all `m : ℕ` is countable, we enumerate it as `enumAP : ℕ → GoodAP` and inductively select one nowhere-zero point `seqVec k n = a_n + t • d_n` from each progression while avoiding a finite set of bad indices `t : ℕ`. For any three distinct elements `v₁, v₂, v₃ ∈ X := {v : V | profile v ∈ range (seqVec k)}` lying in a `k`-element AP, their linear relation `p • v₁ + q • v₃ = (p + q) • v₂` (`1 ≤ p, q < k`) induces an order-padded relation on `F = supp v₁ ∪ supp v₂ ∪ supp v₃`:
- If all three share the same profile `seqVec k N`, induction on the ordered support positions forces all three order embeddings to coincide (`same_profile_eq_embs`), contradicting `v₁ ≠ v₂`.
- If one or two profiles equal the maximal stage `N`, non-cancellation of `c₁ • pad e₁ d + c₂ • pad e₂ d ≠ 0` (`lincomb_pad_ne_zero`, since `c₁, c₂, c₁ + c₂ ≠ 0`) ensures at most one bad `t : ℕ` per finite discrete configuration, contradicted by the inductive choice at stage `N`.
