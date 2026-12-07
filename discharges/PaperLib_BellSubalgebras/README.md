# Discharge of `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two` (Bell 1983)

## Target

- **Upstream repository**: `google-deepmind/formal-papers`
- **Official PR**: https://github.com/google-deepmind/formal-papers/pull/19 (branch `synsis:discharge-bell-ccc-not-sigma-linked`, commit `1ee476626`)
- **Target module**: `PaperLib/Order/BooleanAlgebra/BellSubalgebras.lean`
- **Discharged megatheorem**: `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`
- **Untagged corollary**: `Order.Ideal.bell_1983_subalgebra_sequence`
- **Remaining megatheorems in module**: **0** (`import PaperLib.Meta.Megatheorem` removed completely!)

## Mathematical Approach

Self-contained ZFC proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Construct marked convergent binary sequences `private structure MarkedSeq` (limit `lim` + sequence `seq` agreeing with `lim` on `Fin n` and differing at `n`) with injective pairing markers `m_i = 0 ⌢ c_i`, targets `t_i = 1 ⌢ ℓ_i`, and sequence points `z_{i,n} = 1 ⌢ x_{i,n}`.
- Define generators `a_i` on the countably infinite finite-layer base `MarkedBase := Σ k : ℕ, Finset (Fin k → Bool)` via `ρ_k(t_i) ∈ S` and `S ∩ ρ_k[K_i] ⊆ {ρ_k(t_i)}`.
- Establish the exact signed-conjunction criterion: `elemConj a P Q ≠ ⊥ ↔ Disjoint P Q ∧ ∀ i ∈ P, ∀ j ∈ P, t_i ∉ K_j`.
- Prove `IsBooleanCCC` on the full generated Boolean subalgebra via `Finset.exists_uncountable_pairwise_inter_eq` (indexed uncountable `Δ`-system lemma) + countable prefix-code representatives + finite-prefix separation.
- Prove `¬ IsSigmaLinked 2` via direct diagonal recursion against an arbitrary countable `2`-linked cover.
- Transport from `MarkedBase` to `ℕ` via `finiteIdealBooleanQuotientOrderIso`, `isBooleanCCC_iff_of_orderIso`, and `OrderIso.isSigmaLinked_iff`.

## Axiom Audit

- `#print axioms Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`: `[propext, Classical.choice, Quot.sound]`
- `#print axioms Order.Ideal.bell_1983_subalgebra_sequence`: `[propext, Classical.choice, Quot.sound]`
- `lake exe axioms --module PaperLib.Order.BooleanAlgebra.BellSubalgebras`: 162 declarations audited, `[propext, Classical.choice, Quot.sound]` only, **0 valid PaperLib megatheorems**.
