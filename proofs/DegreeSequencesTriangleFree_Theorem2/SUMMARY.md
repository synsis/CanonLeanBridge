# Proof Summary: `SimpleGraph.theorem2` (Erdős–Fajtlowicz–Staton 1991, Theorem 2)

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` (verified ZERO open PRs touching `theorem2`; PR `#8656` only proves `SimpleGraph.lemma3`)
- **Unlinked `research solved` theorem closed**:
  - `SimpleGraph.theorem2` (`@[category research solved, AMS 5]`, UNLINKED) — **Erdős–Fajtlowicz–Staton (1991), Theorem 2**: every connected triangle-free finite graph embeds as an induced subgraph of a triangle-free finite graph with `degreeSequenceMultiplicity H = 3`.

## Proof Architecture (Pure Mathlib `v4.36.0`)
1. Transport `G` onto `Fin n` (`n = Fintype.card α ≥ 1` by `h_conn.nonempty`) via `e : α ≃ Fin n`. For each `u : Fin n`, set `r u = (n + 1 + u) - deg_G(u)` (`S = ∑ r`, `T = S + 2n + 1`).
2. Construct `H₀` on `Fin n ⊕ Fin T ⊕ Fin T` (`V(G) ⊔ L ⊔ R`):
   - Keep `G` induced on `V(G)`.
   - Place a half-graph (`a ≤ b`) between `L` and `R`.
   - Partition the first `S` vertices of `L` into pairwise-disjoint contiguous blocks of sizes `r u` via `blockOwner`, connecting each block solely to vertex `u ∈ V(G)`.
   - Lift `H₀` to an arbitrary target universe via `ULift`.
3. **Triangle-freeness**: `R` connects only to the independent set `L`, and each `a ∈ L` has at most one neighbor in `V(G)`, so any triangle in `H` must lie inside `V(G)`, contradicting `G.CliqueFree 3`.
4. **Degree multiplicity `= 3`**:
   - On `V(G)`: degrees are `n + 1, n + 2, ..., 2n` (injective).
   - On `L`: degrees are `T + 1, ..., T - S + 2` (for `a < S`) and `T - S, ..., 1` (for `S ≤ a`) — disjoint strictly decreasing ranges, hence injective.
   - On `R`: degrees are `1, 2, ..., T` (injective).
   - Thus every degree occurs at most `1 + 1 + 1 = 3` times, and degree `n + 1` occurs exactly `3` times (once in `V(G)` at `0`, once in `L` at `T - (n + 1) ≥ S`, once in `R` at `n`), yielding `degreeSequenceMultiplicity H = 3`.

## Verification Result
- **Lean version**: `leanprover/lean4:v4.36.0`
- **Exit code**: `0` (0 warnings, 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`)
- **Exact `#print axioms` output**:
```text
'SimpleGraph.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
```
