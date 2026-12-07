# Bridge Summary: `Erdos876.erdos_876.variants.density_zero` (**Erdős 1962 Theorem I — Subset-Sum-Free Sets Have Natural Density 0**)

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/ErdosProblems/876.lean` (live-verified ZERO open PRs covering `density_zero`; PR `#8873` only touches `parts.i`)
- **Support definitions**:
  - `Erdos876.IsSubsetSumFree` reproduced verbatim from `FormalConjectures/ErdosProblems/876.lean`
  - `subsetSums` (from `FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean`) and `Set.partialDensity`, `Set.HasDensity` (from `FormalConjecturesForMathlib/Data/Set/Density.lean`) reproduced as semantically faithful standalone adaptations (inlining section parameters / qualified names without altering the target statement)
- **Unlinked `research solved` theorem closed**:
  - `Erdos876.erdos_876.variants.density_zero` (`@[category research solved, AMS 11]`, UNLINKED): every infinite subset-sum-free set $A \subseteq \mathbb{N}$ (no $a \in A$ is a sum of distinct strictly smaller elements of $A$) satisfies `A.HasDensity 0`.

## Proof Architecture
```text
Pick any k ≥ 1 and let a₀ < a₁ < ⋯ < a_{k-1} be the first k elements of A (via Nat.nth),
with M = a_{k-1}, prefix sums s_j = ∑_{t < j} a_t (0 ≤ j ≤ k), and S = s_k.
        │
        ▼  [For F_hi = {x ∈ A ∩ [0, N) | x > M}, the k+1 translates F_hi + s_j (0 ≤ j ≤ k)
            are pairwise disjoint: if x + s_i = y + s_j with i < j, then x = y + ∑_{i ≤ t < j} a_t
            with y > M ≥ a_t, contradicting IsSubsetSumFree A at x.]
(k + 1) · |F_hi| ≤ N + S   ⇒   |A ∩ [0, N)| / N ≤ 1/(k + 1) + ((k+1)(M+1) + S)/((k+1)N)
        │
        ▼  [Choose k > 2/ε and N large enough]
Erdos876.erdos_876.variants.density_zero  (A.HasDensity 0)
```

## Verification Result
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos876_DensityZero.lean
```
- **Exit code**: `0` (zero warnings, zero errors)
- **Exact `#print axioms` output**:
```text
'Erdos876.erdos_876.variants.density_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
