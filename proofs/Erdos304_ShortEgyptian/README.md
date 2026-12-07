# Verified Bridge: `OAI/NumberTheory/ShortEgyptian` → `FormalConjectures/ErdosProblems/304`

## Target Statements Closed
- **FormalConjectures File**: `FormalConjectures/ErdosProblems/304.lean` (`namespace Erdos304`)
- **UNLINKED `research solved` Theorems Closed (0 open PRs)**:
  1. `Erdos304.erdos_304.variants.upper_1950` (`@[category research solved, AMS 11]`):
     `(fun b => (smallestCollectionTo b : ℝ)) =O[atTop] (fun b => Real.log b / Real.log (Real.log b))`
  2. `Erdos304.erdos_304.variants.upper_1985` (`@[category research solved, AMS 11]`):
     `(fun b => (smallestCollectionTo b : ℝ)) =O[atTop] (fun b => Real.sqrt (Real.log b))`
- **Also Verified Under Exact Verbatim Signatures**:
  3. `Erdos304.upper_bound` (`@[category research solved, question, AMS 11]`):
     `(fun b : ℕ => (smallestCollectionTo b : ℝ)) =O[atTop] (fun b : ℕ => Real.log (Real.log b))`
  4. `Erdos304.erdos_304.variants.lower_1950` (`@[category research solved, AMS 11]`):
     `(fun b : ℕ => Real.log (Real.log b)) =O[atTop] (fun b => (smallestCollectionTo b : ℝ))`

## Upstream Proof Source
- **Repository**: `openai/math` (`OAI.NumberTheory.ShortEgyptian.Main`, 58 modules, Lean 4.34.1 + Mathlib `d13f23b7`)
- **Upstream Theorem**: `OAI.ShortEgyptian.main` (`lean/OAI/NumberTheory/ShortEgyptian/Main.lean#L33`)
- **Audit**: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`.

## Bridge Architecture & Our Contribution
```
OAI.ShortEgyptian.main
  │  (∃ c₁ c₂ > 0, ∀ b ≥ b₀, c₁ * log(log b) ≤ maxMinLength b ≤ c₂ * log(log b))
  ▼
unitFractionExpressible_eq_oai  (Finset ℕ ↔ strictly increasing List ℕ via Finset.sort / List.toFinset)
  │
  ▼
smallestCollection_eq_minLength  &  smallestCollectionTo_eq_maxMinLength
  │
  ├──▶ Erdos304.upper_bound               (N(b) =O log log b)
  │      ├──▶ Erdos304.erdos_304.variants.upper_1985  (N(b) =O √(log b), via log(x) ≤ 2√x)
  │      └──▶ Erdos304.erdos_304.variants.upper_1950  (N(b) =O log b / log log b, via (log log b)² ≤ 4 log b)
  └──▶ Erdos304.erdos_304.variants.lower_1950         (log log b =O N(b))
```

## Kernel Verification
- **Command**: `PATH="/dev/shm/lean_v4341/bin:$PATH" lake env lean -j 1 Bridge_Erdos304.lean`
- **Exit Code**: `0` (zero warnings, 13s)
- **Exact `#print axioms` Output**:
```
'Erdos304.erdos_304.variants.upper_1950' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos304.erdos_304.variants.upper_1985' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos304.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos304.erdos_304.variants.lower_1950' depends on axioms: [propext, Classical.choice, Quot.sound]
```
