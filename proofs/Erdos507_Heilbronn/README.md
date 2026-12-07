# Erdos507 (`FormalConjectures/ErdosProblems/507.lean`) — Heilbronn Triangle Problem Power Lower Bound

## Status
- **Kernel-Verified**: YES (`lake env lean -j 1 Bridge_Erdos507.lean` -> exit code `0`, zero warnings, zero errors)
- **Toolchain**: `leanprover/lean4:v4.34.1` + Mathlib `d13f23b7`
- **Staged Files**: `Bridge_Erdos507.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SUMMARY.md`

## Target & Upstream Links
- **FormalConjectures Target File**:
  `/public_fast_storage/yaolin/datasets/formal_math/formal-conjectures/FormalConjectures/ErdosProblems/507.lean`
  - **`Erdos507.erdos_507.lower`** (`@[category research open, question value, AMS 51]` — **COMPLETELY UNLINKED `research open`**):
    `(lowerBest =o[atTop] erdos_507.lower.answer) ∧ (erdos_507.lower.answer ≪ α)`
    with explicit witness `erdos_507.lower.answer n = (n : ℝ) ^ (-2 + OAI.Problem355.heilbronnExponent)`
  - **`Erdos507.erdos_507.variants.lower_kps82`** (`@[category research solved, AMS 51]` — **UNLINKED**):
    `lowerBest ≪ α` (Komlós–Pintz–Szemerédi 1982: `log n / n² ≪ α(n)`)
  - **`Erdos507.erdos_507.variants.lower_erdos`** (`@[category research solved, AMS 51]` — **UNLINKED**):
    `α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2)` (Erdős's `1 / n²` lower bound)
- **Upstream Proof Slice**:
  `/public_fast_storage/yaolin/datasets/formal_math/openai-math/lean/OAI/Geometry/HeilbronnTriangle/Main.lean`
  (195 modules, 24,275 lines, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`; built cleanly via `lake build OAI.Geometry.HeilbronnTriangle.Main`, 9118/9118 jobs)

## Composition Diagram
```
OAI.Problem355.{ParameterSampling.configuration_of_law, ActualPointLaw, UniformFixedFiberCount}
  │  (produces unit-square configurations of cardinality D.sampleCard for every large odd prime r ≥ R₀)
  ▼
exists_prime_power_configuration
  │  ∀ odd prime r ≥ R₀, ∃ P ⊆ [0,1]², |P| = D.sampleCard,
  │  triangleAreasAtLeast P (D.sampleCard ^ (-2 + heilbronnExponent))
  │
  ├── [Original sharp two-sided polynomial pinching: sampleCard_pinch]
  │   cLo · r^E ≤ D.sampleCard ≤ cHi · r^E  with E = 1 + 15(3029·k + 1)
  │   using threshold B k = B^(k-1)/2 and PrimeParameterData two-sided prime bounds
  │
  ├── [Original Bertrand-postulate dense interpolation: exists_dense_unit_square_config]
  │   For ALL n ≥ N₀, take minimal qualifying odd prime r (Nat.find + Nat.exists_prime_lt_and_le_two_mul):
  │   n ≤ D.sampleCard ≤ C₀ · n, then take an n-element subset Q ⊆ P (Finset.exists_subset_card_eq)
  ▼
∀ n ≥ N₀, ∃ Q ⊆ [0,1]², |Q| = n, triangleAreasAtLeast Q (c₀ · n^(-2 + heilbronnExponent))
  │
  ├── [Unit-square to unit-disk embedding: halfEmbed (x,y) = (x/2, y/2) ∈ closedBall 0 1]
  │   • |EuclideanGeometry.triangle_area (halfEmbed a) (halfEmbed b) (halfEmbed c)| = (1/4) · triangleArea a b c
  │   • Positive minimum triangle area ⇒ ¬ Collinear ℝ (S : Set ℝ²)
  │   • Upper bound minTriangleArea T ≤ 4 on closedBall 0 1 ⇒ BddAbove for sSup (α n)
  ▼
alpha_power_lower : ∀ n ≥ N₀, (c₀ / 4) · n^(-2 + heilbronnExponent) ≤ α n
  │
  ├──► Erdos507.erdos_507.lower                (with answer n = n^(-2 + heilbronnExponent))
  ├──► Erdos507.erdos_507.variants.lower_kps82 (lowerBest ≪ α)
  └──► Erdos507.erdos_507.variants.lower_erdos (α ≫ 1 / n²)
```

## Our Mathematical Contribution
1. **Bridging from an arbitrary subsequence `n_j → ∞` to ALL sufficiently large `n`** (closing `erdos_507.lower`):
   `OAI/Geometry/HeilbronnTriangle/Main.lean` only exports `heilbronn_power_lower_bound` along an existential subsequence `n : ℕ → ℕ` with `Tendsto n atTop atTop`, whereas `FormalConjectures/ErdosProblems/507.lean` requires an asymptotic `IsBigO` bound (`answer ≪ α`) holding for **every** sufficiently large `n : ℕ`. We reach inside `ParameterSampling.configuration_of_law` to get configurations for every large odd prime `r ≥ R₀`, prove sharp two-sided polynomial pinching `cLo · r^E ≤ D.sampleCard ≤ cHi · r^E` with the exact same exponent `E = 1 + 15(3029k + 1)` (parameterized generically over `k` so the kernel never reduces `heilbronnK`), and apply Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to guarantee `n ≤ D.sampleCard ≤ C₀ · n` for every `n ≥ N₀`.
2. **Geometric & definition bridge (`[0,1]²` → `closedBall (0 : ℝ²) 1`, `triangleArea` → `EuclideanGeometry.triangle_area`)**:
   We pass to an `n`-element subset, scale by `1/2` into the closed unit disk (scaling triangle areas by `1/4`), prove exact equality between `|EuclideanGeometry.triangle_area|` and `(1/4) · OAI.Problem355.triangleArea`, prove non-collinearity (`¬ Collinear ℝ S`) from positive minimum triangle area, and prove uniform `BddAbove` (`minTriangleArea ≤ 4`) to evaluate `sSup` in `α n`.

## Exact `#print axioms` Output
Command: `lake env lean -j 1 Bridge_Erdos507.lean` (exit code `0`)
```text
'Erdos507.erdos_507.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos507.erdos_507.variants.lower_kps82' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos507.erdos_507.variants.lower_erdos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
