# Erdos36_MinimumOverlap — Certified Cross-Repo Bridge (2 Unlinked Lower Bounds)

## Targets (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **File:** `FormalConjectures/ErdosProblems/36.lean` (lines 38–316)
- **Declarations (BOTH 100% UNLINKED `sorry`, ZERO existing `formal_proof` links, ZERO conflicting open PRs — open PRs #9297/#9330 only touch `erdos_36.variants.{lower,upper}`):**
  1. `Erdos36.minimum_overlap.variants.lower.white_2022` (`@[category research solved, AMS 5 11]`):
     `0.379005 ≤ atTop.liminf MinOverlapQuotient`
  2. `Erdos36.minimum_overlap.variants.lower.haugland_1996` (`@[category research solved, AMS 5 11]`):
     `(4 - 15 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) < atTop.liminf MinOverlapQuotient`

## Upstream Certified Proof (`google-deepmind/formal-papers-2022`)
- **Commit SHA:** `52d0e0da7256318b16298f175e93b54a529e2bbd`
- **Paper:** `arxiv/2201.05704` (Ethan Patrick White 2022, *Erdős' minimum overlap problem*) — `Papers/arxiv_2201_05704/MainBound.lean` (lines 1349 & 1376)
- **Theorems used:**
  - `Papers.arxiv_2201_05704.theorem_one_overlapSupNorm`
  - `Papers.arxiv_2201_05704.sqrt_four_sub_sqrt_fifteen_lt_theorem_one_bound`
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` across all 14 `.lean` files.

## Composition Diagram
```
Balanced partition (A, B) of {1, ..., 2n}  (n ≥ 1)
        │  stepFun n A := ∑ a ∈ A, 1_{[-1 + (a-1)/n, -1 + a/n)}
        ▼
IsAdmissibleDensity (stepFun n A)
        │  exact piecewise-linear cross-correlation for n*x = k + θ (θ ∈ [0, 1)):
        │  overlapFunction (stepFun n A) x
        │    = ((1 - θ) * Overlap A B (-k) + θ * Overlap A B (-(k+1))) / n
        │    ≤ MaxOverlap A B / n
        ▼
0.379005 ≤ overlapSupNorm (stepFun n A) ≤ MaxOverlap A B / n   (via theorem_one_overlapSupNorm)
        │  infimum over balanced partitions (A, B) ⇒ 0.379005 ≤ M(n) / n for all n ≥ 1
        ▼
minimum_overlap_variants_lower_white_2022 : 0.379005 ≤ atTop.liminf MinOverlapQuotient
        │  + sqrt_four_sub_sqrt_fifteen_lt_theorem_one_bound
        ▼
minimum_overlap_variants_lower_haugland_1996 : (4 - 15^(1/2))^(1/2) < atTop.liminf MinOverlapQuotient
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Erdos36.lean` reproducing `Overlap`, `MaxOverlap`, `M`, `MinOverlapQuotient`, and both lower-bound theorems verbatim from `FormalConjectures/ErdosProblems/36.lean`, and proving the complete, exact discrete-to-continuous step-function embedding (measurability, unit integral, a.e. complementary density identity, and exact piecewise-linear cross-correlation bound) connecting White's continuous bound `theorem_one_overlapSupNorm` to discrete `M(n) / n` with zero error term and zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Erdos36.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Erdos36Bridge.minimum_overlap_variants_lower_white_2022' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Erdos36Bridge.minimum_overlap_variants_lower_haugland_1996' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
