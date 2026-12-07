# Green95_Palindromes — Certified Cross-Repo Bridge (2 Unlinked Theorems)

## Target (`google-deepmind/formal-conjectures`)
- **Commit SHA:** `e1528c85e79cbeb98f16943eeef9079c068c79e7`
- **File:** `FormalConjectures/GreensOpenProblems/95.lean` (lines 45–121)
- **Declarations (BOTH 100% UNLINKED `sorry`, ZERO existing `formal_proof` links, ZERO open PRs):**
  1. `Green95.green_95.variants.three_palindromes` (`@[category research solved, AMS 11]`):
     `∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 0 < n → ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n`
  2. `Green95.green_95.variants.lower_bound` (`@[category research solved, AMS 11]`):
     `∀ g : ℕ, 2 ≤ g → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x → x ^ (1 - c₁ / Real.sqrt (Real.log x)) ≤ ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ sumsOfTwo g}.ncard : ℝ)`

## Upstream Certified Proof (`google-deepmind/formal-papers-2016`)
- **Commit SHA:** `3d3df5b702825f17f4224e2964643138b20abd8e`
- **Paper:** `arxiv/1602.06208` (Cilleruelo, Luca & Baxter 2016/2018, *Every positive integer is a sum of three palindromes*) — `Papers/arxiv_1602_06208/{MainTheorem,TwoPalindromes}.lean`
- **Theorems used:**
  - `Papers.arxiv_1602_06208.every_pos_isSumOfThreePalindromes`
  - `Papers.arxiv_1602_06208.exists_pos_const_rpow_le_card_twoPalindromeSumsBelow`
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Audit:** 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` across all 14 `.lean` files.

## Composition Diagram
```
IsBaseGPalindrome g m  ◀──(2 ≤ g, List.Palindrome.iff_reverse_eq)──▶  IsPalindrome g m
        │
        ├──▶ every_pos_isSumOfThreePalindromes hg hn
        │      ──▶ green_95_variants_three_palindromes (verbatim Green95.green_95.variants.three_palindromes)
        │
        └──▶ exists_pos_const_rpow_le_card_twoPalindromeSumsBelow hg
               + {n | 0 < n ∧ n ≤ x ∧ n ∈ sumsOfTwo g} = ↑(twoPalindromeSumsBelow g x)
               ──▶ green_95_variants_lower_bound (verbatim Green95.green_95.variants.lower_bound)
```

## Our Contribution
- Standalone verbatim-statement bridge `Bridge_Green95.lean` reproducing `IsPalindrome`, `sumsOfTwo`, `green_95.variants.three_palindromes`, and `green_95.variants.lower_bound` verbatim from `FormalConjectures/GreensOpenProblems/95.lean`, identifying `IsBaseGPalindrome` with `IsPalindrome` via `List.Palindrome.iff_reverse_eq` and identifying the `Set.ncard` counting set with `Finset.card (twoPalindromeSumsBelow g x)`, with zero warnings.

## Kernel Verification (`lake env lean -j 4 Bridge_Green95.lean`)
- **Exit code:** `0` (zero errors, zero warnings)
- **Exact `#print axioms` output:**
  ```
  'LeanHarvest.Green95Bridge.green_95_variants_three_palindromes' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanHarvest.Green95Bridge.green_95_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
