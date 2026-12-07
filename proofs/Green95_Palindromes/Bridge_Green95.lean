import Papers.arxiv_1602_06208.MainTheorem

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `Green95` (2 Unlinked Theorems)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/GreensOpenProblems/95.lean`, lines 45–121;
both targets are **100% UNLINKED `sorry`**, zero `formal_proof` links, zero open PRs):

1. `Green95.green_95.variants.three_palindromes` (`@[category research solved, AMS 11]`):
   `∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 0 < n → ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n`

2. `Green95.green_95.variants.lower_bound` (`@[category research solved, AMS 11]`):
   `∀ g : ℕ, 2 ≤ g → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x → x ^ (1 - c₁ / Real.sqrt (Real.log x)) ≤ ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ sumsOfTwo g}.ncard : ℝ)`

Source certified proof (`google-deepmind/formal-papers-2016`,
SHA `3d3df5b702825f17f4224e2964643138b20abd8e`,
`arxiv/1602.06208/Papers/arxiv_1602_06208/{MainTheorem,TwoPalindromes}.lean`,
Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

  - `Papers.arxiv_1602_06208.every_pos_isSumOfThreePalindromes`
  - `Papers.arxiv_1602_06208.exists_pos_const_rpow_le_card_twoPalindromeSumsBelow`
  (pure 3-axiom kernel proof: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms).
-/

namespace LeanHarvest.Green95Bridge

/-- Verbatim from `FormalConjectures/GreensOpenProblems/95.lean`. -/
def IsPalindrome (g m : ℕ) : Prop :=
  (Nat.digits g m).reverse = Nat.digits g m

/-- Verbatim from `FormalConjectures/GreensOpenProblems/95.lean`. -/
def sumsOfTwo (g : ℕ) : Set ℕ :=
  {n | ∃ p q, IsPalindrome g p ∧ IsPalindrome g q ∧ p + q = n}

private lemma isBaseGPalindrome_iff_isPalindrome {g m : ℕ} (hg : 2 ≤ g) :
    Papers.arxiv_1602_06208.IsBaseGPalindrome g m ↔ IsPalindrome g m := by
  rw [Papers.arxiv_1602_06208.isBaseGPalindrome_iff, List.Palindrome.iff_reverse_eq, IsPalindrome]
  exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩

/-- Verbatim statement of `Green95.green_95.variants.three_palindromes` from
`FormalConjectures/GreensOpenProblems/95.lean` (unlinked `sorry`). -/
theorem green_95_variants_three_palindromes :
    ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 0 < n →
      ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n := by
  intro g hg n hn
  have hg2 : 2 ≤ g := by omega
  obtain ⟨p, q, r, hp, hq, hr, hsum⟩ :=
    Papers.arxiv_1602_06208.isSumOfThreePalindromes_iff.mp
      (Papers.arxiv_1602_06208.every_pos_isSumOfThreePalindromes hg hn)
  exact ⟨p, q, r,
    (isBaseGPalindrome_iff_isPalindrome hg2).mp hp,
    (isBaseGPalindrome_iff_isPalindrome hg2).mp hq,
    (isBaseGPalindrome_iff_isPalindrome hg2).mp hr,
    hsum.symm⟩

/-- Verbatim statement of `Green95.green_95.variants.lower_bound` from
`FormalConjectures/GreensOpenProblems/95.lean` (unlinked `sorry`). -/
theorem green_95_variants_lower_bound :
    ∀ g : ℕ, 2 ≤ g → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x →
      x ^ (1 - c₁ / Real.sqrt (Real.log x)) ≤
        ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ sumsOfTwo g}.ncard : ℝ) := by
  intro g hg
  obtain ⟨c₁, hc₁, hbound⟩ :=
    Papers.arxiv_1602_06208.exists_pos_const_rpow_le_card_twoPalindromeSumsBelow hg
  refine ⟨c₁, hc₁, fun x hx => ?_⟩
  have hset :
      ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ sumsOfTwo g} : Set ℕ) =
        ((Papers.arxiv_1602_06208.twoPalindromeSumsBelow g x : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      Papers.arxiv_1602_06208.mem_twoPalindromeSumsBelow,
      Papers.arxiv_1602_06208.isSumOfTwoPalindromes_iff, sumsOfTwo]
    have hfl : n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x := Nat.le_floor_iff (by linarith : 0 ≤ x)
    constructor
    · rintro ⟨hpos, hle, p, q, hp, hq, hsum⟩
      exact ⟨hpos, hfl.mpr hle, p, q,
        (isBaseGPalindrome_iff_isPalindrome hg).mpr hp,
        (isBaseGPalindrome_iff_isPalindrome hg).mpr hq,
        hsum.symm⟩
    · rintro ⟨hpos, hle, p, q, hp, hq, hsum⟩
      exact ⟨hpos, hfl.mp hle, p, q,
        (isBaseGPalindrome_iff_isPalindrome hg).mp hp,
        (isBaseGPalindrome_iff_isPalindrome hg).mp hq,
        hsum.symm⟩
  rw [hset, Set.ncard_coe_finset]
  exact hbound x hx

#print axioms green_95_variants_three_palindromes
#print axioms green_95_variants_lower_bound

end LeanHarvest.Green95Bridge
