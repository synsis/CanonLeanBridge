# Erdős Problem 481 (`erdos_481`, Klarner 1982) — Verified Lean 4 Proof

## Target
- **File**: `FormalConjectures/ErdosProblems/481.lean`
- **Theorem**: `Erdos481.erdos_481` (Klarner 1982)
- **Statement**:
  ```lean
  theorem erdos_481 {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
      (hab : 1 < ∑ i, (1 : ℝ) / a i) :
      ∃ k, ¬ ((T a b)^[k] [1]).Nodup
  ```

## Proof Architecture (Pure Mathlib)
- Bijects the list `(T a b)^[k] [1]` with the evaluations `evalWord a b w` of all length-`k` words `w : Fin k → Fin r` starting at `1`.
- Groups all words `w : Fin k → Fin r` by letter-count composition `comp w : Fin r → Fin (k + 1)` (`≤ (k + 1) ^ r` compositions).
- Expands `S ^ k = (∑ i, 1 / a i) ^ k = ∑ w, (∏ j, a (w j))⁻¹ = ∑ c, #W_c / P(c)` where `P(c) = ∏ i, a i ^ (c i)`.
- Proves by induction on word length that every `w ∈ W_c` satisfies `evalWord a b w ≤ (1 + k * B) * P(c)` where `B = Finset.univ.sup b`.
- If `evalWord a b` were injective for all `k`, then `#W_c ≤ (1 + k * B) * P(c) + 1 ≤ (2 + k * B) * P(c)` for every `c`, yielding `S ^ k ≤ (k + 1) ^ r * (2 + k * B)` for all `k`, contradicting `S > 1` (`tendsto_pow_const_div_const_pow_of_one_lt`).

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos481_Klarner.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `megatheorem`
- `#print axioms Erdos481.erdos_481`:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open`): zero competing PRs on `481`, `erdos_481`, `Erdos481`, or `Klarner`.
