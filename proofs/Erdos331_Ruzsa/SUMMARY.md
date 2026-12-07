# Erdős Problem 331 (`erdos_331.variants.ruzsa`) — Verified Lean 4 Proof

## Target
- **File**: `FormalConjectures/ErdosProblems/331.lean`
- **Theorem**: `Erdos331.erdos_331.variants.ruzsa` (Ruzsa's variant / Erdős–Freud 1984 Theorem 4)
- **Statement**:
  ```lean
  theorem erdos_331.variants.ruzsa :
      ∀ A B : Set ℕ,
      (∃ c_A > 0, (fun (n : ℕ) ↦ (count (· ∈ A) n : ℝ)) ~[atTop] (fun (n : ℕ) ↦ c_A * (n : ℝ) ^ (1 / 2 : ℝ))) →
      (∃ c_B > 0, (fun (n : ℕ) ↦ (count (· ∈ B) n : ℝ)) ~[atTop] (fun (n : ℕ) ↦ c_B * (n : ℝ) ^ (1 / 2 : ℝ))) →
      { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
        a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
        a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }.Infinite
  ```

## Proof Architecture (Pure Mathlib)
1. Assume for contradiction that the set `S` of nontrivial solutions `(a₁, a₂, b₁, b₂)` (`a₁ ≠ a₂`, `a₁ + b₂ = a₂ + b₁`) is finite.
2. Let `M₀ = 1 + max {a₁ | (a₁, a₂, b₁, b₂) ∈ S}` and `A' = A ∩ [M₀, ∞)`. Removing finitely many elements preserves `count (· ∈ A') n / √n → c_A`, and now `(a, b) ↦ (a : ℤ) - (b : ℤ)` is injective on `A' × B`.
3. For any `K : ℕ` and `L ≥ 1`, partition `[0, K * L)` into `K` intervals `I_j = [j * L, (j + 1) * L)`. Every pair `(a, b) ∈ (A' ∩ I_j) × (B ∩ I_j)` has difference `(a : ℤ) - (b : ℤ) ∈ [-L, L]`. By pairwise disjointness and injectivity:
   $$\sum_{j=0}^{K-1} |A' \cap I_j| \cdot |B \cap I_j| \le 2 L + 1.$$
4. Dividing by `L` and letting `L → ∞` yields, for every `K : ℕ`,
   $$c_A c_B \sum_{j=0}^{K-1} (\sqrt{j + 1} - \sqrt{j})^2 \le 2.$$
5. Since $(\sqrt{j + 1} - \sqrt{j})^2 \ge \frac{1}{4(j + 1)}$ and $\sum_{j=0}^{2^m - 1} \frac{1}{j + 1} \ge \frac{m}{2}$, choosing $m > 16 / (c_A c_B)$ yields a contradiction.

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos331_Ruzsa.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `megatheorem`
- `#print axioms Erdos331.erdos_331.variants.ruzsa`:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open` on `331`, `Erdos331`, `Freud`, plus full GraphQL scan of all 1,764 open PRs): zero competing open PRs touching `FormalConjectures/ErdosProblems/331.lean`.
