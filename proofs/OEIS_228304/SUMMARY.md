# OEIS_228304

- **FormalConjectures Target:** `FormalConjectures/OEIS/228304.lean`
- **Declarations (2 `research solved` theorems — completes the entire file!):**
  1. `OeisA228304.conjecture_1`:
     ```lean
     theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
         let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
         A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p]
     ```
  2. `OeisA228304.conjecture_2`:
     ```lean
     theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
         let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
         C.det ≡ 1 [ZMOD p]
     ```
- **Live Open PR Check (proxy unset):** 0 open PRs on `google-deepmind/formal-conjectures` across `228304`, `A228304`.
- **Lean / Mathlib:** `leanprover/lean4:v4.36.0`, pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Proof Overview:**
  1. By Lucas's theorem (`Choose.choose_modEq_choose_mod_mul_choose_div`), for every odd prime `p` and `p ≤ n ≤ 2 * (p - 1)`:
     - `a n ≡ (1 + (-1)^p) * a (n - p) = 0 [ZMOD p]`
     - `c n ≡ (2 + 2 * (-1)^p) * c (n - p) = 0 [ZMOD p]` (using `((2 * (p + s)).choose (p + s) : ZMod p) = 2 * ((2 * s).choose s : ZMod p)` for `s < p`).
  2. Consequently, both `p × p` Hankel matrices `(f (i + j))` are anti-upper-triangular modulo `p`. Reversing rows via `Fin.revPerm` (whose sign is `(-1) ^ (p / 2) = (-1) ^ ((p - 1) / 2)`) produces a lower-triangular matrix over `ZMod p` with constant diagonal `(f (p - 1) : ZMod p)`, so `det ≡ (-1)^((p - 1)/2) * f(p - 1)^p ≡ (-1)^((p - 1)/2) * f(p - 1) [ZMOD p]`.
  3. Using `((p - 1).choose k : ZMod p) = (-1)^k` for `k < p`:
     - `a (p - 1) ≡ ∑ k < p, (-1)^k = 1 [ZMOD p]`, giving `A.det ≡ (-1)^((p - 1)/2) [ZMOD p]`.
     - In `c (p - 1)`, all terms with `k ≠ (p - 1)/2` vanish mod `p` (`p ∣ (2 * s).choose s` for `(p - 1)/2 < s < p`), leaving `k = (p - 1)/2`, which equals `(-1)^((p - 1)/2)` mod `p`, giving `C.det ≡ (-1)^((p - 1)/2) * (-1)^((p - 1)/2) = 1 [ZMOD p]`.
- **Verification:**
  - `lake env lean -j 4 Bridge_OEIS_228304.lean` → exit code `0`, ZERO warnings.
  - `#print axioms` → `[propext, Classical.choice, Quot.sound]` for BOTH theorems.
  - 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
