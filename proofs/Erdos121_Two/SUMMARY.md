# Erdős Problem 121 (`erdos_121.variants.two`) — Verified Lean 4 Proof

## Target
- **File**: `FormalConjectures/ErdosProblems/121.lean`
- **Theorem**: `Erdos121.erdos_121.variants.two` (Erdős–Sós–Sárközy [ESS95])
- **Statement**:
  ```lean
  theorem erdos_121.variants.two :
      (fun N : ℕ => (F 2 N : ℝ)) ~[atTop] fun N : ℕ => 6 / Real.pi ^ 2 * N
  ```

## Proof Architecture (Pure Mathlib)
1. **Exact characterization of $F_2(N)$**: Prove `F 2 N = ((Finset.Icc 1 N).filter Squarefree).card`.
   - Lower bound: distinct squarefree integers cannot multiply to a square because every prime exponent is in `{0, 1}`.
   - Upper bound: mapping each element of a pairwise-nonsquare-product subset $A \subseteq \{1, \dots, N\}$ to its squarefree part $\prod_{v_p(n) \text{ odd}} p \in [1, N]$ is injective.
2. **Möbius inversion identity**: Using the largest square divisor root $r = \prod p^{\lfloor v_p(m)/2 \rfloor}$ and `ArithmeticFunction.moebius_mul_coe_zeta`, prove
   $$\#\{m \in [1, N] : \text{Squarefree } m\} = \sum_{d=1}^{\lfloor \sqrt{N} \rfloor} \mu(d) \left\lfloor \frac{N}{d^2} \right\rfloor.$$
3. **Asymptotic evaluation**:
   - Replacing $\lfloor N/d^2 \rfloor$ by $N/d^2$ introduces error at most $\sqrt{N}/N \to 0$.
   - Writing $S(M) = \sum_{d=1}^M \mu(d)/d^2$ and $Z(M) = \sum_{k=1}^M 1/k^2 \to \pi^2/6$ (`hasSum_zeta_two`), splitting $S(M) Z(M)$ into $dk \le M$ (sum $= 1$ by $\sum_{d \mid n} \mu(d) = \mathbf{1}_{n=1}$) and $dk > M$ (bounded by $4/\lfloor\sqrt{M}\rfloor \to 0$) yields $S(M) \to 6/\pi^2$.

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos121_Two.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `megatheorem`
- `#print axioms Erdos121.erdos_121.variants.two`:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open` on `121`, `Erdos121`, `ESS95`, plus full GraphQL scan of all 1,764 open PRs): zero competing open PRs touching `FormalConjectures/ErdosProblems/121.lean`.
