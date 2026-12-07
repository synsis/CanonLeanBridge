# Erdős Problem 195 (`erdos_195.variants.leq_4_bound`) — Verified Lean 4 Proof

## Target
- **File**: `FormalConjectures/ErdosProblems/195.lean`
- **Theorem**: `Erdos195.erdos_195.variants.leq_4_bound` (Adenwalla [Ad22])
- **Statement**:
  ```lean
  theorem erdos_195.variants.leq_4_bound :
      4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}
  ```

## Proof Architecture (Pure Mathlib)
Construct an explicit bijection `adenwallaPerm : ℕ ≃ ℤ` avoiding all monotone 5-term arithmetic progressions (and hence all monotone $k$-term APs for $k \ge 5$):
1. **2-adic LSB-first linear order `prec` on `ℤ`**:
   - Define `zbit x k := (x / 2^k) % 2 == 1` and show `(∀ k < m, zbit x k = zbit y k) ↔ 2^m ∣ (x - y)`.
   - Order distinct integers by the least bit `firstDiff x y` where they differ (`false < true`).
   - Prove `prec` is a strict total order with two key arithmetic properties:
     - **3-AP-free (`prec_no_3ap`)**: if $x + z = 2y$, then $y$ cannot lie strictly between $x$ and $z$ in `prec` (nor in reverse `prec`).
     - **Parity-shift invariance (`prec_shift_4ap`)**: for any $d \neq 0$, `prec x (x + d) ↔ prec (x + 2*d) (x + 3*d)` (since $2d$ is divisible by $2^{v_2(d)+1}$).
2. **Alternating rapid-growth block partition `block : ℤ → ℕ`**:
   - $P_0 = \{0\}$, $N_0 = [-16, 0)$, $P_m = [16^{2m-2}, 16^{2m})$ ($m \ge 1$), $N_m = [-16^{2m+1}, -16^{2m-1})$ ($m \ge 1$).
   - Place blocks in order $P_0, N_0, P_1, N_1, \dots$ (`block` $2m$ for $P_m$, $2m+1$ for $N_m$).
   - Inside each block, alternate the orientation of `prec` by parity of $m = \lfloor \text{block}(x)/2 \rfloor$ (`prec` for even $m$, reverse `prec` for odd $m$).
   - Every element has finitely many predecessors in this strict total order `ltZ`, so the predecessor-counting function `rank : ℤ → ℕ` is a strictly order-preserving bijection; `adenwallaPerm := rank.symm : ℕ ≃ ℤ`.
3. **Elimination of all monotone 5-APs**:
   - In any increasing 5-AP $x_0 < x_1 < x_2 < x_3 < x_4$, all negative terms must share one negative block (at most 2 terms), so $x_2, x_3, x_4 \ge 0$.
   - The three block-progression patterns ($m_2 = m_3 < m_4$, $m_2 < m_3 = m_4$, $m_2 < m_3 < m_4$) each yield a contradiction: rapid $16\times$ scale growth forces an earlier term into a later opposite-sign block, except when $x_1, x_2 \in P_{m-1}$ and $x_3, x_4 \in P_m$, which is killed by parity-shift invariance across opposite orientations!
   - Decreasing 5-APs are eliminated symmetrically by the same alternating growth and parity-shift argument.
4. Hence every $k \in \{k : \mathbb{N} \mid \forall f : \mathbb{N} \simeq \mathbb{Z}, \text{HasMonotoneAP } f\, k\}$ satisfies $k \le 4$, yielding `sSup S ≤ 4`.

## Kernel Verification (Lean `v4.36.0`)
- File: `Bridge_Erdos195_Adenwalla.lean`
- Compiler status: exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `megatheorem`
- `#print axioms Erdos195.erdos_195.variants.leq_4_bound`:
  `[propext, Classical.choice, Quot.sound]`
- Live PR check (`gh pr list -R google-deepmind/formal-conjectures --state open` on `195`, `Erdos195`, `Adenwalla`, plus full GraphQL scan): zero competing open PRs touching `FormalConjectures/ErdosProblems/195.lean` (and non-overlapping with staged `Erdos195_Leq5`).
