# Mahler32_FLP (`FormalConjectures/Wikipedia/Mahler32.lean`)

## Certified Target
- `Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington` (`FormalConjectures/Wikipedia/Mahler32.lean`, lines 55–58):
  ```lean
  theorem mahler_conjecture.variants.flatto_lagarias_pollington (p q : ℕ) (hq : 1 < q)
      (hpq : p.Coprime q) (hpq' : q < p) : 1 / p ≤ Ω (p / q)
  ```
- Status: **100% pure Mathlib `v4.36.0`**, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`, exit code `0`, ZERO warnings.
- Axioms (`#print axioms Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington`): `[propext, Classical.choice, Quot.sound]`.
- Live PR audit (proxy vars unset): PR `#7900` only proves the textbook lemma `mahler_conjecture.variants.consequence`; **0 competing open PRs** on `flatto_lagarias_pollington`.

## Proof Summary
For any $\theta > 0$, let $x_n = \theta (p/q)^n = k_n + r_n$ with $k_n = \lfloor x_n \rfloor$ and $r_n = \{x_n\}$. Suppose $\limsup r_n - \liminf r_n < 1/p$, and choose $a < b$ with $b - a < 1/p$ such that $r_n \in (a, b)$ for all $n \ge N$.
1. The integer sequence $c_n = q k_{n+1} - p k_n = p r_n - q r_{n+1}$ lies in $(pa - qb, pb - qa)$, an interval of length $(p + q)(b - a) < 2$, so $c_n \in \{c_0, c_0 + 1\}$ for all $n \ge N$.
2. Thus $r_{n+1} = f_{w_n}(r_n)$ evolves under an injective piecewise-affine expanding map of slope $p/q > 1$ on two disjoint closed intervals $A_0 < B_0$ with positive output gap $g_0 = f_A(a_1) - f_B(b_2) \ge (1 - p(b - a))/q > 0$ satisfying $f_B(B_0) < f_A(A_0)$.
3. **Rauzy first-return induction (`rauzy_eventuallyPeriodic`):** Whenever the output gap $(f_B(b_2), f_A(a_1))$ cuts one of the two intervals, passing to the first-return sequence on the uncut interval plus the outer subinterval preserves all invariants while multiplying the gap by at least $p/q > 1$ without increasing the total span $b_2 - a_1$. By induction on $K$ with $b_2 - a_1 < g_0 (p/q)^K$, the process terminates in finitely many steps with a constant or alternating symbolic itinerary, lifting back (`eventuallyPeriodic_of_return`) to eventual periodicity of $c_n$.
4. **Arithmetic contradiction (`not_eventuallyPeriodic_diff`):** Eventual periodicity $c_{n+T} = c_n$ ($T \ge 1$) implies $q^T k_{M+(m+1)T} - p^T k_{M+mT} = C_T$ for all $m \ge 0$. Defining $u_m = (p^T - q^T) k_{M+mT} + C_T$ gives $(q^T)^m u_m = (p^T)^m u_0$. Since $\gcd(p, q) = 1$ and $q^T \ge 2$, $(q^T)^m \mid u_0$ for all $m$, forcing $u_0 = 0$ and $k_{M+mT}$ constant, contradicting $\theta (p/q)^n \to \infty$.
