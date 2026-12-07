# Bridge Summary: `Erdos1129` (`three_nodes`, Pure Mathlib)

## Targets
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1129.lean`
- **Theorem closed (1)**:
  1. `Erdos1129.erdos_1129.variants.three_nodes` (**Bernstein [Be31] unique canonical 3-node Lebesgue minimiser**):
     ```lean
     theorem erdos_1129.variants.three_nodes :
         {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
           lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4
     ```
- **Open PR overlap**: **ZERO** (PR `#8520` only links `free_nodes_not_unique` and `chebyshev_upper_bound`; verified via `gh pr diff 8520`, and `"three_nodes"` search returned `[]`).

## Dependencies
- **Pure Mathlib** (`leanprover/lean4:v4.36.0`, zero `PaperLib` / `TauCeti` imports).
- Verbatim definitions copied from `FormalConjectures/ErdosProblems/1129.lean` (`IsNodeSet`, `lebesgueFunction`, `lebesgueConstant`, `IsCanonical`, `IsMinimiser`).

## Proof Architecture
- For any 3-node set $x_0 < x_1 < x_2$ in $[-1, 1]$, set $u = x_1 - x_0 > 0$ and $v = x_2 - x_1 > 0$.
- Evaluating $L_x$ directly at the two midpoints $t_1 = (x_0 + x_1)/2 \in [-1, 1]$ and $t_2 = (x_1 + x_2)/2 \in [-1, 1]$ yields
  $$L_x(t_1) = 1 + \frac{u^2}{2(u + v)v}, \qquad L_x(t_2) = 1 + \frac{v^2}{2(u + v)u}.$$
- By $2u^2 - (u+v)v = (u-v)(2u+v)$ and $2v^2 - (u+v)u = (v-u)(2v+u)$, $\max(L_x(t_1), L_x(t_2)) \ge 5/4$, with strict inequality whenever $u \ne v$.
- For $x_* = ![-1, 0, 1]$, direct sign evaluation on $[-1, 0]$ and $[0, 1]$ yields $L_{x_*}(t) = 5/4 - (|t| - 1/2)^2 \le 5/4$, hence $\Lambda(x_*) = 5/4$.
- Consequently $x_*$ is a canonical minimiser, and any canonical minimiser satisfies $x_0 = -1$, $x_2 = 1$, and $u = v$, forcing $x_1 = 0$.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos1129.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos1129.erdos_1129.variants.three_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
