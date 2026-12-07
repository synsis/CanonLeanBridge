# Bridge Summary: `Erdos1121` (`higher_dimension`, Pure Mathlib)

## Targets
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1121.lean`
- **Theorem closed (1)**:
  1. `Erdos1121.erdos_1121.variants.higher_dimension` (**Goodman–Goodman [GoGo45] higher-dimensional ball covering theorem**):
     ```lean
     theorem erdos_1121.variants.higher_dimension {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
         (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
         (hsep : ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), v ≠ 0 →
           (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
           (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i))) :
         ∃ z : EuclideanSpace ℝ (Fin d),
           (⋃ i, Metric.closedBall (c i) (r i)) ⊆ Metric.closedBall z (∑ i, r i)
     ```
- **Open PR overlap**: **ZERO** (live `gh pr list --state open --search "1121"` returned `[]`, and `"Goodman"` returned only unrelated problems 588, 211, 719).

## Dependencies
- **Pure Mathlib** (`leanprover/lean4:v4.36.0`, zero `PaperLib` / `TauCeti` imports).

## Proof Architecture
- For `n = 0`, `z = 0` covers the empty union.
- For `n > 0`, let $R = \sum_i r_i > 0$ and take the radius-weighted centroid $z = R^{-1} \sum_i r_i c_i$.
- For any $p \in \overline{B}(c_{i_0}, r_{i_0})$ with $p \ne z$, project along the unit vector $v = (p - z) / \|p - z\|$, letting $x_i = \langle v, c_i \rangle$, $A = \min_i (x_i - r_i)$, and $B = \max_i (x_i + r_i)$.
- The non-separation hypothesis `hsep` implies that every $t \in (A, B)$ lies in at least one projected interval $[x_i - r_i, x_i + r_i]$.
- Sorting all $2n$ endpoints $\{x_i \pm r_i\}$ into $A = t_0 < t_1 < \dots < t_m = B$, each elementary subinterval $[t_j, t_{j+1}]$ has coverage multiplicity $c_j \ge 1$. Telescoping $t_k$ and $t_k^2 / 2$ yields
  $$2\left(R B - \sum_i r_i x_i\right) = \sum_j c_j (t_{j+1} - t_j)\left(B - \frac{t_j + t_{j+1}}{2}\right) \le \frac{(B - A)^2}{2} + (B - A)(2R - (B - A)) = 2R^2 - \frac{(2R - (B - A))^2}{2} \le 2R^2,$$
  whence $\|p - z\| = \langle v, p \rangle - \langle v, z \rangle \le B - \langle v, z \rangle \le R$.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos1121.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'BridgeErdos1121.Erdos1121.erdos_1121.variants.higher_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
