# Bridge Summary: `Erdos1136` (`mueller` + `upper_bound`, Pure Mathlib)

## Targets
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1136.lean`
- **Theorems closed (2)**:
  1. `Erdos1136.erdos_1136.variants.mueller` (**Müller [Mu11] explicit density-$1/2$ construction**):
     ```lean
     theorem erdos_1136.variants.mueller :
         AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2)
     ```
  2. `Erdos1136.erdos_1136.variants.upper_bound` (**Müller [Mu11] sharp upper bound $\underline{d}(A) \le 1/2$**):
     ```lean
     theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
         A.lowerDensity ≤ 1 / 2
     ```
- **Open PR overlap**: **ZERO** (PR `#6870` only touches `erdos_1136.variants.multiples_of_three`, neither `mueller` nor `upper_bound`; `"mueller"` search returned `[]`).

## Dependencies
- **Pure Mathlib** (`leanprover/lean4:v4.36.0`, zero `PaperLib` / `TauCeti` imports).
- Verbatim definitions copied from `FormalConjecturesForMathlib/Data/Set/Density.lean` (`Set.partialDensity`, `Set.lowerDensity`, `Set.HasDensity`) and `FormalConjectures/ErdosProblems/1136.lean` (`AvoidsPowersOfTwo`, `muellerSet`).

## Proof Architecture
1. **`erdos_1136.variants.mueller`**:
   - Elements of `muellerPiece i = {n | n ≡ 3 * 2^i [MOD 2^(i+2)]}` have the exact form $2^i (4u + 3)$.
   - For $a = 2^i (4u+3)$ and $b = 2^j (4v+3)$ with $i \le j$: if $i = j$ then $a+b = 2^{i+1}(2(u+v)+3)$; if $i < j$ then $a+b = 2^i(4u+3+2^{j-i}(4v+3))$. In both cases $a+b$ has an odd divisor $\ge 3$, so $a+b \ne 2^k$.
   - The pieces `muellerPiece i` are pairwise disjoint (distinguished by 2-adic valuation), each satisfying $N / 2^{i+2} \le |M_i \cap [0, N)| \le N / 2^{i+2} + 1$. Truncating at $K$ with tail bounded by $\{n < N \mid 2^K \mid n\}$ yields $\frac{1}{2} - 2^{-(K+1)} - K/N \le \frac{|M \cap [0, N)|}{N} \le \frac{1}{2} + 2^{-(K+1)} + (K+1)/N$, proving `muellerSet.HasDensity (1 / 2)`.
2. **`erdos_1136.variants.upper_bound`**:
   - For any $k \ge 1$, the map $x \mapsto 2^k - x$ injects $S = A \cap (0, 2^k)$ into $(0, 2^k) \setminus A$ because $A$ avoids sums equal to $2^k$.
   - Hence $2 |S| \le 2^k - 1$, so $|S| \le 2^{k-1} - 1$ and $|A \cap [0, 2^k)| \le 2^{k-1}$, giving `A.partialDensity Set.univ (2 ^ k) ≤ 1 / 2` for every $k \ge 1$, whence `A.lowerDensity ≤ 1 / 2`.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos1136.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos1136.erdos_1136.variants.mueller' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Erdos1136.erdos_1136.variants.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
