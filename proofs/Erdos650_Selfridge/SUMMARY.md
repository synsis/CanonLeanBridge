# Erdos650_Selfridge

- **Target:** `FormalConjectures/ErdosProblems/650.lean#L106-L107` — `Erdos650.erdos_650.variants.erdos_selfridge` (`∀ m : ℕ, f (m ^ 2) ≤ 2 * m`, `@[category research solved, AMS 5 11]`, 100% unlinked; live PR `#8798` only covers `erdos_suranyi`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** For $m \ge 1$, sets $K = m^2 + m$, $P = K!$, $u_i = i P$ ($1 \le i \le m$), $v_j = m j P$ ($1 \le j \le m$), $M_0 = 4 K P + 1$, and $N = 6 K P$. The $m^2$ integers $a_{i, j} = M_0 + u_i + v_j \in [1, N]$ are pairwise coprime (since $a_{i, j} \equiv 1 \pmod P$ and $|a_{i, j} - a_{i', j'}| = |(i + m j) - (i' + m j')| P$ with the first factor $\le K$ dividing $P$). By `Nat.chineseRemainderOfFinset`, pick $c \ge M_0 + N + 2$ with $c \equiv u_i \pmod{a_{i, j}}$ for all $i, j$, and set $x = c - M_0 \ge 1$. For every $a_{i, j} \in A$, its only multiples in $(x, x + 2N)$ are the two consecutive multiples $c - u_i$ and $c + M_0 + v_j$, so every divisible element in $(x, x + 2N)$ lands in a $2m$-element set, forcing $r \le 2m$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Erdos650_Selfridge.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms Erdos650.erdos_650.variants.erdos_selfridge`: `[propext, Classical.choice, Quot.sound]`.
