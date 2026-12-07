# Bridge Summary: `Erdos1218` (`same_first_target`, Pure Mathlib)

## Targets
- **FormalConjectures file**: `FormalConjectures/ErdosProblems/1218.lean`
- **Theorem closed (1)**:
  1. `Erdos1218.erdos_1218.variants.same_first_target` (**ZFC negative partition relation $\aleph_{\beta+1} \not\to (\aleph_{\beta+1}, 4, 4, \ldots)^3$ for $\beta = \omega_{\omega+1}$**):
     ```lean
     theorem erdos_1218.variants.same_first_target :
         ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1) + 1)) 4)
     ```
- **Open PR overlap**: **ZERO** (live `gh pr list --state open --search "1218"` returned only PR #9295 touching `1173.lean`; `"cardinalPartitionRel"` returned only PRs touching `1220.lean` and `474.lean`).

## Dependencies
- **Pure Mathlib** (`leanprover/lean4:v4.36.0`, zero `PaperLib` / `TauCeti` imports).
- Verbatim definitions copied from `FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean` (`Combinatorics.cardinalPartitionRel`) and `FormalConjectures/ErdosProblems/1218.lean` (`Erdos1218.targets`).

## Proof Architecture
- Proved generally for every ordinal $\beta$: $\aleph_{\beta+1} \not\to (\aleph_{\beta+1}, 4, 4, \ldots)^3$ in ZFC.
- Set $A = (\omega_{\beta+1}).\text{ToType}$ (carrying its canonical well-order $<$ and cardinality $\aleph_{\beta+1}$). Since $\aleph_{\beta+1} = \mathrm{succ}(\aleph_\beta) \le 2^{\aleph_\beta} = \#((\omega_\beta).\text{ToType} \to \mathrm{Bool})$, fix an injection $e : A \hookrightarrow ((\omega_\beta).\text{ToType} \to \mathrm{Bool})$ and pull back the lexicographic linear order $<_L$ onto $A$.
- Colour each $3$-element subset $\{x <_L y <_L z\}$ with colour $1$ if $y < x \land y < z$, and colour $0$ otherwise.
- **No $4$-set is homogeneous for any colour $i \ne c_0$**: for $w <_L x <_L y <_L z$ in a $4$-element subset $H$, colour $i$ must be $c_1$, so $\{w, x, y\}$ forces $x < y$ while $\{x, y, z\}$ forces $y < x$, contradiction.
- **No $\aleph_{\beta+1}$-set is homogeneous for colour $c_0$**: $H$ splits into $H_1 = \{y \in H \mid \forall x \in H, x <_L y \to x < y\}$ and $H_2 = \{y \in H \mid \forall z \in H, y <_L z \to z < y\}$. If $\#H = \aleph_{\beta+1}$, one of $H_1, H_2$ has cardinality $\aleph_{\beta+1}$ and hence order type $\omega_{\beta+1}$ under $<$, yielding a strictly $<_L$-increasing map $(\omega_{\beta+1}).\text{ToType} \to ((\omega_\beta).\text{ToType} \to \mathrm{Bool})$ (after pointwise Boolean negation for $H_2$).
- By well-founded induction on $\gamma : (\omega_\beta).\text{ToType}$ using regularity of $\aleph_{\beta+1} = (\omega_{\beta+1}).\mathrm{cof}$, every coordinate eventually stabilizes; taking a single upper bound above all $\aleph_\beta$ stabilization points makes the map eventually constant on a limit ordinal, contradicting strict monotonicity.

## Kernel Verification
- Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos1218.lean`
- Exit code: `0` (zero warnings, zero errors)
- `#print axioms` output:
  ```
  'Erdos1218.erdos_1218.variants.same_first_target' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
