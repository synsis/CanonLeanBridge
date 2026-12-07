# Bridge Summary: `RiemannZetaValues.irrational_three` (**Apéry's Theorem: $\zeta(3) \notin \mathbb{Q}$**) via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/Wikipedia/RiemannZetaValues.lean` (verified ZERO open PRs touching `irrational_three`; PR `#8397` only touches `infinite_irrational_at_odd`)
- **Unlinked `research solved` theorem closed**:
  - `RiemannZetaValues.irrational_three` (`@[category research solved, AMS 11 33]`, UNLINKED!) — **Apéry's Theorem (1979)**: `∃ x, Irrational x ∧ riemannZeta 3 = x`.

## Upstream Formalization (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.NumberTheory.ZetaValue.AperyBeukersIrrationality.AperyZetaThree` (`PaperLib.NumberTheory.SelbergStieltjesApery.apery_zetaThree_tsum_irrational` — Beukers–Legendre triple-integral proof of Apéry's theorem)
- Upstream audit: **0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`**.

## Bridge Architecture
```text
PaperLib.NumberTheory.ZetaValue.AperyBeukersIrrationality.AperyZetaThree
  (apery_zetaThree_tsum_irrational : Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3))
        │
        ▼  [zeta_eq_tsum_one_div_nat_add_one_cpow + Complex.ofReal_tsum:
            identifies riemannZeta 3 = ((∑' n : ℕ, 1 / (n + 1)^3) : ℂ)]
RiemannZetaValues.irrational_three : ∃ x, Irrational x ∧ riemannZeta 3 = x
```

## Verification Result
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_AperyZetaThree.lean
```
- **Exit code**: `0` (zero warnings, ~4s)
- **Exact `#print axioms` output**:
```text
'RiemannZetaValues.irrational_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```
