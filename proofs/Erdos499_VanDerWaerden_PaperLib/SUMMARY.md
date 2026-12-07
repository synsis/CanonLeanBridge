# Staged Bridge: `Erdos499_VanDerWaerden_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/499.lean` (**0 open PRs touching `vanDerWaerden`**; PR `#8402` only touches `erdos_499.variants.one_le`)
- Theorem closed (unlinked `research solved`):
  - `Erdos499.vanDerWaerden` (`ErdosProblems/499.lean#L58-L60`) — **Van der Waerden Permanent Conjecture (Egorychev 1981 / Falikman 1981)**:
    `lemma vanDerWaerden (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ doublyStochastic ℝ (Fin n)) : n ^ (- n : ℤ) * n ! ≤ M.permanent`

## Upstream Dependency (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity` (`Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic`, proved via Gurvits's real-stable polynomial capacity method following Laurent–Schrijver)

## Bridge Composition
- Apply `Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic hM` on `ι = Fin n`.
- Rewrite `Fintype.card (Fin n) = n` and `(n : ℝ) ^ (- n : ℤ) * (n ! : ℝ) = (n ! : ℝ) / (n : ℝ) ^ n` via `zpow_neg`, `zpow_natCast`, and `div_eq_inv_mul`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos499_VanDerWaerden.lean` (exit code 0, zero warnings)
```text
'BridgeErdos499.Erdos499.vanDerWaerden' depends on axioms: [propext, Classical.choice, Quot.sound]
```
