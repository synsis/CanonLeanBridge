# Erdos133_FurediSeress_PaperLib — Verified Lean 4 Proofs (Füredi–Seress & Hanson–Seyffarth)

- **Target file:** `FormalConjectures/ErdosProblems/133.lean` (`SHA e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **Targets closed (2 × 100% unlinked `@[category research solved]` `sorry`, live PR `#8883` only touches `lower_bound`):**
  1. `Erdos133.erdos_133.variants.furedi_seress` (`#L95-L97`): $f(n) \le (2/\sqrt{3} + \varepsilon)\sqrt{n}$ for all sufficiently large $n$.
  2. `Erdos133.erdos_133.variants.hanson_seyffarth` (`#L89-L91`): $f(n) \le (\sqrt{2} + \varepsilon)\sqrt{n}$ for all sufficiently large $n$.
- **Toolchain & Dependency:** `leanprover/lean4:v4.36.0` + `PaperLib` (`google-deepmind/formal-papers.git`, `v4.36.0`, for `Nat.tendsto_primeCounting_floor_div_div_log`).
- **Proof file:** [Bridge_Erdos133.lean](file:///project_c20250506/251105017/yl/agentic_rl/lean_harvest/staged_proofs/Erdos133_FurediSeress_PaperLib/Bridge_Erdos133.lean)

## Proof Summary
1. **Short-interval primes (`exists_prime_in_ratio_interval`):** Derived from `PaperLib`'s pure-3-axiom Prime Number Theorem (`Nat.tendsto_primeCounting_floor_div_div_log`), guaranteeing a prime $p \in ((1 - \delta)x, x]$ for every $\delta \in (0, 1/2)$ and all sufficiently large $x$.
2. **3-partite affine-plane base graph (`baseGraph p` on $3p^2 + 2p$ vertices):** For any prime $p \ge 3$, vertices are points $P = (\mathbb{Z}/p\mathbb{Z})^2$, affine lines $L$, and mirror lines $M$; edges are point-line incidences $P\text{--}L$, $P\text{--}M$, and distinct parallel line pairs $L\text{--}M$. Proved triangle-free (`CliqueFree 3`), diameter 2 (`diam = 2`), and max degree $\le 2p + 2$.
3. **Parabola twin cloning (`extGraph p r` on $3p^2 + 2p + r$ vertices):** Pullback graph adding $r$ twins cloning points of $P$ along the $p$ parabolas $C_d = \{(x, x^2 + d)\}$. Preserves `CliqueFree 3` and `diam = 2`; since any affine line meets each parabola in at most 2 points (`card_quad_roots_le_two`), every vertex degree increases by at most $2(\lfloor r/p \rfloor + 1)$, giving max degree $\le 2p + 2\lfloor r/p \rfloor + 4$.
4. **Asymptotics:** Choosing $p \in ((1 - \delta)(\sqrt{n/3} - 1), \sqrt{n/3} - 1]$ yields $r \le 4\delta n$ and max degree $\le (2/\sqrt{3} + \varepsilon)\sqrt{n}$, proving `furedi_seress`, which immediately implies `hanson_seyffarth` via $2/\sqrt{3} \le \sqrt{2}$.

## Kernel Verification
- Command: `lake env lean Bridge_Erdos133.lean` -> **EXIT=0**, 0 warnings, 0 errors.
- Packaging audit: `lakefile.toml` uses remote git `[[require]]` (`PaperLib`), `name = "Erdos133_FurediSeress_PaperLib"`, `[[lean_lib]] name = "Bridge_Erdos133"`, zero local paths in `lakefile.toml` or `lake-manifest.json`.
- Audit: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`.
- `#print axioms`:
  - `Erdos133.erdos_133.variants.furedi_seress`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos133.erdos_133.variants.hanson_seyffarth`: `[propext, Classical.choice, Quot.sound]`
