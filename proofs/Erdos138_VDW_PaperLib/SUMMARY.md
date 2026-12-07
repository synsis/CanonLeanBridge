# Bridge Summary: `Erdos138_VDW_PaperLib` (Van der Waerden's Theorem)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/138.lean` (0 open PRs touching `monoAP_guarantee_set_nonempty`!)
- **Theorem closed**:
  - `Erdos138.monoAP_guarantee_set_nonempty` (`@[category research solved, AMS 11]`, lines 61–63):
    `∀ r k, (monoAP_guarantee_set r k).Nonempty`
    **Van der Waerden's Theorem**: for any number of colors `r` and progression length `k`, there exists `N` such that every `r`-coloring of `{1, ..., N}` contains a monochromatic `k`-term arithmetic progression.
- **Verbatim definitions reproduced**: `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `ContainsMonoAPofLength` (from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), and `Erdos138.monoAP_guarantee_set`.

## Upstream Proof (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.Dynamics.NilfactorGowers.Szemeredi`:
  - `Dynamics.szemeredi_finitary`: finitary Szemerédi's theorem proved unconditionally via Furstenberg's multiple recurrence + correspondence principle under strictly the 3 standard Lean axioms.

## Bridge Architecture
- Handles edge cases `r = 0` (`N = 1`, vacuous) and `k = 0` (`N = 1`, `ap = ∅`).
- For `r ≥ 1, k ≥ 1`, applies `Dynamics.szemeredi_finitary k (δ := 1 / r)` to get `N₀`, sets `N := max N₀ 1`, partitions `Finset.range N` by color class under `x ↦ coloring (x + 1)`, picks a color class of size `≥ N / r` by pigeonhole, extracts a `k`-term AP `a + i * d`, and shifts by `+1` into `Finset.Icc 1 N`.

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Erdos138_VDW.lean
```
Result: **exit code 0, zero warnings**.
```
'Erdos138.monoAP_guarantee_set_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
```
