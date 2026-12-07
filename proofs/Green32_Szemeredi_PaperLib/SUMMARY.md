# Bridge Summary: `Green32_Szemeredi_PaperLib` (Green's Open Problem #32 — Szemerédi Regime)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/GreensOpenProblems/32.lean` (0 open PRs!)
- **Theorem closed**:
  - `Green32.green_32.variants.szemeredi_regime` (`@[category research solved, AMS 5 11]`, lines 113–117):
    For any `0 < c < 1` and `ω ~[atTop] (fun p ↦ c * p)`, `HasLargeGapDilate ω` holds (every subset `A ⊆ ZMod p` of size `⌊ω p⌋₊` has a nonzero dilate `c • A` with a gap of length `⌊100 * p / ω p⌋₊` for all sufficiently large primes `p`).
- **Verbatim definitions reproduced**: `Green32.HasGap`, `Green32.HasLargeGapDilate`.

## Upstream Proof (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.Dynamics.NilfactorGowers.Szemeredi`:
  - `Dynamics.szemeredi_finitary`: finitary Szemerédi's theorem under strictly the 3 standard Lean axioms.

## Bridge Architecture
- Sets fixed progression length `L := ⌊200 / c⌋₊ + 1` and density `δ := (1 - c) / 2 > 0`.
- For all large primes `p`, `ω(p) ∈ ((c/2)p, ((1+c)/2)p)` implies `100 < ω(p) < p`, `⌊100p / ω(p)⌋₊ ≤ L`, and the complement `B = {n < p | (n : ZMod p) ∉ A}` has density `≥ (1 - c)/2`.
- `Dynamics.szemeredi_finitary L hδ` yields an `L`-term AP `a + i * d ∈ B` with `0 < d < p`; since `p` is prime, `(d : ZMod p)` is a unit `du : (ZMod p)ˣ`, and dilating `A` by `du⁻¹` creates a consecutive gap of length `L` starting at `du⁻¹ * a`.

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Green32_Szemeredi.lean
```
Result: **exit code 0, zero warnings**.
```
'Green32.green_32.variants.szemeredi_regime' depends on axioms: [propext, Classical.choice, Quot.sound]
```
