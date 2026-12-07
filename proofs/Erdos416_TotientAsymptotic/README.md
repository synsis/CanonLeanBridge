# Certified Cross-Repo Bridge: `Erdos416_TotientAsymptotic` (`ErdosProblems/416.lean`)

## Target Statements (`FormalConjectures`)
- **Repository:** `google-deepmind/formal-conjectures` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **File:** `FormalConjectures/ErdosProblems/416.lean` (lines 38–127)
- **Declarations (ZERO open PRs in `fc_open_prs.json`):**
  1. `Erdos416.erdos_416.parts.ii` — **`@[category research open, question value, AMS 11]`** — **unlinked `sorry`**
  2. `Erdos416.erdos_416.variants.Ford` — `@[category research solved, question value, AMS 11]` — **unlinked `sorry`**
  3. `Erdos416.erdos_416.variants.Maier_Pomerance` — `@[category research solved, question value, AMS 11]` — **unlinked `sorry`**
  4. `Erdos416.erdos_416.variants.Erdos` — `@[category research solved, AMS 11]` — **unlinked `sorry`**
  5. `Erdos416.erdos_416.variants.Pillai` — `@[category research solved, AMS 11]` — **unlinked `sorry`**
- **Verbatim Statements:**
  ```lean
  noncomputable abbrev V (x : ℝ) : ℝ :=
    open scoped Classical in
    (Finset.Icc 1 ⌊x⌋₊ |>.filter (fun n => ∃ (m : ℕ), m.totient = n)).card

  theorem erdos_416.parts.ii :
      Filter.Tendsto (fun x => V x / erdos_416.parts.ii.answer x) atTop (𝓝 1)

  theorem erdos_416.variants.Ford :
      let (C₁, C₂, C₃) : ℝ × ℝ × ℝ := erdos_416.variants.Ford.answer
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      let G (x : ℝ) : ℝ := x / x.log * (rexp <| C₁ * (x.log.log.log - x.log.log.log.log) ^ 2
          + C₂ * x.log.log.log - C₃ * x.log.log.log.log)
      V =Θ[atTop] G

  theorem erdos_416.variants.Maier_Pomerance :
      0 < erdos_416.variants.Maier_Pomerance.answer ∧ ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
        ∀ᶠ x in Filter.atTop, (V x : ℝ) = x / x.log *
          (rexp <| (erdos_416.variants.Maier_Pomerance.answer + f x) * x.log.log.log ^ 2)

  theorem erdos_416.variants.Erdos :
      ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
        ∀ᶠ x in Filter.atTop, V x = x * x.log ^ (-1 + f x)

  theorem erdos_416.variants.Pillai : V =o[atTop] id
  ```

## Upstream Certified Proof (`openai/math`)
- **Repository:** `openai/math` (SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`, Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **File:** `lean/OAI/NumberTheory/TotientAsymptotic/UnconditionalMain.lean` (line 12)
- **Declarations:** `OAI.TotientAsymptotic.totient_asymptotic_formula`, `OAI.TotientAsymptotic.fordScaleBounds`, `OAI.TotientAsymptotic.fordRenewalInput`
- **Transitive Upstream Slice:** 809 OAI modules (`OAI.NumberTheory.TotientAsymptotic.*` + `OAI.NumberTheory.TotientFibers.*`) + 9 transitive modules of `PrimeNumberTheoremAnd` (commit `c39a751132c88b6e8080b74c74023fd95b3d8be0` with OAI's `patches/PrimeNumberTheoremAnd-lean4341.patch`; only depends on `Mathlib` + `Batteries`). All 818 files audited clean (0 `sorry`, 0 custom `axiom`, 0 `native_decide`).

## Composition Diagram
```
OpenAI Math (`OAI.TotientAsymptotic.totient_asymptotic_formula` + `fordScaleBounds` + `fordRenewalInput`)
        │
        ├─ fcV_eq_oaiV : Erdos416.V = OAI.TotientAsymptotic.V (since 0.totient = 0 ∉ Icc 1 ⌊x⌋₊)
        │        │
        │        ▼
        │   [1] erdos_416_parts_ii (RESEARCH OPEN!)
        │       answer := OAI.TotientAsymptotic.mainTerm
        │
        └─ Analytic Stirling + Renewal-Product Bridge (our contribution):
             • Explicit constants:
                 C₁ = 1 / (2 * lam) ≈ 0.81781464...
                 C₂ = (1 + log lam - log gamma - lam / 2) / lam ≈ 2.17696874...
                 C₃ = (log lam - log gamma) / lam = C₂ + 1/2 - 2C₁ ≈ 1.04133946...
             • Positivity (`0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃`) via `rho < 3/5`, `lam > 1/2`, `gamma < 1/2`, `lam < 1`
             • `sum_log_g_error_bounded` (from `fordRenewalInput`) + `log_factorial_stirling_bounded` (Mathlib Stirling)
             • `log_G_sub_fordExp_bounded` : `|log (G x (m x)) - (C₁(L₃ - L₄)² + C₂ L₃ - C₃ L₄)| ≤ K`
                 │
                 ▼
            [2] erdos_416_variants_Ford (`V =Θ[atTop] G`)
                 │
                 ▼
            [3] erdos_416_variants_Maier_Pomerance (`V = x/log x * exp((C₁ + o(1)) L₃²)`)
                 │
                 ▼
            [4] erdos_416_variants_Erdos (`V = x * (log x)^(-1 + o(1))`)
                 │
                 ▼
            [5] erdos_416_variants_Pillai (`V =o[atTop] id`)
```

## Our Contribution
- Audited all 809 OAI modules + 9 minimal transitive `PrimeNumberTheoremAnd` modules (0 `sorry`, 0 custom `axiom`, 0 `native_decide`) and compiled the complete 9,741-job slice on Lean `v4.34.1` / Mathlib `d13f23b7`.
- Proved `fcV_eq_oaiV` and closed the **research open** main theorem `erdos_416.parts.ii` with `answer := OAI.TotientAsymptotic.mainTerm`.
- Supplied a ~700-line analytical bridge proving strict positivity of the three explicit Maier–Pomerance/Ford constants `C₁, C₂, C₃`, expanding `log (G x (m x))` to `O(1)` via Mathlib's Stirling formula and `fordRenewalInput`, and closing all four classic totient-counting variants (`Ford`, `Maier_Pomerance`, `Erdos`, `Pillai`) verbatim in standalone `Bridge_Erdos416_TotientAsymptotic.lean`.

## Kernel Verification Output
Verified with Lean `v4.34.1` (`lake env lean -j 4 Bridge_Erdos416_TotientAsymptotic.lean`, exit code `0`, zero warnings):
```
'LeanHarvest.Erdos416Bridge.erdos_416_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos416Bridge.erdos_416_variants_Ford' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos416Bridge.erdos_416_variants_Maier_Pomerance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LeanHarvest.Erdos416Bridge.erdos_416_variants_Erdos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanHarvest.Erdos416Bridge.erdos_416_variants_Pillai' depends on axioms: [propext, Classical.choice, Quot.sound]
```
