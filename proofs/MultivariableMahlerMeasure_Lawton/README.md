# Verified Bridge: `PaperLib` (`NumberTheory.MahlerMeasure.BoydLawton`) → `FormalConjectures/Wikipedia/MultivariableMahlerMeasure`

## Target Statement Closed
- **FormalConjectures File**: `FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean` (`namespace MultivariableMahlerMeasure`)
- **UNLINKED `research solved` Theorem Closed (0 open PRs)**:
  1. `MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit` (`@[category research solved, AMS 11]`):
     **Lawton's Multivariable Limit Theorem** (conjectured by Boyd 1981, proved by Lawton 1983): for every nonzero `P : MvPolynomial (Fin n) ℂ` and `ε > 0`, there exists `B : ℕ` such that for all `r : Fin n → ℤ` with `HasNoShortRelation B r`,
     `|univariateSpecLogMahler P r - logMahlerMeasure P| < ε`.

## Upstream Proof Source
- **Repository**: `https://github.com/google-deepmind/formal-papers` (`PaperLib`, rev `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, Lean `v4.36.0`)
- **Module**: `PaperLib.NumberTheory.MahlerMeasure.BoydLawton` (`MvPolynomial.tendsto_integral_log_norm_unitAddCircleCurve`, `MvPolynomial.tendsto_boydHeightFilter_iff`)
- **Audit**: 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]` axioms.

## Bridge Architecture & Our Contribution
```
MvPolynomial.tendsto_integral_log_norm_unitAddCircleCurve  (PaperLib.NumberTheory.MahlerMeasure.BoydLawton)
  │
  ├─ fourier_one_coe & toUnitAddTorus_eval_eq & toUnitAddTorus_curve_eq
  │    (identifies UnitAddTorus character evaluation with FormalConjectures `torusPoint`)
  ├─ univariateSpecLogMahler_eq_integral_circle
  │    (bridges ∫_{[0,1]} to ∫_{UnitAddCircle} via integral_Icc_eq_integral_Ioc + AddCircle.integral_preimage)
  ├─ fcLogMahlerMeasure_eq_paperlib
  │    (bridges ∫_{[0,1]^n} to ∫_{UnitAddTorus (Fin n)} via TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  │     + UnitAddTorus.integral_preimage + Measure.ae_eq_set_pi Ioc_ae_eq_Icc)
  └─ le_boydHeight_of_hasNoShortRelation
       (HasNoShortRelation B r → (B + 1 : ℕ∞) ≤ MvPolynomial.boydHeight r)
  │
  ▼
MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit
```

## Kernel Verification
- **Command**: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_LawtonMahlerMeasure.lean`
- **Exit Code**: `0` (zero warnings)
- **Exact `#print axioms` Output**:
```
'MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
