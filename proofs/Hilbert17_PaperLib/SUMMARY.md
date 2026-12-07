# Bridge Summary: `Hilbert17.hilbert_17th_problem` (**Hilbert's 17th Problem — Artin 1927**) via `PaperLib`

## Target Statement (`FormalConjectures`)
- **File**: `FormalConjectures/HilbertProblems/17.lean` (verified ZERO open PRs touching `hilbert_17th_problem`; PR `#8332` only touches `f_not_sum_of_squares`)
- **Definition reproduced verbatim**:
  - `MvRatFunc` (`FractionRing (MvPolynomial σ K)`, from `FormalConjecturesForMathlib/FieldTheory/MvRatFunc/Defs.lean`)
- **Unlinked `research solved` theorem closed**:
  - `Hilbert17.hilbert_17th_problem` (`@[category research solved, AMS 12]`, UNLINKED!) — **Hilbert's 17th Problem (Artin 1927)**: every everywhere nonnegative multivariate real polynomial $f \in \mathbb{R}[X_1, \dots, X_n]$ is a sum of squares of rational functions in $\mathbb{R}(X_1, \dots, X_n)$.

## Upstream Formalization (`PaperLib`, Lean `v4.36.0`)
- `PaperLib.Algebra.Order.RealNullstellensatz` (`MvPolynomial.forall_eval_nonneg_on_basicClosedSet_iff` — Multivariate Krivine–Stengle Nonnegative Positivstellensatz over real closed fields)
- Upstream audit: **0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`**.

## Bridge Architecture
```text
PaperLib.Algebra.Order.RealNullstellensatz
  (MvPolynomial.forall_eval_nonneg_on_basicClosedSet_iff with G = ∅:
   ∀ x, 0 ≤ f(x)  ⇒  ∃ k, t₁, t₂ ∈ SumSq(ℝ[X₁..Xₙ]),  t₂ * f = f^(2k) + t₁)
        │
        ▼  [If f = 0, trivial m = 0. If f ≠ 0, MvPolynomial.funext gives x with f(x) ≠ 0,
            forcing t₂(x) * f(x) = f(x)^(2k) + t₁(x) > 0, hence t₂ ≠ 0; in FractionRing,
            f = (t₂⁻¹)^2 * (t₂ * ((f^k)^2 + t₁)) is a sum of squares of rational functions]
Hilbert17.hilbert_17th_problem
```

## Verification Result
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_Hilbert17.lean
```
- **Exit code**: `0` (zero warnings, ~3s)
- **Exact `#print axioms` output**:
```text
'Hilbert17.hilbert_17th_problem' depends on axioms: [propext, Classical.choice, Quot.sound]
```
