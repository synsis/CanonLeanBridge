import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Unconditional discharge of OEIS A114362 Conjecture 1 (`OeisA114362.conjecture1`)

Cross-corpus hypergraph bridge combining:
- `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`
  (`openai/math-dec12`, Lean 4.34.1), and
- Mathlib's Euler zeta formula `riemannZeta_two_mul_nat` & `zeta_nat_eq_tsum_of_gt_one`

to unconditionally prove `OeisA114362.conjecture1`: for every odd integer $n > 1$,
$\zeta(2n) / \zeta(n)^2$ is irrational (in fact, transcendental over $\mathbb{Q}$).
-/

namespace HyperLeanBridge.OeisA114362

open scoped Nat Real
open Complex OAI.NumberTheory.Transcendence.MixedTate

lemma riemannZeta_nat_eq_ofReal {k : ℕ} (hk : 1 < k) :
    riemannZeta (k : ℂ) = ((∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ k : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hk]
  rw [Complex.ofReal_tsum]
  congr 1
  ext m
  push_cast
  rfl

lemma riemannZeta_ratio_ofReal {n : ℕ} (hn : 1 < n) :
    (((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re : ℝ) : ℂ) =
      riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2 := by
  have h1 : riemannZeta (n : ℂ) = ((∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ n : ℝ) : ℂ) :=
    riemannZeta_nat_eq_ofReal hn
  have h2 : riemannZeta (2 * n : ℂ) = ((∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n) : ℝ) : ℂ) := by
    have hcast : (2 * n : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact riemannZeta_nat_eq_ofReal (by omega)
  rw [h1, h2]
  set r1 : ℝ := ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ n
  set r2 : ℝ := ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n)
  have hdiv : ((r2 : ℂ) / (r1 : ℂ) ^ 2) = ((r2 / r1 ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hdiv, Complex.ofReal_re]

/-- Unconditional discharge of `OeisA114362.conjecture1` (Kohnen–Ordowski, OEIS A114362):
if $n > 1$ is odd, then $\operatorname{Re}(\zeta(2n) / \zeta(n)^2)$ is irrational. -/
theorem conjecture1 (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n) :
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re) := by
  rcases hn_odd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hn_eq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  set N : ℕ := 2 * m + 3
  change Irrational ((riemannZeta (2 * (N : ℂ)) / (riemannZeta (N : ℂ)) ^ 2).re)
  intro ⟨q, hq⟩
  have hratio : riemannZeta (2 * (N : ℂ)) / (riemannZeta (N : ℂ)) ^ 2 = (q : ℂ) := by
    have hre := riemannZeta_ratio_ofReal (n := N) (by omega)
    rw [← hre, ← hq]
    simp
  have hzetaN_ne : riemannZeta (N : ℂ) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    simp [N]
    linarith
  have hzeta2N_ne : riemannZeta (2 * (N : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    simp [N]
    linarith
  have hrel : riemannZeta (2 * (N : ℂ)) = (q : ℂ) * (riemannZeta (N : ℂ)) ^ 2 := by
    have hsq_ne : (riemannZeta (N : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hzetaN_ne
    exact (div_eq_iff hsq_ne).mp hratio
  let c : ℚ := (-1 : ℚ) ^ (N + 1) * (2 : ℚ) ^ (2 * N - 1) * bernoulli (2 * N) / ((2 * N)! : ℚ)
  have heuler : riemannZeta (2 * (N : ℂ)) = (c : ℂ) * (Real.pi : ℂ) ^ (2 * N) := by
    have h2N := riemannZeta_two_mul_nat (k := N) (by omega)
    rw [h2N]
    dsimp only [c]
    push_cast
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hzeta2N_ne
    rw [heuler, hc0]
    simp
  -- Contradict algebraic independence of π and ζ(2m + 3) over ℚ̄
  let qbar := algebraicClosure ℚ ℂ
  let f : Option ℕ → ℂ := fun
    | none => (Real.pi : ℂ)
    | some j => riemannZeta (2 * j + 3)
  have hind : AlgebraicIndependent qbar f := Hoffman.algebraicIndependent_pi_oddZeta
  let P : MvPolynomial (Option ℕ) qbar :=
    MvPolynomial.C (algebraMap ℚ qbar c) * (MvPolynomial.X (none : Option ℕ)) ^ (2 * N) -
      MvPolynomial.C (algebraMap ℚ qbar q) * (MvPolynomial.X (some m)) ^ 2
  have hP_eval : MvPolynomial.aeval f P = 0 := by
    have hcast_qbar : ∀ r : ℚ, (algebraMap qbar ℂ) (algebraMap ℚ qbar r) = (r : ℂ) := fun r => by
      rw [← IsScalarTower.algebraMap_apply ℚ qbar ℂ, eq_ratCast]
    have hfm : f (some m) = riemannZeta (N : ℂ) := by
      dsimp only [f, N]
      congr 1
      push_cast
      ring
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      hcast_qbar, hfm]
    change (c : ℂ) * (Real.pi : ℂ) ^ (2 * N) - (q : ℂ) * (riemannZeta (N : ℂ)) ^ 2 = 0
    rw [← heuler, hrel, sub_self]
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (none : Option ℕ) (2 * N))) hP_zero
  simp only [P, MvPolynomial.X_pow_eq_monomial] at hcoeff
  have hne_mon : Finsupp.single (some m : Option ℕ) 2 ≠ Finsupp.single (none : Option ℕ) (2 * N) := by
    intro heq
    have hval := congrArg (fun g => g (none : Option ℕ)) heq
    simp [N] at hval
  simp [hne_mon] at hcoeff
  exact hc_ne ((algebraMap ℚ qbar).injective (by simpa using hcoeff))

end HyperLeanBridge.OeisA114362
