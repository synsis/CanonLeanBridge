import Mathlib

/-!
# Standalone Lean 4 Proof of `ButsonHadamardMatrix.butson_prime_divisibility`

Target: `FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean#L104-L108`
(`ButsonHadamardMatrix.butson_prime_divisibility`, `@[category research solved, AMS 5 15]`).

Proof: Let $\zeta = \exp(2\pi i / p)$ be a primitive $p$-th root of unity. From rows $0$ and $1$
of $M M^* = n I_n$, we get $\sum_{j : \mathrm{Fin}\,n} M_{0,j} \overline{M_{1,j}} = 0$.
Each summand is a $p$-th root of unity $\zeta^{a_j}$ ($a_j \in \mathrm{Fin}\,p$).
Thus $P(X) = \sum_{j : \mathrm{Fin}\,n} X^{a_j} \in \mathbb{Q}[X]$ vanishes at $\zeta$, so the
minimal polynomial $\Phi_p(X) = \sum_{r=0}^{p-1} X^r$ divides $P(X)$ in $\mathbb{Q}[X]$.
Since $\deg P \le p - 1 = \deg \Phi_p$, $P = q \cdot \Phi_p$ for some $q \in \mathbb{Q}$, so all
$p$ multiplicity counts $c_r = |\{j : a_j = r\}|$ are equal to $c_0$, giving $n = p \cdot c_0$.
-/

namespace ButsonHadamardMatrix

/-- Verbatim definition from `FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean`. -/
def IsButsonHadamard {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < k ∧ (∀ i j, M i j ^ k = 1) ∧ M * M.conjTranspose = (n : ℂ) • 1

theorem butson_prime_divisibility {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hex : ∃ M, IsButsonHadamard (n := n) p M) :
    p ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, _, hpow, horth⟩ := hex
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hsum_zero : ∑ j : Fin n, M i0 j * star (M i1 j) = 0 := by
    have h01 := congrFun (congrFun horth i0) i1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hi01] using h01
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hex_a : ∀ j : Fin n, ∃ r : Fin p, M i0 j * star (M i1 j) = ζ ^ r.1 := by
    intro j
    have hz : (M i0 j * star (M i1 j)) ^ p = 1 := by
      rw [mul_pow, ← star_pow, hpow i0 j, hpow i1 j, star_one, mul_one]
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact ⟨⟨k, hk_lt⟩, hk_eq.symm⟩
  choose a ha using hex_a
  let c : Fin p → ℕ := fun r => (Finset.univ.filter fun j : Fin n => a j = r).card
  let P : Polynomial ℚ := ∑ r : Fin p, Polynomial.C (c r : ℚ) * Polynomial.X ^ r.1
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_X, map_natCast]
    have h1 : ∑ r : Fin p, (c r : ℂ) * ζ ^ r.1 =
        ∑ r : Fin p, ∑ _j ∈ Finset.univ.filter (fun j : Fin n => a j = r), ζ ^ r.1 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : (∑ r : Fin p, ∑ _j ∈ Finset.univ.filter (fun j : Fin n => a j = r), ζ ^ r.1) =
        ∑ j : Fin n, ζ ^ (a j).1 := by
      have h2' : (∑ r : Fin p, ∑ _j ∈ Finset.univ.filter (fun j : Fin n => a j = r), ζ ^ r.1) =
          ∑ r : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j = r), ζ ^ (a j).1 := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [h2', Finset.sum_fiberwise_of_maps_to (g := a) (fun _ _ => Finset.mem_univ _)]
    rw [h2]
    have h3 : ∑ j : Fin n, ζ ^ (a j).1 = ∑ j : Fin n, M i0 j * star (M i1 j) :=
      Finset.sum_congr rfl fun j _ => (ha j).symm
    rw [h3, hsum_zero]
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    rw [← hmin]
    exact minpoly.dvd ℚ ζ hP_eval
  obtain ⟨Q, hPQ⟩ := hdvd
  have hcyc_eq : Polynomial.cyclotomic p ℚ = ∑ r ∈ Finset.range p, Polynomial.X ^ r :=
    Polynomial.cyclotomic_prime ℚ p
  have hcyc_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hcyc_ne : Polynomial.cyclotomic p ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero p ℚ
  have hP_coeff : ∀ r : Fin p, P.coeff r.1 = (c r : ℚ) := by
    intro r
    have hmap : P.coeff r.1 = ∑ s : Fin p, (Polynomial.C (c s : ℚ) * Polynomial.X ^ s.1).coeff r.1 :=
      map_sum (Polynomial.lcoeff ℚ r.1) _ _
    rw [hmap]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      have hne : r.1 ≠ s.1 := fun h => hs (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hP_deg_le : P.natDegree ≤ p - 1 := by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    refine Finset.sup_le fun r _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (c r : ℚ) r.1).trans (by omega)
  have hQ_deg : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, Polynomial.natDegree_zero]
    · have hmul := Polynomial.natDegree_mul hcyc_ne hQ0
      rw [← hPQ, hcyc_deg] at hmul
      omega
  let q : ℚ := Q.coeff 0
  have hQ_const : Q = Polynomial.C q := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hcyc_coeff : ∀ k : ℕ, k < p → (Polynomial.cyclotomic p ℚ).coeff k = 1 := by
    intro k hk
    rw [hcyc_eq]
    have hmap : (∑ r ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ r).coeff k =
        ∑ r ∈ Finset.range p, ((Polynomial.X : Polynomial ℚ) ^ r).coeff k :=
      map_sum (Polynomial.lcoeff ℚ k) _ _
    rw [hmap]
    simp_rw [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hc_eq : ∀ r : Fin p, c r = c ⟨0, hp.pos⟩ := by
    intro r
    have hr : (c r : ℚ) = q := by
      rw [← hP_coeff r, hPQ, hQ_const, mul_comm, Polynomial.coeff_C_mul, hcyc_coeff r.1 r.2, mul_one]
    have h0 : (c ⟨0, hp.pos⟩ : ℚ) = q := by
      rw [← hP_coeff ⟨0, hp.pos⟩, hPQ, hQ_const, mul_comm, Polynomial.coeff_C_mul,
        hcyc_coeff 0 hp.pos, mul_one]
    have hq : (c r : ℚ) = (c ⟨0, hp.pos⟩ : ℚ) := hr.trans h0.symm
    exact_mod_cast hq
  have hsum_c : ∑ r : Fin p, c r = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin p))) (f := a) (fun _ _ => Finset.mem_univ _)
    simpa [c] using h.symm
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [← hsum_c]
  simp_rw [hc_eq]
  simp

end ButsonHadamardMatrix

#print axioms ButsonHadamardMatrix.butson_prime_divisibility
