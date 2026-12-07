import OAI.NumberTheory.PowerFree.HighDegree

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos978.erdos_978.variants.sub_two`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/978.lean` &
`FormalConjecturesForMathlib/Algebra/Powerfree.lean`):
  - `Powerfree`
  - `Erdos978.erdos_978.variants.sub_two` (`@[category research solved, AMS 11]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/NumberTheory/PowerFree/HighDegree.lean`):
  - `OAI.QuarticPowerFree.density_ge_nine`

Proof architecture:
1. Gauss's lemma (`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`):
   any irreducible `f : ℤ[X]` of degree `≥ 9` is primitive, hence irreducible over `ℚ`.
2. Local admissibility (`locallyAdmissible_of_no_fixed_divisor`):
   a non-divisible witness `n : ℕ` reduces mod `p^k` to a residue in `Finset.range (p^k)` via
   `Polynomial.sub_dvd_eval_sub`, giving `rho f (p^k) < p^k`.
3. `OAI.QuarticPowerFree.PowerFree k a → Powerfree k a` for `k ≥ 1` via prime factorization of
   non-unit integer divisors.
4. `OAI.QuarticPowerFree.density_ge_nine` yields positive density `0 < c` with
   `count f (f.natDegree - 2) X - c * X = o(X)`, hence `count f (f.natDegree - 2) X → ∞`,
   implying `{n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite`.
-/

namespace LeanHarvest.Erdos978SubTwoBridge

open Polynomial Set Filter Asymptotics
open scoped Classical

/-- Verbatim definition from `FormalConjecturesForMathlib/Algebra/Powerfree.lean`. -/
def Powerfree {M : Type*} [Monoid M] (k : ℕ) (m : M) : Prop :=
  ∀ ⦃x : M⦄, x ^ k ∣ m → IsUnit x

private lemma irreducible_map_rat {f : ℤ[X]} (hi : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hprim : f.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨g, hfg⟩
    rcases hi.isUnit_or_isUnit hfg with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hle : f.natDegree ≤ (Polynomial.C r).natDegree + g.natDegree := by
        rw [hfg]
        exact Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, hg0] at hle
      omega
  exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

private lemma locallyAdmissible_of_no_fixed_divisor {f : ℤ[X]} {k : ℕ}
    (hp : ∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ k ∣ f.eval (n : ℤ)) :
    OAI.QuarticPowerFree.LocallyAdmissible f k := by
  intro p hp_prime
  obtain ⟨n, hn⟩ := hp p hp_prime
  set q : ℕ := p ^ k
  have hq_pos : 0 < q := pow_pos hp_prime.pos k
  let r : ℕ := n % q
  have hr_mem : r ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt n hq_pos)
  have hr_not_dvd : ¬ (q : ℤ) ∣ f.eval (r : ℤ) := by
    intro hdvd_r
    apply hn
    have hdiff : (q : ℤ) ∣ (n : ℤ) - (r : ℤ) := by
      refine ⟨(n / q : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod n q
      have hdiv_z : (q : ℤ) * ((n / q : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have heval_dvd : (q : ℤ) ∣ f.eval (n : ℤ) - f.eval (r : ℤ) :=
      hdiff.trans (Polynomial.sub_dvd_eval_sub (n : ℤ) (r : ℤ) f)
    have hsum : (q : ℤ) ∣ (f.eval (n : ℤ) - f.eval (r : ℤ)) + f.eval (r : ℤ) :=
      dvd_add heval_dvd hdvd_r
    have hq_cast : ((q : ℕ) : ℤ) = (p : ℤ) ^ k := by
      dsimp only [q]
      push_cast
      rfl
    rw [sub_add_cancel, hq_cast] at hsum
    exact hsum
  unfold OAI.QuarticPowerFree.rho
  have hss : (Finset.range q).filter (fun a : ℕ => (q : ℤ) ∣ f.eval (a : ℤ)) ⊂ Finset.range q := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨r, hr_mem, ?_⟩
    simp [hr_not_dvd]
  simpa [Finset.card_range] using Finset.card_lt_card hss

private lemma powerfree_of_oai_powerFree {k : ℕ} (hk : 1 ≤ k) {a : ℤ}
    (h : OAI.QuarticPowerFree.PowerFree k a) : Powerfree k a := by
  intro x hx
  by_contra hnu
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega : k ≠ 0), zero_dvd_iff] at hx
    exact h 2 Nat.prime_two (hx ▸ dvd_zero _)
  · have hna_ne1 : x.natAbs ≠ 1 := fun h1 => hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hna_ne1
    have hp_dvd_x : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hp_dvd
    exact h p hp_prime ((pow_dvd_pow_of_dvd hp_dvd_x k).trans hx)

/-- Certified closure of `Erdos978.erdos_978.variants.sub_two` (Browning 2011):
if `f ∈ ℤ[X]` is irreducible of degree `k ≥ 9` with no fixed `(k - 2)`-th power prime divisor,
then `{n : ℕ | Powerfree (k - 2) (f.eval n)}` is infinite. -/
theorem erdos_978_sub_two {f : ℤ[X]} (hi : Irreducible f) (hd : 9 ≤ f.natDegree)
    (hp : ∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)) :
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite := by
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) := irreducible_map_rat hi (by omega)
  have hlocal : OAI.QuarticPowerFree.LocallyAdmissible f (f.natDegree - 2) :=
    locallyAdmissible_of_no_fixed_divisor hp
  obtain ⟨_hmult, hc_pos, hlittleo⟩ := OAI.QuarticPowerFree.density_ge_nine f hirr hd hlocal
  set c : ℝ := OAI.QuarticPowerFree.densityConstant f (f.natDegree - 2)
  have hev := (Asymptotics.isLittleO_iff.mp hlittleo) (half_pos hc_pos)
  by_contra hnotinf
  have hfin : {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Finite :=
    Set.not_infinite.mp hnotinf
  let S : Finset ℕ := hfin.toFinset
  have hbound : ∀ X : ℝ, (OAI.QuarticPowerFree.count f (f.natDegree - 2) X : ℝ) ≤ (S.card : ℝ) := by
    intro X
    unfold OAI.QuarticPowerFree.count
    have hsub : ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ =>
        OAI.QuarticPowerFree.PowerFree (f.natDegree - 2) (f.eval (n : ℤ))) ⊆ S := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      exact hfin.mem_toFinset.mpr (powerfree_of_oai_powerFree (by omega) hn.2)
    exact_mod_cast Finset.card_le_card hsub
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  let X : ℝ := max (max X₀ 1) (2 * ((S.card : ℝ) + 1) / c)
  have hX_ge : X₀ ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_right _ _).trans (le_max_left _ _))
  have hX_big : 2 * ((S.card : ℝ) + 1) / c ≤ X := le_max_right _ _
  have hnorm := hX₀ X hX_ge
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hX_pos.le] at hnorm
  have hlow : c / 2 * X ≤ (OAI.QuarticPowerFree.count f (f.natDegree - 2) X : ℝ) := by
    have habs := (abs_le.mp hnorm).1
    linarith
  have hgt : (S.card : ℝ) < c / 2 * X := by
    have hmul : 2 * ((S.card : ℝ) + 1) ≤ X * c := (div_le_iff₀ hc_pos).mp hX_big
    linarith
  linarith [hbound X]

#print axioms erdos_978_sub_two

end LeanHarvest.Erdos978SubTwoBridge
