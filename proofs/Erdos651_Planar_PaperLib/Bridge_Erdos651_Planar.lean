import PaperLib.Geometry.Convex.Position.Extremal

/-!
# Bridge for `FormalConjectures/ErdosProblems/651.lean` (`planar`)

Closes `Erdos651.erdos_651.variants.planar` (**Erdős–Szekeres 1960**):
$$\exists c > 0,\; \forall^\infty n \in \mathbb{N},\; (1 + c)^n < f_2(n)$$
via `EuclideanSpace.erdosSzekeresNumber_bounds`, `EuclideanSpace.exists_planar_no_nGon`, and
`EuclideanSpace.exists_linearEquiv_isPlanarGeneralPosition` from
`PaperLib.Geometry.Convex.Position.Extremal`.
-/

open Filter

namespace BridgeErdos651

/-! ### Verbatim definitions from `FormalConjecturesForMathlib/Geometry/Euclidean.lean` and `ErdosProblems/651.lean` -/

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open scoped EuclideanGeometry

namespace Erdos651

def IsInGeneralPosition {k : ℕ} (X : Finset (ℝ^k)) : Prop :=
  ∀ Y ⊆ X, Y.card ≤ k + 1 → AffineIndependent ℝ ((↑) : ↥(Y : Set (ℝ^k)) → ℝ^k)

def HasConvexSubset {k : ℕ} (n : ℕ) (X : Finset (ℝ^k)) : Prop :=
  ∃ Y ⊆ X, Y.card = n ∧ ConvexIndependent ℝ ((↑) : ↥(Y : Set (ℝ^k)) → ℝ^k)

def cardSet (k n : ℕ) : Set ℕ :=
  {N | ∀ X : Finset (ℝ^k), IsInGeneralPosition X → N ≤ X.card → HasConvexSubset n X}

noncomputable def f (k n : ℕ) : ℕ := sInf (cardSet k n)

private lemma isInGeneralPosition_iff_paperLib (X : Finset (ℝ^2)) :
    IsInGeneralPosition X ↔ PaperLib.EuclideanSpace.IsInGeneralPositionSet X := by
  rw [PaperLib.EuclideanSpace.isInGeneralPositionSet_iff]
  rfl

private lemma hasConvexSubset_iff_paperLib (n : ℕ) (X : Finset (ℝ^2)) :
    HasConvexSubset n X ↔ EuclideanSpace.HasPlanarNGon n X :=
  Iff.rfl

private lemma four_mul_three_pow_lt_four_pow : ∀ n : ℕ, 5 ≤ n → 4 * 3 ^ n < 4 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 4 * 3 ^ (k + 1) = 3 * (4 * 3 ^ k) := by ring
      _ < 3 * 4 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_right _ (by decide)
      _ = 4 ^ (k + 1) := by ring

/-- Erdős–Szekeres (1960): in the plane ($k = 2$), the Erdős–Szekeres number grows at least
exponentially: $f_2(n) \ge 2^{n - 2} + 1 > (3 / 2)^n$ for all $n \ge 5$. -/
theorem erdos_651.variants.planar :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (1 + c) ^ n < (f 2 n : ℝ) := by
  refine ⟨1 / 2, by norm_num, eventually_atTop.mpr ⟨5, fun n hn => ?_⟩⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨_, hEbdd, _, _, _⟩ := EuclideanSpace.erdosSzekeresNumber_bounds hn3
  have hmem_top : EuclideanSpace.erdosSzekeresNumber n + 1 ∈ cardSet 2 n := by
    intro X hXgp hXcard
    by_contra hno
    rw [isInGeneralPosition_iff_paperLib] at hXgp
    rw [hasConvexSubset_iff_paperLib] at hno
    obtain ⟨L, hLgp, hLcard, hLconv⟩ :=
      EuclideanSpace.exists_linearEquiv_isPlanarGeneralPosition hXgp
    let S := X.map L.toEquiv.toEmbedding
    have hSno : ¬ EuclideanSpace.HasPlanarNGon n S := by
      rintro ⟨Q, hQS, hQcard, hQconv⟩
      let P := Q.map L.symm.toEquiv.toEmbedding
      have hPX : P ⊆ X := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, hyQ, rfl⟩
        rcases Finset.mem_map.mp (hQS hyQ) with ⟨z, hzX, rfl⟩
        simpa using hzX
      have hPcard : P.card = n := by simpa [P] using hQcard
      have hPeq : P.map L.toEquiv.toEmbedding = Q := by
        ext y
        simp only [P, Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
        constructor
        · rintro ⟨_, ⟨z, hzQ, rfl⟩, rfl⟩
          simpa using hzQ
        · intro hyQ
          exact ⟨L.symm y, ⟨y, hyQ, rfl⟩, by simp⟩
      have hPconv : EuclideanSpace.IsInConvexPositionSet P := (hLconv P).mp (hPeq.symm ▸ hQconv)
      exact hno ⟨P, hPX, hPcard, hPconv⟩
    have hXinE : X.card ∈ {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.IsPlanarGeneralPosition P ∧ ¬ EuclideanSpace.HasPlanarNGon n P ∧ P.card = m} :=
      ⟨S, hLgp, hSno, hLcard⟩
    have hle : X.card ≤ EuclideanSpace.erdosSzekeresNumber n := le_csSup hEbdd hXinE
    omega
  have hne : (cardSet 2 n).Nonempty := ⟨EuclideanSpace.erdosSzekeresNumber n + 1, hmem_top⟩
  have hlb : 2 ^ (n - 2) + 1 ≤ f 2 n := by
    apply le_csInf hne
    intro N hN
    obtain ⟨S, hSgp, hScard, hSno⟩ := EuclideanSpace.exists_planar_no_nGon hn3
    by_contra hlt
    have hle : N ≤ S.card := by omega
    have hhas : HasConvexSubset n S := hN S ((isInGeneralPosition_iff_paperLib S).mpr hSgp.1) hle
    exact hSno ((hasConvexSubset_iff_paperLib n S).mp hhas)
  have hpow_nat : 4 * 3 ^ n < 4 ^ n := four_mul_three_pow_lt_four_pow n hn
  have hpow_real : ((4 : ℝ) * (3 : ℝ) ^ n) < (4 : ℝ) ^ n := by exact_mod_cast hpow_nat
  have h1 : (1 + (1 / 2 : ℝ)) ^ n < (2 : ℝ) ^ (n - 2) := by
    have h32 : (1 + (1 / 2 : ℝ)) ^ n = (3 : ℝ) ^ n / (2 : ℝ) ^ n := by
      rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num, div_pow]
    have h2n : (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 2) = (4 : ℝ) ^ n / 4 := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      have h2split : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
        have hsub : n = (n - 2) + 2 := by omega
        conv_lhs => rw [hsub, pow_add]
        norm_num
      rw [h4, h2split]; ring
    rw [h32, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), mul_comm ((2 : ℝ) ^ (n - 2)), h2n]
    linarith
  have hlb_real : ((2 ^ (n - 2) + 1 : ℕ) : ℝ) ≤ (f 2 n : ℝ) := by exact_mod_cast hlb
  push_cast at hlb_real
  linarith

end Erdos651

end BridgeErdos651

#print axioms BridgeErdos651.Erdos651.erdos_651.variants.planar
