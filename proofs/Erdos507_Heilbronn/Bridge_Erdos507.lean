import OAI.Geometry.HeilbronnTriangle.Main

/-!
# Bridge: OAI/Geometry/HeilbronnTriangle -> FormalConjectures/ErdosProblems/507

This file reproduces verbatim the definitions and target statements from
`FormalConjectures/ErdosProblems/507.lean` (plus the two helper definitions
`EuclideanGeometry.triangle_area` and `≪`/`≫` notation from `FormalConjecturesForMathlib`)
and proves ALL THREE unlinked lower-bound targets:
- `Erdos507.erdos_507.lower` (`[category research open, question value, AMS 51]`, **UNLINKED `research open`!**)
- `Erdos507.erdos_507.variants.lower_kps82` (`[category research solved, AMS 51]`, **UNLINKED!**)
- `Erdos507.erdos_507.variants.lower_erdos` (`[category research solved, AMS 51]`, **UNLINKED!**)

Mathematical bridge:
OpenAI's `OAI/Geometry/HeilbronnTriangle/Main.lean` proves a power-saving lower bound
`n_j ^ (-2 + η)` along a subsequence `n_j → ∞` of configurations in `[0, 1]^2`.
To close `ErdosProblems/507.lean` (which requires an asymptotic lower bound `α(n) ≫ answer(n)`
for *all* sufficiently large `n` in the unit disk `closedBall 0 1`), our bridge:
1. Extracts the uniform per-prime configuration theorem for *every* large odd prime `r ≥ R₀`
   from `ParameterSampling.configuration_of_law` and `ActualPointLaw`.
2. Proves sharp two-sided polynomial pinching `cLo * r ^ E ≤ D.sampleCard ≤ cHi * r ^ E`
   with the *exact same* exponent `E = 1 + 15 * (3029 * k + 1)` using `threshold B k = B^(k-1)/2`.
3. Applies Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to the minimal qualifying
   odd prime `r` for any large `n`, guaranteeing `n ≤ D.sampleCard ≤ C₀ * n`.
4. Passes to an `n`-element subset (`Finset.exists_subset_card_eq`), scales `[0, 1]^2` into
   `closedBall (0 : ℝ²) 1` by `1 / 2` (scaling signed triangle areas by `1 / 4`), proves
   non-collinearity and `minTriangleArea S ≥ c₁ * n ^ (-2 + η)`, and establishes
   `erdos_507.lower` (with `answer n = n ^ (-2 + heilbronnExponent)`), `lower_kps82`, and `lower_erdos`.
-/

-- Verbatim helpers from FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean
-- and FormalConjecturesForMathlib/Geometry/2d.lean

notation f " ≫ " g => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]

noncomputable def triangle_area (a b c : P) : ℝ :=
  positiveOrientation.areaForm (a -ᵥ c) (b -ᵥ c) / 2

lemma triangle_area_eq_det (a b c : ℝ²) :
    triangle_area a b c =
    Matrix.det !![a 0, b 0, c 0;
                  a 1, b 1, c 1;
                  1,   1,   1] / 2 := by
  rw [triangle_area, Orientation.areaForm_to_volumeForm,
    positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply]
  suffices (a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1) =
      a 0 * b 1 - a 0 * c 1 - b 0 * a 1 + b 0 * c 1 + c 0 * a 1 - c 0 * b 1 by
    simp [Matrix.det_fin_two, Matrix.det_fin_three, Module.Basis.toMatrix, this]
  ring

end EuclideanGeometry

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

-- Verbatim definitions from FormalConjectures/ErdosProblems/507.lean

noncomputable def minTriangleArea (S : Finset ℝ²) : ℝ :=
  sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

noncomputable def α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) })

noncomputable def lowerBest (n : ℕ) : ℝ := Real.log n / (n : ℝ) ^ 2

-- Concrete answer witness for erdos_507.lower
noncomputable def erdos_507.lower.answer (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-2 + OAI.Problem355.heilbronnExponent)

-- Bridge lemmas

open OAI.Problem355 in
private lemma heilbronnExponent_pos : 0 < heilbronnExponent :=
  heilbronn_power_lower_bound.1

open OAI.Problem355 in
private lemma heilbronnExponent_lt_two : heilbronnExponent < 2 := by
  have hk : 2 ≤ heilbronnK := heilbronnK_ge_two
  have hkR : (2 : ℝ) ≤ (heilbronnK : ℝ) := by exact_mod_cast hk
  unfold heilbronnExponent
  have hden : (1 : ℝ) < 100000 * (heilbronnK : ℝ) := by linarith
  have hlt : 1 / (100000 * (heilbronnK : ℝ)) < 1 := (div_lt_one (by linarith)).mpr hden
  linarith

attribute [local irreducible] OAI.Problem355.heilbronnT
  OAI.Problem355.heilbronnM

private def sampleExp (k : ℕ) : ℕ := 1 + 15 * (3029 * k + 1)

open OAI.Problem355 OAI.Problem355.Parameters in
private lemma sampleCard_pinch (k : ℕ) (hk2 : 2 ≤ k) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ (r : ℕ) (D : PrimeParameterData k r),
        cLo * (r : ℝ) ^ sampleExp k ≤ (D.sampleCard : ℝ) ∧
        (D.sampleCard : ℝ) ≤ cHi * (r : ℝ) ^ sampleExp k := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  let A : ℕ := 3029 * k + 1
  have hA_eq : 3030 * k = A + (k - 1) := by dsimp [A]; omega
  let cLo0 : ℝ := Real.sqrt ((100 * (k : ℝ) ^ 2) ^ A) / 2
  let cHi0 : ℝ := Real.sqrt (3 * (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ A)
  have hcLo_pos : 0 < cLo0 := by
    dsimp [cLo0]
    have h1 : 0 < (100 * (k : ℝ) ^ 2) ^ A := by positivity
    exact div_pos (Real.sqrt_pos.mpr h1) (by norm_num)
  have hcLo_le : cLo0 ≤ cHi0 := by
    have h1 : (100 * (k : ℝ) ^ 2) ^ A ≤ 3 * (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ A := by
      have hp : (100 * (k : ℝ) ^ 2) ^ A ≤ (200 * (k : ℝ) ^ 2) ^ A :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) A
      have h3 : (1 : ℝ) ≤ 3 * (2 : ℝ) ^ 30 := by norm_num
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 200 * (k : ℝ) ^ 2 by positivity) A]
    have hs : Real.sqrt ((100 * (k : ℝ) ^ 2) ^ A) ≤ cHi0 := Real.sqrt_le_sqrt h1
    have hs0 : 0 ≤ Real.sqrt ((100 * (k : ℝ) ^ 2) ^ A) := Real.sqrt_nonneg _
    calc
      cLo0 = Real.sqrt ((100 * (k : ℝ) ^ 2) ^ A) / 2 := rfl
      _ ≤ Real.sqrt ((100 * (k : ℝ) ^ 2) ^ A) := by linarith
      _ ≤ cHi0 := hs
  refine ⟨cLo0, cHi0, hcLo_pos, hcLo_le, ?_⟩
  intro r D
  have hr_ge : (400 * k ^ 2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast D.large_for_moment
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    nlinarith
  have hB_lo : 100 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 ≤ (D.B : ℝ) := by
    exact_mod_cast D.base_lower.le
  have hB_hi : (D.B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
    exact_mod_cast D.base_upper
  have hB_pos : (0 : ℝ) < (D.B : ℝ) := by
    have hpos : (0 : ℝ) < 100 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by positivity
    linarith
  have hh_eq : (D.h : ℝ) = (D.B : ℝ) ^ k := by
    dsimp [PrimeParameterData.h]; push_cast; rfl
  have hh_pos : (0 : ℝ) < (D.h : ℝ) := by rw [hh_eq]; positivity
  have hq_lo : (D.h : ℝ) ^ 100 ≤ (D.q : ℝ) := by
    exact_mod_cast D.auxiliary_lower.le
  have hq_hi : (D.q : ℝ) ≤ 2 * (D.h : ℝ) ^ 100 := by
    exact_mod_cast D.auxiliary_upper
  have hM_lo : (D.h : ℝ) ^ 101 ≤ (D.M : ℝ) := by
    dsimp [PrimeParameterData.M]; push_cast
    calc
      (D.h : ℝ) ^ 101 = (D.h : ℝ) * (D.h : ℝ) ^ 100 := by ring
      _ ≤ (D.h : ℝ) * (D.q : ℝ) := mul_le_mul_of_nonneg_left hq_lo hh_pos.le
  have hM_hi : (D.M : ℝ) ≤ 2 * (D.h : ℝ) ^ 101 := by
    dsimp [PrimeParameterData.M]; push_cast
    calc
      (D.h : ℝ) * (D.q : ℝ) ≤ (D.h : ℝ) * (2 * (D.h : ℝ) ^ 100) :=
        mul_le_mul_of_nonneg_left hq_hi hh_pos.le
      _ = 2 * (D.h : ℝ) ^ 101 := by ring
  have hN3_lo : (D.B : ℝ) ^ (3030 * k) ≤ (D.N : ℝ) ^ 3 := by
    dsimp [PrimeParameterData.N]; push_cast
    calc
      (D.B : ℝ) ^ (3030 * k) = ((D.h : ℝ) ^ 101) ^ 30 := by
            rw [hh_eq, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (D.M : ℝ) ^ 30 := pow_le_pow_left₀ (by positivity) hM_lo 30
      _ = ((D.M : ℝ) ^ 10) ^ 3 := by rw [← pow_mul]
  have hN3_hi : (D.N : ℝ) ^ 3 ≤ (2 : ℝ) ^ 30 * (D.B : ℝ) ^ (3030 * k) := by
    dsimp [PrimeParameterData.N]; push_cast
    calc
      ((D.M : ℝ) ^ 10) ^ 3 = (D.M : ℝ) ^ 30 := by rw [← pow_mul]
      _ ≤ (2 * (D.h : ℝ) ^ 101) ^ 30 := pow_le_pow_left₀ (by positivity) hM_hi 30
      _ = (2 : ℝ) ^ 30 * (D.B : ℝ) ^ (3030 * k) := by
            rw [mul_pow, hh_eq, ← pow_mul, ← pow_mul]; congr 2; ring
  have htau_pos : (0 : ℝ) < (D.tau : ℝ) := by exact_mod_cast D.tau_pos
  have htau_hi : (D.tau : ℝ) ≤ (D.B : ℝ) ^ (k - 1) := by
    have hnat : D.tau ≤ D.B ^ (k - 1) := Nat.div_le_self _ _
    exact_mod_cast hnat
  have htau_lo : (D.B : ℝ) ^ (k - 1) ≤ 3 * (D.tau : ℝ) := by
    exact_mod_cast previous_power_le_three_threshold D.base_ge_three D.two_le_k
  have hrpow : ((r : ℝ) ^ (15 * A)) ^ 2 = ((r : ℝ) ^ 30) ^ A := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hratio_lo : (100 * (k : ℝ) ^ 2) ^ A * ((r : ℝ) ^ (15 * A)) ^ 2 ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) := by
    have hB_pow : (D.B : ℝ) ^ A ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) := by
      rw [le_div_iff₀ htau_pos]
      calc
        (D.B : ℝ) ^ A * (D.tau : ℝ) ≤ (D.B : ℝ) ^ A * (D.B : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left htau_hi (by positivity)
        _ = (D.B : ℝ) ^ (3030 * k) := by rw [← pow_add, hA_eq]
        _ ≤ (D.N : ℝ) ^ 3 := hN3_lo
    calc
      (100 * (k : ℝ) ^ 2) ^ A * ((r : ℝ) ^ (15 * A)) ^ 2
          = (100 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) ^ A := by rw [hrpow, ← mul_pow]
      _ ≤ (D.B : ℝ) ^ A := pow_le_pow_left₀ (by positivity) hB_lo A
      _ ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) := hB_pow
  have hratio_hi : (D.N : ℝ) ^ 3 / (D.tau : ℝ) ≤
      3 * (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ A * ((r : ℝ) ^ (15 * A)) ^ 2 := by
    have hB_pow : (D.N : ℝ) ^ 3 / (D.tau : ℝ) ≤ 3 * (2 : ℝ) ^ 30 * (D.B : ℝ) ^ A := by
      rw [div_le_iff₀ htau_pos]
      calc
        (D.N : ℝ) ^ 3 ≤ (2 : ℝ) ^ 30 * (D.B : ℝ) ^ (3030 * k) := hN3_hi
        _ = (2 : ℝ) ^ 30 * (D.B : ℝ) ^ A * (D.B : ℝ) ^ (k - 1) := by
              rw [hA_eq, pow_add]; ring
        _ ≤ (2 : ℝ) ^ 30 * (D.B : ℝ) ^ A * (3 * (D.tau : ℝ)) :=
              mul_le_mul_of_nonneg_left htau_lo (by positivity)
        _ = 3 * (2 : ℝ) ^ 30 * (D.B : ℝ) ^ A * (D.tau : ℝ) := by ring
    calc
      (D.N : ℝ) ^ 3 / (D.tau : ℝ) ≤ 3 * (2 : ℝ) ^ 30 * (D.B : ℝ) ^ A := hB_pow
      _ ≤ 3 * (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) ^ A :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB_pos.le hB_hi A) (by positivity)
      _ = 3 * (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ A * ((r : ℝ) ^ (15 * A)) ^ 2 := by
            rw [mul_pow, ← hrpow]; simp only [mul_assoc]
  have hreal_lo : 2 * cLo0 * (r : ℝ) ^ sampleExp k ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
    have hsq := Real.sqrt_le_sqrt hratio_lo
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsq
    calc
      2 * cLo0 * (r : ℝ) ^ sampleExp k
          = (r : ℝ) * (Real.sqrt ((100 * (k : ℝ) ^ 2) ^ A) * (r : ℝ) ^ (15 * A)) := by
              dsimp [cLo0, sampleExp, A]; rw [pow_add, pow_one]; ring
      _ ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq hr_pos.le
  have hreal_hi : (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) ≤ cHi0 * (r : ℝ) ^ sampleExp k := by
    have hsq := Real.sqrt_le_sqrt hratio_hi
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsq
    calc
      (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ))
          ≤ (r : ℝ) * (cHi0 * (r : ℝ) ^ (15 * A)) :=
              mul_le_mul_of_nonneg_left hsq hr_pos.le
      _ = cHi0 * (r : ℝ) ^ sampleExp k := by
              dsimp [sampleExp, A]; rw [pow_add, pow_one]; ring
  have hge2 : (2 : ℝ) ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) :=
      (one_le_div htau_pos).mpr (by exact_mod_cast D.tau_le_cube)
    have hs1 : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
      simpa using Real.sqrt_le_sqrt h1
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    nlinarith
  constructor
  · have hhalf := sample_half_le_nat_floor hge2
    dsimp [PrimeParameterData.sampleCard]
    linarith
  · exact (Nat.floor_le (by positivity)).trans hreal_hi

private lemma sampleExp_ge_one (k : ℕ) : 1 ≤ sampleExp k :=
  Nat.le_add_right 1 _

open OAI.Problem355 OAI.Problem355.Parameters in
private lemma sampleCard_pinch_exists :
    ∃ (E : ℕ) (cLo cHi : ℝ), 1 ≤ E ∧ 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ (r : ℕ) (D : PrimeParameterData heilbronnK r),
        cLo * (r : ℝ) ^ E ≤ (D.sampleCard : ℝ) ∧
        (D.sampleCard : ℝ) ≤ cHi * (r : ℝ) ^ E := by
  obtain ⟨cLo, cHi, hcLo, hcLo_le, hpinch⟩ := sampleCard_pinch heilbronnK heilbronnK_ge_two
  exact ⟨sampleExp heilbronnK, cLo, cHi, sampleExp_ge_one heilbronnK, hcLo, hcLo_le, hpinch⟩

open OAI.Problem355 OAI.Problem355.Parameters in
private lemma exists_prime_power_configuration :
    ∃ R₀ : ℕ, 64 ≤ R₀ ∧ 400 * heilbronnK ^ 2 ≤ R₀ ∧
      ∀ r : ℕ, R₀ ≤ r → r.Prime → Odd r →
        ∀ D : PrimeParameterData heilbronnK r,
          3 ≤ D.sampleCard ∧
          ∃ P : Finset Point,
            P.card = D.sampleCard ∧
            pointsInUnitSquare P ∧
            triangleAreasAtLeast P (Real.rpow (D.sampleCard : ℝ) (-2 + heilbronnExponent)) := by
  let Ct : ℝ := (128 / 7 : ℝ) * UniformFixedFiberCount.countConstant
  have hCt : 0 ≤ Ct := mul_nonneg (by norm_num) UniformFixedFiberCount.countConstant_nonneg
  obtain ⟨r1, hr1⟩ := exists_nat_gt (4 * (8 : ℝ) + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2)
  let R₀ : ℕ := max (max 64 (400 * heilbronnK ^ 2)) r1
  refine ⟨R₀, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro r hr hprime hodd D
  let : Fact r.Prime := ⟨hprime⟩
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  have hr64 : 64 ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hlarge : 4 * (8 : ℝ) + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2 < (r : ℝ) :=
    hr1.trans_le (by exact_mod_cast (le_max_right _ _).trans hr)
  have hpair := ActualPointLaw.pairProbability_le D
  have htriple := ActualPointLaw.tripleProbability_le_of_count D
    UniformFixedFiberCount.countConstant_nonneg
    (fun A => ActualPointLaw.weightedFiberBound_of_matrix_count
      UniformFixedFiberCount.countConstant
      @UniformFixedFiberCount.matrix_fiber_le D A)
  obtain ⟨P, hcard, hsq, harea⟩ := ParameterSampling.configuration_of_law D
    (ActualPointLaw.pointLaw D) (by norm_num) hCt hlarge hpair htriple
  have htau_pos : (0 : ℝ) < (D.tau : ℝ) := by exact_mod_cast D.tau_pos
  have hN_pos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast D.N_pos
  have hr_real : (64 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr64
  have hge6 : (6 : ℝ) ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) :=
      (one_le_div htau_pos).mpr (by exact_mod_cast D.tau_le_cube)
    have hs1 : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
      simpa using Real.sqrt_le_sqrt h1
    nlinarith
  have h3 : 3 ≤ D.sampleCard := by
    dsimp [PrimeParameterData.sampleCard]
    have hle : (3 : ℝ) ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by linarith
    exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hle)
  have hhalf : (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) / 2 ≤ (D.sampleCard : ℝ) :=
    sample_half_le_nat_floor (by linarith)
  refine ⟨h3, P, hcard, hsq, ?_⟩
  refine triangleAreasAtLeast_of_scaled h3 hr_real D.sampleCard_le_power ?_
  intro p hp q hq s hs hpq hps hqs
  exact sample_size_scaled_area (by linarith) hN_pos htau_pos hhalf
    (harea p hp q hq s hs hpq hps hqs)

open OAI.Problem355 OAI.Problem355.Parameters in
private lemma exists_dense_unit_square_config :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ Q : Finset Point, Q.card = n ∧ pointsInUnitSquare Q ∧
          triangleAreasAtLeast Q (c₀ * Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  classical
  obtain ⟨E, cLo, cHi, hE1, hcLo, hcLo_le, hpinch⟩ := sampleCard_pinch_exists
  obtain ⟨R₀, hR64, hRk, hprime_cfg⟩ := exists_prime_power_configuration
  let C₀ : ℝ := (cHi / cLo) * (2 : ℝ) ^ E
  have hC₀_ge1 : 1 ≤ C₀ := by
    dsimp [C₀]
    have h1 : 1 ≤ cHi / cLo := (one_le_div hcLo).mpr hcLo_le
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
    nlinarith
  have hC₀_pos : 0 < C₀ := by linarith
  let N₀ : ℕ := max 3 (⌈cHi * (R₀ : ℝ) ^ E⌉₊ + 1)
  let c₀ : ℝ := Real.rpow C₀ (-2 + heilbronnExponent)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hC₀_pos _
  refine ⟨c₀, hc₀_pos, N₀, le_max_left _ _, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn_gt : cHi * (R₀ : ℝ) ^ E < (n : ℝ) := by
    have h1 : ⌈cHi * (R₀ : ℝ) ^ E⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
    have h2 : cHi * (R₀ : ℝ) ^ E ≤ (⌈cHi * (R₀ : ℝ) ^ E⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈cHi * (R₀ : ℝ) ^ E⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  let Dof : (r : ℕ) → 400 * heilbronnK ^ 2 ≤ r → PrimeParameterData heilbronnK r :=
    fun r hr => Classical.choice (exists_primeParameterData heilbronnK_ge_two hr)
  let Pred : ℕ → Prop := fun r =>
    ∃ hr : R₀ ≤ r, r.Prime ∧ Odd r ∧ n ≤ (Dof r (hRk.trans hr)).sampleCard
  have hPred_ex : ∃ r, Pred r := by
    let M : ℕ := max R₀ (⌈(n : ℝ) / cLo⌉₊ + 3)
    obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
    have hRp : R₀ ≤ p := (le_max_left _ _).trans hMp
    have hp3 : 3 ≤ p := by omega
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    refine ⟨p, hRp, hp, hodd, ?_⟩
    have hp_ge : (n : ℝ) / cLo ≤ (p : ℝ) := by
      have h1 : ⌈(n : ℝ) / cLo⌉₊ + 3 ≤ p := (le_max_right _ _).trans hMp
      have h2 : (n : ℝ) / cLo ≤ (⌈(n : ℝ) / cLo⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(n : ℝ) / cLo⌉₊ : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith
    have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hpow : (p : ℝ) ≤ (p : ℝ) ^ E := by
      simpa using pow_le_pow_right₀ h1p hE1
    have hlo := (hpinch p (Dof p (hRk.trans hRp))).1
    have hle : (n : ℝ) ≤ ((Dof p (hRk.trans hRp)).sampleCard : ℝ) := by
      calc
        (n : ℝ) = cLo * ((n : ℝ) / cLo) := by field_simp [hcLo.ne']
        _ ≤ cLo * (p : ℝ) := mul_le_mul_of_nonneg_left hp_ge hcLo.le
        _ ≤ cLo * (p : ℝ) ^ E := mul_le_mul_of_nonneg_left hpow hcLo.le
        _ ≤ ((Dof p (hRk.trans hRp)).sampleCard : ℝ) := hlo
    exact_mod_cast hle
  let r : ℕ := Nat.find hPred_ex
  have hr_spec : Pred r := Nat.find_spec hPred_ex
  obtain ⟨hrR, hrPrime, hrOdd, hrCard⟩ := hr_spec
  let Dr := Dof r (hRk.trans hrR)
  have hDr_le : (Dr.sampleCard : ℝ) ≤ C₀ * (n : ℝ) := by
    by_cases hsmall : r ≤ 2 * R₀
    · have hhi := (hpinch r Dr).2
      have hr2R : (r : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hsmall
      calc
        (Dr.sampleCard : ℝ) ≤ cHi * (r : ℝ) ^ E := hhi
        _ ≤ cHi * (2 * (R₀ : ℝ)) ^ E :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr2R _) (by linarith)
        _ = (2 : ℝ) ^ E * (cHi * (R₀ : ℝ) ^ E) := by rw [mul_pow]; ring
        _ ≤ (2 : ℝ) ^ E * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hn_gt.le (pow_nonneg (by norm_num) E)
        _ ≤ C₀ * (n : ℝ) := by
              dsimp [C₀]
              have h1 : 1 ≤ cHi / cLo := (one_le_div hcLo).mpr hcLo_le
              have h2E : (0 : ℝ) ≤ (2 : ℝ) ^ E := pow_nonneg (by norm_num) E
              calc
                (2 : ℝ) ^ E * (n : ℝ) = (1 * (2 : ℝ) ^ E) * (n : ℝ) := by ring
                _ ≤ ((cHi / cLo) * (2 : ℝ) ^ E) * (n : ℝ) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2E) (Nat.cast_nonneg n)
    · push Not at hsmall
      let m : ℕ := (r - 1) / 2
      have hm_ge : R₀ ≤ m := by omega
      have hm_ne : m ≠ 0 := by omega
      obtain ⟨p, hpPrime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
      have hp_lt_r : p < r := by omega
      have hp_ge_R : R₀ ≤ p := by omega
      have hp_odd : Odd p := hpPrime.odd_of_ne_two (by omega)
      have hnot : ¬ Pred p := Nat.find_min hPred_ex hp_lt_r
      have hp_card_lt : (Dof p (hRk.trans hp_ge_R)).sampleCard < n := by
        by_contra hge
        push Not at hge
        exact hnot ⟨hp_ge_R, hpPrime, hp_odd, hge⟩
      have hr_le_2p : (r : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (show r ≤ 2 * p by omega)
      have hhi := (hpinch r Dr).2
      have hlo := (hpinch p (Dof p (hRk.trans hp_ge_R))).1
      have hpn : ((Dof p (hRk.trans hp_ge_R)).sampleCard : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hp_card_lt.le
      calc
        (Dr.sampleCard : ℝ) ≤ cHi * (r : ℝ) ^ E := hhi
        _ ≤ cHi * (2 * (p : ℝ)) ^ E :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le_2p _) (by linarith)
        _ = C₀ * (cLo * (p : ℝ) ^ E) := by
              dsimp [C₀]; rw [mul_pow]; field_simp [hcLo.ne']
        _ ≤ C₀ * ((Dof p (hRk.trans hp_ge_R)).sampleCard : ℝ) :=
              mul_le_mul_of_nonneg_left hlo hC₀_pos.le
        _ ≤ C₀ * (n : ℝ) := mul_le_mul_of_nonneg_left hpn hC₀_pos.le
  obtain ⟨_, P, hPcard, hPsq, hParea⟩ := hprime_cfg r hrR hrPrime hrOdd Dr
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (hPcard.symm ▸ hrCard)
  refine ⟨Q, hQcard, fun p hp => hPsq p (hQP hp), ?_⟩
  intro p hp q hq s hs hpq hps hqs
  have h1 := hParea p (hQP hp) q (hQP hq) s (hQP hs) hpq hps hqs
  have hneg : -2 + heilbronnExponent ≤ 0 := by linarith [heilbronnExponent_lt_two]
  have hDr_pos : (0 : ℝ) < (Dr.sampleCard : ℝ) := by exact_mod_cast (by omega : 0 < Dr.sampleCard)
  have hmono : Real.rpow (C₀ * (n : ℝ)) (-2 + heilbronnExponent) ≤
      Real.rpow (Dr.sampleCard : ℝ) (-2 + heilbronnExponent) :=
    Real.rpow_le_rpow_of_nonpos hDr_pos hDr_le hneg
  have hmul : Real.rpow (C₀ * (n : ℝ)) (-2 + heilbronnExponent) =
      c₀ * Real.rpow (n : ℝ) (-2 + heilbronnExponent) :=
    Real.mul_rpow hC₀_pos.le (Nat.cast_nonneg n)
  rw [hmul] at hmono
  exact hmono.trans h1

-- Embed [0, 1]^2 into closedBall (0 : ℝ²) 1 by scaling by 1/2

private noncomputable def halfEmbed (p : OAI.Problem355.Point) : ℝ² :=
  WithLp.toLp 2 ![p.1 / 2, p.2 / 2]

private lemma halfEmbed_injective : Function.Injective halfEmbed := by
  intro p q h
  have h0 : (halfEmbed p) 0 = (halfEmbed q) 0 := congrArg (fun v => v 0) h
  have h1 : (halfEmbed p) 1 = (halfEmbed q) 1 := congrArg (fun v => v 1) h
  simp [halfEmbed] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

private lemma triangle_area_eq_coords (a b c : ℝ²) :
    EuclideanGeometry.triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
  rw [EuclideanGeometry.triangle_area, Orientation.areaForm_to_volumeForm,
    positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply]
  simp [Matrix.det_fin_two, Module.Basis.toMatrix]

private lemma halfEmbed_mem_closedBall {p : OAI.Problem355.Point}
    (hp : OAI.Problem355.pointInUnitSquare p) :
    halfEmbed p ∈ Metric.closedBall (0 : ℝ²) 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖halfEmbed p‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [halfEmbed, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    obtain ⟨h1, h2, h3, h4⟩ := hp
    nlinarith
  nlinarith [norm_nonneg (halfEmbed p)]

private lemma abs_triangle_area_halfEmbed (a b c : OAI.Problem355.Point) :
    |EuclideanGeometry.triangle_area (halfEmbed a) (halfEmbed b) (halfEmbed c)| =
      (1 / 4 : ℝ) * OAI.Problem355.triangleArea a b c := by
  rw [triangle_area_eq_coords]
  simp only [halfEmbed, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    OAI.Problem355.triangleArea]
  have hid :
      ((a.1 / 2 - c.1 / 2) * (b.2 / 2 - c.2 / 2) - (b.1 / 2 - c.1 / 2) * (a.2 / 2 - c.2 / 2)) / 2 =
      (1 / 4 : ℝ) * (((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) / 2) := by ring
  rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma triangle_area_eq_zero_of_collinear {a b c : ℝ²}
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    EuclideanGeometry.triangle_area a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  rw [triangle_area_eq_coords]
  have ha0 : a 0 = ra * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun u => u 0) hra
  have ha1 : a 1 = ra * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun u => u 1) hra
  have hb0 : b 0 = rb * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun u => u 0) hrb
  have hb1 : b 1 = rb * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun u => u 1) hrb
  have hc0 : c 0 = rc * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun u => u 0) hrc
  have hc1 : c 1 = rc * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun u => u 1) hrc
  rw [ha0, ha1, hb0, hb1, hc0, hc1]
  ring

private lemma minTriangleArea_le_four {S : Finset ℝ²} (h3 : 3 ≤ S.card)
    (hball : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1) :
    minTriangleArea S ≤ 4 := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨e⟩ := (Fintype.card_eq.mp (by simpa using hTcard.symm) : Nonempty (Fin 3 ≃ T))
  let p : Fin 3 → ℝ² := fun i => (e i).val
  have hp_inj : Function.Injective p :=
    Subtype.val_injective.comp e.injective
  have hp_mem : ∀ i, p i ∈ S := fun i => hTS (e i).property
  have hbdd : BddBelow {abs (EuclideanGeometry.triangle_area (q 0) (q 1) (q 2)) |
      (q : Fin 3 → ℝ²) (_ : Function.Injective q) (_ : ∀ i, q i ∈ S)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, _, _, rfl⟩
    exact abs_nonneg _
  have hle : minTriangleArea S ≤ |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| :=
    csInf_le hbdd ⟨p, hp_inj, hp_mem, rfl⟩
  have hcoord : ∀ i (j : Fin 2), |p i j| ≤ 1 := by
    intro i j
    have hm : ‖p i‖ ≤ 1 := by
      have := hball (hp_mem i)
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact (Real.norm_eq_abs (p i j) ▸ PiLp.norm_apply_le (p i) j).trans hm
  have hdiff : ∀ i₁ i₂ (j : Fin 2), |p i₁ j - p i₂ j| ≤ 2 := by
    intro i₁ i₂ j
    calc
      |p i₁ j - p i₂ j| ≤ |p i₁ j| + |p i₂ j| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hcoord i₁ j) (hcoord i₂ j)
      _ = 2 := by norm_num
  have hprod : ∀ i₁ i₂ i₃ i₄ (j₁ j₂ : Fin 2),
      |(p i₁ j₁ - p i₂ j₁) * (p i₃ j₂ - p i₄ j₂)| ≤ 4 := by
    intro i₁ i₂ i₃ i₄ j₁ j₂
    rw [abs_mul]
    calc
      |p i₁ j₁ - p i₂ j₁| * |p i₃ j₂ - p i₄ j₂| ≤ 2 * 2 :=
        mul_le_mul (hdiff i₁ i₂ j₁) (hdiff i₃ i₄ j₂) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have harea_le : |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| ≤ 4 := by
    rw [triangle_area_eq_coords, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      |(p 0 0 - p 2 0) * (p 1 1 - p 2 1) - (p 1 0 - p 2 0) * (p 0 1 - p 2 1)|
          ≤ |(p 0 0 - p 2 0) * (p 1 1 - p 2 1)| + |(p 1 0 - p 2 0) * (p 0 1 - p 2 1)| :=
            abs_sub _ _
      _ ≤ 4 + 4 := add_le_add (hprod 0 2 1 2 0 1) (hprod 1 2 0 2 0 1)
      _ = 4 * 2 := by norm_num
  exact hle.trans harea_le

private lemma alpha_power_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → c₁ * erdos_507.lower.answer n ≤ α n := by
  obtain ⟨c₀, hc₀, N₀, hN₃, hcfg⟩ := exists_dense_unit_square_config
  refine ⟨c₀ / 4, by positivity, N₀, hN₃, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := hN₃.trans hn
  obtain ⟨Q, hQcard, hQsq, hQarea⟩ := hcfg n hn
  let S : Finset ℝ² := Q.image halfEmbed
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective Q halfEmbed_injective, hQcard]
  have hSball : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact halfEmbed_mem_closedBall (hQsq a ha)
  have htri_lower : ∀ (p : Fin 3 → ℝ²), Function.Injective p → (∀ i, p i ∈ S) →
      (c₀ / 4) * erdos_507.lower.answer n ≤
        |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| := by
    intro p hinj hmem
    have hpre : ∀ i : Fin 3, ∃ a ∈ Q, halfEmbed a = p i := fun i =>
      Finset.mem_image.mp (hmem i)
    obtain ⟨a0, ha0, hp0⟩ := hpre 0
    obtain ⟨a1, ha1, hp1⟩ := hpre 1
    obtain ⟨a2, ha2, hp2⟩ := hpre 2
    have h01 : a0 ≠ a1 := fun h => by
      have : p 0 = p 1 := by rw [← hp0, ← hp1, h]
      exact absurd (hinj this) (by decide)
    have h02 : a0 ≠ a2 := fun h => by
      have : p 0 = p 2 := by rw [← hp0, ← hp2, h]
      exact absurd (hinj this) (by decide)
    have h12 : a1 ≠ a2 := fun h => by
      have : p 1 = p 2 := by rw [← hp1, ← hp2, h]
      exact absurd (hinj this) (by decide)
    rw [← hp0, ← hp1, ← hp2, abs_triangle_area_halfEmbed]
    have hqa : c₀ * erdos_507.lower.answer n ≤ OAI.Problem355.triangleArea a0 a1 a2 :=
      hQarea a0 ha0 a1 ha1 a2 ha2 h01 h02 h12
    linarith
  have hnonempty_tri :
      {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
        (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}.Nonempty := by
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hScard.symm ▸ hn3)
    obtain ⟨e⟩ := (Fintype.card_eq.mp (by simpa using hTcard.symm) : Nonempty (Fin 3 ≃ T))
    exact ⟨_, fun i => (e i).val, Subtype.val_injective.comp e.injective,
      fun i => hTS (e i).property, rfl⟩
  have hSmin : (c₀ / 4) * erdos_507.lower.answer n ≤ minTriangleArea S := by
    apply le_csInf hnonempty_tri
    rintro _ ⟨p, hinj, hmem, rfl⟩
    exact htri_lower p hinj hmem
  have hSnotCol : ¬ Collinear ℝ (S : Set ℝ²) := by
    intro hcol
    obtain ⟨_, p, hinj, hmem, _⟩ := hnonempty_tri
    have hsub : ({p 0, p 1, p 2} : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro x hx
      rcases hx with rfl | rfl | rfl <;> exact hmem _
    have hzero := triangle_area_eq_zero_of_collinear (hcol.subset hsub)
    have hlow := htri_lower p hinj hmem
    rw [hzero, abs_zero] at hlow
    have hpos : 0 < (c₀ / 4) * erdos_507.lower.answer n := by
      dsimp [erdos_507.lower.answer]
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)
    linarith
  have hBdd : BddAbove (minTriangleArea '' { T : Finset ℝ² |
      T.card = n ∧ ↑T ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (T : Set ℝ²) }) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨T, ⟨hTcard, hTball, _⟩, rfl⟩
    exact minTriangleArea_le_four (hTcard.symm ▸ hn3) hTball
  exact hSmin.trans (le_csSup hBdd ⟨S, ⟨hScard, hSball, hSnotCol⟩, rfl⟩)

-- Target theorems (verbatim signatures from FormalConjectures/ErdosProblems/507.lean)

theorem erdos_507.lower :
    (lowerBest =o[atTop] erdos_507.lower.answer) ∧ (erdos_507.lower.answer ≪ α) := by
  constructor
  · have hlog := isLittleO_log_rpow_atTop heilbronnExponent_pos
    have hnat : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ OAI.Problem355.heilbronnExponent) :=
      hlog.comp_tendsto tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff] at hnat ⊢
    intro c hc
    filter_upwards [hnat hc, eventually_ge_atTop 1] with n hnc hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp [lowerBest, erdos_507.lower.answer]
    have hsplit : (n : ℝ) ^ (-2 + OAI.Problem355.heilbronnExponent) =
        (n : ℝ) ^ OAI.Problem355.heilbronnExponent / (n : ℝ) ^ 2 := by
      rw [Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le, Real.rpow_two, div_eq_inv_mul]
    rw [hsplit, abs_div, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)), mul_div_assoc']
    have hnc' : |Real.log (n : ℝ)| ≤ c * |(n : ℝ) ^ OAI.Problem355.heilbronnExponent| := by
      simpa [Real.norm_eq_abs] using hnc
    exact div_le_div_of_nonneg_right hnc' (sq_nonneg _)
  · obtain ⟨c₁, hc₁, N₀, hN₃, hlow⟩ := alpha_power_lower
    rw [Asymptotics.isBigO_iff]
    refine ⟨c₁⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hans_nonneg : 0 ≤ erdos_507.lower.answer n :=
      Real.rpow_nonneg hn_pos.le _
    have hα_nonneg : 0 ≤ α n := (mul_nonneg hc₁.le hans_nonneg).trans (hlow n hn)
    rw [Real.norm_of_nonneg hans_nonneg, Real.norm_of_nonneg hα_nonneg]
    calc
      erdos_507.lower.answer n = c₁⁻¹ * (c₁ * erdos_507.lower.answer n) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * α n := mul_le_mul_of_nonneg_left (hlow n hn) (inv_nonneg.mpr hc₁.le)

theorem erdos_507.variants.lower_kps82 : lowerBest ≪ α :=
  erdos_507.lower.1.isBigO.trans erdos_507.lower.2

theorem erdos_507.variants.lower_erdos : α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.trans ?_ erdos_507.variants.lower_kps82
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans hn3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  dsimp [lowerBest]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_mul]
  exact div_le_div_of_nonneg_right hlog_ge1 (sq_nonneg _)

end Erdos507

#print axioms Erdos507.erdos_507.lower
#print axioms Erdos507.erdos_507.variants.lower_kps82
#print axioms Erdos507.erdos_507.variants.lower_erdos
