import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos232.erdos_232.variants.hexagonal_lower_bound`

Target: `FormalConjectures/ErdosProblems/232.lean#L105-L107`
(`Erdos232.erdos_232.variants.hexagonal_lower_bound`, `@[category research solved, AMS 28 52]`).

Proof: Take the regular hexagonal lattice $\Lambda = \{m (2, 0) + n (1, \sqrt{3}) : m, n \in \mathbb{Z}\}$
and $A = \bigcup_{p \in \Lambda} B(p, 1/2)$.
1. $A$ is open, hence `NullMeasurableSet A volume`.
2. Every nonzero lattice vector satisfies $\|p - q\| \ge 2$ (since $(2a+b)^2 + 3b^2 \ge 4$ for
   $(a, b) \in \mathbb{Z}^2 \setminus \{(0,0)\}$), so points in the same ball have distance $< 1$
   and points in distinct balls have distance $> 2 - 1/2 - 1/2 = 1$; thus $A$ avoids distance $1$.
3. Fundamental parallelograms $P_{m,n} = T([m, m+1) \times [n, n+1))$ have area $|\det T| = 2\sqrt{3}$
   and diameter $< 4$, so those with $B(T(m, n), 1/2) \subseteq B(0, R)$ cover $B(0, R - 5)$,
   giving $\ge \frac{\pi(R - 5)^2}{2\sqrt{3}}$ disjoint radius-$1/2$ balls inside $A \cap B(0, R)$.
   Hence $\operatorname{ballDensity}\,A\,R \ge \frac{\pi}{8\sqrt{3}}((R-5)/R)^2 \to \frac{\pi}{8\sqrt{3}}$.
-/

open Filter MeasureTheory Set Topology
open scoped EuclideanGeometry

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos214
/-- Verbatim definition from `FormalConjectures/ErdosProblems/214.lean`. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1
end Erdos214

namespace Erdos232

-- Verbatim definitions from `FormalConjectures/ErdosProblems/232.lean`
noncomputable def ballDensity (A : Set ℝ²) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : ℝ²) R)).toReal

noncomputable def upperDensity (A : Set ℝ²) : ℝ :=
  limsup (ballDensity A) atTop

noncomputable def m₁ : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
    Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d}

/-- Linear map `T (u, v) = (2u + v, √3 v)` generating the spacing-2 hexagonal lattice. -/
private noncomputable def hexMap : ℝ² →ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 ![2 * p 0 + p 1, Real.sqrt 3 * p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma hexMap_apply_zero (p : ℝ²) : hexMap p 0 = 2 * p 0 + p 1 := by simp [hexMap]
private lemma hexMap_apply_one (p : ℝ²) : hexMap p 1 = Real.sqrt 3 * p 1 := by simp [hexMap]

private lemma hexMap_det : LinearMap.det hexMap = 2 * Real.sqrt 3 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b hexMap 0 0 = 2 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  have h01 : LinearMap.toMatrix b b hexMap 0 1 = 1 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  have h10 : LinearMap.toMatrix b b hexMap 1 0 = 0 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  have h11 : LinearMap.toMatrix b b hexMap 1 1 = Real.sqrt 3 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  rw [h00, h01, h10, h11]
  ring

/-- Lattice point `lat (m, n) = hexMap (m, n)`. -/
private noncomputable def lat (k : ℤ × ℤ) : ℝ² :=
  hexMap (WithLp.toLp 2 ![(k.1 : ℝ), (k.2 : ℝ)])

/-- Distinct hexagonal lattice points are at distance at least `2`. -/
private lemma two_le_dist_lat {k₁ k₂ : ℤ × ℤ} (h : k₁ ≠ k₂) : 2 ≤ dist (lat k₁) (lat k₂) := by
  have hsq : 4 ≤ dist (lat k₁) (lat k₂) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [lat, hexMap_apply_zero, hexMap_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let a : ℤ := k₁.1 - k₂.1
    let b : ℤ := k₁.2 - k₂.2
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact h (Prod.ext (by omega) (by omega))
    have hint : (4 : ℤ) ≤ (2 * a + b) ^ 2 + 3 * b ^ 2 := by
      rcases eq_or_ne b 0 with hb0 | hb0
      · have ha0 : a ≠ 0 := hab.resolve_right (not_not.mpr hb0)
        have ha1 : 1 ≤ a ^ 2 := by rcases lt_or_gt_of_ne ha0 with h1 | h1 <;> nlinarith
        rw [hb0]
        nlinarith
      · have hb1 : 1 ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb0 with h1 | h1 <;> nlinarith
        have hpos : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 + a * b + b ^ 2) := by ring
        have h1 : 1 ≤ a ^ 2 + a * b + b ^ 2 := by
          have : 0 ≤ (2 * a + b) ^ 2 := sq_nonneg _
          nlinarith
        nlinarith
    have hreal : (4 : ℝ) ≤ ((2 * (a : ℝ) + (b : ℝ)) ^ 2 + 3 * (b : ℝ) ^ 2) := by exact_mod_cast hint
    have heq : (2 * (k₁.1 : ℝ) + (k₁.2 : ℝ) - (2 * (k₂.1 : ℝ) + (k₂.2 : ℝ))) ^ 2 +
        (Real.sqrt 3 * (k₁.2 : ℝ) - Real.sqrt 3 * (k₂.2 : ℝ)) ^ 2 =
        (2 * (a : ℝ) + (b : ℝ)) ^ 2 + 3 * (b : ℝ) ^ 2 := by
      have ha : (a : ℝ) = (k₁.1 : ℝ) - (k₂.1 : ℝ) := by simp [a]
      have hb : (b : ℝ) = (k₁.2 : ℝ) - (k₂.2 : ℝ) := by simp [b]
      rw [ha, hb]
      have hfactor : (Real.sqrt 3 * (k₁.2 : ℝ) - Real.sqrt 3 * (k₂.2 : ℝ)) ^ 2 =
          Real.sqrt 3 ^ 2 * ((k₁.2 : ℝ) - (k₂.2 : ℝ)) ^ 2 := by ring
      rw [hfactor, hs3]
      ring
    linarith
  have hnn : 0 ≤ dist (lat k₁) (lat k₂) := dist_nonneg
  nlinarith

/-- Volume of a 2D Euclidean ball of radius `r ≥ 0` is `ENNReal.ofReal (π * r^2)`. -/
private lemma volume_ball_R2 (x : ℝ²) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num
  rw [hG, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Volume of the unit square `[0, 1)^2` in `ℝ²` is `1`. -/
private lemma volume_unitSquare_R2 :
    volume ({p : ℝ² | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1} : Set ℝ²) = 1 := by
  have hmp : MeasurePreserving (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv
      volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : {p : ℝ² | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1} =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv ⁻¹'
        Set.univ.pi (fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_two]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp

/-- Every point of `hexMap '' ([0, 1)^2)` has norm `< 4`. -/
private lemma hexMap_unitSquare_norm_lt_four {u : ℝ²} (hu0 : u 0 ∈ Ico (0 : ℝ) 1)
    (hu1 : u 1 ∈ Ico (0 : ℝ) 1) : ‖hexMap u‖ < 4 := by
  have hsq : ‖hexMap u‖ ^ 2 < 16 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hexMap_apply_zero, hexMap_apply_one, Real.norm_eq_abs, sq_abs]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (2 * u 0 + u 1) ^ 2 ≤ 9 := by nlinarith [hu0.1, hu0.2, hu1.1, hu1.2]
    have h2 : (Real.sqrt 3 * u 1) ^ 2 = 3 * u 1 ^ 2 := by
      rw [mul_pow, hs3]
    have h3 : 3 * u 1 ^ 2 ≤ 3 := by nlinarith [hu1.1, hu1.2]
    linarith
  have hnn : 0 ≤ ‖hexMap u‖ := norm_nonneg _
  nlinarith

/-- Every point `y : ℝ²` lies in `lat k + hexMap '' ([0, 1)^2)` for some `k : ℤ × ℤ`. -/
private lemma exists_lat_parallelogram (y : ℝ²) :
    ∃ k : ℤ × ℤ, ∃ u : ℝ², u 0 ∈ Ico (0 : ℝ) 1 ∧ u 1 ∈ Ico (0 : ℝ) 1 ∧
      y = lat k + hexMap u := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let t1 : ℝ := y 1 / Real.sqrt 3
  let t0 : ℝ := (y 0 - t1) / 2
  let k : ℤ × ℤ := (⌊t0⌋, ⌊t1⌋)
  let u : ℝ² := WithLp.toLp 2 ![t0 - (⌊t0⌋ : ℝ), t1 - (⌊t1⌋ : ℝ)]
  refine ⟨k, u, ?_, ?_, ?_⟩
  · simp only [u, Set.mem_Ico]
    change 0 ≤ t0 - (⌊t0⌋ : ℝ) ∧ t0 - (⌊t0⌋ : ℝ) < 1
    exact ⟨sub_nonneg.mpr (Int.floor_le t0), by linarith [Int.lt_floor_add_one t0]⟩
  · simp only [u, Set.mem_Ico]
    change 0 ≤ t1 - (⌊t1⌋ : ℝ) ∧ t1 - (⌊t1⌋ : ℝ) < 1
    exact ⟨sub_nonneg.mpr (Int.floor_le t1), by linarith [Int.lt_floor_add_one t1]⟩
  · ext i
    fin_cases i
    · change y 0 = (lat k) 0 + (hexMap u) 0
      rw [lat, hexMap_apply_zero, hexMap_apply_zero]
      simp only [u, k, t0]
      change y 0 = (2 * (⌊(y 0 - t1) / 2⌋ : ℝ) + (⌊t1⌋ : ℝ)) +
        (2 * ((y 0 - t1) / 2 - (⌊(y 0 - t1) / 2⌋ : ℝ)) + (t1 - (⌊t1⌋ : ℝ)))
      ring
    · change y 1 = (lat k) 1 + (hexMap u) 1
      rw [lat, hexMap_apply_one, hexMap_apply_one]
      simp only [u, k, t1]
      change y 1 = Real.sqrt 3 * (⌊y 1 / Real.sqrt 3⌋ : ℝ) +
        Real.sqrt 3 * (y 1 / Real.sqrt 3 - (⌊y 1 / Real.sqrt 3⌋ : ℝ))
      field_simp [hs3.ne']
      ring

theorem erdos_232.variants.hexagonal_lower_bound :
    Real.pi / (8 * Real.sqrt 3) ≤ m₁ := by
  let A : Set ℝ² := ⋃ k : ℤ × ℤ, Metric.ball (lat k) (1 / 2)
  have hA_open : IsOpen A := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hA_meas : NullMeasurableSet A volume := hA_open.measurableSet.nullMeasurableSet
  have hA_avoid : Erdos214.UnitDistanceAvoiding A := by
    intro x hx y hy
    simp only [A, Set.mem_iUnion, Metric.mem_ball] at hx hy
    obtain ⟨k₁, hk₁⟩ := hx
    obtain ⟨k₂, hk₂⟩ := hy
    by_cases heq : k₁ = k₂
    · subst heq
      have hlt : dist x y < 1 := by
        calc dist x y ≤ dist x (lat k₁) + dist (lat k₁) y := dist_triangle _ _ _
          _ = dist x (lat k₁) + dist y (lat k₁) := by rw [dist_comm (lat k₁) y]
          _ < 1 / 2 + 1 / 2 := add_lt_add hk₁ hk₂
          _ = 1 := by norm_num
      exact hlt.ne
    · have hge2 : 2 ≤ dist (lat k₁) (lat k₂) := two_le_dist_lat heq
      have htri : dist (lat k₁) (lat k₂) ≤ dist (lat k₁) x + dist x y + dist y (lat k₂) := by
        linarith [dist_triangle (lat k₁) y (lat k₂), dist_triangle (lat k₁) x y]
      rw [dist_comm (lat k₁) x] at htri
      have hgt : 1 < dist x y := by linarith
      exact hgt.ne'
  -- Step 1: Lower bound `ballDensity A R` for all `R > 5`.
  have hball_lb : ∀ R : ℝ, 5 < R →
      (Real.pi / (8 * Real.sqrt 3)) * ((R - 5) / R) ^ 2 ≤ ballDensity A R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hR5 : 0 < R - 5 := by linarith
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    -- Finite set of lattice indices whose radius-1/2 ball fits inside `B(0, R)`.
    -- Any `k` with `‖lat k‖ < R - 1 / 2` has `|k.2| ≤ R` and `|k.1| ≤ R`.
    let M : ℕ := Nat.ceil (2 * R) + 2
    let box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
    let S : Finset (ℤ × ℤ) := box.filter fun k => ‖lat k‖ < R - 1 / 2
    have hS_spec : ∀ k : ℤ × ℤ, ‖lat k‖ < R - 1 / 2 → k ∈ S := by
      intro k hk
      simp only [S, Finset.mem_filter, box, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hk⟩
      · have h0 : |2 * (k.1 : ℝ) + (k.2 : ℝ)| ≤ ‖lat k‖ := by
          simpa [lat, hexMap_apply_zero, Real.norm_eq_abs] using
            PiLp.norm_apply_le (lat k) 0
        have h1 : |Real.sqrt 3 * (k.2 : ℝ)| ≤ ‖lat k‖ := by
          simpa [lat, hexMap_apply_one, Real.norm_eq_abs] using
            PiLp.norm_apply_le (lat k) 1
        have hk2 : |(k.2 : ℝ)| ≤ R := by
          rw [abs_mul, abs_of_pos hs3] at h1
          have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [abs_nonneg (k.2 : ℝ)]
        have hk1 : |(k.1 : ℝ)| ≤ R := by
          have : 2 * |(k.1 : ℝ)| - |(k.2 : ℝ)| ≤ |2 * (k.1 : ℝ) + (k.2 : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (2 * (k.1 : ℝ)) (-(k.2 : ℝ))
            simpa [abs_mul, abs_neg] using this
          linarith
        have hM : R ≤ (M : ℝ) := by
          have := Nat.le_ceil (2 * R)
          have hcast : (M : ℝ) = (Nat.ceil (2 * R) : ℝ) + 2 := by simp [M]
          linarith
        have habs : |(k.1 : ℝ)| ≤ (M : ℝ) := hk1.trans hM
        rw [abs_le] at habs
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      · have h1 : |Real.sqrt 3 * (k.2 : ℝ)| ≤ ‖lat k‖ := by
          simpa [lat, hexMap_apply_one, Real.norm_eq_abs] using
            PiLp.norm_apply_le (lat k) 1
        have hk2 : |(k.2 : ℝ)| ≤ R := by
          rw [abs_mul, abs_of_pos hs3] at h1
          have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [abs_nonneg (k.2 : ℝ)]
        have hM : R ≤ (M : ℝ) := by
          have := Nat.le_ceil (2 * R)
          have hcast : (M : ℝ) = (Nat.ceil (2 * R) : ℝ) + 2 := by simp [M]
          linarith
        have habs : |(k.2 : ℝ)| ≤ (M : ℝ) := hk2.trans hM
        rw [abs_le] at habs
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    -- Parallelograms `P k = (lat k + ·) '' (hexMap '' Q)` for `k ∈ S` cover `B(0, R - 5)`.
    let Q : Set ℝ² := {p : ℝ² | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ico (0 : ℝ) 1}
    let P : ℤ × ℤ → Set ℝ² := fun k => (fun v => lat k + v) '' (hexMap '' Q)
    have hcover : Metric.ball (0 : ℝ²) (R - 5) ⊆ ⋃ k ∈ S, P k := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      obtain ⟨k, u, hu0, hu1, rfl⟩ := exists_lat_parallelogram y
      have hu_lt : ‖hexMap u‖ < 4 := hexMap_unitSquare_norm_lt_four hu0 hu1
      have hlat_lt : ‖lat k‖ < R - 1 / 2 := by
        have htri : ‖lat k‖ ≤ ‖lat k + hexMap u‖ + ‖hexMap u‖ := by
          have := norm_sub_le (lat k + hexMap u) (hexMap u)
          simpa using this
        linarith
      refine Set.mem_iUnion₂.mpr ⟨k, hS_spec k hlat_lt, ?_⟩
      exact ⟨hexMap u, ⟨u, ⟨hu0, hu1⟩, rfl⟩, rfl⟩
    have hvol_P : ∀ k : ℤ × ℤ, volume (P k) = ENNReal.ofReal (2 * Real.sqrt 3) := by
      intro k
      simp only [P]
      have himg : (fun v => lat k + v) '' (hexMap '' Q) =
          (fun v => (-lat k) + v) ⁻¹' (hexMap '' Q) := by
        ext v
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hv; exact ⟨(-lat k) + v, hv, by abel⟩
      rw [himg, MeasureTheory.measure_preimage_add, Measure.addHaar_image_linearMap, hexMap_det,
        abs_of_pos (by positivity), volume_unitSquare_R2, mul_one]
    have hcard_lb : ENNReal.ofReal (Real.pi * (R - 5) ^ 2) ≤
        (S.card : ENNReal) * ENNReal.ofReal (2 * Real.sqrt 3) := by
      calc ENNReal.ofReal (Real.pi * (R - 5) ^ 2)
          = volume (Metric.ball (0 : ℝ²) (R - 5)) := (volume_ball_R2 0 hR5.le).symm
        _ ≤ volume (⋃ k ∈ S, P k) := measure_mono hcover
        _ ≤ ∑ k ∈ S, volume (P k) := measure_biUnion_finset_le S P
        _ = (S.card : ENNReal) * ENNReal.ofReal (2 * Real.sqrt 3) := by
            simp [hvol_P]
    -- Disjoint union of balls `B(lat k, 1/2)` for `k ∈ S` lies inside `A ∩ B(0, R)`.
    have hballs_sub : (⋃ k ∈ S, Metric.ball (lat k) (1 / 2)) ⊆ A ∩ Metric.ball (0 : ℝ²) R := by
      intro x hx
      obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp hx
      have hlat_lt : ‖lat k‖ < R - 1 / 2 := (Finset.mem_filter.mp hkS).2
      refine ⟨Set.mem_iUnion.mpr ⟨k, hxk⟩, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hxk
      have htri : ‖x‖ ≤ ‖x - lat k‖ + ‖lat k‖ := by
        have := norm_add_le (x - lat k) (lat k)
        simpa using this
      linarith
    have hballs_disj : Set.PairwiseDisjoint (S : Set (ℤ × ℤ))
        (fun k => Metric.ball (lat k) (1 / 2)) := by
      intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Metric.mem_ball] at hx1 hx2
      have h2 := two_le_dist_lat hne
      have htri := dist_triangle (lat k₁) x (lat k₂)
      rw [dist_comm (lat k₁) x] at htri
      linarith
    have hvol_A : (S.card : ENNReal) * ENNReal.ofReal (Real.pi * (1 / 2) ^ 2) ≤
        volume (A ∩ Metric.ball (0 : ℝ²) R) := by
      calc (S.card : ENNReal) * ENNReal.ofReal (Real.pi * (1 / 2) ^ 2)
          = ∑ k ∈ S, volume (Metric.ball (lat k) (1 / 2)) := by
              simp_rw [volume_ball_R2 _ (by norm_num : (0 : ℝ) ≤ 1 / 2), Finset.sum_const,
                nsmul_eq_mul]
        _ = volume (⋃ k ∈ S, Metric.ball (lat k) (1 / 2)) :=
              (measure_biUnion_finset hballs_disj (fun _ _ => Metric.isOpen_ball.measurableSet)).symm
        _ ≤ volume (A ∩ Metric.ball (0 : ℝ²) R) := measure_mono hballs_sub
    -- Convert ENNReal inequalities to ℝ and divide by `π * R^2`.
    have hfin_A : volume (A ∩ Metric.ball (0 : ℝ²) R) ≠ ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt
        (by rw [volume_ball_R2 0 hR0.le]; exact ENNReal.ofReal_lt_top) |>.ne
    have hcard_real : Real.pi * (R - 5) ^ 2 ≤ (S.card : ℝ) * (2 * Real.sqrt 3) := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hcard_lb
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have hvol_A_real : (S.card : ℝ) * (Real.pi / 4) ≤ (volume (A ∩ Metric.ball (0 : ℝ²) R)).toReal := by
      have h := ENNReal.toReal_mono hfin_A hvol_A
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
      linarith
    have hball_vol : (volume (Metric.ball (0 : ℝ²) R)).toReal = Real.pi * R ^ 2 := by
      rw [volume_ball_R2 0 hR0.le, ENNReal.toReal_ofReal (by positivity)]
    rw [ballDensity, hball_vol]
    have hden_pos : 0 < Real.pi * R ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hS_ge : Real.pi * (R - 5) ^ 2 / (2 * Real.sqrt 3) ≤ (S.card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact hcard_real
    have hmul : Real.pi * (R - 5) ^ 2 / (2 * Real.sqrt 3) * (Real.pi / 4) ≤
        (volume (A ∩ Metric.ball (0 : ℝ²) R)).toReal :=
      (mul_le_mul_of_nonneg_right hS_ge (by positivity)).trans hvol_A_real
    have heq : Real.pi / (8 * Real.sqrt 3) * ((R - 5) / R) ^ 2 * (Real.pi * R ^ 2) =
        Real.pi * (R - 5) ^ 2 / (2 * Real.sqrt 3) * (Real.pi / 4) := by
      field_simp [hR0.ne', hs3.ne']
      ring
    linarith
  -- Step 2: `Real.pi / (8 * Real.sqrt 3) ≤ upperDensity A`.
  have hbd_le_one : ∀ R : ℝ, ballDensity A R ≤ 1 := by
    intro R
    unfold ballDensity
    by_cases hR : R ≤ 0
    · have hemp : Metric.ball (0 : ℝ²) R = ∅ := Metric.ball_eq_empty.mpr hR
      simp [hemp]
    · push Not at hR
      have hfin : volume (Metric.ball (0 : ℝ²) R) ≠ ⊤ := by
        rw [volume_ball_R2 0 hR.le]; exact ENNReal.ofReal_ne_top
      have hpos : 0 < (volume (Metric.ball (0 : ℝ²) R)).toReal := by
        rw [volume_ball_R2 0 hR.le, ENNReal.toReal_ofReal (by positivity)]
        positivity
      rw [div_le_one hpos]
      exact ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_right)
  have hbd_nonneg : ∀ R : ℝ, 0 ≤ ballDensity A R := fun R =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have htend : Tendsto (fun R : ℝ => (Real.pi / (8 * Real.sqrt 3)) * ((R - 5) / R) ^ 2)
      atTop (𝓝 (Real.pi / (8 * Real.sqrt 3))) := by
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) - 5 / R) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun R : ℝ => (R - 5) / R) atTop (𝓝 1) := by
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    simpa using (tendsto_const_nhds.mul (h2.pow 2))
  have hupper_ge : Real.pi / (8 * Real.sqrt 3) ≤ upperDensity A := by
    unfold upperDensity
    have hlim_eq : limsup (fun R : ℝ => (Real.pi / (8 * Real.sqrt 3)) * ((R - 5) / R) ^ 2) atTop =
        Real.pi / (8 * Real.sqrt 3) := htend.limsup_eq
    rw [← hlim_eq]
    refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (5 : ℝ)] with R hR
      exact hball_lb R hR
    · exact isCoboundedUnder_le_of_le atTop fun R => by
        have : 0 ≤ (Real.pi / (8 * Real.sqrt 3)) * ((R - 5) / R) ^ 2 := by positivity
        exact this
    · exact isBoundedUnder_of ⟨1, hbd_le_one⟩
  -- Step 3: `upperDensity A ≤ m₁`.
  have hbdd : BddAbove {d : ℝ | ∃ B : Set ℝ², NullMeasurableSet B volume ∧
      Erdos214.UnitDistanceAvoiding B ∧ upperDensity B = d} := by
    refine ⟨1, ?_⟩
    rintro d ⟨B, _, _, rfl⟩
    unfold upperDensity
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun R =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    unfold ballDensity
    have hfin : volume (Metric.ball (0 : ℝ²) R) ≠ ⊤ := by
      rw [volume_ball_R2 0 hR.le]; exact ENNReal.ofReal_ne_top
    have hpos : 0 < (volume (Metric.ball (0 : ℝ²) R)).toReal := by
      rw [volume_ball_R2 0 hR.le, ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_right)
  exact hupper_ge.trans (le_csSup hbdd ⟨A, hA_meas, hA_avoid, rfl⟩)

end Erdos232

#print axioms Erdos232.erdos_232.variants.hexagonal_lower_bound
