import OAI.Geometry.Borsuk.Main

/-!
# Bridge: OAI/Geometry/Borsuk -> FormalConjectures/Wikipedia/BorsukConjecture

This file reproduces verbatim the definitions and target statements from
`FormalConjectures/Wikipedia/BorsukConjecture.lean` and proves:
- `Borsuk.borsuk_conjecture.not_of_nine_le` (`[category research solved, AMS 52]`, **UNLINKED!**):
  `∀ n ≥ 9, ¬ BorsukConjecture n`
- `Borsuk.borsuk_conjecture.not_nine` (`¬ BorsukConjecture 9`)
- `Borsuk.borsuk_conjecture` (`¬ ∀ n, 4 ≤ n → n ≤ 62 → BorsukConjecture n`)

Mathematical bridge:
OpenAI's `OAI/Geometry/Borsuk/Main.lean` proves only the 9-dimensional counterexample
`X₉ = coordinates9 '' projectorSet ⊆ ℝ⁹` of diameter `√2`. We observe that every rank-one
orthogonal projector `u uᵀ` (`‖u‖ = 1`) maps under `coordinates9` to a vector in `ℝ⁹` of
constant squared norm `‖x‖² = 3/4 < 1 = (√2)² / 2`.
We then formalize the spherical cone-lifting induction (Corollary 7.1 of [OAI26]):
given any bounded counterexample `S ⊆ ℝⁿ` on a sphere of radius `R` with `R² < 1`, diameter `√2`,
and `¬ HasBorsukCover (n + 1) S`, we embed `S` into `ℝⁿ⁺¹` at height `-t` and adjoin an apex
at height `h - t` where `h = √(2 - R²)` and `t = (1 - R²) / h`. Every point of the lifted set
has constant distance `√2` to the apex (forcing the apex into its own covering piece) and
constant squared norm `R'² = R² + t² = 1 / (2 - R²) < 1`, preserving the induction invariant
for all `n ≥ 9`.
-/

scoped[EuclideanGeometry] notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

open Metric Bornology
open scoped EuclideanGeometry

namespace Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

-- Verbatim definitions from FormalConjectures/Wikipedia/BorsukConjecture.lean

def HasBorsukCover (k : ℕ) (s : Set E) : Prop :=
  ∃ c : Fin k → Set E, s ⊆ ⋃ i, c i ∧ ∀ i, ediam (c i) < ediam s

def BorsukConjecture (n : ℕ) : Prop :=
  ∀ s : Set (ℝ^n), IsBounded s → s.Nontrivial → HasBorsukCover (n + 1) s

-- Inductive spherical counterexample invariant (diameter = √2, sphere radius R with R² < 1)

private structure SphericalCounterexample (n : ℕ) where
  S : Set (ℝ^n)
  R : ℝ
  hR_nonneg : 0 ≤ R
  hR_sq : R ^ 2 < 1
  hbounded : IsBounded S
  hSphere : ∀ x ∈ S, ‖x‖ ^ 2 = R ^ 2
  hDiam : diam S = Real.sqrt 2
  hNoCover : ¬ HasBorsukCover (n + 1) S

private lemma ediam_eq_ofReal_diam {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsBounded s) : ediam s = ENNReal.ofReal (diam s) := by
  rw [Metric.diam, ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hs)]

private lemma SphericalCounterexample.ediam_eq {n : ℕ} (E : SphericalCounterexample n) :
    ediam E.S = ENNReal.ofReal (Real.sqrt 2) := by
  rw [← E.hDiam, ediam_eq_ofReal_diam E.hbounded]

private lemma SphericalCounterexample.nontrivial {n : ℕ} (E : SphericalCounterexample n) :
    E.S.Nontrivial := by
  by_contra h
  rw [Set.not_nontrivial_iff] at h
  have hd : diam E.S = 0 := Metric.diam_subsingleton h
  rw [E.hDiam] at hd
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

-- Base case: n = 9 from OAI.BorsukNine

private lemma coordinates9_projector_norm_sq {u : OAI.BorsukNine.Vector4} (hu : ‖u‖ = 1) :
    ‖OAI.BorsukNine.coordinates9 (OAI.BorsukNine.projector u)‖ ^ 2 = 3 / 4 := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hn
    simpa [Fin.sum_univ_four] using hn
  have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h12 : (Real.sqrt 12) ^ 2 = (12 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [OAI.BorsukNine.coordinates9, OAI.BorsukNine.projector,
    Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, div_pow, mul_pow, h2, h6, h12, add_zero]
  nlinarith [hsum]

private noncomputable def baseNine : SphericalCounterexample 9 := by
  obtain ⟨hcompact, htrace, hdiam, hnocover⟩ := OAI.BorsukNine.main_theorem
  let X : Set (ℝ^9) := OAI.BorsukNine.coordinates9 '' OAI.BorsukNine.projectorSet
  have hXcompact : IsCompact X := hcompact.image OAI.BorsukNine.continuous_coordinates9
  have hXbounded : IsBounded X := hXcompact.isBounded
  have hXdiam : diam X = Real.sqrt 2 := by
    dsimp [X]
    rw [OAI.BorsukNine.coordinates9_diam OAI.BorsukNine.projectorSet htrace, hdiam]
  have hXediam : ediam X = ENNReal.ofReal (Real.sqrt 2) := by
    rw [← hXdiam, ediam_eq_ofReal_diam hXbounded]
  refine ⟨X, Real.sqrt (3 / 4), Real.sqrt_nonneg _, ?_, hXbounded, ?_, hXdiam, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [Real.sq_sqrt (by norm_num)]
    exact coordinates9_projector_norm_sq hu
  · rintro ⟨c, hcover, hsmall⟩
    let C : Fin 10 → Set OAI.BorsukNine.Vector9 := fun i => c i ∩ X
    have hCsub : ∀ i, C i ⊆ X := fun i => Set.inter_subset_right
    have hCcov : X ⊆ ⋃ i, C i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
      exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
    have hCdiam : ∀ i, diam (C i) < Real.sqrt 2 := by
      intro i
      have hCb : IsBounded (C i) := hXbounded.subset (hCsub i)
      have hed : ediam (C i) < ENNReal.ofReal (Real.sqrt 2) := by
        calc
          ediam (C i) ≤ ediam (c i) := ediam_mono Set.inter_subset_left
          _ < ediam X := hsmall i
          _ = ENNReal.ofReal (Real.sqrt 2) := hXediam
      rw [ediam_eq_ofReal_diam hCb] at hed
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))).mp hed
    exact hnocover (OAI.BorsukNine.coordinates9_cover_pullback
      OAI.BorsukNine.projectorSet htrace C hCsub hCcov hCdiam)

-- Inductive lifting step: n → n + 1

private noncomputable def liftVec {n : ℕ} (x : ℝ^n) (z : ℝ) : ℝ^(n + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin n => x i) z)

private lemma liftVec_norm_sq {n : ℕ} (x : ℝ^n) (z : ℝ) :
    ‖liftVec x z‖ ^ 2 = ‖x‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [liftVec, PiLp.toLp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma liftVec_sub {n : ℕ} (x y : ℝ^n) (z w : ℝ) :
    liftVec x z - liftVec y w = liftVec (x - y) (z - w) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftVec]
  · intro j
    simp [liftVec]

private lemma liftVec_dist_sq {n : ℕ} (x y : ℝ^n) (z w : ℝ) :
    dist (liftVec x z) (liftVec y w) ^ 2 = dist x y ^ 2 + (z - w) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, liftVec_sub, liftVec_norm_sq]

private lemma liftVec_isometry {n : ℕ} (z : ℝ) :
    Isometry (fun x : ℝ^n => liftVec x z) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have hsq : dist (liftVec x z) (liftVec y z) ^ 2 = dist x y ^ 2 := by
    rw [liftVec_dist_sq]; ring
  nlinarith [dist_nonneg (x := liftVec x z) (y := liftVec y z), dist_nonneg (x := x) (y := y)]

private noncomputable def step {n : ℕ} (E : SphericalCounterexample n) :
    SphericalCounterexample (n + 1) := by
  let h : ℝ := Real.sqrt (2 - E.R ^ 2)
  have h_sq_pos : 1 < 2 - E.R ^ 2 := by linarith [E.hR_sq]
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have hh_sq : h ^ 2 = 2 - E.R ^ 2 := Real.sq_sqrt (by linarith)
  let t : ℝ := (1 - E.R ^ 2) / h
  let embed : ℝ^n → ℝ^(n + 1) := fun x => liftVec x (-t)
  let apex : ℝ^(n + 1) := liftVec 0 (h - t)
  let S' : Set (ℝ^(n + 1)) := insert apex (embed '' E.S)
  have hR'_sq_eq : E.R ^ 2 + t ^ 2 = 1 / (2 - E.R ^ 2) := by
    dsimp [t]
    rw [div_pow, hh_sq]
    have hden : (2 - E.R ^ 2 : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hR'_sq_pos : 0 ≤ 1 / (2 - E.R ^ 2) := by positivity
  have hR'_sq_lt : 1 / (2 - E.R ^ 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  let R' : ℝ := Real.sqrt (1 / (2 - E.R ^ 2))
  have hR'_sq : R' ^ 2 = 1 / (2 - E.R ^ 2) := Real.sq_sqrt hR'_sq_pos
  have hdist_apex : ∀ x ∈ E.S, dist (embed x) apex = Real.sqrt 2 := by
    intro x hx
    have hsq : dist (embed x) apex ^ 2 = 2 := by
      dsimp [embed, apex]
      rw [liftVec_dist_sq, dist_zero_right, E.hSphere x hx]
      have : (-t - (h - t)) ^ 2 = h ^ 2 := by ring
      rw [this, hh_sq]
      ring
    have hnonneg : 0 ≤ dist (embed x) apex := dist_nonneg
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hS'_sphere : ∀ p ∈ S', ‖p‖ ^ 2 = R' ^ 2 := by
    rintro p (rfl | ⟨x, hx, rfl⟩)
    · dsimp [apex]
      rw [liftVec_norm_sq, norm_zero, zero_pow two_ne_zero, zero_add, hR'_sq]
      have hht : (h - t) ^ 2 = E.R ^ 2 + t ^ 2 := by
        have h2ht : 2 * h * t = 2 - 2 * E.R ^ 2 := by
          dsimp [t]
          field_simp [hh_pos.ne']
        nlinarith [hh_sq, h2ht]
      rw [hht, hR'_sq_eq]
    · dsimp [embed]
      rw [liftVec_norm_sq, E.hSphere x hx, neg_sq, hR'_sq_eq, hR'_sq]
  have hS'_bounded : IsBounded S' := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ^(n + 1))) (r := R')).subset ?_
    intro p hp
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hp_sq := hS'_sphere p hp
    nlinarith [norm_nonneg p, Real.sqrt_nonneg (1 / (2 - E.R ^ 2))]
  have hS'_diam : diam S' = Real.sqrt 2 := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) ?_
      rintro p hp q hq
      rcases hp with rfl | ⟨x, hx, rfl⟩
      · rcases hq with rfl | ⟨y, hy, rfl⟩
        · simp [Real.sqrt_nonneg]
        · rw [dist_comm, hdist_apex y hy]
      · rcases hq with rfl | ⟨y, hy, rfl⟩
        · rw [hdist_apex x hx]
        · rw [(liftVec_isometry (-t)).dist_eq x y, ← E.hDiam]
          exact Metric.dist_le_diam_of_mem E.hbounded hx hy
    · obtain ⟨x, hx⟩ := E.nontrivial.nonempty
      calc
        Real.sqrt 2 = dist (embed x) apex := (hdist_apex x hx).symm
        _ ≤ diam S' := Metric.dist_le_diam_of_mem hS'_bounded
            (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩) (Set.mem_insert _ _)
  have hS'_ediam : ediam S' = ENNReal.ofReal (Real.sqrt 2) := by
    rw [← hS'_diam, ediam_eq_ofReal_diam hS'_bounded]
  refine ⟨S', R', Real.sqrt_nonneg _, ?_, hS'_bounded, hS'_sphere, hS'_diam, ?_⟩
  · rw [hR'_sq]; exact hR'_sq_lt
  · rintro ⟨c, hcover, hsmall⟩
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover (Set.mem_insert apex _))
    have hnot : ∀ x ∈ E.S, embed x ∉ c i₀ := by
      intro x hx hmem
      have hed : edist (embed x) apex = ediam S' := by
        rw [edist_dist, hdist_apex x hx, hS'_ediam]
      have hle : ediam S' ≤ ediam (c i₀) := by
        rw [← hed]
        exact Metric.edist_le_ediam_of_mem hmem hi₀
      exact (hsmall i₀).not_ge hle
    refine E.hNoCover ⟨fun j : Fin (n + 1) => embed ⁻¹' (c (i₀.succAbove j)), ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))
      have hne : i ≠ i₀ := fun heq => hnot x hx (heq ▸ hi)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact Set.mem_iUnion.mpr ⟨j, hi⟩
    · intro j
      calc
        ediam (embed ⁻¹' c (i₀.succAbove j))
            = ediam (embed '' (embed ⁻¹' c (i₀.succAbove j))) :=
              ((liftVec_isometry (-t)).ediam_image _).symm
        _ ≤ ediam (c (i₀.succAbove j)) := ediam_mono (Set.image_preimage_subset _ _)
        _ < ediam S' := hsmall (i₀.succAbove j)
        _ = ediam E.S := by rw [hS'_ediam, E.ediam_eq]

private noncomputable def counterexampleFromNine : ∀ k : ℕ, SphericalCounterexample (9 + k)
  | 0 => baseNine
  | k + 1 => step (counterexampleFromNine k)

-- Target theorems (verbatim signatures from FormalConjectures/Wikipedia/BorsukConjecture.lean)

theorem borsuk_conjecture.not_of_nine_le (n : ℕ) (hn : 9 ≤ n) : ¬ BorsukConjecture n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro hB
  let E := counterexampleFromNine k
  exact E.hNoCover (hB E.S E.hbounded E.nontrivial)

theorem borsuk_conjecture.not_nine : ¬ BorsukConjecture 9 :=
  borsuk_conjecture.not_of_nine_le 9 le_rfl

theorem borsuk_conjecture : ¬ ∀ n, 4 ≤ n → n ≤ 62 → BorsukConjecture n := by
  intro h
  exact borsuk_conjecture.not_nine (h 9 (by norm_num) (by norm_num))

end Borsuk

#print axioms Borsuk.borsuk_conjecture.not_of_nine_le
#print axioms Borsuk.borsuk_conjecture.not_nine
#print axioms Borsuk.borsuk_conjecture
