import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CsimaSawyer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Bridge: PaperLib (`CsimaSawyer`) -> FormalConjectures/ErdosProblems/210

This file reproduces verbatim the definitions `ℝ²`, `EuclideanGeometry.ordinaryLines`,
`Erdos210.f`, and the unlinked `research solved` theorem statement from
`FormalConjectures/ErdosProblems/210.lean` (zero overlap with open PRs `#9284` and `#9309`,
which only touch `variants.seven`, `parts.i`, `lower_bound`, and `parts.ii`):
- `Erdos210.erdos_210.variants.csima_sawyer` (`@[category research solved, AMS 5 51]`, UNLINKED!) —
  **The Csima–Sawyer Theorem (1993)**: for every $n \ge 8$, every noncollinear set of $n$ points
  in $\mathbb{R}^2$ determines at least $6n/13$ ordinary lines (`6 * n ≤ 13 * f n`).

Proved via projective duality from `PaperLib.LineArrangement.six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le`
and `Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine`.
Depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry LinearAlgebra.Projectivization

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean
-- ============================================================================

/-- The distinct ordinary lines of a finite point set. The image removes duplicate lines. -/
noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

end EuclideanGeometry

namespace Erdos210

open EuclideanGeometry Filter

-- ============================================================================
-- Verbatim definition from FormalConjectures/ErdosProblems/210.lean
-- ============================================================================

/-- The sharp ordinary-line guarantee for noncollinear sets of $n$ points.
For $n<3$, there are no such configurations, and the infimum is $0$. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

-- ============================================================================
-- Projective duality bridge: ℝ² points ↔ orthogonal projective lines in ℙ ℝ (Fin 3 → ℝ)
-- ============================================================================

private lemma homVec_ne_zero (p : ℝ²) : (![p 0, p 1, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  norm_num at h2

private noncomputable def embedPt (p : ℝ²) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![p 0, p 1, 1] (homVec_ne_zero p)

private lemma embedPt_injective : Function.Injective embedPt := by
  intro p q hpq
  rw [embedPt, embedPt, Projectivization.mk_eq_mk_iff] at hpq
  obtain ⟨c, hc⟩ := hpq
  have h2 := congrFun hc 2
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Units.smul_def] at h2 h0 h1
  simp [h2] at h0 h1
  ext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm

private lemma mem_orthogonalLine_embedPt_iff (w : Fin 3 → ℝ) (hw : w ≠ 0) (p : ℝ²) :
    Projectivization.mk ℝ w hw ∈ Projectivization.orthogonalLine (embedPt p) ↔
      w 0 * p 0 + w 1 * p 1 + w 2 = 0 := by
  rw [Projectivization.mem_orthogonalLine_iff, embedPt, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private lemma line_eq_zero_locus_of_two_pts {w : Fin 3 → ℝ} (hw : w ≠ 0)
    {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂)
    (hp₁ : w 0 * p₁ 0 + w 1 * p₁ 1 + w 2 = 0)
    (hp₂ : w 0 * p₂ 0 + w 1 * p₂ 1 + w 2 = 0)
    (p : ℝ²) :
    w 0 * p 0 + w 1 * p 1 + w 2 = 0 ↔ p ∈ line[ℝ, p₁, p₂] := by
  have hw01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hw2 : w 2 = 0 := by rw [h.1, h.2] at hp₁; linarith
    apply hw
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
    · exact hw2
  constructor
  · intro hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hd : p₂ 0 - p₁ 0 ≠ 0 ∨ p₂ 1 - p₁ 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext i
      fin_cases i
      · dsimp; linarith
      · dsimp; linarith
    have hdet : (p 0 - p₁ 0) * (p₂ 1 - p₁ 1) = (p 1 - p₁ 1) * (p₂ 0 - p₁ 0) := by
      have ha : w 0 * (p 0 - p₁ 0) + w 1 * (p 1 - p₁ 1) = 0 := by linarith
      have hb : w 0 * (p₂ 0 - p₁ 0) + w 1 * (p₂ 1 - p₁ 1) = 0 := by linarith
      rcases hw01 with h0 | h1
      · have hmul : w 0 * ((p 0 - p₁ 0) * (p₂ 1 - p₁ 1) - (p 1 - p₁ 1) * (p₂ 0 - p₁ 0)) = 0 := by
          calc w 0 * ((p 0 - p₁ 0) * (p₂ 1 - p₁ 1) - (p 1 - p₁ 1) * (p₂ 0 - p₁ 0))
              = (w 0 * (p 0 - p₁ 0) + w 1 * (p 1 - p₁ 1)) * (p₂ 1 - p₁ 1) -
                (w 0 * (p₂ 0 - p₁ 0) + w 1 * (p₂ 1 - p₁ 1)) * (p 1 - p₁ 1) := by ring
            _ = 0 := by rw [ha, hb]; ring
        have := (mul_eq_zero.mp hmul).resolve_left h0
        linarith
      · have hmul : w 1 * ((p 0 - p₁ 0) * (p₂ 1 - p₁ 1) - (p 1 - p₁ 1) * (p₂ 0 - p₁ 0)) = 0 := by
          calc w 1 * ((p 0 - p₁ 0) * (p₂ 1 - p₁ 1) - (p 1 - p₁ 1) * (p₂ 0 - p₁ 0))
              = (w 0 * (p₂ 0 - p₁ 0) + w 1 * (p₂ 1 - p₁ 1)) * (p 0 - p₁ 0) -
                (w 0 * (p 0 - p₁ 0) + w 1 * (p 1 - p₁ 1)) * (p₂ 0 - p₁ 0) := by ring
            _ = 0 := by rw [ha, hb]; ring
        have := (mul_eq_zero.mp hmul).resolve_left h1
        linarith
    rcases hd with hdx | hdy
    · refine ⟨(p 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply]
        dsimp
        field_simp [hdx]
        ring
      · simp only [AffineMap.lineMap_apply]
        dsimp
        field_simp [hdx]
        linarith
    · refine ⟨(p 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply]
        dsimp
        field_simp [hdy]
        linarith
      · simp only [AffineMap.lineMap_apply]
        dsimp
        field_simp [hdy]
        ring
  · intro hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
    obtain ⟨t, rfl⟩ := hp
    simp only [AffineMap.lineMap_apply]
    calc w 0 * (t * (p₂ 0 - p₁ 0) + p₁ 0) + w 1 * (t * (p₂ 1 - p₁ 1) + p₁ 1) + w 2
        = t * ((w 0 * p₂ 0 + w 1 * p₂ 1 + w 2) - (w 0 * p₁ 0 + w 1 * p₁ 1 + w 2)) +
          (w 0 * p₁ 0 + w 1 * p₁ 1 + w 2) := by ring
      _ = 0 := by rw [hp₁, hp₂]; ring

open scoped Classical in
private lemma mem_ordinaryLines_iff {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ ordinaryLines s ↔
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L) ∧
        (s.filter fun p => p ∈ L).card = 2 := by
  simp only [ordinaryLines, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, ⟨⟨ha, hb⟩, hab⟩, hL⟩, hcard⟩
    refine ⟨⟨a, ha, b, hb, hab, hL⟩, ?_⟩
    convert hcard
  · rintro ⟨⟨a, ha, b, hb, hab, hL⟩, hcard⟩
    refine ⟨⟨a, b, ⟨⟨ha, hb⟩, hab⟩, hL⟩, ?_⟩
    convert hcard

private lemma six_mul_card_le_thirteen_mul_ordinaryLines (s : Finset ℝ²)
    (hs8 : 8 ≤ s.card) (hnc : ¬ Collinear ℝ (s : Set ℝ²)) :
    6 * s.card ≤ 13 * (ordinaryLines s).card := by
  classical
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := embedPt '' (s : Set ℝ²)
  let 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))) := Projectivization.orthogonalLine '' S
  have hS_fin : S.Finite := s.finite_toSet.image embedPt
  have h𝒜_fin : 𝒜.Finite := hS_fin.image Projectivization.orthogonalLine
  have h𝒜_cross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 :=
    Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine S
  have h𝒜_ncard : 𝒜.ncard = s.card := by
    rw [LineArrangement.ncard_image_orthogonalLine,
      Set.ncard_image_of_injective _ embedPt_injective, Set.ncard_coe_finset]
  have h𝒜_notp : ¬ LineArrangement.IsPencil 𝒜 := by
    rw [LineArrangement.isPencil_iff]
    rintro ⟨q, hq⟩
    induction q using Projectivization.ind with | h w hw =>
    have h1 : 1 < s.card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1
    have hmem : ∀ p ∈ s, w 0 * p 0 + w 1 * p 1 + w 2 = 0 := fun p hp => by
      have hL : Projectivization.orthogonalLine (embedPt p) ∈ 𝒜 :=
        ⟨embedPt p, ⟨p, hp, rfl⟩, rfl⟩
      exact (mem_orthogonalLine_embedPt_iff w hw p).mp (hq _ hL)
    apply hnc
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp₁)]
    refine ⟨p₂ - p₁, fun p hp => ?_⟩
    have hpL : p ∈ line[ℝ, p₁, p₂] :=
      (line_eq_zero_locus_of_two_pts hw hne (hmem p₁ hp₁) (hmem p₂ hp₂) p).mp
        (hmem p (Finset.mem_coe.mp hp))
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hpL
    obtain ⟨t, rfl⟩ := hpL
    refine ⟨t, ?_⟩
    simp [AffineMap.lineMap_apply, vsub_eq_sub, add_comm]
  have hcs := PaperLib.LineArrangement.six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le
    h𝒜_fin h𝒜_cross h𝒜_notp (by omega)
  rw [h𝒜_ncard] at hcs
  have hcard_le : LineArrangement.pointCountOfMultiplicity 𝒜 2 ≤ (ordinaryLines s).card := by
    rw [LineArrangement.pointCountOfMultiplicity_def]
    let V₂ := LineArrangement.verticesOfMultiplicity 𝒜 2
    have hV₂_fin : V₂.Finite :=
      (LineArrangement.finite_vertices h𝒜_fin h𝒜_cross.isLineArrangement).subset
        (LineArrangement.verticesOfMultiplicity_subset_vertices 𝒜 2)
    have hpair : ∀ q ∈ V₂, ∃ p₁ ∈ s, ∃ p₂ ∈ s, p₁ ≠ p₂ ∧
        (∀ p : ℝ², q ∈ Projectivization.orthogonalLine (embedPt p) ↔ p ∈ line[ℝ, p₁, p₂]) ∧
        line[ℝ, p₁, p₂] ∈ ordinaryLines s := by
      intro q hq
      have hmul : LineArrangement.multiplicity 𝒜 q = 2 :=
        (LineArrangement.mem_verticesOfMultiplicity_iff.mp hq).2
      rw [LineArrangement.multiplicity_image_orthogonalLine] at hmul
      have hfilt_eq : {v ∈ S | q ∈ Projectivization.orthogonalLine v} =
          embedPt '' ((s.filter fun p => q ∈ Projectivization.orthogonalLine (embedPt p)) : Set ℝ²) := by
        ext v
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, S]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hqp⟩
          exact ⟨p, ⟨hp, hqp⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hqp⟩, rfl⟩
          exact ⟨⟨p, hp, rfl⟩, hqp⟩
      rw [hfilt_eq, Set.ncard_image_of_injective _ embedPt_injective, Set.ncard_coe_finset] at hmul
      obtain ⟨p₁, p₂, hne, hset⟩ := Finset.card_eq_two.mp hmul
      have hp₁_mem : p₁ ∈ s.filter (fun p => q ∈ Projectivization.orthogonalLine (embedPt p)) := by
        rw [hset]; simp
      have hp₂_mem : p₂ ∈ s.filter (fun p => q ∈ Projectivization.orthogonalLine (embedPt p)) := by
        rw [hset]; simp
      have hp₁ := Finset.mem_filter.mp hp₁_mem
      have hp₂ := Finset.mem_filter.mp hp₂_mem
      have hiff : ∀ p : ℝ², q ∈ Projectivization.orthogonalLine (embedPt p) ↔ p ∈ line[ℝ, p₁, p₂] := by
        induction q using Projectivization.ind with | h w hw =>
        intro p
        rw [mem_orthogonalLine_embedPt_iff w hw p]
        exact line_eq_zero_locus_of_two_pts hw hne
          ((mem_orthogonalLine_embedPt_iff w hw p₁).mp hp₁.2)
          ((mem_orthogonalLine_embedPt_iff w hw p₂).mp hp₂.2) p
      have hord : line[ℝ, p₁, p₂] ∈ ordinaryLines s := by
        rw [mem_ordinaryLines_iff]
        refine ⟨⟨p₁, hp₁.1, p₂, hp₂.1, hne, rfl⟩, ?_⟩
        have heq : s.filter (fun p => p ∈ line[ℝ, p₁, p₂]) =
            s.filter (fun p => q ∈ Projectivization.orthogonalLine (embedPt p)) := by
          ext p
          simp only [Finset.mem_filter, hiff p]
        rw [heq, hmul]
      exact ⟨p₁, hp₁.1, p₂, hp₂.1, hne, hiff, hord⟩
    let φ : ℙ ℝ (Fin 3 → ℝ) → AffineSubspace ℝ ℝ² := fun q =>
      if hq : q ∈ V₂ then
        let p₁ := (hpair q hq).choose
        let p₂ := (hpair q hq).choose_spec.2.choose
        line[ℝ, p₁, p₂]
      else ⊥
    have hφ_maps : ∀ q ∈ hV₂_fin.toFinset, φ q ∈ ordinaryLines s := by
      intro q hq
      have hq' : q ∈ V₂ := hV₂_fin.mem_toFinset.mp hq
      dsimp only [φ]
      split_ifs
      exact (hpair q hq').choose_spec.2.choose_spec.2.2.2
    have hφ_inj : ∀ q₁ ∈ hV₂_fin.toFinset, ∀ q₂ ∈ hV₂_fin.toFinset, φ q₁ = φ q₂ → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' : q₁ ∈ V₂ := hV₂_fin.mem_toFinset.mp hq₁
      have hq₂' : q₂ ∈ V₂ := hV₂_fin.mem_toFinset.mp hq₂
      dsimp only [φ] at heq
      split_ifs at heq
      set p₁ := (hpair q₁ hq₁').choose
      set p₂ := (hpair q₁ hq₁').choose_spec.2.choose
      have hne₁ : p₁ ≠ p₂ := (hpair q₁ hq₁').choose_spec.2.choose_spec.2.1
      have hiff₁ := (hpair q₁ hq₁').choose_spec.2.choose_spec.2.2.1
      have hiff₂ := (hpair q₂ hq₂').choose_spec.2.choose_spec.2.2.1
      have hq₁p₁ : q₁ ∈ Projectivization.orthogonalLine (embedPt p₁) :=
        (hiff₁ p₁).mpr (left_mem_affineSpan_pair ℝ p₁ p₂)
      have hq₁p₂ : q₁ ∈ Projectivization.orthogonalLine (embedPt p₂) :=
        (hiff₁ p₂).mpr (right_mem_affineSpan_pair ℝ p₁ p₂)
      have hq₂p₁ : q₂ ∈ Projectivization.orthogonalLine (embedPt p₁) :=
        (hiff₂ p₁).mpr (heq ▸ left_mem_affineSpan_pair ℝ p₁ p₂)
      have hq₂p₂ : q₂ ∈ Projectivization.orthogonalLine (embedPt p₂) :=
        (hiff₂ p₂).mpr (heq ▸ right_mem_affineSpan_pair ℝ p₁ p₂)
      have huniq := Projectivization.existsUnique_mem_orthogonalLine_inter
        (fun h => hne₁ (embedPt_injective h))
      exact huniq.unique ⟨hq₁p₁, hq₁p₂⟩ ⟨hq₂p₁, hq₂p₂⟩
    have hV₂_eq : V₂.ncard = hV₂_fin.toFinset.card := by
      rw [← Set.ncard_coe_finset, hV₂_fin.coe_toFinset]
    rw [hV₂_eq]
    exact Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  exact hcs.trans (Nat.mul_le_mul_left 13 hcard_le)

private lemma exists_noncollinear_card {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Finset ℝ², s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) := by
  classical
  let pt : ℕ → ℝ² := fun k =>
    if k = 0 then !₂[(0 : ℝ), 1] else !₂[(k : ℝ), 0]
  have hpt_inj : Function.Injective pt := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · omega
    · simp only [pt, ha, hb, ↓reduceIte] at hab
      have h1 := congrArg (fun p : ℝ² => p 1) hab
      norm_num at h1
    · simp only [pt, ha, hb, ↓reduceIte] at hab
      have h1 := congrArg (fun p : ℝ² => p 1) hab
      norm_num at h1
    · simp only [pt, ha, hb, ↓reduceIte] at hab
      have h0 := congrArg (fun p : ℝ² => p 0) hab
      simpa using h0
  let s : Finset ℝ² := (Finset.range n).image pt
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  · intro hcol
    have h0 : !₂[(0 : ℝ), 1] ∈ (s : Set ℝ²) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by omega), by simp [pt]⟩
    have h1 : !₂[(1 : ℝ), 0] ∈ (s : Set ℝ²) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨1, Finset.mem_range.mpr (by omega), by simp [pt]⟩
    have h2 : !₂[(2 : ℝ), 0] ∈ (s : Set ℝ²) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨2, Finset.mem_range.mpr (by omega), by simp [pt]⟩
    rw [collinear_iff_of_mem h1] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨t₀, ht₀⟩ := hv _ h0
    obtain ⟨t₂, ht₂⟩ := hv _ h2
    have h0x := congrArg (fun p : ℝ² => p 0) ht₀
    have h0y := congrArg (fun p : ℝ² => p 1) ht₀
    have h2x := congrArg (fun p : ℝ² => p 0) ht₂
    have h2y := congrArg (fun p : ℝ² => p 1) ht₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0x h0y h2x h2y
    nlinarith

-- ============================================================================
-- Target theorem (verbatim signature from FormalConjectures/ErdosProblems/210.lean)
-- ============================================================================

/-- Csima and Sawyer [CsSa93] proved $f(n)\geq6n/13$ when $n\geq8$. -/
theorem erdos_210.variants.csima_sawyer : ∀ n : ℕ, 8 ≤ n → 6 * n ≤ 13 * f n := by
  intro n hn
  let M : Set ℕ := {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}
  obtain ⟨s₀, hs₀_card, hs₀_nc⟩ := exists_noncollinear_card (by omega : 3 ≤ n)
  have hM_ne : M.Nonempty := ⟨(ordinaryLines s₀).card, s₀, hs₀_card, hs₀_nc, rfl⟩
  have hmem : f n ∈ M := Nat.sInf_mem hM_ne
  obtain ⟨s, hs_card, hs_nc, hs_eq⟩ := hmem
  rw [← hs_eq, ← hs_card]
  exact six_mul_card_le_thirteen_mul_ordinaryLines s (by omega) hs_nc

#print axioms erdos_210.variants.csima_sawyer

end Erdos210
