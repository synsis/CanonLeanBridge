module

public import PaperLib.Combinatorics.PointPlaneIncidence.RestrictedRudnev
public import PaperLib.Combinatorics.PlanarDistance.IsoscelesIncidence
public import PaperLib.Combinatorics.PlanarDistance.KinematicAnnulus
public import PaperLib.Combinatorics.PlanarDistance.IsotropicBalanceFourier

import Mathlib.Tactic

/-!
# Restricted Rudnev Bound on Good Bisector Quadruples (`ℒ₂`)

This module proves the forbidden-annulus counting bound (`card_badQuad_le`) and combines it with
`Projectivization.rudnev_point_plane_incidence_restricted` and
`PlanarDistance.annulus_of_biclique_kinPoint` to establish
`PlanarDistance.sum_goodBisectorQuads_L2_le`:
for any finite field `F` with `(2 : F) ≠ 0`, `|A'| ^ (3 / 2) ≤ p ^ 2`, and `k ^ 2 ≥ 8 * |A'|`,
`∑_{ℓ ∉ richBisectorLines A' k K} goodBisectorQuads A' ℓ ≪`
`|A'|^(3/2) √(T(A') + |A'|^2) + k |A'|^2 + (|F| + 1) K |A'|`.

## Main declarations

- `PlanarDistance.eq_of_perpendicularBisector_eq_of_fst_eq`
- `PlanarDistance.card_isotropic_circle_le`
- `PlanarDistance.le_of_le_add_mul_rpow_quarter`
- `PlanarDistance.ringChar_eq_card_of_prime`
- `PlanarDistance.BadQuad`
- `PlanarDistance.card_badQuad_le`
- `PlanarDistance.sum_goodBisectorQuads_L2_le`
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence
open scoped LinearAlgebra.Projectivization

universe u

section Helpers

variable {F : Type*} [Field F] [DecidableEq F]

/-- If `a, b` have nonzero quadratic distance and `perpendicularBisector a b =
perpendicularBisector a b'`, then `b = b'`. -/
lemma eq_of_perpendicularBisector_eq_of_fst_eq (h2 : (2 : F) ≠ 0) {a b b' : F × F}
    (hab : planarNormSq (a - b) ≠ 0)
    (hbis : perpendicularBisector a b = perpendicularBisector a b') : b = b' := by
  have hiff := (perpendicularBisector_eq_iff h2 a b a b').mp hbis
  rcases hiff with ⟨h1, h2', hsum⟩ | ⟨h1, h2', hslope, hnorm⟩
  · refine Prod.ext ?_ (h1.trans h2'.symm)
    linear_combination hsum
  · have hdy : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr h1
    have hdy' : b'.2 - a.2 ≠ 0 := sub_ne_zero.mpr h2'
    rw [planarNormSq_def] at hab
    simp only [Prod.fst_sub, Prod.snd_sub] at hab
    rw [planarNormSq_def, planarNormSq_def, planarNormSq_def] at hnorm
    have hdiff : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * (b'.2 - a.2) *
        ((b.2 - a.2) - (b'.2 - a.2)) = 0 := by
      linear_combination (b.2 - a.2) * hnorm -
        (2 * a.1 * (b.2 - a.2) + (b.1 - a.1) * (b'.2 - a.2) +
          (b'.1 - a.1) * (b.2 - a.2)) * hslope
    have hsub2 : b.2 - a.2 = b'.2 - a.2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hab hdy'))
    have h2eq : b.2 = b'.2 := by linear_combination hsub2
    have h1mul : (b.1 - b'.1) * (b.2 - a.2) = 0 := by
      linear_combination hslope + (b.1 - a.1) * hsub2
    have h1eq : b.1 = b'.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1mul).resolve_right hdy)
    exact Prod.ext h1eq h2eq

/-- Every isotropic circle `{x : F × F | planarNormSq (x - g) = 0}` has at most `2 * |F|` points. -/
lemma card_isotropic_circle_le [Fintype F] (g : F × F) :
    (Finset.univ.filter fun x : F × F ↦ planarNormSq (x - g) = 0).card ≤ 2 * Fintype.card F := by
  by_cases hsq : ∃ ι : F, ι ^ 2 = -1
  · obtain ⟨ι, hι⟩ := hsq
    have hsub : (Finset.univ.filter fun x : F × F ↦ planarNormSq (x - g) = 0) ⊆
        lineFinset (isoLine1 ι (isoU ι g)) ∪ lineFinset (isoLine2 ι (isoV ι g)) := by
      intro x hx
      have h0 := (mem_filter.mp hx).2
      rw [planarNormSq_sub_eq_zero_iff_iso hι] at h0
      rcases h0 with hu | hv
      · exact mem_union_left _ (mem_lineFinset_iff.mpr ((mem_isoLine1_iff hι _ x).mpr hu))
      · exact mem_union_right _ (mem_lineFinset_iff.mpr ((mem_isoLine2_iff hι _ x).mpr hv))
    calc (Finset.univ.filter fun x : F × F ↦ planarNormSq (x - g) = 0).card
        ≤ (lineFinset (isoLine1 ι (isoU ι g)) ∪ lineFinset (isoLine2 ι (isoV ι g))).card :=
          card_le_card hsub
      _ ≤ (lineFinset (isoLine1 ι (isoU ι g))).card +
            (lineFinset (isoLine2 ι (isoV ι g))).card := card_union_le _ _
      _ = Fintype.card F + Fintype.card F := by rw [card_lineFinset, card_lineFinset]
      _ = 2 * Fintype.card F := by ring
  · have hsub : (Finset.univ.filter fun x : F × F ↦ planarNormSq (x - g) = 0) ⊆ {g} := by
      intro x hx
      rw [mem_singleton]
      have h0 := (mem_filter.mp hx).2
      rw [planarNormSq_def] at h0
      by_contra hne
      by_cases h1 : (x - g).1 = 0
      · have h2' : (x - g).2 = 0 := sq_eq_zero_iff.mp (by simpa [h1] using h0)
        exact hne (sub_eq_zero.mp (Prod.ext h1 h2'))
      · apply hsq
        refine ⟨(x - g).2 / (x - g).1, ?_⟩
        field_simp [h1]
        linear_combination h0
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    calc (Finset.univ.filter fun x : F × F ↦ planarNormSq (x - g) = 0).card
        ≤ ({g} : Finset (F × F)).card := card_le_card hsub
      _ = 1 := card_singleton g
      _ ≤ 2 * Fintype.card F := by omega

omit [DecidableEq F] in
/-- Solving `T ≤ B + D * (T + M) ^ (1 / 4)` yields `T ≤ 2 * B + M + 4 * D ^ (4 / 3)`. -/
lemma le_of_le_add_mul_rpow_quarter {T B D M : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (h : T ≤ B + D * (T + M) ^ (1 / 4 : ℝ)) :
    T ≤ 2 * B + M + 4 * D ^ (4 / 3 : ℝ) := by
  by_cases hcase : D * (T + M) ^ (1 / 4 : ℝ) ≤ (T + M) / 2
  · have h4D : 0 ≤ 4 * D ^ (4 / 3 : ℝ) := by positivity
    linarith
  · push Not at hcase
    have hTM : 0 < T + M := by
      by_contra hle; push Not at hle
      have h0 : T + M = 0 := le_antisymm hle (by linarith)
      rw [h0, Real.zero_rpow (by norm_num), mul_zero] at hcase
      linarith
    have hpow4 : ((T + M) / 2) ^ 4 < (D * (T + M) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_lt_pow_left₀ hcase (by linarith) (by norm_num)
    have hrhs4 : (D * (T + M) ^ (1 / 4 : ℝ)) ^ 4 = D ^ 4 * (T + M) := by
      rw [mul_pow, ← Real.rpow_natCast ((T + M) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul hTM.le]
      norm_num
    rw [hrhs4] at hpow4
    have hcube : (T + M) ^ 3 < 16 * D ^ 4 := by
      have : (T + M) * (T + M) ^ 3 < (T + M) * (16 * D ^ 4) := by linarith
      exact lt_of_mul_lt_mul_left this hTM.le
    have hTM_le : T + M ≤ 4 * D ^ (4 / 3 : ℝ) := by
      have h1 : (T + M) ^ 3 ≤ (4 * D ^ (4 / 3 : ℝ)) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (D ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hD]
        norm_num
        nlinarith [pow_nonneg hD 4]
      have hnn : 0 ≤ 4 * D ^ (4 / 3 : ℝ) := by positivity
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hnn h1
    linarith

/-- For a prime `p = Fintype.card F`, `ringChar F = p`. -/
lemma ringChar_eq_card_of_prime {K : Type*} [Field K] [Fintype K]
    (hp : Nat.Prime (Fintype.card K)) : ringChar K = Fintype.card K := by
  have hdvd : ringChar K ∣ Fintype.card K := by
    have _ : CharP K (ringChar K) := ringChar.charP K
    obtain ⟨m, _, hcard'⟩ := FiniteField.card K (ringChar K)
    rw [hcard']
    exact dvd_pow_self _ m.ne_zero
  have hne1 : ringChar K ≠ 1 := CharP.ringChar_ne_one
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

end Helpers

/-! ### 1. Restricted Rudnev bound on `∑_{ℓ ∈ ℒ₂} goodBisectorQuads A' ℓ` -/

section GoodQuadsBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Forbidden annulus quadruples for `ℒ₂`: parallel rich lines (`v ∉ V₁`), or concentric circle
through `(a, b)` or `(c, d)` centered at `g ∉ C₁` with the opposite endpoints either in `A'_g` or
on the isotropic cone `C(g, 0)`. -/
@[expose] def BadQuad (A' : Finset (F × F)) (k K : ℕ) (a b c d : F × F) : Prop :=
  (∃ v : Direction F, v ∉ heavyDirs A' k K ∧
    ∃ γ₁ γ₂ : AffineLine F,
      Sum.inl γ₁ ∈ richLinesAt A' k v ∧ Sum.inl γ₂ ∈ richLinesAt A' k v ∧
      (perpendicularBisector a b).direction = v.perp ∧
      γ₁.mem a ∧ γ₁.mem b ∧ γ₂.mem c ∧ γ₂.mem d) ∨
  (∃ g : F × F, g ∉ heavyCenters A' k K ∧
    ∃ r₁ : F, Sum.inr (g, r₁) ∈ richCirclesAt A' k g ∧
      (perpendicularBisector a b).mem g ∧
      planarNormSq (a - g) = r₁ ∧ planarNormSq (b - g) = r₁ ∧
      (c ∈ richCenterPts A' k g ∨ planarNormSq (c - g) = 0)) ∨
  (∃ g : F × F, g ∉ heavyCenters A' k K ∧
    ∃ r₂ : F, Sum.inr (g, r₂) ∈ richCirclesAt A' k g ∧
      (perpendicularBisector a b).mem g ∧
      planarNormSq (c - g) = r₂ ∧ planarNormSq (d - g) = r₂ ∧
      (a ∈ richCenterPts A' k g ∨ planarNormSq (a - g) = 0))

open scoped Classical in
/-- Count of forbidden quadruples `BadQuad A' k K` with non-isotropic equal bisectors is at most
`14 * (|F| + 1) * K * |A'|`. -/
theorem card_badQuad_le (h2 : (2 : F) ≠ 0) (A' : Finset (F × F)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 8 * A'.card ≤ k ^ 2) (K : ℕ) :
    ((((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter fun q ↦
      planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧ planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
      perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2 ∧
      BadQuad A' k K q.1.1 q.1.2 q.2.1 q.2.2).card) ≤
      14 * (Fintype.card F + 1) * K * A'.card := by
  have hsumΓ := (richCurves_properties h2 A' hk1 hk).2.2
  let Base := ((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter fun q ↦
    planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧ planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
    perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2
  -- Helper: `(a, c, ℓ)` determines `(b, d)` uniquely inside `Base`.
  have hdet_acℓ : ∀ {q₁ q₂ : ((F × F) × (F × F)) × ((F × F) × (F × F))},
      q₁ ∈ Base → q₂ ∈ Base →
      q₁.1.1 = q₂.1.1 → q₁.2.1 = q₂.2.1 →
      perpendicularBisector q₁.1.1 q₁.1.2 = perpendicularBisector q₂.1.1 q₂.1.2 →
      q₁ = q₂ := by
    intro q₁ q₂ h1 h2' ha hc hℓ
    obtain ⟨hab1, hcd1, hbis1⟩ := (mem_filter.mp h1).2
    have hb : q₁.1.2 = q₂.1.2 :=
      eq_of_perpendicularBisector_eq_of_fst_eq h2 hab1 (by rw [hℓ, ha])
    have hbis2 := (mem_filter.mp h2').2.2.2
    have hd : q₁.2.2 = q₂.2.2 :=
      eq_of_perpendicularBisector_eq_of_fst_eq h2 hcd1 (by rw [← hbis1, hℓ, hbis2, hc])
    exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
  -- Helper: `(a, b, c)` determines `d` uniquely inside `Base`.
  have hdet_abc : ∀ {q₁ q₂ : ((F × F) × (F × F)) × ((F × F) × (F × F))},
      q₁ ∈ Base → q₂ ∈ Base →
      q₁.1.1 = q₂.1.1 → q₁.1.2 = q₂.1.2 → q₁.2.1 = q₂.2.1 → q₁ = q₂ := by
    intro q₁ q₂ h1 h2' ha hb hc
    exact hdet_acℓ h1 h2' ha hc (by rw [ha, hb])
  -- Split into 5 subsets corresponding to the 5 cases of `BadQuad`.
  let S1 := Base.filter fun q ↦
    ∃ v : Direction F, v ∉ heavyDirs A' k K ∧
      ∃ γ₁ : AffineLine F, Sum.inl γ₁ ∈ richLinesAt A' k v ∧
        (perpendicularBisector q.1.1 q.1.2).direction = v.perp ∧
        γ₁.mem q.1.1 ∧ q.2.1 ∈ richDirPts A' k v
  let S2a := Base.filter fun q ↦
    ∃ g : F × F, g ∉ heavyCenters A' k K ∧
      ∃ r₁ : F, Sum.inr (g, r₁) ∈ richCirclesAt A' k g ∧
        (perpendicularBisector q.1.1 q.1.2).mem g ∧
        planarNormSq (q.1.1 - g) = r₁ ∧ q.2.1 ∈ richCenterPts A' k g
  let S2b := Base.filter fun q ↦
    ∃ g : F × F, g ∉ heavyCenters A' k K ∧
      ∃ r₁ : F, Sum.inr (g, r₁) ∈ richCirclesAt A' k g ∧
        planarNormSq (q.1.1 - g) = r₁ ∧ q.1.2 ∈ richCenterPts A' k g ∧
        planarNormSq (q.2.1 - g) = 0
  let S3a := Base.filter fun q ↦
    ∃ g : F × F, g ∉ heavyCenters A' k K ∧
      ∃ r₂ : F, Sum.inr (g, r₂) ∈ richCirclesAt A' k g ∧
        (perpendicularBisector q.1.1 q.1.2).mem g ∧
        planarNormSq (q.2.1 - g) = r₂ ∧ q.1.1 ∈ richCenterPts A' k g
  let S3b := Base.filter fun q ↦
    ∃ g : F × F, g ∉ heavyCenters A' k K ∧
      ∃ r₂ : F, Sum.inr (g, r₂) ∈ richCirclesAt A' k g ∧
        planarNormSq (q.2.1 - g) = r₂ ∧ q.2.2 ∈ richCenterPts A' k g ∧
        planarNormSq (q.1.1 - g) = 0
  have hcov : Base.filter (fun q ↦ BadQuad A' k K q.1.1 q.1.2 q.2.1 q.2.2) ⊆
      S1 ∪ S2a ∪ S2b ∪ S3a ∪ S3b := by
    intro q hq
    obtain ⟨hqB, hbad⟩ := mem_filter.mp hq
    have hqA := (mem_filter.mp hqB).1
    obtain ⟨⟨haA, hbA⟩, hcA, hdA⟩ := by simpa only [mem_product] using hqA
    rcases hbad with ⟨v, hv, γ₁, γ₂, hγ₁, hγ₂, hdir, ha1, -, hc2, -⟩ |
      ⟨g, hg, r₁, hr₁, hmg, ha1, hb1, hc_or⟩ | ⟨g, hg, r₂, hr₂, hmg, hc2, hd2, ha_or⟩
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨hqB, v, hv, γ₁, hγ₁, hdir, ha1,
          mem_biUnion.mpr ⟨Sum.inl γ₂, hγ₂, mem_filter.mpr ⟨hcA, hc2⟩⟩⟩))))
    · rcases hc_or with hc_in | hc0
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨hqB, g, hg, r₁, hr₁, hmg, ha1, hc_in⟩))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hqB, g, hg, r₁, hr₁, ha1,
            mem_biUnion.mpr ⟨Sum.inr (g, r₁), hr₁, mem_filter.mpr ⟨hbA, hb1⟩⟩, hc0⟩)))
    · rcases ha_or with ha_in | ha0
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hqB, g, hg, r₂, hr₂, hmg, hc2, ha_in⟩))
      · exact mem_union_right _
          (mem_filter.mpr ⟨hqB, g, hg, r₂, hr₂, hc2,
            mem_biUnion.mpr ⟨Sum.inr (g, r₂), hr₂, mem_filter.mpr ⟨hdA, hd2⟩⟩, ha0⟩)
  -- Bound each of `S1, S2a, S2b, S3a, S3b` by fibering over `γ ∈ richCurves A' k`.
  have hS1 : S1.card ≤ 2 * Fintype.card F * K * A'.card := by
    let fiber1 : Curve F → Finset ((F × F) × AffineLine F)
      | .inl γ₁ =>
          (richDirPts A' k γ₁.direction) ×ˢ
            (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.direction = γ₁.direction.perp)
      | .inr _ => ∅
    let target' := ((richCurves A' k).filter fun γ ↦
      match γ with | .inl γ₁ => γ₁.direction ∉ heavyDirs A' k K | .inr _ => False).sigma fun γ ↦
      (curvePts A' γ).sigma fun _a ↦ fiber1 γ
    have hw : ∀ q ∈ S1, ∃ γ₁ : AffineLine F,
        Sum.inl γ₁ ∈ richCurves A' k ∧ γ₁.direction ∉ heavyDirs A' k K ∧
        (perpendicularBisector q.1.1 q.1.2).direction = γ₁.direction.perp ∧
        γ₁.mem q.1.1 ∧ q.2.1 ∈ richDirPts A' k γ₁.direction := by
      intro q hq
      obtain ⟨-, v, hv, γ₁, hγ₁, hdir, ha1, hcv⟩ := mem_filter.mp hq
      obtain ⟨hγ₁_mem, ℓ', hEq, hℓ'dir⟩ := mem_filter.mp hγ₁
      injection hEq with hℓeq; subst hℓeq; subst hℓ'dir
      exact ⟨γ₁, hγ₁_mem, hv, hdir, ha1, hcv⟩
    let f : ((F × F) × (F × F)) × ((F × F) × (F × F)) →
        Σ γ : Curve F, Σ _a : F × F, (F × F) × AffineLine F := fun q ↦
      if h : q ∈ S1 then
        ⟨.inl (hw q h).choose, q.1.1, (q.2.1, perpendicularBisector q.1.1 q.1.2)⟩
      else ⟨.inl (.vertical 0), (0, 0), ((0, 0), .vertical 0)⟩
    have hle_t : S1.card ≤ target'.card := by
      refine card_le_card_of_injOn f (fun q hq ↦ ?_) (fun q₁ h1 q₂ h2' heq ↦ ?_)
      · have hq' : q ∈ S1 := mem_coe.mp hq
        simp only [f, hq', ↓reduceDIte, target', mem_coe, mem_sigma, mem_filter, mem_product,
          fiber1, mem_univ, true_and]
        have hspec := (hw q hq').choose_spec
        have haA : q.1.1 ∈ A' := (mem_product.mp (mem_product.mp (mem_filter.mp
          (mem_filter.mp hq').1).1).1).1
        exact ⟨⟨hspec.1, hspec.2.1⟩, mem_filter.mpr ⟨haA, hspec.2.2.2.1⟩,
          hspec.2.2.2.2, hspec.2.2.1⟩
      · have h1' : q₁ ∈ S1 := mem_coe.mp h1
        have h2'' : q₂ ∈ S1 := mem_coe.mp h2'
        simp only [f, h1', h2'', ↓reduceDIte, Sigma.mk.inj_iff] at heq
        have heq2' := eq_of_heq heq.2
        simp only [Sigma.mk.inj_iff] at heq2'
        have hp := eq_of_heq heq2'.2
        simp only [Prod.mk.injEq] at hp
        exact hdet_acℓ (mem_filter.mp h1').1 (mem_filter.mp h2'').1 heq2'.1 hp.1 hp.2
    refine hle_t.trans ?_
    simp only [target', card_sigma]
    calc ∑ γ ∈ (richCurves A' k).filter _,
            ∑ _a ∈ curvePts A' γ, _
        ≤ ∑ γ ∈ (richCurves A' k).filter _,
            (curvePts A' γ).card * (K * Fintype.card F) := by
          refine sum_le_sum fun γ hγ ↦ ?_
          cases γ with
          | inr _ => simp at hγ
          | inl γ₁ =>
            have hnot : γ₁.direction ∉ heavyDirs A' k K := (mem_filter.mp hγ).2
            have hK : (richDirPts A' k γ₁.direction).card ≤ K := by
              by_contra hgt; push Not at hgt
              exact hnot (mem_filter.mpr ⟨mem_univ _, hgt⟩)
            simp only [fiber1, card_product, card_lines_with_direction, sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
      _ = (∑ γ ∈ (richCurves A' k).filter _, (curvePts A' γ).card) * (K * Fintype.card F) :=
          (sum_mul _ _ _).symm
      _ ≤ (∑ γ ∈ richCurves A' k, (curvePts A' γ).card) * (K * Fintype.card F) :=
          Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset _ _))
      _ ≤ (2 * A'.card) * (K * Fintype.card F) := Nat.mul_le_mul_right _ hsumΓ
      _ = 2 * Fintype.card F * K * A'.card := by ring
  have hS2a : S2a.card ≤ 2 * (Fintype.card F + 1) * K * A'.card := by
    let fiber2a : Curve F → Finset ((F × F) × AffineLine F)
      | .inl _ => ∅
      | .inr (g, _) =>
          (richCenterPts A' k g) ×ˢ (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem g)
    let target := ((richCurves A' k).filter fun γ ↦
      match γ with | .inl _ => False | .inr (g, _) => g ∉ heavyCenters A' k K).sigma fun γ ↦
      (curvePts A' γ).sigma fun _a ↦ fiber2a γ
    have hw : ∀ q ∈ S2a, ∃ gr : (F × F) × F,
        Sum.inr gr ∈ richCurves A' k ∧ gr.1 ∉ heavyCenters A' k K ∧
        (perpendicularBisector q.1.1 q.1.2).mem gr.1 ∧
        planarNormSq (q.1.1 - gr.1) = gr.2 ∧ q.2.1 ∈ richCenterPts A' k gr.1 := by
      intro q hq
      obtain ⟨-, g, hg, r₁, hr₁, hmg, ha1, hc_in⟩ := mem_filter.mp hq
      exact ⟨(g, r₁), (mem_filter.mp hr₁).1, hg, hmg, ha1, hc_in⟩
    let f : ((F × F) × (F × F)) × ((F × F) × (F × F)) →
        Σ γ : Curve F, Σ _a : F × F, (F × F) × AffineLine F := fun q ↦
      if h : q ∈ S2a then
        ⟨.inr (hw q h).choose, q.1.1, (q.2.1, perpendicularBisector q.1.1 q.1.2)⟩
      else ⟨.inl (.vertical 0), (0, 0), ((0, 0), .vertical 0)⟩
    have hle_t : S2a.card ≤ target.card := by
      refine card_le_card_of_injOn f (fun q hq ↦ ?_) (fun q₁ h1 q₂ h2' heq ↦ ?_)
      · have hq' : q ∈ S2a := mem_coe.mp hq
        simp only [f, hq', ↓reduceDIte, target, mem_coe, mem_sigma, mem_filter, mem_product,
          fiber2a, mem_univ, true_and]
        have hspec := (hw q hq').choose_spec
        have haA : q.1.1 ∈ A' := (mem_product.mp (mem_product.mp (mem_filter.mp
          (mem_filter.mp hq').1).1).1).1
        exact ⟨⟨hspec.1, hspec.2.1⟩, mem_filter.mpr ⟨haA, hspec.2.2.2.1⟩,
          hspec.2.2.2.2, hspec.2.2.1⟩
      · have h1' : q₁ ∈ S2a := mem_coe.mp h1
        have h2'' : q₂ ∈ S2a := mem_coe.mp h2'
        simp only [f, h1', h2'', ↓reduceDIte, Sigma.mk.inj_iff] at heq
        have heq2' := eq_of_heq heq.2
        simp only [Sigma.mk.inj_iff] at heq2'
        have hp := eq_of_heq heq2'.2
        simp only [Prod.mk.injEq] at hp
        exact hdet_acℓ (mem_filter.mp h1').1 (mem_filter.mp h2'').1 heq2'.1 hp.1 hp.2
    refine hle_t.trans ?_
    simp only [target, card_sigma]
    calc ∑ γ ∈ (richCurves A' k).filter _, ∑ _a ∈ curvePts A' γ, _
        ≤ ∑ γ ∈ (richCurves A' k).filter _,
            (curvePts A' γ).card * (K * (Fintype.card F + 1)) := by
          refine sum_le_sum fun γ hγ ↦ ?_
          cases γ with
          | inl _ => simp at hγ
          | inr gr =>
            have hnot : gr.1 ∉ heavyCenters A' k K := (mem_filter.mp hγ).2
            have hK : (richCenterPts A' k gr.1).card ≤ K := by
              by_contra hgt; push Not at hgt
              exact hnot (mem_filter.mpr ⟨mem_univ _, hgt⟩)
            simp only [fiber2a, card_product, card_lines_through, sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
      _ = (∑ γ ∈ (richCurves A' k).filter _, (curvePts A' γ).card) * (K * (Fintype.card F + 1)) :=
          (sum_mul _ _ _).symm
      _ ≤ (∑ γ ∈ richCurves A' k, (curvePts A' γ).card) * (K * (Fintype.card F + 1)) :=
          Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset _ _))
      _ ≤ (2 * A'.card) * (K * (Fintype.card F + 1)) := Nat.mul_le_mul_right _ hsumΓ
      _ = 2 * (Fintype.card F + 1) * K * A'.card := by ring
  have hS3a : S3a.card ≤ 2 * (Fintype.card F + 1) * K * A'.card := by
    refine (card_le_card_of_injOn (fun q ↦ (q.2, q.1)) (t := S2a) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)).trans hS2a
    obtain ⟨hqB, g, hg, r₂, hr₂, hmg, hc2, ha_in⟩ := mem_filter.mp hq
    obtain ⟨hqprod, hab, hcd, hbis⟩ := mem_filter.mp hqB
    obtain ⟨h1, h2'⟩ := mem_product.mp hqprod
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2', h1⟩, hcd, hab, hbis.symm⟩,
      g, hg, r₂, hr₂, hbis ▸ hmg, hc2, ha_in⟩
  have hS2b : S2b.card ≤ 4 * Fintype.card F * K * A'.card := by
    let fiber2b : Curve F → Finset ((F × F) × (F × F))
      | .inl _ => ∅
      | .inr (g, _) =>
          (richCenterPts A' k g) ×ˢ (Finset.univ.filter fun x : F × F ↦ planarNormSq (x - g) = 0)
    let target := ((richCurves A' k).filter fun γ ↦
      match γ with | .inl _ => False | .inr (g, _) => g ∉ heavyCenters A' k K).sigma fun γ ↦
      (curvePts A' γ).sigma fun _a ↦ fiber2b γ
    have hw : ∀ q ∈ S2b, ∃ gr : (F × F) × F,
        Sum.inr gr ∈ richCurves A' k ∧ gr.1 ∉ heavyCenters A' k K ∧
        planarNormSq (q.1.1 - gr.1) = gr.2 ∧ q.1.2 ∈ richCenterPts A' k gr.1 ∧
        planarNormSq (q.2.1 - gr.1) = 0 := by
      intro q hq
      obtain ⟨-, g, hg, r₁, hr₁, ha1, hb_in, hc0⟩ := mem_filter.mp hq
      exact ⟨(g, r₁), (mem_filter.mp hr₁).1, hg, ha1, hb_in, hc0⟩
    let f : ((F × F) × (F × F)) × ((F × F) × (F × F)) →
        Σ γ : Curve F, Σ _a : F × F, (F × F) × (F × F) := fun q ↦
      if h : q ∈ S2b then ⟨.inr (hw q h).choose, q.1.1, (q.1.2, q.2.1)⟩
      else ⟨.inl (.vertical 0), (0, 0), ((0, 0), (0, 0))⟩
    have hle_t : S2b.card ≤ target.card := by
      refine card_le_card_of_injOn f (fun q hq ↦ ?_) (fun q₁ h1 q₂ h2' heq ↦ ?_)
      · have hq' : q ∈ S2b := mem_coe.mp hq
        simp only [f, hq', ↓reduceDIte, target, mem_coe, mem_sigma, mem_filter, mem_product,
          fiber2b, mem_univ, true_and]
        have hspec := (hw q hq').choose_spec
        have haA : q.1.1 ∈ A' := (mem_product.mp (mem_product.mp (mem_filter.mp
          (mem_filter.mp hq').1).1).1).1
        exact ⟨⟨hspec.1, hspec.2.1⟩, mem_filter.mpr ⟨haA, hspec.2.2.1⟩,
          hspec.2.2.2.1, hspec.2.2.2.2⟩
      · have h1' : q₁ ∈ S2b := mem_coe.mp h1
        have h2'' : q₂ ∈ S2b := mem_coe.mp h2'
        simp only [f, h1', h2'', ↓reduceDIte, Sigma.mk.inj_iff] at heq
        have heq2' := eq_of_heq heq.2
        simp only [Sigma.mk.inj_iff] at heq2'
        have hp := eq_of_heq heq2'.2
        simp only [Prod.mk.injEq] at hp
        exact hdet_abc (mem_filter.mp h1').1 (mem_filter.mp h2'').1 heq2'.1 hp.1 hp.2
    refine hle_t.trans ?_
    simp only [target, card_sigma]
    calc ∑ γ ∈ (richCurves A' k).filter _, ∑ _a ∈ curvePts A' γ, _
        ≤ ∑ γ ∈ (richCurves A' k).filter _,
            (curvePts A' γ).card * (K * (2 * Fintype.card F)) := by
          refine sum_le_sum fun γ hγ ↦ ?_
          cases γ with
          | inl _ => simp at hγ
          | inr gr =>
            have hnot : gr.1 ∉ heavyCenters A' k K := (mem_filter.mp hγ).2
            have hK : (richCenterPts A' k gr.1).card ≤ K := by
              by_contra hgt; push Not at hgt
              exact hnot (mem_filter.mpr ⟨mem_univ _, hgt⟩)
            simp only [fiber2b, card_product, sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hK (card_isotropic_circle_le gr.1))
      _ = (∑ γ ∈ (richCurves A' k).filter _, (curvePts A' γ).card) * (K * (2 * Fintype.card F)) :=
          (sum_mul _ _ _).symm
      _ ≤ (∑ γ ∈ richCurves A' k, (curvePts A' γ).card) * (K * (2 * Fintype.card F)) :=
          Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset _ _))
      _ ≤ (2 * A'.card) * (K * (2 * Fintype.card F)) := Nat.mul_le_mul_right _ hsumΓ
      _ = 4 * Fintype.card F * K * A'.card := by ring
  have hS3b : S3b.card ≤ 4 * Fintype.card F * K * A'.card := by
    refine (card_le_card_of_injOn (fun q ↦ (q.2, q.1)) (t := S2b) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)).trans hS2b
    obtain ⟨hqB, g, hg, r₂, hr₂, hc2, hd_in, ha0⟩ := mem_filter.mp hq
    obtain ⟨hqprod, hab, hcd, hbis⟩ := mem_filter.mp hqB
    obtain ⟨h1, h2'⟩ := mem_product.mp hqprod
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2', h1⟩, hcd, hab, hbis.symm⟩,
      g, hg, r₂, hr₂, hc2, hd_in, ha0⟩
  have hfilt_eq : ((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter (fun q ↦
      planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧ planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
      perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2 ∧
      BadQuad A' k K q.1.1 q.1.2 q.2.1 q.2.2) =
      Base.filter (fun q ↦ BadQuad A' k K q.1.1 q.1.2 q.2.1 q.2.2) := by
    ext q; simp only [Base, mem_filter]; tauto
  rw [hfilt_eq]
  have u1 := card_le_card hcov
  have u2 := card_union_le (S1 ∪ S2a ∪ S2b ∪ S3a) S3b
  have u3 := card_union_le (S1 ∪ S2a ∪ S2b) S3a
  have u4 := card_union_le (S1 ∪ S2a) S2b
  have u5 := card_union_le S1 S2a
  nlinarith

/-- **Restricted Rudnev bound on `∑_{ℓ ∈ ℒ₂} goodBisectorQuads A' ℓ`** for any finite field `F`
with `(2 : F) ≠ 0`, `|A'| ^ (3 / 2) ≤ p ^ 2`, and `k ^ 2 ≥ 8 * |A'|`. -/
theorem sum_goodBisectorQuads_L2_le : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], (2 : F) ≠ 0 →
      ∀ (A' : Finset (F × F)) (k K : ℕ), 1 ≤ k → 8 * A'.card ≤ k ^ 2 →
      (ringChar F ≠ 0 → (A'.card : ℝ) * Real.sqrt A'.card ≤ (ringChar F : ℝ) ^ 2) →
      ((∑ ℓ ∈ Finset.univ \ richBisectorLines A' k K, goodBisectorQuads A' ℓ : ℕ) : ℝ) ≤
        C * ((A'.card : ℝ) * Real.sqrt A'.card *
            Real.sqrt (isoscelesTriples A' A' + (A'.card : ℝ) ^ 2) +
          (k : ℝ) * (A'.card : ℝ) ^ 2 +
          ((Fintype.card F : ℝ) + 1) * (K : ℝ) * (A'.card : ℝ)) := by
  obtain ⟨CR, hCR, hR⟩ := Projectivization.rudnev_point_plane_incidence_restricted.{u}
  refine ⟨max (3 * CR) 14 + 1, by linarith [le_max_right (3 * CR) 14], ?_⟩
  intro F _ _ _ h2 A' k K hk1 hk8 hchar
  classical
  set ℒ₂ := Finset.univ \ richBisectorLines A' k K
  set p := ringChar F with hp
  have : CharP F p := ringChar.charP F
  -- Total good quadruples on `ℒ₂` = `Q_all`.
  let Q_all := (((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter fun q ↦
    planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧ planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
    perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2 ∧
    perpendicularBisector q.1.1 q.1.2 ∈ ℒ₂ ∧
    planarNormSq (q.1.1 - q.2.1) ≠ 0 ∧ planarNormSq (q.1.1 - q.2.2) ≠ 0)
  have hsum_eq : ∑ ℓ ∈ ℒ₂, goodBisectorQuads A' ℓ = Q_all.card := by
    rw [card_eq_sum_card_fiberwise (f := fun q ↦ perpendicularBisector q.1.1 q.1.2) (t := ℒ₂)
      (fun q hq ↦ (mem_filter.mp hq).2.2.2.2.1)]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    unfold goodBisectorQuads Q_all
    congr 1; ext q; simp only [mem_filter]; constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨h1, h2, h3, h4.trans h5.symm, h4 ▸ ‹_›, h6, h7⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3, h4, -, h6, h7⟩, h5⟩; exact ⟨h1, h2, h3, h5, h4.symm.trans h5, h6, h7⟩
  -- Split `Q_all` into `BadQuad` (`≤ 14 (|F|+1) K |A'|`) and `¬ BadQuad`.
  let Q_bad := Q_all.filter fun q ↦ BadQuad A' k K q.1.1 q.1.2 q.2.1 q.2.2
  let Q_ok := Q_all.filter fun q ↦ ¬ BadQuad A' k K q.1.1 q.1.2 q.2.1 q.2.2
  have hsplit : Q_all.card = Q_bad.card + Q_ok.card :=
    (card_filter_add_card_filter_not _).symm
  have hbad_le : Q_bad.card ≤ 14 * (Fintype.card F + 1) * K * A'.card := by
    refine (card_le_card fun q hq ↦ ?_).trans (card_badQuad_le h2 A' hk1 hk8 K)
    obtain ⟨hqA, hbad⟩ := mem_filter.mp hq
    obtain ⟨hprod, h1, h2', h3, -, -, -⟩ := mem_filter.mp hqA
    exact mem_filter.mpr ⟨hprod, h1, h2', h3, hbad⟩
  -- Fiber `Q_ok` over `r = planarNormSq (q.1.1 - q.2.1) ∈ distValues A'`.
  have hok_fib : Q_ok.card ≤ ∑ r ∈ distValues A',
      ((planarDistPairs r A' A' ×ˢ planarDistPairs r A' A').filter fun x ↦
        planarNormSq (x.1.1 - x.2.1) ≠ 0 ∧ planarNormSq (x.1.2 - x.2.2) ≠ 0 ∧
        perpendicularBisector x.1.1 x.2.1 = perpendicularBisector x.1.2 x.2.2 ∧
        perpendicularBisector x.1.1 x.2.1 ∈ ℒ₂ ∧
        planarNormSq (x.1.1 - x.2.2) ≠ 0 ∧
        ¬ BadQuad A' k K x.1.1 x.2.1 x.1.2 x.2.2).card := by
    rw [card_eq_sum_card_fiberwise (f := fun q ↦ planarNormSq (q.1.1 - q.2.1)) (t := distValues A')
      fun q hq ↦ by
        obtain ⟨hqA, -⟩ := mem_filter.mp hq
        obtain ⟨hprod, -, -, -, -, hac, -⟩ := mem_filter.mp hqA
        obtain ⟨⟨ha, -⟩, hc, -⟩ := by simpa only [mem_product] using hprod
        exact mem_distValues ha hc hac]
    refine sum_le_sum fun r hr ↦ ?_
    refine card_le_card_of_injOn (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2))
    obtain ⟨hqok, hr'⟩ := mem_filter.mp hq
    obtain ⟨hqA, hnotbad⟩ := mem_filter.mp hqok
    obtain ⟨hprod, hab, hcd, hbis, hL2, -, had⟩ := mem_filter.mp hqA
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := by simpa only [mem_product] using hprod
    obtain ⟨hr1, hr2⟩ := reflection_of_perpendicularBisector_eq h2 hab hcd hbis
    have hlen := planarNormSq_eq_of_reflection hab hr1 hr2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hab, hcd, hbis, hL2, had, hnotbad⟩
    · rw [planarDistPairs_def]; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc⟩, hr'⟩
    · rw [planarDistPairs_def]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hb, hd⟩, ?_⟩
      rw [planarNormSq_sub_comm, hlen, planarNormSq_sub_comm]; exact hr'
  -- Bound each distance class `r ∈ distValues A'` via `rudnev_point_plane_incidence_restricted`.
  have hper_r : ∀ r ∈ distValues A',
      (((planarDistPairs r A' A' ×ˢ planarDistPairs r A' A').filter fun x ↦
        planarNormSq (x.1.1 - x.2.1) ≠ 0 ∧ planarNormSq (x.1.2 - x.2.2) ≠ 0 ∧
        perpendicularBisector x.1.1 x.2.1 = perpendicularBisector x.1.2 x.2.2 ∧
        perpendicularBisector x.1.1 x.2.1 ∈ ℒ₂ ∧
        planarNormSq (x.1.1 - x.2.2) ≠ 0 ∧
        ¬ BadQuad A' k K x.1.1 x.2.1 x.1.2 x.2.2).card : ℝ) ≤
      (3 * CR) * ((planarDistPairs r A' A').card * Real.sqrt (planarDistPairs r A' A').card +
        (k : ℝ) * (planarDistPairs r A' A').card) := by
    intro r hr
    let S := planarDistPairs r A' A'
    set u₀ := distRep r
    have hrep : planarNormSq u₀ = r := planarNormSq_distRep hr
    have hu₀ : planarNormSq u₀ ≠ 0 := hrep ▸ ne_zero_of_mem_distValues hr
    have hSmem : ∀ s ∈ S, s.1 ∈ A' ∧ s.2 ∈ A' ∧ planarNormSq (s.2 - s.1) = planarNormSq u₀ := by
      intro s hs
      dsimp only [S] at hs
      rw [planarDistPairs_def] at hs
      obtain ⟨hprod, he⟩ := mem_filter.mp hs
      obtain ⟨h1, h2'⟩ := mem_product.mp hprod
      exact ⟨h1, h2', by rw [hrep, planarNormSq_sub_comm, he]⟩
    have hSm : S.card ≤ 3 * (if p = 0 then S.card else p ^ 2 - 1) := by
      by_cases hp0 : p = 0
      · simp only [hp0, ↓reduceIte]; omega
      · simp only [hp0, ↓reduceIte]
        have herd := planarDistCount_self_le_two_mul_rpow (ringChar_ne_two_of_two_ne_zero h2)
          (ne_zero_of_mem_distValues hr) A'
        have hrpow : (A'.card : ℝ) ^ (3 / 2 : ℝ) = (A'.card : ℝ) * Real.sqrt A'.card := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
        have hreal : (S.card : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by
          have := hchar hp0
          change (planarDistCount r A' A' : ℝ) ≤ _
          rw [hrpow] at herd
          linarith
        have hnat : S.card ≤ 2 * p ^ 2 := by exact_mod_cast hreal
        have hp2 : 2 ≤ p := by have := CharP.ringChar_ne_one (R := F); omega
        have hq4 : 4 ≤ p ^ 2 := by nlinarith
        omega
    set m := if p = 0 then S.card else p ^ 2 - 1
    have hmp : p ≠ 0 → m < p ^ 2 := fun hp0 ↦ by
      simp only [m, hp0, ↓reduceIte]
      have : 0 < p ^ 2 := by positivity
      omega
    let GoodPair (s t : (F × F) × (F × F)) : Prop :=
      planarNormSq (s.1 - t.1) ≠ 0 ∧ planarNormSq (s.2 - t.2) ≠ 0 ∧
      perpendicularBisector s.1 t.1 = perpendicularBisector s.2 t.2 ∧
      perpendicularBisector s.1 t.1 ∈ ℒ₂ ∧
      planarNormSq (s.1 - t.2) ≠ 0 ∧
      ¬ BadQuad A' k K s.1 t.1 s.2 t.2
    have hpiece : ∀ T ⊆ S, T.card ≤ m →
        (((T ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card : ℝ) ≤
          CR * ((S.card : ℝ) * Real.sqrt S.card + (k : ℝ) * S.card) := by
      intro T hT hTm
      set P := T.image (kinPointP h2 hu₀)
      set Q := S.image (kinPlaneP h2 hu₀)
      have hPc : P.card = T.card := card_image_of_injOn fun s hs t ht h ↦
        kinPointP_injOn h2 hu₀ (hSmem s (hT hs)).2.2 (hSmem t (hT ht)).2.2 h
      have hQc : Q.card = S.card := card_image_of_injOn fun s hs t ht h ↦
        kinPlaneP_injOn h2 hu₀ (hSmem s hs).2.2 (hSmem t ht).2.2 h
      let R_P : ℙ F (Fin 4 → F) → ℙ F (Fin 4 → F) → Prop := fun x y ↦
        ∃ s ∈ T, ∃ t ∈ S, kinPointP h2 hu₀ s = x ∧ kinPlaneP h2 hu₀ t = y ∧ GoodPair s t
      have hR_sub : ∀ x ∈ P, ∀ y ∈ Q, R_P x y → x.orthogonal y := by
        rintro _ _ _ _ ⟨s, hs, t, ht, rfl, rfl, hab, hcd, hbis, -, -, -⟩
        obtain ⟨hr1, hr2⟩ := reflection_of_perpendicularBisector_eq h2 hab hcd hbis
        rw [kinPointP, kinPlaneP, Projectivization.orthogonal_mk, kinPoint_dotProduct_kinPlane]
        exact kin_incidence (hSmem s (hT hs)).2.2 hr1 hr2
      have hbiclique : ∀ (P₀ Q₀ : Finset (ℙ F (Fin 4 → F))),
          P₀ ⊆ P → Q₀ ⊆ Q → 2 ≤ P₀.card → 2 ≤ Q₀.card →
          (∀ x ∈ P₀, ∀ y ∈ Q₀, x.orthogonal y) →
          ∀ [DecidablePred fun x : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦ R_P x.1 x.2],
            ((P₀ ×ˢ Q₀).filter fun x ↦ R_P x.1 x.2).card ≤ k * Q₀.card := by
        intro P₀ Q₀ hP₀ hQ₀ h2P h2Q horth0 _
        by_cases hPk : P₀.card ≤ k
        · calc ((P₀ ×ˢ Q₀).filter fun x ↦ R_P x.1 x.2).card
              ≤ (P₀ ×ˢ Q₀).card := card_filter_le _ _
            _ = P₀.card * Q₀.card := card_product P₀ Q₀
            _ ≤ k * Q₀.card := Nat.mul_le_mul_right _ hPk
        · push Not at hPk
          have hemp : ((P₀ ×ˢ Q₀).filter fun x ↦ R_P x.1 x.2) = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            rintro ⟨x, y⟩ hxy
            obtain ⟨hprod, s, hsT, t, htS, rfl, rfl, hab, hcd, hbis, hL2, had, hnotbad⟩ :=
              mem_filter.mp hxy
            obtain ⟨hxP₀, hyQ₀⟩ := mem_product.mp hprod
            let S' := T.filter fun u ↦ kinPointP h2 hu₀ u ∈ P₀
            let T' := S.filter fun v ↦ kinPlaneP h2 hu₀ v ∈ Q₀
            have hS'card : S'.card = P₀.card := by
              refine Finset.card_bij (fun u _ ↦ kinPointP h2 hu₀ u) ?_ ?_ ?_
              · intro u hu; exact (mem_filter.mp hu).2
              · intro u₁ h1 u₂ h2' heq
                exact kinPointP_injOn h2 hu₀ (hSmem u₁ (hT (mem_filter.mp h1).1)).2.2
                  (hSmem u₂ (hT (mem_filter.mp h2').1)).2.2 heq
              · intro z hz
                obtain ⟨u, huT, rfl⟩ := mem_image.mp (hP₀ hz)
                exact ⟨u, mem_filter.mpr ⟨huT, hz⟩, rfl⟩
            have hT'card : T'.card = Q₀.card := by
              refine Finset.card_bij (fun v _ ↦ kinPlaneP h2 hu₀ v) ?_ ?_ ?_
              · intro v hv; exact (mem_filter.mp hv).2
              · intro v₁ h1 v₂ h2' heq
                exact kinPlaneP_injOn h2 hu₀ (hSmem v₁ (mem_filter.mp h1).1).2.2
                  (hSmem v₂ (mem_filter.mp h2').1).2.2 heq
              · intro z hz
                obtain ⟨v, hvS, rfl⟩ := mem_image.mp (hQ₀ hz)
                exact ⟨v, mem_filter.mpr ⟨hvS, hz⟩, rfl⟩
            have horthST : ∀ u ∈ S', ∀ v ∈ T', kinPoint u₀ u ⬝ᵥ kinPlane u₀ v = 0 :=
              fun u hu v hv ↦ by
                have h := horth0 _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2
                rwa [kinPointP, kinPlaneP, Projectivization.orthogonal_mk] at h
            have hann := annulus_of_biclique_kinPoint h2 hu₀
              (fun u hu ↦ hSmem u (hT (mem_filter.mp hu).1))
              (fun v hv ↦ hSmem v (mem_filter.mp hv).1)
              (by rw [hS'card]; exact h2P) (by rw [hT'card]; exact h2Q)
              horthST
              (mem_filter.mpr ⟨hsT, hxP₀⟩) (mem_filter.mpr ⟨htS, hyQ₀⟩) hab hcd hbis had
            have hkS' : k ≤ S'.card := by rw [hS'card]; omega
            rcases hann with
              ⟨γ₁, γ₂, hdir12, hbis_dir, hrich1, hrich2, ha1, hb1, hc2, hd2⟩ |
              ⟨g, ρ₁, ρ₂, hg_mem, hρ_ne, hrich1, hrich2, ha1, hb1, hc2, hd2⟩
            · set v := γ₁.direction
              have hγ₁_rich : Sum.inl γ₁ ∈ richLinesAt A' k v :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, trivial, hkS'.trans hrich1⟩,
                  γ₁, rfl, rfl⟩
              have hγ₂_rich : Sum.inl γ₂ ∈ richLinesAt A' k v :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, trivial, hkS'.trans hrich2⟩,
                  γ₂, rfl, hdir12.symm⟩
              by_cases hv : v ∈ heavyDirs A' k K
              · exact (mem_sdiff.mp hL2).2
                  (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨v, hv, hbis_dir⟩⟩)
              · exact hnotbad (Or.inl ⟨v, hv, γ₁, γ₂, hγ₁_rich, hγ₂_rich, hbis_dir,
                  ha1, hb1, hc2, hd2⟩)
            · by_cases hg : g ∈ heavyCenters A' k K
              · exact (mem_sdiff.mp hL2).2
                  (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨g, hg, hg_mem⟩⟩)
              · rcases hρ_ne with hρ1 | hρ2
                · have hr1_rich : Sum.inr (g, ρ₁) ∈ richCirclesAt A' k g :=
                    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hρ1, hkS'.trans hrich1⟩, ρ₁, rfl⟩
                  have hc_disj : s.2 ∈ richCenterPts A' k g ∨ planarNormSq (s.2 - g) = 0 := by
                    by_cases hρ2' : ρ₂ = 0
                    · exact Or.inr (hρ2' ▸ hc2)
                    · have hr2_rich : Sum.inr (g, ρ₂) ∈ richCirclesAt A' k g :=
                        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hρ2', hkS'.trans hrich2⟩,
                          ρ₂, rfl⟩
                      exact Or.inl (mem_biUnion.mpr ⟨Sum.inr (g, ρ₂), hr2_rich,
                        mem_filter.mpr ⟨(hSmem s (hT hsT)).2.1, hc2⟩⟩)
                  exact hnotbad (Or.inr (Or.inl ⟨g, hg, ρ₁, hr1_rich, hg_mem, ha1, hb1, hc_disj⟩))
                · have hr2_rich : Sum.inr (g, ρ₂) ∈ richCirclesAt A' k g :=
                    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hρ2, hkS'.trans hrich2⟩, ρ₂, rfl⟩
                  have ha_disj : s.1 ∈ richCenterPts A' k g ∨ planarNormSq (s.1 - g) = 0 := by
                    by_cases hρ1' : ρ₁ = 0
                    · exact Or.inr (hρ1' ▸ ha1)
                    · have hr1_rich : Sum.inr (g, ρ₁) ∈ richCirclesAt A' k g :=
                        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hρ1', hkS'.trans hrich1⟩,
                          ρ₁, rfl⟩
                      exact Or.inl (mem_biUnion.mpr ⟨Sum.inr (g, ρ₁), hr1_rich,
                        mem_filter.mpr ⟨(hSmem s (hT hsT)).1, ha1⟩⟩)
                  exact hnotbad (Or.inr (Or.inr ⟨g, hg, ρ₂, hr2_rich, hg_mem, hc2, hd2, ha_disj⟩))
          rw [hemp, card_empty]; exact Nat.zero_le _
      have hle_inc : ((T ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card ≤
          ((P ×ˢ Q).filter fun y ↦ R_P y.1 y.2).card := by
        refine card_le_card_of_injOn (fun x ↦ (kinPointP h2 hu₀ x.1, kinPlaneP h2 hu₀ x.2))
          (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
        · obtain ⟨hprod, hgp⟩ := mem_filter.mp hx
          obtain ⟨hx1, hx2⟩ := mem_product.mp hprod
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx1, mem_image_of_mem _ hx2⟩,
            x.1, hx1, x.2, hx2, rfl, rfl, hgp⟩
        · obtain ⟨hx1, hx2⟩ := mem_product.mp (mem_filter.mp hx).1
          obtain ⟨hy1, hy2⟩ := mem_product.mp (mem_filter.mp hy).1
          exact Prod.ext
            (kinPointP_injOn h2 hu₀ (hSmem _ (hT hx1)).2.2 (hSmem _ (hT hy1)).2.2
              (congrArg Prod.fst hxy))
            (kinPlaneP_injOn h2 hu₀ (hSmem _ hx2).2.2 (hSmem _ hy2).2.2
              (congrArg Prod.snd hxy))
      have hrud := hR F p P Q R_P k (by rw [hPc, hQc]; exact card_le_card hT)
        (fun hp0 ↦ by rw [hPc]; exact hTm.trans_lt (hmp hp0)) hR_sub hbiclique
      have hsqrt : Real.sqrt P.card ≤ Real.sqrt S.card := by
        rw [hPc]; exact Real.sqrt_le_sqrt (by exact_mod_cast card_le_card hT)
      calc (((T ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card : ℝ)
          ≤ ((P ×ˢ Q).filter fun y ↦ R_P y.1 y.2).card := by exact_mod_cast hle_inc
        _ ≤ CR * ((Q.card : ℝ) * Real.sqrt P.card + (k : ℝ) * Q.card) := hrud
        _ ≤ CR * ((S.card : ℝ) * Real.sqrt S.card + (k : ℝ) * S.card) := by rw [hQc]; gcongr
    obtain ⟨S₁, S₂, S₃, hU, h₁, h₂, h₃, c₁, c₂, c₃⟩ := exists_three_subsets S hSm
    have hsub : ((S ×ˢ S).filter fun x ↦ GoodPair x.1 x.2) ⊆
        ((S₁ ×ˢ S).filter fun x ↦ GoodPair x.1 x.2) ∪
        ((S₂ ×ˢ S).filter fun x ↦ GoodPair x.1 x.2) ∪
        ((S₃ ×ˢ S).filter fun x ↦ GoodPair x.1 x.2) := by
      intro x hx
      obtain ⟨hprod, hgp⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hprod
      rcases mem_union.mp (hU hx1) with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨mem_product.mpr ⟨h, hx2⟩, hgp⟩))
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨mem_product.mpr ⟨h, hx2⟩, hgp⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h, hx2⟩, hgp⟩)
    have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have e₁ := hpiece S₁ h₁ c₁
    have e₂ := hpiece S₂ h₂ c₂
    have e₃ := hpiece S₃ h₃ c₃
    have hcard' : (((S ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card : ℝ) ≤
        ((S₁ ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card +
        ((S₂ ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card +
        ((S₃ ×ˢ S).filter fun x ↦ GoodPair x.1 x.2).card := by exact_mod_cast hcard
    linarith
  -- Sum over `r ∈ distValues A'` using Cauchy–Schwarz.
  let n : ℝ := (A'.card : ℝ)
  let T : ℝ := (isoscelesTriples A' A' : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hsum1 : ∑ r ∈ distValues A', ((planarDistPairs r A' A').card : ℝ) ≤ n ^ 2 := by
    dsimp only [n]; exact_mod_cast sum_card_planarDistPairs_le A'
  have hsum2 : ∑ r ∈ distValues A', ((planarDistPairs r A' A').card : ℝ) ^ 2 ≤ n * (T + n ^ 2) := by
    dsimp only [n, T]; exact_mod_cast sum_card_planarDistPairs_sq_le h2 A'
  have hcs : ∑ r ∈ distValues A',
      ((planarDistPairs r A' A').card : ℝ) * Real.sqrt (planarDistPairs r A' A').card ≤
      n * Real.sqrt n * Real.sqrt (T + n ^ 2) := by
    calc ∑ r ∈ distValues A',
          ((planarDistPairs r A' A').card : ℝ) * Real.sqrt (planarDistPairs r A' A').card
        = ∑ r ∈ distValues A',
          Real.sqrt (planarDistPairs r A' A').card * (planarDistPairs r A' A').card :=
          sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ Real.sqrt (∑ r ∈ distValues A', Real.sqrt ((planarDistPairs r A' A').card : ℝ) ^ 2) *
            Real.sqrt (∑ r ∈ distValues A', ((planarDistPairs r A' A').card : ℝ) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ r ∈ distValues A', ((planarDistPairs r A' A').card : ℝ)) *
            Real.sqrt (∑ r ∈ distValues A', ((planarDistPairs r A' A').card : ℝ) ^ 2) := by
          congr 2; exact sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      _ ≤ Real.sqrt (n ^ 2) * Real.sqrt (n * (T + n ^ 2)) :=
          mul_le_mul (Real.sqrt_le_sqrt hsum1) (Real.sqrt_le_sqrt hsum2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = n * Real.sqrt n * Real.sqrt (T + n ^ 2) := by
          rw [Real.sqrt_sq hn0, Real.sqrt_mul hn0, mul_assoc]
  have hok_real : (Q_ok.card : ℝ) ≤
      (3 * CR) * (n * Real.sqrt n * Real.sqrt (T + n ^ 2) + (k : ℝ) * n ^ 2) := by
    have h1 : (Q_ok.card : ℝ) ≤ ∑ r ∈ distValues A',
        (((planarDistPairs r A' A' ×ˢ planarDistPairs r A' A').filter fun x ↦
          planarNormSq (x.1.1 - x.2.1) ≠ 0 ∧ planarNormSq (x.1.2 - x.2.2) ≠ 0 ∧
          perpendicularBisector x.1.1 x.2.1 = perpendicularBisector x.1.2 x.2.2 ∧
          perpendicularBisector x.1.1 x.2.1 ∈ ℒ₂ ∧
          planarNormSq (x.1.1 - x.2.2) ≠ 0 ∧
          ¬ BadQuad A' k K x.1.1 x.2.1 x.1.2 x.2.2).card : ℝ) := by
      exact_mod_cast hok_fib
    refine h1.trans ((sum_le_sum hper_r).trans ?_)
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add hcs
      (mul_le_mul_of_nonneg_left hsum1 (Nat.cast_nonneg _))) (by positivity)
  have hbad_real : (Q_bad.card : ℝ) ≤ 14 * ((Fintype.card F : ℝ) + 1) * (K : ℝ) * n := by
    dsimp only [n]; exact_mod_cast hbad_le
  have htot : ((∑ ℓ ∈ ℒ₂, goodBisectorQuads A' ℓ : ℕ) : ℝ) =
      (Q_bad.card : ℝ) + (Q_ok.card : ℝ) := by
    rw [hsum_eq, hsplit]; push_cast; rfl
  rw [htot]
  have hC1 : 3 * CR ≤ max (3 * CR) 14 + 1 := by linarith [le_max_left (3 * CR) 14]
  have hC2 : (14 : ℝ) ≤ max (3 * CR) 14 + 1 := by linarith [le_max_right (3 * CR) 14]
  have ha_nn : 0 ≤ n * Real.sqrt n * Real.sqrt (T + n ^ 2) + (k : ℝ) * n ^ 2 := by positivity
  have hb_nn : 0 ≤ ((Fintype.card F : ℝ) + 1) * (K : ℝ) * n := by positivity
  nlinarith

end GoodQuadsBound

end PlanarDistance
