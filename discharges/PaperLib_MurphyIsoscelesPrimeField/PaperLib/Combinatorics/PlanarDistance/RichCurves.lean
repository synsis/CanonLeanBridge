module

public import PaperLib.Combinatorics.PlanarDistance.IsoscelesPruning

/-!
# Rich Lines and Non-Isotropic Circles (`Lemma \ref{lem:Rich}` and `Claim \ref{T1}`)

Over a finite field `F` with `(2 : F) ≠ 0`, any two distinct curves in
`{affine lines} ∪ {non-isotropic circles (radSq ≠ 0)}` intersect in at most `2` points.
Consequently, for `k ^ 2 ≥ 8 * |A|`, the complete family `Γ` of `k`-rich lines and non-isotropic
circles satisfies:
- `#Γ * k ≤ 2 * |A|`,
- every `γ ∈ Γ` has at least `|A ∩ γ| / 2` private points not on any other `γ' ∈ Γ`,
- `∑_{γ ∈ Γ} |A ∩ γ| ≤ 2 * |A|`.

From this we deduce the rich-center / rich-direction counts (`#C₁ * K ≤ 2 * |A|`,
`#V₁ * K ≤ 2 * |A|`) and the `ℒ₁` bisector incidence bound (`Claim \ref{T1}`).
-/

public section

namespace PlanarDistance

open Finset FiniteFieldIncidence

section Curves

variable {F : Type*} [Field F] [DecidableEq F]

/-- An affine line (`Sum.inl ℓ`) or a planar circle (`Sum.inr (g, r)` with equation
`planarNormSq (x - g) = r`). -/
abbrev Curve (F : Type*) := AffineLine F ⊕ ((F × F) × F)

/-- A curve is non-isotropic if it is an affine line or a circle of nonzero squared radius. -/
@[expose] def curveNonIso : Curve F → Prop
  | .inl _ => True
  | .inr (_, r) => r ≠ 0

instance : DecidablePred (curveNonIso (F := F)) := fun γ ↦ by
  cases γ with
  | inl _ => exact isTrue trivial
  | inr gr => dsimp [curveNonIso]; infer_instance

/-- Point–curve incidence predicate. -/
@[expose] def curveMem : Curve F → F × F → Prop
  | .inl ℓ, x => ℓ.mem x
  | .inr (g, r), x => planarNormSq (x - g) = r

instance (γ : Curve F) : DecidablePred (curveMem γ) := fun x ↦ by
  cases γ with
  | inl ℓ => dsimp [curveMem]; infer_instance
  | inr gr => dsimp [curveMem]; infer_instance

/-- Points of `A` lying on a curve `γ`. -/
@[expose] def curvePts (A : Finset (F × F)) (γ : Curve F) : Finset (F × F) :=
  A.filter (curveMem γ)

omit [DecidableEq F] in
/-- Three distinct points on a line `ℓ` are collinear in the determinant sense. -/
private lemma cross_eq_zero_of_mem_affineLine {ℓ : AffineLine F} {x y z : F × F}
    (hx : ℓ.mem x) (hy : ℓ.mem y) (hz : ℓ.mem z) :
    (y - x).1 * (z - x).2 - (y - x).2 * (z - x).1 = 0 := by
  cases ℓ with
  | vertical x₀ =>
    rw [AffineLine.mem_vertical] at hx hy hz
    simp [hx, hy, hz]
  | nonVertical m b =>
    rw [AffineLine.mem_nonVertical] at hx hy hz
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination (y.1 - x.1) * (hz - hx) - (z.1 - x.1) * (hy - hx)

/-- An affine line and a non-isotropic circle (`r ≠ 0`) share at most `2` points of `A`. -/
theorem card_inter_line_circle_le_two (h2 : (2 : F) ≠ 0) (A : Finset (F × F))
    (ℓ : AffineLine F) (g : F × F) {r : F} (hr : r ≠ 0) :
    (A.filter fun x ↦ ℓ.mem x ∧ planarNormSq (x - g) = r).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  set S := A.filter fun x ↦ ℓ.mem x ∧ planarNormSq (x - g) = r
  obtain ⟨x, hx, S₁, hS₁_sub, hS₁_not, hS₁_card⟩ :
      ∃ x ∈ S, ∃ S₁ ⊆ S, x ∉ S₁ ∧ 2 ≤ S₁.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨x, hx, S.erase x, erase_subset _ _, notMem_erase _ _,
      by rw [card_erase_of_mem hx]; omega⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < S₁.card)
  have hxy : x ≠ y := fun h ↦ hS₁_not (h ▸ hy)
  have hxz : x ≠ z := fun h ↦ hS₁_not (h ▸ hz)
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp (hS₁_sub hy)).2
  have hz' := (mem_filter.mp (hS₁_sub hz)).2
  have hcol := cross_eq_zero_of_mem_affineLine hx'.1 hy'.1 hz'.1
  have hr0 := (isotropic_of_collinear_concyclic h2 hxy hxz hyz hcol hx'.2 hy'.2 hz'.2).2
  exact hr hr0

/-- Two distinct non-isotropic circles share at most `2` points of `A`. -/
theorem card_inter_circle_circle_le_two (h2 : (2 : F) ≠ 0) (A : Finset (F × F))
    {g₁ g₂ : F × F} {r₁ r₂ : F} (hr₁ : r₁ ≠ 0) (hne : (g₁, r₁) ≠ (g₂, r₂)) :
    (A.filter fun x ↦ planarNormSq (x - g₁) = r₁ ∧ planarNormSq (x - g₂) = r₂).card ≤ 2 := by
  by_cases hg : g₁ = g₂
  · subst hg
    have hrne : r₁ ≠ r₂ := fun h ↦ hne (Prod.ext rfl h)
    have hemp : (A.filter fun x ↦ planarNormSq (x - g₁) = r₁ ∧ planarNormSq (x - g₁) = r₂) = ∅ := by
      ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ h1 h2'; exact hrne (h1.symm.trans h2')
    rw [hemp, card_empty]; omega
  · -- Radical axis: any point on both circles lies on one affine line.
    let ℓ : AffineLine F :=
      if g₂.2 = g₁.2 then
        .vertical ((r₁ - r₂ + planarNormSq g₂ - planarNormSq g₁) / (2 * (g₂.1 - g₁.1)))
      else
        .nonVertical (-(g₂.1 - g₁.1) / (g₂.2 - g₁.2))
          ((r₁ - r₂ + planarNormSq g₂ - planarNormSq g₁) / (2 * (g₂.2 - g₁.2)))
    have hsub : (A.filter fun x ↦ planarNormSq (x - g₁) = r₁ ∧ planarNormSq (x - g₂) = r₂) ⊆
        (A.filter fun x ↦ ℓ.mem x ∧ planarNormSq (x - g₁) = r₁) := by
      intro x hx
      obtain ⟨hxA, h1, h2'⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxA, ?_, h1⟩
      have hlin : 2 * (g₂.1 - g₁.1) * x.1 + 2 * (g₂.2 - g₁.2) * x.2 =
          r₁ - r₂ + planarNormSq g₂ - planarNormSq g₁ := by
        simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at h1 h2' ⊢
        linear_combination h1 - h2'
      dsimp only [ℓ]
      split_ifs with hdy
      · rw [AffineLine.mem_vertical]
        have hdx : g₂.1 - g₁.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hg (Prod.ext h.symm hdy.symm)
        have h2dx : 2 * (g₂.1 - g₁.1) ≠ 0 := mul_ne_zero h2 hdx
        rw [eq_div_iff h2dx]
        rw [hdy, sub_self, mul_zero, zero_mul, add_zero] at hlin
        linear_combination hlin
      · rw [AffineLine.mem_nonVertical]
        have hdy' : g₂.2 - g₁.2 ≠ 0 := sub_ne_zero.mpr hdy
        have h2dy : 2 * (g₂.2 - g₁.2) ≠ 0 := mul_ne_zero h2 hdy'
        field_simp [hdy', h2dy]
        linear_combination hlin
    exact (card_le_card hsub).trans (card_inter_line_circle_le_two h2 A ℓ g₁ hr₁)

/-- Any two distinct non-isotropic curves meet in at most `2` points of `A`. -/
theorem card_inter_curvePts_le_two (h2 : (2 : F) ≠ 0) (A : Finset (F × F))
    {γ₁ γ₂ : Curve F} (h₁ : curveNonIso γ₁) (h₂ : curveNonIso γ₂) (hne : γ₁ ≠ γ₂) :
    (curvePts A γ₁ ∩ curvePts A γ₂).card ≤ 2 := by
  have heq : curvePts A γ₁ ∩ curvePts A γ₂ = A.filter fun x ↦ curveMem γ₁ x ∧ curveMem γ₂ x := by
    ext x; simp only [mem_inter, curvePts, mem_filter]; tauto
  rw [heq]
  cases γ₁ with
  | inl ℓ₁ =>
    cases γ₂ with
    | inl ℓ₂ =>
      have hℓne : ℓ₁ ≠ ℓ₂ := fun h ↦ hne (congrArg Sum.inl h)
      refine (card_le_one.mpr fun x hx y hy ↦ ?_).trans (by norm_num)
      by_contra hxy
      exact hℓne (eq_of_mem_of_mem_of_ne hxy (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
        (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)
    | inr gr₂ =>
      exact card_inter_line_circle_le_two h2 A ℓ₁ gr₂.1 h₂
  | inr gr₁ =>
    cases γ₂ with
    | inl ℓ₂ =>
      have hcomm : (A.filter fun x ↦ planarNormSq (x - gr₁.1) = gr₁.2 ∧ ℓ₂.mem x) =
          (A.filter fun x ↦ ℓ₂.mem x ∧ planarNormSq (x - gr₁.1) = gr₁.2) := by
        ext x; simp [and_comm]
      exact hcomm ▸ card_inter_line_circle_le_two h2 A ℓ₂ gr₁.1 h₁
    | inr gr₂ =>
      exact card_inter_circle_circle_le_two h2 A h₁ (fun h ↦ hne (congrArg Sum.inr h))

end Curves

/-! ### `Lemma \ref{lem:Rich}`: complete family of `k`-rich lines and non-isotropic circles -/

section RichLemma

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The complete family of `k`-rich lines and non-isotropic circles with respect to `A`. -/
@[expose] def richCurves (A : Finset (F × F)) (k : ℕ) : Finset (Curve F) :=
  Finset.univ.filter fun γ ↦ curveNonIso γ ∧ k ≤ (curvePts A γ).card

/-- **`Lemma \ref{lem:Rich}` (Murphy–Petridis–Pham–Rudnev–Stevens).**
If `(2 : F) ≠ 0`, `1 ≤ k`, and `8 * |A| ≤ k ^ 2`, then the complete family `Γ = richCurves A k`
satisfies:
1. `#Γ * k ≤ 2 * |A|`;
2. every `γ ∈ Γ` has at least `|A ∩ γ| / 2` private points:
   `|A ∩ γ| ≤ 2 * |(A ∩ γ) \ ⋃_{γ' ∈ Γ \ {γ}} (A ∩ γ')|`;
3. `∑_{γ ∈ Γ} |A ∩ γ| ≤ 2 * |A|`. -/
theorem richCurves_properties (h2 : (2 : F) ≠ 0) (A : Finset (F × F)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 8 * A.card ≤ k ^ 2) :
    (richCurves A k).card * k ≤ 2 * A.card ∧
    (∀ γ ∈ richCurves A k,
      (curvePts A γ).card ≤
        2 * ((curvePts A γ) \ ((richCurves A k).erase γ).biUnion (curvePts A)).card) ∧
    (∑ γ ∈ richCurves A k, (curvePts A γ).card ≤ 2 * A.card) := by
  classical
  set Γ := richCurves A k with hΓdef
  -- Build a maximal set of distinct non-isotropic curves each adding `≥ k/2` new points.
  have hbuild : ∃ (S : Finset (Curve F)),
      (∀ γ ∈ S, curveNonIso γ) ∧
      S.card * k ≤ 2 * A.card ∧
      (∀ γ : Curve F, curveNonIso γ → γ ∉ S →
        2 * ((curvePts A γ) \ S.biUnion (curvePts A)).card < k) := by
    -- Induction on `2 * A.card - S.card * k` (stronger: maximize `S.card` among good sets).
    let Good (S : Finset (Curve F)) : Prop :=
      (∀ γ ∈ S, curveNonIso γ) ∧ S.card * k ≤ 2 * (S.biUnion (curvePts A)).card
    have hGood_empty : Good ∅ := by simp [Good]
    let validSets : Finset (Finset (Curve F)) :=
      Finset.univ.filter fun S ↦ Good S
    have hne : validSets.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, hGood_empty⟩⟩
    obtain ⟨S, hS_mem, hS_max⟩ := validSets.exists_max_image Finset.card hne
    have hS_good : Good S := (mem_filter.mp hS_mem).2
    have hS_subA : S.biUnion (curvePts A) ⊆ A := by
      intro x hx
      obtain ⟨γ, _, hxγ⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxγ).1
    refine ⟨S, hS_good.1, hS_good.2.trans (Nat.mul_le_mul_left 2 (card_le_card hS_subA)), ?_⟩
    intro γ hγ_ni hγ_not
    by_contra hge
    push Not at hge
    let S' := insert γ S
    have hS'_good : Good S' := by
      refine ⟨fun δ hδ ↦ ?_, ?_⟩
      · rcases mem_insert.mp hδ with rfl | hδS
        · exact hγ_ni
        · exact hS_good.1 δ hδS
      · have hcard : S'.card = S.card + 1 := card_insert_of_notMem hγ_not
        have hunion : S'.biUnion (curvePts A) =
            S.biUnion (curvePts A) ∪ (curvePts A γ \ S.biUnion (curvePts A)) := by
          ext x
          simp only [S', mem_biUnion, mem_insert, mem_union, mem_sdiff]
          constructor
          · rintro ⟨δ, rfl | hδS, hxδ⟩
            · by_cases hxS : ∃ δ' ∈ S, x ∈ curvePts A δ'
              · exact Or.inl hxS
              · exact Or.inr ⟨hxδ, hxS⟩
            · exact Or.inl ⟨δ, hδS, hxδ⟩
          · rintro (⟨δ, hδS, hxδ⟩ | ⟨hxγ, -⟩)
            · exact ⟨δ, Or.inr hδS, hxδ⟩
            · exact ⟨γ, Or.inl rfl, hxγ⟩
        have hdisj : Disjoint (S.biUnion (curvePts A)) (curvePts A γ \ S.biUnion (curvePts A)) :=
          disjoint_sdiff
        rw [hcard, add_mul, one_mul, hunion, card_union_of_disjoint hdisj, mul_add]
        exact Nat.add_le_add hS_good.2 hge
    have hS'_mem : S' ∈ validSets := mem_filter.mpr ⟨mem_univ _, hS'_good⟩
    have hle := hS_max S' hS'_mem
    rw [card_insert_of_notMem hγ_not] at hle
    omega
  obtain ⟨S, hS_ni, hS_card, hS_max⟩ := hbuild
  -- Every `γ ∈ Γ` must belong to `S`.
  have hΓ_sub_S : Γ ⊆ S := by
    intro γ hγ
    by_contra hnot
    obtain ⟨hγ_ni, hγ_k⟩ := (mem_filter.mp hγ).2
    have hnew := hS_max γ hγ_ni hnot
    have hcov : curvePts A γ ⊆
        (curvePts A γ \ S.biUnion (curvePts A)) ∪
          S.biUnion (fun δ ↦ curvePts A γ ∩ curvePts A δ) := by
      intro x hx
      by_cases hxS : x ∈ S.biUnion (curvePts A)
      · obtain ⟨δ, hδS, hxδ⟩ := mem_biUnion.mp hxS
        exact mem_union_right _ (mem_biUnion.mpr ⟨δ, hδS, mem_inter.mpr ⟨hx, hxδ⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxS⟩)
    have hinter : (S.biUnion (fun δ ↦ curvePts A γ ∩ curvePts A δ)).card ≤ 2 * S.card := by
      calc (S.biUnion (fun δ ↦ curvePts A γ ∩ curvePts A δ)).card
          ≤ ∑ δ ∈ S, (curvePts A γ ∩ curvePts A δ).card := card_biUnion_le
        _ ≤ ∑ _δ ∈ S, 2 := sum_le_sum fun δ hδ ↦
            card_inter_curvePts_le_two h2 A hγ_ni (hS_ni δ hδ) (fun h ↦ hnot (h ▸ hδ))
        _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have htot : (curvePts A γ).card ≤
        (curvePts A γ \ S.biUnion (curvePts A)).card + 2 * S.card :=
      (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left hinter _))
    have hmul : 2 * k * (curvePts A γ).card ≤
        k * (2 * (curvePts A γ \ S.biUnion (curvePts A)).card) + 4 * (S.card * k) := by
      nlinarith
    have hstrict : k * (2 * (curvePts A γ \ S.biUnion (curvePts A)).card) < k * k :=
      Nat.mul_lt_mul_of_pos_left hnew (by omega)
    have h4S : 4 * (S.card * k) ≤ k ^ 2 := by nlinarith
    have h2k : 2 * k ^ 2 ≤ 2 * k * (curvePts A γ).card := by nlinarith
    nlinarith [sq k]
  have hΓ_card : Γ.card * k ≤ 2 * A.card :=
    (Nat.mul_le_mul_right k (card_le_card hΓ_sub_S)).trans hS_card
  -- Private-point bound for each `γ ∈ Γ`.
  have hpriv : ∀ γ ∈ Γ,
      (curvePts A γ).card ≤ 2 * ((curvePts A γ) \ (Γ.erase γ).biUnion (curvePts A)).card := by
    intro γ hγ
    obtain ⟨hγ_ni, hγ_k⟩ := (mem_filter.mp hγ).2
    set U := (Γ.erase γ).biUnion (curvePts A)
    have hcov : curvePts A γ ⊆ (curvePts A γ \ U) ∪ (Γ.erase γ).biUnion
        (fun δ ↦ curvePts A γ ∩ curvePts A δ) := by
      intro x hx
      by_cases hxU : x ∈ U
      · obtain ⟨δ, hδ, hxδ⟩ := mem_biUnion.mp hxU
        exact mem_union_right _ (mem_biUnion.mpr ⟨δ, hδ, mem_inter.mpr ⟨hx, hxδ⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxU⟩)
    have hinter : ((Γ.erase γ).biUnion (fun δ ↦ curvePts A γ ∩ curvePts A δ)).card ≤
        2 * (Γ.card - 1) := by
      calc ((Γ.erase γ).biUnion (fun δ ↦ curvePts A γ ∩ curvePts A δ)).card
          ≤ ∑ δ ∈ Γ.erase γ, (curvePts A γ ∩ curvePts A δ).card := card_biUnion_le
        _ ≤ ∑ _δ ∈ Γ.erase γ, 2 := sum_le_sum fun δ hδ ↦
            card_inter_curvePts_le_two h2 A hγ_ni (mem_filter.mp (mem_erase.mp hδ).2).2.1
              (Ne.symm (mem_erase.mp hδ).1)
        _ = 2 * (Γ.erase γ).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (Γ.card - 1) := by rw [card_erase_of_mem hγ]
    have htot : (curvePts A γ).card ≤ (curvePts A γ \ U).card + 2 * Γ.card := by
      have h1 := (card_le_card hcov).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left hinter _))
      omega
    have h4Γ : 4 * Γ.card ≤ k := by
      have : 4 * (Γ.card * k) ≤ k * k := by nlinarith [sq k]
      nlinarith
    nlinarith
  -- Sum of `|A ∩ γ|` over `γ ∈ Γ` is at most `2 * |A|`.
  have hsum : ∑ γ ∈ Γ, (curvePts A γ).card ≤ 2 * A.card := by
    let priv : Curve F → Finset (F × F) := fun γ ↦
      (curvePts A γ) \ (Γ.erase γ).biUnion (curvePts A)
    have hdisj : (Γ : Set (Curve F)).PairwiseDisjoint priv := by
      intro γ₁ hγ₁ γ₂ hγ₂ hne
      change Disjoint (priv γ₁) (priv γ₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx1' := (mem_sdiff.mp hx1).2
      have hx2' := (mem_sdiff.mp hx2).1
      exact hx1' (mem_biUnion.mpr ⟨γ₂, mem_erase.mpr ⟨hne.symm, hγ₂⟩, hx2'⟩)
    have hsubA : Γ.biUnion priv ⊆ A := by
      intro x hx
      obtain ⟨γ, _, hxγ⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (mem_sdiff.mp hxγ).1).1
    calc ∑ γ ∈ Γ, (curvePts A γ).card
        ≤ ∑ γ ∈ Γ, 2 * (priv γ).card := sum_le_sum hpriv
      _ = 2 * ∑ γ ∈ Γ, (priv γ).card := (mul_sum _ _ _).symm
      _ = 2 * (Γ.biUnion priv).card := by rw [card_biUnion hdisj]
      _ ≤ 2 * A.card := Nat.mul_le_mul_left 2 (card_le_card hsubA)
  exact ⟨hΓ_card, hpriv, hsum⟩

end RichLemma

/-! ### Rich centers, rich directions, and `Claim \ref{T1}` -/

section ClaimT1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Rich circles in `Γ` centered at `c`. -/
@[expose] def richCirclesAt (A : Finset (F × F)) (k : ℕ) (c : F × F) : Finset (Curve F) :=
  (richCurves A k).filter fun γ ↦ ∃ r : F, γ = .inr (c, r)

/-- Points of `A` lying on some rich circle centered at `c`. -/
@[expose] def richCenterPts (A : Finset (F × F)) (k : ℕ) (c : F × F) : Finset (F × F) :=
  (richCirclesAt A k c).biUnion (curvePts A)

/-- Rich lines in `Γ` with direction `v`. -/
@[expose] def richLinesAt (A : Finset (F × F)) (k : ℕ) (v : Direction F) : Finset (Curve F) :=
  (richCurves A k).filter fun γ ↦ ∃ ℓ : AffineLine F, γ = .inl ℓ ∧ ℓ.direction = v

/-- Points of `A` lying on some rich line with direction `v`. -/
@[expose] def richDirPts (A : Finset (F × F)) (k : ℕ) (v : Direction F) : Finset (F × F) :=
  (richLinesAt A k v).biUnion (curvePts A)

/-- Centers `c` whose union of `k`-rich concentric circles holds strictly more than `K` points. -/
@[expose] def heavyCenters (A : Finset (F × F)) (k K : ℕ) : Finset (F × F) :=
  Finset.univ.filter fun c ↦ K < (richCenterPts A k c).card

/-- Directions `v` whose union of `k`-rich parallel lines holds strictly more than `K` points. -/
@[expose] def heavyDirs (A : Finset (F × F)) (k K : ℕ) : Finset (Direction F) :=
  Finset.univ.filter fun v ↦ K < (richDirPts A k v).card

/-- The set `ℒ₁` of affine lines through a heavy center or orthogonal to a heavy direction. -/
@[expose] def richBisectorLines (A : Finset (F × F)) (k K : ℕ) : Finset (AffineLine F) :=
  Finset.univ.filter fun ℓ ↦
    (∃ c ∈ heavyCenters A k K, ℓ.mem c) ∨ (∃ v ∈ heavyDirs A k K, ℓ.direction = v.perp)

/-- `#C₁ * K ≤ 2 * |A|`. -/
theorem card_heavyCenters_mul_le (h2 : (2 : F) ≠ 0) (A : Finset (F × F)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 8 * A.card ≤ k ^ 2) (K : ℕ) :
    (heavyCenters A k K).card * K ≤ 2 * A.card := by
  have hsum := (richCurves_properties h2 A hk1 hk).2.2
  have hdisj : (heavyCenters A k K : Set (F × F)).PairwiseDisjoint (richCirclesAt A k) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (richCirclesAt A k c₁) (richCirclesAt A k c₂)
    rw [Finset.disjoint_left]
    intro γ h1 h2'
    obtain ⟨r₁, rfl⟩ := (mem_filter.mp h1).2
    obtain ⟨r₂, hEq⟩ := (mem_filter.mp h2').2
    injection hEq with hpair
    exact hne (congrArg Prod.fst hpair)
  have hsub : (heavyCenters A k K).biUnion (richCirclesAt A k) ⊆ richCurves A k := by
    intro γ hγ
    obtain ⟨c, _, hγc⟩ := mem_biUnion.mp hγ
    exact (mem_filter.mp hγc).1
  calc (heavyCenters A k K).card * K
      = ∑ _c ∈ heavyCenters A k K, K := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ heavyCenters A k K, (richCenterPts A k c).card :=
        sum_le_sum fun c hc ↦ (mem_filter.mp hc).2.le
    _ ≤ ∑ c ∈ heavyCenters A k K, ∑ γ ∈ richCirclesAt A k c, (curvePts A γ).card :=
        sum_le_sum fun c _ ↦ card_biUnion_le
    _ = ∑ γ ∈ (heavyCenters A k K).biUnion (richCirclesAt A k), (curvePts A γ).card :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ γ ∈ richCurves A k, (curvePts A γ).card := sum_le_sum_of_subset hsub
    _ ≤ 2 * A.card := hsum

/-- `#V₁ * K ≤ 2 * |A|`. -/
theorem card_heavyDirs_mul_le (h2 : (2 : F) ≠ 0) (A : Finset (F × F)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 8 * A.card ≤ k ^ 2) (K : ℕ) :
    (heavyDirs A k K).card * K ≤ 2 * A.card := by
  have hsum := (richCurves_properties h2 A hk1 hk).2.2
  have hdisj : (heavyDirs A k K : Set (Direction F)).PairwiseDisjoint (richLinesAt A k) := by
    intro v₁ _ v₂ _ hne
    change Disjoint (richLinesAt A k v₁) (richLinesAt A k v₂)
    rw [Finset.disjoint_left]
    intro γ h1 h2'
    obtain ⟨ℓ₁, rfl, hd1⟩ := (mem_filter.mp h1).2
    obtain ⟨ℓ₂, hEq, hd2⟩ := (mem_filter.mp h2').2
    injection hEq with hℓ
    subst hℓ
    exact hne (hd1.symm.trans hd2)
  have hsub : (heavyDirs A k K).biUnion (richLinesAt A k) ⊆ richCurves A k := by
    intro γ hγ
    obtain ⟨v, _, hγv⟩ := mem_biUnion.mp hγ
    exact (mem_filter.mp hγv).1
  calc (heavyDirs A k K).card * K
      = ∑ _v ∈ heavyDirs A k K, K := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ heavyDirs A k K, (richDirPts A k v).card :=
        sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ heavyDirs A k K, ∑ γ ∈ richLinesAt A k v, (curvePts A γ).card :=
        sum_le_sum fun v _ ↦ card_biUnion_le
    _ = ∑ γ ∈ (heavyDirs A k K).biUnion (richLinesAt A k), (curvePts A γ).card :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ γ ∈ richCurves A k, (curvePts A γ).card := sum_le_sum_of_subset hsub
    _ ≤ 2 * A.card := hsum

/-- Incidence sum of `A` over all lines through a fixed point `c` is at most `|A| + |F|`. -/
theorem sum_card_inter_lines_through_le (A : Finset (F × F)) (c : F × F) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.mem c), (A ∩ lineFinset ℓ).card ≤
      A.card + Fintype.card F := by
  have hswap :
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.mem c), (A ∩ lineFinset ℓ).card =
        ∑ a ∈ A, (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem c ∧ ℓ.mem a).card := by
    have hcard_eq : ∀ ℓ : AffineLine F,
        (A ∩ lineFinset ℓ).card = ∑ a ∈ A, if ℓ.mem a then 1 else 0 := fun ℓ ↦ by
      rw [show A ∩ lineFinset ℓ = A.filter (fun a ↦ ℓ.mem a) by
        ext a; simp [mem_lineFinset_iff], card_filter]
    simp_rw [hcard_eq]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [card_filter, sum_filter]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1 : ℓ.mem c <;> by_cases h2 : ℓ.mem a <;> simp [h1, h2]
  rw [hswap]
  have hterm : ∀ a ∈ A,
      (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem c ∧ ℓ.mem a).card ≤
        1 + if a = c then Fintype.card F else 0 := by
    intro a _
    by_cases hac : a = c
    · subst hac
      have hfilt : (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem a ∧ ℓ.mem a) =
          Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem a := by
        ext ℓ; simp
      rw [hfilt, card_lines_through a]
      simp only [↓reduceIte]
      omega
    · simp only [hac, ↓reduceIte, add_zero]
      refine card_le_one.mpr fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_
      have h1 := (mem_filter.mp hℓ₁).2
      have h2 := (mem_filter.mp hℓ₂).2
      exact eq_of_mem_of_mem_of_ne hac h1.2 h1.1 h2.2 h2.1
  calc ∑ a ∈ A, (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.mem c ∧ ℓ.mem a).card
      ≤ ∑ a ∈ A, (1 + if a = c then Fintype.card F else 0) := sum_le_sum hterm
    _ = A.card + ∑ a ∈ A, (if a = c then Fintype.card F else 0) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ A.card + Fintype.card F := by
        gcongr
        rw [sum_ite_eq']
        split_ifs <;> omega

/-- Incidence sum of `A` over all parallel lines of a fixed direction `θ` equals `|A|`. -/
theorem sum_card_inter_lines_with_dir_le (A : Finset (F × F)) (θ : Direction F) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ), (A ∩ lineFinset ℓ).card ≤
      A.card := by
  have hswap :
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ), (A ∩ lineFinset ℓ).card =
        ∑ a ∈ A, (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.direction = θ ∧ ℓ.mem a).card := by
    have hcard_eq : ∀ ℓ : AffineLine F,
        (A ∩ lineFinset ℓ).card = ∑ a ∈ A, if ℓ.mem a then 1 else 0 := fun ℓ ↦ by
      rw [show A ∩ lineFinset ℓ = A.filter (fun a ↦ ℓ.mem a) by
        ext a; simp [mem_lineFinset_iff], card_filter]
    simp_rw [hcard_eq]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [card_filter, sum_filter]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1 : ℓ.direction = θ <;> by_cases h2 : ℓ.mem a <;> simp [h1, h2]
  rw [hswap]
  calc ∑ a ∈ A, (Finset.univ.filter fun ℓ : AffineLine F ↦ ℓ.direction = θ ∧ ℓ.mem a).card
      ≤ ∑ _a ∈ A, 1 := sum_le_sum fun a _ ↦ card_le_one.mpr fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ by
        have h1 := (mem_filter.mp hℓ₁).2
        have h2 := (mem_filter.mp hℓ₂).2
        cases ℓ₁ with
        | vertical x₁ =>
          cases ℓ₂ with
          | vertical x₂ =>
            rw [AffineLine.mem_vertical] at h1 h2
            rw [h1.2.symm.trans h2.2]
          | nonVertical m₂ b₂ =>
            have hne : Direction.vertical ≠ Direction.slope m₂ := by simp
            exact absurd (h1.1.trans h2.1.symm) hne
        | nonVertical m₁ b₁ =>
          cases ℓ₂ with
          | vertical x₂ =>
            have hne : Direction.slope m₁ ≠ Direction.vertical := by simp
            exact absurd (h1.1.trans h2.1.symm) hne
          | nonVertical m₂ b₂ =>
            simp only [AffineLine.direction_nonVertical] at h1 h2
            have hm : m₁ = m₂ := by
              have := h1.1.trans h2.1.symm
              simpa using this
            subst hm
            rw [AffineLine.mem_nonVertical] at h1 h2
            have hb : b₁ = b₂ := by linear_combination h2.2 - h1.2
            rw [hb]
    _ = A.card := by simp

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  exact (Nat.le_add_right _ _).trans h.le

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nat (g a) (s.biUnion g) f).trans (Nat.add_le_add_left ih _)

/-- **`Claim \ref{T1}`**: the weighted bisector incidence sum over `ℒ₁ = richBisectorLines A k K`
satisfies `∑_{ℓ ∈ ℒ₁} bisectorMult A ℓ * |A ∩ ℓ| ≤ (|C₁| + |V₁|) * (|A| + |F|) * |A|`. -/
theorem sum_bisector_richBisectorLines_le (h2 : (2 : F) ≠ 0) (A : Finset (F × F)) (k K : ℕ) :
    ∑ ℓ ∈ richBisectorLines A k K, bisectorMult A ℓ * (A ∩ lineFinset ℓ).card ≤
      ((heavyCenters A k K).card + (heavyDirs A k K).card) *
        (A.card + Fintype.card F) * A.card := by
  let w : AffineLine F → ℕ := fun ℓ ↦ bisectorMult A ℓ * (A ∩ lineFinset ℓ).card
  let Lc (c : F × F) : Finset (AffineLine F) := Finset.univ.filter fun ℓ ↦ ℓ.mem c
  let Lv (v : Direction F) : Finset (AffineLine F) :=
    Finset.univ.filter fun ℓ ↦ ℓ.direction = v.perp
  have hcov : richBisectorLines A k K ⊆
      (heavyCenters A k K).biUnion Lc ∪ (heavyDirs A k K).biUnion Lv := by
    intro ℓ hℓ
    simp only [richBisectorLines, mem_filter, mem_univ, true_and] at hℓ
    rcases hℓ with ⟨c, hc, hmem⟩ | ⟨v, hv, hdir⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hdir⟩⟩)
  have h1 : ∀ c ∈ heavyCenters A k K, ∑ ℓ ∈ Lc c, w ℓ ≤ (A.card + Fintype.card F) * A.card :=
    fun c _ ↦ by
      calc ∑ ℓ ∈ Lc c, w ℓ
          ≤ ∑ ℓ ∈ Lc c, A.card * (A ∩ lineFinset ℓ).card :=
            sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_right _ (bisectorMult_le_card h2 A ℓ)
        _ = A.card * ∑ ℓ ∈ Lc c, (A ∩ lineFinset ℓ).card := (mul_sum _ _ _).symm
        _ ≤ A.card * (A.card + Fintype.card F) :=
            Nat.mul_le_mul_left _ (sum_card_inter_lines_through_le A c)
        _ = (A.card + Fintype.card F) * A.card := Nat.mul_comm _ _
  have h2' : ∀ v ∈ heavyDirs A k K, ∑ ℓ ∈ Lv v, w ℓ ≤ (A.card + Fintype.card F) * A.card :=
    fun v _ ↦ by
      calc ∑ ℓ ∈ Lv v, w ℓ
          ≤ ∑ ℓ ∈ Lv v, A.card * (A ∩ lineFinset ℓ).card :=
            sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_right _ (bisectorMult_le_card h2 A ℓ)
        _ = A.card * ∑ ℓ ∈ Lv v, (A ∩ lineFinset ℓ).card := (mul_sum _ _ _).symm
        _ ≤ A.card * A.card := Nat.mul_le_mul_left _ (sum_card_inter_lines_with_dir_le A v.perp)
        _ ≤ (A.card + Fintype.card F) * A.card := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  calc ∑ ℓ ∈ richBisectorLines A k K, w ℓ
      ≤ ∑ ℓ ∈ (heavyCenters A k K).biUnion Lc ∪ (heavyDirs A k K).biUnion Lv, w ℓ :=
        sum_le_sum_of_subset hcov
    _ ≤ (∑ ℓ ∈ (heavyCenters A k K).biUnion Lc, w ℓ) +
        (∑ ℓ ∈ (heavyDirs A k K).biUnion Lv, w ℓ) := sum_union_le_nat _ _ w
    _ ≤ (∑ c ∈ heavyCenters A k K, ∑ ℓ ∈ Lc c, w ℓ) +
        (∑ v ∈ heavyDirs A k K, ∑ ℓ ∈ Lv v, w ℓ) :=
          Nat.add_le_add (sum_biUnion_le_nat _ Lc w) (sum_biUnion_le_nat _ Lv w)
    _ ≤ (∑ _c ∈ heavyCenters A k K, (A.card + Fintype.card F) * A.card) +
        (∑ _v ∈ heavyDirs A k K, (A.card + Fintype.card F) * A.card) :=
          Nat.add_le_add (sum_le_sum h1) (sum_le_sum h2')
    _ = ((heavyCenters A k K).card + (heavyDirs A k K).card) *
          (A.card + Fintype.card F) * A.card := by
        simp only [sum_const, smul_eq_mul]; ring

end ClaimT1

end PlanarDistance
