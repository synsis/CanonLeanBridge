import Mathlib

/-!
# Bridge: Erdős Problem 94 (`erdos_94.variants.no_three_on_a_line`)

Proves `Erdos94.erdos_94.variants.no_three_on_a_line` (Lefmann–Thiele 1995) from
`FormalConjectures/ErdosProblems/94.lean`:
for any finite set `P ⊆ ℝ²` with no three points collinear (`NonTrilinear (P : Set ℝ²)`),
$$\sum_{u \in \text{distanceSet } P} (\text{distanceMultiplicity } P\, u)^2 \le \frac{3}{4} |P|^3.$$

Axioms: strictly `[propext, Classical.choice, Quot.sound]`.
-/

open scoped Finset

/-- Verbatim from `FormalConjecturesForMathlib/Data/Set/Triplewise.lean`. -/
protected def Set.Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/2d.lean`. -/
def NonTrilinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

end EuclideanGeometry

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def distanceMultiplicity {X : Type*} [MetricSpace X] (points : Finset X) (d : ℝ) : ℕ :=
  #(points.offDiag.filter fun (pair : X × X) => dist pair.1 pair.2 = d) / 2

namespace Erdos94

open EuclideanGeometry

private lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma perp_bisector_eq {a b c : ℝ²} (h : dist c a = dist c b) :
    2 * c 0 * (b 0 - a 0) + 2 * c 1 * (b 1 - a 1) =
      b 0 ^ 2 - a 0 ^ 2 + b 1 ^ 2 - a 1 ^ 2 := by
  have hsq : dist c a ^ 2 = dist c b ^ 2 := congrArg (· ^ 2) h
  rw [dist_sq_eq_coords, dist_sq_eq_coords] at hsq
  linarith

private lemma collinear_of_equidistant {a b c₁ c₂ c₃ : ℝ²} (hab : a ≠ b)
    (h1 : dist c₁ a = dist c₁ b) (h2 : dist c₂ a = dist c₂ b) (h3 : dist c₃ a = dist c₃ b) :
    Collinear ℝ ({c₁, c₂, c₃} : Set ℝ²) := by
  have e1 := perp_bisector_eq h1
  set dx : ℝ := b 0 - a 0
  set dy : ℝ := b 1 - a 1
  have hne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0; linarith [hboth.1]
    · change a 1 = b 1; linarith [hboth.2]
  let v : ℝ² := !₂[-dy, dx]
  have hv0 : v 0 = -dy := rfl
  have hv1 : v 1 = dx := rfl
  have hline : ∀ p : ℝ², dist p a = dist p b → ∃ r : ℝ, p = r • v +ᵥ c₁ := fun p hp ↦ by
    have ep := perp_bisector_eq hp
    have hperp : (p 0 - c₁ 0) * dx + (p 1 - c₁ 1) * dy = 0 := by linarith
    rcases hne with hdx | hdy
    · refine ⟨(p 1 - c₁ 1) / dx, ?_⟩
      ext i; fin_cases i
      · change p 0 = ((p 1 - c₁ 1) / dx) * v 0 + c₁ 0
        rw [hv0]; field_simp [hdx]; linarith
      · change p 1 = ((p 1 - c₁ 1) / dx) * v 1 + c₁ 1
        rw [hv1]; field_simp [hdx]; ring
    · refine ⟨-(p 0 - c₁ 0) / dy, ?_⟩
      ext i; fin_cases i
      · change p 0 = (-(p 0 - c₁ 0) / dy) * v 0 + c₁ 0
        rw [hv0]; field_simp [hdy]; ring
      · change p 1 = (-(p 0 - c₁ 0) / dy) * v 1 + c₁ 1
        rw [hv1]; field_simp [hdy]; linarith
  rw [collinear_iff_of_mem (Set.mem_insert c₁ _)]
  refine ⟨v, fun p hp ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hp with rfl | hp'
  · exact hline p h1
  · rcases Set.mem_insert_iff.mp hp' with rfl | hp''
    · exact hline p h2
    · rw [Set.mem_singleton_iff] at hp''
      subst hp''
      exact hline p h3

private lemma card_equidistant_le_two {P : Finset ℝ²} (hP : NonTrilinear (P : Set ℝ²))
    {a b : ℝ²} (hab : a ≠ b) :
    #(P.filter fun c ↦ dist c a = dist c b) ≤ 2 := by
  classical
  by_contra! hgt
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  rw [Finset.mem_filter] at hc₁ hc₂ hc₃
  exact hP hc₁.1 hc₂.1 hc₃.1 h12 h23 h13 (collinear_of_equidistant hab hc₁.2 hc₂.2 hc₃.2)

private lemma two_mul_distanceMultiplicity_le (P : Finset ℝ²) (u : ℝ) :
    2 * distanceMultiplicity P u ≤
      ∑ c ∈ P, #((P.erase c).filter fun q ↦ dist c q = u) := by
  classical
  have hcard :
      #(P.offDiag.filter fun pair ↦ dist pair.1 pair.2 = u) =
        ∑ c ∈ P, #(((P.erase c).filter fun q ↦ dist c q = u).image (c, ·)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨c, q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hc, hq, hne⟩, hd⟩
        exact ⟨c, hc, q, ⟨⟨hne.symm, hq⟩, hd⟩, rfl, rfl⟩
      · rintro ⟨c', hc', q', ⟨⟨hne, hq'⟩, hd⟩, rfl, rfl⟩
        exact ⟨⟨hc', hq', Ne.symm hne⟩, hd⟩
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨q₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  calc
    2 * distanceMultiplicity P u
        ≤ #(P.offDiag.filter fun pair ↦ dist pair.1 pair.2 = u) := Nat.mul_div_le _ 2
    _ = ∑ c ∈ P, #(((P.erase c).filter fun q ↦ dist c q = u).image (c, ·)) := hcard
    _ = ∑ c ∈ P, #((P.erase c).filter fun q ↦ dist c q = u) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)

private lemma sum_deg_sq_eq (P : Finset ℝ²) (c : ℝ²) (hc : c ∈ P) :
    ∑ u ∈ distanceSet P, #((P.erase c).filter fun q ↦ dist c q = u) ^ 2 =
      #(((P.erase c) ×ˢ (P.erase c)).filter fun ab ↦ dist c ab.1 = dist c ab.2) := by
  classical
  have hsq : ∀ u ∈ distanceSet P,
      #((P.erase c).filter fun q ↦ dist c q = u) ^ 2 =
        #(((P.erase c).filter fun q ↦ dist c q = u) ×ˢ
          ((P.erase c).filter fun q ↦ dist c q = u)) := fun u _ ↦ by
    rw [Finset.card_product, sq]
  rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
  · congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨u, _, ⟨⟨hac, ha⟩, hda⟩, ⟨⟨hbc, hb⟩, hdb⟩⟩
      exact ⟨⟨⟨hac, ha⟩, ⟨hbc, hb⟩⟩, hda.trans hdb.symm⟩
    · rintro ⟨⟨⟨hac, ha⟩, ⟨hbc, hb⟩⟩, hab⟩
      refine ⟨dist c a, ?_, ⟨⟨hac, ha⟩, rfl⟩, ⟨⟨hbc, hb⟩, hab.symm⟩⟩
      rw [distanceSet]
      exact Finset.mem_image.mpr ⟨(c, a), Finset.mem_offDiag.mpr ⟨hc, ha, hac.symm⟩, rfl⟩
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

private lemma sum_deg_sq_le_diag_add_offDiag (P : Finset ℝ²) (c : ℝ²) (hc : c ∈ P) :
    ∑ u ∈ distanceSet P, #((P.erase c).filter fun q ↦ dist c q = u) ^ 2 ≤
      #P + #(P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2) := by
  classical
  rw [sum_deg_sq_eq P c hc]
  let S := ((P.erase c) ×ˢ (P.erase c)).filter fun ab ↦ dist c ab.1 = dist c ab.2
  have hsub : S ⊆ (P.diag) ∪ (P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2) := by
    intro ⟨a, b⟩ hab
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hab
    rw [Finset.mem_union]
    by_cases h : a = b
    · left
      exact Finset.mem_diag.mpr ⟨hab.1.1.2, h⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hab.1.1.2, hab.1.2.2, h⟩, hab.2⟩
  calc
    #S ≤ #(P.diag ∪ (P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2)) :=
          Finset.card_le_card hsub
    _ ≤ #P.diag + #(P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2) :=
          Finset.card_union_le _ _
    _ = #P + #(P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2) := by
          rw [Finset.diag_card]

/--
Lefmann and Thiele [LeTh95] prove that
$$\sum_i f(u_i)^2 \ll n^3$$
under the weaker assumption that no three points are on a line.
-/
theorem erdos_94.variants.no_three_on_a_line : ∃ C > (0 : ℝ), ∀ P : Finset ℝ²,
    NonTrilinear (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ C * (P.card : ℝ) ^ 3 := by
  classical
  refine ⟨1, by norm_num, fun P hP ↦ ?_⟩
  let d : ℝ² → ℝ → ℕ := fun c u ↦ #((P.erase c).filter fun q ↦ dist c q = u)
  have hcs : ∀ u ∈ distanceSet P,
      4 * (distanceMultiplicity P u : ℝ) ^ 2 ≤
        (P.card : ℝ) * ∑ c ∈ P, (d c u : ℝ) ^ 2 := fun u _ ↦ by
    have h1 : (2 * distanceMultiplicity P u : ℝ) ≤ ∑ c ∈ P, (d c u : ℝ) := by
      exact_mod_cast two_mul_distanceMultiplicity_le P u
    have hsq : (2 * distanceMultiplicity P u : ℝ) ^ 2 ≤ (∑ c ∈ P, (d c u : ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 2 * distanceMultiplicity P u by positivity]
    have h2 : (∑ c ∈ P, (d c u : ℝ)) ^ 2 ≤ (P.card : ℝ) * ∑ c ∈ P, (d c u : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    linarith
  have hsum_cs :
      4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
        (P.card : ℝ) * ∑ c ∈ P, ∑ u ∈ distanceSet P, (d c u : ℝ) ^ 2 := by
    calc
      4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2
          = ∑ u ∈ distanceSet P, (4 * (distanceMultiplicity P u : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ u ∈ distanceSet P, ((P.card : ℝ) * ∑ c ∈ P, (d c u : ℝ) ^ 2) :=
            Finset.sum_le_sum hcs
      _ = (P.card : ℝ) * ∑ u ∈ distanceSet P, ∑ c ∈ P, (d c u : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (P.card : ℝ) * ∑ c ∈ P, ∑ u ∈ distanceSet P, (d c u : ℝ) ^ 2 := by
            rw [Finset.sum_comm]
  have hswap :
      ∑ c ∈ P, #(P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2) =
        ∑ ab ∈ P.offDiag, #(P.filter fun c ↦ dist c ab.1 = dist c ab.2) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hinner_nat :
      ∑ c ∈ P, ∑ u ∈ distanceSet P, d c u ^ 2 ≤ 3 * P.card ^ 2 := by
    calc
      ∑ c ∈ P, ∑ u ∈ distanceSet P, d c u ^ 2
          ≤ ∑ c ∈ P, (P.card + #(P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2)) :=
            Finset.sum_le_sum fun c hc ↦ sum_deg_sq_le_diag_add_offDiag P c hc
      _ = P.card * P.card + ∑ c ∈ P, #(P.offDiag.filter fun ab ↦ dist c ab.1 = dist c ab.2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = P.card ^ 2 + ∑ ab ∈ P.offDiag, #(P.filter fun c ↦ dist c ab.1 = dist c ab.2) := by
            rw [sq, hswap]
      _ ≤ P.card ^ 2 + ∑ _ab ∈ P.offDiag, 2 := by
            gcongr with ab hab
            exact card_equidistant_le_two hP (Finset.mem_offDiag.mp hab).2.2
      _ = P.card ^ 2 + P.offDiag.card * 2 := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.card ^ 2 + P.card ^ 2 * 2 := by
            gcongr
            rw [Finset.offDiag_card, sq]
            exact Nat.sub_le _ _
      _ = 3 * P.card ^ 2 := by ring
  have hinner :
      ∑ c ∈ P, ∑ u ∈ distanceSet P, (d c u : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 2 := by
    exact_mod_cast hinner_nat
  have hfinal :
      4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 3 := by
    calc
      4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2
          ≤ (P.card : ℝ) * ∑ c ∈ P, ∑ u ∈ distanceSet P, (d c u : ℝ) ^ 2 := hsum_cs
      _ ≤ (P.card : ℝ) * (3 * (P.card : ℝ) ^ 2) := by
            gcongr
      _ = 3 * (P.card : ℝ) ^ 3 := by ring
  have hnonneg : (0 : ℝ) ≤ (P.card : ℝ) ^ 3 := by positivity
  linarith

end Erdos94

#print axioms Erdos94.erdos_94.variants.no_three_on_a_line
