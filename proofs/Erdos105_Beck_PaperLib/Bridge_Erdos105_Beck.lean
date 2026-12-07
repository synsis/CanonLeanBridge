import PaperLib.Combinatorics.PlanarIncidence.Beck

/-!
# Bridge for `FormalConjectures/ErdosProblems/105.lean` (`beck_szemeredi_trotter`)

Closes `Erdos105.erdos_105.variants.beck_szemeredi_trotter` (**Beck 1983 / Szemerédi–Trotter
1983**): there exists $c > 0$ such that for any disjoint finite sets $A, B \subset \mathbb{R}^2$
with $|B| \le c |A|$ and $A$ not collinear, there is a line through two distinct points of $A$
avoiding all points of $B$.

Proved via `AffineSubspace.exists_line_or_planarPencilLines_ge_beck` from
`PaperLib.Combinatorics.PlanarIncidence.Beck` (built on Szemerédi–Trotter via Székely's Crossing
Lemma under standard Lean axioms).
-/

namespace BridgeErdos105

/-! ### Verbatim notation from `FormalConjecturesForMathlib/Geometry/2d.lean` -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry

private lemma line_eq_of_mem_of_finrank_one {L : AffineSubspace ℝ ℝ²}
    (hL : Module.finrank ℝ L.direction = 1) {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ, x, y] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ x y) hx).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hx hy)
  · rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy), hL]

namespace Erdos105

/-- Beck (1983) / Szemerédi–Trotter (1983): there exists $c > 0$ such that for disjoint finite
sets $A, B \subset \mathbb{R}^2$ with $|B| \le c |A|$ and $A$ not collinear, some line through
two distinct points of $A$ contains no point of $B$. -/
theorem erdos_105.variants.beck_szemeredi_trotter : ∃ c > (0 : ℝ),
    ∀ A B : Finset ℝ², Disjoint A B → (B.card : ℝ) ≤ c * A.card →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  classical
  refine ⟨AffineSubspace.beckConst / 2, by linarith [AffineSubspace.beckConst_pos], ?_⟩
  intro A B hdisj hBcard hnotcoll
  have hApos : 0 < (A.card : ℝ) := by
    by_contra h0
    have hA0 : A.card = 0 := by
      have : (A.card : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      exact_mod_cast this
    have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
    subst hAempty
    exact hnotcoll (by simp [collinear_empty])
  have hBlt : (B.card : ℝ) < AffineSubspace.beckConst * (A.card : ℝ) := by
    have hbc := AffineSubspace.beckConst_pos
    nlinarith
  have hpencil : ∃ p ∈ A, B.card < (AffineSubspace.planarPencilLines p A).card := by
    rcases AffineSubspace.exists_line_or_planarPencilLines_ge_beck A with
      ⟨ℓ, hℓ_dim, hℓ_inc⟩ | ⟨p, hpA, hp_pen⟩
    · have hnot_sub : ¬ ((A : Set ℝ²) ⊆ (ℓ : Set ℝ²)) := by
        intro hsub
        apply hnotcoll
        have hℓ_coll : Collinear ℝ (ℓ : Set ℝ²) := by
          rw [collinear_iff_finrank_le_one]
          have hle : vectorSpan ℝ (ℓ : Set ℝ²) ≤ ℓ.direction := by
            rw [← direction_affineSpan]
            exact AffineSubspace.direction_le (affineSpan_le.mpr Set.Subset.rfl)
          exact (Submodule.finrank_mono hle).trans (by omega)
        exact hℓ_coll.subset hsub
      obtain ⟨p, hpA, hp_not_ℓ⟩ := Set.not_subset.mp hnot_sub
      refine ⟨p, hpA, ?_⟩
      let Q := A.filter (fun q => q ∈ ℓ)
      have hQ_card : AffineSubspace.pointLineIncidences A {ℓ} = Q.card := by
        rw [AffineSubspace.pointLineIncidences_singleton_right]
      have hQ_gt : B.card < Q.card := by
        have : (B.card : ℝ) < (Q.card : ℝ) := by
          rw [← hQ_card]
          exact lt_of_lt_of_le hBlt hℓ_inc
        exact_mod_cast this
      have hQ_sub : Q.image (fun q => line[ℝ, p, q]) ⊆ AffineSubspace.planarPencilLines p A := by
        intro L hL
        rcases Finset.mem_image.mp hL with ⟨q, hqQ, rfl⟩
        have hqA : q ∈ A := (Finset.mem_filter.mp hqQ).1
        have hqℓ : q ∈ ℓ := (Finset.mem_filter.mp hqQ).2
        have hqp : q ≠ p := fun h => hp_not_ℓ (h ▸ hqℓ)
        have hmem_set : line[ℝ, p, q] ∈ (AffineSubspace.planarPencilLines p A : Set _) := by
          rw [AffineSubspace.planarPencilLines_def]
          exact ⟨q, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqp, hqA⟩), rfl⟩
        exact Finset.mem_coe.mp hmem_set
      have hQ_inj : Set.InjOn (fun q : ℝ² => line[ℝ, p, q]) (Q : Set ℝ²) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hq₁ℓ : q₁ ∈ ℓ := (Finset.mem_filter.mp hq₁).2
        have hq₂ℓ : q₂ ∈ ℓ := (Finset.mem_filter.mp hq₂).2
        by_contra hne
        have hℓ_eq : line[ℝ, q₁, q₂] = ℓ := line_eq_of_mem_of_finrank_one hℓ_dim hq₁ℓ hq₂ℓ hne
        have hq₁p : p ≠ q₁ := fun h => hp_not_ℓ (h ▸ hq₁ℓ)
        have hdim1 : Module.finrank ℝ (line[ℝ, p, q₁]).direction = 1 := by
          rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hq₁p)]
        have hq₁_in : q₁ ∈ line[ℝ, p, q₁] := right_mem_affineSpan_pair ℝ p q₁
        have hq₂_in : q₂ ∈ line[ℝ, p, q₁] := by
          dsimp only at heq
          rw [heq]
          exact right_mem_affineSpan_pair ℝ p q₂
        have hline_eq : line[ℝ, q₁, q₂] = line[ℝ, p, q₁] :=
          line_eq_of_mem_of_finrank_one hdim1 hq₁_in hq₂_in hne
        have hp_in : p ∈ ℓ := by
          rw [← hℓ_eq, hline_eq]
          exact left_mem_affineSpan_pair ℝ p q₁
        exact hp_not_ℓ hp_in
      have hle_pen : Q.card ≤ (AffineSubspace.planarPencilLines p A).card := by
        calc Q.card
            = (Q.image (fun q => line[ℝ, p, q])).card := (Finset.card_image_of_injOn hQ_inj).symm
          _ ≤ (AffineSubspace.planarPencilLines p A).card := Finset.card_le_card hQ_sub
      exact lt_of_lt_of_le hQ_gt hle_pen
    · refine ⟨p, hpA, ?_⟩
      exact_mod_cast lt_of_lt_of_le hBlt hp_pen
  obtain ⟨p, hpA, hcard_lt⟩ := hpencil
  let bad := B.image (fun b => line[ℝ, p, b])
  have hbad_lt : bad.card < (AffineSubspace.planarPencilLines p A).card :=
    lt_of_le_of_lt Finset.card_image_le hcard_lt
  obtain ⟨L, hL_pen, hL_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hL_set : L ∈ (AffineSubspace.planarPencilLines p A : Set _) := Finset.mem_coe.mpr hL_pen
  rw [AffineSubspace.planarPencilLines_def] at hL_set
  rcases hL_set with ⟨q, hq_er, rfl⟩
  have hqp : q ≠ p := (Finset.mem_erase.mp (Finset.mem_coe.mp hq_er)).1
  have hqA : q ∈ A := (Finset.mem_erase.mp (Finset.mem_coe.mp hq_er)).2
  refine ⟨p, hpA, q, hqA, hqp.symm, fun b hbB hbL => ?_⟩
  have hbp : p ≠ b := fun h => Finset.disjoint_left.mp hdisj hpA (h ▸ hbB)
  have hdimL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hqp.symm)]
  have hline_eq : line[ℝ, p, b] = line[ℝ, p, q] :=
    line_eq_of_mem_of_finrank_one hdimL (left_mem_affineSpan_pair ℝ p q) hbL hbp
  exact hL_not_bad (Finset.mem_image.mpr ⟨b, hbB, hline_eq⟩)

end Erdos105

end BridgeErdos105

#print axioms BridgeErdos105.Erdos105.erdos_105.variants.beck_szemeredi_trotter
