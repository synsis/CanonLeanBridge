import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos150.erdos_150.variants.seymour`

Target: `FormalConjectures/ErdosProblems/150.lean#L94`
(`Erdos150.erdos_150.variants.seymour`, `@[category research solved, AMS 5]`).

Proof (Seymour):
Consider the graph `seymourGraph m` on `3 * m + 2` vertices consisting of two terminals `s = 0`
and `t = 1` joined by `m` internally disjoint paths of length `4` (`s - a_k - b_k - c_k - t`).
Selecting one internal vertex from each path gives `3^m` distinct vertex sets `cutSet m f`.
Each `cutSet m f` disconnects `s` from `t` (proved by a 2-coloring `side` constant along every
surviving edge), and removing any vertex from `cutSet m f` restores a full path between `s` and `t`
while every surviving vertex stays connected to `s` or `t`, proving minimality.
-/

open SimpleGraph

namespace Erdos150

/-- Verbatim definition from `FormalConjectures/ErdosProblems/150.lean`. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- Verbatim definition from `FormalConjectures/ErdosProblems/150.lean`. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}

private def vS (m : ℕ) : Fin (3 * m + 2) := ⟨0, by omega⟩
private def vT (m : ℕ) : Fin (3 * m + 2) := ⟨1, by omega⟩
private def vA {m : ℕ} (k : Fin m) : Fin (3 * m + 2) := ⟨3 * k.1 + 2, by omega⟩
private def vB {m : ℕ} (k : Fin m) : Fin (3 * m + 2) := ⟨3 * k.1 + 3, by omega⟩
private def vC {m : ℕ} (k : Fin m) : Fin (3 * m + 2) := ⟨3 * k.1 + 4, by omega⟩

private def dirAdj (m : ℕ) (u v : Fin (3 * m + 2)) : Prop :=
  ∃ k : Fin m,
    (u = vS m ∧ v = vA k) ∨
    (u = vA k ∧ v = vB k) ∨
    (u = vB k ∧ v = vC k) ∨
    (u = vC k ∧ v = vT m)

private def seymourGraph (m : ℕ) : SimpleGraph (Fin (3 * m + 2)) where
  Adj u v := dirAdj m u v ∨ dirAdj m v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u hu => by
    have hdir : dirAdj m u u := hu.elim id id
    rcases hdir with ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have := congrArg Fin.val (h1.symm.trans h2)
      simp only [vS, vT, vA, vB, vC] at this
      omega⟩

private def cutVertex {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) : Fin (3 * m + 2) :=
  ⟨3 * k.1 + 2 + (f k).1, by have := (f k).2; omega⟩

private def cutSet (m : ℕ) (f : Fin m → Fin 3) : Set (Fin (3 * m + 2)) :=
  Set.range (cutVertex f)

private lemma cutSet_injective (m : ℕ) : Function.Injective (cutSet m) := by
  intro f g hfg
  ext k
  have hmem : cutVertex f k ∈ cutSet m g := hfg ▸ ⟨k, rfl⟩
  rcases hmem with ⟨k', hk'⟩
  have hval := congrArg Fin.val hk'
  simp only [cutVertex] at hval
  have hfk := (f k).2
  have hgk' := (g k').2
  have hk_eq : k = k' := Fin.ext (by omega)
  subst hk_eq
  omega

private lemma vS_not_mem_cutSet (m : ℕ) (f : Fin m → Fin 3) : vS m ∉ cutSet m f := by
  rintro ⟨k, hk⟩
  have hval := congrArg Fin.val hk
  simp only [cutVertex, vS] at hval
  omega

private lemma vT_not_mem_cutSet (m : ℕ) (f : Fin m → Fin 3) : vT m ∉ cutSet m f := by
  rintro ⟨k, hk⟩
  have hval := congrArg Fin.val hk
  simp only [cutVertex, vT] at hval
  omega

private lemma vA_mem_cutSet_iff {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) :
    vA k ∈ cutSet m f ↔ (f k).1 = 0 := by
  constructor
  · rintro ⟨k', hk'⟩
    have hval := congrArg Fin.val hk'
    simp only [cutVertex, vA] at hval
    have := (f k').2
    have hkk' : k' = k := Fin.ext (by omega)
    subst hkk'
    omega
  · intro h
    exact ⟨k, Fin.ext (by simp [cutVertex, vA, h])⟩

private lemma vB_mem_cutSet_iff {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) :
    vB k ∈ cutSet m f ↔ (f k).1 = 1 := by
  constructor
  · rintro ⟨k', hk'⟩
    have hval := congrArg Fin.val hk'
    simp only [cutVertex, vB] at hval
    have := (f k').2
    have hkk' : k' = k := Fin.ext (by omega)
    subst hkk'
    omega
  · intro h
    exact ⟨k, Fin.ext (by simp [cutVertex, vB, h])⟩

private lemma vC_mem_cutSet_iff {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) :
    vC k ∈ cutSet m f ↔ (f k).1 = 2 := by
  constructor
  · rintro ⟨k', hk'⟩
    have hval := congrArg Fin.val hk'
    simp only [cutVertex, vC] at hval
    have := (f k').2
    have hkk' : k' = k := Fin.ext (by omega)
    subst hkk'
    omega
  · intro h
    exact ⟨k, Fin.ext (by simp [cutVertex, vC, h])⟩

/-- 2-coloring of `Fin (3 * m + 2)` separating `s` from `t` outside `cutSet m f`. -/
private def side {m : ℕ} (f : Fin m → Fin 3) (u : Fin (3 * m + 2)) : Bool :=
  if h0 : u.1 = 0 then true
  else if h1 : u.1 = 1 then false
  else decide ((u.1 - 2) % 3 < (f ⟨(u.1 - 2) / 3, by have := u.2; omega⟩).1)

private lemma side_vS {m : ℕ} (f : Fin m → Fin 3) : side f (vS m) = true := by
  simp [side, vS]

private lemma side_vT {m : ℕ} (f : Fin m → Fin 3) : side f (vT m) = false := by
  simp [side, vT]

private lemma side_vA {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) :
    side f (vA k) = decide (0 < (f k).1) := by
  unfold side
  simp only [vA, show 3 * k.1 + 2 ≠ 0 by omega, show 3 * k.1 + 2 ≠ 1 by omega, ↓reduceDIte]
  have h1 : (3 * k.1 + 2 - 2) % 3 = 0 := by omega
  have h2 : (⟨(3 * k.1 + 2 - 2) / 3, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
  simp only [h1, h2]

private lemma side_vB {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) :
    side f (vB k) = decide (1 < (f k).1) := by
  unfold side
  simp only [vB, show 3 * k.1 + 3 ≠ 0 by omega, show 3 * k.1 + 3 ≠ 1 by omega, ↓reduceDIte]
  have h1 : (3 * k.1 + 3 - 2) % 3 = 1 := by omega
  have h2 : (⟨(3 * k.1 + 3 - 2) / 3, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
  simp only [h1, h2]

private lemma side_vC {m : ℕ} (f : Fin m → Fin 3) (k : Fin m) :
    side f (vC k) = decide (2 < (f k).1) := by
  unfold side
  simp only [vC, show 3 * k.1 + 4 ≠ 0 by omega, show 3 * k.1 + 4 ≠ 1 by omega, ↓reduceDIte]
  have h1 : (3 * k.1 + 4 - 2) % 3 = 2 := by omega
  have h2 : (⟨(3 * k.1 + 4 - 2) / 3, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
  simp only [h1, h2]

private lemma side_eq_of_dirAdj {m : ℕ} (f : Fin m → Fin 3) {u v : Fin (3 * m + 2)}
    (hu : u ∉ cutSet m f) (hv : v ∉ cutSet m f) (hadj : dirAdj m u v) :
    side f u = side f v := by
  rcases hadj with ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h0 : (f k).1 ≠ 0 := mt (vA_mem_cutSet_iff f k).mpr hv
    rw [side_vS, side_vA]
    simp [show 0 < (f k).1 by omega]
  · have h0 : (f k).1 ≠ 0 := mt (vA_mem_cutSet_iff f k).mpr hu
    have h1 : (f k).1 ≠ 1 := mt (vB_mem_cutSet_iff f k).mpr hv
    have h2 : (f k).1 = 2 := by have := (f k).2; omega
    rw [side_vA, side_vB, h2]
    decide
  · have h1 : (f k).1 ≠ 1 := mt (vB_mem_cutSet_iff f k).mpr hu
    have h2 : (f k).1 ≠ 2 := mt (vC_mem_cutSet_iff f k).mpr hv
    have h0 : (f k).1 = 0 := by have := (f k).2; omega
    rw [side_vB, side_vC, h0]
    decide
  · have h2 : (f k).1 ≠ 2 := mt (vC_mem_cutSet_iff f k).mpr hu
    have hlt := (f k).2
    rw [side_vC, side_vT]
    simp [show ¬ (2 < (f k).1) by omega]

private lemma cutSet_isMinimalCut (m : ℕ) (f : Fin m → Fin 3) :
    IsMinimalCut (seymourGraph m) (cutSet m f) := by
  constructor
  · -- Disconnection: `s` and `t` have different `side`, while edges in `(cutSet m f)ᶜ` preserve `side`.
    intro hconn
    have hreach : ((seymourGraph m).induce (cutSet m f)ᶜ).Reachable
        ⟨vS m, vS_not_mem_cutSet m f⟩ ⟨vT m, vT_not_mem_cutSet m f⟩ :=
      hconn _ _
    obtain ⟨w⟩ := hreach
    have hwalk_side : ∀ {x y : ((cutSet m f)ᶜ : Set (Fin (3 * m + 2)))},
        ((seymourGraph m).induce (cutSet m f)ᶜ).Walk x y → side f x.1 = side f y.1 := by
      intro x y p
      induction p with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        have hab : side f a.1 = side f b.1 := by
          rcases hadj with hdir | hdir
          · exact side_eq_of_dirAdj f a.2 b.2 hdir
          · exact (side_eq_of_dirAdj f b.2 a.2 hdir).symm
        exact hab.trans ih
    have hst : side f (vS m) = side f (vT m) := hwalk_side w
    rw [side_vS, side_vT] at hst
    exact Bool.noConfusion hst
  · -- Minimality: any proper subset `S ⊂ cutSet m f` leaves `G - S` preconnected.
    intro S hS
    obtain ⟨hSsub, hSne⟩ := ssubset_iff_subset_ne.mp hS
    have hex_miss : ∃ w ∈ cutSet m f, w ∉ S := by
      by_contra hall
      push Not at hall
      exact hSne (Set.Subset.antisymm hSsub hall)
    rcases hex_miss with ⟨_, ⟨k₀, rfl⟩, hk₀_notS⟩
    let H := (seymourGraph m).induce Sᶜ
    have hvS : vS m ∈ Sᶜ := fun h => vS_not_mem_cutSet m f (hSsub h)
    have hvT : vT m ∈ Sᶜ := fun h => vT_not_mem_cutSet m f (hSsub h)
    have hA₀ : vA k₀ ∈ Sᶜ := by
      intro h
      have h0 : (f k₀).1 = 0 := (vA_mem_cutSet_iff f k₀).mp (hSsub h)
      have heq : cutVertex f k₀ = vA k₀ := Fin.ext (by simp [cutVertex, vA, h0])
      exact hk₀_notS (heq ▸ h)
    have hB₀ : vB k₀ ∈ Sᶜ := by
      intro h
      have h1 : (f k₀).1 = 1 := (vB_mem_cutSet_iff f k₀).mp (hSsub h)
      have heq : cutVertex f k₀ = vB k₀ := Fin.ext (by simp [cutVertex, vB, h1])
      exact hk₀_notS (heq ▸ h)
    have hC₀ : vC k₀ ∈ Sᶜ := by
      intro h
      have h2 : (f k₀).1 = 2 := (vC_mem_cutSet_iff f k₀).mp (hSsub h)
      have heq : cutVertex f k₀ = vC k₀ := Fin.ext (by simp [cutVertex, vC, h2])
      exact hk₀_notS (heq ▸ h)
    have hST : H.Reachable ⟨vS m, hvS⟩ ⟨vT m, hvT⟩ := by
      have e1 : H.Adj ⟨vS m, hvS⟩ ⟨vA k₀, hA₀⟩ := Or.inl ⟨k₀, Or.inl ⟨rfl, rfl⟩⟩
      have e2 : H.Adj ⟨vA k₀, hA₀⟩ ⟨vB k₀, hB₀⟩ := Or.inl ⟨k₀, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      have e3 : H.Adj ⟨vB k₀, hB₀⟩ ⟨vC k₀, hC₀⟩ := Or.inl ⟨k₀, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have e4 : H.Adj ⟨vC k₀, hC₀⟩ ⟨vT m, hvT⟩ := Or.inl ⟨k₀, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      exact ((e1.reachable.trans e2.reachable).trans e3.reachable).trans e4.reachable
    -- Every vertex in Sᶜ is reachable from s.
    have hall_reach : ∀ u : (Sᶜ : Set (Fin (3 * m + 2))), H.Reachable ⟨vS m, hvS⟩ u := by
      rintro ⟨u, hu⟩
      by_cases hu0 : u.1 = 0
      · have : (⟨u, hu⟩ : (Sᶜ : Set (Fin (3 * m + 2)))) = ⟨vS m, hvS⟩ :=
          Subtype.ext (Fin.ext (by simp [vS, hu0]))
        rw [this]
      · by_cases hu1 : u.1 = 1
        · have : (⟨u, hu⟩ : (Sᶜ : Set (Fin (3 * m + 2)))) = ⟨vT m, hvT⟩ :=
            Subtype.ext (Fin.ext (by simp [vT, hu1]))
          rw [this]
          exact hST
        · let k : Fin m := ⟨(u.1 - 2) / 3, by omega⟩
          have hrem : (u.1 - 2) % 3 = 0 ∨ (u.1 - 2) % 3 = 1 ∨ (u.1 - 2) % 3 = 2 := by omega
          rcases hrem with hr0 | hr1 | hr2
          · have huA : u = vA k := Fin.ext (by simp [vA, k]; omega)
            have e : H.Adj ⟨vS m, hvS⟩ ⟨u, hu⟩ := by
              rw [show (⟨u, hu⟩ : (Sᶜ : Set _)) = ⟨vA k, huA ▸ hu⟩ from Subtype.ext huA]
              exact Or.inl ⟨k, Or.inl ⟨rfl, rfl⟩⟩
            exact e.reachable
          · have huB : u = vB k := Fin.ext (by simp [vB, k]; omega)
            by_cases hAk : vA k ∈ Sᶜ
            · have e1 : H.Adj ⟨vS m, hvS⟩ ⟨vA k, hAk⟩ := Or.inl ⟨k, Or.inl ⟨rfl, rfl⟩⟩
              have e2 : H.Adj ⟨vA k, hAk⟩ ⟨u, hu⟩ := by
                rw [show (⟨u, hu⟩ : (Sᶜ : Set _)) = ⟨vB k, huB ▸ hu⟩ from Subtype.ext huB]
                exact Or.inl ⟨k, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              exact e1.reachable.trans e2.reachable
            · have hAk_S : vA k ∈ S := Set.notMem_compl_iff.mp hAk
              have hfk0 : (f k).1 = 0 := (vA_mem_cutSet_iff f k).mp (hSsub hAk_S)
              have hCk : vC k ∈ Sᶜ := fun h => by
                have hfk2 : (f k).1 = 2 := (vC_mem_cutSet_iff f k).mp (hSsub h)
                omega
              have e1 : H.Adj ⟨vT m, hvT⟩ ⟨vC k, hCk⟩ := Or.inr ⟨k, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
              have e2 : H.Adj ⟨vC k, hCk⟩ ⟨u, hu⟩ := by
                rw [show (⟨u, hu⟩ : (Sᶜ : Set _)) = ⟨vB k, huB ▸ hu⟩ from Subtype.ext huB]
                exact Or.inr ⟨k, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
              exact (hST.trans e1.reachable).trans e2.reachable
          · have huC : u = vC k := Fin.ext (by simp [vC, k]; omega)
            have e : H.Adj ⟨vT m, hvT⟩ ⟨u, hu⟩ := by
              rw [show (⟨u, hu⟩ : (Sᶜ : Set _)) = ⟨vC k, huC ▸ hu⟩ from Subtype.ext huC]
              exact Or.inr ⟨k, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
            exact hST.trans e.reachable
    intro u v
    exact (hall_reach u).symm.trans (hall_reach v)

/--
Seymour observed that $c(3m+2)\geq 3^m$, as seen by the graph of $m$ independent paths of length
$4$ joining two vertices.
-/
theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  have hbdd : BddAbove {k | ∃ G : SimpleGraph (Fin (3 * m + 2)),
      {T : Set (Fin (3 * m + 2)) | IsMinimalCut G T}.ncard = k} := by
    refine ⟨Nat.card (Set (Fin (3 * m + 2))), ?_⟩
    rintro k ⟨G, rfl⟩
    calc {T : Set (Fin (3 * m + 2)) | IsMinimalCut G T}.ncard
        ≤ (Set.univ : Set (Set (Fin (3 * m + 2)))).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card (Set (Fin (3 * m + 2))) := Set.ncard_univ _
  have hmem : {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T}.ncard ∈
      {k | ∃ G : SimpleGraph (Fin (3 * m + 2)),
        {T : Set (Fin (3 * m + 2)) | IsMinimalCut G T}.ncard = k} :=
    ⟨seymourGraph m, rfl⟩
  have hle_sup : {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T}.ncard ≤
      maxMinimalCuts (3 * m + 2) := le_csSup hbdd hmem
  have hsub : Set.range (cutSet m) ⊆ {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T} := by
    rintro T ⟨f, rfl⟩
    exact cutSet_isMinimalCut m f
  have hcard_range : (Set.range (cutSet m)).ncard = 3 ^ m := by
    rw [Set.ncard_range_of_injective (cutSet_injective m)]
    simp [Fintype.card_fin]
  have hcard_le : 3 ^ m ≤ {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T}.ncard := by
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact le_trans hcard_le hle_sup

end Erdos150

#print axioms Erdos150.erdos_150.variants.seymour
