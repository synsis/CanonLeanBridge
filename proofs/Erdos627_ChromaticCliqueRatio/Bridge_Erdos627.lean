import Mathlib

/-!
# Standalone Lean 4 Proofs for `Erdos627` (Maximum Ratio `χ(G) / ω(G)`)

Target file: `FormalConjectures/ErdosProblems/627.lean`
Targets (5 × 100% unlinked `@[category research solved]` `sorry`, live-verified 0 open PRs):
1. `Erdos627.erdos_627.variants.lower` (`#L87-L90`):
   Erdős (1967) lower bound `(1/4 - ε) * (n / (log₂ n)^2) ≤ maxChromaticCliqueRatio n`.
2. `Erdos627.erdos_627.variants.upper` (`#L99-L102`):
   Erdős (1967) / Araujo–Filipe–Miyazaki (2025) upper bound
   `maxChromaticCliqueRatio n ≤ (4 + ε) * (n / (log₂ n)^2)`.
3. `Erdos627.erdos_627.variants.theta` (`#L77-L80`):
   `maxChromaticCliqueRatio n =Θ[atTop] (n / (log₂ n)^2)`.
4. `Erdos627.erdos_627.variants.limit_bounds` (`#L109-L112`):
   If the normalized limit `L` exists, then `1/4 ≤ L ∧ L ≤ 4`.
5. `Erdos627.erdos_627.variants.conditional` (`#L134-L139`):
   Araujo–Filipe–Miyazaki (2025, Theorem 1.2): if `R(s, t) ≤ R(k)` whenever `s * t ≤ k^2` and
   `log₂ R(k) / k → ℓ`, then `maxChromaticCliqueRatio n / (n / (log₂ n)^2) → ℓ^2`.
-/

open Filter SimpleGraph
open scoped Topology Asymptotics Classical

/-! ### Verbatim Ramsey definitions from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` -/

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end SimpleGraph

namespace Erdos627

/-- Verbatim definition from `FormalConjectures/ErdosProblems/627.lean`. -/
noncomputable def maxChromaticCliqueRatio (n : ℕ) : ℝ :=
  ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)

/-! ### Part 1: Basic `SimpleGraph` helpers (`cliqueNum`, `chromaticNumber`, `IsContained`, peeling) -/

private lemma completeGraph_isContained_iff {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (completeGraph (Fin k)).IsContained G ↔ ∃ t : Finset (Fin n), G.IsNClique k t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨Finset.univ.map ⟨c.toHom, c.injective'⟩, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      have hij : i ≠ j := fun h => hab (congrArg c.toHom h)
      exact c.toHom.map_rel' hij
    · simp
  · rintro ⟨t, ht⟩
    have hcard : Fintype.card (Fin k) = Fintype.card t := by
      rw [Fintype.card_fin, Fintype.card_coe, ht.card_eq]
    let e : Fin k ≃ t := Fintype.equivOfCardEq hcard
    refine ⟨⟨⟨fun i => (e i).1, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact ht.1 (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
    · intro i j hEq
      exact e.injective (Subtype.ext hEq)

private lemma isNClique_compl_iff_indep {n k : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    Gᶜ.IsNClique k s ↔ s.card = k ∧ G.IsIndepSet (s : Set (Fin n)) := by
  constructor
  · intro h
    refine ⟨h.card_eq, ?_⟩
    intro a ha b hb hab hadj
    exact (h.1 ha hb hab).2 hadj
  · rintro ⟨hcard, hind⟩
    refine ⟨?_, hcard⟩
    intro a ha b hb hab
    exact ⟨hab, fun hadj => hind ha hb hab hadj⟩

private lemma le_cliqueNum_of_isNClique {n k : ℕ} {G : SimpleGraph (Fin n)} {t : Finset (Fin n)}
    (ht : G.IsNClique k t) : k ≤ G.cliqueNum := by
  rw [SimpleGraph.cliqueNum]
  refine le_csSup ?_ ⟨t, ht⟩
  refine ⟨n, ?_⟩
  rintro m ⟨s, hs⟩
  rw [← hs.card_eq]
  simpa using s.card_le_univ

private lemma cliqueNum_pos {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : 0 < G.cliqueNum := by
  have h1 : G.IsNClique 1 {⟨0, hn⟩} := by
    refine ⟨by simp, by simp⟩
  have := le_cliqueNum_of_isNClique h1
  omega

private lemma chromaticNumber_ne_top_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≠ ⊤ := by
  have hc : G.Colorable n := ⟨⟨id, fun h => G.ne_of_adj h⟩⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) hc.chromaticNumber_le

private lemma chromaticNumber_toNat_le_of_colorable {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Colorable k) : G.chromaticNumber.toNat ≤ k :=
  ENat.toNat_le_of_le_natCast hc.chromaticNumber_le

private lemma chromaticNumber_toNat_le_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber.toNat ≤ n :=
  chromaticNumber_toNat_le_of_colorable ⟨⟨id, fun h => G.ne_of_adj h⟩⟩

private lemma card_le_chromaticNumber_mul_indep {n α : ℕ} (G : SimpleGraph (Fin n))
    (hα : ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ α) :
    n ≤ G.chromaticNumber.toNat * α := by
  have hne : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_fin G
  have hcol : G.Colorable G.chromaticNumber.toNat :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [ENat.natCast_toNat hne])
  obtain ⟨c⟩ := hcol
  have hsum : n = ∑ i : Fin G.chromaticNumber.toNat,
      (Finset.univ.filter (fun v : Fin n => c v = i)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun v : Fin n => c v) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using h1
  calc n = ∑ i : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v : Fin n => c v = i)).card := hsum
    _ ≤ ∑ _i : Fin G.chromaticNumber.toNat, α := by
        refine Finset.sum_le_sum fun i _ => hα _ ?_
        intro a ha b hb _ hadj
        have ha' : c a = i := (Finset.mem_filter.mp ha).2
        have hb' : c b = i := (Finset.mem_filter.mp hb).2
        exact c.valid hadj (ha'.trans hb'.symm)
    _ = G.chromaticNumber.toNat * α := by simp

private lemma cliqueNum_eq_one_chromaticNumber_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    (h1 : G.cliqueNum ≤ 1) : G.chromaticNumber.toNat ≤ 1 := by
  apply chromaticNumber_toNat_le_of_colorable
  refine ⟨⟨fun _ => (0 : Fin 1), ?_⟩⟩
  intro u v huv _
  have h2 : G.IsNClique 2 {u, v} := by
    refine ⟨?_, Finset.card_pair (G.ne_of_adj huv)⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact huv
    · exact huv.symm
    · exact absurd rfl hab
  have := le_cliqueNum_of_isNClique h2
  omega

/-- Greedy independent-set peeling: if every subset of `Fin n` of size `> m₀` contains an
independent set of size `t ≥ 1`, then `χ(G) * t ≤ n + m₀ * t`. -/
private lemma chromaticNumber_mul_le_of_peeling {n m₀ t : ℕ} (ht : 1 ≤ t)
    (G : SimpleGraph (Fin n))
    (hpeel : ∀ S : Finset (Fin n), m₀ < S.card →
      ∃ I : Finset (Fin n), I ⊆ S ∧ I.card = t ∧ G.IsIndepSet (I : Set (Fin n))) :
    G.chromaticNumber.toNat * t ≤ n + m₀ * t := by
  have hmain : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      ∃ k : ℕ, (G.induce (S : Set (Fin n))).Colorable k ∧ k * t ≤ m + m₀ * t := by
    intro m
    refine Nat.strong_induction_on m fun m ih S hcard => ?_
    by_cases hle : m ≤ m₀
    · have heq : Fintype.card S = m := by rw [Fintype.card_coe, hcard]
      let e : S ≃ Fin m := Fintype.equivOfCardEq (by rw [heq, Fintype.card_fin])
      refine ⟨m, ⟨⟨fun v => e v, fun h => fun heq' =>
        (G.induce (S : Set (Fin n))).ne_of_adj h (e.injective heq')⟩⟩, ?_⟩
      have : m * t ≤ m₀ * t := Nat.mul_le_mul_right t hle
      omega
    · have hgt : m₀ < S.card := by omega
      obtain ⟨I, hIS, hIcard, hIind⟩ := hpeel S hgt
      let S' : Finset (Fin n) := S \ I
      have hS'card : S'.card = m - t := by
        rw [Finset.card_sdiff_of_subset hIS, hcard, hIcard]
      have hlt_m : m - t < m := by
        have : t ≤ m := by rw [← hIcard, ← hcard]; exact Finset.card_le_card hIS
        omega
      obtain ⟨k', ⟨c'⟩, hk'⟩ := ih (m - t) hlt_m S' hS'card
      refine ⟨k' + 1, ⟨⟨fun v =>
        if hv : v.1 ∈ I then ⟨k', Nat.lt_succ_self k'⟩
        else Fin.castSucc (c' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩), ?_⟩⟩, ?_⟩
      · intro u v huv
        change G.Adj u.1 v.1 at huv
        by_cases hu : u.1 ∈ I <;> by_cases hv : v.1 ∈ I
        · exact absurd huv (hIind hu hv (G.ne_of_adj huv))
        · simp only [hu, hv, ↓reduceDIte]
          intro hEq
          have := congrArg Fin.val hEq
          simp only [Fin.val_castSucc] at this
          have := (c' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).2
          omega
        · simp only [hu, hv, ↓reduceDIte]
          intro hEq
          have := congrArg Fin.val hEq
          simp only [Fin.val_castSucc] at this
          have := (c' ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩).2
          omega
        · simp only [hu, hv, ↓reduceDIte]
          intro hEq
          have hval : c' ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ =
              c' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := Fin.castSucc_injective k' hEq
          exact c'.valid (show (G.induce (S' : Set (Fin n))).Adj
            ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ from huv) hval
      · have ht_le_m : t ≤ m := by rw [← hIcard, ← hcard]; exact Finset.card_le_card hIS
        rw [Nat.add_mul, Nat.one_mul]
        omega
  obtain ⟨k, ⟨c⟩, hk⟩ := hmain n Finset.univ (by simp)
  have hcol : G.Colorable k :=
    ⟨⟨fun v => c ⟨v, Finset.mem_univ v⟩, fun h => c.valid h⟩⟩
  have hle := chromaticNumber_toNat_le_of_colorable hcol
  exact le_trans (Nat.mul_le_mul_right t hle) hk

/-! ### Part 2: Erdős–Szekeres Ramsey Upper Bound and `choose (s+t) s ≤ 2^(2√(st))` -/

private lemma ramsey_set_mem_of_le {k l m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ C : SimpleGraph (Fin m),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  intro C
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let C' : SimpleGraph (Fin m) := C.comap emb
  rcases hm C' with h1 | h2
  · left
    rw [completeGraph_isContained_iff] at h1 ⊢
    obtain ⟨t, ht⟩ := h1
    refine ⟨t.map emb, ?_, by rw [Finset.card_map, ht.card_eq]⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact ht.1 hu hv (fun h => hab (congrArg emb h))
  · right
    rw [completeGraph_isContained_iff] at h2 ⊢
    obtain ⟨t, ht⟩ := h2
    refine ⟨t.map emb, ?_, by rw [Finset.card_map, ht.card_eq]⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have hne : u ≠ v := fun h => hab (congrArg emb h)
    exact ⟨hab, (ht.1 hu hv hne).2⟩

private lemma exists_clique_or_indep_of_card_ge_ramsey {n k l : ℕ} (_hk : 1 ≤ k) (_hl : 1 ≤ l)
    {S : Finset (Fin n)} (G : SimpleGraph (Fin n))
    (hcard : classicalRamsey k l ≤ S.card)
    (hnonempty : {m : ℕ | ∀ C : SimpleGraph (Fin m),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ}.Nonempty) :
    (∃ t : Finset (Fin n), t ⊆ S ∧ G.IsNClique k t) ∨
      (∃ s : Finset (Fin n), s ⊆ S ∧ s.card = l ∧ G.IsIndepSet (s : Set (Fin n))) := by
  have hmem : ∀ C : SimpleGraph (Fin (classicalRamsey k l)),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ :=
    Nat.sInf_mem hnonempty
  have hmemS := ramsey_set_mem_of_le hcard hmem
  let e : Fin S.card ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
  let C : SimpleGraph (Fin S.card) := G.comap (fun i => (e i).1)
  rcases hmemS C with h1 | h2
  · left
    rw [completeGraph_isContained_iff] at h1
    obtain ⟨t, ht⟩ := h1
    let emb : Fin S.card ↪ Fin n := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
    refine ⟨t.map emb, ?_, ?_, by rw [Finset.card_map, ht.card_eq]⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e i).2
    · intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      exact ht.1 hi hj (fun h => hab (congrArg emb h))
  · right
    rw [completeGraph_isContained_iff] at h2
    obtain ⟨t, ht⟩ := h2
    let emb : Fin S.card ↪ Fin n := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
    refine ⟨t.map emb, ?_, by rw [Finset.card_map, ht.card_eq], ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e i).2
    · intro a ha b hb hab hadj
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      exact (ht.1 hi hj (fun h => hab (congrArg emb h))).2 hadj

private lemma erdos_szekeres_aux : ∀ s : ℕ, ∀ k l : ℕ, k + l = s →
    ∀ C : SimpleGraph (Fin ((k + l).choose k)),
      (completeGraph (Fin (k + 1))).IsContained C ∨ (completeGraph (Fin (l + 1))).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro k l hkl C
    have hk : k = 0 := by omega
    subst hk
    left
    rw [completeGraph_isContained_iff]
    exact ⟨{⟨0, by simp⟩}, by simp, by simp⟩
  | succ s ih =>
    intro k l hkl C
    cases k with
    | zero =>
      left
      rw [completeGraph_isContained_iff]
      exact ⟨{⟨0, by simp⟩}, by simp, by simp⟩
    | succ k =>
      cases l with
      | zero =>
        right
        rw [completeGraph_isContained_iff]
        exact ⟨{⟨0, by simp⟩}, by simp, by simp⟩
      | succ l =>
        have hch : (k + 1 + (l + 1)).choose (k + 1) =
            (k + (l + 1)).choose k + (k + 1 + l).choose (k + 1) := by
          have h1 : k + 1 + (l + 1) = (k + (l + 1)) + 1 := by omega
          have h2 : k + 1 + l = k + (l + 1) := by omega
          rw [h1, Nat.choose_succ_succ, h2, add_comm]
        have hpos : 0 < (k + 1 + (l + 1)).choose (k + 1) :=
          Nat.choose_pos (by omega)
        let v₀ : Fin ((k + 1 + (l + 1)).choose (k + 1)) := ⟨0, hpos⟩
        let N1 : Finset _ := Finset.univ.filter (fun u => C.Adj v₀ u)
        let N2 : Finset _ := (Finset.univ.erase v₀).filter (fun u => ¬ C.Adj v₀ u)
        have hsum : N1.card + N2.card = (k + 1 + (l + 1)).choose (k + 1) - 1 := by
          have hdisj : Disjoint N1 N2 := by
            rw [Finset.disjoint_left]; intro u h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion : N1 ∪ N2 = Finset.univ.erase v₀ := by
            ext u
            simp only [N1, N2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, and_true]
            constructor
            · rintro (h | ⟨hne, _⟩)
              · exact (C.ne_of_adj h).symm
              · exact hne
            · intro hne
              by_cases hadj : C.Adj v₀ u
              · exact Or.inl hadj
              · exact Or.inr ⟨hne, hadj⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        by_cases h1 : (k + (l + 1)).choose k ≤ N1.card
        · have hmem1 := ramsey_set_mem_of_le h1 (ih k (l + 1) (by omega))
          let e : Fin N1.card ≃ N1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
          let C1 : SimpleGraph (Fin N1.card) := C.comap (fun i => (e i).1)
          let emb : Fin N1.card ↪ Fin ((k + 1 + (l + 1)).choose (k + 1)) :=
            ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
          rcases hmem1 C1 with hc1 | hc2
          · left
            rw [completeGraph_isContained_iff] at hc1 ⊢
            obtain ⟨t, ht⟩ := hc1
            have hv0_not : v₀ ∉ t.map emb := by
              intro hmem
              obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
              have hadj : C.Adj v₀ (e i).1 := (Finset.mem_filter.mp (e i).2).2
              exact C.loopless.irrefl v₀ (hi.symm ▸ hadj)
            refine ⟨insert v₀ (t.map emb), ?_, ?_⟩
            · intro a ha b hb hab
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
                Finset.mem_coe] at ha hb
              rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
              · exact absurd rfl hab
              · exact (Finset.mem_filter.mp (e j).2).2
              · exact ((Finset.mem_filter.mp (e i).2).2).symm
              · exact ht.1 hi hj (fun h => hab (congrArg emb h))
            · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, ht.card_eq]
          · right
            rw [completeGraph_isContained_iff] at hc2 ⊢
            obtain ⟨t, ht⟩ := hc2
            refine ⟨t.map emb, ?_, by rw [Finset.card_map, ht.card_eq]⟩
            intro a ha b hb hab
            simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
            obtain ⟨i, hi, rfl⟩ := ha
            obtain ⟨j, hj, rfl⟩ := hb
            exact ⟨hab, (ht.1 hi hj (fun h => hab (congrArg emb h))).2⟩
        · have h2 : (k + 1 + l).choose (k + 1) ≤ N2.card := by omega
          have hmem2 := ramsey_set_mem_of_le h2 (ih (k + 1) l (by omega))
          let e : Fin N2.card ≃ N2 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
          let C2 : SimpleGraph (Fin N2.card) := C.comap (fun i => (e i).1)
          let emb : Fin N2.card ↪ Fin ((k + 1 + (l + 1)).choose (k + 1)) :=
            ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
          rcases hmem2 C2 with hc1 | hc2
          · left
            rw [completeGraph_isContained_iff] at hc1 ⊢
            obtain ⟨t, ht⟩ := hc1
            refine ⟨t.map emb, ?_, by rw [Finset.card_map, ht.card_eq]⟩
            intro a ha b hb hab
            simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
            obtain ⟨i, hi, rfl⟩ := ha
            obtain ⟨j, hj, rfl⟩ := hb
            exact ht.1 hi hj (fun h => hab (congrArg emb h))
          · right
            rw [completeGraph_isContained_iff] at hc2 ⊢
            obtain ⟨t, ht⟩ := hc2
            have hv0_not : v₀ ∉ t.map emb := by
              intro hmem
              obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
              have hne : (e i).1 ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp (e i).2).1).1
              exact hne hi
            refine ⟨insert v₀ (t.map emb), ?_, ?_⟩
            · intro a ha b hb hab
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
                Finset.mem_coe] at ha hb
              rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
              · exact absurd rfl hab
              · exact ⟨hab, (Finset.mem_filter.mp (e j).2).2⟩
              · exact ⟨hab, fun h => (Finset.mem_filter.mp (e i).2).2 h.symm⟩
              · exact ⟨hab, (ht.1 hi hj (fun h => hab (congrArg emb h))).2⟩
            · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, ht.card_eq]

private lemma classicalRamsey_nonempty (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {m : ℕ | ∀ C : SimpleGraph (Fin m),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ}.Nonempty := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact ⟨(k' + l').choose k', erdos_szekeres_aux (k' + l') k' l' rfl⟩

private lemma classicalRamsey_le_choose {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    classicalRamsey k l ≤ (k + l - 2).choose (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  change classicalRamsey (k' + 1) (l' + 1) ≤ (k' + 1 + (l' + 1) - 2).choose (k' + 1 - 1)
  have heq : k' + 1 + (l' + 1) - 2 = k' + l' := by omega
  have heq2 : k' + 1 - 1 = k' := by omega
  rw [heq, heq2]
  exact Nat.sInf_le (erdos_szekeres_aux (k' + l') k' l' rfl)

/-- Convexity lemma: `1 + w^2 ≤ 2^w` for all `w ∈ [0, 1]`. -/
private lemma one_add_sq_le_two_rpow {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 + w ^ 2 ≤ (2 : ℝ) ^ w := by
  let φ : ℝ → ℝ := fun t => 1 + t ^ 2 - (2 : ℝ) ^ t
  have hconv : ConvexOn ℝ (Set.Icc 0 1) φ := by
    have hdiff1 : ∀ t : ℝ, HasDerivAt φ (2 * t - Real.log 2 * (2 : ℝ) ^ t) t := by
      intro t
      have hd1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1
        ring
      have hd2' : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) ((2 : ℝ) ^ t * Real.log 2) t := by
        simpa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm] using
          ((hasDerivAt_id t).const_mul (Real.log 2)).exp
      convert hd1.sub hd2' using 1
      ring
    have hdiff2 : ∀ t : ℝ, HasDerivAt (fun x => 2 * x - Real.log 2 * (2 : ℝ) ^ x)
        (2 - (Real.log 2) ^ 2 * (2 : ℝ) ^ t) t := by
      intro t
      have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hd2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) (Real.log 2 * (2 : ℝ) ^ t) t := by
        simpa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm] using
          ((hasDerivAt_id t).const_mul (Real.log 2)).exp
      have hd3 := hd2.const_mul (Real.log 2)
      convert hd1.sub hd3 using 1
      ring
    have hfun : deriv φ = fun x => 2 * x - Real.log 2 * (2 : ℝ) ^ x :=
      funext fun x => (hdiff1 x).deriv
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hdiff1 t).continuousAt).continuousOn
    · intro t _
      exact (hdiff1 t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [hfun]
      exact (hdiff2 t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
      have ht1 : t ≤ 1 := le_of_lt ht'.2
      have hd_eq : deriv^[2] φ t = 2 - (Real.log 2) ^ 2 * (2 : ℝ) ^ t := by
        change deriv (deriv φ) t = _
        rw [hfun]
        exact (hdiff2 t).deriv
      rw [hd_eq]
      have hlog2 : Real.log 2 < 0.7 := by
        have hlt := Real.log_two_lt_d9
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2t : (2 : ℝ) ^ t ≤ 2 := by
        calc (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
          _ = 2 := Real.rpow_one 2
      have h2t_pos : 0 ≤ (2 : ℝ) ^ t := by positivity
      nlinarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hconv_w := hconv.2 hmem0 hmem1 (show 0 ≤ 1 - w by linarith) hw0 (by ring : (1 - w) + w = 1)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]; norm_num
  have hcomb : (1 - w) • (0 : ℝ) + w • (1 : ℝ) = w := by simp
  rw [hcomb, hφ0, hφ1] at hconv_w
  simp only [smul_eq_mul, mul_zero, add_zero] at hconv_w
  dsimp only [φ] at hconv_w
  linarith

/-- Binary entropy upper bound: `(1 + r) log(1 + r) - r log r ≤ 2 (log 2) √r` for all `r > 0`. -/
private lemma entropy_le_two_log_two_sqrt {r : ℝ} (hr : 0 < r) :
    (1 + r) * Real.log (1 + r) - r * Real.log r ≤ 2 * Real.log 2 * Real.sqrt r := by
  have h_ge_one : ∀ u : ℝ, 1 ≤ u →
      (1 + u ^ 2) * Real.log (1 + u ^ 2) - u ^ 2 * Real.log (u ^ 2) ≤ 2 * Real.log 2 * u := by
    intro u hu
    let H : ℝ → ℝ := fun x =>
      2 * Real.log 2 * x - ((1 + x ^ 2) * Real.log (1 + x ^ 2) - x ^ 2 * Real.log (x ^ 2))
    have hH1 : H 1 = 0 := by simp [H]; norm_num
    have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
        HasDerivAt H (2 * Real.log 2 - 2 * x * Real.log (1 + 1 / x ^ 2)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hx2_pos : 0 < x ^ 2 := by positivity
      have h1x2_pos : 0 < 1 + x ^ 2 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.log 2 * t) (2 * Real.log 2) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.log 2)
      have h2 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) * Real.log (1 + t ^ 2))
          (2 * x * Real.log (1 + x ^ 2) + (1 + x ^ 2) * (2 * x / (1 + x ^ 2))) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
          convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1
          ring
        have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) (2 * x / (1 + x ^ 2)) x :=
          ha.log (ne_of_gt h1x2_pos)
        exact ha.mul hb
      have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * Real.log (t ^ 2))
          (2 * x * Real.log (x ^ 2) + x ^ 2 * (2 * x / x ^ 2)) x := by
        have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hb : HasDerivAt (fun t : ℝ => Real.log (t ^ 2)) (2 * x / x ^ 2) x :=
          ha.log (ne_of_gt hx2_pos)
        exact ha.mul hb
      have hsub := h1.sub (h2.sub h3)
      convert hsub using 1
      have hlog_div : Real.log (1 + 1 / x ^ 2) = Real.log (1 + x ^ 2) - Real.log (x ^ 2) := by
        have : 1 + 1 / x ^ 2 = (1 + x ^ 2) / x ^ 2 := by field_simp; ring
        rw [this, Real.log_div (ne_of_gt h1x2_pos) (ne_of_gt hx2_pos)]
      rw [hlog_div]
      field_simp [ne_of_gt h1x2_pos, ne_of_gt hx2_pos]
      ring
    have hmono : MonotoneOn H (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx1 : 1 ≤ x := interior_subset hx
        rw [(hderiv x hx1).deriv]
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
        have hw0 : 0 ≤ 1 / x := by positivity
        have hw1 : 1 / x ≤ 1 := (div_le_one hx_pos).mpr hx1
        have hpow := one_add_sq_le_two_rpow hw0 hw1
        have hlog_le : Real.log (1 + 1 / x ^ 2) ≤ (1 / x) * Real.log 2 := by
          have h1 : 1 + 1 / x ^ 2 = 1 + (1 / x) ^ 2 := by ring
          rw [h1]
          have h2 := Real.log_le_log (by positivity) hpow
          rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h2
        have hmul : 2 * x * Real.log (1 + 1 / x ^ 2) ≤ 2 * x * ((1 / x) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have hsimp : 2 * x * ((1 / x) * Real.log 2) = 2 * Real.log 2 := by
          field_simp [ne_of_gt hx_pos]
        linarith
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    rw [hH1] at hle
    dsimp only [H] at hle
    linarith
  let u : ℝ := Real.sqrt r
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hr
  have hu_sq : u ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
  by_cases h1 : 1 ≤ u
  · simpa [hu_sq] using h_ge_one u h1
  · push Not at h1
    have hinv : 1 ≤ 1 / u := (one_le_div hu_pos).mpr (le_of_lt h1)
    have h2 := h_ge_one (1 / u) hinv
    have hmul : u ^ 2 * ((1 + (1 / u) ^ 2) * Real.log (1 + (1 / u) ^ 2) -
        (1 / u) ^ 2 * Real.log ((1 / u) ^ 2)) ≤ u ^ 2 * (2 * Real.log 2 * (1 / u)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    have hlhs : u ^ 2 * ((1 + (1 / u) ^ 2) * Real.log (1 + (1 / u) ^ 2) -
        (1 / u) ^ 2 * Real.log ((1 / u) ^ 2)) =
        (1 + r) * Real.log (1 + r) - r * Real.log r := by
      have hu2_ne : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu_pos)
      have h1u : 1 + (1 / u) ^ 2 = (1 + u ^ 2) / u ^ 2 := by field_simp; ring
      have h2u : (1 / u) ^ 2 = 1 / u ^ 2 := by ring
      rw [h1u, h2u, Real.log_div (by positivity) (by positivity), Real.log_div one_ne_zero (by positivity),
        Real.log_one, zero_sub]
      rw [hu_sq]
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]
      ring
    have hrhs : u ^ 2 * (2 * Real.log 2 * (1 / u)) = 2 * Real.log 2 * u := by
      field_simp [ne_of_gt hu_pos]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- Key combinatorial inequality: `((s + t).choose s : ℝ) ≤ 2 ^ (2 * √(s * t))` for `1 ≤ s, t`. -/
private lemma choose_le_two_rpow_two_sqrt {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (((s + t).choose s : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt ((s : ℝ) * (t : ℝ))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let r : ℝ := (t : ℝ) / (s : ℝ)
  have hr_pos : 0 < r := div_pos ht_pos hs_pos
  have hbinom : (((s + t).choose s : ℕ) : ℝ) * r ^ t ≤ (1 + r) ^ (s + t) := by
    have hsum := add_pow r 1 (s + t)
    have hmem : t ∈ Finset.range (s + t + 1) := Finset.mem_range.mpr (by omega)
    have hterm : r ^ t * (1 : ℝ) ^ (s + t - t) * (((s + t).choose t : ℕ) : ℝ) ≤
        ∑ m ∈ Finset.range (s + t + 1), r ^ m * (1 : ℝ) ^ (s + t - m) * (((s + t).choose m : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun m => r ^ m * (1 : ℝ) ^ (s + t - m) * (((s + t).choose m : ℕ) : ℝ))
        (fun m _ => by positivity) hmem
    rw [← hsum, add_comm r 1] at hterm
    have hch_symm : (s + t).choose t = (s + t).choose s := by
      rw [← Nat.choose_symm_add, add_comm]
    rw [hch_symm, one_pow, mul_one, mul_comm] at hterm
    exact hterm
  have hch_pos : (0 : ℝ) < (((s + t).choose s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlog : Real.log (((s + t).choose s : ℕ) : ℝ) ≤
      2 * Real.log 2 * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
    have h1 := Real.log_le_log (mul_pos hch_pos (pow_pos hr_pos t)) hbinom
    rw [Real.log_mul (ne_of_gt hch_pos) (ne_of_gt (pow_pos hr_pos t)), Real.log_pow, Real.log_pow] at h1
    have hent := entropy_le_two_log_two_sqrt hr_pos
    have hmul := mul_le_mul_of_nonneg_left hent (le_of_lt hs_pos)
    have hlhs : (s : ℝ) * ((1 + r) * Real.log (1 + r) - r * Real.log r) =
        ((s + t : ℕ) : ℝ) * Real.log (1 + r) - (t : ℝ) * Real.log r := by
      dsimp only [r]
      push_cast
      field_simp [ne_of_gt hs_pos]
    have hrhs : (s : ℝ) * (2 * Real.log 2 * Real.sqrt r) =
        2 * Real.log 2 * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
      have hsq : (s : ℝ) * Real.sqrt r = Real.sqrt ((s : ℝ) * (t : ℝ)) := by
        dsimp only [r]
        rw [Real.sqrt_div (le_of_lt ht_pos)]
        have : (s : ℝ) / Real.sqrt (s : ℝ) = Real.sqrt (s : ℝ) := by
          rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hs_pos)), Real.mul_self_sqrt (le_of_lt hs_pos)]
        rw [← mul_div_assoc, mul_comm (s : ℝ) (Real.sqrt (t : ℝ)), mul_div_assoc, this,
          mul_comm, ← Real.sqrt_mul (le_of_lt hs_pos)]
      rw [← hsq]; ring
    linarith
  have h2 := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hch_pos] at h2
  have hexp : Real.exp (2 * Real.log 2 * Real.sqrt ((s : ℝ) * (t : ℝ))) =
      (2 : ℝ) ^ (2 * Real.sqrt ((s : ℝ) * (t : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rwa [hexp] at h2

private lemma classicalRamsey_le_two_rpow_two_sqrt {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (classicalRamsey s t : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt ((s : ℝ) * (t : ℝ))) := by
  have h1 : (classicalRamsey s t : ℝ) ≤ (((s + t - 2).choose (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast classicalRamsey_le_choose hs ht
  have h2 : (s + t - 2).choose (s - 1) ≤ (s + t).choose s := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have ha : s' + 1 + (t' + 1) - 2 = s' + t' := by omega
    have hb : s' + 1 - 1 = s' := by omega
    change (s' + 1 + (t' + 1) - 2).choose (s' + 1 - 1) ≤ (s' + 1 + (t' + 1)).choose (s' + 1)
    rw [ha, hb]
    calc (s' + t').choose s'
        ≤ (s' + t' + 1).choose (s' + 1) := by rw [Nat.choose_succ_succ]; omega
      _ ≤ (s' + 1 + (t' + 1)).choose (s' + 1) := Nat.choose_le_choose _ (by omega)
  exact le_trans h1 (le_trans (by exact_mod_cast h2) (choose_le_two_rpow_two_sqrt hs ht))

/-! ### Part 3: Random-Graph Lower Bound (Erdős 1967) -/

private def nonDiagSym2 (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

private lemma card_nonDiagSym2 (n : ℕ) : (nonDiagSym2 n).card = n.choose 2 := by
  have hbij : (nonDiagSym2 n).card = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        rw [Sym2.toFinset_mk_eq]
        exact Finset.card_pair hab
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 : ¬ e₁.IsDiag := (Finset.mem_filter.mp he₁).2
      have h2 : ¬ e₂.IsDiag := (Finset.mem_filter.mp he₂).2
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have ha : a ∈ ({c, d} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({c, d} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
    · intro s hs
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨s(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Sym2.mk_isDiag_iff] using hab⟩, ?_⟩
      rw [Sym2.toFinset_mk_eq]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def graphOfMask {n : ℕ} (m : nonDiagSym2 n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : ¬ s(u, v).IsDiag, m ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ = true
  symm := ⟨fun u v ⟨h, hm⟩ => by
    refine ⟨by simpa [Sym2.eq_swap] using h, ?_⟩
    convert hm using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun u ⟨h, _⟩ => h (by simp [Sym2.mk_isDiag_iff])⟩

private lemma card_masks_fixed_subset {n : ℕ} (F : Finset (nonDiagSym2 n)) (b : Bool) :
    (Finset.univ.filter (fun m : nonDiagSym2 n → Bool => ∀ e ∈ F, m e = b)).card =
      2 ^ ((nonDiagSym2 n).card - F.card) := by
  let rest : Finset (nonDiagSym2 n) := Finset.univ \ F
  have hrest_card : rest.card = (nonDiagSym2 n).card - F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_coe]
  have hbij : (Finset.univ.filter (fun m : nonDiagSym2 n → Bool => ∀ e ∈ F, m e = b)).card =
      Fintype.card (rest → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun m _ x => m x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ hEq
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      funext e
      by_cases he : e ∈ F
      · rw [h1 e he, h2 e he]
      · have heR : e ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
        exact congrFun hEq ⟨e, heR⟩
    · intro g _
      refine ⟨fun e => if he : e ∈ F then b else g ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [he]⟩
      · funext ⟨e, he⟩
        have heF : e ∉ F := (Finset.mem_sdiff.mp he).2
        simp [heF]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrest_card]

private lemma card_pairs_in_finset {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.filter (fun e : nonDiagSym2 n => ∀ v ∈ e.1, v ∈ s)).card = s.card.choose 2 := by
  have hbij : (Finset.univ.filter (fun e : nonDiagSym2 n => ∀ v ∈ e.1, v ∈ s)).card =
      (s.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
    · intro e he
      have hnd : ¬ e.1.IsDiag := (Finset.mem_filter.mp e.2).2
      have hsub : ∀ v ∈ e.1, v ∈ s := (Finset.mem_filter.mp he).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv => hsub v (Sym2.mem_toFinset.mp hv), ?_⟩
      rcases e with ⟨e, he'⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        rw [Sym2.toFinset_mk_eq]
        exact Finset.card_pair hab
    · intro e₁ _ e₂ _ hEq
      apply Subtype.ext
      have h1 : ¬ e₁.1.IsDiag := (Finset.mem_filter.mp e₁.2).2
      rcases e₁ with ⟨e₁, _⟩; rcases e₂ with ⟨e₂, _⟩
      dsimp only at hEq h1
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have ha : a ∈ ({c, d} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({c, d} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
    · intro p hp
      obtain ⟨hps, hcard⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hnd : ¬ s(a, b).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hab
      refine ⟨⟨s(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with h | h
        · rw [h]; exact hps (Finset.mem_insert_self a {b})
        · rw [h]; exact hps (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      · rw [Sym2.toFinset_mk_eq]
  rw [hbij, Finset.card_powersetCard]

/-- Erdős's probabilistic existence lemma (by exact finite mask counting): if
`2 * n.choose k < 2 ^ (k.choose 2)`, there is a graph on `Fin n` with no `k`-clique and no
`k`-independent set. -/
private lemma exists_ramsey_graph {n k : ℕ} (_hk : 2 ≤ k) (hkn : k ≤ n)
    (hlt : 2 * n.choose k < 2 ^ (k.choose 2)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  let allMasks : Finset (nonDiagSym2 n → Bool) := Finset.univ
  let badClique (s : Finset (Fin n)) : Finset (nonDiagSym2 n → Bool) :=
    allMasks.filter (fun m => ∀ e : nonDiagSym2 n, (∀ v ∈ e.1, v ∈ s) → m e = true)
  let badIndep (s : Finset (Fin n)) : Finset (nonDiagSym2 n → Bool) :=
    allMasks.filter (fun m => ∀ e : nonDiagSym2 n, (∀ v ∈ e.1, v ∈ s) → m e = false)
  let S_k : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let bad : Finset (nonDiagSym2 n → Bool) :=
    (S_k.biUnion badClique) ∪ (S_k.biUnion badIndep)
  have hk2_le : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
  have hbad_card : bad.card < allMasks.card := by
    have hclq : ∀ s ∈ S_k, (badClique s).card = 2 ^ (n.choose 2 - k.choose 2) := by
      intro s hs
      have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      let F := Finset.univ.filter (fun e : nonDiagSym2 n => ∀ v ∈ e.1, v ∈ s)
      have heq : badClique s = allMasks.filter (fun m => ∀ e ∈ F, m e = true) := by
        ext m; simp [badClique, F, allMasks]
      rw [heq, card_masks_fixed_subset F true, card_nonDiagSym2, card_pairs_in_finset, hscard]
    have hind : ∀ s ∈ S_k, (badIndep s).card = 2 ^ (n.choose 2 - k.choose 2) := by
      intro s hs
      have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      let F := Finset.univ.filter (fun e : nonDiagSym2 n => ∀ v ∈ e.1, v ∈ s)
      have heq : badIndep s = allMasks.filter (fun m => ∀ e ∈ F, m e = false) := by
        ext m; simp [badIndep, F, allMasks]
      rw [heq, card_masks_fixed_subset F false, card_nonDiagSym2, card_pairs_in_finset, hscard]
    have h1 : (S_k.biUnion badClique).card ≤ n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
      calc (S_k.biUnion badClique).card
          ≤ ∑ s ∈ S_k, (badClique s).card := Finset.card_biUnion_le
        _ = ∑ _s ∈ S_k, 2 ^ (n.choose 2 - k.choose 2) := Finset.sum_congr rfl hclq
        _ = n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h2 : (S_k.biUnion badIndep).card ≤ n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
      calc (S_k.biUnion badIndep).card
          ≤ ∑ s ∈ S_k, (badIndep s).card := Finset.card_biUnion_le
        _ = ∑ _s ∈ S_k, 2 ^ (n.choose 2 - k.choose 2) := Finset.sum_congr rfl hind
        _ = n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hall : allMasks.card = 2 ^ (n.choose 2) := by
      simp [allMasks, Fintype.card_bool, card_nonDiagSym2]
    calc bad.card
        ≤ (S_k.biUnion badClique).card + (S_k.biUnion badIndep).card := Finset.card_union_le _ _
      _ ≤ n.choose k * 2 ^ (n.choose 2 - k.choose 2) + n.choose k * 2 ^ (n.choose 2 - k.choose 2) :=
          Nat.add_le_add h1 h2
      _ = 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by ring
      _ < 2 ^ (k.choose 2) * 2 ^ (n.choose 2 - k.choose 2) :=
          Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ (n.choose 2) := by rw [← pow_add, Nat.add_sub_cancel' hk2_le]
      _ = allMasks.card := hall.symm
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  refine ⟨graphOfMask m, ?_, ?_⟩
  · intro s hs
    have hsS : s ∈ S_k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.card_eq⟩
    apply hm
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
    intro ⟨e, he⟩ hsub
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have ha : a ∈ s := hsub a (by simp)
      have hb : b ∈ s := hsub b (by simp)
      obtain ⟨_, hmab⟩ := hs.1 ha hb hab
      exact hmab
  · intro s hs
    have hsS : s ∈ S_k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.card_eq⟩
    apply hm
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
    intro ⟨e, he⟩ hsub
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have ha : a ∈ s := hsub a (by simp)
      have hb : b ∈ s := hsub b (by simp)
      have hnadj : ¬ (graphOfMask m).Adj a b := (hs.1 ha hb hab).2
      cases hval : m ⟨s(a, b), he⟩
      · rfl
      · exfalso; exact hnadj ⟨hnd, hval⟩

private lemma maxChromaticCliqueRatio_ge_of_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ maxChromaticCliqueRatio n := by
  have : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
  have : Finite (SimpleGraph (Fin n)) := Finite.of_fintype _
  exact le_ciSup (f := fun H : SimpleGraph (Fin n) =>
    (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ)) (Set.finite_range _).bddAbove G

private lemma maxChromaticCliqueRatio_le_iff {n : ℕ} {B : ℝ} (_hB : 0 ≤ B) :
    maxChromaticCliqueRatio n ≤ B ↔
      ∀ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ B := by
  have : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
  have : Finite (SimpleGraph (Fin n)) := Finite.of_fintype _
  constructor
  · intro h G; exact le_trans (maxChromaticCliqueRatio_ge_of_graph G) h
  · intro h; exact ciSup_le h

/-- Erdős [Er67c] lower bound: `f(n) ≥ (1/4 - ε) * (n / (log₂ n)^2)`. -/
theorem erdos_627.variants.lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n := by
  intro ε hε
  by_cases hε4 : 1 / 4 ≤ ε
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnonneg : (0 : ℝ) ≤ maxChromaticCliqueRatio n :=
      le_trans (by positivity) (maxChromaticCliqueRatio_ge_of_graph (⊥ : SimpleGraph (Fin n)))
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hfrac_pos : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    nlinarith
  · push Not at hε4
    have h14e_pos : 0 < 1 / 4 - ε := by linarith
    -- Choose `c > 2` with `1 / c^2 ≥ 1/4 - ε`.
    let δ : ℝ := min (ε / 2) (1 / 10)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have h2δ_sq : 1 / 4 - ε ≤ 1 / (2 + δ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hδ1 : δ ≤ 1 / 10 := min_le_right _ _
      have hδ2 : δ ≤ ε / 2 := min_le_left _ _
      have hδsq : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ1]
      nlinarith only [hδ_pos, hδ1, hδ2, hδsq, hε4, hε]
    have hlog_tend : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    have hdiv_tend : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      have h2 : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
        have heq : (fun x : ℝ => Real.logb 2 x / x) =
            fun x => (1 / Real.log 2) * (Real.log x ^ 1 / (1 * x + 0)) := by
          ext x; simp [Real.logb]; ring
        rw [heq]
        simpa using h1.const_mul (1 / Real.log 2)
      exact h2.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 16,
      hlog_tend.eventually_gt_atTop (max 4 (4 / δ)),
      (tendsto_order.mp hdiv_tend).2 (1 / 4) (by norm_num)] with n hn hlog_big hlog_small
    have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_gt4 : 4 < Real.logb 2 (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlog_big
    have hlog_gtδ : 4 / δ < Real.logb 2 (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog_big
    let k : ℕ := ⌊2 * Real.logb 2 (n : ℝ)⌋₊ + 2
    have hk_ge3 : 3 ≤ k := by
      have : 8 ≤ ⌊2 * Real.logb 2 (n : ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hk_le_n : k ≤ n := by
      have h1 : Real.logb 2 (n : ℝ) < (n : ℝ) / 4 := by
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).mp hlog_small
        linarith
      have h2 : (⌊2 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) :=
        Nat.floor_le (by linarith)
      have h3 : (k : ℝ) ≤ (n : ℝ) := by
        dsimp [k]; push_cast; linarith
      exact_mod_cast h3
    have hkm1_gt : 2 * Real.logb 2 (n : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (⌊2 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) + 1 := by
        dsimp [k]; push_cast; ring
      rw [hk1]
      exact Nat.lt_floor_add_one _
    -- Prove `2 * n.choose k < 2 ^ (k.choose 2)`.
    have hcond : 2 * n.choose k < 2 ^ (k.choose 2) := by
      have hfact : n.choose k * k.factorial ≤ n ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n k
      have hkfact_gt2 : 2 < k.factorial := by
        have h6 : Nat.factorial 3 ≤ k.factorial := Nat.factorial_le hk_ge3
        norm_num at h6; omega
      have hch_lt_pow : 2 * n.choose k < n ^ k := by
        have hpos_ch : 0 < n.choose k := Nat.choose_pos hk_le_n
        have : 2 * n.choose k < k.factorial * n.choose k := Nat.mul_lt_mul_of_pos_right hkfact_gt2 hpos_ch
        rw [mul_comm k.factorial] at this
        exact lt_of_lt_of_le this hfact
      have hpow_lt : (n : ℝ) ^ k < (2 : ℝ) ^ (k.choose 2) := by
        have hn_eq : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        have hlhs : (n : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
          conv_lhs => rw [hn_eq]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        have hrhs : (2 : ℝ) ^ (k.choose 2) = (2 : ℝ) ^ ((k.choose 2 : ℕ) : ℝ) :=
          (Real.rpow_natCast 2 _).symm
        rw [hlhs, hrhs]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        have hch2 : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
          have h2eq : 2 * k.choose 2 = k * (k - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
          have hcast : (2 : ℝ) * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast h2eq
          linarith
        rw [hch2]
        have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      have hpow_lt_nat : n ^ k < 2 ^ (k.choose 2) := by exact_mod_cast hpow_lt
      exact lt_trans hch_lt_pow hpow_lt_nat
    obtain ⟨G, hGclq, hGind⟩ := exists_ramsey_graph (by omega) hk_le_n hcond
    have hω_le : G.cliqueNum ≤ k - 1 := by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      by_contra hgt
      push Not at hgt
      have hkle : k ≤ s.card := by rw [hs.card_eq]; omega
      obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hkle
      exact hGclq t ⟨fun a ha b hb hab => hs.1 (hts ha) (hts hb) hab, htcard⟩
    have hα_le : ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ k - 1 := by
      intro s hs
      by_contra hgt
      push Not at hgt
      obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (show k ≤ s.card by omega)
      have htind : G.IsIndepSet (t : Set (Fin n)) := fun a ha b hb hab => hs (hts ha) (hts hb) hab
      exact hGind t ((isNClique_compl_iff_indep G t).mpr ⟨htcard, htind⟩)
    have hχ_ge : n ≤ G.chromaticNumber.toNat * (k - 1) := card_le_chromaticNumber_mul_indep G hα_le
    have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := Nat.cast_pos.mpr (cliqueNum_pos (by omega) G)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (2 + δ) * Real.logb 2 (n : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (⌊2 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) + 1 := by
        dsimp [k]; push_cast; ring
      have hfl : (⌊2 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) :=
        Nat.floor_le (by linarith)
      have h1lt : (1 : ℝ) < δ * Real.logb 2 (n : ℝ) := by
        have := (div_lt_iff₀ hδ_pos).mp hlog_gtδ; linarith
      linarith
    have hratio_ge : (n : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 ≤
        (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hkm1_pos) hω_pos]
      have hχ_r : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast hχ_ge
      have hω_r : (G.cliqueNum : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hω_le
      nlinarith
    have hbound : (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) ≤
        (n : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 := by
      have hsq_le : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ ((2 + δ) * Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
      have h1 : (n : ℝ) / ((2 + δ) * Real.logb 2 (n : ℝ)) ^ 2 ≤ (n : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hkm1_pos) hsq_le
      have h2 : (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) ≤
          (n : ℝ) / ((2 + δ) * Real.logb 2 (n : ℝ)) ^ 2 := by
        have heq : (n : ℝ) / ((2 + δ) * Real.logb 2 (n : ℝ)) ^ 2 =
            (1 / (2 + δ) ^ 2) * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) := by field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_right h2δ_sq (by positivity)
      exact le_trans h2 h1
    exact le_trans hbound (le_trans hratio_ge (maxChromaticCliqueRatio_ge_of_graph G))

/-! ### Part 4: Master Upper-Bound Theorem (covers BOTH `upper` and `conditional`!) -/

/-- Master asymptotic upper bound: if `R(s, t) ≤ 2 ^ (C * √(s * t))` for all sufficiently large
`s, t` (with `0 < C`), then `maxChromaticCliqueRatio n ≤ (C^2 + ε) * (n / (log₂ n)^2)`. -/
private lemma upper_of_ramsey_exp_bound {C : ℝ} (hC : 0 < C)
    (hR : ∃ S₀ : ℕ, ∀ s t : ℕ, S₀ ≤ s → S₀ ≤ t →
      (classicalRamsey s t : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt ((s : ℝ) * (t : ℝ)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (C ^ 2 + ε) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  intro ε hε
  obtain ⟨S₀, hS₀⟩ := hR
  -- Pick constant `K` large enough to absorb rounding and `ω + 1` vs `ω` factors.
  let K : ℕ := max (max (2 * S₀ + 4) 10) (Nat.ceil (40 * C ^ 2 / ε) + 10)
  have hK_ge_2S0 : 2 * S₀ + 4 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_ge_S0 : S₀ ≤ K := by omega
  have hK_ge10 : 10 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_ge4 : 4 ≤ K := by omega
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_eps : 40 * C ^ 2 / ε ≤ (K : ℝ) := by
    have : Nat.ceil (40 * C ^ 2 / ε) ≤ K :=
      le_trans (by omega : Nat.ceil (40 * C ^ 2 / ε) ≤ Nat.ceil (40 * C ^ 2 / ε) + 10) (le_max_right _ _)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  -- Polylog-over-linear limits tend to 0.
  have hpoly : ∀ p : ℕ, Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) ^ p / (n : ℝ)) atTop (𝓝 0) := by
    intro p
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 p one_ne_zero
    have h2 : Tendsto (fun x : ℝ => Real.logb 2 x ^ p / x) atTop (𝓝 0) := by
      have heq : (fun x : ℝ => Real.logb 2 x ^ p / x) =
          fun x => (1 / Real.log 2) ^ p * (Real.log x ^ p / (1 * x + 0)) := by
        ext x; simp [Real.logb, div_pow]; ring
      rw [heq]
      simpa using h1.const_mul ((1 / Real.log 2) ^ p)
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog_tend : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hloglog_tend : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
      have heq : (fun x : ℝ => Real.logb 2 x / x) =
          fun x => (1 / Real.log 2) * (Real.log x ^ 1 / (1 * x + 0)) := by
        ext x; simp [Real.logb]; ring
      rw [heq]
      simpa using h1.const_mul (1 / Real.log 2)
    exact h2.comp hlog_tend
  -- Collect all eventual conditions on `n`.
  let M_const : ℝ := (2 * (K : ℝ) + 4) ^ K
  let M_const2 : ℝ := (2 / C ^ 2 + (K : ℝ) + 4) ^ (K + 1)
  filter_upwards [Filter.eventually_ge_atTop 16,
    hlog_tend.eventually_gt_atTop (max (max 8 (4 * C ^ 2 * (K : ℝ))) (16 / ε)),
    (tendsto_order.mp (hpoly (3 * K + 4))).2 (1 / (4 * M_const)) (by positivity),
    (tendsto_order.mp (hpoly (2 * K + 6))).2 (1 / (4 * M_const2)) (by positivity),
    (tendsto_order.mp (hpoly 3)).2 (1 / 4) (by norm_num),
    (tendsto_order.mp hloglog_tend).2 (1 / (20 * (K : ℝ))) (by positivity)] with
    n hn hlog_big hp1 hp2 hp3 hll
  have hn_pos : 0 < n := by omega
  have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL_gt8 : 8 < L := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_big
  have hL_gtCK : 4 * C ^ 2 * (K : ℝ) < L :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_big
  have hL_gt_eps : 16 / ε < L := lt_of_le_of_lt (le_max_right _ _) hlog_big
  have hL_pos : 0 < L := by linarith
  have htarget_nonneg : 0 ≤ (C ^ 2 + ε) * ((n : ℝ) / L ^ 2) := by positivity
  rw [maxChromaticCliqueRatio_le_iff htarget_nonneg]
  intro G
  let ω : ℕ := G.cliqueNum
  have hω_pos : 1 ≤ ω := cliqueNum_pos hn_pos G
  have hω_rpos : (0 : ℝ) < (ω : ℝ) := Nat.cast_pos.mpr hω_pos
  -- Auxiliary: `m₀ = ⌊n / L^3⌋` satisfies `n / (2 L^3) ≤ m₀ ≤ n / L^3` and `log₂ m₀ ≥ (1 - 1/(4K)) L`.
  let m₀ : ℕ := ⌊(n : ℝ) / L ^ 3⌋₊
  have hm₀_le : (m₀ : ℝ) ≤ (n : ℝ) / L ^ 3 := Nat.floor_le (by positivity)
  have hm₀_ge_half : (n : ℝ) / (2 * L ^ 3) ≤ (m₀ : ℝ) := by
    have hL3_lt : L ^ 3 < (n : ℝ) / 4 := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).mp hp3
      linarith
    have hge4 : 4 ≤ (n : ℝ) / L ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
    have hgt : (n : ℝ) / L ^ 3 - 1 < (m₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) / L ^ 3); linarith
    have : (n : ℝ) / (2 * L ^ 3) ≤ (n : ℝ) / L ^ 3 - 1 := by
      have h1 : (n : ℝ) / L ^ 3 - (n : ℝ) / (2 * L ^ 3) = (n : ℝ) / (2 * L ^ 3) := by ring
      linarith
    linarith
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le (by positivity) hm₀_ge_half
  -- Helper: if `classicalRamsey (ω + 1) t ≤ m₀` and `1 ≤ t`, then `χ(G) * t ≤ n + m₀ * t`.
  have hpeel_of_ramsey : ∀ t : ℕ, 1 ≤ t → classicalRamsey (ω + 1) t ≤ m₀ →
      (G.chromaticNumber.toNat : ℝ) * (t : ℝ) ≤ (n : ℝ) + (m₀ : ℝ) * (t : ℝ) := by
    intro t ht hRle
    have hnat := chromaticNumber_mul_le_of_peeling ht G fun S hS => by
      have hcle : classicalRamsey (ω + 1) t ≤ S.card := le_trans hRle (le_of_lt hS)
      rcases exists_clique_or_indep_of_card_ge_ramsey (by omega) ht G hcle
          (classicalRamsey_nonempty (ω + 1) t (by omega) ht) with ⟨clq, _, hclq⟩ | ⟨ind, hsub, hcard, hind⟩
      · exfalso
        have := le_cliqueNum_of_isNClique hclq
        omega
      · exact ⟨ind, hsub, hcard, hind⟩
    exact_mod_cast hnat
  -- Split into 5 clean exhaustive cases on `ω = G.cliqueNum`!
  by_cases hω1 : ω = 1
  · -- Case 0: `ω = 1`, so `G` is edgeless and `χ(G) ≤ 1`.
    have hχ1 : (G.chromaticNumber.toNat : ℝ) ≤ 1 := by
      exact_mod_cast cliqueNum_eq_one_chromaticNumber_le_one G (by omega)
    have hω_eq1 : (ω : ℝ) = 1 := by exact_mod_cast hω1
    rw [hω_eq1, div_one]
    have h4L : 4 * L ^ 2 < (n : ℝ) := by
      have hL3 : L ^ 3 < (n : ℝ) / 4 := by
        have := (div_lt_iff₀ (by linarith only [hn_r] : (0 : ℝ) < (n : ℝ))).mp hp3
        linarith only [this]
      nlinarith only [hL3, hL_gt8]
    have hfrac_gt4 : 4 < (n : ℝ) / L ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [h4L]
    have h1le : (1 : ℝ) ≤ (C ^ 2 + ε) * ((n : ℝ) / L ^ 2) := by
      have h2 : (1 : ℝ) < ε * ((n : ℝ) / L ^ 2) := by
        have hL_ge : 16 < ε * L := by
          have := (div_lt_iff₀ hε).mp hL_gt_eps
          linarith only [this]
        have hL3 : L ^ 3 < (n : ℝ) / 4 := by
          have := (div_lt_iff₀ (by linarith only [hn_r] : (0 : ℝ) < (n : ℝ))).mp hp3
          linarith only [this]
        have h1 : 4 * L < (n : ℝ) / L ^ 2 := by
          rw [lt_div_iff₀ (by positivity)]
          linarith only [hL3]
        nlinarith only [hL_ge, h1, hL_pos, hε]
      nlinarith only [h2, hC, hfrac_gt4]
    linarith only [hχ1, h1le]
  · by_cases hω_small : ω ≤ K
    · -- Case 1: `2 ≤ ω ≤ K`. Peel independent sets of size `t = ⌈L^3⌉`.
      let t : ℕ := ⌈L ^ 3⌉₊
      have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (by positivity)
      have ht_ge : L ^ 3 ≤ (t : ℝ) := Nat.le_ceil _
      have ht_lt : (t : ℝ) < L ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hRle : classicalRamsey (ω + 1) t ≤ m₀ := by
        have h1 : classicalRamsey (ω + 1) t ≤ (ω + t - 1).choose ω := by
          simpa [show ω + 1 + t - 2 = ω + t - 1 by omega] using
            classicalRamsey_le_choose (by omega : 1 ≤ ω + 1) ht_pos
        have h2 : ((ω + t - 1).choose ω : ℝ) ≤ ((ω + t : ℕ) : ℝ) ^ ω := by
          have hch_pow : (ω + t).choose ω ≤ (ω + t) ^ ω := by
            have h1' : ω.factorial * (ω + t).choose ω ≤ (ω + t) ^ ω := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow (ω + t) ω
            exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos ω)) h1'
          have hnat : (ω + t - 1).choose ω ≤ (ω + t) ^ ω :=
            le_trans (Nat.choose_le_choose ω (show ω + t - 1 ≤ ω + t by omega)) hch_pow
          exact_mod_cast hnat
        have h3 : ((ω + t : ℕ) : ℝ) ^ ω ≤ M_const * L ^ (3 * K) := by
          have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL_gt8])
          have hbase : ((ω + t : ℕ) : ℝ) ≤ (2 * (K : ℝ) + 4) * L ^ 3 := by
            push_cast
            have hωK : (ω : ℝ) ≤ (K : ℝ) := by exact_mod_cast hω_small
            nlinarith only [hωK, ht_lt, hL3_ge1, hK_rpos]
          have hpow1 : ((ω + t : ℕ) : ℝ) ^ ω ≤ ((2 * (K : ℝ) + 4) * L ^ 3) ^ ω :=
            pow_le_pow_left₀ (by positivity) hbase ω
          have hbase_ge1 : (1 : ℝ) ≤ (2 * (K : ℝ) + 4) * L ^ 3 := by
            nlinarith only [hL3_ge1, hK_rpos]
          have hpow2 : ((2 * (K : ℝ) + 4) * L ^ 3) ^ ω ≤ ((2 * (K : ℝ) + 4) * L ^ 3) ^ K :=
            pow_le_pow_right₀ hbase_ge1 hω_small
          have hsimp : ((2 * (K : ℝ) + 4) * L ^ 3) ^ K = M_const * L ^ (3 * K) := by
            dsimp [M_const]; rw [mul_pow, ← pow_mul]
          linarith only [hpow1, hpow2, hsimp]
        have h4 : M_const * L ^ (3 * K) ≤ (m₀ : ℝ) := by
          have h5 : L ^ (3 * K + 4) < (n : ℝ) / (4 * M_const) := by
            have := (div_lt_iff₀ (by linarith only [hn_r] : (0 : ℝ) < (n : ℝ))).mp hp1
            rw [one_div_mul_eq_div] at this
            exact this
          have h6 : 4 * M_const * L ^ (3 * K + 4) < (n : ℝ) := by
            have := (lt_div_iff₀ (by dsimp [M_const]; positivity : (0 : ℝ) < 4 * M_const)).mp h5
            linarith only [this]
          have h7 : M_const * L ^ (3 * K) ≤ (n : ℝ) / (2 * L ^ 3) := by
            rw [le_div_iff₀ (by positivity)]
            have hpow : L ^ (3 * K + 4) = L ^ (3 * K) * L ^ 3 * L := by ring
            have hMpos : 0 < M_const := by dsimp [M_const]; positivity
            have hL3K_pos : 0 < L ^ (3 * K) * L ^ 3 := by positivity
            nlinarith only [h6, hpow, hMpos, hL3K_pos, hL_gt8]
          linarith only [h7, hm₀_ge_half]
        have hR_r : (classicalRamsey (ω + 1) t : ℝ) ≤ (m₀ : ℝ) :=
          le_trans (by exact_mod_cast h1) (le_trans h2 (le_trans h3 h4))
        exact_mod_cast hR_r
      have hpeel := hpeel_of_ramsey t ht_pos hRle
      have hχ_le : (G.chromaticNumber.toNat : ℝ) ≤ 2 * ((n : ℝ) / L ^ 3) := by
        have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
        have h1 : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
          have hdiv := (le_div_iff₀ ht_rpos).mpr hpeel
          have : ((n : ℝ) + (m₀ : ℝ) * (t : ℝ)) / (t : ℝ) = (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
            field_simp [ne_of_gt ht_rpos]
          linarith only [hdiv, this]
        have h2 : (n : ℝ) / (t : ℝ) ≤ (n : ℝ) / L ^ 3 :=
          div_le_div_of_nonneg_left (by linarith only [hn_r]) (by positivity) ht_ge
        linarith only [h1, h2, hm₀_le]
      have hω_ge1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω_pos
      have hdiv_le : (G.chromaticNumber.toNat : ℝ) / (ω : ℝ) ≤ 2 * ((n : ℝ) / L ^ 3) := by
        rw [div_le_iff₀ hω_rpos]
        have hpos_rhs : (0 : ℝ) ≤ 2 * ((n : ℝ) / L ^ 3) := by positivity
        nlinarith only [hχ_le, hω_ge1, hpos_rhs]
      have h2L : 2 * ((n : ℝ) / L ^ 3) ≤ ε * ((n : ℝ) / L ^ 2) := by
        have h2_le : 2 ≤ ε * L := by
          have := (div_lt_iff₀ hε).mp hL_gt_eps
          linarith only [this]
        have hEq : (n : ℝ) / L ^ 3 = ((n : ℝ) / L ^ 2) / L := by ring
        rw [hEq, mul_div_assoc', div_le_iff₀ hL_pos]
        have hpos_f : (0 : ℝ) ≤ (n : ℝ) / L ^ 2 := by positivity
        nlinarith only [h2_le, hpos_f]
      have hCe : ε * ((n : ℝ) / L ^ 2) ≤ (C ^ 2 + ε) * ((n : ℝ) / L ^ 2) := by
        have hpos_f : (0 : ℝ) ≤ (n : ℝ) / L ^ 2 := by positivity
        nlinarith only [hC, hpos_f]
      linarith only [hdiv_le, h2L, hCe]
    · push Not at hω_small
      by_cases hω_huge : L ^ 2 / C ^ 2 ≤ (ω : ℝ)
      · -- Case 4: `ω ≥ L^2 / C^2`, trivially `χ(G) ≤ n`.
        have hχn : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast chromaticNumber_toNat_le_card G
        have h1 : (G.chromaticNumber.toNat : ℝ) / (ω : ℝ) ≤ C ^ 2 * ((n : ℝ) / L ^ 2) := by
          rw [div_le_iff₀ hω_rpos]
          have h2 : L ^ 2 ≤ C ^ 2 * (ω : ℝ) := by
            have := (div_le_iff₀ (sq_pos_of_pos hC)).mp hω_huge
            linarith only [this]
          have h3 : (n : ℝ) * L ^ 2 ≤ C ^ 2 * (n : ℝ) * (ω : ℝ) := by
            nlinarith only [h2, hn_r]
          have h4 : (n : ℝ) ≤ C ^ 2 * ((n : ℝ) / L ^ 2) * (ω : ℝ) := by
            have hsimp : C ^ 2 * ((n : ℝ) / L ^ 2) * (ω : ℝ) =
                (C ^ 2 * (n : ℝ) * (ω : ℝ)) / L ^ 2 := by ring
            rw [hsimp, le_div_iff₀ (by positivity)]
            exact h3
          linarith only [hχn, h4]
        have h2 : C ^ 2 * ((n : ℝ) / L ^ 2) ≤ (C ^ 2 + ε) * ((n : ℝ) / L ^ 2) := by
          have hpos_f : (0 : ℝ) ≤ (n : ℝ) / L ^ 2 := by positivity
          nlinarith only [hε, hpos_f]
        linarith only [h1, h2]
      · push Not at hω_huge
        by_cases hω_mid : L ^ 2 / (C ^ 2 * (K : ℝ)) ≤ (ω : ℝ)
        · -- Case 3: `L^2 / (C^2 * K) ≤ ω < L^2 / C^2`. Peel size `t = ⌈L^2 / (C^2 * ω)⌉ ≤ K + 1`.
          let t : ℕ := ⌈L ^ 2 / (C ^ 2 * (ω : ℝ))⌉₊
          have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (by positivity)
          have ht_ge : L ^ 2 / (C ^ 2 * (ω : ℝ)) ≤ (t : ℝ) := Nat.le_ceil _
          have ht_le_K1 : t ≤ K + 1 := by
            have h1 : L ^ 2 / (C ^ 2 * (ω : ℝ)) ≤ (K : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < C ^ 2 * (K : ℝ))).mp hω_mid
              linarith only [this]
            have h2 : (t : ℝ) < (K : ℝ) + 1 :=
              lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith only [h1])
            have h3 : t < K + 1 := by exact_mod_cast h2
            omega
          have hRle : classicalRamsey (ω + 1) t ≤ m₀ := by
            have h1 : classicalRamsey (ω + 1) t ≤ (ω + t - 1).choose (t - 1) := by
              have hch := classicalRamsey_le_choose (by omega : 1 ≤ ω + 1) ht_pos
              have hsym : (ω + 1 + t - 2).choose (ω + 1 - 1) = (ω + t - 1).choose (t - 1) := by
                have heq1 : ω + 1 + t - 2 = ω + t - 1 := by omega
                have heq2 : ω + 1 - 1 = ω := by omega
                rw [heq1, heq2, ← Nat.choose_symm (by omega : ω ≤ ω + t - 1)]
                congr 1; omega
              rwa [hsym] at hch
            have h2 : ((ω + t - 1).choose (t - 1) : ℝ) ≤ ((ω + t : ℕ) : ℝ) ^ t := by
              have hch_pow : (ω + t).choose (t - 1) ≤ (ω + t) ^ (t - 1) := by
                have h1' : (t - 1).factorial * (ω + t).choose (t - 1) ≤ (ω + t) ^ (t - 1) := by
                  rw [← Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.descFactorial_le_pow (ω + t) (t - 1)
                exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (t - 1))) h1'
              have hnat : (ω + t - 1).choose (t - 1) ≤ (ω + t) ^ t :=
                calc (ω + t - 1).choose (t - 1)
                    ≤ (ω + t).choose (t - 1) := Nat.choose_le_choose _ (show ω + t - 1 ≤ ω + t by omega)
                  _ ≤ (ω + t) ^ (t - 1) := hch_pow
                  _ ≤ (ω + t) ^ t := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast hnat
            have h3 : ((ω + t : ℕ) : ℝ) ^ t ≤ M_const2 * L ^ (2 * K + 2) := by
              have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith only [hL_gt8])
              have hinvC2_pos : (0 : ℝ) ≤ 1 / C ^ 2 := by positivity
              have h2C_eq : (2 : ℝ) / C ^ 2 = 2 * (1 / C ^ 2) := by ring
              have hbase : ((ω + t : ℕ) : ℝ) ≤ (2 / C ^ 2 + (K : ℝ) + 4) * L ^ 2 := by
                push_cast
                have htK : (t : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast ht_le_K1
                have h1 : L ^ 2 / C ^ 2 = (1 / C ^ 2) * L ^ 2 := by ring
                nlinarith only [hω_huge, htK, hL2_ge1, h1, hinvC2_pos, h2C_eq, hK_rpos]
              have hbase_ge1 : 1 ≤ (2 / C ^ 2 + (K : ℝ) + 4) * L ^ 2 := by
                nlinarith only [hL2_ge1, hinvC2_pos, h2C_eq, hK_rpos]
              have hpow1 : ((ω + t : ℕ) : ℝ) ^ t ≤ ((2 / C ^ 2 + (K : ℝ) + 4) * L ^ 2) ^ t :=
                pow_le_pow_left₀ (by positivity) hbase t
              have hpow2 : ((2 / C ^ 2 + (K : ℝ) + 4) * L ^ 2) ^ t ≤
                  ((2 / C ^ 2 + (K : ℝ) + 4) * L ^ 2) ^ (K + 1) :=
                pow_le_pow_right₀ hbase_ge1 ht_le_K1
              have hsimp : ((2 / C ^ 2 + (K : ℝ) + 4) * L ^ 2) ^ (K + 1) =
                  M_const2 * L ^ (2 * K + 2) := by
                dsimp [M_const2]
                rw [mul_pow, ← pow_mul, show 2 * (K + 1) = 2 * K + 2 by ring]
              linarith only [hpow1, hpow2, hsimp]
            have h4 : M_const2 * L ^ (2 * K + 2) ≤ (m₀ : ℝ) := by
              have h5 : L ^ (2 * K + 6) < (n : ℝ) / (4 * M_const2) := by
                have := (div_lt_iff₀ (by linarith only [hn_r] : (0 : ℝ) < (n : ℝ))).mp hp2
                rw [one_div_mul_eq_div] at this
                exact this
              have h6 : 4 * M_const2 * L ^ (2 * K + 6) < (n : ℝ) := by
                have := (lt_div_iff₀ (by dsimp [M_const2]; positivity : (0 : ℝ) < 4 * M_const2)).mp h5
                linarith only [this]
              have h7 : M_const2 * L ^ (2 * K + 2) ≤ (n : ℝ) / (2 * L ^ 3) := by
                rw [le_div_iff₀ (by positivity)]
                have hpow : L ^ (2 * K + 6) = L ^ (2 * K + 2) * L ^ 3 * L := by ring
                have hMpos : 0 < M_const2 := by dsimp [M_const2]; positivity
                have hLpos2 : 0 < L ^ (2 * K + 2) * L ^ 3 := by positivity
                nlinarith only [h6, hpow, hMpos, hLpos2, hL_gt8]
              linarith only [h7, hm₀_ge_half]
            have hR_r : (classicalRamsey (ω + 1) t : ℝ) ≤ (m₀ : ℝ) :=
              le_trans (by exact_mod_cast h1) (le_trans h2 (le_trans h3 h4))
            exact_mod_cast hR_r
          have hpeel := hpeel_of_ramsey t ht_pos hRle
          have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
          have hχ_le : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
            have hdiv := (le_div_iff₀ ht_rpos).mpr hpeel
            have : ((n : ℝ) + (m₀ : ℝ) * (t : ℝ)) / (t : ℝ) = (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
              field_simp [ne_of_gt ht_rpos]
            linarith only [hdiv, this]
          have hterm1 : (n : ℝ) / ((t : ℝ) * (ω : ℝ)) ≤ C ^ 2 * ((n : ℝ) / L ^ 2) := by
            have h1 : L ^ 2 / C ^ 2 ≤ (t : ℝ) * (ω : ℝ) := by
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < C ^ 2 * (ω : ℝ))).mp ht_ge
              rw [div_le_iff₀ (sq_pos_of_pos hC)]; linarith only [this]
            calc (n : ℝ) / ((t : ℝ) * (ω : ℝ))
                ≤ (n : ℝ) / (L ^ 2 / C ^ 2) :=
                  div_le_div_of_nonneg_left (by linarith only [hn_r]) (by positivity) h1
              _ = C ^ 2 * ((n : ℝ) / L ^ 2) := by field_simp
          have hterm2 : (m₀ : ℝ) / (ω : ℝ) ≤ ε * ((n : ℝ) / L ^ 2) := by
            have hω_ge1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω_pos
            have h1 : (m₀ : ℝ) / (ω : ℝ) ≤ (n : ℝ) / L ^ 3 := by
              rw [div_le_iff₀ hω_rpos]
              have hpos_r : (0 : ℝ) ≤ (n : ℝ) / L ^ 3 := by positivity
              nlinarith only [hm₀_le, hω_ge1, hpos_r]
            have h2 : (n : ℝ) / L ^ 3 ≤ ε * ((n : ℝ) / L ^ 2) := by
              have hεL : 1 ≤ ε * L := by
                have := (div_lt_iff₀ hε).mp hL_gt_eps; linarith only [this]
              have hEq : (n : ℝ) / L ^ 3 = ((n : ℝ) / L ^ 2) / L := by ring
              rw [hEq, div_le_iff₀ hL_pos]
              have hpos_f : (0 : ℝ) ≤ (n : ℝ) / L ^ 2 := by positivity
              nlinarith only [hεL, hpos_f]
            linarith only [h1, h2]
          have hsplit : (G.chromaticNumber.toNat : ℝ) / (ω : ℝ) ≤
              (n : ℝ) / ((t : ℝ) * (ω : ℝ)) + (m₀ : ℝ) / (ω : ℝ) := by
            have h1 := div_le_div_of_nonneg_right hχ_le (le_of_lt hω_rpos)
            have h2 : ((n : ℝ) / (t : ℝ) + (m₀ : ℝ)) / (ω : ℝ) =
                (n : ℝ) / ((t : ℝ) * (ω : ℝ)) + (m₀ : ℝ) / (ω : ℝ) := by ring
            linarith only [h1, h2]
          linarith only [hsplit, hterm1, hterm2]
        · push Not at hω_mid
          -- Case 2 (main regime): `K < ω < L^2 / (C^2 * K)`.
          -- Both `ω + 1 ≥ S₀` AND `t = ⌊(log₂ m₀)^2 / (C^2 * (ω + 1))⌋ ≥ K / 2 ≥ S₀`!
          let L0 : ℝ := Real.logb 2 (m₀ : ℝ)
          have hL0_lb : (1 - 1 / (4 * (K : ℝ))) * L ≤ L0 := by
            have h1 : Real.logb 2 ((n : ℝ) / (2 * L ^ 3)) ≤ L0 :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hm₀_ge_half
            have h2 : Real.logb 2 ((n : ℝ) / (2 * L ^ 3)) = L - 1 - 3 * Real.logb 2 L := by
              rw [Real.logb_div (by linarith) (by positivity),
                  Real.logb_mul (by norm_num) (by positivity),
                  Real.logb_self_eq_one (by norm_num), Real.logb_pow]
              ring
            have h3 : Real.logb 2 L < L / (20 * (K : ℝ)) := by
              have := (div_lt_iff₀ hL_pos).mp hll
              rw [one_div_mul_eq_div] at this
              exact this
            have h4 : 1 ≤ L / (20 * (K : ℝ)) := by
              have hlogL_gt3 : 3 < Real.logb 2 L := by
                have h8 : Real.logb 2 (8 : ℝ) < Real.logb 2 L :=
                  Real.logb_lt_logb (by norm_num) (by norm_num) hL_gt8
                have heq8 : Real.logb 2 (8 : ℝ) = 3 := by
                  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
                      Real.logb_self_eq_one (by norm_num), mul_one]
                  norm_num
                linarith only [h8, heq8]
              linarith only [h3, hlogL_gt3]
            have h5 : 1 + 3 * Real.logb 2 L ≤ (1 / (4 * (K : ℝ))) * L := by
              have hle1 : L / (20 * (K : ℝ)) + 3 * (L / (20 * (K : ℝ))) = L / (5 * (K : ℝ)) := by ring
              have hle2 : L / (5 * (K : ℝ)) ≤ (1 / (4 * (K : ℝ))) * L := by
                rw [div_le_iff₀ (by positivity)]
                have : (1 / (4 * (K : ℝ))) * L * (5 * (K : ℝ)) = (5 / 4) * L := by
                  field_simp [ne_of_gt hK_rpos]
                linarith only [this, hL_pos]
              linarith only [h3, h4, hle1, hle2]
            linarith only [h1, h2, h5]
          have hL0_pos : 0 < L0 := by
            have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
            have hinv : 1 / (4 * (K : ℝ)) ≤ 1 / 16 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK4]
            nlinarith only [hL0_lb, hinv, hL_pos]
          let t_real : ℝ := L0 ^ 2 / (C ^ 2 * ((ω + 1 : ℕ) : ℝ))
          let t : ℕ := ⌊t_real⌋₊
          have hω1_le : ((ω + 1 : ℕ) : ℝ) ≤ (1 + 1 / (K : ℝ)) * (ω : ℝ) := by
            push_cast
            have hKω : (K : ℝ) < (ω : ℝ) := by exact_mod_cast hω_small
            have h1 : 1 ≤ (1 / (K : ℝ)) * (ω : ℝ) := by
              rw [one_div, inv_mul_eq_div, one_le_div hK_rpos]; linarith only [hKω]
            linarith only [h1]
          have ht_real_ge : (2 / 3 : ℝ) * (K : ℝ) ≤ t_real := by
            have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
            have hL0_ge : (15 / 16 : ℝ) * L ≤ L0 := by
              have hinv : 1 / (4 * (K : ℝ)) ≤ 1 / 16 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK4]
              nlinarith only [hL0_lb, hinv, hL_pos]
            have hL0_sq : (225 / 256 : ℝ) * L ^ 2 ≤ L0 ^ 2 := by
              nlinarith only [hL0_ge, hL_pos]
            have hω1_ub : ((ω + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (L ^ 2 / (C ^ 2 * (K : ℝ))) := by
              have hinv : 1 / (K : ℝ) ≤ 1 / 4 := by
                rw [div_le_div_iff₀ hK_rpos (by norm_num)]; linarith only [hK4]
              nlinarith only [hω1_le, hω_mid, hinv, hω_rpos]
            have hdenom : C ^ 2 * ((ω + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (L ^ 2 / (K : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hω1_ub (sq_nonneg C)
              have h2 : C ^ 2 * ((5 / 4 : ℝ) * (L ^ 2 / (C ^ 2 * (K : ℝ)))) =
                  (5 / 4 : ℝ) * (L ^ 2 / (K : ℝ)) := by
                field_simp [ne_of_gt hC]
              linarith only [h1, h2]
            have h1 : L0 ^ 2 / ((5 / 4 : ℝ) * (L ^ 2 / (K : ℝ))) ≤ t_real :=
              div_le_div_of_nonneg_left (sq_nonneg L0) (by positivity) hdenom
            have h2 : (2 / 3 : ℝ) * (K : ℝ) ≤ L0 ^ 2 / ((5 / 4 : ℝ) * (L ^ 2 / (K : ℝ))) := by
              rw [le_div_iff₀ (by positivity)]
              have hsimp : (2 / 3 : ℝ) * (K : ℝ) * ((5 / 4 : ℝ) * (L ^ 2 / (K : ℝ))) =
                  (5 / 6 : ℝ) * L ^ 2 := by
                field_simp [ne_of_gt hK_rpos]; ring
              have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
              nlinarith only [hL0_sq, hsimp, hL2_pos]
            exact le_trans h2 h1
          have ht_ge_S0 : S₀ ≤ t := by
            have h1 : (t_real - 1 : ℝ) < (t : ℝ) := by
              have := Nat.lt_floor_add_one t_real; linarith only [this]
            have h2 : (S₀ : ℝ) ≤ (t : ℝ) := by
              have h2S0 : 2 * (S₀ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hK_ge_2S0
              have hS0_nonneg : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg S₀
              linarith only [h1, ht_real_ge, h2S0, hS0_nonneg]
            exact_mod_cast h2
          have ht_pos : 1 ≤ t := by
            have : (1 : ℝ) ≤ t_real := by
              have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
              linarith only [ht_real_ge, hK4]
            exact Nat.floor_pos.mpr this
          have hRle : classicalRamsey (ω + 1) t ≤ m₀ := by
            have h1 := hS₀ (ω + 1) t (by omega) ht_ge_S0
            have h2 : C * Real.sqrt (((ω + 1 : ℕ) : ℝ) * (t : ℝ)) ≤ L0 := by
              have ht_le : (t : ℝ) ≤ t_real := Nat.floor_le (by positivity)
              have hprod : C ^ 2 * (((ω + 1 : ℕ) : ℝ) * (t : ℝ)) ≤ L0 ^ 2 := by
                have h3 : C ^ 2 * ((ω + 1 : ℕ) : ℝ) * t_real = L0 ^ 2 := by
                  dsimp [t_real]
                  field_simp [ne_of_gt hC, show ((ω + 1 : ℕ) : ℝ) ≠ 0 by positivity]
                have hCω_pos : (0 : ℝ) ≤ C ^ 2 * ((ω + 1 : ℕ) : ℝ) := by positivity
                nlinarith only [ht_le, h3, hCω_pos]
              have hsq : (C * Real.sqrt (((ω + 1 : ℕ) : ℝ) * (t : ℝ))) ^ 2 ≤ L0 ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                exact hprod
              have hsqrt_nn : 0 ≤ Real.sqrt (((ω + 1 : ℕ) : ℝ) * (t : ℝ)) := Real.sqrt_nonneg _
              nlinarith only [hsq, hL0_pos, hC, hsqrt_nn]
            have h3 : (2 : ℝ) ^ (C * Real.sqrt (((ω + 1 : ℕ) : ℝ) * (t : ℝ))) ≤ (m₀ : ℝ) := by
              calc (2 : ℝ) ^ (C * Real.sqrt (((ω + 1 : ℕ) : ℝ) * (t : ℝ)))
                  ≤ (2 : ℝ) ^ L0 := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
                _ = (m₀ : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hm₀_pos
            exact_mod_cast le_trans h1 h3
          have hpeel := hpeel_of_ramsey t ht_pos hRle
          have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
          have hχ_le : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
            have hdiv := (le_div_iff₀ ht_rpos).mpr hpeel
            have : ((n : ℝ) + (m₀ : ℝ) * (t : ℝ)) / (t : ℝ) = (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
              field_simp [ne_of_gt ht_rpos]
            linarith only [hdiv, this]
          -- Combine `(n / (t * ω)) + (m₀ / ω) ≤ (C^2 + ε) * (n / L^2)`.
          have ht_lb : (1 - 2 / (K : ℝ)) * t_real ≤ (t : ℝ) := by
            have h1 : t_real - 1 < (t : ℝ) := by
              have := Nat.lt_floor_add_one t_real; linarith only [this]
            have h2 : 1 ≤ (2 / (K : ℝ)) * t_real := by
              have h3 : (2 / (K : ℝ)) * ((2 / 3 : ℝ) * (K : ℝ)) = 4 / 3 := by
                field_simp [ne_of_gt hK_rpos]; ring
              have h4 : (2 / (K : ℝ)) * ((2 / 3 : ℝ) * (K : ℝ)) ≤ (2 / (K : ℝ)) * t_real :=
                mul_le_mul_of_nonneg_left ht_real_ge (by positivity)
              linarith only [h3, h4]
            linarith only [h1, h2]
          have htω_lb : (1 - 2 / (K : ℝ)) * (1 - 1 / (4 * (K : ℝ))) ^ 2 / (1 + 1 / (K : ℝ)) *
              (L ^ 2 / C ^ 2) ≤ (t : ℝ) * (ω : ℝ) := by
            have h1 : (1 - 1 / (4 * (K : ℝ))) ^ 2 * L ^ 2 ≤ L0 ^ 2 := by
              have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
              have hinv : 1 / (4 * (K : ℝ)) ≤ 1 / 16 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK4]
              have h1m : 0 ≤ (1 - 1 / (4 * (K : ℝ))) * L := by
                nlinarith only [hinv, hL_pos]
              nlinarith only [hL0_lb, h1m]
            have h2 : (1 - 1 / (4 * (K : ℝ))) ^ 2 / (1 + 1 / (K : ℝ)) * (L ^ 2 / C ^ 2) ≤
                t_real * (ω : ℝ) := by
              dsimp [t_real]
              have hω1_pos : (0 : ℝ) < ((ω + 1 : ℕ) : ℝ) := by positivity
              have hfactor : 1 / (1 + 1 / (K : ℝ)) ≤ (ω : ℝ) / ((ω + 1 : ℕ) : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) hω1_pos]
                linarith only [hω1_le]
              have hrew : L0 ^ 2 / (C ^ 2 * ((ω + 1 : ℕ) : ℝ)) * (ω : ℝ) =
                  (L0 ^ 2 / C ^ 2) * ((ω : ℝ) / ((ω + 1 : ℕ) : ℝ)) := by ring
              rw [hrew]
              have hleft : (1 - 1 / (4 * (K : ℝ))) ^ 2 * (L ^ 2 / C ^ 2) ≤ L0 ^ 2 / C ^ 2 := by
                have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg C)
                have hrew2 : (1 - 1 / (4 * (K : ℝ))) ^ 2 * L ^ 2 / C ^ 2 =
                    (1 - 1 / (4 * (K : ℝ))) ^ 2 * (L ^ 2 / C ^ 2) := by ring
                linarith only [hdiv, hrew2]
              have hprod := mul_le_mul hleft hfactor (by positivity) (by positivity)
              have hrew3 : (1 - 1 / (4 * (K : ℝ))) ^ 2 * (L ^ 2 / C ^ 2) * (1 / (1 + 1 / (K : ℝ))) =
                  (1 - 1 / (4 * (K : ℝ))) ^ 2 / (1 + 1 / (K : ℝ)) * (L ^ 2 / C ^ 2) := by ring
              linarith only [hprod, hrew3]
            have h1m2 : 0 ≤ 1 - 2 / (K : ℝ) := by
              have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
              have hinv : 2 / (K : ℝ) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ hK_rpos (by norm_num)]; linarith only [hK4]
              linarith only [hinv]
            have hrew4 : (1 - 2 / (K : ℝ)) * (1 - 1 / (4 * (K : ℝ))) ^ 2 / (1 + 1 / (K : ℝ)) * (L ^ 2 / C ^ 2) =
                (1 - 2 / (K : ℝ)) * ((1 - 1 / (4 * (K : ℝ))) ^ 2 / (1 + 1 / (K : ℝ)) * (L ^ 2 / C ^ 2)) := by ring
            have h3 := mul_le_mul_of_nonneg_left h2 h1m2
            have h4 : (1 - 2 / (K : ℝ)) * (t_real * (ω : ℝ)) ≤ (t : ℝ) * (ω : ℝ) := by
              nlinarith only [ht_lb, hω_rpos]
            linarith only [hrew4, h3, h4]
          have hcoeff_lb : 1 - 4 / (K : ℝ) ≤
              (1 - 2 / (K : ℝ)) * (1 - 1 / (4 * (K : ℝ))) ^ 2 / (1 + 1 / (K : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
            have hinv : 0 < 1 / (K : ℝ) := by positivity
            have hinv_le : 1 / (K : ℝ) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hK_rpos (by norm_num)]; linarith only [hK4]
            let u : ℝ := 1 / (K : ℝ)
            have hu_eq : 1 / (4 * (K : ℝ)) = u / 4 := by dsimp [u]; ring
            have hu2_eq : 2 / (K : ℝ) = 2 * u := by dsimp [u]; ring
            have hu4_eq : 4 / (K : ℝ) = 4 * u := by dsimp [u]; ring
            rw [hu_eq, hu2_eq, hu4_eq]
            change (1 - 4 * u) * (1 + u) ≤ (1 - 2 * u) * (1 - u / 4) ^ 2
            have hu_pos : 0 < u := hinv
            have hu_le : u ≤ 1 / 4 := hinv_le
            have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
            have hu3_le : u ^ 3 ≤ u ^ 2 := by nlinarith only [hu_pos, hu_le, hu2_nn]
            nlinarith only [hu_pos, hu_le, hu2_nn, hu3_le]
          have h1m4_pos : 0 < 1 - 4 / (K : ℝ) := by
            have hK10 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge10
            have hinv : 4 / (K : ℝ) ≤ 2 / 5 := by
              rw [div_le_div_iff₀ hK_rpos (by norm_num)]; linarith only [hK10]
            linarith only [hinv]
          have htω_lb2 : (1 - 4 / (K : ℝ)) * (L ^ 2 / C ^ 2) ≤ (t : ℝ) * (ω : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hcoeff_lb (by positivity)) htω_lb
          have hterm1 : (n : ℝ) / ((t : ℝ) * (ω : ℝ)) ≤ (C ^ 2 + ε / 2) * ((n : ℝ) / L ^ 2) := by
            have h1 : (n : ℝ) / ((t : ℝ) * (ω : ℝ)) ≤
                (n : ℝ) / ((1 - 4 / (K : ℝ)) * (L ^ 2 / C ^ 2)) :=
              div_le_div_of_nonneg_left (by linarith only [hn_r]) (by positivity) htω_lb2
            have h2 : (n : ℝ) / ((1 - 4 / (K : ℝ)) * (L ^ 2 / C ^ 2)) =
                (C ^ 2 / (1 - 4 / (K : ℝ))) * ((n : ℝ) / L ^ 2) := by field_simp
            have h3 : C ^ 2 / (1 - 4 / (K : ℝ)) ≤ C ^ 2 + ε / 2 := by
              rw [div_le_iff₀ h1m4_pos]
              have hK10 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge10
              have h4K_le : 4 / (K : ℝ) ≤ 2 / 5 := by
                rw [div_le_div_iff₀ hK_rpos (by norm_num)]; linarith only [hK10]
              have h4C2 : 4 * C ^ 2 / (K : ℝ) ≤ ε / 10 := by
                rw [div_le_div_iff₀ hK_rpos (by norm_num)]
                have := (div_le_iff₀ hε).mp hK_eps
                linarith only [this]
              have hmul : C ^ 2 * (4 / (K : ℝ)) = 4 * C ^ 2 / (K : ℝ) := by ring
              nlinarith only [h4K_le, h4C2, hmul, hε]
            rw [h2] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (by positivity))
          have hterm2 : (m₀ : ℝ) / (ω : ℝ) ≤ (ε / 2) * ((n : ℝ) / L ^ 2) := by
            have hω_ge1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω_pos
            have h1 : (m₀ : ℝ) / (ω : ℝ) ≤ (n : ℝ) / L ^ 3 := by
              rw [div_le_iff₀ hω_rpos]
              have hpos_r : (0 : ℝ) ≤ (n : ℝ) / L ^ 3 := by positivity
              nlinarith only [hm₀_le, hω_ge1, hpos_r]
            have h2 : (n : ℝ) / L ^ 3 ≤ (ε / 2) * ((n : ℝ) / L ^ 2) := by
              have hεL : 2 ≤ ε * L := by
                have := (div_lt_iff₀ hε).mp hL_gt_eps; linarith only [this]
              have hEq : (n : ℝ) / L ^ 3 = ((n : ℝ) / L ^ 2) / L := by ring
              rw [hEq, div_le_iff₀ hL_pos]
              have hpos_f : (0 : ℝ) ≤ (n : ℝ) / L ^ 2 := by positivity
              nlinarith only [hεL, hpos_f]
            linarith only [h1, h2]
          have hsplit : (G.chromaticNumber.toNat : ℝ) / (ω : ℝ) ≤
              (n : ℝ) / ((t : ℝ) * (ω : ℝ)) + (m₀ : ℝ) / (ω : ℝ) := by
            have h1 := div_le_div_of_nonneg_right hχ_le (le_of_lt hω_rpos)
            have h2 : ((n : ℝ) / (t : ℝ) + (m₀ : ℝ)) / (ω : ℝ) =
                (n : ℝ) / ((t : ℝ) * (ω : ℝ)) + (m₀ : ℝ) / (ω : ℝ) := by ring
            linarith only [h1, h2]
          linarith only [hsplit, hterm1, hterm2]

/-! ### Part 5: Five Main Theorems (`upper`, `theta`, `limit_bounds`, `conditional`) -/

/-- Erdős [Er67c] / Araujo–Filipe–Miyazaki [AFM25] upper bound:
`f(n) ≤ (4 + ε) * (n / (log₂ n)^2)`. -/
theorem erdos_627.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (4 + ε) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  intro ε hε
  have h := upper_of_ramsey_exp_bound (C := 2) (by norm_num)
    ⟨1, fun s t hs ht => classicalRamsey_le_two_rpow_two_sqrt hs ht⟩ ε hε
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- Erdős [Er67c]: `f(n) =Θ[atTop] (n / (log₂ n)^2)`. -/
theorem erdos_627.variants.theta :
    (fun n : ℕ ↦ maxChromaticCliqueRatio n) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 n ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5, ?_⟩
    filter_upwards [erdos_627.variants.upper 1 one_pos, Filter.eventually_ge_atTop 2] with n hn hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn2)
    have hfrac_nonneg : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hmax_nonneg : 0 ≤ maxChromaticCliqueRatio n :=
      le_trans (by positivity) (maxChromaticCliqueRatio_ge_of_graph (⊥ : SimpleGraph (Fin n)))
    rw [Real.norm_of_nonneg hmax_nonneg, Real.norm_of_nonneg hfrac_nonneg]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨8, ?_⟩
    filter_upwards [erdos_627.variants.lower (1 / 8) (by norm_num), Filter.eventually_ge_atTop 2] with n hn hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn2)
    have hfrac_nonneg : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hmax_nonneg : 0 ≤ maxChromaticCliqueRatio n :=
      le_trans (by positivity) (maxChromaticCliqueRatio_ge_of_graph (⊥ : SimpleGraph (Fin n)))
    rw [Real.norm_of_nonneg hmax_nonneg, Real.norm_of_nonneg hfrac_nonneg]
    linarith

/-- If the normalized limit `L` exists, then `1/4 ≤ L ∧ L ≤ 4`. -/
theorem erdos_627.variants.limit_bounds :
    ∀ L : ℝ, Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L) → 1 / 4 ≤ L ∧ L ≤ 4 := by
  intro L hL
  constructor
  · by_contra hlt
    push Not at hlt
    let ε : ℝ := (1 / 4 - L) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hev1 := (tendsto_order.mp hL).2 (1 / 4 - ε) (by dsimp [ε]; linarith)
    have hev2 := erdos_627.variants.lower ε hε
    obtain ⟨n, hn1, hn2, hn_ge2⟩ := (hev1.and (hev2.and (Filter.eventually_ge_atTop 2))).exists
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn_ge2)
    have hfrac_pos : 0 < (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hge : 1 / 4 - ε ≤ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) :=
      (le_div_iff₀ hfrac_pos).mpr hn2
    linarith
  · by_contra hgt
    push Not at hgt
    let ε : ℝ := (L - 4) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hev1 := (tendsto_order.mp hL).1 (4 + ε) (by dsimp [ε]; linarith)
    have hev2 := erdos_627.variants.upper ε hε
    obtain ⟨n, hn1, hn2, hn_ge2⟩ := (hev1.and (hev2.and (Filter.eventually_ge_atTop 2))).exists
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn_ge2)
    have hfrac_pos : 0 < (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hle : maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) ≤ 4 + ε :=
      (div_le_iff₀ hfrac_pos).mpr hn2
    linarith

private lemma le_diagonalRamsey {k : ℕ} (hk : 1 ≤ k) : k ≤ diagonalRamsey k := by
  have hmem : ∀ C : SimpleGraph (Fin (diagonalRamsey k)),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ :=
    Nat.sInf_mem (classicalRamsey_nonempty k k hk hk)
  rcases hmem (⊥ : SimpleGraph (Fin (diagonalRamsey k))) with h1 | h2
  · obtain ⟨t, ht⟩ := (completeGraph_isContained_iff (⊥ : SimpleGraph (Fin (diagonalRamsey k)))).mp h1
    have hcard := t.card_le_univ
    rw [ht.card_eq, Fintype.card_fin] at hcard
    exact hcard
  · obtain ⟨t, ht⟩ := (completeGraph_isContained_iff (⊥ : SimpleGraph (Fin (diagonalRamsey k)))ᶜ).mp h2
    have hcard := t.card_le_univ
    rw [ht.card_eq, Fintype.card_fin] at hcard
    exact hcard

private lemma diagonalRamsey_mono {k l : ℕ} (hl : 1 ≤ l) (hkl : k ≤ l) :
    diagonalRamsey k ≤ diagonalRamsey l := by
  have hmem : ∀ C : SimpleGraph (Fin (diagonalRamsey l)),
      (completeGraph (Fin l)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ :=
    Nat.sInf_mem (classicalRamsey_nonempty l l hl hl)
  apply Nat.sInf_le
  intro C
  rcases hmem C with h1 | h2
  · left
    obtain ⟨t, ht⟩ := (completeGraph_isContained_iff C).mp h1
    obtain ⟨t', ht'sub, ht'card⟩ :=
      Finset.exists_subset_card_eq (show k ≤ t.card by rw [ht.card_eq]; exact hkl)
    exact (completeGraph_isContained_iff C).mpr
      ⟨t', fun a ha b hb hab => ht.1 (ht'sub ha) (ht'sub hb) hab, ht'card⟩
  · right
    obtain ⟨t, ht⟩ := (completeGraph_isContained_iff Cᶜ).mp h2
    obtain ⟨t', ht'sub, ht'card⟩ :=
      Finset.exists_subset_card_eq (show k ≤ t.card by rw [ht.card_eq]; exact hkl)
    exact (completeGraph_isContained_iff Cᶜ).mpr
      ⟨t', fun a ha b hb hab => ht.1 (ht'sub ha) (ht'sub hb) hab, ht'card⟩

/-- Lower bound on `diagonalRamsey k`: for all `k ≥ 4`, `2 ^ ((k - 1) / 2) ≤ diagonalRamsey k`. -/
private lemma two_pow_le_diagonalRamsey {k : ℕ} (hk : 4 ≤ k) :
    2 ^ ((k - 1) / 2) ≤ diagonalRamsey k := by
  let m : ℕ := 2 ^ ((k - 1) / 2)
  have hm_ge_k : k ≤ m ∨ m < k := le_or_gt k m
  rcases hm_ge_k with hkm | hmk
  · -- Show `m - 1` cannot be in the Ramsey set, so `m ≤ diagonalRamsey k`.
    have hlt : 2 * (m - 1).choose k < 2 ^ (k.choose 2) := by
      have h1 : (m - 1).choose k * k.factorial ≤ (m - 1) ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (m - 1) k
      have hkfact : 2 < k.factorial := by
        have := Nat.factorial_le (show 3 ≤ k by omega); norm_num at this; omega
      have h2 : 2 * (m - 1).choose k < m ^ k := by
        by_cases h0 : (m - 1).choose k = 0
        · rw [h0, mul_zero]; positivity
        · have hpos : 0 < (m - 1).choose k := Nat.pos_of_ne_zero h0
          have hlt1 : 2 * (m - 1).choose k < (m - 1).choose k * k.factorial := by
            rw [mul_comm _ k.factorial]; exact Nat.mul_lt_mul_of_pos_right hkfact hpos
          have hle2 : (m - 1) ^ k ≤ m ^ k := Nat.pow_le_pow_left (by omega) k
          omega
      have h3 : m ^ k ≤ 2 ^ (k.choose 2) := by
        dsimp [m]
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by norm_num)
        have hch2 : 2 * k.choose 2 = k * (k - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
        have : 2 * ((k - 1) / 2) ≤ k - 1 := Nat.mul_div_le (k - 1) 2
        have : 2 * (((k - 1) / 2) * k) ≤ (k - 1) * k := by
          calc 2 * (((k - 1) / 2) * k) = (2 * ((k - 1) / 2)) * k := by ring
            _ ≤ (k - 1) * k := Nat.mul_le_mul_right k this
        rw [mul_comm (k - 1) k] at this
        omega
      exact lt_of_lt_of_le h2 h3
    by_cases hkm1 : k ≤ m - 1
    · obtain ⟨G, hG1, hG2⟩ := exists_ramsey_graph (by omega) hkm1 hlt
      by_contra hlt_R
      push Not at hlt_R
      have hle_m1 : diagonalRamsey k ≤ m - 1 := by omega
      have hmem := ramsey_set_mem_of_le hle_m1
        (Nat.sInf_mem (classicalRamsey_nonempty k k (by omega) (by omega))) G
      rcases hmem with h1 | h2
      · rw [completeGraph_isContained_iff] at h1
        obtain ⟨t, ht⟩ := h1; exact hG1 t ht
      · rw [completeGraph_isContained_iff] at h2
        obtain ⟨t, ht⟩ := h2; exact hG2 t ht
    · have hk_le_R : k ≤ diagonalRamsey k := le_diagonalRamsey (by omega)
      omega
  · have hk_le_R : k ≤ diagonalRamsey k := le_diagonalRamsey (by omega)
    omega

/-- Araujo, Filipe, and Miyazaki [AFM25, Theorem 1.2]: conditional determination of the limit `ℓ^2`. -/
theorem erdos_627.variants.conditional (ℓ : ℝ)
    (hR : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 (ℓ ^ 2)) := by
  -- First establish `1/2 ≤ ℓ` from `two_pow_le_diagonalRamsey`.
  have hℓ_ge : 1 / 2 ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (1 / 2 - ℓ) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hev := (tendsto_order.mp hlim).2 (1 / 2 - δ) (by dsimp [δ]; linarith)
    obtain ⟨k, hk1, hk_ge⟩ := (hev.and (Filter.eventually_ge_atTop (max 4 (Nat.ceil (2 / δ) + 1)))).exists
    have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk_ge
    have hpow : ((2 ^ ((k - 1) / 2) : ℕ) : ℝ) ≤ (diagonalRamsey k : ℝ) := by
      exact_mod_cast two_pow_le_diagonalRamsey hk4
    have hlog_ge : (((k - 1) / 2 : ℕ) : ℝ) ≤ Real.logb 2 (diagonalRamsey k : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    have hdiv_ge : (((k - 1) / 2 : ℕ) : ℝ) / (k : ℝ) ≤ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right hlog_ge (Nat.cast_nonneg k)
    have hkm2 : (k : ℝ) - 2 ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) := by
      have : k - 2 ≤ 2 * ((k - 1) / 2) := by omega
      have hcast : ((k - 2 : ℕ) : ℝ) ≤ (2 * ((k - 1) / 2) : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_δ : 2 / δ < (k : ℝ) := by
      have : Nat.ceil (2 / δ) + 1 ≤ k := le_trans (le_max_right _ _) hk_ge
      have h1 : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith [Nat.le_ceil (2 / δ)]
    have h2 : 1 / 2 - δ < (((k - 1) / 2 : ℕ) : ℝ) / (k : ℝ) := by
      rw [lt_div_iff₀ hk_rpos]
      have h3 : 2 < δ * (k : ℝ) := by have := (div_lt_iff₀ hδ).mp hk_δ; linarith
      linarith
    linarith
  have hℓ_pos : 0 < ℓ := by linarith
  -- Prove convergence to `ℓ^2` via `Metric.tendsto_atTop`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step A: Upper bound `maxChromaticCliqueRatio n / (n / (log₂ n)^2) < ℓ^2 + ε`.
  have hupper : ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) < ℓ ^ 2 + ε := by
    let δ : ℝ := min (ε / (8 * ℓ + 4)) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hC_sq : (ℓ + δ) ^ 2 + ε / 2 < ℓ ^ 2 + ε := by
      have h1 : δ * (8 * ℓ + 4) ≤ ε :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ℓ + 4)).mp (min_le_left _ _)
      nlinarith
    have hR_exp : ∃ S₀ : ℕ, ∀ s t : ℕ, S₀ ≤ s → S₀ ≤ t →
        (classicalRamsey s t : ℝ) ≤ (2 : ℝ) ^ ((ℓ + δ) * Real.sqrt ((s : ℝ) * (t : ℝ))) := by
      have hev := (tendsto_order.mp hlim).2 (ℓ + δ / 2) (by linarith)
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
      let S₀ : ℕ := max (max K₀ 2) (Nat.ceil (4 * (ℓ + δ) / δ) + 1)
      refine ⟨S₀, fun s t hs ht => ?_⟩
      let k : ℕ := ⌈Real.sqrt ((s : ℝ) * (t : ℝ))⌉₊
      have hst_le_k2 : s * t ≤ k ^ 2 := by
        have h1 : Real.sqrt ((s : ℝ) * (t : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
        have h2 : (s : ℝ) * (t : ℝ) ≤ (k : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (by positivity)] at this
        exact_mod_cast h2
      have hk_ge_S0 : S₀ ≤ k := by
        have h1 : (S₀ : ℝ) ≤ Real.sqrt ((s : ℝ) * (t : ℝ)) := by
          have hs' : (S₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          have ht' : (S₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          have hsq : (S₀ : ℝ) ^ 2 ≤ (s : ℝ) * (t : ℝ) := by nlinarith
          rw [← Real.sqrt_sq (Nat.cast_nonneg S₀)]
          exact Real.sqrt_le_sqrt hsq
        have h2 : (S₀ : ℝ) ≤ (k : ℝ) := le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hk_ge_K0 : K₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge_S0
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr
        (lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge_S0))
      have hlog_lt : Real.logb 2 (diagonalRamsey k : ℝ) < (ℓ + δ / 2) * (k : ℝ) :=
        (div_lt_iff₀ hk_pos).mp (hK₀ k hk_ge_K0)
      have hRk_pos : (0 : ℝ) < (diagonalRamsey k : ℝ) := by
        have hk4 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge_S0
        have hge : k ≤ diagonalRamsey k := le_diagonalRamsey (by omega)
        exact Nat.cast_pos.mpr (by omega)
      have hdiag_le : (diagonalRamsey k : ℝ) ≤ (2 : ℝ) ^ ((ℓ + δ / 2) * (k : ℝ)) := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hRk_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlog_lt)
      have hk_lt : (k : ℝ) < Real.sqrt ((s : ℝ) * (t : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      have hS0_big : 4 * (ℓ + δ) / δ < Real.sqrt ((s : ℝ) * (t : ℝ)) := by
        have hs' : (S₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have ht' : (S₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hsq : (S₀ : ℝ) ^ 2 ≤ (s : ℝ) * (t : ℝ) := by nlinarith
        have hS0_le : (S₀ : ℝ) ≤ Real.sqrt ((s : ℝ) * (t : ℝ)) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg S₀)]; exact Real.sqrt_le_sqrt hsq
        have hceil : 4 * (ℓ + δ) / δ < (S₀ : ℝ) := by
          have : Nat.ceil (4 * (ℓ + δ) / δ) + 1 ≤ S₀ := le_max_right _ _
          have h1 : (Nat.ceil (4 * (ℓ + δ) / δ) : ℝ) + 1 ≤ (S₀ : ℝ) := by exact_mod_cast this
          linarith [Nat.le_ceil (4 * (ℓ + δ) / δ)]
        linarith
      have hexp_le : (ℓ + δ / 2) * (k : ℝ) ≤ (ℓ + δ) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
        have h1 : 4 * (ℓ + δ) < δ * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
          have := (div_lt_iff₀ hδ_pos).mp hS0_big; linarith
        nlinarith
      calc (classicalRamsey s t : ℝ)
          ≤ (diagonalRamsey k : ℝ) := by exact_mod_cast hR s t k hst_le_k2
        _ ≤ (2 : ℝ) ^ ((ℓ + δ / 2) * (k : ℝ)) := hdiag_le
        _ ≤ (2 : ℝ) ^ ((ℓ + δ) * Real.sqrt ((s : ℝ) * (t : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hup := upper_of_ramsey_exp_bound (C := ℓ + δ) (by linarith) hR_exp (ε / 2) (by positivity)
    filter_upwards [hup, Filter.eventually_ge_atTop 2] with n hn hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn2)
    have hfrac_pos : 0 < (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hdiv : maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) ≤ (ℓ + δ) ^ 2 + ε / 2 :=
      (div_le_iff₀ hfrac_pos).mpr hn
    linarith
  -- Step B: Lower bound `ℓ^2 - ε < maxChromaticCliqueRatio n / (n / (log₂ n)^2)`.
  have hlower : ∀ᶠ n : ℕ in atTop,
      ℓ ^ 2 - ε < maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) := by
    let δ : ℝ := min (ℓ / 2) (ε / (4 * ℓ + 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hℓmδ_pos : 0 < ℓ - δ := by have : δ ≤ ℓ / 2 := min_le_left _ _; linarith
    have hsq_gt : ℓ ^ 2 - ε < (ℓ - δ) ^ 2 := by
      have h1 : δ * (4 * ℓ + 2) ≤ ε :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ℓ + 2)).mp (min_le_right _ _)
      nlinarith
    have hev := (tendsto_order.mp hlim).1 (ℓ - δ) (by linarith)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
    let K₁ : ℕ := max K₀ 4
    let N₁ : ℕ := max 2 (diagonalRamsey K₁)
    filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
    have hn_ge2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge_RK1 : diagonalRamsey K₁ ≤ n := le_trans (le_max_right _ _) hn
    -- Pick the least `k` such that `n < diagonalRamsey k` (exists since `2^((k-1)/2) ≤ diagonalRamsey k`!).
    have hex_k : ∃ k : ℕ, n < diagonalRamsey k := by
      refine ⟨2 * n + 3, ?_⟩
      have h1 := two_pow_le_diagonalRamsey (show 4 ≤ 2 * n + 3 by omega)
      have h2 : n < 2 ^ ((2 * n + 3 - 1) / 2) := by
        have : (2 * n + 3 - 1) / 2 = n + 1 := by omega
        rw [this]
        exact lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
      exact lt_of_lt_of_le h2 h1
    let k : ℕ := Nat.find hex_k
    have hn_lt_Rk : n < diagonalRamsey k := Nat.find_spec hex_k
    have hk_gt_K1 : K₁ < k := by
      by_contra hle
      push Not at hle
      have hmono : diagonalRamsey k ≤ diagonalRamsey K₁ := diagonalRamsey_mono (by omega) hle
      omega
    have hkm1_ge_K1 : K₁ ≤ k - 1 := by omega
    have hkm1_ge_K0 : K₀ ≤ k - 1 := le_trans (le_max_left _ _) hkm1_ge_K1
    have hRkm1_le_n : diagonalRamsey (k - 1) ≤ n := by
      have hnot := Nat.find_min hex_k (show k - 1 < k by omega)
      omega
    -- Since `n < diagonalRamsey k`, there is a graph `G : SimpleGraph (Fin n)` with no `k`-clique
    -- and no `k`-independent set!
    have hex_G : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
      have hnot_mem : ¬ (∀ C : SimpleGraph (Fin n),
          (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ) := by
        intro hall
        have := Nat.sInf_le (s := {m : ℕ | ∀ C : SimpleGraph (Fin m),
          (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ}) hall
        exact absurd hn_lt_Rk (not_lt_of_ge this)
      push Not at hnot_mem
      obtain ⟨G, hG1, hG2⟩ := hnot_mem
      refine ⟨G, ?_, ?_⟩
      · intro t ht; exact not_nonempty_iff.mpr hG1 ((completeGraph_isContained_iff G).mpr ⟨t, ht⟩)
      · intro t ht; exact not_nonempty_iff.mpr hG2 ((completeGraph_isContained_iff Gᶜ).mpr ⟨t, ht⟩)
    obtain ⟨G, hGclq, hGind⟩ := hex_G
    have hω_le : G.cliqueNum ≤ k - 1 := by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      by_contra hgt; push Not at hgt
      obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (show k ≤ s.card by rw [hs.card_eq]; omega)
      exact hGclq t ⟨fun a ha b hb hab => hs.1 (hts ha) (hts hb) hab, htcard⟩
    have hα_le : ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ k - 1 := by
      intro s hs; by_contra hgt; push Not at hgt
      obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (show k ≤ s.card by omega)
      exact hGind t ((isNClique_compl_iff_indep G t).mpr ⟨htcard, fun a ha b hb hab => hs (hts ha) (hts hb) hab⟩)
    have hχ_ge : n ≤ G.chromaticNumber.toNat * (k - 1) := card_le_chromaticNumber_mul_indep G hα_le
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := Nat.cast_pos.mpr (cliqueNum_pos (by omega) G)
    have hratio_ge : (n : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 ≤ maxChromaticCliqueRatio n := by
      refine le_trans ?_ (maxChromaticCliqueRatio_ge_of_graph G)
      rw [div_le_div_iff₀ (sq_pos_of_pos hkm1_pos) hω_pos]
      have hχ_r : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hχ_ge
      have hω_r : (G.cliqueNum : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hω_le
      nlinarith
    have hRkm1_pos : (0 : ℝ) < (diagonalRamsey (k - 1) : ℝ) := by
      have := two_pow_le_diagonalRamsey (le_trans (le_max_right _ _) hkm1_ge_K1)
      exact Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) this)
    have hlog_ge : (ℓ - δ) * ((k - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
      have h1 : (ℓ - δ) * ((k - 1 : ℕ) : ℝ) < Real.logb 2 (diagonalRamsey (k - 1) : ℝ) :=
        (lt_div_iff₀ hkm1_pos).mp (hK₀ (k - 1) hkm1_ge_K0)
      have h2 : Real.logb 2 (diagonalRamsey (k - 1) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hRkm1_pos (by exact_mod_cast hRkm1_le_n)
      linarith
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn_ge2)
    have hfrac_pos : 0 < (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hsq_lt : (ℓ - δ) ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 < Real.logb 2 (n : ℝ) ^ 2 := by
      have h1 : 0 < (ℓ - δ) * ((k - 1 : ℕ) : ℝ) := mul_pos hℓmδ_pos hkm1_pos
      nlinarith
    have hge_sq : (ℓ - δ) ^ 2 < maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hfrac_pos]
      have h1 : (ℓ - δ) ^ 2 * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) <
          (n : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 := by
        have heq : (ℓ - δ) ^ 2 * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) =
            ((ℓ - δ) ^ 2 * (n : ℝ)) / Real.logb 2 (n : ℝ) ^ 2 := by ring
        rw [heq, div_lt_div_iff₀ (sq_pos_of_pos hlog_pos) (sq_pos_of_pos hkm1_pos)]
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      exact lt_of_lt_of_le h1 hratio_ge
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hupper.and hlower)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN n hn
  constructor <;> linarith

end Erdos627

#print axioms Erdos627.erdos_627.variants.lower
#print axioms Erdos627.erdos_627.variants.upper
#print axioms Erdos627.erdos_627.variants.theta
#print axioms Erdos627.erdos_627.variants.limit_bounds
#print axioms Erdos627.erdos_627.variants.conditional
