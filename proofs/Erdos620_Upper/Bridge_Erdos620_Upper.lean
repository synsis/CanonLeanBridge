import Papers.arxiv_2401_02548.MainTheorem

open Asymptotics Filter

namespace Erdos620

scoped notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/
noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

private lemma triangleFreeNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    triangleFreeNumber G ≤ Fintype.card V := by
  classical
  unfold triangleFreeNumber
  apply Finset.sup_le
  intro S _
  simpa using Finset.card_le_card (Finset.subset_univ S)

private lemma f_le_self (n : ℕ) : f n ≤ n := by
  calc f n ≤ triangleFreeNumber (⊥ : SimpleGraph (Fin n)) :=
        Nat.sInf_le ⟨⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩
    _ ≤ n := by simpa using triangleFreeNumber_le_card (⊥ : SimpleGraph (Fin n))

private lemma f_le_erdosRogers (n : ℕ) :
    f n ≤ Papers.arxiv_2401_02548.erdosRogers 3 n := by
  classical
  rw [Papers.arxiv_2401_02548.erdosRogers_le_iff (by decide : 1 ≤ 3) (f_le_self n)]
  intro G hG
  have hfn_le : f n ≤ triangleFreeNumber G := Nat.sInf_le ⟨G, hG, rfl⟩
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.powerset.filter (fun S : Finset (Fin n) => G.CliqueFreeOn (S : Set (Fin n)) 3)
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact SimpleGraph.cliqueFreeOn_of_card_lt G (by simp)
  obtain ⟨X, hXF, hXmax⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  have hXcf_on : G.CliqueFreeOn (X : Set (Fin n)) 3 := (Finset.mem_filter.mp hXF).2
  have hXcf : (G.induce (X : Set (Fin n))).CliqueFree 3 :=
    Papers.arxiv_2401_02548.induce_cliqueFree_iff.mpr fun Y hYX hY3 hYc ↦
      hXcf_on (Finset.coe_subset.mpr hYX) ⟨hYc, hY3⟩
  have hXcard : triangleFreeNumber G = X.card := by
    simpa [triangleFreeNumber, F] using hXmax
  have hhas : Papers.arxiv_2401_02548.HasCliqueFreeSubgraph G 3 X.card := ⟨X, rfl, hXcf⟩
  exact Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_mono_right (hXcard ▸ hfn_le) hhas

/--
The best known upper bound from Mubayi and Verstraëte [MuVe24]:
$f(n) \ll n^{1/2} \log n$.
This improves Wolfovitz's $f(n) \ll n^{1/2} (\log n)^{120}$ [Wo13], which in turn improved
Bollobás and Hind's $f(n) \ll n^{7/10 + o(1)}$ [BoHi91].
-/
theorem erdos_620.variants.upper_mubayi_verstraete :
    (fun n : ℕ => (f n : ℝ)) ≪ (fun n : ℕ => Real.sqrt n * Real.log n) := by
  have hbig : (fun n : ℕ ↦ (Papers.arxiv_2401_02548.erdosRogers 3 n : ℝ)) =O[atTop]
      fun n : ℕ ↦ Real.sqrt n * Real.log n :=
    Papers.arxiv_2401_02548.erdosRogers_isBigO (le_refl 3)
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans hbig
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (f_le_erdosRogers n)

end Erdos620

#print axioms Erdos620.erdos_620.variants.upper_mubayi_verstraete
