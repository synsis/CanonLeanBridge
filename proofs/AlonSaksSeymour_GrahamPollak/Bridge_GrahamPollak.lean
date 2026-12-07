import Mathlib

/-!
# Standalone Lean 4 Proof of `AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak`

Target: `FormalConjectures/Wikipedia/AlonSaksSeymourConjecture.lean#L86-L88`
(`AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak`,
`@[category research solved, AMS 5]`).

Proof:
- Upper bound `≤ n - 1`: star decomposition $A_i = \{i\}$, $B_i = \{j \in \mathrm{Fin}\,n : i < j\}$
  for $i \in \mathrm{Fin}(n - 1)$.
- Lower bound `n - 1 ≤ k`: Tverberg's (1982) linear algebra proof of the Graham–Pollak theorem (1971).
  If $k < n - 1$, pick nonzero $x \in \mathbb{R}^n$ with $\sum_u x_u = 0$ and
  $\sum_{u \in A_i} x_u = 0$ for all $i \in \mathrm{Fin}\,k$. Then
  $0 = (\sum_u x_u)^2 = \sum_u x_u^2 + 2 \sum_i (\sum_{u \in A_i} x_u)(\sum_{v \in B_i} x_v)
     = \sum_u x_u^2 > 0$, contradiction.
-/

open SimpleGraph Finset

namespace AlonSaksSeymourConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Verbatim definitions from `FormalConjectures/Wikipedia/AlonSaksSeymourConjecture.lean`
def InBiclique (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

structure IsBicliquePartition (G : SimpleGraph V) (k : ℕ) (A B : Fin k → Finset V) : Prop where
  disjoint : ∀ i, Disjoint (A i) (B i)
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, InBiclique (A i) (B i) u v
  unique : ∀ u v i j, InBiclique (A i) (B i) u v → InBiclique (A j) (B j) u v → i = j

noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset V, IsBicliquePartition G k A B}

/-- Star decomposition of `K_n` into `n - 1` bicliques. -/
private lemma exists_bicliquePartition_completeGraph (n : ℕ) :
    ∃ A B : Fin (n - 1) → Finset (Fin n),
      IsBicliquePartition (completeGraph (Fin n)) (n - 1) A B := by
  let A : Fin (n - 1) → Finset (Fin n) := fun i => {⟨i.1, by omega⟩}
  let B : Fin (n - 1) → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => i.1 < j.1)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_singleton] at hxA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
    subst hxA
    dsimp at hxB; omega
  · intro u v
    simp only [completeGraph, top_adj, InBiclique, A, B, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro huv
      have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨u.1, by omega⟩, Or.inl ⟨Fin.ext rfl, hlt⟩⟩
      · refine ⟨⟨v.1, by omega⟩, Or.inr ⟨hgt, Fin.ext rfl⟩⟩
    · rintro ⟨i, ⟨rfl, hlt⟩ | ⟨hgt, rfl⟩⟩
      · intro h; subst h; dsimp at hlt; omega
      · intro h; subst h; dsimp at hgt; omega
  · intro u v i j hi hj
    simp only [InBiclique, A, B, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hj
    rcases hi with ⟨rfl, h1⟩ | ⟨h1, rfl⟩ <;> rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h := congrArg Fin.val h2; dsimp at h; exact Fin.ext h
    · have h := congrArg Fin.val h3; dsimp at h h1 h2; omega
    · have h := congrArg Fin.val h2; dsimp at h h1 h3; omega
    · have h := congrArg Fin.val h3; dsimp at h; exact Fin.ext h

/-- Tverberg's linear algebra lower bound: any biclique partition of `K_n` has at least `n - 1`
bicliques. -/
private lemma sub_one_le_of_isBicliquePartition {n k : ℕ} {A B : Fin k → Finset (Fin n)}
    (hpart : IsBicliquePartition (completeGraph (Fin n)) k A B) : n - 1 ≤ k := by
  by_contra hlt
  have hk_lt : k + 1 < n := by omega
  -- Construct linear map `L : (Fin n → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)` with `∑ x = 0` and
  -- `∑_{u ∈ A i} x_u = 0` for all `i : Fin k`.
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    LinearMap.pi fun r : Fin (k + 1) =>
      if hr : r.1 = 0 then
        { toFun := fun x => ∑ u : Fin n, x u
          map_add' := fun x y => by simp [Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum] }
      else
        { toFun := fun x => ∑ u ∈ A ⟨r.1 - 1, by omega⟩, x u
          map_add' := fun x y => by simp [Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin (k + 1) → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    rw [Module.finrank_pi, Fintype.card_fin] at h2
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hx_ker
  have hsum_all : ∑ u : Fin n, x u = 0 := by
    have h0 := congrFun hx_ker ⟨0, by omega⟩
    simpa [L] using h0
  have hsum_A : ∀ i : Fin k, ∑ u ∈ A i, x u = 0 := by
    intro i
    have hi := congrFun hx_ker ⟨i.1 + 1, by omega⟩
    have hne0 : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)).1 ≠ 0 := by simp
    have hEq : (⟨(⟨i.1 + 1, by omega⟩ : Fin (k + 1)).1 - 1, by omega⟩ : Fin k) = i :=
      Fin.ext (by simp)
    simpa [L, hne0, hEq] using hi
  -- Expand `(∑ u, x u)^2 = ∑ u, (x u)^2 + ∑_{(u, v), u ≠ v} x u * x v`.
  have hdiag : (∑ u : Fin n, x u) ^ 2 =
      (∑ u : Fin n, (x u) ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hpart_prod : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) := by
      ext p; simp [em]
    have hdisj_prod : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2)
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have huniv : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) = Finset.univ :=
      Finset.univ_product_univ
    rw [huniv]
    conv_lhs => rw [hpart_prod]
    rw [Finset.sum_union hdisj_prod]
    congr 1
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ p.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂))
    · intro u _
      exact ⟨(u, u), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, sq]
  -- Partition the off-diagonal pairs by the unique biclique `i : Fin k` containing `(p.1, p.2)`.
  have hoff_zero :
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 = 0 := by
    let S : Fin k → Finset (Fin n × Fin n) := fun i => (A i ×ˢ B i) ∪ (B i ×ˢ A i)
    have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := by
      intro i _ j _ hij
      show Disjoint (S i) (S j)
      rw [Finset.disjoint_left]
      intro p hpi hpj
      have h1 : InBiclique (A i) (B i) p.1 p.2 := by
        simpa [S, InBiclique] using hpi
      have h2 : InBiclique (A j) (B j) p.1 p.2 := by
        simpa [S, InBiclique] using hpj
      exact hij (hpart.unique p.1 p.2 i j h1 h2)
    have hS_union : (Finset.univ : Finset (Fin k)).biUnion S =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S,
        Finset.mem_union, Finset.mem_product]
      have hadj := hpart.adj_iff u v
      simpa [completeGraph, top_adj, InBiclique] using hadj.symm
    rw [← hS_union, Finset.sum_biUnion hS_disj]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hAB_disj : Disjoint (A i ×ˢ B i) (B i ×ˢ A i) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_product] at h1 h2
      exact Finset.disjoint_left.mp (hpart.disjoint i) h1.1 h2.1
    simp only [S, Finset.sum_union hAB_disj, Finset.sum_product]
    have h1 : ∑ u ∈ A i, ∑ v ∈ B i, x u * x v = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_A i, zero_mul]
    have h2 : ∑ v ∈ B i, ∑ u ∈ A i, x v * x u = 0 := by
      simp_rw [← Finset.mul_sum, hsum_A i, mul_zero, Finset.sum_const_zero]
    linarith
  have hsq_zero : ∑ u : Fin n, (x u) ^ 2 = 0 := by
    rw [hsum_all, zero_pow (by norm_num), hoff_zero, add_zero] at hdiag
    exact hdiag.symm
  have hsq_pos : 0 < ∑ u : Fin n, (x u) ^ 2 := by
    have hex : ∃ u : Fin n, x u ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_ne (funext h)
    obtain ⟨u₀, hu₀⟩ := hex
    exact Finset.sum_pos' (fun u _ => sq_nonneg (x u)) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  linarith

theorem alon_saks_seymour_conjecture.variants.graham_pollak (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  unfold bicliquePartitionNumber
  apply le_antisymm
  · exact Nat.sInf_le (exists_bicliquePartition_completeGraph n)
  · refine le_csInf ⟨n - 1, exists_bicliquePartition_completeGraph n⟩ ?_
    rintro k ⟨A, B, hpart⟩
    exact sub_one_le_of_isBicliquePartition hpart

end AlonSaksSeymourConjecture

#print axioms AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak
