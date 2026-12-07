import Mathlib

namespace Erdos509

open Polynomial
open scoped Real

section BoundedDiscCover

universe u v

variable {M : Type u} [MetricSpace M]

/-- An $r$-bounded disc cover of a subset of a metric space $M$
is an indexed family of closed discs whose radii sum to at most $r$. -/
structure BoundedDiscCover (S : Set M) (r : ℝ) (ι : Type v) where
  (C : ι → M)
  (R : ι → ℝ)
  (h_cover : S ⊆ ⋃ (i : ι), Metric.closedBall (C i) (R i))
  (h_summable : Summable (fun i : ι => R i))
  (h_bdd : ∑' i, R i ≤ r)
  (h_pos : ∀ i, 0 < R i)

end BoundedDiscCover

section CartanHelpers

/-- Every monic polynomial `f : ℂ[X]` of degree `n` splits into `n` linear factors. -/
private lemma exists_roots_prod_of_monic (f : ℂ[X]) (hf : f.Monic) :
    ∃ a : Fin f.natDegree → ℂ, ∀ z : ℂ, f.eval z = ∏ j : Fin f.natDegree, (z - a j) := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  have hlen : f.roots.toList.length = f.natDegree := by
    rw [Multiset.length_toList, hcard]
  let a : Fin f.natDegree → ℂ := fun j => f.roots.toList.get ⟨j.1, hlen.symm ▸ j.2⟩
  refine ⟨a, fun z => ?_⟩
  have heval : f.eval z = (f.roots.map fun r => z - r).prod :=
    hsplits.eval_eq_prod_roots_of_monic hf z
  rw [heval]
  have hlist : (f.roots.map fun r => z - r).prod = (f.roots.toList.map fun r => z - r).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rw [hlist]
  have hfin : (f.roots.toList.map fun r => z - r).prod =
      ∏ j : Fin f.roots.toList.length, (z - f.roots.toList.get j) := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hfin]
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun j => ?_
  simp [a]

/-- Elementary inequality `n ^ n ≤ n ! * e ^ n`, hence `1 ≤ n ! * (e / n) ^ n` for `n ≥ 1`. -/
private lemma one_le_factorial_mul_exp_div_pow {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (Nat.factorial n : ℝ) * (rexp 1 / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ n by positivity) (n + 1)
  have hterm : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ ∑ i ∈ Finset.range (n + 1),
      (n : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ rexp (n : ℝ) := hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : (n : ℝ) ^ n ≤ (Nat.factorial n : ℝ) * (rexp 1) ^ n := by
    have h2 : (n : ℝ) ^ n ≤ rexp (n : ℝ) * (Nat.factorial n : ℝ) := (div_le_iff₀ hfac_pos).mp hle
    have hexp : rexp (n : ℝ) = (rexp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, mul_comm] at h2
    exact h2
  rw [div_pow, mul_div_assoc', one_le_div (by positivity)]
  exact h1

/-- Cartan's greedy disc-extraction lemma by strong induction on `S.card`:
for any subset `S` of `n` points `a : Fin n → ℂ` and unit radius `r > 0`, there is a finite list
of pairs `(c, k)` with `k ≥ 1` and `∑ k = S.card` such that any `z` outside
`⋃ (c, k), closedBall c (2 * k * r)` satisfies `#{j ∈ S | dist z (a j) ≤ p * r} < p`
for every `p ≥ 1`. -/
private lemma cartan_greedy_extract {n : ℕ} (a : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      ∃ L : List (ℂ × ℕ),
        (L.map Prod.snd).sum = S.card ∧
        (∀ ck ∈ L, 1 ≤ ck.2) ∧
        (∀ z : ℂ, (∀ ck ∈ L, z ∉ Metric.closedBall ck.1 (2 * (ck.2 : ℝ) * r)) →
          ∀ p : ℕ, 1 ≤ p → (S.filter fun j => dist z (a j) ≤ (p : ℝ) * r).card < p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hScard
    classical
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨[], by simp, by simp, fun z _ p hp => by simp; omega⟩
    · -- Choose the largest `k ≤ S.card` such that some disc of radius `k * r` contains `≥ k` points of `S`.
      let P : ℕ → Prop := fun k =>
        ∃ c : ℂ, k ≤ (S.filter fun j => dist (a j) c ≤ (k : ℝ) * r).card
      have hP1 : P 1 := by
        obtain ⟨j₀, hj₀⟩ := hSne
        refine ⟨a j₀, ?_⟩
        refine Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, ?_⟩⟩
        simp only [dist_self, Nat.cast_one, one_mul]
        exact hr.le
      let k : ℕ := Nat.findGreatest P S.card
      have hk_ge1 : 1 ≤ k := Nat.le_findGreatest (Finset.one_le_card.mpr hSne) hP1
      have hk_le : k ≤ S.card := Nat.findGreatest_le S.card
      have hPk : P k := Nat.findGreatest_spec (m := 1) (Finset.one_le_card.mpr hSne) hP1
      obtain ⟨c, hc⟩ := hPk
      let T : Finset (Fin n) := S.filter fun j => dist (a j) c ≤ (k : ℝ) * r
      have hT_card_eq : T.card = k := by
        refine le_antisymm ?_ hc
        by_contra hgt
        push Not at hgt
        have hT_le_S : T.card ≤ S.card := Finset.card_filter_le _ _
        have hPT : P T.card := by
          refine ⟨c, ?_⟩
          have hsub : T ⊆ S.filter fun j => dist (a j) c ≤ (T.card : ℝ) * r := by
            intro j hj
            rw [Finset.mem_filter] at hj ⊢
            refine ⟨hj.1, hj.2.trans ?_⟩
            have hltR : (k : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hgt.le
            exact mul_le_mul_of_nonneg_right hltR hr.le
          exact Finset.card_le_card hsub
        have hle_k : T.card ≤ k := Nat.le_findGreatest hT_le_S hPT
        omega
      let S' : Finset (Fin n) := S \ T
      have hT_sub : T ⊆ S := Finset.filter_subset _ _
      have hS'_card : S'.card = S.card - k := by
        rw [Finset.card_sdiff_of_subset hT_sub, hT_card_eq]
      have hS'_lt : S'.card < m := by omega
      obtain ⟨L', hL'_sum, hL'_pos, hL'_cov⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨(c, k) :: L', ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hL'_sum, hS'_card]
        omega
      · intro ck hck
        rcases List.mem_cons.mp hck with rfl | hmem
        · exact hk_ge1
        · exact hL'_pos ck hmem
      · intro z hz p hp
        have hz_c : z ∉ Metric.closedBall c (2 * (k : ℝ) * r) :=
          hz (c, k) (List.mem_cons_self ..)
        have hz_L' : ∀ ck ∈ L', z ∉ Metric.closedBall ck.1 (2 * (ck.2 : ℝ) * r) :=
          fun ck hck => hz ck (List.mem_cons_of_mem _ hck)
        let Q : Finset (Fin n) := S.filter fun j => dist z (a j) ≤ (p : ℝ) * r
        by_cases hinter : (Q ∩ T).Nonempty
        · -- If `Q` meets `T`, then `p ≤ Q.card` contradicts `z ∉ closedBall c (2 k r)`.
          by_contra hge
          push Not at hge
          have hp_le_S : p ≤ S.card := hge.trans (Finset.card_filter_le _ _)
          have hPp : P p := by
            refine ⟨z, ?_⟩
            have hQeq : (S.filter fun j => dist (a j) z ≤ (p : ℝ) * r) = Q := by
              congr 1; ext j; rw [dist_comm]
            rw [hQeq]
            exact hge
          have hp_le_k : p ≤ k := Nat.le_findGreatest hp_le_S hPp
          obtain ⟨j₀, hj₀⟩ := hinter
          have hj₀Q : dist z (a j₀) ≤ (p : ℝ) * r := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).1).2
          have hj₀T : dist (a j₀) c ≤ (k : ℝ) * r := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).2).2
          have hpR_le_kR : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp_le_k
          have hdist : dist z c ≤ 2 * (k : ℝ) * r := by
            calc dist z c ≤ dist z (a j₀) + dist (a j₀) c := dist_triangle z (a j₀) c
              _ ≤ (p : ℝ) * r + (k : ℝ) * r := add_le_add hj₀Q hj₀T
              _ ≤ (k : ℝ) * r + (k : ℝ) * r :=
                  add_le_add_left (mul_le_mul_of_nonneg_right hpR_le_kR hr.le) _
              _ = 2 * (k : ℝ) * r := by ring
          exact hz_c (Metric.mem_closedBall.mpr hdist)
        · -- If `Q ∩ T = ∅`, then `Q ⊆ S'`, so `Q.card < p` by the induction hypothesis on `S'`.
          rw [Finset.not_nonempty_iff_eq_empty] at hinter
          have hQ_eq : Q = S'.filter fun j => dist z (a j) ≤ (p : ℝ) * r := by
            ext j
            simp only [Q, S', Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hjS, hjd⟩
              refine ⟨⟨hjS, fun hjT => ?_⟩, hjd⟩
              have : j ∈ Q ∩ T := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hjS, hjd⟩, hjT⟩
              rw [hinter] at this
              exact Finset.notMem_empty j this
            · rintro ⟨⟨hjS, -⟩, hjd⟩
              exact ⟨hjS, hjd⟩
          change Q.card < p
          rw [hQ_eq]
          exact hL'_cov z hz_L' p hp

/-- If `d : Fin n → ℝ` has fewer than `p` values `≤ p * r` for every `1 ≤ p ≤ n`,
then `∏ j, d j > n ! * r ^ n`. -/
private lemma prod_gt_factorial_mul_pow {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hcount : ∀ p : ℕ, 1 ≤ p → (Finset.univ.filter fun j => d j ≤ (p : ℝ) * r).card < p) :
    (Nat.factorial n : ℝ) * r ^ n < ∏ j : Fin n, d j := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  have hgt : ∀ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) * r < d (σ i) := by
    intro i
    by_contra hle
    push Not at hle
    let A : Finset (Fin n) := (Finset.univ.filter fun k : Fin n => k ≤ i).image σ
    have hA_card : A.card = i.1 + 1 := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hset : (Finset.univ.filter fun k : Fin n => k ≤ i) = Finset.Iic i := by
        ext k; simp
      rw [hset, Fin.card_Iic]
    have hA_sub : A ⊆ Finset.univ.filter fun j => d j ≤ ((i.1 + 1 : ℕ) : ℝ) * r := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hki : k ≤ i := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono hki).trans hle⟩
    have hlt := hcount (i.1 + 1) (Nat.succ_pos i.1)
    have hle_card := Finset.card_le_card hA_sub
    omega
  have hprod_eq : ∏ j : Fin n, d j = ∏ i : Fin n, d (σ i) :=
    (Equiv.prod_comp σ d).symm
  rw [hprod_eq]
  have hprod_lt : (∏ i : Fin n, (((i.1 + 1 : ℕ) : ℝ) * r)) < ∏ i : Fin n, d (σ i) := by
    have hgen : ∀ s : Finset (Fin n), s.Nonempty →
        (∏ i ∈ s, (((i.1 + 1 : ℕ) : ℝ) * r)) < ∏ i ∈ s, d (σ i) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert a t ha iht =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        rcases t.eq_empty_or_nonempty with rfl | htne
        · simpa using hgt a
        · exact mul_lt_mul'' (hgt a) (iht htne) (by positivity)
            (Finset.prod_nonneg fun i _ => by positivity)
    exact hgen Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hprod_rhs : (∏ i : Fin n, (((i.1 + 1 : ℕ) : ℝ) * r)) = (Nat.factorial n : ℝ) * r ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k => k + 1) n, Finset.prod_range_add_one_eq_factorial]
  rwa [hprod_rhs] at hprod_lt

end CartanHelpers

/--
Let $f(z) ∈ ℂ[z]$ be a monic non-constant polynomial. Can the set
$\{z ∈ ℂ : |f(z)| ≤ 1\}$
be covered by a set of closed discs the sum of whose radii is $≤ 2e$?
Solution: True. This is due to Cartan.
See *Sur les systèmes de fonctions holomorphes à variétés linéaires
lacunaires et leurs applications*, Henri Cartan,
http://www.numdam.org/article/ASENS_1928_3_45__255_0.pdf
-/
theorem erdos_509.variants.Cartan_bound : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} (2*rexp 1) ι) := by
  intro f hf hdeg
  let n := f.natDegree
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hdeg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨a, ha⟩ := exists_roots_prod_of_monic f hf
  let r : ℝ := rexp 1 / (n : ℝ)
  have hr_pos : 0 < r := by positivity
  obtain ⟨L, hL_sum, hL_pos, hL_cov⟩ :=
    cartan_greedy_extract a hr_pos n Finset.univ (by simp [n])
  refine ⟨Fin L.length, ⟨?_⟩⟩
  refine
    { C := fun i => (L.get i).1
      R := fun i => 2 * ((L.get i).2 : ℝ) * r
      h_cover := ?_
      h_summable := (hasSum_fintype _).summable
      h_bdd := ?_
      h_pos := ?_ }
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    have hz_out : ∀ ck ∈ L, z ∉ Metric.closedBall ck.1 (2 * (ck.2 : ℝ) * r) := by
      intro ck hck
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hck
      exact hnot i
    have hcount := hL_cov z hz_out
    have hgt := prod_gt_factorial_mul_pow hn (fun j => dist z (a j)) hr_pos hcount
    have h1 := one_le_factorial_mul_exp_div_pow hn
    have hnorm : ‖f.eval z‖ = ∏ j : Fin n, dist z (a j) := by
      rw [ha z, norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [dist_eq_norm]
    have : 1 < ‖f.eval z‖ := by rw [hnorm]; exact lt_of_le_of_lt h1 hgt
    linarith
  · rw [tsum_fintype]
    have hsum_k : (∑ i : Fin L.length, ((L.get i).2 : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_sum]
      have hlist : (∑ i : Fin L.length, (L.get i).2) = (L.map Prod.snd).sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      rw [hlist, hL_sum, Finset.card_univ, Fintype.card_fin]
    have htotal : (∑ i : Fin L.length, 2 * ((L.get i).2 : ℝ) * r) = 2 * rexp 1 := by
      calc (∑ i : Fin L.length, 2 * ((L.get i).2 : ℝ) * r)
          = 2 * (∑ i : Fin L.length, ((L.get i).2 : ℝ)) * r := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = 2 * (n : ℝ) * (rexp 1 / (n : ℝ)) := by rw [hsum_k]
        _ = 2 * rexp 1 := by field_simp
    exact htotal.le
  · intro i
    have hk : 1 ≤ (L.get i).2 := hL_pos (L.get i) (List.get_mem L i)
    have hk_pos : (0 : ℝ) < ((L.get i).2 : ℝ) := by exact_mod_cast hk
    positivity

end Erdos509

#print axioms Erdos509.erdos_509.variants.Cartan_bound
