import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1121.lean`

Proves `Erdos1121.erdos_1121.variants.higher_dimension` (Goodman–Goodman [GoGo45], higher-dimensional
ball covering theorem): if balls $B(c_i, r_i)$ in $\mathbb{R}^d$ cannot be strictly separated by any
hyperplane disjoint from all the balls, then they are covered by the ball of radius $\sum_i r_i$
centred at the radius-weighted centroid $z = (\sum_i r_i)^{-1} \sum_i r_i c_i$.
-/

namespace BridgeErdos1121

open Finset

private lemma telescoping_sum (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (g (j + 1) - g j) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hka ih =>
    rw [Finset.sum_Ico_succ_top hka, ih]
    ring

/-- Core 1D lemma: if closed intervals $[x_i - r_i, x_i + r_i]$ ($r_i > 0$, $n \ge 1$) have no gap
between $A = \min_i (x_i - r_i)$ and $B = \max_i (x_i + r_i)$, then
$R \cdot B - \sum_i r_i x_i \le R^2$, where $R = \sum_i r_i$. -/
private lemma one_dim_centroid_bound {n : ℕ} [NeZero n] (x r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (A B : ℝ)
    (hA_le : ∀ i, A ≤ x i - r i) (hA_mem : ∃ i, x i - r i = A)
    (hB_ge : ∀ i, x i + r i ≤ B) (hB_mem : ∃ i, x i + r i = B)
    (hnogap : ∀ t : ℝ, A < t → t < B → ∃ i, x i - r i ≤ t ∧ t ≤ x i + r i) :
    (∑ i, r i) * B - ∑ i, r i * x i ≤ (∑ i, r i) ^ 2 := by
  classical
  -- Collect all endpoints {x i - r i} ∪ {x i + r i} and sort them strictly increasingly.
  let pts : Finset ℝ :=
    (Finset.univ.image fun i => x i - r i) ∪ (Finset.univ.image fun i => x i + r i)
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_nodup : L.Nodup := pts.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted ⊢
    intro i j hi hj hij
    have hle := hL_sorted i j hi hj hij
    have hne : L[i] ≠ L[j] := by
      intro heq
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hL_nodup) heq
      have : i = j := congrArg Fin.val hfin
      omega
    exact lt_of_le_of_ne hle hne
  have hmem_L : ∀ y, y ∈ L ↔ y ∈ pts := fun y => pts.mem_sort (· ≤ ·)
  have hA_pts : A ∈ pts := by
    obtain ⟨i, rfl⟩ := hA_mem
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hB_pts : B ∈ pts := by
    obtain ⟨i, rfl⟩ := hB_mem
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hAB : A < B := by
    obtain ⟨i, rfl⟩ := hA_mem
    have h1 : x i - r i < x i + r i := by linarith [hr i]
    exact lt_of_lt_of_le h1 (hB_ge i)
  have hL_len_ge : 2 ≤ L.length := by
    have hA_in : A ∈ L := (hmem_L A).mpr hA_pts
    have hB_in : B ∈ L := (hmem_L B).mpr hB_pts
    obtain ⟨iA, hiA, hLA⟩ := List.mem_iff_getElem.mp hA_in
    obtain ⟨iB, hiB, hLB⟩ := List.mem_iff_getElem.mp hB_in
    have hne : iA ≠ iB := by
      intro h; subst h; linarith
    omega
  let m : ℕ := L.length - 1
  have hm_pos : 0 < m := by omega
  have hL_len : L.length = m + 1 := by omega
  let t : ℕ → ℝ := fun k => if hk : k < L.length then L[k] else B
  have ht_strict : ∀ j k, j < k → k ≤ m → t j < t k := by
    intro j k hjk hkm
    have hj : j < L.length := by omega
    have hk : k < L.length := by omega
    simp only [t, hj, hk, dite_true]
    exact (List.pairwise_iff_getElem.mp hL_lt) j k hj hk hjk
  have ht_mono : ∀ j k, j ≤ k → k ≤ m → t j ≤ t k := by
    intro j k hjk hkm
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (ht_strict j k hlt hkm)
  have hpts_bounds : ∀ y ∈ pts, A ≤ y ∧ y ≤ B := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨hA_le i, by linarith [hr i, hB_ge i]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨by linarith [hr i, hA_le i], hB_ge i⟩
  have ht_zero : t 0 = A := by
    have h0 : 0 < L.length := by omega
    simp only [t, h0, dite_true]
    obtain ⟨iA, hiA, hLA⟩ := List.mem_iff_getElem.mp ((hmem_L A).mpr hA_pts)
    have h1 : A ≤ L[0] := (hpts_bounds L[0] ((hmem_L _).mp (List.getElem_mem h0))).1
    have h2 : L[0] ≤ A := by
      rw [← hLA]
      rcases Nat.eq_zero_or_pos iA with rfl | hpos
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hL_lt) 0 iA h0 hiA hpos)
    linarith
  have ht_last : t m = B := by
    have hm : m < L.length := by omega
    simp only [t, hm, dite_true]
    obtain ⟨iB, hiB, hLB⟩ := List.mem_iff_getElem.mp ((hmem_L B).mpr hB_pts)
    have h1 : L[m] ≤ B := (hpts_bounds L[m] ((hmem_L _).mp (List.getElem_mem hm))).2
    have h2 : B ≤ L[m] := by
      rw [← hLB]
      rcases eq_or_lt_of_le (show iB ≤ m by omega) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hL_lt) iB m hiB hm hlt)
    linarith
  -- For each i, find indices a i < b i in [0, m] with t (a i) = x i - r i and t (b i) = x i + r i.
  have hex_left : ∀ i : Fin n, ∃ a ≤ m, t a = x i - r i := by
    intro i
    have hmem : x i - r i ∈ L := (hmem_L _).mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨a, ha, hLa⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨a, by omega, by simp [t, ha, hLa]⟩
  have hex_right : ∀ i : Fin n, ∃ b ≤ m, t b = x i + r i := by
    intro i
    have hmem : x i + r i ∈ L := (hmem_L _).mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨b, hb, hLb⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨b, by omega, by simp [t, hb, hLb]⟩
  choose a ha_le ha_eq using hex_left
  choose b hb_le hb_eq using hex_right
  have hab : ∀ i : Fin n, a i < b i := by
    intro i
    by_contra hnot
    have hle : b i ≤ a i := le_of_not_gt hnot
    have := ht_mono (b i) (a i) hle (ha_le i)
    rw [ha_eq i, hb_eq i] at this
    linarith [hr i]
  -- Define coverage count c j for elementary interval [t j, t (j + 1)], j ∈ range m.
  let covers (j : ℕ) (i : Fin n) : Prop := a i ≤ j ∧ j < b i
  let covCount (j : ℕ) : ℕ := (Finset.univ.filter fun i : Fin n => covers j i).card
  -- Every elementary interval [t j, t (j+1)] is covered by at least one ball: covCount j ≥ 1.
  have hcov_ge_one : ∀ j ∈ Finset.range m, (1 : ℝ) ≤ (covCount j : ℝ) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hlt : t j < t (j + 1) := ht_strict j (j + 1) (Nat.lt_succ_self j) (by omega)
    let mid : ℝ := (t j + t (j + 1)) / 2
    have hA_mid : A < mid := by
      have : A ≤ t j := by rw [← ht_zero]; exact ht_mono 0 j (Nat.zero_le _) (by omega)
      dsimp only [mid]; linarith
    have hmid_B : mid < B := by
      have : t (j + 1) ≤ B := by rw [← ht_last]; exact ht_mono (j + 1) m (by omega) le_rfl
      dsimp only [mid]; linarith
    obtain ⟨i, hi_lo, hi_hi⟩ := hnogap mid hA_mid hmid_B
    have hai : a i ≤ j := by
      by_contra hnot
      have hge : j + 1 ≤ a i := by omega
      have h1 : t (j + 1) ≤ t (a i) := ht_mono (j + 1) (a i) hge (ha_le i)
      rw [ha_eq i] at h1
      dsimp only [mid] at hi_lo; linarith
    have hbi : j < b i := by
      by_contra hnot
      have hle : b i ≤ j := by omega
      have h1 : t (b i) ≤ t j := ht_mono (b i) j hle (by omega)
      rw [hb_eq i] at h1
      dsimp only [mid] at hi_hi; linarith
    have hmem : i ∈ Finset.univ.filter (fun i : Fin n => covers j i) := by
      simp [covers, hai, hbi]
    have hpos : 1 ≤ covCount j := Finset.card_pos.mpr ⟨i, hmem⟩
    exact_mod_cast hpos
  -- Identity for swapping ∑ j (covCount j) * (g (j+1) - g j) = ∑ i (g (b i) - g (a i)).
  have hswap : ∀ g : ℕ → ℝ,
      ∑ j ∈ Finset.range m, (covCount j : ℝ) * (g (j + 1) - g j) =
        ∑ i : Fin n, (g (b i) - g (a i)) := by
    intro g
    have h1 : ∀ j ∈ Finset.range m,
        (covCount j : ℝ) * (g (j + 1) - g j) =
          ∑ i : Fin n, if covers j i then (g (j + 1) - g j) else 0 := by
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : (Finset.range m).filter (fun j => covers j i) = Finset.Ico (a i) (b i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, covers]
      have hbi : b i ≤ m := hb_le i
      omega
    rw [← Finset.sum_filter, hset]
    exact telescoping_sum g (a i) (b i) (le_of_lt (hab i))
  -- Apply hswap to g₁(k) = t k and g₂(k) = (t k)^2 / 2.
  have hsum1 : ∑ j ∈ Finset.range m, (covCount j : ℝ) * (t (j + 1) - t j) =
      2 * ∑ i : Fin n, r i := by
    rw [hswap t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha_eq i, hb_eq i]; ring
  have hsum2 : ∑ j ∈ Finset.range m, (covCount j : ℝ) * ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2) =
      2 * ∑ i : Fin n, r i * x i := by
    rw [hswap (fun k => (t k) ^ 2 / 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha_eq i, hb_eq i]; ring
  -- Combine into 2 * (R * B - ∑ r_i x_i).
  let R : ℝ := ∑ i : Fin n, r i
  have hcomb : 2 * (R * B - ∑ i : Fin n, r i * x i) =
      ∑ j ∈ Finset.range m, (covCount j : ℝ) *
        (B * (t (j + 1) - t j) - ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2)) := by
    have hR : 2 * (R * B) = B * (2 * R) := by ring
    rw [mul_sub, hR, ← hsum1, ← hsum2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Split covCount j = 1 + (covCount j - 1) and upper bound each term.
  have hterm_le : ∀ j ∈ Finset.range m,
      (covCount j : ℝ) * (B * (t (j + 1) - t j) - ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2)) ≤
        (B * (t (j + 1) - t j) - ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2)) +
          ((covCount j : ℝ) - 1) * (B - A) * (t (j + 1) - t j) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hdt : 0 ≤ t (j + 1) - t j :=
      sub_nonneg.mpr (le_of_lt (ht_strict j (j + 1) (Nat.lt_succ_self j) (by omega)))
    have hc1 : 0 ≤ (covCount j : ℝ) - 1 := sub_nonneg.mpr (hcov_ge_one j hj)
    have hAj : A ≤ t j := by rw [← ht_zero]; exact ht_mono 0 j (Nat.zero_le _) (by omega)
    have hAj1 : A ≤ t (j + 1) := by rw [← ht_zero]; exact ht_mono 0 (j + 1) (Nat.zero_le _) (by omega)
    have hfac : B * (t (j + 1) - t j) - ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2) =
        (t (j + 1) - t j) * (B - (t j + t (j + 1)) / 2) := by ring
    have hmid_le : B - (t j + t (j + 1)) / 2 ≤ B - A := by linarith
    have hprod : ((covCount j : ℝ) - 1) * ((t (j + 1) - t j) * (B - (t j + t (j + 1)) / 2)) ≤
        ((covCount j : ℝ) - 1) * ((t (j + 1) - t j) * (B - A)) := by
      gcongr
    linarith
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [Finset.sum_add_distrib] at hsum_le
  -- Compute the first sum (telescoping to (B - A)^2 / 2).
  have hpart1 :
      ∑ j ∈ Finset.range m, (B * (t (j + 1) - t j) - ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2)) =
        (B - A) ^ 2 / 2 := by
    have h1 : ∑ j ∈ Finset.range m, (t (j + 1) - t j) = B - A := by
      rw [← Nat.Ico_zero_eq_range, telescoping_sum t 0 m (Nat.zero_le m), ht_last, ht_zero]
    have h2 : ∑ j ∈ Finset.range m, ((t (j + 1)) ^ 2 / 2 - (t j) ^ 2 / 2) =
        B ^ 2 / 2 - A ^ 2 / 2 := by
      rw [← Nat.Ico_zero_eq_range, telescoping_sum (fun k => (t k) ^ 2 / 2) 0 m (Nat.zero_le m),
        ht_last, ht_zero]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    ring
  -- Compute the second sum (= (B - A) * (2 * R - (B - A))).
  have hpart2 :
      ∑ j ∈ Finset.range m, ((covCount j : ℝ) - 1) * (B - A) * (t (j + 1) - t j) =
        (B - A) * (2 * R - (B - A)) := by
    have h1 : ∑ j ∈ Finset.range m, (t (j + 1) - t j) = B - A := by
      rw [← Nat.Ico_zero_eq_range, telescoping_sum t 0 m (Nat.zero_le m), ht_last, ht_zero]
    have hrewrite :
        ∑ j ∈ Finset.range m, ((covCount j : ℝ) - 1) * (B - A) * (t (j + 1) - t j) =
          (B - A) * (∑ j ∈ Finset.range m, (covCount j : ℝ) * (t (j + 1) - t j) -
            ∑ j ∈ Finset.range m, (t (j + 1) - t j)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrewrite, hsum1, h1]
  -- Finish by completing the square: (B - A)^2 / 2 + (B - A)(2R - (B - A)) = 2R^2 - (2R - (B-A))^2 / 2 ≤ 2R^2.
  rw [hpart1, hpart2] at hsum_le
  have hsq : 0 ≤ (2 * R - (B - A)) ^ 2 := sq_nonneg _
  nlinarith

namespace Erdos1121

open scoped EuclideanGeometry

theorem erdos_1121.variants.higher_dimension {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), v ≠ 0 →
      (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
      (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i))) :
    ∃ z : EuclideanSpace ℝ (Fin d),
      (⋃ i, Metric.closedBall (c i) (r i)) ⊆ Metric.closedBall z (∑ i, r i) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    intro p hp
    simp at hp
  have : NeZero n := ⟨hn⟩
  let R : ℝ := ∑ i : Fin n, r i
  have hR_pos : 0 < R :=
    Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  let z : EuclideanSpace ℝ (Fin d) := R⁻¹ • ∑ i : Fin n, r i • c i
  refine ⟨z, ?_⟩
  intro p hp
  rw [Set.mem_iUnion] at hp
  obtain ⟨i₀, hi₀⟩ := hp
  rw [Metric.mem_closedBall, dist_eq_norm] at hi₀ ⊢
  by_cases hpz : p = z
  · rw [hpz, sub_self, norm_zero]
    exact le_of_lt hR_pos
  have hnorm_pos : 0 < ‖p - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpz)
  let v : EuclideanSpace ℝ (Fin d) := ‖p - z‖⁻¹ • (p - z)
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hv_pz : inner ℝ v (p - z) = ‖p - z‖ := by
    simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  let x : Fin n → ℝ := fun i => inner ℝ v (c i)
  -- Express inner ℝ v z in terms of x.
  have hv_z : inner ℝ v z = R⁻¹ * ∑ i : Fin n, r i * x i := by
    simp only [z, inner_smul_right, inner_sum, x]
  -- Define A = min_i (x i - r i) and B = max_i (x i + r i).
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  let A : ℝ := Finset.univ.inf' huniv (fun i => x i - r i)
  let B : ℝ := Finset.univ.sup' huniv (fun i => x i + r i)
  have hA_le : ∀ i, A ≤ x i - r i := fun i =>
    Finset.inf'_le (f := fun i => x i - r i) (Finset.mem_univ i)
  have hB_ge : ∀ i, x i + r i ≤ B := fun i =>
    Finset.le_sup' (f := fun i => x i + r i) (Finset.mem_univ i)
  have hA_mem : ∃ i, x i - r i = A := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' huniv (fun i => x i - r i)
    exact ⟨i, hi.symm⟩
  have hB_mem : ∃ i, x i + r i = B := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' huniv (fun i => x i + r i)
    exact ⟨i, hi.symm⟩
  -- Bound inner ℝ v p ≤ B.
  have hv_p_le : inner ℝ v p ≤ B := by
    have hdiff : inner ℝ v p - x i₀ ≤ r i₀ := by
      have h1 : inner ℝ v p - x i₀ = inner ℝ v (p - c i₀) := by
        simp [x, inner_sub_right]
      rw [h1]
      calc inner ℝ v (p - c i₀) ≤ ‖v‖ * ‖p - c i₀‖ := real_inner_le_norm v (p - c i₀)
        _ = ‖p - c i₀‖ := by rw [hv_norm, one_mul]
        _ ≤ r i₀ := hi₀
    linarith [hB_ge i₀]
  -- Non-separation on ℝ from hsep.
  have hnogap : ∀ t : ℝ, A < t → t < B → ∃ i, x i - r i ≤ t ∧ t ≤ x i + r i := by
    intro t hAt htB
    by_contra hnot
    push Not at hnot
    have hdisj : ∀ i, ∀ q ∈ Metric.closedBall (c i) (r i), inner ℝ v q ≠ t := by
      intro i q hq heq
      rw [Metric.mem_closedBall, dist_eq_norm] at hq
      have habs : |inner ℝ v q - x i| ≤ r i := by
        have h1 : inner ℝ v q - x i = inner ℝ v (q - c i) := by
          simp [x, inner_sub_right]
        rw [h1]
        calc |inner ℝ v (q - c i)| ≤ ‖v‖ * ‖q - c i‖ := abs_real_inner_le_norm v (q - c i)
          _ = ‖q - c i‖ := by rw [hv_norm, one_mul]
          _ ≤ r i := hq
      rw [heq] at habs
      rw [abs_le] at habs
      have hhi := hnot i (by linarith)
      linarith
    rcases hsep v t hv_ne hdisj with hlt | hgt
    · obtain ⟨iB, hiB⟩ := hB_mem
      have h1 : x iB < t := hlt iB
      have h2 : x iB - r iB ≤ t := by linarith [hr iB]
      have h3 : x iB + r iB < t := hnot iB h2
      linarith
    · obtain ⟨iA, hiA⟩ := hA_mem
      have h1 : t < x iA := hgt iA
      have h2 : t < x iA - r iA := by
        by_contra hle
        push Not at hle
        have := hnot iA hle
        linarith [hr iA]
      linarith
  -- Apply the 1D centroid bound.
  have h1d := one_dim_centroid_bound x r hr A B hA_le hA_mem hB_ge hB_mem hnogap
  have hB_sub : B - inner ℝ v z ≤ R := by
    rw [hv_z]
    have hmul : R * (B - R⁻¹ * ∑ i : Fin n, r i * x i) ≤ R * R := by
      have : R * (B - R⁻¹ * ∑ i : Fin n, r i * x i) = R * B - ∑ i : Fin n, r i * x i := by
        field_simp [hR_pos.ne']
      rw [this]
      simpa [sq] using h1d
    exact le_of_mul_le_mul_left hmul hR_pos
  have hnorm_eq : ‖p - z‖ = inner ℝ v p - inner ℝ v z := by
    rw [← hv_pz, inner_sub_right]
  linarith

end Erdos1121

end BridgeErdos1121

#print axioms BridgeErdos1121.Erdos1121.erdos_1121.variants.higher_dimension
