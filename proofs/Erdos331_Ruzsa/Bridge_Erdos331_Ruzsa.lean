import Mathlib

open Nat Filter
open scoped Asymptotics Topology

namespace Erdos331

private lemma harmonic_ge_half_mul (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Finset.sum_range_add]
    have hblock : (1 : ℝ) / 2 ≤
        ∑ i ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + i : ℕ) : ℝ) + 1) := by
      have hterm : ∀ i ∈ Finset.range (2 ^ m),
          (1 : ℝ) / (2 * (2 ^ m : ℝ)) ≤ (1 : ℝ) / (((2 ^ m + i : ℕ) : ℝ) + 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        apply one_div_le_one_div_of_le
        · positivity
        · push_cast
          have hi' : (i : ℝ) + 1 ≤ (2 ^ m : ℝ) := by exact_mod_cast hi
          linarith
      calc
        (1 : ℝ) / 2 = ∑ _i ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (2 ^ m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hpos]
        _ ≤ ∑ i ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + i : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum hterm
    push_cast at hblock ⊢
    linarith

private lemma sqrt_succ_sub_sqrt_sq_ge (j : ℕ) :
    (1 : ℝ) / (4 * ((j : ℝ) + 1)) ≤ (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsq1 : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt hj1.le
  have hsq0 : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt hj0
  have hdiff : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
      (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) = 1 := by
    nlinarith [hsq1, hsq0]
  have hsum_pos : 0 < Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) := by
    have : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hj1
    have : 0 ≤ Real.sqrt (j : ℝ) := Real.sqrt_nonneg _
    linarith
  have hsum_le : Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j : ℝ) + 1) := by
    have : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hge : (1 : ℝ) / (2 * Real.sqrt ((j : ℝ) + 1)) ≤
      Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ) := by
    have h1 : Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ) =
        1 / (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) := by
      field_simp [hsum_pos.ne']
      linarith
    rw [h1]
    exact one_div_le_one_div_of_le hsum_pos hsum_le
  have hnonneg : (0 : ℝ) ≤ 1 / (2 * Real.sqrt ((j : ℝ) + 1)) := by positivity
  have hsq := sq_le_sq' (by linarith) hge
  calc
    (1 : ℝ) / (4 * ((j : ℝ) + 1)) = (1 / (2 * Real.sqrt ((j : ℝ) + 1))) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, hsq1]
      ring
    _ ≤ (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2 := hsq

private lemma card_filter_Ico_add_count (p : ℕ → Prop) [DecidablePred p] {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter p).card + Nat.count p a = Nat.count p b := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), add_comm]

private lemma tendsto_div_sqrt_of_isEquivalent {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : f ~[atTop] (fun n : ℕ ↦ c * (n : ℝ) ^ (1 / 2 : ℝ))) :
    Tendsto (fun n : ℕ ↦ f n / Real.sqrt n) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ ↦ f n / (c * (n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at hf
    · exact hf
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  have h2 : Tendsto (fun n : ℕ ↦ c * (f n / (c * (n : ℝ) ^ (1 / 2 : ℝ)))) atTop (𝓝 (c * 1)) :=
    h1.const_mul c
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [← Real.sqrt_eq_rpow]
  field_simp [hc.ne', hpos.ne']

private lemma tendsto_mul_div_sqrt {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / Real.sqrt n) atTop (𝓝 c)) (hf0 : f 0 = 0) (m : ℕ) :
    Tendsto (fun L : ℕ ↦ f (m * L) / Real.sqrt L) atTop (𝓝 (c * Real.sqrt m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hf0]
  · have hcomp : Tendsto (fun L : ℕ ↦ f (m * L) / Real.sqrt (m * L : ℕ)) atTop (𝓝 c) :=
      hf.comp (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left m hab)
        (fun b ↦ ⟨b, by nlinarith⟩))
    have hmul : Tendsto (fun L : ℕ ↦ (f (m * L) / Real.sqrt (m * L : ℕ)) * Real.sqrt m)
        atTop (𝓝 (c * Real.sqrt m)) := hcomp.mul_const (Real.sqrt m)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hm' : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have hL' : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (by exact_mod_cast hL)
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
    field_simp [hm'.ne', hL'.ne']

open scoped Classical in
theorem erdos_331.variants.ruzsa :
    ∀ A B : Set ℕ,
    (∃ c_A > 0, (fun (n : ℕ) ↦ (count (· ∈ A) n : ℝ)) ~[atTop] (fun (n : ℕ) ↦ c_A * (n : ℝ) ^ (1 / 2 : ℝ))) →
    (∃ c_B > 0, (fun (n : ℕ) ↦ (count (· ∈ B) n : ℝ)) ~[atTop] (fun (n : ℕ) ↦ c_B * (n : ℝ) ^ (1 / 2 : ℝ))) →
    { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }.Infinite := by
  intro A B ⟨c_A, hcA, hA⟩ ⟨c_B, hcB, hB⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Find a bound M₀ strictly above all first coordinates appearing in the finite set of solutions.
  let S := { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
    a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧ a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }
  have hSfin : S.Finite := hfin
  let M₀ : ℕ := hSfin.toFinset.sup (fun s ↦ s.1) + 1
  let A' : Set ℕ := A ∩ Set.Ici M₀
  -- On A' × B, the map (a, b) ↦ (a : ℤ) - (b : ℤ) is injective.
  have hinj : ∀ a₁ ∈ A', ∀ b₁ ∈ B, ∀ a₂ ∈ A', ∀ b₂ ∈ B,
      (a₁ : ℤ) - (b₁ : ℤ) = (a₂ : ℤ) - (b₂ : ℤ) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    have hsum : a₁ + b₂ = a₂ + b₁ := by omega
    by_cases hne : a₁ = a₂
    · exact ⟨hne, by omega⟩
    · have hmem : (a₁, a₂, b₁, b₂) ∈ S := ⟨ha₁.1, ha₂.1, hb₁, hb₂, hne, hsum⟩
      have hle : a₁ ≤ hSfin.toFinset.sup (fun s ↦ s.1) :=
        Finset.le_sup (f := fun s : ℕ × ℕ × ℕ × ℕ ↦ s.1) (hSfin.mem_toFinset.mpr hmem)
      have hge : M₀ ≤ a₁ := ha₁.2
      omega
  -- Asymptotics for A' and B divided by √n.
  have hA_lim : Tendsto (fun n : ℕ ↦ (count (· ∈ A) n : ℝ) / Real.sqrt n) atTop (𝓝 c_A) :=
    tendsto_div_sqrt_of_isEquivalent hcA hA
  have hB_lim : Tendsto (fun n : ℕ ↦ (count (· ∈ B) n : ℝ) / Real.sqrt n) atTop (𝓝 c_B) :=
    tendsto_div_sqrt_of_isEquivalent hcB hB
  have hA'_count : ∀ n ≥ M₀,
      count (· ∈ A') n + count (· ∈ A) M₀ = count (· ∈ A) n := by
    intro n hn
    have h1 := card_filter_Ico_add_count (· ∈ A) hn
    have h2 : count (· ∈ A') n = ((Finset.Ico M₀ n).filter (· ∈ A)).card := by
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, A', Set.mem_inter_iff,
        Set.mem_Ici]
      tauto
    omega
  have hA'_lim : Tendsto (fun n : ℕ ↦ (count (· ∈ A') n : ℝ) / Real.sqrt n) atTop (𝓝 c_A) := by
    have hconst : Tendsto (fun n : ℕ ↦ (count (· ∈ A) M₀ : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsq
    have hsub := hA_lim.sub hconst
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with n hn
    have hcast : (count (· ∈ A') n : ℝ) + (count (· ∈ A) M₀ : ℝ) = (count (· ∈ A) n : ℝ) := by
      exact_mod_cast hA'_count n hn
    rw [← sub_div]
    congr 1
    linarith
  -- Key inequality: for every K : ℕ, c_A * c_B * ∑_{j < K} (√(j+1) - √j)^2 ≤ 2.
  have hbound : ∀ K : ℕ,
      c_A * c_B * ∑ j ∈ Finset.range K, (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2 ≤ 2 := by
    intro K
    -- For every L ≥ 1, the disjoint union of (A' ∩ I_j) × (B ∩ I_j) maps injectively into [-L, L].
    have hcard_le : ∀ L : ℕ, 1 ≤ L →
        (∑ j ∈ Finset.range K,
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) *
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ)) / (L : ℝ) ≤
        (2 * (L : ℝ) + 1) / (L : ℝ) := by
      intro L hL
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      refine div_le_div_of_nonneg_right ?_ hLpos.le
      have hnat : ∑ j ∈ Finset.range K,
          ((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card *
          ((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card ≤ 2 * L + 1 := by
        let P : ℕ → Finset (ℕ × ℕ) := fun j ↦
          ((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')) ×ˢ
          ((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B))
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) P := by
          intro j₁ _ j₂ _ hne
          change Disjoint (P j₁) (P j₂)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [P, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have : (j₁ + 1) * L ≤ j₂ * L := Nat.mul_le_mul_right L hlt
            omega
          · have : (j₂ + 1) * L ≤ j₁ * L := Nat.mul_le_mul_right L hgt
            omega
        have hcard_biUnion : ((Finset.range K).biUnion P).card =
            ∑ j ∈ Finset.range K,
              ((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card *
              ((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card := by
          rw [Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.card_product _ _
        rw [← hcard_biUnion]
        have hIcc_card : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
          rw [Int.card_Icc]
          omega
        rw [← hIcc_card]
        refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, P,
            Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp
          obtain ⟨j, _, ⟨⟨h1, h2⟩, _⟩, ⟨⟨h3, h4⟩, _⟩⟩ := hp
          simp only [Finset.mem_coe, Finset.mem_Icc]
          have hstep : (j + 1) * L = j * L + L := by ring
          omega
        · intro p hp q hq heq
          simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, P,
            Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp hq
          obtain ⟨_, _, ⟨_, hpA⟩, ⟨_, hpB⟩⟩ := hp
          obtain ⟨_, _, ⟨_, hqA⟩, ⟨_, hqB⟩⟩ := hq
          have ⟨h1, h2⟩ := hinj p.1 hpA p.2 hpB q.1 hqA q.2 hqB heq
          exact Prod.ext h1 h2
      exact_mod_cast hnat
    -- Limit of each term in the sum as L → ∞.
    have hterm_lim : ∀ j ∈ Finset.range K,
        Tendsto (fun L : ℕ ↦
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) *
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ) / (L : ℝ))
          atTop (𝓝 (c_A * c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2)) := by
      intro j _
      have hA_j : Tendsto (fun L : ℕ ↦
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) / Real.sqrt L)
          atTop (𝓝 (c_A * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)))) := by
        have h1 := tendsto_mul_div_sqrt hA'_lim (by simp) (j + 1)
        have h2 := tendsto_mul_div_sqrt hA'_lim (by simp) j
        have hsub := h1.sub h2
        rw [Nat.cast_add, Nat.cast_one, ← mul_sub] at hsub
        refine hsub.congr fun L ↦ ?_
        have hle : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ j)
        have hadd : (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) +
            (count (· ∈ A') (j * L) : ℝ) = (count (· ∈ A') ((j + 1) * L) : ℝ) := by
          exact_mod_cast card_filter_Ico_add_count (· ∈ A') hle
        rw [← sub_div]
        congr 1
        linarith
      have hB_j : Tendsto (fun L : ℕ ↦
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ) / Real.sqrt L)
          atTop (𝓝 (c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)))) := by
        have h1 := tendsto_mul_div_sqrt hB_lim (by simp) (j + 1)
        have h2 := tendsto_mul_div_sqrt hB_lim (by simp) j
        have hsub := h1.sub h2
        rw [Nat.cast_add, Nat.cast_one, ← mul_sub] at hsub
        refine hsub.congr fun L ↦ ?_
        have hle : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ j)
        have hadd : (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ) +
            (count (· ∈ B) (j * L) : ℝ) = (count (· ∈ B) ((j + 1) * L) : ℝ) := by
          exact_mod_cast card_filter_Ico_add_count (· ∈ B) hle
        rw [← sub_div]
        congr 1
        linarith
      have hprod := hA_j.mul hB_j
      have hval : c_A * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
          (c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))) =
          c_A * c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2 := by ring
      rw [hval] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      rw [_root_.div_mul_div_comm, Real.mul_self_sqrt hL0]
    have hsum_lim : Tendsto (fun L : ℕ ↦
        (∑ j ∈ Finset.range K,
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) *
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ)) / (L : ℝ))
        atTop (𝓝 (c_A * c_B * ∑ j ∈ Finset.range K, (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2)) := by
      have hs : Tendsto (fun L : ℕ ↦ ∑ j ∈ Finset.range K,
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) *
          (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ) / (L : ℝ))
          atTop (𝓝 (∑ j ∈ Finset.range K, c_A * c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2)) := by
        have hgen : ∀ s : Finset ℕ, (∀ j ∈ s,
            Tendsto (fun L : ℕ ↦
              (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) *
              (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ) / (L : ℝ))
              atTop (𝓝 (c_A * c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2))) →
            Tendsto (fun L : ℕ ↦ ∑ j ∈ s,
              (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ A')).card : ℝ) *
              (((Finset.Ico (j * L) ((j + 1) * L)).filter (· ∈ B)).card : ℝ) / (L : ℝ))
              atTop (𝓝 (∑ j ∈ s, c_A * c_B * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro h
            simp only [Finset.sum_insert ha]
            exact (h a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
        exact hgen (Finset.range K) hterm_lim
      rw [← Finset.mul_sum] at hs
      refine hs.congr fun L ↦ ?_
      rw [Finset.sum_div]
    have hrhs_lim : Tendsto (fun L : ℕ ↦ (2 * (L : ℝ) + 1) / (L : ℝ)) atTop (𝓝 2) := by
      have hinv : Tendsto (fun L : ℕ ↦ (1 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := hinv.const_add 2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hLpos : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hLpos]
    exact le_of_tendsto_of_tendsto hsum_lim hrhs_lim
      (eventually_atTop.mpr ⟨1, hcard_le⟩)
  -- Derive contradiction from the divergence of the harmonic series.
  obtain ⟨m, hm⟩ := exists_nat_gt (16 / (c_A * c_B))
  have h1 := hbound (2 ^ m)
  have h2 : ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (4 * ((j : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (2 ^ m), (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ sqrt_succ_sub_sqrt_sq_ge j
  have h3 : (1 / 4 : ℝ) * ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) =
      ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (4 * ((j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hj]
  have h4 := harmonic_ge_half_mul m
  have hcAB : 0 < c_A * c_B := mul_pos hcA hcB
  have h5 : c_A * c_B * ((m : ℝ) / 8) ≤ 2 := by
    have : (m : ℝ) / 8 ≤ ∑ j ∈ Finset.range (2 ^ m), (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) ^ 2 := by
      linarith [h2, h3, h4]
    nlinarith
  have h6 : 16 < c_A * c_B * (m : ℝ) := by
    have := (div_lt_iff₀ hcAB).mp hm
    linarith
  linarith

end Erdos331

#print axioms Erdos331.erdos_331.variants.ruzsa
