import Papers.arxiv_2104_12711.BoseChowla

/-!
# Bridge: `FormalConjectures/ErdosProblems/329.lean` (`erdos_329.variants.kruckeberg_1961`)

Proves `Erdos329.erdos_329.variants.kruckeberg_1961` (Krückeberg 1961: there exists an infinite
Sidon set $A \subseteq \mathbb{N}$ with $\limsup_{N \to \infty} |A \cap \{1, \dots, N\}| / \sqrt{N}
= 1 / \sqrt{2}$) from `Papers.arxiv_2104_12711.le_maxSidonCard_primePow_sub_two` in
`google-deepmind/formal-papers-2021 :: arxiv/2104.12711`
(Melvyn B. Nathanson, *The Bose-Chowla argument for Sidon sets*, `arXiv:2104.12711`).
-/

open Function Set Filter
open scoped Finset

/-- Verbatim `FormalConjectures` definition of `IsSidon`. -/
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos329

/--
The partial density of a Sidon set `A` up to `N`, normalized by dividing by `√N` instead of `N`.
This measures how close the set comes to the optimal density for Sidon sets.
-/
noncomputable def sqrtPartialDensity (A : Set ℕ) (N : ℕ) : ℝ :=
  (A ∩ Set.Icc 1 N).ncard / (N : ℝ).sqrt

/-- The upper density of a Sidon set `A`, normalized by `√N`. -/
noncomputable def sidonUpperDensity (A : Set ℕ) : ℝ :=
  limsup (fun N => sqrtPartialDensity A N) atTop

/-! ### Helper 1: Extracting a finite `ℕ` Sidon set of size `q` in `[1, q^2]` from Bose–Chowla -/

private lemma sidon_pair_eq_of_isAddSidonOfOrder_two {S : Finset ℤ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℤ) 2 1)
    {a b c d : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hsum : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  let s₁ : Sym ℤ 2 := ⟨{a, b}, by simp⟩
  let s₂ : Sym ℤ 2 := ⟨{c, d}, by simp⟩
  have hcard : ({s₁, s₂} : Finset (Sym ℤ 2)).card ≤ 1 := by
    refine hS (a + b) {s₁, s₂} ?_
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · refine ⟨?_, by simp [s₁]⟩
      intro x hx
      have hx' : x = a ∨ x = b := by simpa [s₁] using hx
      rcases hx' with rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
    · refine ⟨?_, by simp [s₂, hsum]⟩
      intro x hx
      have hx' : x = c ∨ x = d := by simpa [s₂] using hx
      rcases hx' with rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have h2 : ({s₁, s₂} : Finset (Sym ℤ 2)).card = 2 := Finset.card_pair hne
    omega
  have hm_eq : ({a, b} : Multiset ℤ) = {c, d} := congrArg Subtype.val hs_eq
  have ha_mem : a = c ∨ a = d := by
    have h1 : a ∈ ({c, d} : Multiset ℤ) := hm_eq ▸ by simp
    simpa using h1
  rcases ha_mem with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have : ({b} : Multiset ℤ) = {d} := by
      simpa using (Multiset.cons_inj_right a).mp hm_eq
    simpa using this
  · right
    refine ⟨rfl, ?_⟩
    have hm_eq' : ({a, b} : Multiset ℤ) = {a, c} := by
      rw [hm_eq, Multiset.pair_comm]
    have : ({b} : Multiset ℤ) = {c} := by
      simpa using (Multiset.cons_inj_right a).mp hm_eq'
    simpa using this

private lemma exists_boseChowla_nat_sidon {q : ℕ} (hq : q.Prime) :
    ∃ S : Finset ℕ,
      (∀ s ∈ S, 1 ≤ s ∧ s ≤ q ^ 2) ∧
      IsSidon (S : Set ℕ) ∧
      S.card = q := by
  have hle : q ≤ Papers.arxiv_2104_12711.maxSidonCard 2 (q ^ 2 - 2) :=
    Papers.arxiv_2104_12711.le_maxSidonCard_primePow_sub_two hq.isPrimePow (by norm_num)
  let K : Set ℕ := {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ (q ^ 2 - 2 : ℕ)) ∧
    Set.IsAddSidonOfOrder (A : Set ℤ) 2 1 ∧ A.card = k}
  have hK_ne : K.Nonempty := ⟨0, ∅, by simp, fun _ F hF ↦ by
    by_contra hgt
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard2 : (s : Multiset ℤ).card = 2 := s.prop
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (s : Multiset ℤ).card)
    have := (hF s hs).1 x hx
    simp at this, rfl⟩
  have hK_bdd : BddAbove K := Papers.arxiv_2104_12711.bddAbove_sidonCardSet 2 (q ^ 2 - 2)
  have hmem : Papers.arxiv_2104_12711.maxSidonCard 2 (q ^ 2 - 2) ∈ K := by
    rw [Papers.arxiv_2104_12711.maxSidonCard_def]
    exact Nat.sSup_mem hK_ne hK_bdd
  obtain ⟨S₀, hS₀_bounds, hS₀_sid, hS₀_card⟩ := hmem
  let T₀ : Finset ℕ := S₀.image Int.toNat
  have hT₀_card : T₀.card = S₀.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have := (hS₀_bounds x hx).1
    have := (hS₀_bounds y hy).1
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega : q ≤ T₀.card)
  refine ⟨S, ?_, ?_, hS_card⟩
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hS_sub hs)
    have ⟨h1, h2⟩ := hS₀_bounds a ha
    have hsub : q ^ 2 - 2 ≤ q ^ 2 := Nat.sub_le _ _
    omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (hS_sub hi₁)
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp (hS_sub hj₁)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (hS_sub hi₂)
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp (hS_sub hj₂)
    have := (hS₀_bounds a₁ ha₁).1
    have := (hS₀_bounds b₁ hb₁).1
    have := (hS₀_bounds a₂ ha₂).1
    have := (hS₀_bounds b₂ hb₂).1
    have hsum' : a₁ + a₂ = b₁ + b₂ := by omega
    rcases sidon_pair_eq_of_isAddSidonOfOrder_two hS₀_sid ha₁ ha₂ hb₁ hb₂ hsum' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-! ### Helper 2: Erdős–Turán sliding-window upper bound on Sidon sets in `[1, X]` -/

private lemma erdos_turan_window_bound {U : Finset ℕ} {X m : ℕ} (hm : 1 ≤ m)
    (hU_sub : ∀ u ∈ U, 1 ≤ u ∧ u ≤ X) (hU_sid : IsSidon (U : Set ℕ)) :
    (m : ℝ) * (U.card : ℝ) ^ 2 ≤ ((X + m : ℕ) : ℝ) * ((m + U.card : ℕ) : ℝ) := by
  classical
  let J : Finset ℕ := Finset.Icc 1 (X + m - 1)
  let c : ℕ → ℕ := fun j ↦ (U.filter (fun u ↦ u ≤ j ∧ j ≤ u + m - 1)).card
  -- Double count `∑ j ∈ J, c j = m * U.card`.
  have hsum_c : ∑ j ∈ J, c j = m * U.card := by
    have h1 : ∑ j ∈ J, c j =
        ∑ u ∈ U, (J.filter (fun j ↦ u ≤ j ∧ j ≤ u + m - 1)).card := by
      simp only [c, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ u ∈ U, (J.filter (fun j ↦ u ≤ j ∧ j ≤ u + m - 1)).card = m := by
      intro u hu
      have ⟨hu1, huX⟩ := hU_sub u hu
      have heq : J.filter (fun j ↦ u ≤ j ∧ j ≤ u + m - 1) = Finset.Icc u (u + m - 1) := by
        ext j
        simp only [J, Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [heq, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Double count ordered off-diagonal pairs in windows: `∑ j ∈ J, c j * (c j - 1) ≤ m * (m - 1)`.
  have hsum_pairs : ∑ j ∈ J, (c j * c j - c j) ≤ m * (m - 1) := by
    -- Express `c j * c j - c j = ((U.filter ...).offDiag).card`.
    have hoff : ∀ j ∈ J, c j * c j - c j =
        ((U.filter (fun u ↦ u ≤ j ∧ j ≤ u + m - 1)).offDiag).card := by
      intro j _
      rw [Finset.offDiag_card]
    rw [Finset.sum_congr rfl hoff]
    -- Rewrite as a sum over `p ∈ U.offDiag` of windows containing both `p.1` and `p.2`.
    have hswap : ∑ j ∈ J, ((U.filter (fun u ↦ u ≤ j ∧ j ≤ u + m - 1)).offDiag).card =
        ∑ p ∈ U.offDiag, (J.filter (fun j ↦
          p.1 ≤ j ∧ j ≤ p.1 + m - 1 ∧ p.2 ≤ j ∧ j ≤ p.2 + m - 1)).card := by
      have hsub : ∀ j, (U.filter (fun u ↦ u ≤ j ∧ j ≤ u + m - 1)).offDiag =
          U.offDiag.filter (fun p ↦
            p.1 ≤ j ∧ j ≤ p.1 + m - 1 ∧ p.2 ≤ j ∧ j ≤ p.2 + m - 1) := by
        intro j
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter]
        tauto
      simp only [hsub, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    -- Split `U.offDiag` into `p.1 < p.2` and `p.2 < p.1`; by symmetry both sums are equal.
    let P₁ : Finset (ℕ × ℕ) := U.offDiag.filter (fun p ↦ p.1 < p.2)
    let P₂ : Finset (ℕ × ℕ) := U.offDiag.filter (fun p ↦ p.2 < p.1)
    have hdisj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      omega
    have hunion : P₁ ∪ P₂ = U.offDiag := by
      ext ⟨a, b⟩
      simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    let w : ℕ × ℕ → ℕ := fun p ↦
      (J.filter (fun j ↦ p.1 ≤ j ∧ j ≤ p.1 + m - 1 ∧ p.2 ≤ j ∧ j ≤ p.2 + m - 1)).card
    have hsymm : ∑ p ∈ P₂, w p = ∑ p ∈ P₁, w p := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        cases h; rfl
      · intro ⟨a, b⟩ hp
        refine ⟨(b, a), ?_, rfl⟩
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · intro ⟨a, b⟩ _
        dsimp only [w]
        congr 1; ext j; simp only [Finset.mem_filter]; tauto
    -- Bound `∑ p ∈ P₁, w p ≤ ∑ d ∈ Icc 1 (m - 1), (m - d)`.
    have hP₁_le : ∑ p ∈ P₁, w p ≤ ∑ d ∈ Finset.Icc 1 (m - 1), (m - d) := by
      let P₁' : Finset (ℕ × ℕ) := P₁.filter (fun p ↦ p.2 - p.1 ≤ m - 1)
      have hzero : ∀ p ∈ P₁, p ∉ P₁' → w p = 0 := by
        intro p hp hnot
        simp only [P₁', Finset.mem_filter, hp, true_and, not_le] at hnot
        dsimp only [w]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hcond
        omega
      have hsum_eq : ∑ p ∈ P₁, w p = ∑ p ∈ P₁', w p := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ ↦ p.2 - p.1 ≤ m - 1) P₁)]
        intro p hp hnot
        exact hzero p hp hnot
      rw [hsum_eq]
      -- The map `p ↦ p.2 - p.1` is injective on `P₁'` (since `U` is Sidon) into `Icc 1 (m - 1)`.
      have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1) (P₁' : Set (ℕ × ℕ)) := by
        rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hdiff
        have hab' := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
        have hcd' := Finset.mem_filter.mp (Finset.mem_coe.mp hcd)
        have hab1 := Finset.mem_filter.mp hab'.1
        have hcd1 := Finset.mem_filter.mp hcd'.1
        have ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hab1.1
        have ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp hcd1.1
        have hlt1 : a < b := hab1.2
        have hlt2 : c < d := hcd1.2
        dsimp only at hdiff
        have hsum : a + d = c + b := by omega
        rcases hU_sid a ha c hc d hd b hb hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · omega
      have hmaps : ∀ p ∈ P₁', p.2 - p.1 ∈ Finset.Icc 1 (m - 1) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp1 := Finset.mem_filter.mp hp'.1
        simp only [Finset.mem_Icc]
        omega
      have hw_le : ∀ p ∈ P₁', w p ≤ m - (p.2 - p.1) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp1 := Finset.mem_filter.mp hp'.1
        have hsub : J.filter (fun j ↦ p.1 ≤ j ∧ j ≤ p.1 + m - 1 ∧ p.2 ≤ j ∧ j ≤ p.2 + m - 1) ⊆
            Finset.Icc p.2 (p.1 + m - 1) := by
          intro j hj
          have := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_Icc]
          omega
        calc w p ≤ (Finset.Icc p.2 (p.1 + m - 1)).card := Finset.card_le_card hsub
          _ = m - (p.2 - p.1) := by rw [Nat.card_Icc]; omega
      calc ∑ p ∈ P₁', w p
          ≤ ∑ p ∈ P₁', (m - (p.2 - p.1)) := Finset.sum_le_sum hw_le
        _ = ∑ d ∈ P₁'.image (fun p ↦ p.2 - p.1), (m - d) :=
            (Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)).symm
        _ ≤ ∑ d ∈ Finset.Icc 1 (m - 1), (m - d) :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
    have htri : 2 * ∑ d ∈ Finset.Icc 1 (m - 1), (m - d) = m * (m - 1) := by
      have hsum_id : ∀ n : ℕ, 2 * ∑ d ∈ Finset.Icc 1 n, (n + 1 - d) = (n + 1) * n := by
        intro n
        induction n with
        | zero => simp
        | succ r ih =>
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hshift : ∑ d ∈ Finset.Icc 1 r, (r + 1 + 1 - d) =
              ∑ d ∈ Finset.Icc 1 r, ((r + 1 - d) + 1) := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have := (Finset.mem_Icc.mp hd).2; omega
          rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have h1 : r + 1 + 1 - (r + 1) = 1 := by omega
          have h2 : r + 1 - 1 = r := by omega
          rw [h1, h2]
          nlinarith
      have hm_eq : m - 1 + 1 = m := by omega
      have := hsum_id (m - 1)
      simpa [hm_eq] using this
    calc ∑ p ∈ U.offDiag, w p
        = ∑ p ∈ P₁, w p + ∑ p ∈ P₂, w p := by
            rw [← hunion, Finset.sum_union hdisj]
      _ = 2 * ∑ p ∈ P₁, w p := by rw [hsymm]; ring
      _ ≤ 2 * ∑ d ∈ Finset.Icc 1 (m - 1), (m - d) := Nat.mul_le_mul_left 2 hP₁_le
      _ = m * (m - 1) := htri
  -- Now apply Cauchy–Schwarz on `∑ j ∈ J, c j`.
  have hsum_sq_nat : ∑ j ∈ J, c j * c j ≤ m * (m - 1) + m * U.card := by
    have hsplit : ∑ j ∈ J, c j * c j = ∑ j ∈ J, (c j * c j - c j) + ∑ j ∈ J, c j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : c j ≤ c j * c j := Nat.le_mul_self (c j)
      omega
    rw [hsplit, hsum_c]
    omega
  have hcs : ((∑ j ∈ J, (c j : ℝ))) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, (c j : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j ↦ (c j : ℝ))
    exact this
  have hsum_cr : (∑ j ∈ J, (c j : ℝ)) = (m : ℝ) * (U.card : ℝ) := by exact_mod_cast hsum_c
  have hsum_sqr : ∑ j ∈ J, (c j : ℝ) ^ 2 ≤ (m : ℝ) * ((m + U.card : ℕ) : ℝ) := by
    have h1 : ∑ j ∈ J, (c j : ℝ) ^ 2 = ((∑ j ∈ J, c j * c j : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    have h2 : ∑ j ∈ J, c j * c j ≤ m * (m + U.card) := by
      have : m * (m - 1) + m * U.card ≤ m * (m + U.card) := by
        rw [mul_add]; exact Nat.add_le_add_right (Nat.mul_le_mul_left m (Nat.sub_le m 1)) _
      exact hsum_sq_nat.trans this
    exact_mod_cast h2
  have hJ_card : (J.card : ℝ) ≤ ((X + m : ℕ) : ℝ) := by
    have : J.card ≤ X + m := by
      dsimp only [J]; rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcs2 : ((m : ℝ) * (U.card : ℝ)) ^ 2 ≤
      ((X + m : ℕ) : ℝ) * ((m : ℝ) * ((m + U.card : ℕ) : ℝ)) := by
    calc ((m : ℝ) * (U.card : ℝ)) ^ 2
        = (∑ j ∈ J, (c j : ℝ)) ^ 2 := by rw [hsum_cr]
      _ ≤ (J.card : ℝ) * ∑ j ∈ J, (c j : ℝ) ^ 2 := hcs
      _ ≤ ((X + m : ℕ) : ℝ) * ((m : ℝ) * ((m + U.card : ℕ) : ℝ)) :=
          mul_le_mul hJ_card hsum_sqr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hdiv : (m : ℝ) * ((m : ℝ) * (U.card : ℝ) ^ 2) ≤
      (m : ℝ) * (((X + m : ℕ) : ℝ) * ((m + U.card : ℕ) : ℝ)) := by
    linarith [show ((m : ℝ) * (U.card : ℝ)) ^ 2 = (m : ℝ) * ((m : ℝ) * (U.card : ℝ) ^ 2) by ring,
      show ((X + m : ℕ) : ℝ) * ((m : ℝ) * ((m + U.card : ℕ) : ℝ)) =
        (m : ℝ) * (((X + m : ℕ) : ℝ) * ((m + U.card : ℕ) : ℝ)) by ring]
  exact le_of_mul_le_mul_left hdiv hm_pos

private lemma block_window_sqrt_bound {X q m u : ℝ} (hX_nn : 0 ≤ X) (hq16 : 16 ≤ q)
    (hX_le : X ≤ q ^ 2) (hu_nn : 0 ≤ u) (hu_le : u ≤ q)
    (hm_ge : q * Real.sqrt q / 2 ≤ m) (hm_le : m ≤ q * Real.sqrt q + 1)
    (het : m * u ^ 2 ≤ (X + m) * (m + u)) :
    u ≤ Real.sqrt X + Real.sqrt (5 * q * Real.sqrt q) := by
  have hq_pos : 0 < q := by linarith
  have hsqrtq_ge4 : 4 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]; linarith
  have hm_pos : 0 < m := by nlinarith
  have h1 : u ^ 2 ≤ (X + m) + (X + m) * u / m := by
    rw [← mul_le_mul_iff_right₀ hm_pos]
    have hrew : ((X + m) + (X + m) * u / m) * m = (X + m) * (m + u) := by
      field_simp [hm_pos.ne']
    linarith
  have hratio : (X + m) * u / m ≤ 2 * q * Real.sqrt q + q := by
    rw [div_le_iff₀ hm_pos]
    have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq_pos.le
    have hq3 : q ^ 2 * q = 2 * q * Real.sqrt q * (q * Real.sqrt q / 2) := by nlinarith
    have hq2_q : q ^ 2 * q ≤ 2 * q * Real.sqrt q * m := by
      rw [hq3]; exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
    have hXu : X * u ≤ q ^ 2 * q := by nlinarith
    have hmu : m * u ≤ m * q := mul_le_mul_of_nonneg_left hu_le hm_pos.le
    nlinarith only [hq2_q, hXu, hmu]
  have hq_le_qsqrt : q ≤ q * Real.sqrt q := by nlinarith
  have h1_le_qsqrt : 1 ≤ q * Real.sqrt q := by nlinarith
  have hu_sq : u ^ 2 ≤ X + 5 * q * Real.sqrt q := by linarith
  have hstep1 : u ≤ Real.sqrt (X + 5 * q * Real.sqrt q) := by
    rw [Real.le_sqrt hu_nn (by positivity)]; exact hu_sq
  have hstep2 : Real.sqrt (X + 5 * q * Real.sqrt q) ≤
      Real.sqrt X + Real.sqrt (5 * q * Real.sqrt q) := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hX_nn,
      Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg X, Real.sqrt_nonneg (5 * q * Real.sqrt q)]
  exact hstep1.trans hstep2

/-! ### Helper 3: Recursive Krückeberg stage construction -/

private structure Stage where
  A : Finset ℕ
  M : ℕ
  q : ℕ
  L : ℕ
  M_prev : ℕ
  S' : Finset ℕ
  hA_bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M
  hA_sid : IsSidon (A : Set ℕ)
  hL_eq : L = q ^ 2 + M_prev
  hM_eq : M = 2 * q ^ 2 + M_prev
  hS'_bounds : ∀ s ∈ S', 1 ≤ s ∧ s ≤ q ^ 2
  hS'_sid : IsSidon (S' : Set ℕ)
  hS'_card_ge : q - M_prev ≤ S'.card
  hS'_card_le : S'.card ≤ q
  hA_card_le : A.card ≤ M_prev + q
  hB_sub : S'.image (fun s ↦ L + s) ⊆ A

private noncomputable def stage0 : Stage where
  A := ∅
  M := 0
  q := 0
  L := 0
  M_prev := 0
  S' := ∅
  hA_bounds := by simp
  hA_sid := by intro i₁ hi₁; simp at hi₁
  hL_eq := by norm_num
  hM_eq := by norm_num
  hS'_bounds := by simp
  hS'_sid := by intro i₁ hi₁; simp at hi₁
  hS'_card_ge := by norm_num
  hS'_card_le := by norm_num
  hA_card_le := by norm_num
  hB_sub := by simp

private noncomputable def nextStage (k : ℕ) (prev : Stage) : Stage := by
  classical
  let target : ℕ := max (max 16 (2 ^ (k + 4))) ((k + 4) * (prev.M + 1) ^ 2)
  have hprime_ex := Nat.exists_infinite_primes target
  let q : ℕ := hprime_ex.choose
  have hq_ge_target : target ≤ q := hprime_ex.choose_spec.1
  have hq_prime : q.Prime := hprime_ex.choose_spec.2
  have hq16 : 16 ≤ q := ((le_max_left _ _).trans (le_max_left _ _)).trans hq_ge_target
  have hS_ex := exists_boseChowla_nat_sidon hq_prime
  let S : Finset ℕ := hS_ex.choose
  have hS_bounds : ∀ s ∈ S, 1 ≤ s ∧ s ≤ q ^ 2 := hS_ex.choose_spec.1
  have hS_sid : IsSidon (S : Set ℕ) := hS_ex.choose_spec.2.1
  have hS_card : S.card = q := hS_ex.choose_spec.2.2
  let Bad : Finset ℕ := (Finset.Icc 1 prev.M).biUnion (fun d ↦ S.filter (fun s ↦ s + d ∈ S))
  have hBad_card : Bad.card ≤ prev.M := by
    calc Bad.card
        ≤ ∑ d ∈ Finset.Icc 1 prev.M, (S.filter (fun s ↦ s + d ∈ S)).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Icc 1 prev.M, 1 := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
          have ⟨h1, h1d⟩ := Finset.mem_filter.mp hs₁
          have ⟨h2, h2d⟩ := Finset.mem_filter.mp hs₂
          have hsum : s₁ + (s₂ + d) = s₂ + (s₁ + d) := by omega
          rcases hS_sid s₁ h1 s₂ h2 (s₂ + d) h2d (s₁ + d) h1d hsum with ⟨rfl, _⟩ | ⟨hEq, _⟩
          · rfl
          · omega
      _ = prev.M := by simp
  let S' : Finset ℕ := S \ Bad
  have hS'_sub : S' ⊆ S := Finset.sdiff_subset
  have hS'_card_ge : q - prev.M ≤ S'.card := by
    have h1 : S.card - Bad.card ≤ (S \ Bad).card := Finset.le_card_sdiff Bad S
    change q - prev.M ≤ (S \ Bad).card
    omega
  have hS'_card_le : S'.card ≤ q := by
    have := Finset.card_le_card hS'_sub
    omega
  have hS'_gap : ∀ s₁ ∈ S', ∀ s₂ ∈ S', s₁ < s₂ → prev.M < s₂ - s₁ := by
    intro s₁ hs₁ s₂ hs₂ hlt
    by_contra hle
    push Not at hle
    have hs₁_S : s₁ ∈ S := (Finset.mem_sdiff.mp hs₁).1
    have hs₁_nBad : s₁ ∉ Bad := (Finset.mem_sdiff.mp hs₁).2
    have hs₂_S : s₂ ∈ S := (Finset.mem_sdiff.mp hs₂).1
    apply hs₁_nBad
    refine Finset.mem_biUnion.mpr ⟨s₂ - s₁, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hs₁_S, ?_⟩
    rwa [show s₁ + (s₂ - s₁) = s₂ by omega]
  let L : ℕ := q ^ 2 + prev.M
  let B : Finset ℕ := S'.image (fun s ↦ L + s)
  let A : Finset ℕ := prev.A ∪ B
  let M : ℕ := 2 * q ^ 2 + prev.M
  have hB_bounds : ∀ x ∈ B, L + 1 ≤ x ∧ x ≤ M := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have ⟨h1, h2⟩ := hS_bounds s (hS'_sub hs)
    omega
  have hA_bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · have := prev.hA_bounds x h1; omega
    · have := hB_bounds x h2; omega
  have hB_sid : IsSidon (B : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hi₂
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hj₂
    have hsum' : s₁ + s₂ = t₁ + t₂ := by omega
    rcases hS_sid s₁ (hS'_sub hs₁) t₁ (hS'_sub ht₁) s₂ (hS'_sub hs₂) t₂ (hS'_sub ht₂) hsum' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hA_sid : IsSidon (A : Set ℕ) := by
    have hq_gt_M : prev.M < q ^ 2 := by
      have h1 : (k + 4) * (prev.M + 1) ^ 2 ≤ q := (le_max_right _ _).trans hq_ge_target
      nlinarith
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    have hmem : ∀ x ∈ (A : Set ℕ), x ∈ prev.A ∨ x ∈ B := fun x hx ↦
      Finset.mem_union.mp (Finset.mem_coe.mp hx)
    have hAB_gap : ∀ a ∈ prev.A, ∀ b ∈ B, ∀ c ∈ prev.A, ∀ d ∈ B,
        a + b = c + d → a = c ∧ b = d := by
      intro a ha b hb c hc d hd hEq
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hd
      have ha' := prev.hA_bounds a ha
      have hc' := prev.hA_bounds c hc
      by_cases hs : s₁ = s₂
      · subst hs; exact ⟨by omega, rfl⟩
      · rcases lt_or_gt_of_ne hs with hlt | hgt
        · have := hS'_gap s₁ hs₁ s₂ hs₂ hlt; omega
        · have := hS'_gap s₂ hs₂ s₁ hs₁ hgt; omega
    rcases hmem i₁ hi₁ with hi₁A | hi₁B <;>
    rcases hmem i₂ hi₂ with hi₂A | hi₂B <;>
    rcases hmem j₁ hj₁ with hj₁A | hj₁B <;>
    rcases hmem j₂ hj₂ with hj₂A | hj₂B
    · exact prev.hA_sid i₁ hi₁A j₁ hj₁A i₂ hi₂A j₂ hj₂A hsum
    · have := prev.hA_bounds i₁ hi₁A; have := prev.hA_bounds i₂ hi₂A
      have := prev.hA_bounds j₁ hj₁A; have := hB_bounds j₂ hj₂B; omega
    · have := prev.hA_bounds i₁ hi₁A; have := prev.hA_bounds i₂ hi₂A
      have := hB_bounds j₁ hj₁B; have := prev.hA_bounds j₂ hj₂A; omega
    · have := prev.hA_bounds i₁ hi₁A; have := prev.hA_bounds i₂ hi₂A
      have := hB_bounds j₁ hj₁B; have := hB_bounds j₂ hj₂B; omega
    · have := prev.hA_bounds i₁ hi₁A; have := hB_bounds i₂ hi₂B
      have := prev.hA_bounds j₁ hj₁A; have := prev.hA_bounds j₂ hj₂A; omega
    · exact Or.inl (hAB_gap i₁ hi₁A i₂ hi₂B j₁ hj₁A j₂ hj₂B hsum)
    · have := hAB_gap i₁ hi₁A i₂ hi₂B j₂ hj₂A j₁ hj₁B (by omega)
      exact Or.inr ⟨this.1, this.2⟩
    · have := prev.hA_bounds i₁ hi₁A; have := hB_bounds i₂ hi₂B
      have := hB_bounds j₁ hj₁B; have := hB_bounds j₂ hj₂B; omega
    · have := hB_bounds i₁ hi₁B; have := prev.hA_bounds i₂ hi₂A
      have := prev.hA_bounds j₁ hj₁A; have := prev.hA_bounds j₂ hj₂A; omega
    · have := hAB_gap i₂ hi₂A i₁ hi₁B j₁ hj₁A j₂ hj₂B (by omega)
      exact Or.inr ⟨this.2, this.1⟩
    · have := hAB_gap i₂ hi₂A i₁ hi₁B j₂ hj₂A j₁ hj₁B (by omega)
      exact Or.inl ⟨this.2, this.1⟩
    · have := hB_bounds i₁ hi₁B; have := prev.hA_bounds i₂ hi₂A
      have := hB_bounds j₁ hj₁B; have := hB_bounds j₂ hj₂B; omega
    · have := hB_bounds i₁ hi₁B; have := hB_bounds i₂ hi₂B
      have := prev.hA_bounds j₁ hj₁A; have := prev.hA_bounds j₂ hj₂A; omega
    · have := hB_bounds i₁ hi₁B; have := hB_bounds i₂ hi₂B
      have := prev.hA_bounds j₁ hj₁A; have := hB_bounds j₂ hj₂B; omega
    · have := hB_bounds i₁ hi₁B; have := hB_bounds i₂ hi₂B
      have := hB_bounds j₁ hj₁B; have := prev.hA_bounds j₂ hj₂A; omega
    · exact hB_sid i₁ hi₁B j₁ hj₁B i₂ hi₂B j₂ hj₂B hsum
  have hprev_card : prev.A.card ≤ prev.M := by
    have hsub : prev.A ⊆ Finset.Icc 1 prev.M := fun x hx ↦
      Finset.mem_Icc.mpr (prev.hA_bounds x hx)
    calc prev.A.card ≤ (Finset.Icc 1 prev.M).card := Finset.card_le_card hsub
      _ = prev.M := by simp
  have hA_card_le : A.card ≤ prev.M + q := by
    calc A.card ≤ prev.A.card + B.card := Finset.card_union_le _ _
      _ ≤ prev.M + S'.card := Nat.add_le_add hprev_card Finset.card_image_le
      _ ≤ prev.M + q := Nat.add_le_add_left hS'_card_le _
  exact
    { A := A
      M := M
      q := q
      L := L
      M_prev := prev.M
      S' := S'
      hA_bounds := hA_bounds
      hA_sid := hA_sid
      hL_eq := rfl
      hM_eq := rfl
      hS'_bounds := fun s hs ↦ hS_bounds s (hS'_sub hs)
      hS'_sid := fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h ↦
        hS_sid i₁ (hS'_sub hi₁) j₁ (hS'_sub hj₁) i₂ (hS'_sub hi₂) j₂ (hS'_sub hj₂) h
      hS'_card_ge := hS'_card_ge
      hS'_card_le := hS'_card_le
      hA_card_le := hA_card_le
      hB_sub := Finset.subset_union_right }

private noncomputable def stage : ℕ → Stage
  | 0 => stage0
  | k + 1 => nextStage k (stage k)

private lemma stage_q_ge_scale (k : ℕ) :
    max (2 ^ (k + 4)) ((k + 4) * ((stage k).M + 1) ^ 2) ≤ (stage (k + 1)).q := by
  dsimp only [stage, nextStage]
  have h := (Nat.exists_infinite_primes
    (max (max 16 (2 ^ (k + 4))) ((k + 4) * ((stage k).M + 1) ^ 2))).choose_spec.1
  refine max_le ?_ ?_
  · exact ((le_max_right 16 _).trans (le_max_left _ _)).trans h
  · exact (le_max_right _ _).trans h

private lemma stage_M_prev (k : ℕ) : (stage (k + 1)).M_prev = (stage k).M := rfl

private lemma stage_A_succ (k : ℕ) :
    (stage (k + 1)).A = (stage k).A ∪ (stage (k + 1)).S'.image (fun s ↦ (stage (k + 1)).L + s) :=
  rfl

private lemma stage_A_mono : Monotone (fun k ↦ (stage k).A) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [stage_A_succ]; exact Finset.subset_union_left

private lemma stage_q_ge_16 (k : ℕ) : 16 ≤ (stage (k + 1)).q := by
  have h1 := (le_max_left _ _).trans (stage_q_ge_scale k)
  have h2 : 16 ≤ 2 ^ (k + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact h2.trans h1

private lemma stage_M_strictMono : StrictMono (fun k ↦ (stage k).M) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hM := (stage (k + 1)).hM_eq
    have hq := stage_q_ge_16 k
    rw [stage_M_prev] at hM
    nlinarith

private lemma stage_new_gt (k : ℕ) {x : ℕ} (hx : x ∈ (stage (k + 1)).A) (hx' : x ∉ (stage k).A) :
    (stage (k + 1)).L + 1 ≤ x := by
  rw [stage_A_succ] at hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · exact (hx' h1).elim
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
    have := ((stage (k + 1)).hS'_bounds s hs).1
    omega

private lemma stage_mem_le_of_le_M {k m x : ℕ} (hkm : k ≤ m)
    (hx : x ∈ (stage m).A) (hxM : x ≤ (stage k).M) : x ∈ (stage k).A := by
  induction m, hkm using Nat.le_induction with
  | base => exact hx
  | succ j hkj ih =>
    by_cases hxj : x ∈ (stage j).A
    · exact ih hxj
    · have hgt := stage_new_gt j hx hxj
      have hL := (stage (j + 1)).hL_eq
      have hMp := stage_M_prev j
      have hMj : (stage k).M ≤ (stage j).M := stage_M_strictMono.monotone hkj
      omega

private noncomputable def kruckebergSet : Set ℕ := ⋃ k : ℕ, ((stage k).A : Set ℕ)

private lemma kruckebergSet_inter {m N : ℕ} (hNM : N ≤ (stage m).M) :
    kruckebergSet ∩ Set.Icc 1 N = (((stage m).A.filter (· ≤ N)) : Set ℕ) := by
  ext x
  simp only [kruckebergSet, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc, Finset.mem_coe,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨r, hr⟩, hx1, hxN⟩
    refine ⟨?_, hxN⟩
    rcases le_total m r with hmr | hrm
    · exact stage_mem_le_of_le_M hmr hr (hxN.trans hNM)
    · exact stage_A_mono hrm hr
  · rintro ⟨hx, hxN⟩
    exact ⟨⟨m, hx⟩, ((stage m).hA_bounds x hx).1, hxN⟩

private lemma kruckeberg_upper : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    sqrtPartialDensity kruckebergSet N ≤ 1 / Real.sqrt 2 + ε := by
      let A := kruckebergSet
      have hA_inter : ∀ {m N : ℕ}, N ≤ (stage m).M →
          A ∩ Set.Icc 1 N = (((stage m).A.filter (· ≤ N)) : Set ℕ) :=
        fun h ↦ kruckebergSet_inter h
      intro ε hε
      -- Choose stage index `K ≥ 1` so `4 / (2^K)^(1/4) ≤ ε` and `1 / K ≤ ε`.
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (64 / ε ^ 4) (4 / ε))
      let K : ℕ := max 2 K₀
      filter_upwards [eventually_ge_atTop ((stage K).M + 1)] with N hNK
      -- Find unique `k ≥ K` such that `(stage k).M < N ≤ (stage (k + 1)).M`.
      have hex_k : ∃ m : ℕ, N ≤ (stage m).M := by
        obtain ⟨m, hm⟩ := (stage_M_strictMono.tendsto_atTop.eventually_ge_atTop N).exists
        exact ⟨m, hm⟩
      let m : ℕ := Nat.find hex_k
      have hm_ge : N ≤ (stage m).M := Nat.find_spec hex_k
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm_ge
        have hM0 : (stage 0).M = 0 := rfl
        have hMK : (stage K).M ≥ 0 := Nat.zero_le _
        omega
      let k : ℕ := m - 1
      have hm_eq : m = k + 1 := by omega
      have hk_lt : (stage k).M < N := by
        have hlt : k < m := by omega
        have := Nat.find_min hex_k hlt
        omega
      have hN_le : N ≤ (stage (k + 1)).M := hm_eq ▸ hm_ge
      have hk_ge_K : K ≤ k := by
        by_contra hlt
        have hk_le : k + 1 ≤ K := by omega
        have : (stage (k + 1)).M ≤ (stage K).M := stage_M_strictMono.monotone hk_le
        omega
      -- Helper inequalities on `q := (stage (k + 1)).q`.
      let q : ℕ := (stage (k + 1)).q
      let q_prev : ℕ := (stage k).q
      have hscale := stage_q_ge_scale k
      have hq_pow : 2 ^ (k + 4) ≤ q := (le_max_left _ _).trans hscale
      have hq_M : (k + 4) * ((stage k).M + 1) ^ 2 ≤ q := (le_max_right _ _).trans hscale
      have hq16 : 16 ≤ q := stage_q_ge_16 k
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      have hε_K : max (64 / ε ^ 4) (4 / ε) < (k : ℝ) := by
        have h1 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right 2 K₀).trans hk_ge_K
        linarith
      -- Split into Gap Case (`N ≤ L`) and Block Case (`L < N ≤ M`).
      by_cases hNL : N ≤ (stage (k + 1)).L
      · -- Gap case: `A ∩ [1, N] = (stage k).A`, while `N > (stage k).M = 2 * q_prev^2 + M_prev`.
        have hEq_set : A ∩ Set.Icc 1 N = ((stage k).A : Set ℕ) := by
          rw [hA_inter hN_le]
          ext x
          simp only [Finset.mem_coe, Finset.mem_filter]
          constructor
          · rintro ⟨hx, hxN⟩
            by_contra hxnot
            have hgt := stage_new_gt k hx hxnot
            omega
          · intro hx
            refine ⟨stage_A_mono (Nat.le_succ k) hx, ?_⟩
            have := ((stage k).hA_bounds x hx).2
            omega
        rw [sqrtPartialDensity, hEq_set, Set.ncard_coe_finset]
        have hk_ge_1 : 1 ≤ k := by omega
        let j : ℕ := k - 1
        have hk_eq : k = j + 1 := by omega
        have hcard_le : (stage k).A.card ≤ (stage k).M_prev + (stage k).q := (stage k).hA_card_le
        have hM_eq : (stage k).M = 2 * (stage k).q ^ 2 + (stage k).M_prev := (stage k).hM_eq
        have hscale_j := stage_q_ge_scale j
        have hq_j_M : (j + 4) * ((stage j).M + 1) ^ 2 ≤ (stage k).q := by
          rw [hk_eq]; exact (le_max_right _ _).trans hscale_j
        have hMp_eq : (stage k).M_prev = (stage j).M := by rw [hk_eq]; rfl
        have hqk_pos : (0 : ℝ) < ((stage k).q : ℝ) := by
          have := stage_q_ge_16 j
          rw [← hk_eq] at this
          exact_mod_cast (by omega : 0 < (stage k).q)
        have hsqrtN_ge : Real.sqrt 2 * ((stage k).q : ℝ) ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq hqk_pos.le, ← Real.sqrt_mul (by norm_num)]
          refine Real.sqrt_le_sqrt ?_
          have : 2 * (stage k).q ^ 2 ≤ N := by omega
          exact_mod_cast this
        have hMp_div : ((stage k).M_prev : ℝ) / ((stage k).q : ℝ) ≤ ε := by
          rw [div_le_iff₀ hqk_pos]
          have h1 : (4 / ε) < (k : ℝ) := (le_max_right _ _).trans_lt hε_K
          have h2 : 4 / ε < (j + 4 : ℝ) := by
            have : (k : ℝ) ≤ (j + 4 : ℝ) := by exact_mod_cast (by omega : k ≤ j + 4)
            linarith
          have h3 : (j + 4 : ℝ) * ((stage k).M_prev : ℝ) ≤ ((stage k).q : ℝ) := by
            rw [hMp_eq]
            have hle_sq : (stage j).M ≤ ((stage j).M + 1) ^ 2 := by nlinarith
            have hnat : (j + 4) * (stage j).M ≤ (j + 4) * ((stage j).M + 1) ^ 2 :=
              Nat.mul_le_mul_left (j + 4) hle_sq
            exact_mod_cast hnat.trans hq_j_M
          have h4 : (4 : ℝ) ≤ ε * (j + 4 : ℝ) := by linarith [(div_le_iff₀ hε).mp h2.le]
          have hMp_nn : (0 : ℝ) ≤ ((stage k).M_prev : ℝ) := Nat.cast_nonneg _
          nlinarith only [h3, h4, hMp_nn, hε]
        have hdiv1 : ((stage k).A.card : ℝ) / Real.sqrt N ≤
            ((stage k).M_prev + (stage k).q : ℝ) / (Real.sqrt 2 * ((stage k).q : ℝ)) := by
          have hnum : ((stage k).A.card : ℝ) ≤ ((stage k).M_prev : ℝ) + ((stage k).q : ℝ) := by
            exact_mod_cast hcard_le
          exact div_le_div₀ (by positivity) hnum (by positivity) hsqrtN_ge
        have hsplit : ((stage k).M_prev + (stage k).q : ℝ) / (Real.sqrt 2 * ((stage k).q : ℝ)) =
            1 / Real.sqrt 2 + ((stage k).M_prev : ℝ) / (Real.sqrt 2 * ((stage k).q : ℝ)) := by
          field_simp [hqk_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          ring
        have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hMp_div2 : ((stage k).M_prev : ℝ) / (Real.sqrt 2 * ((stage k).q : ℝ)) ≤
            ((stage k).M_prev : ℝ) / ((stage k).q : ℝ) := by
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqk_pos ?_
          nlinarith
        linarith
      · -- Block case: `L < N ≤ M = 2 * q^2 + M_k`. Let `X = N - L ∈ [1, q^2]`.
        push Not at hNL
        let L : ℕ := (stage (k + 1)).L
        let X : ℕ := N - L
        have hL_eq : L = q ^ 2 + (stage k).M := (stage (k + 1)).hL_eq
        have hM_eq : (stage (k + 1)).M = 2 * q ^ 2 + (stage k).M := (stage (k + 1)).hM_eq
        have hX_le : X ≤ q ^ 2 := by omega
        let U : Finset ℕ := (stage (k + 1)).S'.filter (· ≤ X)
        have hcard_inter : (A ∩ Set.Icc 1 N).ncard ≤ (stage k).M + U.card := by
          rw [hA_inter hN_le, Set.ncard_coe_finset]
          have hsub : (stage (k + 1)).A.filter (· ≤ N) ⊆
              (stage k).A ∪ U.image (fun s ↦ L + s) := by
            intro x hx
            have ⟨hxA, hxN⟩ := Finset.mem_filter.mp hx
            rw [stage_A_succ] at hxA
            rcases Finset.mem_union.mp hxA with h1 | h2
            · exact Finset.mem_union_left _ h1
            · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
              exact Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, by omega⟩))
          have hprev_card : (stage k).A.card ≤ (stage k).M := by
            have hs : (stage k).A ⊆ Finset.Icc 1 (stage k).M := fun x hx ↦
              Finset.mem_Icc.mpr ((stage k).hA_bounds x hx)
            calc (stage k).A.card ≤ (Finset.Icc 1 (stage k).M).card := Finset.card_le_card hs
              _ = (stage k).M := by simp
          calc ((stage (k + 1)).A.filter (· ≤ N)).card
              ≤ ((stage k).A ∪ U.image (fun s ↦ L + s)).card := Finset.card_le_card hsub
            _ ≤ (stage k).A.card + (U.image (fun s ↦ L + s)).card := Finset.card_union_le _ _
            _ ≤ (stage k).M + U.card := Nat.add_le_add hprev_card Finset.card_image_le
        -- Apply Erdős–Turán sliding-window bound to `U ⊆ [1, X]` with `m = q * Nat.sqrt q + 1`.
        let m : ℕ := q * Nat.sqrt q + 1
        have hU_sub : ∀ u ∈ U, 1 ≤ u ∧ u ≤ X := fun u hu ↦ by
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hu
          exact ⟨((stage (k + 1)).hS'_bounds u h1).1, h2⟩
        have hU_sid : IsSidon (U : Set ℕ) := fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h ↦
          (stage (k + 1)).hS'_sid i₁ (Finset.mem_filter.mp hi₁).1
            j₁ (Finset.mem_filter.mp hj₁).1 i₂ (Finset.mem_filter.mp hi₂).1
            j₂ (Finset.mem_filter.mp hj₂).1 h
        have hU_card_le : U.card ≤ q :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (stage (k + 1)).hS'_card_le
        have het := erdos_turan_window_bound (U := U) (X := X) (m := m) (by omega) hU_sub hU_sid
        -- Bound `U.card ≤ Real.sqrt X + 2 * (q : ℝ)^(3/4)` using pure square-root arithmetic.
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hnsqrt_ge : Real.sqrt q / 2 ≤ (Nat.sqrt q : ℝ) := by
          have hlt : q < (Nat.sqrt q + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt q
          have hltr : (q : ℝ) < ((Nat.sqrt q : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
          have hsq : Real.sqrt q < (Nat.sqrt q : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity)]; exact hltr
          have h4 : (4 : ℝ) ≤ Real.sqrt q := by
            rw [Real.le_sqrt (by norm_num) hq_pos.le]
            exact_mod_cast hq16
          linarith
        have hm_ge : (q : ℝ) * Real.sqrt q / 2 ≤ (m : ℝ) := by
          have h1 : (q : ℝ) * (Real.sqrt q / 2) ≤ (q : ℝ) * (Nat.sqrt q : ℝ) :=
            mul_le_mul_of_nonneg_left hnsqrt_ge hq_pos.le
          have h2 : ((q * Nat.sqrt q + 1 : ℕ) : ℝ) = (q : ℝ) * (Nat.sqrt q : ℝ) + 1 := by
            push_cast; ring
          linarith
        have hm_le : (m : ℝ) ≤ (q : ℝ) * Real.sqrt q + 1 := by
          have h1 : (Nat.sqrt q : ℝ) ≤ Real.sqrt q := Real.nat_sqrt_le_real_sqrt
          have h2 : (q : ℝ) * (Nat.sqrt q : ℝ) ≤ (q : ℝ) * Real.sqrt q :=
            mul_le_mul_of_nonneg_left h1 hq_pos.le
          have h3 : ((q * Nat.sqrt q + 1 : ℕ) : ℝ) = (q : ℝ) * (Nat.sqrt q : ℝ) + 1 := by
            push_cast; ring
          linarith
        have hU_le_sqrt : (U.card : ℝ) ≤ Real.sqrt X + Real.sqrt (5 * (q : ℝ) * Real.sqrt q) := by
          have het' : (m : ℝ) * (U.card : ℝ) ^ 2 ≤ ((X : ℝ) + (m : ℝ)) * ((m : ℝ) + (U.card : ℝ)) := by
            simpa only [Nat.cast_add] using het
          exact block_window_sqrt_bound (Nat.cast_nonneg X) (by exact_mod_cast hq16)
            (by exact_mod_cast hX_le) (Nat.cast_nonneg U.card) (by exact_mod_cast hU_card_le)
            hm_ge hm_le het'
        -- Divide by `Real.sqrt N`, using `q^2 + X ≤ N` and `q ≤ Real.sqrt N`.
        have hN_ge_qX : (q : ℝ) ^ 2 + (X : ℝ) ≤ (N : ℝ) := by
          have : q ^ 2 + X ≤ N := by omega
          exact_mod_cast this
        have hsqrtX_div : Real.sqrt X / Real.sqrt N ≤ 1 / Real.sqrt 2 := by
          rw [div_le_div_iff₀ hsqrtN_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), one_mul]
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          have hX_le_r : (X : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hX_le
          linarith
        have hq_le_sqrtN : (q : ℝ) ≤ Real.sqrt N := by
          rw [Real.le_sqrt hq_pos.le hN_pos.le]
          have : q ^ 2 ≤ N := by omega
          exact_mod_cast this
        -- Bound `((stage k).M : ℝ) / Real.sqrt N ≤ ε / 2`.
        have hMk_div : ((stage k).M : ℝ) / Real.sqrt N ≤ ε / 2 := by
          have h1 : ((stage k).M : ℝ) / Real.sqrt N ≤ ((stage k).M : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq_pos hq_le_sqrtN
          have h2 : ((stage k).M : ℝ) / (q : ℝ) ≤ ε / 2 := by
            rw [div_le_iff₀ hq_pos]
            have hk_big : 4 / ε < (k : ℝ) := (le_max_right _ _).trans_lt hε_K
            have h3 : 4 ≤ ε * (k : ℝ) := by linarith [(div_le_iff₀ hε).mp hk_big.le]
            have h4 : (k : ℝ) * ((stage k).M : ℝ) ≤ (q : ℝ) := by
              have hle_sq : (stage k).M ≤ ((stage k).M + 1) ^ 2 := by nlinarith only []
              have hnat : k * (stage k).M ≤ (k + 4) * ((stage k).M + 1) ^ 2 :=
                Nat.mul_le_mul (by omega) hle_sq
              exact_mod_cast hnat.trans hq_M
            have hM_nn : (0 : ℝ) ≤ ((stage k).M : ℝ) := Nat.cast_nonneg _
            nlinarith only [h3, h4, hM_nn, hε]
          exact h1.trans h2
        -- Bound `Real.sqrt (5 * q * Real.sqrt q) / Real.sqrt N ≤ ε / 2`.
        have herr_div : Real.sqrt (5 * (q : ℝ) * Real.sqrt q) / Real.sqrt N ≤ ε / 2 := by
          have h1 : Real.sqrt (5 * (q : ℝ) * Real.sqrt q) / Real.sqrt N ≤
              Real.sqrt (5 * (q : ℝ) * Real.sqrt q) / (q : ℝ) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hq_pos hq_le_sqrtN
          have h2 : Real.sqrt (5 * (q : ℝ) * Real.sqrt q) / (q : ℝ) ≤ ε / 2 := by
            rw [div_le_iff₀ hq_pos, Real.sqrt_le_left (by positivity)]
            have hq_big400 : 400 / ε ^ 4 ≤ (q : ℝ) := by
              have h1' : 64 / ε ^ 4 < (k : ℝ) := (le_max_left _ _).trans_lt hε_K
              have h2' : 8 * k ≤ 2 ^ (k + 4) := by
                have := Nat.lt_two_pow_self (n := k)
                have hpow : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
                omega
              have h3' : 8 * (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2'.trans hq_pow
              have h400_512 : 400 / ε ^ 4 ≤ 8 * (64 / ε ^ 4) := by
                rw [← mul_div_assoc]
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
              linarith only [h1', h3', h400_512]
            have h400 : 400 ≤ ε ^ 4 * (q : ℝ) := by
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp hq_big400
              linarith only [this]
            have h20 : 20 ≤ ε ^ 2 * Real.sqrt q := by
              have hsq : (20 : ℝ) ^ 2 ≤ (ε ^ 2 * Real.sqrt q) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hq_pos.le]
                have hpow4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
                linarith only [h400, hpow4]
              have hnn : 0 ≤ ε ^ 2 * Real.sqrt q := by positivity
              nlinarith only [hsq, hnn]
            have hmul : 20 * (q : ℝ) * Real.sqrt q ≤ ε ^ 2 * (Real.sqrt q) ^ 2 * (q : ℝ) := by
              have hstep := mul_le_mul_of_nonneg_right h20 (by positivity : 0 ≤ (q : ℝ) * Real.sqrt q)
              linarith only [hstep,
                show ε ^ 2 * Real.sqrt q * ((q : ℝ) * Real.sqrt q) =
                  ε ^ 2 * (Real.sqrt q) ^ 2 * (q : ℝ) by ring,
                show 20 * ((q : ℝ) * Real.sqrt q) = 20 * (q : ℝ) * Real.sqrt q by ring]
            rw [Real.sq_sqrt hq_pos.le] at hmul
            linarith only [hmul, show (ε / 2 * (q : ℝ)) ^ 2 = ε ^ 2 * (q : ℝ) * (q : ℝ) / 4 by ring]
          exact h1.trans h2
        rw [sqrtPartialDensity]
        have hncard_r : ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ ((stage k).M : ℝ) + (U.card : ℝ) := by
          exact_mod_cast hcard_inter
        calc ((A ∩ Set.Icc 1 N).ncard : ℝ) / Real.sqrt N
            ≤ (((stage k).M : ℝ) + (Real.sqrt X + Real.sqrt (5 * (q : ℝ) * Real.sqrt q))) /
                Real.sqrt N := by
              refine div_le_div_of_nonneg_right ?_ hsqrtN_pos.le
              linarith
          _ = ((stage k).M : ℝ) / Real.sqrt N + Real.sqrt X / Real.sqrt N +
                Real.sqrt (5 * (q : ℝ) * Real.sqrt q) / Real.sqrt N := by ring
          _ ≤ 1 / Real.sqrt 2 + ε := by linarith

private lemma kruckeberg_lower : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop,
    1 / Real.sqrt 2 - ε ≤ sqrtPartialDensity kruckebergSet N := by
      let A := kruckebergSet
      have hA_inter : ∀ {m N : ℕ}, N ≤ (stage m).M →
          A ∩ Set.Icc 1 N = (((stage m).A.filter (· ≤ N)) : Set ℕ) :=
        fun h ↦ kruckebergSet_inter h
      intro ε hε
      rw [Filter.frequently_atTop]
      intro B₀
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / ε)
      let k : ℕ := max B₀ (max 2 K₀)
      let N : ℕ := (stage (k + 1)).M
      refine ⟨N, ?_, ?_⟩
      · have h1 : k ≤ (stage k).M := stage_M_strictMono.id_le k
        have h2 : (stage k).M < (stage (k + 1)).M := stage_M_strictMono (Nat.lt_succ_self k)
        have h3 : B₀ ≤ k := le_max_left _ _
        omega
      · let q : ℕ := (stage (k + 1)).q
        have hscale := stage_q_ge_scale k
        have hq_M : (k + 4) * ((stage k).M + 1) ^ 2 ≤ q := (le_max_right _ _).trans hscale
        have hq16 : 16 ≤ q := stage_q_ge_16 k
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hM_eq : N = 2 * q ^ 2 + (stage k).M := (stage (k + 1)).hM_eq
        have hN_pos : (0 : ℝ) < (N : ℝ) := by
          have : 0 < N := by nlinarith
          exact_mod_cast this
        have hcard_ge : q - (stage k).M ≤ (A ∩ Set.Icc 1 N).ncard := by
          rw [hA_inter le_rfl, Set.ncard_coe_finset]
          have hfilt : (stage (k + 1)).A.filter (· ≤ N) = (stage (k + 1)).A := by
            refine Finset.filter_true_of_mem fun x hx ↦ ((stage (k + 1)).hA_bounds x hx).2
          rw [hfilt]
          have hB_card : ((stage (k + 1)).S'.image (fun s ↦ (stage (k + 1)).L + s)).card =
              (stage (k + 1)).S'.card :=
            Finset.card_image_of_injective _ (add_right_injective _)
          calc q - (stage k).M
              ≤ (stage (k + 1)).S'.card := (stage (k + 1)).hS'_card_ge
            _ = ((stage (k + 1)).S'.image (fun s ↦ (stage (k + 1)).L + s)).card := hB_card.symm
            _ ≤ (stage (k + 1)).A.card := Finset.card_le_card (stage (k + 1)).hB_sub
        have hMp_le_q : (stage k).M ≤ q := by
          have hle_sq : (stage k).M ≤ ((stage k).M + 1) ^ 2 := by nlinarith only []
          have : (stage k).M ≤ (k + 4) * ((stage k).M + 1) ^ 2 :=
            hle_sq.trans (Nat.le_mul_of_pos_left _ (by omega))
          exact this.trans hq_M
        have hMp_div : ((stage k).M : ℝ) / (q : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hq_pos]
          have hk_big : 4 / ε < (k : ℝ) :=
            lt_of_lt_of_le hK₀ (by exact_mod_cast (le_max_right 2 K₀).trans (le_max_right B₀ _))
          have h1 : 4 ≤ ε * (k : ℝ) := by linarith only [(div_le_iff₀ hε).mp hk_big.le]
          have h2 : (k : ℝ) * ((stage k).M : ℝ) ≤ (q : ℝ) := by
            have hle_sq : (stage k).M ≤ ((stage k).M + 1) ^ 2 := by nlinarith only []
            have : k * (stage k).M ≤ (k + 4) * ((stage k).M + 1) ^ 2 :=
              Nat.mul_le_mul (by omega) hle_sq
            exact_mod_cast this.trans hq_M
          have hM_nn : (0 : ℝ) ≤ ((stage k).M : ℝ) := Nat.cast_nonneg _
          nlinarith only [h1, h2, hM_nn, hε]
        have hsqrtN_le : Real.sqrt N ≤ Real.sqrt 2 * (q : ℝ) * (1 + ((stage k).M : ℝ) / (q : ℝ)) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hsq : (Real.sqrt 2 * (q : ℝ) * (1 + ((stage k).M : ℝ) / (q : ℝ))) ^ 2 =
              2 * (q : ℝ) ^ 2 + 4 * (q : ℝ) * ((stage k).M : ℝ) + 2 * ((stage k).M : ℝ) ^ 2 := by
            have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp [hq_pos.ne']
            nlinarith
          rw [hsq]
          have hNr : (N : ℝ) = 2 * (q : ℝ) ^ 2 + ((stage k).M : ℝ) := by exact_mod_cast hM_eq
          rw [hNr]
          have hM_nn : (0 : ℝ) ≤ ((stage k).M : ℝ) := Nat.cast_nonneg _
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
          nlinarith only [hM_nn, hq1]
        have hnum_ge : (q : ℝ) * (1 - ((stage k).M : ℝ) / (q : ℝ)) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) := by
          have h1 : ((q - (stage k).M : ℕ) : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) := by
            exact_mod_cast hcard_ge
          rw [Nat.cast_sub hMp_le_q] at h1
          have h2 : (q : ℝ) * (1 - ((stage k).M : ℝ) / (q : ℝ)) = (q : ℝ) - ((stage k).M : ℝ) := by
            field_simp [hq_pos.ne']
          linarith
        rw [sqrtPartialDensity]
        let r : ℝ := ((stage k).M : ℝ) / (q : ℝ)
        have hr_nn : 0 ≤ r := by positivity
        have hr_le : r ≤ ε / 2 := hMp_div
        have h1mr_pos : 0 ≤ 1 - r := by
          have : (stage k).M ≤ q := hMp_le_q
          have : ((stage k).M : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          have : r ≤ 1 := (div_le_one hq_pos).mpr this
          linarith
        have hquot : (1 - r) / (Real.sqrt 2 * (1 + r)) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) / Real.sqrt N := by
          have hstep1 : ((q : ℝ) * (1 - r)) / (Real.sqrt 2 * (q : ℝ) * (1 + r)) ≤
              ((A ∩ Set.Icc 1 N).ncard : ℝ) / Real.sqrt N :=
            div_le_div₀ (by positivity) hnum_ge (Real.sqrt_pos.mpr hN_pos) hsqrtN_le
          have heq : ((q : ℝ) * (1 - r)) / (Real.sqrt 2 * (q : ℝ) * (1 + r)) =
              (1 - r) / (Real.sqrt 2 * (1 + r)) := by
            field_simp [hq_pos.ne']
          linarith
        have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have halg : 1 / Real.sqrt 2 - ε ≤ (1 - r) / (Real.sqrt 2 * (1 + r)) := by
          have h1 : (1 - r) / (Real.sqrt 2 * (1 + r)) =
              1 / Real.sqrt 2 - (2 * r) / (Real.sqrt 2 * (1 + r)) := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
              (by linarith : (1 + r) ≠ 0)]
            ring
          rw [h1]
          have h2 : (2 * r) / (Real.sqrt 2 * (1 + r)) ≤ 2 * r := by
            refine div_le_self (by positivity) ?_
            nlinarith
          linarith
        exact halg.trans hquot

/--
Krückeberg ([Kr61]) exhibited an infinite Sidon set `A` with
`sidonUpperDensity A = 1 / Real.sqrt 2`, improving Erdős’ earlier
`1 / 2` lower bound.

[Kr61] Krückeberg, Fritz, $B\sb{2}$-Folgen und verwandte Zahlenfolgen. J. Reine Angew. Math. (1961), 53-60.
-/
theorem erdos_329.variants.kruckeberg_1961 : ∃ (A : Set ℕ), IsSidon A ∧
    sidonUpperDensity A = 1 / Real.sqrt 2 := by
  refine ⟨kruckebergSet, ?_, ?_⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hi₁
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hj₁
    obtain ⟨k₃, hk₃⟩ := Set.mem_iUnion.mp hi₂
    obtain ⟨k₄, hk₄⟩ := Set.mem_iUnion.mp hj₂
    let K : ℕ := max (max k₁ k₂) (max k₃ k₄)
    have h1 : i₁ ∈ ((stage K).A : Set ℕ) :=
      stage_A_mono ((le_max_left _ _).trans (le_max_left _ _)) hk₁
    have h2 : j₁ ∈ ((stage K).A : Set ℕ) :=
      stage_A_mono ((le_max_right _ _).trans (le_max_left _ _)) hk₂
    have h3 : i₂ ∈ ((stage K).A : Set ℕ) :=
      stage_A_mono ((le_max_left _ _).trans (le_max_right _ _)) hk₃
    have h4 : j₂ ∈ ((stage K).A : Set ℕ) :=
      stage_A_mono ((le_max_right _ _).trans (le_max_right _ _)) hk₄
    exact (stage K).hA_sid i₁ h1 j₁ h2 i₂ h3 j₂ h4 hsum
  · have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ sqrtPartialDensity kruckebergSet N) := by
      refine ⟨1 / Real.sqrt 2 + 1, ?_⟩
      exact Filter.eventually_map.mpr (kruckeberg_upper 1 one_pos)
    have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun N ↦ sqrtPartialDensity kruckebergSet N) := by
      refine ⟨0, fun a ha ↦ ?_⟩
      obtain ⟨N, hN⟩ := (Filter.eventually_map.mp ha).exists
      exact le_trans (by dsimp only [sqrtPartialDensity]; positivity) hN
    rw [sidonUpperDensity]
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact Filter.limsup_le_of_le hbdd_below (kruckeberg_upper ε hε)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 : 1 / Real.sqrt 2 - ε ≤ limsup (fun N ↦ sqrtPartialDensity kruckebergSet N) atTop :=
        Filter.le_limsup_of_frequently_le (kruckeberg_lower ε hε) hbdd_above
      linarith

end Erdos329

#print axioms Erdos329.erdos_329.variants.kruckeberg_1961
