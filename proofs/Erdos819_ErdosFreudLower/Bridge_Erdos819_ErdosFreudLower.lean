import Papers.arxiv_2104_12711.BoseChowla

/-!
# Bridge: `FormalConjectures/ErdosProblems/819.lean` (`erdos_819.variants.erdos_freud_lower`)

Proves `Erdos819.erdos_819.variants.erdos_freud_lower` (Erdős–Freud 1991: for every $\varepsilon > 0$
and all sufficiently large $N$, there exists $A \subseteq \{1, \dots, N\}$ of size
$\lfloor \sqrt{N} \rfloor$ with $|(A + A) \cap [1, N]| \ge (3/8 - \varepsilon) N$) from
`Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow` in
`google-deepmind/formal-papers-2021 :: arxiv/2104.12711`
(Melvyn B. Nathanson, *The Bose-Chowla argument for Sidon sets*, `arXiv:2104.12711`).
-/

open Filter Asymptotics
open scoped Finset Pointwise

namespace Erdos819

/-- $f(N)$ is the maximum of $\lvert (A + A) \cap [1, N] \rvert$ over all
$A \subseteq \{1, \ldots, N\}$ with $\lvert A \rvert = \lfloor N^{1/2} \rfloor$, where
$\lfloor N^{1/2} \rfloor$ is `Nat.sqrt N`. Such sets exist for every $N$, since
$\lfloor N^{1/2} \rfloor \leq N$, so the maximum is over a nonempty family. -/
def f (N : ℕ) : ℕ :=
  (Finset.powersetCard (Nat.sqrt N) (Finset.Icc 1 N)).sup
    fun A ↦ #((A + A) ∩ Finset.Icc 1 N)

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
      have hx' : x = a ∨ x = b := by
        simpa [s₁] using hx
      rcases hx' with rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
    · refine ⟨?_, by simp [s₂, hsum]⟩
      intro x hx
      have hx' : x = c ∨ x = d := by
        simpa [s₂] using hx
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
      simpa using Multiset.cons_inj_right a |>.mp hm_eq
    simpa using this
  · right
    refine ⟨rfl, ?_⟩
    have hm_eq' : ({a, b} : Multiset ℤ) = {a, c} := by
      rw [hm_eq, Multiset.pair_comm]
    have : ({b} : Multiset ℤ) = {c} := by
      simpa using Multiset.cons_inj_right a |>.mp hm_eq'
    simpa using this

private lemma exists_nat_sidon_of_maxSidonCard (M : ℕ) :
    ∃ T : Finset ℕ,
      (∀ t ∈ T, 1 ≤ t ∧ t ≤ M) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      T.card = Papers.arxiv_2104_12711.maxSidonCard 2 M := by
  let K : Set ℕ := {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ M) ∧
    Set.IsAddSidonOfOrder (A : Set ℤ) 2 1 ∧ A.card = k}
  have hK_ne : K.Nonempty := ⟨0, ∅, by simp, fun _ F hF ↦ by
    by_contra hgt
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard2 : (s : Multiset ℤ).card = 2 := s.prop
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (s : Multiset ℤ).card)
    have := (hF s hs).1 x hx
    simp at this, rfl⟩
  have hK_bdd : BddAbove K := Papers.arxiv_2104_12711.bddAbove_sidonCardSet 2 M
  have hmem : Papers.arxiv_2104_12711.maxSidonCard 2 M ∈ K := by
    rw [Papers.arxiv_2104_12711.maxSidonCard_def]
    exact Nat.sSup_mem hK_ne hK_bdd
  obtain ⟨S, hS_bounds, hS_sid, hS_card⟩ := hmem
  refine ⟨S.image Int.toNat, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    have ⟨h1, h2⟩ := hS_bounds a ha
    omega
  · intro a ha b hb c hc d hd hsum
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    have ha1 := (hS_bounds a' ha').1
    have hb1 := (hS_bounds b' hb').1
    have hc1 := (hS_bounds c' hc').1
    have hd1 := (hS_bounds d' hd').1
    have hsum' : a' + b' = c' + d' := by omega
    rcases sidon_pair_eq_of_isAddSidonOfOrder_two hS_sid ha' hb' hc' hd' hsum' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [← hS_card]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have hx1 := (hS_bounds x hx).1
    have hy1 := (hS_bounds y hy).1
    omega

private lemma erdos_freud_construction {N M : ℕ} (h4M : 4 * M ≤ N) {T : Finset ℕ}
    (hT_bounds : ∀ t ∈ T, 1 ≤ t ∧ t ≤ M)
    (hT_sid : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (hT_card : 2 * T.card ≤ Nat.sqrt N) :
    (3 / 2 : ℝ) * (T.card : ℝ) ^ 2 - (T.card : ℝ) / 2 ≤ (f N : ℝ) := by
  classical
  let S₁ : Finset ℕ := T.image (fun s ↦ 2 * s - 1)
  let S₂ : Finset ℕ := T.image (fun s ↦ 2 * (M + 1 - s))
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 (2 * M) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have ⟨h1, h2⟩ := hT_bounds s hs
    simp only [Finset.mem_Icc]
    omega
  have hS₂_sub : S₂ ⊆ Finset.Icc 1 (2 * M) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have ⟨h1, h2⟩ := hT_bounds s hs
    simp only [Finset.mem_Icc]
    omega
  have hS₁_odd : ∀ x ∈ S₁, x % 2 = 1 := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have := (hT_bounds s hs).1
    omega
  have hS₂_even : ∀ y ∈ S₂, y % 2 = 0 := by
    intro y hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    omega
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := hS₁_odd x hx₁
    have h2 := hS₂_even x hx₂
    omega
  have hS₁_card : S₁.card = T.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    dsimp only at hab
    have := (hT_bounds a ha).1
    have := (hT_bounds b hb).1
    omega
  have hS₂_card : S₂.card = T.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    dsimp only at hab
    have := (hT_bounds a ha).2
    have := (hT_bounds b hb).2
    omega
  let U : Finset ℕ := S₁ ∪ S₂
  have hU_sub : U ⊆ Finset.Icc 1 N := by
    intro x hx
    have hx' : x ∈ Finset.Icc 1 (2 * M) := by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hS₁_sub h1
      · exact hS₂_sub h2
    simp only [Finset.mem_Icc] at hx' ⊢
    omega
  have hU_card : U.card = 2 * T.card := by
    rw [Finset.card_union_of_disjoint hdisj_S, hS₁_card, hS₂_card]
    ring
  -- Pad `U` to `A ⊆ Icc 1 N` of exact cardinality `Nat.sqrt N`.
  have hrem : Nat.sqrt N - U.card ≤ ((Finset.Icc 1 N) \ U).card := by
    rw [Finset.card_sdiff_of_subset hU_sub]
    have hIcc : (Finset.Icc 1 N).card = N := by simp
    have hsq : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hrem
  let A : Finset ℕ := U ∪ P
  have hdisj_UP : Disjoint U P :=
    Disjoint.mono_right hP_sub disjoint_sdiff_self_right
  have hA_sub : A ⊆ Finset.Icc 1 N :=
    Finset.union_subset hU_sub (hP_sub.trans Finset.sdiff_subset)
  have hA_card : A.card = Nat.sqrt N := by
    rw [Finset.card_union_of_disjoint hdisj_UP, hP_card]
    omega
  have hA_mem : A ∈ Finset.powersetCard (Nat.sqrt N) (Finset.Icc 1 N) :=
    Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩
  have hS₁_A : S₁ ⊆ A := Finset.subset_union_left.trans Finset.subset_union_left
  have hS₂_A : S₂ ⊆ A := Finset.subset_union_right.trans Finset.subset_union_left
  -- Both `S₁ + S₁` and `S₁ + S₂` lie inside `(A + A) ∩ Icc 1 N` and are disjoint by parity.
  have h11_sub : S₁ + S₁ ⊆ (A + A) ∩ Finset.Icc 1 N := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    refine Finset.mem_inter.mpr ⟨Finset.add_mem_add (hS₁_A hx) (hS₁_A hy), ?_⟩
    have hx' := Finset.mem_Icc.mp (hS₁_sub hx)
    have hy' := Finset.mem_Icc.mp (hS₁_sub hy)
    simp only [Finset.mem_Icc]
    omega
  have h12_sub : S₁ + S₂ ⊆ (A + A) ∩ Finset.Icc 1 N := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    refine Finset.mem_inter.mpr ⟨Finset.add_mem_add (hS₁_A hx) (hS₂_A hy), ?_⟩
    have hx' := Finset.mem_Icc.mp (hS₁_sub hx)
    have hy' := Finset.mem_Icc.mp (hS₂_sub hy)
    simp only [Finset.mem_Icc]
    omega
  have hdisj_sums : Disjoint (S₁ + S₁) (S₁ + S₂) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_add.mp hz₁
    obtain ⟨x₂, hx₂, y₂, hy₂, hEq⟩ := Finset.mem_add.mp hz₂
    have := hS₁_odd x₁ hx₁
    have := hS₁_odd y₁ hy₁
    have := hS₁_odd x₂ hx₂
    have := hS₂_even y₂ hy₂
    omega
  -- Lower bound `#(S₁ + S₁) ≥ #(T.sym2) = (T.card + 1).choose 2`.
  have hcard11 : T.sym2.card ≤ (S₁ + S₁).card := by
    let φ : Sym2 ℕ → ℕ :=
      Sym2.lift ⟨fun a b ↦ (2 * a - 1) + (2 * b - 1), fun a b ↦ add_comm _ _⟩
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro p hp
      induction p using Sym2.ind with
      | _ a b =>
        have ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp (Finset.mem_coe.mp hp)
        exact Finset.mem_coe.mpr (Finset.add_mem_add
          (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb))
    · intro p₁ hp₁ p₂ hp₂ hEq
      induction p₁ using Sym2.ind with
      | _ a b =>
        induction p₂ using Sym2.ind with
        | _ c d =>
          have ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp (Finset.mem_coe.mp hp₁)
          have ⟨hc, hd⟩ := Finset.mk_mem_sym2_iff.mp (Finset.mem_coe.mp hp₂)
          have := (hT_bounds a ha).1
          have := (hT_bounds b hb).1
          have := (hT_bounds c hc).1
          have := (hT_bounds d hd).1
          have hsum : a + b = c + d := by
            dsimp only [φ] at hEq
            simp only [Sym2.lift_mk] at hEq
            omega
          rcases hT_sid a ha b hb c hc d hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
  -- Lower bound `#(S₁ + S₂) ≥ #(T.offDiag) = T.card * T.card - T.card`.
  have hcard12 : T.offDiag.card ≤ (S₁ + S₂).card := by
    let ψ : ℕ × ℕ → ℕ := fun p ↦ (2 * p.1 - 1) + 2 * (M + 1 - p.2)
    refine Finset.card_le_card_of_injOn ψ ?_ ?_
    · rintro ⟨a, b⟩ hab
      have ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp hab)
      exact Finset.mem_coe.mpr (Finset.add_mem_add
        (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb))
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hEq
      have ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp hab)
      have ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp hcd)
      have := hT_bounds a ha
      have := hT_bounds b hb
      have := hT_bounds c hc
      have := hT_bounds d hd
      dsimp only [ψ] at hEq
      have hsum : a + d = c + b := by omega
      rcases hT_sid a ha d hd c hc b hb hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hne rfl).elim
  -- Combine bounds to conclude `f N ≥ 3/2 * |T|^2 - |T|/2`.
  have hf_ge : (S₁ + S₁).card + (S₁ + S₂).card ≤ f N := by
    calc (S₁ + S₁).card + (S₁ + S₂).card
        = ((S₁ + S₁) ∪ (S₁ + S₂)).card := (Finset.card_union_of_disjoint hdisj_sums).symm
      _ ≤ ((A + A) ∩ Finset.Icc 1 N).card :=
          Finset.card_le_card (Finset.union_subset h11_sub h12_sub)
      _ ≤ f N := Finset.le_sup (f := fun B ↦ #((B + B) ∩ Finset.Icc 1 N)) hA_mem
  have hsym2 : (T.sym2.card : ℝ) = ((T.card : ℝ) ^ 2 + (T.card : ℝ)) / 2 := by
    rw [Finset.card_sym2, Nat.cast_choose_two]
    push_cast
    ring
  have hoff : (T.offDiag.card : ℝ) = (T.card : ℝ) ^ 2 - (T.card : ℝ) := by
    rw [Finset.offDiag_card]
    have hle : T.card ≤ T.card * T.card := Nat.le_mul_self T.card
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have h11r : (T.sym2.card : ℝ) ≤ ((S₁ + S₁).card : ℝ) := by exact_mod_cast hcard11
  have h12r : (T.offDiag.card : ℝ) ≤ ((S₁ + S₂).card : ℝ) := by exact_mod_cast hcard12
  have hfr : ((S₁ + S₁).card : ℝ) + ((S₁ + S₂).card : ℝ) ≤ (f N : ℝ) := by exact_mod_cast hf_ge
  linarith

/--
Erdős and Freud [ErFr91] proved
$$\left(\frac{3}{8}-o(1)\right)N \leq f(N) \leq \left(\frac{1}{2}+o(1)\right)N.$$

This is the lower bound.
-/
theorem erdos_819.variants.erdos_freud_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (3 / 8 - ε) * N ≤ (f N : ℝ) := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  -- Apply Bose–Chowla (`Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow`) for `h = 2`.
  have hlim : (1 : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ (((Papers.arxiv_2104_12711.maxSidonCard 2 m : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) : ℝ) : EReal))
        atTop :=
    Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow (h := 2) (by norm_num)
  have hlt_lim : ((1 - δ : ℝ) : EReal) <
      Filter.liminf
        (fun m : ℕ ↦ (((Papers.arxiv_2104_12711.maxSidonCard 2 m : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) : ℝ) : EReal))
        atTop := by
    have hlt1 : ((1 - δ : ℝ) : EReal) < (1 : EReal) := by
      rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
      linarith
    exact lt_of_lt_of_le hlt1 hlim
  have hev_m : ∀ᶠ m : ℕ in atTop,
      (1 - δ) * Real.sqrt m ≤ (Papers.arxiv_2104_12711.maxSidonCard 2 m : ℝ) := by
    have hev0 := Filter.eventually_lt_of_lt_liminf hlt_lim
    filter_upwards [hev0, eventually_ge_atTop 1] with m hm hm1
    rw [EReal.coe_lt_coe_iff] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hsqrt_eq : (m : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt m := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hsqrt_eq] at hm
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    exact ((lt_div_iff₀ hsqrt_pos).mp hm).le
  have htend_div4 : Tendsto (fun N : ℕ ↦ N / 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨4 * b, fun N hN ↦ by omega⟩
  have hev_div4 : ∀ᶠ N : ℕ in atTop,
      (1 - δ) * Real.sqrt (N / 4 : ℕ) ≤
        (Papers.arxiv_2104_12711.maxSidonCard 2 (N / 4) : ℝ) :=
    htend_div4.eventually hev_m
  -- Choose a large threshold `N₀` where all lower-order terms are absorbed into `ε * N`.
  let N₀ : ℕ := max 64 (Nat.ceil (max (16 / δ ^ 2) (16 / ε ^ 2)) + 16)
  filter_upwards [hev_div4, eventually_ge_atTop N₀] with N hsid_N hN_ge
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_big : max (16 / δ ^ 2) (16 / ε ^ 2) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (max (16 / δ ^ 2) (16 / ε ^ 2)) ≤ N :=
      le_trans (by omega) ((le_max_right _ _).trans hN_ge)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hsqrtN_ge_δ : 4 / δ ≤ Real.sqrt N := by
    have h1 : 16 / δ ^ 2 ≤ (N : ℝ) := (le_max_left _ _).trans hN_big
    rw [Real.le_sqrt (by positivity) hN_pos.le]
    have : (4 / δ) ^ 2 = 16 / δ ^ 2 := by ring
    linarith
  have hsqrtN_ge_ε : 4 / ε ≤ Real.sqrt N := by
    have h1 : 16 / ε ^ 2 ≤ (N : ℝ) := (le_max_right _ _).trans hN_big
    rw [Real.le_sqrt (by positivity) hN_pos.le]
    have : (4 / ε) ^ 2 = 16 / ε ^ 2 := by ring
    linarith
  -- Construct Sidon set `T₀ ⊆ [1, N / 4]` and truncate to `T ⊆ T₀` of size `min #T₀ (Nat.sqrt N / 2)`.
  obtain ⟨T₀, hT₀_bounds, hT₀_sid, hT₀_card⟩ := exists_nat_sidon_of_maxSidonCard (N / 4)
  let k : ℕ := min T₀.card (Nat.sqrt N / 2)
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left T₀.card (Nat.sqrt N / 2))
  have hT_bounds : ∀ t ∈ T, 1 ≤ t ∧ t ≤ N / 4 := fun t ht ↦ hT₀_bounds t (hT_sub ht)
  have hT_sid : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
    fun a ha b hb c hc d hd h ↦
      hT₀_sid a (hT_sub ha) b (hT_sub hb) c (hT_sub hc) d (hT_sub hd) h
  have h2T : 2 * T.card ≤ Nat.sqrt N := by
    have hk_le : k ≤ Nat.sqrt N / 2 := Nat.min_le_right _ _
    omega
  have hcons := erdos_freud_construction (N := N) (M := N / 4) (by omega) hT_bounds hT_sid h2T
  -- Lower bound `(T.card : ℝ) ≥ (1 - δ) * Real.sqrt (N / 4 : ℕ)`.
  have hk_ge : (1 - δ) * Real.sqrt (N / 4 : ℕ) ≤ (T.card : ℝ) := by
    rw [hT_card]
    simp only [Nat.cast_min]
    refine le_min ?_ ?_
    · rwa [hT₀_card]
    · -- Show `(1 - δ) * Real.sqrt (N / 4 : ℕ) ≤ (Nat.sqrt N / 2 : ℕ)`.
      have hdiv_le : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
        have h4 : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
        have h4r : 4 * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
        linarith
      have hsqrt_div : Real.sqrt (N / 4 : ℕ) ≤ Real.sqrt N / 2 := by
        calc Real.sqrt (N / 4 : ℕ) ≤ Real.sqrt ((N : ℝ) / 4) := Real.sqrt_le_sqrt hdiv_le
          _ = Real.sqrt N / 2 := by
              rw [Real.sqrt_div hN_pos.le,
                show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hnsqrt : Real.sqrt N - 1 < (Nat.sqrt N : ℝ) := by
        have hlt : N < (Nat.sqrt N + 1) ^ 2 := by
          rw [sq]; exact Nat.lt_succ_sqrt N
        have hltr : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
        have hsq : Real.sqrt N < (Nat.sqrt N : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]
          exact hltr
        linarith
      have hhalf_nat : ((Nat.sqrt N : ℝ) - 1) / 2 ≤ ((Nat.sqrt N / 2 : ℕ) : ℝ) := by
        have h2 : Nat.sqrt N ≤ 2 * (Nat.sqrt N / 2) + 1 := by omega
        have h2r : (Nat.sqrt N : ℝ) ≤ 2 * ((Nat.sqrt N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        linarith
      have hδ_abs : 2 ≤ δ * Real.sqrt N / 2 := by
        have := (div_le_iff₀ hδ_pos).mp hsqrtN_ge_δ
        linarith
      calc (1 - δ) * Real.sqrt (N / 4 : ℕ)
          ≤ (1 - δ) * (Real.sqrt N / 2) :=
            mul_le_mul_of_nonneg_left hsqrt_div h1mδ_pos.le
        _ = Real.sqrt N / 2 - δ * Real.sqrt N / 2 := by ring
        _ ≤ Real.sqrt N / 2 - 2 := by linarith
        _ ≤ ((Nat.sqrt N : ℝ) - 1) / 2 := by linarith
        _ ≤ ((Nat.sqrt N / 2 : ℕ) : ℝ) := hhalf_nat
  -- Upper bound `(T.card : ℝ) ≤ Real.sqrt N / 2`.
  have hk_le : (T.card : ℝ) ≤ Real.sqrt N / 2 := by
    have h1 : 2 * (T.card : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast h2T
    have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    linarith
  -- Square the lower bound on `T.card` and combine with `hcons`.
  have hdiv_ge : (N : ℝ) / 4 - 1 ≤ ((N / 4 : ℕ) : ℝ) := by
    have h4 : N ≤ 4 * (N / 4) + 3 := by omega
    have h4r : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h4
    linarith
  have hk_sq : (1 - δ) ^ 2 * ((N : ℝ) / 4 - 1) ≤ (T.card : ℝ) ^ 2 := by
    have hsq1 : ((1 - δ) * Real.sqrt (N / 4 : ℕ)) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_ge 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq1
    have hsq2 : (1 - δ) ^ 2 * ((N : ℝ) / 4 - 1) ≤ (1 - δ) ^ 2 * ((N / 4 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge (sq_nonneg _)
    exact hsq2.trans hsq1
  -- Show `(3 / 8 - ε) * N ≤ 3 / 2 * (1 - δ)^2 * (N / 4 - 1) - Real.sqrt N / 4`.
  have hsqrtN_le_εN : Real.sqrt N ≤ ε * (N : ℝ) / 4 := by
    have h1 : 4 ≤ ε * Real.sqrt N := by linarith [(div_le_iff₀ hε).mp hsqrtN_ge_ε]
    have h2 : 4 * Real.sqrt N ≤ ε * (Real.sqrt N) ^ 2 := by
      nlinarith [Real.sqrt_nonneg N]
    rw [Real.sq_sqrt hN_pos.le] at h2
    linarith
  have h2_le_εN : (2 : ℝ) ≤ ε * (N : ℝ) / 8 := by
    have hmul : 4 ≤ ε * Real.sqrt N := by linarith [(div_le_iff₀ hε).mp hsqrtN_ge_ε]
    have h4 : (4 : ℝ) ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      have : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
      linarith
    have h2 : 4 * 4 ≤ ε * (Real.sqrt N) ^ 2 := by
      nlinarith [Real.sqrt_nonneg N]
    rw [Real.sq_sqrt hN_pos.le] at h2
    linarith
  have h1mδ_sq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith
  have h1mδ_le1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
  have hmain : (3 / 8 - ε) * (N : ℝ) ≤ (3 / 2 : ℝ) * (T.card : ℝ) ^ 2 - (T.card : ℝ) / 2 := by
    have hA : (3 / 2 : ℝ) * ((1 - δ) ^ 2 * ((N : ℝ) / 4 - 1)) ≤ (3 / 2 : ℝ) * (T.card : ℝ) ^ 2 := by
      linarith
    have hB1 : (3 / 8 : ℝ) * (1 - 2 * δ) * (N : ℝ) ≤ (3 / 8 : ℝ) * (1 - δ) ^ 2 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mδ_sq (by norm_num)) hN_pos.le
    have hB2 : (3 / 2 : ℝ) * (1 - δ) ^ 2 ≤ 3 / 2 := by linarith
    have hB : (3 / 8 : ℝ) * (1 - 2 * δ) * (N : ℝ) - 3 / 2 ≤
        (3 / 2 : ℝ) * ((1 - δ) ^ 2 * ((N : ℝ) / 4 - 1)) := by
      linarith
    have hC : (3 / 4 : ℝ) * δ * (N : ℝ) ≤ (3 / 8 : ℝ) * ε * (N : ℝ) := by
      have : (3 / 4 : ℝ) * δ ≤ (3 / 8 : ℝ) * ε := by linarith
      exact mul_le_mul_of_nonneg_right this hN_pos.le
    linarith
  exact hmain.trans hcons

end Erdos819

#print axioms Erdos819.erdos_819.variants.erdos_freud_lower
