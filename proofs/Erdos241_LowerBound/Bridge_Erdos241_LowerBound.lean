import Papers.arxiv_2104_12711.BoseChowla
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos241.erdos_241.variants.lower_bound`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/241.lean`):
  - `Erdos241.f`
  - `Erdos241.erdos_241.variants.lower_bound` (`@[category research solved, AMS 5]`, unlinked `sorry`, 0 open PRs)

Source certified theorem (`google-deepmind/formal-papers-2021`, `arxiv/2104.12711`,
Melvyn B. Nathanson, *The Bose-Chowla argument for Sidon sets*, `Papers/arxiv_2104_12711/BoseChowla.lean`):
  - `Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow`

Proof architecture:
1. Show `Papers.arxiv_2104_12711.maxSidonCard r N ≤ f N r` for `1 ≤ r` by transporting any
   integer `B_r[1]`-set `A ⊆ {1, ..., N}` to `B = A.image Int.toNat ⊆ Icc 1 N` and lifting
   equal-sum `r`-multisets back to `Sym ℤ r`.
2. Specialize `one_le_liminf_maxSidonCard_div_rpow` to `r = 3`, giving
   `(1 : EReal) ≤ liminf (maxSidonCard 3 N / N^(1/3))`.
3. Define `ε N := min 0 ((f N 3 : ℝ) / (N : ℝ)^(1/3) - 1)`, which immediately satisfies
   `(1 + ε N) * N^(1/3) ≤ f N 3` for all `N ≥ 1` and `ε N → 0` (hence `ε =o[atTop] 1`)
   from `1 ≤ liminf`.
-/

namespace LeanHarvest.Erdos241LowerBoundBridge

open Filter Finset
open scoped Asymptotics Classical

/-- Verbatim target definition from `FormalConjectures/ErdosProblems/241.lean`. -/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  let candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

private lemma maxSidonCard_le_f (N r : ℕ) (hr : 1 ≤ r) :
    Papers.arxiv_2104_12711.maxSidonCard r N ≤ f N r := by
  rw [Papers.arxiv_2104_12711.maxSidonCard_def]
  have hne : {k : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ N) ∧
      Set.IsAddSidonOfOrder (A : Set ℤ) r 1 ∧ A.card = k}.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro p F hF
    have hF_empty : F = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs
      have hcard : (s : Multiset ℤ).card = r := s.2
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (s : Multiset ℤ).card)
      exact absurd ((hF s hs).1 a ha) (by simp)
    simp [hF_empty]
  apply csSup_le hne
  rintro k ⟨A, hA_mem, hA_sidon, rfl⟩
  let B : Finset ℕ := A.image Int.toNat
  have hB_card : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha0 : 0 ≤ a := by linarith [(hA_mem a ha).1]
    have hb0 : 0 ≤ b := by linarith [(hA_mem b hb).1]
    have h1 : ((a.toNat : ℕ) : ℤ) = ((b.toNat : ℕ) : ℤ) := by exact_mod_cast hab
    rwa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at h1
  have hB_sub : B ⊆ Icc 1 N := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h1, h2⟩ := hA_mem a ha
    rw [Finset.mem_Icc]
    omega
  have hB_sidon : ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ B) → (∀ x ∈ m₂, x ∈ B) →
      m₁.sum = m₂.sum → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ hsub₁ hsub₂ hsum
    let s₁ : Sym ℤ r := ⟨m₁.map (Nat.cast : ℕ → ℤ), by simp [hm₁]⟩
    let s₂ : Sym ℤ r := ⟨m₂.map (Nat.cast : ℕ → ℤ), by simp [hm₂]⟩
    have hs_in : ∀ m : Multiset ℕ, (∀ x ∈ m, x ∈ B) →
        ∀ z ∈ m.map (Nat.cast : ℕ → ℤ), z ∈ (A : Set ℤ) := by
      intro m hm z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hm x hx)
      have ha0 : 0 ≤ a := by linarith [(hA_mem a ha).1]
      rwa [Int.toNat_of_nonneg ha0]
    have hsum_z : (s₁ : Multiset ℤ).sum = (s₂ : Multiset ℤ).sum := by
      dsimp only [s₁, s₂]
      change (m₁.map (Int.ofNat)).sum = (m₂.map (Int.ofNat)).sum
      have h1 : (m₁.map (Nat.cast : ℕ → ℤ)).sum = (m₁.sum : ℤ) := by simp
      have h2 : (m₂.map (Nat.cast : ℕ → ℤ)).sum = (m₂.sum : ℤ) := by simp
      exact h1.trans ((congrArg (Nat.cast : ℕ → ℤ) hsum).trans h2.symm)
    have hs_eq : s₁ = s₂ := by
      by_contra hne_s
      have hle := hA_sidon (s₁ : Multiset ℤ).sum ({s₁, s₂} : Finset (Sym ℤ r)) (by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact ⟨fun z hz => hs_in m₁ hsub₁ z hz, rfl⟩
        · exact ⟨fun z hz => hs_in m₂ hsub₂ z hz, hsum_z.symm⟩)
      rw [Finset.card_pair hne_s] at hle
      omega
    have hmap_eq : m₁.map (Nat.cast : ℕ → ℤ) = m₂.map (Nat.cast : ℕ → ℤ) :=
      congrArg Subtype.val hs_eq
    exact Multiset.map_injective Nat.cast_injective hmap_eq
  rw [← hB_card]
  unfold f
  apply Finset.le_sup (f := card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hB_sub, hB_sidon⟩

/-- Certified closure of `Erdos241.erdos_241.variants.lower_bound` (Bose–Chowla 1962):
`(1 + o(1)) N^{1/3} ≤ f(N, 3)`. -/
theorem erdos_241_lower_bound :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) := by
  let ε : ℕ → ℝ := fun N => min 0 ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - 1)
  refine ⟨ε, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlim := Papers.arxiv_2104_12711.one_le_liminf_maxSidonCard_div_rpow (h := 3) (by omega)
    have hlt : ((1 - δ / 2 : ℝ) : EReal) <
        Filter.liminf
          (fun n : ℕ ↦
            (((Papers.arxiv_2104_12711.maxSidonCard 3 n : ℝ) /
              (n : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : EReal))
          atTop := by
      have h1 : ((1 - δ / 2 : ℝ) : EReal) < (1 : EReal) := by
        exact_mod_cast (by linarith : 1 - δ / 2 < (1 : ℝ))
      exact h1.trans_le hlim
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hgt, hN1⟩ := hN₀ N hN
    have hgt_r : 1 - δ / 2 <
        (Papers.arxiv_2104_12711.maxSidonCard 3 N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) :=
      EReal.coe_lt_coe_iff.mp hgt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdiv_le :
        (Papers.arxiv_2104_12711.maxSidonCard 3 N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤
          (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) :=
      div_le_div_of_nonneg_right (by exact_mod_cast maxSidonCard_le_f N 3 (by omega))
        (Real.rpow_nonneg hN_pos.le _)
    have hε_le0 : ε N ≤ 0 := min_le_left _ _
    have hε_ge : -(δ / 2) ≤ ε N := by
      dsimp only [ε]
      exact le_min (by linarith) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hε_le0]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hε_le : ε N ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - 1 := min_le_right _ _
    have h1 : 1 + ε N ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    exact (le_div_iff₀ hrpow_pos).mp h1

#print axioms erdos_241_lower_bound

end LeanHarvest.Erdos241LowerBoundBridge
