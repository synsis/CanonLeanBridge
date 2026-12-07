import Mathlib.Data.Set.Card
import OAI.Combinatorics.Sunflower.FixedBase

/-!
# Certified Cross-Repo Bridge: Erdős–Rado Sunflower Conjecture (`Erdos20.erdos_20`)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/20.lean`):
  - `Erdos20.erdos_20` (`@[category research open, question, AMS 5]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/Sunflower/FixedBase.lean`):
  - `OAI.Combinatorics.Sunflower.erdosRadoSunflower`
-/

namespace LeanHarvest.Erdos20SunflowerBridge

open scoped Classical

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SetFamily/Sunflower.lean`. -/
def IsSunflowerWithKernel {α : Type*} (F : Set (Set α)) (S : Set α) : Prop :=
  F.Pairwise (fun A B => A ∩ B = S)

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SetFamily/Sunflower.lean`. -/
def IsSunflower {α : Type*} (F : Set (Set α)) : Prop :=
  ∃ S, IsSunflowerWithKernel F S

/-- Verbatim from `FormalConjectures/ErdosProblems/20.lean`. -/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

lemma f_le_of_forall {n k m : ℕ}
    (hm : ∀ {α : Type}, ∀ (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) :
    f n k ≤ m :=
  Nat.sInf_le hm

lemma f_k_zero (n : ℕ) : f n 0 ≤ 0 := by
  apply f_le_of_forall
  intro α F _
  exact ⟨∅, Set.empty_subset F, by simp, ∅, by simp [IsSunflowerWithKernel]⟩

lemma f_k_one (n : ℕ) : f n 1 ≤ 1 := by
  apply f_le_of_forall
  intro α F ⟨_, hcard⟩
  have hne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨A, hA⟩ := hne
  exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton A,
    A, by simp [IsSunflowerWithKernel]⟩

lemma f_k_two (n : ℕ) : f n 2 ≤ 2 := by
  apply f_le_of_forall
  intro α F ⟨_, hcard⟩
  obtain ⟨A, hA⟩ := Set.nonempty_of_ncard_ne_zero (s := F) (by omega)
  have hdiff_card : (F \ {A}).ncard = F.ncard - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hA]
  obtain ⟨B, hB⟩ := Set.nonempty_of_ncard_ne_zero (s := F \ {A}) (by omega)
  obtain ⟨hBF, hBA⟩ := Set.mem_sdiff_singleton.mp hB
  have hAB : A ≠ B := fun h => hBA h.symm
  refine ⟨{A, B}, ?_, Set.ncard_pair hAB, A ∩ B, ?_⟩
  · intro X hX
    rcases hX with rfl | rfl
    · exact hA
    · exact hBF
  · intro X hX Y hY hXY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hXY rfl).elim
    · rfl
    · exact Set.inter_comm _ _
    · exact (hXY rfl).elim

lemma f_le_of_erdosRado {n k C : ℕ} (hn : 0 < n) (hC : 1 ≤ C)
    (hER : ∀ (m : ℕ) (α : Type) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = m) → C ^ m < F.card →
      ∃ G ⊆ F, G.card = k ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) :
    f n k ≤ C ^ n + 1 := by
  apply f_le_of_forall
  intro α F ⟨hunif, hcard⟩
  classical
  have hF_pos : 0 < F.ncard := by
    have : 1 ≤ C ^ n := Nat.one_le_pow n C hC
    omega
  have hF_fin : F.Finite := Set.finite_of_ncard_pos hF_pos
  have hA_fin : ∀ A ∈ F, A.Finite := fun A hA =>
    Set.finite_of_ncard_pos (by rw [hunif A hA]; exact hn)
  -- Convert `F` to `Finset (Finset α)` via `Set.Finite.toFinset`.
  let toFin (A : Set α) : Finset α :=
    if h : A.Finite then h.toFinset else ∅
  have htoFin_coe : ∀ A ∈ F, ((toFin A : Finset α) : Set α) = A := by
    intro A hA
    dsimp [toFin]
    rw [dite_eq_left (hA_fin A hA), Set.Finite.coe_toFinset]
  let F' : Finset (Finset α) := hF_fin.toFinset.image toFin
  have htoFin_inj : Set.InjOn toFin (hF_fin.toFinset : Set (Set α)) := by
    intro A hA B hB hEq
    have hAF : A ∈ F := hF_fin.mem_toFinset.mp hA
    have hBF : B ∈ F := hF_fin.mem_toFinset.mp hB
    rw [← htoFin_coe A hAF, ← htoFin_coe B hBF, hEq]
  have hF'_card : F'.card = F.ncard := by
    rw [Finset.card_image_of_injOn htoFin_inj, Set.ncard_eq_toFinset_card F hF_fin]
  have hF'_unif : ∀ A' ∈ F', A'.card = n := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    have hAF : A ∈ F := hF_fin.mem_toFinset.mp hA
    have hcoe := htoFin_coe A hAF
    have hnc : (toFin A).card = ((toFin A : Finset α) : Set α).ncard :=
      (Set.ncard_coe_finset (toFin A)).symm
    rw [hnc, hcoe]
    exact hunif A hAF
  have hF'_gt : C ^ n < F'.card := by
    rw [hF'_card]
    omega
  obtain ⟨G, hGF', hGcard, K, hK⟩ := hER n α F' hF'_unif hF'_gt
  let S : Set (Set α) := (fun B : Finset α => (B : Set α)) '' (G : Set (Finset α))
  refine ⟨S, ?_, ?_, (K : Set α), ?_⟩
  · intro X hX
    obtain ⟨B, hBG, rfl⟩ := hX
    have hBF' : B ∈ F' := hGF' hBG
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hBF'
    have hAF : A ∈ F := hF_fin.mem_toFinset.mp hA
    dsimp
    rwa [htoFin_coe A hAF]
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hGcard]
  · intro X hX Y hY hXY
    obtain ⟨A, hAG, rfl⟩ := hX
    obtain ⟨B, hBG, rfl⟩ := hY
    have hAB : A ≠ B := fun h => hXY (by rw [h])
    rw [← Finset.coe_inter, hK A hAG B hBG hAB]

/-- Certified proof of `Erdos20.erdos_20` (the Erdős–Rado sunflower conjecture). -/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  classical
  let c : ℕ → ℕ := fun k =>
    if h : 3 ≤ k then
      (OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0} k h).choose + 2
    else
      3
  refine ⟨c, ?_⟩
  intro n k hn
  by_cases hk : 3 ≤ k
  · have hspec := (OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0} k hk).choose_spec
    set C := (OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0} k hk).choose
    have hC : 1 ≤ C := hspec.1
    have hf : f n k ≤ C ^ n + 1 := f_le_of_erdosRado hn hC hspec.2
    have hck : c k = C + 2 := dite_eq_left hk
    rw [hck]
    have hpow : ∀ m : ℕ, C ^ (m + 1) + 1 < (C + 2) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : 1 ≤ C ^ (m + 1) := Nat.one_le_pow (m + 1) C hC
        have h2 : C ^ (m + 1) + 2 ≤ (C + 2) ^ (m + 1) := by omega
        calc
          C ^ (m + 2) + 1 = C ^ (m + 1) * C + 1 := by rw [pow_succ]
          _ < (C ^ (m + 1) + 2) * (C + 2) := by nlinarith
          _ ≤ (C + 2) ^ (m + 1) * (C + 2) := Nat.mul_le_mul_right _ h2
          _ = (C + 2) ^ (m + 2) := by ring
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lt_of_le_of_lt hf (hpow m)
  · have hck : c k = 3 := dite_eq_right hk
    rw [hck]
    have h3 : 2 < 3 ^ n := by
      have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact lt_of_le_of_lt (f_k_zero n) (by omega)
    · exact lt_of_le_of_lt (f_k_one n) (by omega)
    · exact lt_of_le_of_lt (f_k_two n) h3

end LeanHarvest.Erdos20SunflowerBridge

#print axioms LeanHarvest.Erdos20SunflowerBridge.erdos_20
