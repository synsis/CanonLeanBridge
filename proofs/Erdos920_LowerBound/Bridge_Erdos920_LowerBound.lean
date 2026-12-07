import OAI.Combinatorics.SharpRamsey.Main
import OAI.Combinatorics.RamseyFive.Main

/-!
# Certified Cross-Repo Bridge: Closure of `Erdos920.erdos_920.variants.lower_bound_k_ge_5`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/920.lean` &
`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`):
  - `≫` notation (`Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)`)
  - `Erdos920.f`
  - `Erdos920.erdos_920.variants.lower_bound_k_ge_5` (`@[category research solved, AMS 5]`, unlinked `sorry`, 0 open PRs)

Source certified theorems (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`):
  - `OAI.SharpRamseyFive.main` (`lean/OAI/Combinatorics/RamseyFive/Main.lean`) — covers `k = 5`
  - `OAI.SharpLogRamsey.main` (`lean/OAI/Combinatorics/SharpRamsey/Main.lean`) — covers `k ≥ 6`

Proof architecture:
1. Unify `OAI.SharpRamseyFive.main` (`k = 5`) and `OAI.SharpLogRamsey.main k` (`k ≥ 6`) at
   `ε = 1` to show that for every `k ≥ 5` there exists `t₀` such that for all `t ≥ t₀` and
   every `n` with `(n : ℝ) < (t : ℝ) ^ (k - 1) / (Real.log t) ^ (k - 1)`, there exists a
   `K_k`-free graph `G : SimpleGraph (Fin n)` with `G.indepNum < t`.
2. By color-class pigeonhole (`n ≤ G.chromaticNumber.toNat * G.indepNum`) and `le_csSup`,
   `(n : ℝ) / (t : ℝ) ≤ (f k n : ℝ)`.
3. Choosing `t := ⌈(n : ℝ) ^ (1 / ((k : ℝ) - 1)) * (Real.log n) ^ 2⌉₊` for large `n` satisfies
   `t₀ ≤ t ≤ n` and `(t : ℝ) ^ (k - 1) / (Real.log t) ^ (k - 1) ≥ n * (Real.log n) ^ (k - 1) > n`,
   yielding `f k n ≥ (1 / 2) * n ^ (1 - 1 / (k - 1)) / (log n) ^ 2`, which proves
   `erdos_920.variants.lower_bound_k_ge_5` with `c = 2`.
-/

namespace LeanHarvest.Erdos920LowerBoundBridge

open Real Filter
open scoped Classical

/-- Verbatim notation from `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`. -/
notation f " ≫ " g => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- Verbatim target definition from `FormalConjectures/ErdosProblems/920.lean`. -/
noncomputable def f (k n : ℕ) : ℕ :=
  sSup {(G.chromaticNumber) | (G : SimpleGraph (Fin n)) (_ : G.CliqueFree k)}

/-! ### Part 1: Elementary Graph Helpers -/

private lemma colorable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (Fintype.card V) :=
  ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V)
    (fun h heq => G.ne_of_adj h ((Fintype.equivFin V).injective heq))⟩

private lemma chromaticNumber_ne_top {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_card G))

private lemma colorable_chromaticNumber_toNat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable G.chromaticNumber.toNat := by
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  rw [ENat.natCast_toNat (chromaticNumber_ne_top G)]

private lemma card_le_mul_indepNum_of_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hcol : G.Colorable q) :
    Fintype.card V ≤ q * G.indepNum := by
  obtain ⟨col⟩ := hcol
  have hcover : (Finset.univ : Finset V) ⊆
      (Finset.univ : Finset (Fin q)).biUnion (fun c => Finset.univ.filter fun v => col v = c) := by
    intro v _
    exact Finset.mem_biUnion.mpr
      ⟨col v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ ((Finset.univ : Finset (Fin q)).biUnion
          (fun c => Finset.univ.filter fun v => col v = c)).card := Finset.card_le_card hcover
    _ ≤ ∑ c : Fin q, (Finset.univ.filter fun v => col v = c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin q, G.indepNum := by
        apply Finset.sum_le_sum
        intro c _
        have hind : G.IsIndepSet ((Finset.univ.filter fun v => col v = c : Finset V) : Set V) := by
          intro x hx y hy _ hadj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact col.valid hadj (hx.trans hy.symm)
        exact hind.card_le_indepNum
    _ = q * G.indepNum := by simp

private lemma chromaticNumber_toNat_le_f {k n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k) :
    G.chromaticNumber.toNat ≤ f k n := by
  unfold f
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro m ⟨H, _hH, hm⟩
    have hle : H.chromaticNumber ≤ (n : ℕ∞) := by
      simpa using SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_card H)
    rw [hm] at hle
    exact_mod_cast hle
  · refine ⟨G, hG, ?_⟩
    exact (ENat.natCast_toNat (chromaticNumber_ne_top G)).symm

private lemma indepNum_lt_of_no_isNIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (hno : ∀ B : Finset V, ¬ G.IsNIndepSet t B) : G.indepNum < t := by
  by_contra hge
  push Not at hge
  obtain ⟨B, hB⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (s := B) (n := t) (by rw [hB.card_eq]; exact hge)
  apply hno B'
  refine ⟨?_, hB'card⟩
  intro x hx y hy hxy
  exact hB.1 (hB'sub hx) (hB'sub hy) hxy

private lemma isNClique_compl_iff_isNIndepSet {V : Type*} (G : SimpleGraph V) (t : ℕ) (B : Finset V) :
    Gᶜ.IsNClique t B ↔ G.IsNIndepSet t B := by
  constructor <;> intro h <;> refine ⟨?_, h.card_eq⟩ <;> intro x hx y hy hxy
  · exact (h.1 hx hy hxy).2
  · exact ⟨hxy, h.1 hx hy hxy⟩

/-! ### Part 2: Unified Ramsey Lower Bound for All `k ≥ 5` -/

private lemma exists_cliqueFree_indepNum_lt_of_ramsey (k : ℕ) (hk : 5 ≤ k) :
    ∃ t₀ : ℕ, 2 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ n : ℕ,
      (n : ℝ) < (t : ℝ) ^ (k - 1) / (Real.log (t : ℝ)) ^ (k - 1) →
      ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ G.indepNum < t := by
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨_C, _hC, hbounds⟩ := OAI.SharpRamseyFive.main.1
    obtain ⟨t₀, ht₀⟩ := hbounds 1 (by norm_num)
    refine ⟨max t₀ 2, le_max_right _ _, fun t ht n hn => ?_⟩
    have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht
    have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hlo := (ht₀ t ht_t₀).1
    have hrpow : Real.rpow (Real.log (t : ℝ)) (3 + 1 : ℝ) = (Real.log (t : ℝ)) ^ (4 : ℕ) := by
      norm_num
    rw [hrpow] at hlo
    have hlt_nat : n < OAI.SharpRamseyFive.ramsey 5 t := by
      exact_mod_cast hn.trans_le hlo
    have hnot_prop : ¬ OAI.SharpRamseyFive.RamseyProperty 5 t n :=
      fun hmem => (Nat.sInf_le hmem).not_gt hlt_nat
    unfold OAI.SharpRamseyFive.RamseyProperty at hnot_prop
    push Not at hnot_prop
    obtain ⟨G, hcl, hind⟩ := hnot_prop
    exact ⟨G, fun A hA => hcl A hA, indepNum_lt_of_no_isNIndepSet G hind⟩
  · have hk6 : 6 ≤ k := by omega
    obtain ⟨_C, _hC, hbounds⟩ := (OAI.SharpLogRamsey.main k hk6).1
    obtain ⟨t₀, ht₀⟩ := hbounds 1 (by norm_num)
    refine ⟨max t₀ 2, le_max_right _ _, fun t ht n hn => ?_⟩
    have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht
    have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
    have hlo := (ht₀ t ht_t₀).1
    have hexp : (((k - 2 : ℕ) : ℝ) + 1) = ((k - 1 : ℕ) : ℝ) := by
      have : (k - 2) + 1 = k - 1 := by omega
      exact_mod_cast this
    rw [hexp] at hlo
    change (t : ℝ) ^ (k - 1) / (Real.log (t : ℝ)) ^ ((k - 1 : ℕ) : ℝ) ≤ _ at hlo
    rw [Real.rpow_natCast] at hlo
    have hlt_nat : n < OAI.SharpLogRamsey.ramsey k t := by
      exact_mod_cast hn.trans_le hlo
    have hnot_prop : ¬ OAI.SharpLogRamsey.RamseyProperty k t n :=
      fun hmem => (Nat.sInf_le hmem).not_gt hlt_nat
    unfold OAI.SharpLogRamsey.RamseyProperty at hnot_prop
    push Not at hnot_prop
    obtain ⟨G, hcl, hind⟩ := hnot_prop
    refine ⟨G, fun A hA => hcl A hA, indepNum_lt_of_no_isNIndepSet G (fun B hB => ?_)⟩
    exact hind B ((isNClique_compl_iff_isNIndepSet G t B).mpr hB)

/-! ### Part 3: Final Closure of `Erdos920.erdos_920.variants.lower_bound_k_ge_5` -/

/-- Certified closure of `Erdos920.erdos_920.variants.lower_bound_k_ge_5`:
for every `k ≥ 5`, there exists `c > 0` (explicitly `c = 2`) such that
`f k n ≫ n^(1 - 1/(k - 1)) / (log n)^c`. -/
theorem erdos_920_lower_bound_k_ge_5 (k : ℕ) (hk : k ≥ 5) :
    ∃ c > 0, (fun n ↦ f k n) ≫ (fun (n : ℕ) ↦
    (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) / (Real.log n) ^ c) := by
  refine ⟨2, by norm_num, ?_⟩
  obtain ⟨t₀, ht₀2, hramsey⟩ := exists_cliqueFree_indepNum_lt_of_ramsey k hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp_pos : (0 : ℝ) < 1 / ((k : ℝ) - 1) := by positivity
  have h1m_pos : (0 : ℝ) < 1 - 1 / ((k : ℝ) - 1) := by
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [sub_pos, div_lt_one hkm1_pos]
    linarith
  -- Show t(n) = ⌈n^(1/(k-1)) * (log n)^2⌉₊ satisfies t₀ ≤ t(n) ≤ n eventually
  have hbase_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) - 1))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hev_base_ge : ∀ᶠ n : ℕ in atTop, max (t₀ : ℝ) 1 ≤ (n : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
    hbase_top.eventually (eventually_ge_atTop _)
  have hlog_littleo : (fun x : ℝ => (Real.log x) ^ (2 : ℝ)) =o[atTop]
      (fun x : ℝ => x ^ (1 - 1 / ((k : ℝ) - 1))) :=
    isLittleO_log_rpow_rpow_atTop 2 h1m_pos
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) := by
    have h1 := ((Asymptotics.isLittleO_iff.mp hlog_littleo) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 3] with n hn hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn
    exact hn
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [hev_base_ge, hev_ratio, eventually_ge_atTop 3] with n hbase hratio hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set A : ℝ := (n : ℝ) ^ (1 / ((k : ℝ) - 1)) * (Real.log (n : ℝ)) ^ 2
  have hA_ge1 : (1 : ℝ) ≤ A := by
    dsimp only [A]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / ((k : ℝ) - 1)) := (le_max_right _ _).trans hbase
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hA_ge_t0 : (t₀ : ℝ) ≤ A := by
    dsimp only [A]
    have h1 : (t₀ : ℝ) ≤ (n : ℝ) ^ (1 / ((k : ℝ) - 1)) := (le_max_left _ _).trans hbase
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have ht0_nonneg : (0 : ℝ) ≤ (t₀ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hA_le_half : A ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    dsimp only [A]
    calc (n : ℝ) ^ (1 / ((k : ℝ) - 1)) * (Real.log (n : ℝ)) ^ 2
        ≤ (n : ℝ) ^ (1 / ((k : ℝ) - 1)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hn_pos.le _)
      _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / ((k : ℝ) - 1)) * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1))) := by ring
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / ((k : ℝ) - 1) + (1 - 1 / ((k : ℝ) - 1))) := by
          rw [← Real.rpow_add hn_pos]
      _ = (1 / 2 : ℝ) * (n : ℝ) := by
          rw [show 1 / ((k : ℝ) - 1) + (1 - 1 / ((k : ℝ) - 1)) = 1 by ring, Real.rpow_one]
  set t : ℕ := ⌈A⌉₊
  have ht_ge_A : A ≤ (t : ℝ) := Nat.le_ceil A
  have ht_le_2A : (t : ℝ) ≤ 2 * A := by
    have hlt : (t : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have ht_ge_t0 : t₀ ≤ t := by
    have : (t₀ : ℝ) ≤ (t : ℝ) := hA_ge_t0.trans ht_ge_A
    exact_mod_cast this
  have ht_le_n : (t : ℝ) ≤ (n : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hlogt_pos : 0 < Real.log (t : ℝ) := by
    have ht2 : 2 ≤ t := ht₀2.trans ht_ge_t0
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlogt_le : Real.log (t : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ht_pos ht_le_n
  -- Verify n < t^(k-1) / (log t)^(k-1)
  have hA_pow : (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * (k - 1)) = A ^ (k - 1) := by
    dsimp only [A]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / ((k : ℝ) - 1))), ← Real.rpow_mul hn_pos.le]
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hkm1_cast, one_div_mul_cancel hkm1_pos.ne', Real.rpow_one, ← pow_mul]
  have hn_lt_ratio : (n : ℝ) < (t : ℝ) ^ (k - 1) / (Real.log (t : ℝ)) ^ (k - 1) := by
    rw [lt_div_iff₀ (pow_pos hlogt_pos _)]
    have hpow_log_gt : (1 : ℝ) < (Real.log (n : ℝ)) ^ (k - 1) :=
      one_lt_pow₀ hlog_gt1 (by omega : k - 1 ≠ 0)
    have hpow_le : (Real.log (t : ℝ)) ^ (k - 1) ≤ (Real.log (n : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ hlogt_pos.le hlogt_le _
    have h1 : (n : ℝ) * (Real.log (t : ℝ)) ^ (k - 1) <
        (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * (k - 1)) := by
      have hsq : (Real.log (n : ℝ)) ^ (k - 1) < (Real.log (n : ℝ)) ^ (2 * (k - 1)) := by
        rw [two_mul, pow_add]
        exact lt_mul_of_one_lt_right (pow_pos hlog_pos _) hpow_log_gt
      exact mul_lt_mul_of_pos_left (hpow_le.trans_lt hsq) hn_pos
    exact h1.trans_le (by rw [hA_pow]; exact pow_le_pow_left₀ (by linarith) ht_ge_A _)
  obtain ⟨G, hG_cf, hG_indep⟩ := hramsey t ht_ge_t0 n hn_lt_ratio
  have hpig : n ≤ G.chromaticNumber.toNat * t := by
    have h1 := card_le_mul_indepNum_of_colorable G (colorable_chromaticNumber_toNat G)
    rw [Fintype.card_fin] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hG_indep.le)
  have hf_ge_div : (n : ℝ) / (t : ℝ) ≤ (f k n : ℝ) := by
    rw [div_le_iff₀ ht_pos]
    have h1 : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (t : ℝ) := by exact_mod_cast hpig
    have h2 : (G.chromaticNumber.toNat : ℝ) ≤ (f k n : ℝ) := by
      exact_mod_cast chromaticNumber_toNat_le_f G hG_cf
    exact h1.trans (mul_le_mul_of_nonneg_right h2 ht_pos.le)
  have hlhs_nonneg : 0 ≤ (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) / (Real.log (n : ℝ)) ^ 2 :=
    div_nonneg (Real.rpow_nonneg hn_pos.le _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hgoal_eq : (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) / (Real.log (n : ℝ)) ^ 2 = (n : ℝ) / A := by
    dsimp only [A]
    rw [div_mul_eq_div_div, div_eq_div_iff (pow_ne_zero 2 hlog_pos.ne') (pow_ne_zero 2 hlog_pos.ne')]
    have hsplit : (n : ℝ) / (n : ℝ) ^ (1 / ((k : ℝ) - 1)) = (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
    rw [hsplit]
  rw [hgoal_eq]
  calc (n : ℝ) / A = 2 * ((n : ℝ) / (2 * A)) := by field_simp [show A ≠ 0 by linarith]
    _ ≤ 2 * ((n : ℝ) / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hn_pos.le ht_pos ht_le_2A) (by norm_num)
    _ ≤ 2 * (f k n : ℝ) := mul_le_mul_of_nonneg_left hf_ge_div (by norm_num)

#print axioms erdos_920_lower_bound_k_ge_5

end LeanHarvest.Erdos920LowerBoundBridge
