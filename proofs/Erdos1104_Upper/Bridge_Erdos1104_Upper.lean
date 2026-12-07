/-
Verified Lean 4 bridge for FormalConjectures/ErdosProblems/1104.lean
(`Erdos1104.erdos_1104.variants.upper`, Davies–Illingworth 2022).

Upstream formalization:
  google-deepmind/formal-papers-2021 :: arxiv/2111.06214
  (Anders Martinsson, "A simplified proof of the Johansson-Molloy Theorem using
  the Rosenfeld counting method", arXiv:2111.06214)

Bridge proof:
  Combines `Papers.arxiv_2111_06214.johansson_molloy_colorable`
  (`χ(G) ≤ ⌈(1 + δ) Δ / log Δ⌉` for triangle-free graphs with `Δ(G) ≤ Δ`)
  with strong induction peeling high-degree neighborhoods (which are independent
  sets in a triangle-free graph) and the Mean Value Theorem on
  `f(x) = (2 + 4 δ) √x / √(log x)`.
-/

import Papers.arxiv_2111_06214.JohanssonMolloy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Erdos1104

open Filter SimpleGraph
open scoped Real

/-- Maximum chromatic number of a triangle-free graph on `n` vertices. -/
noncomputable def triangleFreeMaxChromatic (n : ℕ) : ℕ :=
  sSup {χ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ}

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

private lemma colorable_of_indep_peel {n k' : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n))
    (hindep : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w)
    (e : Fin (Finset.univ \ S).card ≃ {x : Fin n // x ∈ Finset.univ \ S})
    (hc : (G.comap (fun i => (e i).1)).Colorable k') :
    G.Colorable (k' + 1) := by
  classical
  obtain ⟨c⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk
    (fun u => if hu : u ∈ Finset.univ \ S then (c (e.symm ⟨u, hu⟩)).castSucc else Fin.last k')
    ?_⟩
  intro u w huv
  by_cases hu : u ∈ Finset.univ \ S <;> by_cases hw : w ∈ Finset.univ \ S
  · simp only [hu, hw, ↓reduceDIte]
    have hadj : (G.comap (fun i => (e i).1)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨w, hw⟩) := by
      change G.Adj (e (e.symm ⟨u, hu⟩)).1 (e (e.symm ⟨w, hw⟩)).1
      simpa using huv
    intro heq
    exact c.valid hadj (Fin.castSucc_injective k' heq)
  · simp only [hu, hw, ↓reduceDIte]
    exact Fin.castSucc_ne_last _
  · simp only [hu, hw, ↓reduceDIte]
    exact (Fin.castSucc_ne_last _).symm
  · have huS : u ∈ S := by simpa using hu
    have hwS : w ∈ S := by simpa using hw
    exact absurd huv (hindep u huS w hwS)

private lemma cliqueFree_comap {α β : Type*} {G : SimpleGraph β} {f : α → β}
    (hf : Function.Injective f) (hcf : G.CliqueFree 3) :
    (G.comap f).CliqueFree 3 := by
  intro t ht
  have hcl : G.IsNClique 3 (t.map ⟨f, hf⟩) := by
    refine ⟨?_, by simp [ht.card_eq]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (by rw [h])
    exact ht.1 ha hb hab
  exact hcf _ hcl

private lemma hasDerivAt_sqrt_div_sqrt_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => Real.sqrt t / Real.sqrt (Real.log t))
      ((1 - 1 / Real.log x) / (2 * Real.sqrt x * Real.sqrt (Real.log x))) x := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
    intro y hy
    have hr : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have heq : (fun t : ℝ => t ^ (1 / 2 : ℝ)) = Real.sqrt := by
      ext t; exact (Real.sqrt_eq_rpow t).symm
    rw [heq] at hr
    convert hr using 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
    ring
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := hsqrt_deriv hx_pos
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (Real.log t))
      (1 / (2 * Real.sqrt (Real.log x)) * x⁻¹) x :=
    (hsqrt_deriv hlog_pos).comp x (Real.hasDerivAt_log hx_pos.ne')
  have hdiv := h1.div h2 hsqrt_log_pos.ne'
  convert hdiv using 1
  have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hsq_l : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hlog_pos.le
  have hsx_ne : Real.sqrt x ≠ 0 := hsqrt_x_pos.ne'
  have hsl_ne : Real.sqrt (Real.log x) ≠ 0 := hsqrt_log_pos.ne'
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hl_ne : Real.log x ≠ 0 := hlog_pos.ne'
  field_simp [hsx_ne, hsl_ne, hx_ne, hl_ne]
  nlinarith [hsq_x, hsq_l]

private lemma strong_colorable_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (if n < N₀ then (N₀ : ℝ)
          else (2 + 4 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) + (N₀ : ℝ)) := by
  classical
  set Δ₀ : ℕ := Papers.arxiv_2111_06214.deltaZero δ
  set M₁ : ℝ := Real.exp (max 4 (1 / δ + 2))
  set M₂ : ℝ := ((Δ₀ : ℝ) + 1) ^ 2
  set M₃ : ℝ := 4 * (1 / δ) ^ 4
  set N₀ : ℕ := max 10 (max ⌈M₁⌉₊ (max ⌈M₂⌉₊ ⌈M₃⌉₊))
  have hN₀_10 : (10 : ℝ) ≤ (N₀ : ℝ) := by
    exact_mod_cast (le_max_left 10 _)
  have hN₀_M1 : M₁ ≤ (N₀ : ℝ) := by
    have h1 : ⌈M₁⌉₊ ≤ N₀ := le_trans (le_max_left _ _) (le_max_right 10 _)
    exact le_trans (Nat.le_ceil M₁) (by exact_mod_cast h1)
  have hN₀_M2 : M₂ ≤ (N₀ : ℝ) := by
    have h1 : ⌈M₂⌉₊ ≤ N₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 10 _))
    exact le_trans (Nat.le_ceil M₂) (by exact_mod_cast h1)
  have hN₀_M3 : M₃ ≤ (N₀ : ℝ) := by
    have h1 : ⌈M₃⌉₊ ≤ N₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 10 _))
    exact le_trans (Nat.le_ceil M₃) (by exact_mod_cast h1)
  refine ⟨N₀, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hcf
    by_cases hn_lt : n < N₀
    · refine ⟨n, ?_, ?_⟩
      · refine ⟨SimpleGraph.Coloring.mk id ?_⟩
        intro u w huv
        exact huv.ne
      · simp only [hn_lt, ↓reduceIte]
        exact_mod_cast hn_lt.le
    · simp only [hn_lt, ↓reduceIte]
      have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_of_not_lt hn_lt
      have hn_10 : (10 : ℝ) ≤ (n : ℝ) := le_trans hN₀_10 hn_ge
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog_ge_max : max 4 (1 / δ + 2) ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp (max 4 (1 / δ + 2))]
        exact Real.log_le_log (Real.exp_pos _) (le_trans hN₀_M1 hn_ge)
      have hlog_ge_4 : 4 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_ge_max
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hsqrt_log_ge_2 : 2 ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsqrt_n_ge_1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hratio_ge : 1 / δ ≤ Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
        have hM3_le : 4 * (1 / δ) ^ 4 ≤ (n : ℝ) := le_trans hN₀_M3 hn_ge
        have hsq1 : 2 * (1 / δ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
          rw [show 2 * (1 / δ) ^ 2 = Real.sqrt (4 * (1 / δ) ^ 4) by
            rw [show 4 * (1 / δ) ^ 4 = (2 * (1 / δ) ^ 2) ^ 2 by ring]
            exact (Real.sqrt_sq (by positivity)).symm]
          exact Real.sqrt_le_sqrt hM3_le
        have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := log_le_two_sqrt hn_pos
        rw [le_div_iff₀ hsqrt_log_pos]
        have hsq2 : ((1 / δ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt hn_pos.le]
          calc
            (1 / δ) ^ 2 * Real.log (n : ℝ)
                ≤ (1 / δ) ^ 2 * (2 * Real.sqrt (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = (2 * (1 / δ) ^ 2) * Real.sqrt (n : ℝ) := by ring
            _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hsq1 hsqrt_n_pos.le
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / δ) hsqrt_log_pos.le]
      have hone_le_δratio : 1 ≤ δ * (Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hratio_ge hδ.le
        have hsimp : δ * (1 / δ) = 1 := by field_simp
        linarith
      set Δ : ℕ := ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
      have hprod_sqrt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
          Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
        Real.sqrt_mul hn_pos.le (Real.log (n : ℝ))
      have hΔ_le : (Δ : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have hΔ_gt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 < (Δ : ℝ) := by
        have hlt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (Δ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith
      have hΔ_ge_sqrtn : Real.sqrt (n : ℝ) ≤ (Δ : ℝ) := by
        have h1 : 2 * Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [hprod_sqrt]
          nlinarith
        linarith
      have hΔ_lo : Δ₀ ≤ Δ := by
        have hM2_le : ((Δ₀ : ℝ) + 1) ^ 2 ≤ (n : ℝ) := le_trans hN₀_M2 hn_ge
        have hΔ0_le_sqrtn : (Δ₀ : ℝ) + 1 ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (Δ₀ : ℝ) + 1)]
          exact Real.sqrt_le_sqrt hM2_le
        have hΔ0_le_prod : (Δ₀ : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          have : (Δ₀ : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
          have : Real.sqrt (n : ℝ) ≤ (Δ : ℝ) := hΔ_ge_sqrtn
          exact le_trans (by linarith) hΔ_le
        exact Nat.le_floor hΔ0_le_prod
      by_cases hdeg : G.maxDegree ≤ Δ
      · -- Case 1: maxDegree ≤ Δ, apply Johansson–Molloy directly
        have hcol := Papers.arxiv_2111_06214.johansson_molloy_colorable hcf hδ hΔ_lo hdeg
        refine ⟨⌈(1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊, hcol, ?_⟩
        have hlog_Δ_ge : Real.log (n : ℝ) / 2 ≤ Real.log (Δ : ℝ) := by
          rw [← Real.log_sqrt hn_pos.le]
          exact Real.log_le_log hsqrt_n_pos hΔ_ge_sqrtn
        have hlog_Δ_pos : 0 < Real.log (Δ : ℝ) := by linarith
        have hfrac_le :
            (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤
              (2 + 2 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
          have h1 : (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤
              (1 + δ) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) /
                (Real.log (n : ℝ) / 2) := by
            have hnum : (1 + δ) * (Δ : ℝ) ≤
                (1 + δ) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              simpa [hprod_sqrt] using hΔ_le
            exact div_le_div₀ (by positivity) hnum (by positivity) hlog_Δ_ge
          have h2 :
              (1 + δ) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) /
                (Real.log (n : ℝ) / 2) =
              (2 + 2 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
            have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
              Real.sq_sqrt hlog_pos.le
            have hsl_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := hsqrt_log_pos.ne'
            have hl_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
            field_simp [hsl_ne, hl_ne]
            nlinarith [hsq]
          linarith
        have hceil_le :
            (⌈(1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ : ℝ) ≤
              (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hN₀_nonneg : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
        have h1_le : 1 ≤ δ * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
          simpa [mul_div_assoc] using hone_le_δratio
        have hδterm_nonneg : 0 ≤ δ * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
          positivity
        have hsum_eq :
            (2 + 2 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) +
              2 * (δ * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) =
            (2 + 4 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by ring
        linarith
      · -- Case 2: some vertex v has degree > Δ; peel independent set N(v) and apply IH
        have hex : ∃ v : Fin n, Δ < G.degree v := by
          have : Nonempty (Fin n) := ⟨⟨0, by
            have : (0 : ℝ) < (n : ℝ) := hn_pos
            exact_mod_cast this⟩⟩
          obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
          exact ⟨v, by omega⟩
        obtain ⟨v, hv⟩ := hex
        set S : Finset (Fin n) := G.neighborFinset v
        have hScard_gt : Δ < S.card := by simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hv
        have hScard_pos : 0 < S.card := Nat.zero_lt_of_lt hScard_gt
        have hScard_ge : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (S.card : ℝ) := by
          have hlt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (Δ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hle : (Δ : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hScard_gt
          linarith
        have hindep : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
          intro u hu w hw huw
          have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
          have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
          have hvu_ne : v ≠ u := hvu.ne
          have hvw_ne : v ≠ w := hvw.ne
          have huw_ne : u ≠ w := huw.ne
          have hcl : G.IsNClique 3 ({v, u, w} : Finset (Fin n)) := by
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact absurd rfl hxy
              · exact hvu
              · exact hvw
              · exact hvu.symm
              · exact absurd rfl hxy
              · exact huw
              · exact hvw.symm
              · exact huw.symm
              · exact absurd rfl hxy
            · rw [Finset.card_insert_of_notMem (by simp [hvu_ne, hvw_ne]),
                  Finset.card_insert_of_notMem (by simp [huw_ne]),
                  Finset.card_singleton]
          exact hcf _ hcl
        set T : Finset (Fin n) := Finset.univ \ S
        set m : ℕ := T.card
        have hm_eq : m + S.card = n := by
          have hcard : (Finset.univ \ S).card = (Finset.univ : Finset (Fin n)).card - S.card :=
            Finset.card_sdiff_of_subset (Finset.subset_univ S)
          have hle : S.card ≤ n := by
            simpa using Finset.card_le_univ S
          have hcard' : m = n - S.card := by simpa [m, T] using hcard
          omega
        have hm_lt : m < n := by omega
        let e : Fin m ≃ {x : Fin n // x ∈ T} :=
          (Fintype.equivFinOfCardEq (by simp [m])).symm
        have he_inj : Function.Injective (fun i => (e i).1) :=
          Subtype.val_injective.comp e.injective
        let H : SimpleGraph (Fin m) := G.comap (fun i => (e i).1)
        have hHcf : H.CliqueFree 3 := cliqueFree_comap he_inj hcf
        obtain ⟨k', hk'col, hk'le⟩ := ih m hm_lt H hHcf
        refine ⟨k' + 1, colorable_of_indep_peel G S hindep e hk'col, ?_⟩
        by_cases hm_lt_N0 : m < N₀
        · simp only [hm_lt_N0, ↓reduceIte] at hk'le
          have h1_le_f :
              1 ≤ (2 + 4 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
            have h1 : 1 ≤ δ * (Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := hone_le_δratio
            have h2 : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by positivity
            have h3 : (2 + 4 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) =
                (2 + 4 * δ) * (Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring
            nlinarith
          push_cast
          linarith
        · simp only [hm_lt_N0, ↓reduceIte] at hk'le
          have hm_ge : (N₀ : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.le_of_not_lt hm_lt_N0
          have hm_lt_n_real : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm_lt
          set g : ℝ → ℝ := fun t => Real.sqrt t / Real.sqrt (Real.log t)
          have hcont : ContinuousOn g (Set.Icc (m : ℝ) (n : ℝ)) := by
            intro t ht
            have ht1 : 1 < t := by linarith [ht.1, hm_ge, hN₀_10]
            exact (hasDerivAt_sqrt_div_sqrt_log ht1).continuousAt.continuousWithinAt
          have hderiv : ∀ t ∈ Set.Ioo (m : ℝ) (n : ℝ),
              HasDerivAt g ((1 - 1 / Real.log t) / (2 * Real.sqrt t * Real.sqrt (Real.log t))) t := by
            intro t ht
            have ht1 : 1 < t := by linarith [ht.1, hm_ge, hN₀_10]
            exact hasDerivAt_sqrt_div_sqrt_log ht1
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
            (fun t => (1 - 1 / Real.log t) / (2 * Real.sqrt t * Real.sqrt (Real.log t)))
            hm_lt_n_real hcont hderiv
          have hc_ge_N0 : (N₀ : ℝ) ≤ c := le_trans hm_ge hc_mem.1.le
          have hc_pos : 0 < c := by linarith [hN₀_10]
          have hc_log_ge : max 4 (1 / δ + 2) ≤ Real.log c := by
            rw [← Real.log_exp (max 4 (1 / δ + 2))]
            exact Real.log_le_log (Real.exp_pos _) (le_trans hN₀_M1 hc_ge_N0)
          have hc_log_δ : 1 / δ + 2 ≤ Real.log c := le_trans (le_max_right _ _) hc_log_ge
          have hc_log_pos : 0 < Real.log c := by
            have : (4 : ℝ) ≤ Real.log c := le_trans (le_max_left _ _) hc_log_ge
            linarith
          have hnum_ge : 1 ≤ (1 + 2 * δ) * (1 - 1 / Real.log c) := by
            have h1 : 1 + 2 * δ ≤ 2 * δ * Real.log c := by
              have hmul := mul_le_mul_of_nonneg_left hc_log_δ (by positivity : (0 : ℝ) ≤ 2 * δ)
              have hsimp : 2 * δ * (1 / δ + 2) = 2 + 4 * δ := by field_simp; ring
              linarith
            have h2 : (1 + 2 * δ) * (1 - 1 / Real.log c) =
                ((1 + 2 * δ) * (Real.log c - 1)) / Real.log c := by
              field_simp [hc_log_pos.ne']
            rw [h2, one_le_div hc_log_pos]
            nlinarith
          have hc_mul_le : c * Real.log c ≤ (n : ℝ) * Real.log (n : ℝ) := by
            have hlog_le : Real.log c ≤ Real.log (n : ℝ) :=
              Real.log_le_log hc_pos hc_mem.2.le
            exact mul_le_mul hc_mem.2.le hlog_le hc_log_pos.le hn_pos.le
          have hden_le : Real.sqrt c * Real.sqrt (Real.log c) ≤ (S.card : ℝ) := by
            rw [← Real.sqrt_mul hc_pos.le]
            exact le_trans (Real.sqrt_le_sqrt hc_mul_le) hScard_ge
          have hden_pos : 0 < Real.sqrt c * Real.sqrt (Real.log c) :=
            mul_pos (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_pos.mpr hc_log_pos)
          have hdiff_eq : (n : ℝ) - (m : ℝ) = (S.card : ℝ) := by
            have : (m : ℝ) + (S.card : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
            linarith
          have hg_diff :
              (2 + 4 * δ) * (g (n : ℝ) - g (m : ℝ)) =
                (1 + 2 * δ) * (1 - 1 / Real.log c) /
                  (Real.sqrt c * Real.sqrt (Real.log c)) * (S.card : ℝ) := by
            have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := by linarith
            have hslope : g (n : ℝ) - g (m : ℝ) =
                (1 - 1 / Real.log c) / (2 * Real.sqrt c * Real.sqrt (Real.log c)) *
                  ((n : ℝ) - (m : ℝ)) := by
              have h := (eq_div_iff hsub_ne).mp hc_eq
              linarith
            rw [hslope, hdiff_eq]
            ring
          have hstep_ge_one : 1 ≤ (2 + 4 * δ) * (g (n : ℝ) - g (m : ℝ)) := by
            rw [hg_diff]
            have h1 : 1 / (Real.sqrt c * Real.sqrt (Real.log c)) ≤
                (1 + 2 * δ) * (1 - 1 / Real.log c) / (Real.sqrt c * Real.sqrt (Real.log c)) :=
              div_le_div_of_nonneg_right hnum_ge hden_pos.le
            have h2 : 1 / (Real.sqrt c * Real.sqrt (Real.log c)) * (S.card : ℝ) ≤
                (1 + 2 * δ) * (1 - 1 / Real.log c) /
                  (Real.sqrt c * Real.sqrt (Real.log c)) * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
            have h3 : 1 ≤ 1 / (Real.sqrt c * Real.sqrt (Real.log c)) * (S.card : ℝ) := by
              rw [one_div, inv_mul_eq_div, one_le_div hden_pos]
              exact hden_le
            linarith
          have hf_diff :
              (2 + 4 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) -
              (2 + 4 * δ) * Real.sqrt (m : ℝ) / Real.sqrt (Real.log (m : ℝ)) =
              (2 + 4 * δ) * (g (n : ℝ) - g (m : ℝ)) := by
            dsimp only [g]
            ring
          push_cast
          linarith

/--
Upper bound (Davies–Illingworth 2022).
$$
f(n) \le (2 + o(1)) \sqrt{\frac{n}{\log n}},
$$
where $f(n)$ denotes the maximum chromatic number of a triangle-free graph on
$n$ vertices, formalized as `triangleFreeMaxChromatic n`.
-/
theorem erdos_1104.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (triangleFreeMaxChromatic n : ℝ)
        ≤ (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
  intro ε hε
  set δ : ℝ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hbound⟩ := strong_colorable_bound hδ
  set K : ℝ := 2 * (N₀ : ℝ) / ε
  set N₁ : ℕ := max N₀ (max 10 ⌈4 * K ^ 4⌉₊)
  rw [Filter.eventually_atTop]
  refine ⟨N₁, ?_⟩
  intro n hn
  have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_10 : (10 : ℝ) ≤ (n : ℝ) := by
    have : 10 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  set B : ℝ := (2 + 4 * δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) + (N₀ : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  -- Every triangle-free graph on Fin n has chromaticNumber ≤ ⌊B⌋₊
  have hsSup_le : triangleFreeMaxChromatic n ≤ ⌊B⌋₊ := by
    unfold triangleFreeMaxChromatic
    apply csSup_le'
    rintro χ ⟨G, hcf, hχ⟩
    obtain ⟨k, hkcol, hkle⟩ := hbound n G hcf
    have hnot : ¬ n < N₀ := not_lt.mpr hn_N0
    simp only [hnot, ↓reduceIte] at hkle
    have hχ_le_k : χ ≤ k := by
      have h1 : G.chromaticNumber ≤ (k : ℕ∞) := hkcol.chromaticNumber_le
      rw [hχ] at h1
      exact ENat.natCast_le_natCast.mp h1
    exact le_trans hχ_le_k (Nat.le_floor hkle)
  have hcast_le : (triangleFreeMaxChromatic n : ℝ) ≤ B :=
    le_trans (by exact_mod_cast hsSup_le) (Nat.floor_le hB_nonneg)
  -- Show (N₀ : ℝ) ≤ (ε / 2) * √n / √(log n) for n ≥ N₁
  have hK_le : K ≤ Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    have hK_nonneg : 0 ≤ K := by positivity
    have hn_K : 4 * K ^ 4 ≤ (n : ℝ) := by
      have h1 : ⌈4 * K ^ 4⌉₊ ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hsq1 : 2 * K ^ 2 ≤ Real.sqrt (n : ℝ) := by
      rw [show 2 * K ^ 2 = Real.sqrt (4 * K ^ 4) by
        rw [show 4 * K ^ 4 = (2 * K ^ 2) ^ 2 by ring]
        exact (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hn_K
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := log_le_two_sqrt hn_pos
    rw [le_div_iff₀ hsqrt_log_pos]
    have hsq2 : (K * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt hn_pos.le]
      calc
        K ^ 2 * Real.log (n : ℝ)
            ≤ K ^ 2 * (2 * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (2 * K ^ 2) * Real.sqrt (n : ℝ) := by ring
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right hsq1 hsqrt_n_pos.le
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith [mul_nonneg hK_nonneg hsqrt_log_pos.le]
  have hN0_le : (N₀ : ℝ) ≤ (ε / 2) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hK_le (by positivity : (0 : ℝ) ≤ ε / 2)
    have hsimp : (ε / 2) * K = (N₀ : ℝ) := by
      dsimp only [K]
      field_simp [hε.ne']
    have hmul' : (ε / 2) * (Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) =
        (ε / 2) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by ring
    linarith
  have hcomb :
      B ≤ (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    dsimp only [B, δ]
    have hident :
        (2 + 4 * (ε / 8)) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) +
          (ε / 2) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) =
        (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by ring
    linarith
  exact le_trans hcast_le hcomb

end Erdos1104

#print axioms Erdos1104.erdos_1104.variants.upper
