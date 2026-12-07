import Mathlib
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Standalone Lean 4 Proofs of `Erdos133` Upper Bounds (`furedi_seress` and `hanson_seyffarth`)

Target file: `FormalConjectures/ErdosProblems/133.lean`
Targets (both 100% unlinked `@[category research solved]` `sorry`, live PR `#8883` only touches `lower_bound`):
1. `Erdos133.erdos_133.variants.furedi_seress` (`#L95-L97`):
   `∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (2 / √3 + ε) * √n`
2. `Erdos133.erdos_133.variants.hanson_seyffarth` (`#L89-L91`):
   `∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (√2 + ε) * √n`

## Construction Summary
1. For any prime `p ≥ 3`, construct the 3-partite affine-plane graph `baseGraph p` on
   `3 p^2 + 2 p` vertices: points `P = (ZMod p)^2`, lines `L`, and mirror lines `M` of
   `AG(2, p)`, with point-line incidences `P–L`, `P–M`, and distinct-parallel-line edges `L–M`.
   This graph is triangle-free, has diameter `2`, and has maximum degree `2 p + 2`.
2. For any `r ≤ p^2`, attach `r` twin vertices cloning points of `P` ordered along the `p`
   parabolas `C_d = {(x, x^2 + d) | x ∈ ZMod p}`. Since every affine line meets each parabola in
   at most `2` points, the pullback graph `extGraph p r` on `3 p^2 + 2 p + r` vertices remains
   triangle-free of diameter `2` with maximum degree `≤ 2 p + 2 * (r / p) + 4`.
3. Using the Prime Number Theorem (`Nat.tendsto_primeCounting_floor_div_div_log` from `PaperLib`),
   for every `δ ∈ (0, 1/2)` and all sufficiently large `n`, there is a prime `p` in
   `((1 - δ) * (√(n/3) - 1), √(n/3) - 1]`, giving `r = n - (3 p^2 + 2 p) ≤ 7 δ p^2 ≤ p^2` and
   maximum degree `≤ (2 / √3 + ε) * √n`. `hanson_seyffarth` follows immediately from `2 / √3 < √2`.
-/

open Filter Asymptotics SimpleGraph
open scoped Classical

namespace Erdos133

/-- Verbatim definition from `FormalConjectures/ErdosProblems/133.lean`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}

/-! ### Part 1: Short-interval primes from the Prime Number Theorem (`PaperLib`) -/

private lemma exists_prime_in_ratio_interval {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hpnt := Nat.tendsto_primeCounting_floor_div_div_log
  have hlow : ∀ᶠ x : ℝ in atTop,
      (1 - δ / 4) < ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) := by
    have hlt : 1 - δ / 4 < (1 : ℝ) := by linarith
    exact (tendsto_order.mp hpnt).1 (1 - δ / 4) hlt
  have hscale : Tendsto (fun x : ℝ => (1 - δ) * x) atTop atTop :=
    Tendsto.const_mul_atTop h1mδ tendsto_id
  have hhigh : ∀ᶠ x : ℝ in atTop,
      ((Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (((1 - δ) * x) / Real.log ((1 - δ) * x))) <
        (1 + δ / 4) := by
    have hgt : (1 : ℝ) < 1 + δ / 4 := by linarith
    exact ((tendsto_order.mp (hpnt.comp hscale)).2 (1 + δ / 4) hgt)
  -- `Real.log ((1 - δ) * x) / Real.log x → 1` as `x → ∞`.
  have hlog_ratio : ∀ᶠ x : ℝ in atTop,
      (1 + δ / 4) * (1 - δ) * Real.log x < (1 - δ / 4) * Real.log ((1 - δ) * x) := by
    have hcoeff : (1 + δ / 4) * (1 - δ) < 1 - δ / 2 := by nlinarith
    have hgap : 0 < (1 - δ / 4) - (1 + δ / 4) * (1 - δ) := by linarith
    have hlog_tend : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlog_tend.eventually_gt_atTop
        (((1 - δ / 4) * |Real.log (1 - δ)|) / ((1 - δ / 4) - (1 + δ / 4) * (1 - δ)))] with x hxpos hxlog
    have hmul_log : Real.log ((1 - δ) * x) = Real.log (1 - δ) + Real.log x :=
      Real.log_mul (ne_of_gt h1mδ) (ne_of_gt hxpos)
    rw [hmul_log]
    have h1 : (1 - δ / 4) * |Real.log (1 - δ)| <
        ((1 - δ / 4) - (1 + δ / 4) * (1 - δ)) * Real.log x := by
      have := (div_lt_iff₀ hgap).mp hxlog
      linarith
    have h2 : -|Real.log (1 - δ)| ≤ Real.log (1 - δ) := neg_abs_le _
    have h14 : 0 < 1 - δ / 4 := by linarith
    nlinarith
  filter_upwards [Filter.eventually_ge_atTop (4 / (1 - δ)), hlow, hhigh, hlog_ratio] with
    x hx hlo hhi hlr
  have hx_pos : 0 < x := by
    have : 0 < 4 / (1 - δ) := div_pos (by norm_num) h1mδ
    linarith
  have h1mδx_ge : 4 ≤ (1 - δ) * x := by
    have := (div_le_iff₀ h1mδ).mp hx
    linarith
  have hx_gt1 : 1 < x := by nlinarith
  have h1mδx_gt1 : 1 < (1 - δ) * x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hlog1_pos : 0 < Real.log ((1 - δ) * x) := Real.log_pos h1mδx_gt1
  have hxdiv_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
  have h1div_pos : 0 < ((1 - δ) * x) / Real.log ((1 - δ) * x) :=
    div_pos (mul_pos h1mδ hx_pos) hlog1_pos
  have hlo' : (1 - δ / 4) * (x / Real.log x) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have := (lt_div_iff₀ hxdiv_pos).mp hlo
    linarith
  have hhi' : (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) <
      (1 + δ / 4) * (((1 - δ) * x) / Real.log ((1 - δ) * x)) := by
    have := (div_lt_iff₀ h1div_pos).mp hhi
    linarith
  have hcmp : (1 + δ / 4) * (((1 - δ) * x) / Real.log ((1 - δ) * x)) <
      (1 - δ / 4) * (x / Real.log x) := by
    have hA : (1 + δ / 4) * (((1 - δ) * x) / Real.log ((1 - δ) * x)) =
        ((1 + δ / 4) * (1 - δ) * x) / Real.log ((1 - δ) * x) := by ring
    have hB : (1 - δ / 4) * (x / Real.log x) = ((1 - δ / 4) * x) / Real.log x := by ring
    rw [hA, hB, div_lt_div_iff₀ hlog1_pos hlogx_pos]
    nlinarith
  have hpi_lt_r : (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
    lt_trans hhi' (lt_trans hcmp hlo')
  have hpi_lt : Nat.primeCounting ⌊(1 - δ) * x⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
    exact_mod_cast hpi_lt_r
  have hfl_le : ⌊(1 - δ) * x⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by nlinarith)
  have hcard_pos : 0 < ((Finset.Ioc ⌊(1 - δ) * x⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub hfl_le]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hpIoc, hpPrime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hplt, hple⟩ := Finset.mem_Ioc.mp hpIoc
  refine ⟨p, hpPrime, ?_, ?_⟩
  · have h1 : (⌊(1 - δ) * x⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hplt
    have h2 : (1 - δ) * x < (⌊(1 - δ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  · exact le_trans (by exact_mod_cast hple) (Nat.floor_le (le_of_lt hx_pos))

/-! ### Part 2: 3-Partite Affine-Plane Graph `baseGraph p` on `3 p^2 + 2 p` Vertices -/

private abbrev AffLine (p : ℕ) := (ZMod p × ZMod p) ⊕ ZMod p

private def onLine {p : ℕ} (pt : ZMod p × ZMod p) : AffLine p → Prop
  | Sum.inl (a, b) => pt.2 = a * pt.1 + b
  | Sum.inr c => pt.1 = c

private def lineSlope {p : ℕ} : AffLine p → Option (ZMod p)
  | Sum.inl (a, _) => some a
  | Sum.inr _ => none

private def lineParallel {p : ℕ} (ℓ₁ ℓ₂ : AffLine p) : Prop :=
  lineSlope ℓ₁ = lineSlope ℓ₂ ∧ ℓ₁ ≠ ℓ₂

private lemma disjoint_of_lineParallel {p : ℕ} {pt : ZMod p × ZMod p} {ℓ₁ ℓ₂ : AffLine p}
    (hpar : lineParallel ℓ₁ ℓ₂) (h1 : onLine pt ℓ₁) (h2 : onLine pt ℓ₂) : False := by
  rcases hpar with ⟨hslope, hne⟩
  cases ℓ₁ with
  | inl ab₁ =>
    cases ℓ₂ with
    | inl ab₂ =>
      simp only [lineSlope, Option.some.injEq] at hslope
      simp only [onLine] at h1 h2
      have hb : ab₁.2 = ab₂.2 := by
        rw [hslope] at h1
        have : ab₂.1 * pt.1 + ab₁.2 = ab₂.1 * pt.1 + ab₂.2 := h1.symm.trans h2
        exact add_left_cancel this
      exact hne (congrArg Sum.inl (Prod.ext hslope hb))
    | inr c₂ =>
      simp [lineSlope] at hslope
  | inr c₁ =>
    cases ℓ₂ with
    | inl ab₂ =>
      simp [lineSlope] at hslope
    | inr c₂ =>
      simp only [onLine] at h1 h2
      exact hne (congrArg Sum.inr (h1.symm.trans h2))

private lemma exists_line_through {p : ℕ} [Fact p.Prime] (pt₁ pt₂ : ZMod p × ZMod p) :
    ∃ ℓ : AffLine p, onLine pt₁ ℓ ∧ onLine pt₂ ℓ := by
  by_cases hx : pt₁.1 = pt₂.1
  · exact ⟨Sum.inr pt₁.1, rfl, hx.symm⟩
  · have hdiff : pt₂.1 - pt₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    let a : ZMod p := (pt₂.2 - pt₁.2) / (pt₂.1 - pt₁.1)
    let b : ZMod p := pt₁.2 - a * pt₁.1
    refine ⟨Sum.inl (a, b), ?_, ?_⟩
    · simp only [onLine, b]; ring
    · simp only [onLine, b, a]
      field_simp [hdiff]
      ring

private lemma exists_point_inter {p : ℕ} [Fact p.Prime] {ℓ₁ ℓ₂ : AffLine p}
    (hslope : lineSlope ℓ₁ ≠ lineSlope ℓ₂) :
    ∃ pt : ZMod p × ZMod p, onLine pt ℓ₁ ∧ onLine pt ℓ₂ := by
  cases ℓ₁ with
  | inl ab₁ =>
    cases ℓ₂ with
    | inl ab₂ =>
      have ha : ab₁.1 ≠ ab₂.1 := fun h => hslope (by simp [lineSlope, h])
      have hdiff : ab₁.1 - ab₂.1 ≠ 0 := sub_ne_zero.mpr ha
      let x : ZMod p := (ab₂.2 - ab₁.2) / (ab₁.1 - ab₂.1)
      refine ⟨(x, ab₁.1 * x + ab₁.2), rfl, ?_⟩
      simp only [onLine, x]
      field_simp [hdiff]
      ring
    | inr c₂ =>
      exact ⟨(c₂, ab₁.1 * c₂ + ab₁.2), rfl, rfl⟩
  | inr c₁ =>
    cases ℓ₂ with
    | inl ab₂ =>
      exact ⟨(c₁, ab₂.1 * c₁ + ab₂.2), rfl, rfl⟩
    | inr c₂ =>
      exact absurd rfl hslope

private lemma exists_parallel_through {p : ℕ} (pt : ZMod p × ZMod p) (ℓ : AffLine p) :
    ∃ m : AffLine p, lineSlope m = lineSlope ℓ ∧ onLine pt m := by
  cases ℓ with
  | inl ab =>
    refine ⟨Sum.inl (ab.1, pt.2 - ab.1 * pt.1), rfl, ?_⟩
    simp only [onLine]; ring
  | inr c =>
    exact ⟨Sum.inr pt.1, rfl, rfl⟩

private lemma exists_third_zmod {p : ℕ} [NeZero p] (hp3 : 3 ≤ p) (x y : ZMod p) :
    ∃ z : ZMod p, z ≠ x ∧ z ≠ y := by
  have hlt : ({x, y} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card p]
    have hle : ({x, y} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz⟩

private lemma exists_third_parallel {p : ℕ} [NeZero p] (hp3 : 3 ≤ p) {ℓ₁ ℓ₂ : AffLine p}
    (hslope : lineSlope ℓ₁ = lineSlope ℓ₂) :
    ∃ m : AffLine p, lineParallel ℓ₁ m ∧ lineParallel ℓ₂ m := by
  cases ℓ₁ with
  | inl ab₁ =>
    cases ℓ₂ with
    | inl ab₂ =>
      simp only [lineSlope, Option.some.injEq] at hslope
      obtain ⟨b₃, hb1, hb2⟩ := exists_third_zmod hp3 ab₁.2 ab₂.2
      refine ⟨Sum.inl (ab₁.1, b₃), ⟨rfl, ?_⟩, ⟨by simp [lineSlope, hslope], ?_⟩⟩
      · intro h; exact hb1 (congrArg Prod.snd (Sum.inl.inj h)).symm
      · intro h; exact hb2 (congrArg Prod.snd (Sum.inl.inj h)).symm
    | inr c₂ => simp [lineSlope] at hslope
  | inr c₁ =>
    cases ℓ₂ with
    | inl ab₂ => simp [lineSlope] at hslope
    | inr c₂ =>
      obtain ⟨c₃, hc1, hc2⟩ := exists_third_zmod hp3 c₁ c₂
      refine ⟨Sum.inr c₃, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
      · intro h; exact hc1 (Sum.inr.inj h).symm
      · intro h; exact hc2 (Sum.inr.inj h).symm

private lemma exists_point_on {p : ℕ} (ℓ : AffLine p) : ∃ pt : ZMod p × ZMod p, onLine pt ℓ := by
  cases ℓ with
  | inl ab => exact ⟨(0, ab.2), by simp [onLine]⟩
  | inr c => exact ⟨(c, 0), rfl⟩

/-- Vertex set of the 3-partite affine-plane graph `baseGraph p`: points `P`, lines `L`, mirror lines `M`. -/
private abbrev BaseV (p : ℕ) := (ZMod p × ZMod p) ⊕ (AffLine p ⊕ AffLine p)

private def baseAdj (p : ℕ) : BaseV p → BaseV p → Prop
  | Sum.inl pt, Sum.inr (Sum.inl ℓ) => onLine pt ℓ
  | Sum.inl pt, Sum.inr (Sum.inr m) => onLine pt m
  | Sum.inr (Sum.inl ℓ), Sum.inl pt => onLine pt ℓ
  | Sum.inr (Sum.inr m), Sum.inl pt => onLine pt m
  | Sum.inr (Sum.inl ℓ), Sum.inr (Sum.inr m) => lineParallel ℓ m
  | Sum.inr (Sum.inr m), Sum.inr (Sum.inl ℓ) => lineParallel m ℓ
  | _, _ => False

private def baseGraph (p : ℕ) : SimpleGraph (BaseV p) where
  Adj := baseAdj p
  symm := ⟨by
    rintro (pt | (ℓ | m)) (pt' | (ℓ' | m')) h <;> simp only [baseAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (pt | (ℓ | m)) h <;> simp [baseAdj] at h⟩

private lemma baseGraph_cliqueFree_three (p : ℕ) : (baseGraph p).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h1 := ht.1 (by simp) (by simp) huv
  have h2 := ht.1 (by simp) (by simp) huw
  have h3 := ht.1 (by simp) (by simp) hvw
  rcases u with pu | (ℓu | mu) <;> rcases v with pv | (ℓv | mv) <;> rcases w with pw | (ℓw | mw) <;>
    simp only [baseGraph, baseAdj] at h1 h2 h3
  · exact disjoint_of_lineParallel h3 h1 h2
  · exact disjoint_of_lineParallel ⟨h3.1.symm, h3.2.symm⟩ h2 h1
  · exact disjoint_of_lineParallel h2 h1 h3
  · exact disjoint_of_lineParallel ⟨h1.1.symm, h1.2.symm⟩ h3 h2
  · exact disjoint_of_lineParallel ⟨h2.1.symm, h2.2.symm⟩ h3 h1
  · exact disjoint_of_lineParallel h1 h2 h3

private lemma baseGraph_exists_common_nb {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {u v : BaseV p} (hnadj : ¬ (baseGraph p).Adj u v) :
    ∃ w : BaseV p, (baseGraph p).Adj u w ∧ (baseGraph p).Adj v w := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rcases u with pu | (ℓu | mu) <;> rcases v with pv | (ℓv | mv)
  · obtain ⟨ℓ, h1, h2⟩ := exists_line_through pu pv
    exact ⟨Sum.inr (Sum.inl ℓ), h1, h2⟩
  · obtain ⟨m, hslope, hon⟩ := exists_parallel_through pu ℓv
    have hne : ℓv ≠ m := fun heq => hnadj (heq ▸ hon)
    exact ⟨Sum.inr (Sum.inr m), hon, ⟨hslope.symm, hne⟩⟩
  · obtain ⟨ℓ, hslope, hon⟩ := exists_parallel_through pu mv
    have hne : mv ≠ ℓ := fun heq => hnadj (heq ▸ hon)
    exact ⟨Sum.inr (Sum.inl ℓ), hon, ⟨hslope.symm, hne⟩⟩
  · obtain ⟨m, hslope, hon⟩ := exists_parallel_through pv ℓu
    have hne : ℓu ≠ m := fun heq => hnadj (heq ▸ hon)
    exact ⟨Sum.inr (Sum.inr m), ⟨hslope.symm, hne⟩, hon⟩
  · by_cases hs : lineSlope ℓu = lineSlope ℓv
    · obtain ⟨m, h1, h2⟩ := exists_third_parallel hp3 hs
      exact ⟨Sum.inr (Sum.inr m), h1, h2⟩
    · obtain ⟨pt, h1, h2⟩ := exists_point_inter hs
      exact ⟨Sum.inl pt, h1, h2⟩
  · by_cases hs : lineSlope ℓu = lineSlope mv
    · have heq : ℓu = mv := by
        by_contra hne
        exact hnadj ⟨hs, hne⟩
      subst heq
      obtain ⟨pt, hpt⟩ := exists_point_on ℓu
      exact ⟨Sum.inl pt, hpt, hpt⟩
    · obtain ⟨pt, h1, h2⟩ := exists_point_inter hs
      exact ⟨Sum.inl pt, h1, h2⟩
  · obtain ⟨ℓ, hslope, hon⟩ := exists_parallel_through pv mu
    have hne : mu ≠ ℓ := fun heq => hnadj (heq ▸ hon)
    exact ⟨Sum.inr (Sum.inl ℓ), ⟨hslope.symm, hne⟩, hon⟩
  · by_cases hs : lineSlope mu = lineSlope ℓv
    · have heq : mu = ℓv := by
        by_contra hne
        exact hnadj ⟨hs, hne⟩
      subst heq
      obtain ⟨pt, hpt⟩ := exists_point_on mu
      exact ⟨Sum.inl pt, hpt, hpt⟩
    · obtain ⟨pt, h1, h2⟩ := exists_point_inter hs
      exact ⟨Sum.inl pt, h1, h2⟩
  · by_cases hs : lineSlope mu = lineSlope mv
    · obtain ⟨ℓ, h1, h2⟩ := exists_third_parallel hp3 hs
      exact ⟨Sum.inr (Sum.inl ℓ), h1, h2⟩
    · obtain ⟨pt, h1, h2⟩ := exists_point_inter hs
      exact ⟨Sum.inl pt, h1, h2⟩

private lemma card_lines_on_point {p : ℕ} [NeZero p] (pt : ZMod p × ZMod p) :
    (Finset.univ.filter (fun ℓ : AffLine p => onLine pt ℓ)).card ≤ p + 1 := by
  let S : Finset (AffLine p) :=
    (Finset.univ.image (fun a : ZMod p => (Sum.inl (a, pt.2 - a * pt.1) : AffLine p))) ∪
      {Sum.inr pt.1}
  have hsub : Finset.univ.filter (fun ℓ : AffLine p => onLine pt ℓ) ⊆ S := by
    intro ℓ hℓ
    have hon : onLine pt ℓ := (Finset.mem_filter.mp hℓ).2
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    cases ℓ with
    | inl ab =>
      left
      refine ⟨ab.1, ?_⟩
      simp only [onLine] at hon
      have hb : pt.2 - ab.1 * pt.1 = ab.2 := by rw [hon]; ring
      exact congrArg Sum.inl (Prod.ext rfl hb)
    | inr c =>
      right
      simp only [onLine] at hon
      exact congrArg Sum.inr hon.symm
  calc (Finset.univ.filter (fun ℓ : AffLine p => onLine pt ℓ)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun a : ZMod p => (Sum.inl (a, pt.2 - a * pt.1) : AffLine p))).card +
          ({Sum.inr pt.1} : Finset (AffLine p)).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (ZMod p)).card + 1 :=
          Nat.add_le_add Finset.card_image_le (by simp)
    _ = p + 1 := by rw [Finset.card_univ, ZMod.card p]

private lemma card_points_on_line {p : ℕ} [NeZero p] (ℓ : AffLine p) :
    (Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt ℓ)).card ≤ p := by
  cases ℓ with
  | inl ab =>
    have hsub : Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt (Sum.inl ab)) ⊆
        Finset.univ.image (fun x : ZMod p => (x, ab.1 * x + ab.2)) := by
      intro pt hpt
      have hon : pt.2 = ab.1 * pt.1 + ab.2 := (Finset.mem_filter.mp hpt).2
      exact Finset.mem_image.mpr ⟨pt.1, Finset.mem_univ _, Prod.ext rfl hon.symm⟩
    calc _ ≤ (Finset.univ.image (fun x : ZMod p => (x, ab.1 * x + ab.2))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by rw [Finset.card_univ, ZMod.card p]
  | inr c =>
    have hsub : Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt (Sum.inr c)) ⊆
        Finset.univ.image (fun y : ZMod p => (c, y)) := by
      intro pt hpt
      have hon : pt.1 = c := (Finset.mem_filter.mp hpt).2
      exact Finset.mem_image.mpr ⟨pt.2, Finset.mem_univ _, Prod.ext hon.symm rfl⟩
    calc _ ≤ (Finset.univ.image (fun y : ZMod p => (c, y))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by rw [Finset.card_univ, ZMod.card p]

private lemma card_parallel_lines {p : ℕ} [NeZero p] (ℓ : AffLine p) :
    (Finset.univ.filter (fun m : AffLine p => lineParallel ℓ m)).card ≤ p := by
  cases ℓ with
  | inl ab =>
    have hsub : Finset.univ.filter (fun m : AffLine p => lineParallel (Sum.inl ab) m) ⊆
        Finset.univ.image (fun b : ZMod p => (Sum.inl (ab.1, b) : AffLine p)) := by
      intro m hm
      have hpar := (Finset.mem_filter.mp hm).2.1
      cases m with
      | inl ab' =>
        simp only [lineSlope, Option.some.injEq] at hpar
        exact Finset.mem_image.mpr ⟨ab'.2, Finset.mem_univ _, congrArg Sum.inl (Prod.ext hpar rfl)⟩
      | inr _ => simp [lineSlope] at hpar
    calc _ ≤ (Finset.univ.image (fun b : ZMod p => (Sum.inl (ab.1, b) : AffLine p))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by rw [Finset.card_univ, ZMod.card p]
  | inr c =>
    have hsub : Finset.univ.filter (fun m : AffLine p => lineParallel (Sum.inr c) m) ⊆
        Finset.univ.image (fun c' : ZMod p => (Sum.inr c' : AffLine p)) := by
      intro m hm
      have hpar := (Finset.mem_filter.mp hm).2.1
      cases m with
      | inl _ => simp [lineSlope] at hpar
      | inr c' => exact Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩
    calc _ ≤ (Finset.univ.image (fun c' : ZMod p => (Sum.inr c' : AffLine p))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by rw [Finset.card_univ, ZMod.card p]

private lemma baseGraph_degree_le {p : ℕ} [NeZero p] (u : BaseV p) :
    (baseGraph p).degree u ≤ 2 * p + 2 := by
  rw [SimpleGraph.degree]
  rcases u with pt | (ℓ | m)
  · have hsub : (baseGraph p).neighborFinset (Sum.inl pt) ⊆
        (Finset.univ.filter (fun ℓ : AffLine p => onLine pt ℓ)).image (fun ℓ => Sum.inr (Sum.inl ℓ)) ∪
        (Finset.univ.filter (fun m : AffLine p => onLine pt m)).image (fun m => Sum.inr (Sum.inr m)) := by
      intro w hw
      have hadj : baseAdj p (Sum.inl pt) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases w with pt' | (ℓ' | m') <;> simp only [baseAdj] at hadj
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    calc ((baseGraph p).neighborFinset (Sum.inl pt)).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter (fun ℓ : AffLine p => onLine pt ℓ)).card +
            (Finset.univ.filter (fun m : AffLine p => onLine pt m)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (p + 1) + (p + 1) := Nat.add_le_add (card_lines_on_point pt) (card_lines_on_point pt)
      _ = 2 * p + 2 := by ring
  · have hsub : (baseGraph p).neighborFinset (Sum.inr (Sum.inl ℓ)) ⊆
        (Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt ℓ)).image Sum.inl ∪
        (Finset.univ.filter (fun m : AffLine p => lineParallel ℓ m)).image (fun m => Sum.inr (Sum.inr m)) := by
      intro w hw
      have hadj : baseAdj p (Sum.inr (Sum.inl ℓ)) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases w with pt' | (ℓ' | m') <;> simp only [baseAdj] at hadj
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨pt', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    calc ((baseGraph p).neighborFinset (Sum.inr (Sum.inl ℓ))).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt ℓ)).card +
            (Finset.univ.filter (fun m : AffLine p => lineParallel ℓ m)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ p + p := Nat.add_le_add (card_points_on_line ℓ) (card_parallel_lines ℓ)
      _ ≤ 2 * p + 2 := by omega
  · have hsub : (baseGraph p).neighborFinset (Sum.inr (Sum.inr m)) ⊆
        (Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt m)).image Sum.inl ∪
        (Finset.univ.filter (fun ℓ : AffLine p => lineParallel m ℓ)).image (fun ℓ => Sum.inr (Sum.inl ℓ)) := by
      intro w hw
      have hadj : baseAdj p (Sum.inr (Sum.inr m)) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases w with pt' | (ℓ' | m') <;> simp only [baseAdj] at hadj
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨pt', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ℓ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    calc ((baseGraph p).neighborFinset (Sum.inr (Sum.inr m))).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter (fun pt : ZMod p × ZMod p => onLine pt m)).card +
            (Finset.univ.filter (fun ℓ : AffLine p => lineParallel m ℓ)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ p + p := Nat.add_le_add (card_points_on_line m) (card_parallel_lines m)
      _ ≤ 2 * p + 2 := by omega

/-! ### Part 3: Parabola Cloning `extGraph p r` -/

private def clonePt (p r : ℕ) (i : Fin r) : ZMod p × ZMod p :=
  (((i.1 % p : ℕ) : ZMod p), (((i.1 % p : ℕ) : ZMod p)) ^ 2 + ((i.1 / p : ℕ) : ZMod p))

private def extProj (p r : ℕ) : BaseV p ⊕ Fin r → BaseV p
  | Sum.inl v => v
  | Sum.inr i => Sum.inl (clonePt p r i)

private def extGraph (p r : ℕ) : SimpleGraph (BaseV p ⊕ Fin r) where
  Adj u v := (baseGraph p).Adj (extProj p r u) (extProj p r v)
  symm := ⟨fun _ _ h => ((baseGraph p).adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => (baseGraph p).loopless.irrefl (extProj p r u) h⟩

private lemma extGraph_cliqueFree_three (p r : ℕ) : (extGraph p r).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h1 : (baseGraph p).Adj (extProj p r u) (extProj p r v) := ht.1 (by simp) (by simp) huv
  have h2 : (baseGraph p).Adj (extProj p r u) (extProj p r w) := ht.1 (by simp) (by simp) huw
  have h3 : (baseGraph p).Adj (extProj p r v) (extProj p r w) := ht.1 (by simp) (by simp) hvw
  have hne1 : extProj p r u ≠ extProj p r v := (baseGraph p).ne_of_adj h1
  have hne2 : extProj p r u ≠ extProj p r w := (baseGraph p).ne_of_adj h2
  have hne3 : extProj p r v ≠ extProj p r w := (baseGraph p).ne_of_adj h3
  refine baseGraph_cliqueFree_three p {extProj p r u, extProj p r v, extProj p r w} ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h1
    · exact h2
    · exact h1.symm
    · exact absurd rfl hab
    · exact h3
    · exact h2.symm
    · exact h3.symm
    · exact absurd rfl hab
  · rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]),
        Finset.card_singleton]

private lemma extGraph_diam_eq_two {p r : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (extGraph p r).diam = 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hediam_le : (extGraph p r).ediam ≤ 2 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : (extGraph p r).Adj u v
      · exact le_trans (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) (by norm_num)
      · obtain ⟨w, hw1, hw2⟩ := baseGraph_exists_common_nb hp3 hadj
        have h1 : (extGraph p r).Adj u (Sum.inl w) := hw1
        have h2 : (extGraph p r).Adj (Sum.inl w) v := hw2.symm
        exact le_trans
          (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)))
          (by norm_num)
  have hne_01 : ((0 : ZMod p) : ZMod p) ≠ 1 := zero_ne_one
  let u₀ : BaseV p ⊕ Fin r := Sum.inl (Sum.inl (0, 0))
  let v₀ : BaseV p ⊕ Fin r := Sum.inl (Sum.inl (0, 1))
  have huv_ne : u₀ ≠ v₀ := by
    intro h
    have := congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
    exact hne_01 this
  have huv_nadj : ¬ (extGraph p r).Adj u₀ v₀ := by
    simp [extGraph, extProj, baseGraph, baseAdj, u₀, v₀]
  have h2_le_edist : (2 : ENat) ≤ (extGraph p r).edist u₀ v₀ := by
    by_contra hlt
    push Not at hlt
    have hle1 : (extGraph p r).edist u₀ v₀ ≤ 1 := by
      have hfin : (extGraph p r).edist u₀ v₀ ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hk] at hlt ⊢
      have : k < 2 := by exact_mod_cast hlt
      have : k ≤ 1 := by omega
      exact_mod_cast this
    rcases lt_or_eq_of_le hle1 with h0 | h1
    · have hed0 : (extGraph p r).edist u₀ v₀ = 0 := by
        have hfin : (extGraph p r).edist u₀ v₀ ≠ ⊤ := ne_top_of_lt h0
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
        rw [← hk] at h0 ⊢
        have : k < 1 := by exact_mod_cast h0
        have : k = 0 := by omega
        subst this; rfl
      exact huv_ne (SimpleGraph.edist_eq_zero_iff.mp hed0)
    · exact huv_nadj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
  have h2_le_ediam : (2 : ENat) ≤ (extGraph p r).ediam :=
    le_trans h2_le_edist (SimpleGraph.edist_le_ediam)
  have hediam_eq : (extGraph p r).ediam = 2 := le_antisymm hediam_le h2_le_ediam
  rw [SimpleGraph.diam, hediam_eq]
  rfl

/-- Elementary field bound: a quadratic `x^2 - a x + c = 0` over a field has at most 2 solutions. -/
private lemma card_quad_roots_le_two {K : Type*} [Field K] [Fintype K] (a c : K) :
    (Finset.univ.filter (fun x : K => x ^ 2 - a * x + c = 0)).card ≤ 2 := by
  let S := Finset.univ.filter (fun x : K => x ^ 2 - a * x + c = 0)
  by_cases hne : S.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    have h1 : x₁ ^ 2 - a * x₁ + c = 0 := (Finset.mem_filter.mp hx₁).2
    have hsub : S ⊆ ({x₁, a - x₁} : Finset K) := by
      intro x hx
      have h2 : x ^ 2 - a * x + c = 0 := (Finset.mem_filter.mp hx).2
      have hfac : (x - x₁) * (x + x₁ - a) = 0 := by
        have : (x - x₁) * (x + x₁ - a) = (x ^ 2 - a * x + c) - (x₁ ^ 2 - a * x₁ + c) := by ring
        rw [this, h2, h1, sub_self]
      rcases mul_eq_zero.mp hfac with heq | heq
      · rw [sub_eq_zero.mp heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by linear_combination heq))
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Every affine line meets each parabola `{(x, x^2 + d) | x ∈ ZMod p}` in at most `2` points. -/
private lemma card_parabola_inter_line_le_two {p : ℕ} [Fact p.Prime] (d : ZMod p) (ℓ : AffLine p) :
    (Finset.univ.filter (fun x : ZMod p => onLine (x, x ^ 2 + d) ℓ)).card ≤ 2 := by
  cases ℓ with
  | inl ab =>
    have heq : Finset.univ.filter (fun x : ZMod p => onLine (x, x ^ 2 + d) (Sum.inl ab)) =
        Finset.univ.filter (fun x : ZMod p => x ^ 2 - ab.1 * x + (d - ab.2) = 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (x ^ 2 + d = ab.1 * x + ab.2) ↔ (x ^ 2 - ab.1 * x + (d - ab.2) = 0)
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    rw [heq]
    convert card_quad_roots_le_two ab.1 (d - ab.2)
  | inr c =>
    have hsub : Finset.univ.filter (fun x : ZMod p => onLine (x, x ^ 2 + d) (Sum.inr c)) ⊆ {c} := by
      intro x hx
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma card_clone_neighbors_le {p r : ℕ} [Fact p.Prime] (ℓ : AffLine p) :
    (Finset.univ.filter (fun i : Fin r => onLine (clonePt p r i) ℓ)).card ≤ 2 * (r / p + 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S := Finset.univ.filter (fun i : Fin r => onLine (clonePt p r i) ℓ)
  have hmaps : ∀ i ∈ S, i.1 / p ∈ Finset.range (r / p + 1) := by
    intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt i.2)))
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ q ∈ Finset.range (r / p + 1), ∑ _i ∈ S.filter (fun i => i.1 / p = q), 1
      = ∑ q ∈ Finset.range (r / p + 1), (S.filter (fun i => i.1 / p = q)).card := by
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ _q ∈ Finset.range (r / p + 1), 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          let Fq := S.filter (fun i => i.1 / p = q)
          have hmaps' : Set.MapsTo (fun i : Fin r => ((i.1 % p : ℕ) : ZMod p))
              (Fq : Set (Fin r))
              ((Finset.univ.filter (fun x : ZMod p => onLine (x, x ^ 2 + (q : ZMod p)) ℓ) : Finset (ZMod p)) : Set (ZMod p)) := by
            intro i hi
            have hi' := Finset.mem_filter.mp hi
            have hon : onLine (clonePt p r i) ℓ := (Finset.mem_filter.mp hi'.1).2
            have hq : i.1 / p = q := hi'.2
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa only [clonePt, hq] using hon
          have hinj' : Set.InjOn (fun i : Fin r => ((i.1 % p : ℕ) : ZMod p)) (Fq : Set (Fin r)) := by
            intro i₁ hi₁ i₂ hi₂ hEq
            have hq₁ : i₁.1 / p = q := (Finset.mem_filter.mp hi₁).2
            have hq₂ : i₂.1 / p = q := (Finset.mem_filter.mp hi₂).2
            have hmod₁ : i₁.1 % p < p := Nat.mod_lt _ hp_pos
            have hmod₂ : i₂.1 % p < p := Nat.mod_lt _ hp_pos
            have hval := congrArg ZMod.val hEq
            rw [ZMod.val_natCast_of_lt hmod₁, ZMod.val_natCast_of_lt hmod₂] at hval
            have hd1 := Nat.div_add_mod i₁.1 p
            have hd2 := Nat.div_add_mod i₂.1 p
            rw [hq₁, hval] at hd1
            rw [hq₂] at hd2
            exact Fin.ext (by omega)
          exact le_trans (Finset.card_le_card_of_injOn _ hmaps' hinj')
            (card_parabola_inter_line_le_two (q : ZMod p) ℓ)
    _ = 2 * (r / p + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private lemma extGraph_degree_le {p r : ℕ} [Fact p.Prime] (u : BaseV p ⊕ Fin r) :
    (extGraph p r).degree u ≤ 2 * p + 2 * (r / p) + 4 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [SimpleGraph.degree]
  have hsub : (extGraph p r).neighborFinset u ⊆
      ((baseGraph p).neighborFinset (extProj p r u)).image Sum.inl ∪
      (Finset.univ.filter (fun i : Fin r => (baseGraph p).Adj (extProj p r u) (Sum.inl (clonePt p r i)))).image Sum.inr := by
    intro w hw
    have hadj : (extGraph p r).Adj u w := (SimpleGraph.mem_neighborFinset (extGraph p r) u w).mp hw
    have hadj' : (baseGraph p).Adj (extProj p r u) (extProj p r w) := hadj
    cases w with
    | inl v =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj', rfl⟩)
    | inr i =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj'⟩, rfl⟩)
  have hclone_le : (Finset.univ.filter (fun i : Fin r =>
      (baseGraph p).Adj (extProj p r u) (Sum.inl (clonePt p r i)))).card ≤ 2 * (r / p + 1) := by
    rcases extProj p r u with pt | (ℓ | m)
    · have hemp : Finset.univ.filter (fun i : Fin r =>
          (baseGraph p).Adj (Sum.inl pt) (Sum.inl (clonePt p r i))) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ => by simp [baseGraph, baseAdj]
      rw [hemp, Finset.card_empty]; omega
    · exact card_clone_neighbors_le ℓ
    · exact card_clone_neighbors_le m
  calc ((extGraph p r).neighborFinset u).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ ((baseGraph p).neighborFinset (extProj p r u)).card +
          (Finset.univ.filter (fun i : Fin r =>
            (baseGraph p).Adj (extProj p r u) (Sum.inl (clonePt p r i)))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ (2 * p + 2) + 2 * (r / p + 1) :=
          Nat.add_le_add (baseGraph_degree_le (extProj p r u)) hclone_le
    _ = 2 * p + 2 * (r / p) + 4 := by ring

private lemma card_baseV (p : ℕ) [NeZero p] : Fintype.card (BaseV p) = 3 * p ^ 2 + 2 * p := by
  simp only [BaseV, AffLine, Fintype.card_sum, Fintype.card_prod, ZMod.card]
  ring

private lemma f_le_of_prime_decomp {n p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : 3 * p ^ 2 + 2 * p + r = n) :
    f n ≤ 2 * p + 2 * (r / p) + 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (BaseV p ⊕ Fin r) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, card_baseV p, Fintype.card_fin, Fintype.card_fin, hn]
  let e : BaseV p ⊕ Fin r ≃ Fin n := Fintype.equivOfCardEq hcard
  let G : SimpleGraph (Fin n) := (extGraph p r).comap e.symm
  let iso : G ≃g extGraph p r :=
    { toEquiv := e.symm
      map_rel_iff' := fun {_ _} => Iff.rfl }
  apply Nat.sInf_le
  refine ⟨G, ?_, ?_, ?_⟩
  · intro t ht
    refine extGraph_cliqueFree_three p r (t.map e.symm.toEmbedding) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      have huv : u ≠ v := fun h => hab (congrArg e.symm h)
      exact ht.1 hu hv huv
    · rw [Finset.card_map, ht.card_eq]
  · have hediam_eq : G.ediam = (extGraph p r).ediam := by
      have hed_eq : ∀ u v : Fin n, G.edist u v = (extGraph p r).edist (iso u) (iso v) := fun u v =>
        (iso.edist_eq u v).symm
      apply le_antisymm
      · rw [SimpleGraph.ediam_le_iff]
        intro u v
        rw [hed_eq u v]
        exact SimpleGraph.edist_le_ediam
      · rw [SimpleGraph.ediam_le_iff]
        intro x y
        have h := hed_eq (iso.symm x) (iso.symm y)
        simp only [RelIso.apply_symm_apply] at h
        rw [← h]
        exact SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, hediam_eq]
    exact extGraph_diam_eq_two hp3
  · intro v
    have hdeg : G.degree v = (extGraph p r).degree (iso v) := by
      simp only [SimpleGraph.degree]
      refine Finset.card_bij (fun w _ => iso w) ?_ ?_ ?_
      · intro w hw
        have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
        exact (SimpleGraph.mem_neighborFinset (extGraph p r) (iso v) (iso w)).mpr
          (iso.map_rel_iff.mpr hadj)
      · intro w₁ _ w₂ _ hEq
        exact iso.injective hEq
      · intro y hy
        refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
        have hadj : (extGraph p r).Adj (iso v) y :=
          (SimpleGraph.mem_neighborFinset (extGraph p r) (iso v) y).mp hy
        have hadj' : G.Adj v (iso.symm y) :=
          iso.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hadj)
        exact (SimpleGraph.mem_neighborFinset G v (iso.symm y)).mpr hadj'
    calc G.degree v = (extGraph p r).degree (iso v) := by convert hdeg
      _ ≤ 2 * p + 2 * (r / p) + 4 := extGraph_degree_le (iso v)

/-! ### Part 4: Main Theorems (`furedi_seress` and `hanson_seyffarth`) -/

/-- Füredi and Seress [FuSe94] proved that $f(n)\leq (\frac{2}{\sqrt{3}}+o(1))\sqrt{n}$. -/
theorem erdos_133.variants.furedi_seress : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (2 / √3 + ε) * √n := by
  intro ε hε
  let δ : ℝ := min (ε / 20) (1 / 20)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 20 := min_le_left _ _
  have hδ_le_20 : δ ≤ 1 / 20 := min_le_right _ _
  have hprime_ev := exists_prime_in_ratio_interval hδ0 hδ1
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hprime_ev
  have hr3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_gt1 : (1 : ℝ) < √3 := by nlinarith
  let N₀ : ℕ := max (Nat.ceil (3 * (max X₀ 10 + 1) ^ 2) + 1)
    (max (Nat.ceil ((100 / ε) ^ 2) + 1) (Nat.ceil ((100 / δ) ^ 2) + 1))
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn_pos : 0 < n := by
    have : 1 ≤ n := le_trans (by omega) (le_trans (le_max_left _ _) hn)
    omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_r
  have hsn_sq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_r)
  let X : ℝ := √((n : ℝ) / 3) - 1
  have hX_eq : √((n : ℝ) / 3) = √(n : ℝ) / √3 := Real.sqrt_div (le_of_lt hn_r) 3
  have hX_ge : max X₀ 10 ≤ X := by
    have h1 : 3 * (max X₀ 10 + 1) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil (3 * (max X₀ 10 + 1) ^ 2) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hn)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have h2 : (max X₀ 10 + 1) ^ 2 ≤ (n : ℝ) / 3 := by linarith
    have h3 : 0 ≤ max X₀ 10 + 1 := by
      have : (10 : ℝ) ≤ max X₀ 10 := le_max_right _ _
      linarith
    have h4 : max X₀ 10 + 1 ≤ √((n : ℝ) / 3) := by
      rw [← Real.sqrt_sq h3]
      exact Real.sqrt_le_sqrt h2
    dsimp [X]; linarith
  have hX_ge_X0 : X₀ ≤ X := le_trans (le_max_left _ _) hX_ge
  have hX_ge_10 : 10 ≤ X := le_trans (le_max_right _ _) hX_ge
  obtain ⟨p, hpPrime, hp_gt, hp_le⟩ := hX₀ X hX_ge_X0
  have hp3 : 3 ≤ p := by
    have h1 : (5 : ℝ) < (p : ℝ) := by nlinarith
    have : 5 < p := by exact_mod_cast h1
    omega
  -- Verify `3 p^2 + 2 p ≤ n`.
  have h3p2_le : 3 * p ^ 2 + 2 * p ≤ n := by
    have h1 : 3 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ≤ (n : ℝ) := by
      have hsq : (√((n : ℝ) / 3)) ^ 2 = (n : ℝ) / 3 := Real.sq_sqrt (by positivity)
      have hX_nonneg : 0 ≤ X := by linarith
      have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hp_sq : (p : ℝ) ^ 2 ≤ X ^ 2 := by nlinarith
      have hX_sq : 3 * X ^ 2 + 2 * X = (n : ℝ) - 4 * √((n : ℝ) / 3) + 1 := by
        dsimp [X]; nlinarith [hsq]
      nlinarith [hX_ge_10]
    exact_mod_cast h1
  let r : ℕ := n - (3 * p ^ 2 + 2 * p)
  have hdecomp : 3 * p ^ 2 + 2 * p + r = n := by omega
  have hf_le : f n ≤ 2 * p + 2 * (r / p) + 4 := f_le_of_prime_decomp hpPrime hp3 hdecomp
  have hf_le_r : (f n : ℝ) ≤ 2 * (p : ℝ) + 2 * ((r : ℝ) / (p : ℝ)) + 4 := by
    have h1 : (f n : ℝ) ≤ 2 * (p : ℝ) + 2 * ((r / p : ℕ) : ℝ) + 4 := by exact_mod_cast hf_le
    have hdiv : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / (p : ℝ) :=
      Nat.cast_div_le
    linarith
  -- Bound `r / p` using `p > (1 - δ) * X`.
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_ge_eps : 100 / ε ≤ √(n : ℝ) := by
    have h1 : (100 / ε) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil ((100 / ε) ^ 2) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 / ε)]
    exact Real.sqrt_le_sqrt h1
  have hsn_ge_δ : 100 / δ ≤ √(n : ℝ) := by
    have h1 : (100 / δ) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil ((100 / δ) ^ 2) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 / δ)]
    exact Real.sqrt_le_sqrt h1
  have hr_eq : (r : ℝ) = (n : ℝ) - 3 * (p : ℝ) ^ 2 - 2 * (p : ℝ) := by
    have : ((3 * p ^ 2 + 2 * p + r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdecomp
    push_cast at this
    linarith
  have hp_lb_sn : (1 - 2 * δ) * (√(n : ℝ) / √3) < (p : ℝ) := by
    have h1 : 1 < δ * (√(n : ℝ) / √3) := by
      have h2 : 100 ≤ δ * √(n : ℝ) := by
        have := (div_le_iff₀ hδ0).mp hsn_ge_δ; linarith only [this]
      rw [← mul_div_assoc, lt_div_iff₀ hr3_pos]
      have hr3_lt2 : √3 < 2 := by nlinarith only [hr3_sq, hr3_pos]
      linarith only [h2, hr3_lt2]
    have h2 : (1 - 2 * δ) * (√(n : ℝ) / √3) < (1 - δ) * X := by
      dsimp only [X]; rw [hX_eq]; nlinarith only [h1, hδ0]
    exact lt_trans h2 hp_gt
  have hr_ub : (r : ℝ) ≤ 4 * δ * (n : ℝ) := by
    have h1 : (1 - 4 * δ) * ((n : ℝ) / 3) ≤ (p : ℝ) ^ 2 := by
      have hsq : ((1 - 2 * δ) * (√(n : ℝ) / √3)) ^ 2 = (1 - 2 * δ) ^ 2 * ((n : ℝ) / 3) := by
        rw [mul_pow, div_pow, hsn_sq, hr3_sq]
      have h2 : (1 - 4 * δ) ≤ (1 - 2 * δ) ^ 2 := by nlinarith only [sq_nonneg δ]
      have h3 : 0 ≤ (1 - 2 * δ) * (√(n : ℝ) / √3) :=
        mul_nonneg (by linarith only [hδ_le_20]) (div_nonneg (le_of_lt hsn_pos) (le_of_lt hr3_pos))
      have h4 : ((1 - 2 * δ) * (√(n : ℝ) / √3)) ^ 2 ≤ (p : ℝ) ^ 2 := by
        nlinarith only [hp_lb_sn, h3]
      rw [hsq] at h4
      nlinarith only [h2, h4, hn_r]
    nlinarith only [h1, hr_eq, hp_rpos]
  have hr_div_p : (r : ℝ) / (p : ℝ) ≤ 5 * δ * √3 * √(n : ℝ) := by
    rw [div_le_iff₀ hp_rpos]
    have h1 : (4 : ℝ) ≤ 5 * (1 - 2 * δ) := by linarith only [hδ_le_20]
    have h2 : 4 * δ * (n : ℝ) ≤ 5 * δ * √3 * √(n : ℝ) * ((1 - 2 * δ) * (√(n : ℝ) / √3)) := by
      have hsimp : 5 * δ * √3 * √(n : ℝ) * ((1 - 2 * δ) * (√(n : ℝ) / √3)) =
          5 * (1 - 2 * δ) * δ * (n : ℝ) := by
        have hne : (√3 : ℝ) ≠ 0 := ne_of_gt hr3_pos
        field_simp [hne]
        rw [hsn_sq]
        ring
      rw [hsimp]
      have hδn : 0 ≤ δ * (n : ℝ) := mul_nonneg (le_of_lt hδ0) (le_of_lt hn_r)
      nlinarith only [h1, hδn]
    have h3 : 0 ≤ 5 * δ * √3 * √(n : ℝ) := by positivity
    nlinarith only [hr_ub, hp_lb_sn, h2, h3]
  have hp_le_sn : (p : ℝ) ≤ √(n : ℝ) / √3 := by
    have : X ≤ √((n : ℝ) / 3) := by dsimp [X]; linarith
    rw [hX_eq] at this
    exact le_trans hp_le this
  have h4_le : (4 : ℝ) ≤ (ε / 10) * √(n : ℝ) := by
    have : 100 ≤ ε * √(n : ℝ) := by
      have := (div_le_iff₀ hε).mp hsn_ge_eps; linarith only [this]
    linarith only [this]
  have h2p : 2 * (p : ℝ) ≤ (2 / √3) * √(n : ℝ) := by
    have : (2 / √3) * √(n : ℝ) = 2 * (√(n : ℝ) / √3) := by ring
    linarith only [hp_le_sn, this]
  have hcoeff_δ : 2 * (5 * δ * √3) ≤ 9 * ε / 10 := by
    have hr3_lt18 : (√3 : ℝ) < 18 / 10 := by nlinarith only [hr3_sq, hr3_pos]
    nlinarith only [hδ_le_eps, hδ0, hr3_lt18]
  have hfinal : 2 * (p : ℝ) + 2 * ((r : ℝ) / (p : ℝ)) + 4 ≤ (2 / √3 + ε) * √(n : ℝ) := by
    nlinarith only [h2p, hr_div_p, h4_le, hcoeff_δ, hsn_pos]
  exact le_trans hf_le_r hfinal

/-- Hanson and Seyffarth [HaSe84] proved that $f(n)\leq (\sqrt{2}+o(1))\sqrt{n}$. -/
theorem erdos_133.variants.hanson_seyffarth : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (√2 + ε) * √n := by
  intro ε hε
  filter_upwards [erdos_133.variants.furedi_seress ε hε] with n hn
  have hlt : 2 / (√3 : ℝ) ≤ √2 := by
    have hr3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hr2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hr3_pos]
    have hsq : (2 : ℝ) ^ 2 ≤ (√2 * √3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hprod : 0 < √2 * √3 := mul_pos hr2_pos hr3_pos
    nlinarith only [hsq, hprod]
  have hsn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  nlinarith only [hn, hlt, hsn]

end Erdos133

#print axioms Erdos133.erdos_133.variants.furedi_seress
#print axioms Erdos133.erdos_133.variants.hanson_seyffarth
