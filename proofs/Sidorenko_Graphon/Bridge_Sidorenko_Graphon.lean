import OAI.Combinatorics.Sidorenko.RandomHost

/-!
# Certified Cross-Repo Bridge: Refutation of `SidorenkoConjecture.sidorenko_conjecture_graphon`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Wikipedia/SidorenkoConjecture.lean` &
`FormalConjecturesForMathlib/Combinatorics/LimitObjects/Graphon.lean`):
  - `LimitObjects.UnitInterval`, `LimitObjects.Graphon`, `LimitObjects.Graphon.evalEdge`
  - `LimitObjects.graphonHomIntegrand`, `LimitObjects.graphonHomDensity`, `LimitObjects.graphonEdgeDensity`
  - `SidorenkoConjecture.sidorenko_conjecture_graphon` (`@[category research solved, question, AMS 5]`, unlinked `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/Sidorenko/RandomHost.lean`):
  - `OAI.SidorenkoCounterexample.main`:
    `∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (Fin n), (∃ u v, G.Adj u v) ∧ homDensity H G < (edgeDensity G) ^ 66`

Proof architecture:
1. Partition `[0, 1]` into `n` equal-measure intervals via `bin n hn : UnitInterval → Fin n`,
   proving `volume (bin n hn ⁻¹' {i}) = ENNReal.ofReal (1 / n)` for every `i : Fin n`.
2. Define the symmetric measurable step graphon `stepGraphon hn G : Graphon` with
   `W(x, y) = 1` if `G.Adj (bin x) (bin y)` else `0`.
3. Push forward `volume.prod volume` along `Prod.map bin bin` and `Measure.pi (fun _ => volume)`
   along `fun x v => bin (x v)` using `integral_map` + `integral_fintype` + `Measure.prod_prod` /
   `Measure.pi_pi` to prove:
   - `graphonEdgeDensity (stepGraphon hn G) = OAI.SidorenkoCounterexample.edgeDensity G`,
   - `graphonHomDensity F (stepGraphon hn G) = OAI.SidorenkoCounterexample.homDensity F G`.
4. Lift `OAI.SidorenkoCounterexample.H` to `ULift.{u} PatternVertex` (matching the universe-polymorphic
   `∀ {V : Type*}` binder verbatim), verify `IsBipartite` and `edgeFinset.card = 66`, and derive a
   contradiction with `OAI.SidorenkoCounterexample.main`.
-/

namespace LeanHarvest.SidorenkoGraphonBridge

open MeasureTheory MeasureTheory.Measure Finset SimpleGraph
open scoped Classical ENNReal

/-! ### Verbatim Definitions from `FormalConjecturesForMathlib/Combinatorics/LimitObjects/Graphon.lean` -/

abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

structure Graphon where
  toFun : UnitInterval × UnitInterval → UnitInterval
  measurable : Measurable toFun
  symmetric : ∀ x y : UnitInterval, toFun (x, y) = toFun (y, x)

instance : CoeFun Graphon (fun _ => UnitInterval × UnitInterval → UnitInterval) := ⟨Graphon.toFun⟩

namespace Graphon

def evalEdge {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (W (x u, x v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

end Graphon

def graphonHomIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) (x : V → UnitInterval) : ℝ :=
  ∏ e ∈ H.edgeFinset, W.evalEdge x e

noncomputable def graphonHomDensity {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) : ℝ :=
  ∫ x : V → UnitInterval, graphonHomIntegrand H W x ∂(Measure.pi fun _ => volume)

noncomputable def graphonEdgeDensity (W : Graphon) : ℝ :=
  ∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume)

/-! ### Part 1: Equal-Measure Interval Partition `bin : UnitInterval → Fin n` -/

private noncomputable def bin (n : ℕ) (hn : 0 < n) (x : UnitInterval) : Fin n :=
  ⟨min (n - 1) ⌊(n : ℝ) * (x : ℝ)⌋₊, by omega⟩

private lemma bin_eq_iff (n : ℕ) (hn : 0 < n) (x : UnitInterval) (i : Fin n) :
    bin n hn x = i ↔
      if i.val < n - 1 then
        (i.val : ℝ) / (n : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)
      else
        (i.val : ℝ) / (n : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hnx0 : (0 : ℝ) ≤ (n : ℝ) * (x : ℝ) := mul_nonneg hn_pos.le hx0
  split_ifs with hi
  · constructor
    · intro heq
      have hval : min (n - 1) ⌊(n : ℝ) * (x : ℝ)⌋₊ = i.val := congrArg Fin.val heq
      have hfl : ⌊(n : ℝ) * (x : ℝ)⌋₊ = i.val := by omega
      constructor
      · rw [div_le_iff₀ hn_pos, mul_comm]
        have h1 : (⌊(n : ℝ) * (x : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * (x : ℝ) := Nat.floor_le hnx0
        rwa [hfl] at h1
      · rw [lt_div_iff₀ hn_pos, mul_comm]
        have h2 : (n : ℝ) * (x : ℝ) < (⌊(n : ℝ) * (x : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hfl] at h2
        push_cast
        exact h2
    · rintro ⟨hlo, hhi⟩
      have hlo' : (i.val : ℝ) ≤ (n : ℝ) * (x : ℝ) := by
        have h1 := (div_le_iff₀ hn_pos).mp hlo; linarith
      have hhi' : (n : ℝ) * (x : ℝ) < (i.val : ℝ) + 1 := by
        have h1 := (lt_div_iff₀ hn_pos).mp hhi; push_cast at h1; linarith
      have hfl : ⌊(n : ℝ) * (x : ℝ)⌋₊ = i.val :=
        (Nat.floor_eq_iff hnx0).mpr ⟨hlo', hhi'⟩
      apply Fin.ext
      dsimp only [bin]
      omega
  · have hi_last : i.val = n - 1 := by omega
    constructor
    · intro heq
      have hval : min (n - 1) ⌊(n : ℝ) * (x : ℝ)⌋₊ = i.val := congrArg Fin.val heq
      have hge : i.val ≤ ⌊(n : ℝ) * (x : ℝ)⌋₊ := by omega
      refine ⟨?_, hx1⟩
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact (Nat.cast_le.mpr hge).trans (Nat.floor_le hnx0)
    · rintro ⟨hlo, _⟩
      have hlo' : (i.val : ℝ) ≤ (n : ℝ) * (x : ℝ) := by
        have h1 := (div_le_iff₀ hn_pos).mp hlo; linarith
      have hge : n - 1 ≤ ⌊(n : ℝ) * (x : ℝ)⌋₊ := by
        rw [← hi_last]
        exact Nat.le_floor hlo'
      apply Fin.ext
      dsimp only [bin]
      omega

private lemma measurable_bin (n : ℕ) (hn : 0 < n) : Measurable (bin n hn) := by
  apply measurable_to_countable'
  intro i
  have hpre : bin n hn ⁻¹' {i} =
      Subtype.val ⁻¹' (if i.val < n - 1 then
        Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val + 1 : ℕ) : ℝ) / (n : ℝ))
      else
        Set.Icc ((i.val : ℝ) / (n : ℝ)) 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, bin_eq_iff]
    split_ifs <;> rfl
  rw [hpre]
  split_ifs
  · exact measurableSet_Ico.preimage measurable_subtype_coe
  · exact measurableSet_Icc.preimage measurable_subtype_coe

private lemma volume_preimage_bin (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (volume : Measure UnitInterval) (bin n hn ⁻¹' {i}) = ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [unitInterval.volume_apply]
  by_cases hi : i.val < n - 1
  · have himg : Subtype.val '' (bin n hn ⁻¹' {i}) =
        Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h := (bin_eq_iff n hn x i).mp hx
        simp only [hi, ↓reduceIte] at h
        exact h
      · rintro ⟨hlo, hhi⟩
        have hr0 : (0 : ℝ) ≤ r := le_trans (by positivity) hlo
        have hr1 : r ≤ 1 := by
          have hle : ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn_pos]
            exact_mod_cast (by omega : i.val + 1 ≤ n)
          exact hhi.le.trans hle
        refine ⟨⟨r, hr0, hr1⟩, ?_, rfl⟩
        change bin n hn ⟨r, hr0, hr1⟩ = i
        rw [bin_eq_iff]
        simp only [hi, ↓reduceIte]
        exact ⟨hlo, hhi⟩
    rw [himg, Real.volume_Ico]
    congr 1
    push_cast
    field_simp [hn_pos.ne']
    ring
  · have hi_last : i.val = n - 1 := by omega
    have himg : Subtype.val '' (bin n hn ⁻¹' {i}) =
        Set.Icc ((i.val : ℝ) / (n : ℝ)) 1 := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h := (bin_eq_iff n hn x i).mp hx
        simp only [hi, ↓reduceIte] at h
        exact h
      · rintro ⟨hlo, hhi⟩
        have hr0 : (0 : ℝ) ≤ r := le_trans (by positivity) hlo
        refine ⟨⟨r, hr0, hhi⟩, ?_, rfl⟩
        change bin n hn ⟨r, hr0, hhi⟩ = i
        rw [bin_eq_iff]
        simp only [hi, ↓reduceIte]
        exact ⟨hlo, hhi⟩
    rw [himg, Real.volume_Icc]
    congr 1
    have hn1 : ((i.val : ℝ)) = (n : ℝ) - 1 := by
      rw [hi_last, Nat.cast_sub hn, Nat.cast_one]
    rw [hn1]
    field_simp [hn_pos.ne']
    ring

/-! ### Part 2: Step Graphon and Density Preservation -/

private noncomputable def stepGraphon {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : Graphon where
  toFun p := if G.Adj (bin n hn p.1) (bin n hn p.2) then ⟨1, by norm_num, le_rfl⟩
    else ⟨0, le_rfl, by norm_num⟩
  measurable := by
    let g : Fin n × Fin n → UnitInterval := fun q =>
      if G.Adj q.1 q.2 then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, by norm_num⟩
    have hg : Measurable g := Measurable.of_discrete
    have hφ : Measurable (Prod.map (bin n hn) (bin n hn)) :=
      (measurable_bin n hn).prodMap (measurable_bin n hn)
    exact hg.comp hφ
  symmetric x y := by
    dsimp only
    simp [G.adj_comm]

private lemma graphonEdgeDensity_stepGraphon {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    graphonEdgeDensity (stepGraphon hn G) = OAI.SidorenkoCounterexample.edgeDensity G := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let φ : UnitInterval × UnitInterval → Fin n × Fin n := Prod.map (bin n hn) (bin n hn)
  have hφ : Measurable φ := (measurable_bin n hn).prodMap (measurable_bin n hn)
  let g : Fin n × Fin n → ℝ := fun q => if G.Adj q.1 q.2 then 1 else 0
  have hcomp : ∀ p : UnitInterval × UnitInterval, (stepGraphon hn G p : ℝ) = g (φ p) := by
    intro p
    dsimp only [stepGraphon, g, φ, Prod.map]
    split_ifs <;> rfl
  let μ : Measure (Fin n × Fin n) := Measure.map φ ((volume : Measure UnitInterval).prod volume)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_sing : ∀ q : Fin n × Fin n, μ.real {q} = (1 / (n : ℝ)) ^ 2 := by
    intro q
    rw [measureReal_def, Measure.map_apply hφ (MeasurableSet.singleton q)]
    have hpre : φ ⁻¹' {q} = (bin n hn ⁻¹' {q.1}) ×ˢ (bin n hn ⁻¹' {q.2}) := by
      ext ⟨x, y⟩
      simp [φ, Prod.ext_iff]
    rw [hpre, Measure.prod_prod, volume_preimage_bin, volume_preimage_bin,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), sq]
  have hint : Integrable g μ :=
    Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun q => by dsimp only [g]; split_ifs <;> norm_num)
  have h1 : graphonEdgeDensity (stepGraphon hn G) = ∫ q : Fin n × Fin n, g q ∂μ := by
    unfold graphonEdgeDensity
    simp_rw [hcomp]
    rw [← integral_map hφ.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
  rw [h1, integral_fintype hint]
  simp_rw [hμ_sing, smul_eq_mul, ← Finset.mul_sum]
  have hsum_adj : (∑ q : Fin n × Fin n, g q) = 2 * (Nat.card G.edgeSet : ℝ) := by
    have hsum_nat : (∑ q : Fin n × Fin n, if G.Adj q.1 q.2 then (1 : ℕ) else 0) =
        2 * G.edgeFinset.card := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ v : Fin n, (∑ w : Fin n, if G.Adj v w then (1 : ℕ) else 0) = G.degree v := by
        intro v
        rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hrow]
      exact G.sum_degrees_eq_twice_card_edges
    have hcard_edge : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      simp [SimpleGraph.edgeFinset]
    have hcast : (∑ q : Fin n × Fin n, g q) =
        ((∑ q : Fin n × Fin n, if G.Adj q.1 q.2 then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hsum_nat, hcard_edge]
    push_cast
    rfl
  rw [hsum_adj]
  unfold OAI.SidorenkoCounterexample.edgeDensity
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  field_simp [hn_pos.ne']

private lemma graphonHomDensity_stepGraphon {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    graphonHomDensity F (stepGraphon hn G) = OAI.SidorenkoCounterexample.homDensity F G := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let φ : (V → UnitInterval) → (V → Fin n) := fun x v => bin n hn (x v)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun v => (measurable_bin n hn).comp (measurable_pi_apply v)
  let g : (V → Fin n) → ℝ := fun ψ =>
    if ∀ u v, F.Adj u v → G.Adj (ψ u) (ψ v) then 1 else 0
  have hcomp : ∀ x : V → UnitInterval, graphonHomIntegrand F (stepGraphon hn G) x = g (φ x) := by
    intro x
    unfold graphonHomIntegrand
    dsimp only [g, φ]
    have hterm : ∀ e ∈ F.edgeFinset,
        (stepGraphon hn G).evalEdge x e =
          if Sym2.lift ⟨fun u v => G.Adj (bin n hn (x u)) (bin n hn (x v)),
            fun u v => by simp [G.adj_comm]⟩ e then (1 : ℝ) else 0 := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        dsimp only [Graphon.evalEdge, stepGraphon, Sym2.lift_mk]
        by_cases h : G.Adj (bin n hn (x u)) (bin n hn (x v)) <;> simp [h]
    rw [Finset.prod_congr rfl hterm]
    split_ifs with hhom
    · apply Finset.prod_eq_one
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        simp [hhom u v he]
    · push Not at hhom
      obtain ⟨u, v, huv, hnot⟩ := hhom
      apply Finset.prod_eq_zero (i := s(u, v))
      · exact SimpleGraph.mem_edgeFinset.mpr huv
      · simp [hnot]
  let ν : Measure (V → Fin n) := Measure.map φ (Measure.pi fun _ : V => (volume : Measure UnitInterval))
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_sing : ∀ ψ : V → Fin n, ν.real {ψ} = (1 / (n : ℝ)) ^ Fintype.card V := by
    intro ψ
    rw [measureReal_def, Measure.map_apply hφ (MeasurableSet.singleton ψ)]
    have hpre : φ ⁻¹' {ψ} = Set.univ.pi (fun v : V => bin n hn ⁻¹' {ψ v}) := by
      ext x
      simp [φ, funext_iff]
    rw [hpre, Measure.pi_pi]
    simp_rw [volume_preimage_bin]
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hint : Integrable g ν :=
    Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ψ => by dsimp only [g]; split_ifs <;> norm_num)
  have h1 : graphonHomDensity F (stepGraphon hn G) = ∫ ψ : V → Fin n, g ψ ∂ν := by
    unfold graphonHomDensity
    simp_rw [hcomp]
    rw [← integral_map hφ.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
  rw [h1, integral_fintype hint]
  simp_rw [hν_sing, smul_eq_mul, ← Finset.mul_sum]
  have hsum_hom : (∑ ψ : V → Fin n, g ψ) = (OAI.SidorenkoCounterexample.homCount F G : ℝ) := by
    unfold OAI.SidorenkoCounterexample.homCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only [g]
    rw [Finset.sum_boole]
  rw [hsum_hom]
  unfold OAI.SidorenkoCounterexample.homDensity
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [one_div_pow, one_div_mul_eq_div]

/-! ### Part 3: Properties of the Counterexample Pattern `H` and Final Refutation -/

private lemma oai_H_edgeFinset_card : OAI.SidorenkoCounterexample.H.edgeFinset.card = 66 := by
  have hfaces3 : ∀ j : Fin 22, (OAI.SidorenkoCounterexample.faces j).card = 3 := by decide
  have h2e : 2 * OAI.SidorenkoCounterexample.H.edgeFinset.card =
      ∑ v : OAI.SidorenkoCounterexample.PatternVertex, OAI.SidorenkoCounterexample.H.degree v :=
    OAI.SidorenkoCounterexample.H.sum_degrees_eq_twice_card_edges.symm
  have hdeg_r : ∀ j : Fin 22,
      OAI.SidorenkoCounterexample.H.degree (Sum.inr j) = 3 := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hfaces3 j]
    refine Finset.card_bij (fun v _ => match v with | Sum.inl i => i | Sum.inr _ => ⟨0, by omega⟩)
      ?_ ?_ ?_
    · intro v hv
      simp only [SimpleGraph.mem_neighborFinset] at hv
      cases v with
      | inl i => exact hv
      | inr _ => exact False.elim hv
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
      cases v₁ with
      | inl i₁ =>
        cases v₂ with
        | inl i₂ => congr 1
        | inr _ => exact False.elim hv₂
      | inr _ => exact False.elim hv₁
    · intro i hi
      exact ⟨Sum.inl i, (SimpleGraph.mem_neighborFinset _ _ _).mpr hi, rfl⟩
  have hsum_lr :
      (∑ i : Fin 13, OAI.SidorenkoCounterexample.H.degree (Sum.inl i)) =
      (∑ j : Fin 22, OAI.SidorenkoCounterexample.H.degree (Sum.inr j)) := by
    have hL : ∀ i : Fin 13, OAI.SidorenkoCounterexample.H.degree (Sum.inl i) =
        ∑ j : Fin 22, if i ∈ OAI.SidorenkoCounterexample.faces j then 1 else 0 := by
      intro i
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun v _ => match v with | Sum.inr j => j | Sum.inl _ => ⟨0, by omega⟩)
        ?_ ?_ ?_
      · intro v hv
        simp only [SimpleGraph.mem_neighborFinset] at hv
        cases v with
        | inl _ => exact False.elim hv
        | inr j => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
        cases v₁ with
        | inl _ => exact False.elim hv₁
        | inr j₁ =>
          cases v₂ with
          | inl _ => exact False.elim hv₂
          | inr j₂ => congr 1
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hj, rfl⟩
    have hR : ∀ j : Fin 22, OAI.SidorenkoCounterexample.H.degree (Sum.inr j) =
        ∑ i : Fin 13, if i ∈ OAI.SidorenkoCounterexample.faces j then 1 else 0 := by
      intro j
      rw [hdeg_r j, ← hfaces3 j, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp
    simp_rw [hL, hR]
    exact Finset.sum_comm
  rw [Fintype.sum_sum_type, hsum_lr] at h2e
  simp_rw [hdeg_r] at h2e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2e
  omega

/-- Certified refutation of `SidorenkoConjecture.sidorenko_conjecture_graphon`:
there exist a finite bipartite simple graph `H` and a graphon `W` on `[0, 1]` such that
`graphonHomDensity H W < (graphonEdgeDensity W) ^ H.edgeFinset.card`. -/
theorem sidorenko_conjecture_graphon :
    ¬ ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.IsBipartite →
      ∀ (W : Graphon),
        (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  intro hall
  obtain ⟨n, hn, G, _hG, hgap⟩ := OAI.SidorenkoCounterexample.main
  let H' : SimpleGraph (ULift OAI.SidorenkoCounterexample.PatternVertex) :=
    OAI.SidorenkoCounterexample.H.comap ULift.down
  have hbip : H'.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => match v.down with | Sum.inl _ => 0 | Sum.inr _ => 1) ?_⟩
    intro u v huv
    cases hu : u.down <;> cases hv : v.down
    · exfalso; change OAI.SidorenkoCounterexample.H.Adj u.down v.down at huv
      rw [hu, hv] at huv; exact huv
    · dsimp only; decide
    · dsimp only; decide
    · exfalso; change OAI.SidorenkoCounterexample.H.Adj u.down v.down at huv
      rw [hu, hv] at huv; exact huv
  have hcard_edges : H'.edgeFinset.card = 66 := by
    have hiso : H' ≃g OAI.SidorenkoCounterexample.H :=
      { toEquiv := Equiv.ulift
        map_rel_iff' := Iff.rfl }
    have hbij : H'.edgeFinset.card = OAI.SidorenkoCounterexample.H.edgeFinset.card := by
      refine Finset.card_bij (fun e _ => e.map ULift.down) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact he
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective ULift.down_injective heq
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          refine ⟨s(ULift.up u, ULift.up v), ?_, by simp⟩
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact he
    rw [hbij, oai_H_edgeFinset_card]
  have hhom_eq : OAI.SidorenkoCounterexample.homDensity H' G =
      OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.H G := by
    unfold OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.homCount
    have hcount : Nat.card {f : ULift OAI.SidorenkoCounterexample.PatternVertex → Fin n //
          ∀ u v, H'.Adj u v → G.Adj (f u) (f v)} =
        Nat.card {f : OAI.SidorenkoCounterexample.PatternVertex → Fin n //
          ∀ u v, OAI.SidorenkoCounterexample.H.Adj u v → G.Adj (f u) (f v)} := by
      apply Nat.card_congr
      refine
        { toFun := fun ⟨f, hf⟩ => ⟨fun x => f (ULift.up x), fun u v huv => hf (ULift.up u) (ULift.up v) huv⟩
          invFun := fun ⟨f, hf⟩ => ⟨fun x => f x.down, fun u v huv => hf u.down v.down huv⟩
          left_inv := fun ⟨f, _⟩ => by ext ⟨x⟩; rfl
          right_inv := fun ⟨f, _⟩ => by ext x; rfl }
    have hvcard : Nat.card (ULift OAI.SidorenkoCounterexample.PatternVertex) =
        Nat.card OAI.SidorenkoCounterexample.PatternVertex :=
      Nat.card_congr Equiv.ulift
    rw [hcount, hvcard]
  have hspec := hall H' hbip (stepGraphon hn G)
  rw [graphonEdgeDensity_stepGraphon, graphonHomDensity_stepGraphon, hcard_edges, hhom_eq] at hspec
  exact not_lt_of_ge hspec hgap

#print axioms sidorenko_conjecture_graphon

end LeanHarvest.SidorenkoGraphonBridge
