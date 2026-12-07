import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Erdős Problem 593 Variants — Obligatory Hypergraphs and Bipartite Graphs

Self-contained pure-Mathlib proofs of three `research solved` variants in
`FormalConjectures/ErdosProblems/593.lean`:

1. `Erdos593.erdos_593.variants.common_pair_not_obligatory`:
   The 3-uniform hypergraph `commonPair` (`{0,1,2}`, `{0,1,3}`) is not obligatory, witnessed by
   the linear 3-uniform triangle hypergraph on pairs of `Set (Set (ℕ × ℕ))` whose chromatic
   cardinal exceeds `ℵ₀` by an Erdős–Rado tree argument.
2. `Erdos593.erdos_593.variants.two_colorable_implies_obligatory`:
   Not every finite 2-colorable 3-uniform hypergraph is obligatory (immediate from `commonPair`).
3. `Erdos593.erdos_593.variants.graph_case_bipartite_obligatory`:
   Erdős–Galvin–Hajnal [EGH75] / Erdős–Hajnal (1966): every graph with `ℵ₀ < G.chromaticCardinal`
   contains every finite bipartite graph `F`.
-/

open Cardinal Set SimpleGraph

/-! ### Verbatim `FormalConjecturesForMathlib` definitions -/

namespace Hypergraph

/-- Every edge has exactly `k` vertices. -/
def IsUniform {V : Type*} (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H.edgeSet, e.encard = k

/-- A weak proper coloring gives two vertices different colors in every edge. -/
def IsProperColoring {V C : Type*} (H : Hypergraph V) (f : V → C) : Prop :=
  ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, f u ≠ f v

/-- A weak proper coloring using at most `n` colors. -/
def IsNColorable {V : Type*} (H : Hypergraph V) (n : ℕ) : Prop :=
  ∃ f : V → Fin n, H.IsProperColoring f

/-- A family of finite edges on an explicit vertex set, retaining isolated vertices. -/
def ofEdgeFamily {V : Type*} (F : Set (Finset V)) (S : Set V)
    (h : ∀ e ∈ F, (e : Set V) ⊆ S) : Hypergraph V where
  vertexSet := S
  edgeSet := {e | ∃ a ∈ F, (a : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨a, ha, rfl⟩
    exact h a ha

@[simp]
theorem mem_edgeSet_ofEdgeFamily {V : Type*} {F : Set (Finset V)} {S : Set V}
    {h : ∀ e ∈ F, (e : Set V) ⊆ S} {e : Finset V} :
    (e : Set V) ∈ (ofEdgeFamily F S h).edgeSet ↔ e ∈ F := by
  simp [ofEdgeFamily]

@[simp]
theorem isUniform_ofEdgeFamily_iff {V : Type*} {F : Set (Finset V)} {S : Set V}
    {h : ∀ e ∈ F, (e : Set V) ⊆ S} {k : ℕ} :
    (ofEdgeFamily F S h).IsUniform k ↔ ∀ e ∈ F, e.card = k := by
  simp [IsUniform, ofEdgeFamily]

@[simp]
theorem isProperColoring_ofEdgeFamily_iff {V C : Type*} {F : Set (Finset V)}
    {S : Set V} {h : ∀ e ∈ F, (e : Set V) ⊆ S} {f : V → C} :
    (ofEdgeFamily F S h).IsProperColoring f ↔
      ∀ e ∈ F, ∃ u ∈ e, ∃ v ∈ e, f u ≠ f v := by
  simp [IsProperColoring, ofEdgeFamily]

theorem isProperColoring_of_injective {V C : Type*} {H : Hypergraph V}
    (hH : ∀ e ∈ H.edgeSet, 2 ≤ e.encard) {f : V → C}
    (hf : Function.Injective f) : H.IsProperColoring f := by
  intro e he
  obtain ⟨u, v, hu, hv, huv⟩ := Set.one_lt_encard_iff.mp
    (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (hH e he))
  exact ⟨u, hu, v, hv, fun h ↦ huv (hf h)⟩

theorem IsUniform.isProperColoring_of_injective {V C : Type*} {H : Hypergraph V}
    {k : ℕ} (hH : H.IsUniform k) (hk : 2 ≤ k) {f : V → C}
    (hf : Function.Injective f) : H.IsProperColoring f := by
  apply Hypergraph.isProperColoring_of_injective ?_ hf
  intro e he
  rw [hH e he]
  exact_mod_cast hk

end Hypergraph

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

end Finset

/-- A uniform Mathlib hypergraph whose vertex set is the entire ambient type. -/
structure UniformHypergraph (V : Type*) (k : ℕ) extends Hypergraph V where
  vertexSet_eq_univ : vertexSet = Set.univ
  uniform : toHypergraph.IsUniform k

namespace UniformHypergraph

variable {k : ℕ}

def ofFinset {V : Type*} (H : Finset (Finset V)) (hH : H.IsUniform k) :
    UniformHypergraph V k where
  toHypergraph := Hypergraph.ofEdgeFamily (H : Set (Finset V)) Set.univ
    (fun _ _ ↦ Set.subset_univ _)
  vertexSet_eq_univ := rfl
  uniform := Hypergraph.isUniform_ofEdgeFamily_iff.mpr hH

abbrev IsProperColoring {V : Type*} (H : UniformHypergraph V k) {C : Type*}
    (f : V → C) : Prop :=
  H.toHypergraph.IsProperColoring f

theorem isProperColoring_of_injective {V C : Type*} (H : UniformHypergraph V k)
    (hk : 2 ≤ k) {f : V → C} (hf : Function.Injective f) : H.IsProperColoring f :=
  H.uniform.isProperColoring_of_injective hk hf

theorem isProperColoring_ofFinset_iff {V C : Type*} (H : Finset (Finset V))
    (hH : H.IsUniform k) (f : V → C) :
    (ofFinset H hH).IsProperColoring f ↔ H.IsProperHypergraphColoring f := by
  exact Hypergraph.isProperColoring_ofEdgeFamily_iff (h := fun _ _ ↦ Set.subset_univ _)

noncomputable def chromaticCardinal.{u} {V : Type u} (H : UniformHypergraph V k) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ (C : Type u), #C = κ ∧ ∃ f : V → C, H.IsProperColoring f}

def Appears {W V : Type*} (F : UniformHypergraph W k)
    (H : UniformHypergraph V k) : Prop :=
  ∃ φ : W → V, Function.Injective φ ∧
    (F.toHypergraph.image φ).edgeSet ⊆ H.edgeSet

abbrev IsNColorable {V : Type*} (F : UniformHypergraph V k) (n : ℕ) : Prop :=
  F.toHypergraph.IsNColorable n

def IsObligatory.{u} {W : Type u} [Fintype W] (F : UniformHypergraph W k) : Prop :=
  ∀ (V : Type u) [DecidableEq V] (H : UniformHypergraph V k),
    ℵ₀ < H.chromaticCardinal → F.Appears H

end UniformHypergraph

namespace SimpleGraph

noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

/-! ### Part 1: Linear 3-uniform hypergraph with `χ > ℵ₀` (Erdős–Rado triangle hypergraph) -/

namespace Erdos593Proof

section TriangleHypergraph

private abbrev GroundX : Type := Set (Set (ℕ × ℕ))

private abbrev ltX (x y : GroundX) : Prop := WellOrderingRel x y

private lemma ltX_irrefl (x : GroundX) : ¬ ltX x x :=
  irrefl_of WellOrderingRel x

private lemma ltX_trans {x y z : GroundX} (h1 : ltX x y) (h2 : ltX y z) : ltX x z :=
  trans_of WellOrderingRel h1 h2

private lemma ltX_trich (x y : GroundX) : ltX x y ∨ x = y ∨ ltX y x :=
  trichotomous_of WellOrderingRel x y

private lemma ltX_ne {x y : GroundX} (h : ltX x y) : x ≠ y := by
  rintro rfl; exact ltX_irrefl x h

private lemma ltX_wf : WellFounded ltX :=
  (inferInstance : IsWellOrder GroundX WellOrderingRel).wf

private abbrev PairV : Type := {p : GroundX × GroundX // ltX p.1 p.2}

private def triEdge {a b c : GroundX} (hab : ltX a b) (hbc : ltX b c) : Set PairV :=
  {⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(a, c), ltX_trans hab hbc⟩}

private lemma triEdge_encard {a b c : GroundX} (hab : ltX a b) (hbc : ltX b c) :
    (triEdge hab hbc).encard = 3 := by
  have h12 : (⟨(a, b), hab⟩ : PairV) ≠ ⟨(b, c), hbc⟩ := by
    intro h; exact ltX_ne hab (congrArg (fun p : PairV => p.1.1) h)
  have h13 : (⟨(a, b), hab⟩ : PairV) ≠ ⟨(a, c), ltX_trans hab hbc⟩ := by
    intro h; exact ltX_ne hbc (congrArg (fun p : PairV => p.1.2) h)
  have h23 : (⟨(b, c), hbc⟩ : PairV) ≠ ⟨(a, c), ltX_trans hab hbc⟩ := by
    intro h; exact ltX_ne hab (congrArg (fun p : PairV => p.1.1) h).symm
  unfold triEdge
  rw [Set.encard_insert_of_notMem (by simp [h12, h13]),
      Set.encard_insert_of_notMem (by simp [h23]),
      Set.encard_singleton]
  rfl

private def triHypergraph : UniformHypergraph PairV 3 where
  vertexSet := Set.univ
  edgeSet := {e | ∃ (a b c : GroundX) (hab : ltX a b) (hbc : ltX b c), e = triEdge hab hbc}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _
  vertexSet_eq_univ := rfl
  uniform := by
    rintro e ⟨a, b, c, hab, hbc, rfl⟩
    exact triEdge_encard hab hbc

private lemma triEdge_union_two {a b c : GroundX} (hab : ltX a b) (hbc : ltX b c)
    {u v : PairV} (hu : u ∈ triEdge hab hbc) (hv : v ∈ triEdge hab hbc) (huv : u ≠ v) :
    ({u.1.1, u.1.2, v.1.1, v.1.2} : Set GroundX) = {a, b, c} := by
  simp only [triEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · ext x; simp
  · ext x; simp; tauto
  · ext x; simp; tauto
  · exact absurd rfl huv
  · ext x; simp; tauto
  · ext x; simp; tauto
  · ext x; simp
  · exact absurd rfl huv

private lemma triEdge_eq_of_two_mem {a₁ b₁ c₁ a₂ b₂ c₂ : GroundX}
    (hab₁ : ltX a₁ b₁) (hbc₁ : ltX b₁ c₁) (hab₂ : ltX a₂ b₂) (hbc₂ : ltX b₂ c₂)
    {u v : PairV} (hu₁ : u ∈ triEdge hab₁ hbc₁) (hv₁ : v ∈ triEdge hab₁ hbc₁)
    (hu₂ : u ∈ triEdge hab₂ hbc₂) (hv₂ : v ∈ triEdge hab₂ hbc₂) (huv : u ≠ v) :
    triEdge hab₁ hbc₁ = triEdge hab₂ hbc₂ := by
  have hset : ({a₁, b₁, c₁} : Set GroundX) = {a₂, b₂, c₂} := by
    rw [← triEdge_union_two hab₁ hbc₁ hu₁ hv₁ huv, triEdge_union_two hab₂ hbc₂ hu₂ hv₂ huv]
  have ha₁ : a₁ ∈ ({a₂, b₂, c₂} : Set GroundX) := hset ▸ by simp
  have ha₂ : a₂ ∈ ({a₁, b₁, c₁} : Set GroundX) := hset.symm ▸ by simp
  have ha : a₁ = a₂ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂
    rcases ha₁ with rfl | rfl | rfl
    · rfl
    · rcases ha₂ with h | h | h
      · exact h.symm
      · exact absurd (ltX_trans hab₂ (h ▸ hab₁)) (ltX_irrefl _)
      · exact absurd (ltX_trans hab₂ (ltX_trans hab₁ (h ▸ hbc₁))) (ltX_irrefl _)
    · rcases ha₂ with h | h | h
      · exact h.symm
      · exact absurd (ltX_trans (ltX_trans hab₂ hbc₂) (h ▸ hab₁)) (ltX_irrefl _)
      · exact absurd (ltX_trans (ltX_trans hab₂ hbc₂) (ltX_trans hab₁ (h ▸ hbc₁))) (ltX_irrefl _)
  subst ha
  have hc₁ : c₁ ∈ ({a₁, b₂, c₂} : Set GroundX) := hset ▸ by simp
  have hc₂ : c₂ ∈ ({a₁, b₁, c₁} : Set GroundX) := hset.symm ▸ by simp
  have hc : c₁ = c₂ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂
    rcases hc₁ with h | rfl | rfl
    · exact absurd (h ▸ ltX_trans hab₁ hbc₁) (ltX_irrefl _)
    · rcases hc₂ with h | h | h
      · exact absurd (h ▸ ltX_trans hab₂ hbc₂) (ltX_irrefl _)
      · exact absurd (ltX_trans (h ▸ hbc₁) hbc₂) (ltX_irrefl _)
      · exact h.symm
    · rfl
  subst hc
  have hb₁ : b₁ ∈ ({a₁, b₂, c₁} : Set GroundX) := hset ▸ by simp
  have hb : b₁ = b₂ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁
    rcases hb₁ with h | rfl | h
    · exact absurd (h ▸ hab₁) (ltX_irrefl _)
    · rfl
    · exact absurd (h ▸ hbc₁) (ltX_irrefl _)
  subst hb
  rfl

/-- Erdős–Rado: any `ℕ`-coloring of pairs of `GroundX = Set (Set (ℕ × ℕ))` has a monochromatic
triangle. -/
private lemma exists_monochromatic_triangle (col : PairV → ℕ) :
    ∃ (a b c : GroundX) (hab : ltX a b) (hbc : ltX b c),
      col ⟨(a, b), hab⟩ = col ⟨(b, c), hbc⟩ ∧ col ⟨(b, c), hbc⟩ = col ⟨(a, c), ltX_trans hab hbc⟩ := by
  classical
  by_contra hno
  push Not at hno
  let c : GroundX → GroundX → ℕ := fun x y => if h : ltX x y then col ⟨(x, y), h⟩ else 0
  have hc_tri : ∀ {a b c' : GroundX}, ltX a b → ltX b c' → c a b = c b c' → c b c' ≠ c a c' := by
    intro a b c' hab hbc h1 h2
    have h1' : col ⟨(a, b), hab⟩ = col ⟨(b, c'), hbc⟩ := by
      simpa [c, hab, hbc] using h1
    have h2' : col ⟨(b, c'), hbc⟩ = col ⟨(a, c'), ltX_trans hab hbc⟩ := by
      simpa [c, hbc, ltX_trans hab hbc] using h2
    exact hno a b c' hab hbc h1' h2'
  -- Define ancestor relation P(z, y) by well-founded recursion on z.
  let P : GroundX → GroundX → Prop :=
    ltX_wf.fix (C := fun _ => GroundX → Prop) fun z ih y =>
      ltX z y ∧ ∀ w (hwz : ltX w z), ih w hwz z → ih w hwz y ∧ c w z = c w y
  have hP_def : ∀ z y, P z y ↔
      ltX z y ∧ ∀ w, ltX w z → P w z → P w y ∧ c w z = c w y := by
    intro z y
    change ltX_wf.fix (C := fun _ => GroundX → Prop) _ z y ↔ _
    rw [WellFounded.fix_eq]
  have hP_lt : ∀ {z y}, P z y → ltX z y := fun h => ((hP_def _ _).mp h).1
  have hP_step : ∀ {w z y}, P w z → P z y → P w y ∧ c w z = c w y := by
    intro w z y hwz hzy
    exact ((hP_def z y).mp hzy).2 w (hP_lt hwz) hwz
  have hP_lin : ∀ u v y, P u y → P v y → ltX u v → P u v := by
    intro u
    refine ltX_wf.induction (C := fun u => ∀ v y, P u y → P v y → ltX u v → P u v) u ?_
    intro u ih v y huy hvy huv
    rw [hP_def]
    refine ⟨huv, fun w hwu hwuP => ?_⟩
    have ⟨hwy, hcu⟩ := hP_step hwuP huy
    have hwv : P w v := ih w hwu v y hwy hvy (ltX_trans hwu huv)
    have ⟨_, hcv⟩ := hP_step hwv hvy
    exact ⟨hwv, hcu.trans hcv.symm⟩
  have hc_inj : ∀ {z₁ z₂ y}, P z₁ y → P z₂ y → c z₁ y = c z₂ y → z₁ = z₂ := by
    intro z₁ z₂ y h1 h2 heq
    rcases ltX_trich z₁ z₂ with hlt | rfl | hgt
    · have h12 : P z₁ z₂ := hP_lin z₁ z₂ y h1 h2 hlt
      have ⟨_, hce⟩ := hP_step h12 h2
      exact absurd heq.symm (hc_tri hlt (hP_lt h2) (hce.trans heq))
    · rfl
    · have h21 : P z₂ z₁ := hP_lin z₂ z₁ y h2 h1 hgt
      have ⟨_, hce⟩ := hP_step h21 h1
      exact absurd heq (hc_tri hgt (hP_lt h1) (hce.trans heq.symm))
  -- Code each y ∈ GroundX by the ordered-color relation on its ancestors.
  let Φ : GroundX → Set (ℕ × ℕ) := fun y =>
    {p | ∃ z₁ z₂, P z₁ y ∧ P z₂ y ∧ (ltX z₁ z₂ ∨ z₁ = z₂) ∧ c z₁ y = p.1 ∧ c z₂ y = p.2}
  have hΦ_inj : Function.Injective Φ := by
    intro y₁ y₂ hΦeq
    suffices hnotlt : ∀ x₁ x₂, Φ x₁ = Φ x₂ → ¬ ltX x₁ x₂ by
      rcases ltX_trich y₁ y₂ with h | h | h
      · exact absurd h (hnotlt y₁ y₂ hΦeq)
      · exact h
      · exact absurd h (hnotlt y₂ y₁ hΦeq.symm)
    intro x₁ x₂ hEq hlt12
    -- Prove by WF induction on z that every ancestor of x₁ is an ancestor of x₂ with the same color.
    have hanc : ∀ z, P z x₁ → P z x₂ ∧ c z x₂ = c z x₁ := by
      intro z
      refine ltX_wf.induction (C := fun z => P z x₁ → P z x₂ ∧ c z x₂ = c z x₁) z ?_
      intro z ih hzx1
      have hmem1 : (c z x₁, c z x₁) ∈ Φ x₁ := ⟨z, z, hzx1, hzx1, Or.inr rfl, rfl, rfl⟩
      have hmem2 : (c z x₁, c z x₁) ∈ Φ x₂ := hEq ▸ hmem1
      rcases hmem2 with ⟨z', _, hz'x2, _, _, hcz', _⟩
      -- Every ancestor of z is an ancestor of z' with the same color.
      have hfwd : ∀ w, ltX w z → P w z → P w z' ∧ c w z = c w z' := by
        intro w hwz hwzP
        have ⟨hwx1, hcw1⟩ := hP_step hwzP hzx1
        have ⟨hwx2, hcw2⟩ := ih w hwz hwx1
        have hp1 : (c w x₁, c z x₁) ∈ Φ x₁ := ⟨w, z, hwx1, hzx1, Or.inl hwz, rfl, rfl⟩
        have hp2 : (c w x₁, c z x₁) ∈ Φ x₂ := hEq ▸ hp1
        rcases hp2 with ⟨u, v, hux2, hvx2, huv, hcu, hcv⟩
        have huw : u = w := hc_inj hux2 hwx2 (hcu.trans hcw2.symm)
        have hvz' : v = z' := hc_inj hvx2 hz'x2 (hcv.trans hcz'.symm)
        rcases huw with rfl
        rcases hvz' with rfl
        have hwz'_lt : ltX u v := by
          rcases huv with hlt | rfl
          · exact hlt
          · have : u = z := hc_inj hwx1 hzx1 (hcw2.symm.trans hcz')
            exact absurd (this ▸ hwz) (ltX_irrefl _)
        have hwz'P : P u v := hP_lin u v x₂ hwx2 hz'x2 hwz'_lt
        have ⟨_, hcwz'⟩ := hP_step hwz'P hz'x2
        exact ⟨hwz'P, hcw1.trans (hcw2.symm.trans hcwz'.symm)⟩
      -- Every ancestor of z' is an ancestor of z with the same color.
      have hbwd : ∀ w', ltX w' z' → P w' z' → P w' z ∧ c w' z' = c w' z := by
        intro w' hw'z' hw'z'P
        have ⟨hw'x2, hcw'2⟩ := hP_step hw'z'P hz'x2
        have hp2 : (c w' x₂, c z' x₂) ∈ Φ x₂ := ⟨w', z', hw'x2, hz'x2, Or.inl hw'z', rfl, rfl⟩
        have hp1 : (c w' x₂, c z' x₂) ∈ Φ x₁ := hEq.symm ▸ hp2
        rcases hp1 with ⟨u, v, hux1, hvx1, huv, hcu, hcv⟩
        have hvz : v = z := hc_inj hvx1 hzx1 (hcv.trans hcz')
        rcases hvz with rfl
        have huz_lt : ltX u v := by
          rcases huv with hlt | rfl
          · exact hlt
          · have : w' = z' := hc_inj hw'x2 hz'x2 (hcu.symm.trans hcz'.symm)
            exact absurd (this ▸ hw'z') (ltX_irrefl _)
        have ⟨hux2, hcu2⟩ := ih u huz_lt hux1
        have huw' : u = w' := hc_inj hux2 hw'x2 (hcu2.trans hcu)
        rcases huw' with rfl
        have hw'zP : P u v := hP_lin u v x₁ hux1 hzx1 huz_lt
        have ⟨_, hcw'z⟩ := hP_step hw'zP hzx1
        exact ⟨hw'zP, hcw'2.trans (hcu.symm.trans hcw'z.symm)⟩
      -- Conclude z = z'.
      have hzz' : z = z' := by
        rcases ltX_trich z z' with hlt | rfl | hgt
        · have hPzz' : P z z' := (hP_def z z').mpr ⟨hlt, hfwd⟩
          exact absurd (hP_lt (hbwd z hlt hPzz').1) (ltX_irrefl z)
        · rfl
        · have hPz'z : P z' z := (hP_def z' z).mpr ⟨hgt, hbwd⟩
          exact absurd (hP_lt (hfwd z' hgt hPz'z).1) (ltX_irrefl z')
      subst hzz'
      exact ⟨hz'x2, hcz'⟩
    -- Now P x₁ x₂ holds by definition!
    have hPx1x2 : P x₁ x₂ := (hP_def x₁ x₂).mpr ⟨hlt12, fun w _ hwx1 => by
      have ⟨hwx2, hcw⟩ := hanc w hwx1
      exact ⟨hwx2, hcw.symm⟩⟩
    have hm2 : (c x₁ x₂, c x₁ x₂) ∈ Φ x₂ := ⟨x₁, x₁, hPx1x2, hPx1x2, Or.inr rfl, rfl, rfl⟩
    have hm1 : (c x₁ x₂, c x₁ x₂) ∈ Φ x₁ := hEq.symm ▸ hm2
    rcases hm1 with ⟨z, _, hzx1, _, _, hcz, _⟩
    have ⟨hzx2, hcz2⟩ := hanc z hzx1
    have hzx : z = x₁ := hc_inj hzx2 hPx1x2 (hcz2.trans hcz)
    subst hzx
    exact ltX_irrefl z (hP_lt hzx1)
  -- Contradicts Cantor's theorem: no injection Set (Set (ℕ × ℕ)) → Set (ℕ × ℕ).
  exact Function.cantor_injective Φ hΦ_inj

private lemma aleph0_lt_triHypergraph_chromaticCardinal :
    ℵ₀ < triHypergraph.chromaticCardinal := by
  by_contra hle
  push Not at hle
  let S : Set Cardinal.{0} :=
    {κ : Cardinal.{0} | ∃ (C : Type), #C = κ ∧ ∃ f : PairV → C, triHypergraph.IsProperColoring f}
  have hSne : S.Nonempty :=
    ⟨#PairV, PairV, rfl, id, triHypergraph.isProperColoring_of_injective (by decide) Function.injective_id⟩
  have hmem : sInf S ∈ S := csInf_mem hSne
  rcases hmem with ⟨C, hCeq, f, hf⟩
  have hCle : #C ≤ #ℕ := by
    rw [hCeq, Cardinal.mk_nat]
    exact hle
  obtain ⟨e⟩ := (Cardinal.le_def C ℕ).mp hCle
  obtain ⟨a, b, c, hab, hbc, h1, h2⟩ := exists_monochromatic_triangle (e ∘ f)
  have he : triEdge hab hbc ∈ triHypergraph.toHypergraph.edgeSet := ⟨a, b, c, hab, hbc, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hf _ he
  have huv' : (e ∘ f) u ≠ (e ∘ f) v := fun h => huv (e.injective h)
  simp only [triEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact huv' rfl
  · exact huv' h1
  · exact huv' (h1.trans h2)
  · exact huv' h1.symm
  · exact huv' rfl
  · exact huv' h2
  · exact huv' (h1.trans h2).symm
  · exact huv' h2.symm
  · exact huv' rfl

end TriangleHypergraph

/-! ### Part 2: Erdős–Galvin–Hajnal — graphs with `χ > ℵ₀` contain every finite bipartite graph -/

section BipartiteObligatory

universe u

private lemma card_finset_subset_le {V : Type u} (T : Set V) :
    #{A : Finset V // (A : Set V) ⊆ T} ≤ max #T ℵ₀ := by
  classical
  let f : {A : Finset V // (A : Set V) ⊆ T} → Finset T := fun A =>
    A.1.attach.image fun x => ⟨x.1, A.2 x.2⟩
  have hf : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hmem : (⟨x, A.2 hx⟩ : T) ∈ f A := by
        simp [f, hx]
      rw [h] at hmem
      simp only [f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      have : y = x := congrArg Subtype.val hyx
      exact this ▸ hy
    · intro hx
      have hmem : (⟨x, B.2 hx⟩ : T) ∈ f B := by
        simp [f, hx]
      rw [← h] at hmem
      simp only [f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      have : y = x := congrArg Subtype.val hyx
      exact this ▸ hy
  calc #{A : Finset V // (A : Set V) ⊆ T}
      ≤ #(Finset T) := Cardinal.mk_le_of_injective hf
    _ ≤ max #T ℵ₀ := by
        by_cases hT : #T < ℵ₀
        · have : Finite T := Cardinal.lt_aleph0_iff_finite.mp hT
          have : Fintype T := Fintype.ofFinite T
          exact (Cardinal.lt_aleph0_of_finite (Finset T)).le.trans (le_max_right _ _)
        · push Not at hT
          have : Infinite T := Cardinal.infinite_iff.mpr hT
          rw [Cardinal.mk_finset_of_infinite]
          exact le_max_left _ _

/-- Core Erdős–Hajnal theorem: if every `m`-subset (`m ≥ 1`) of vertices in `G` has only finitely
many common neighbors, then `G` admits a proper `ℕ`-coloring (`ULift.{u} ℕ`). -/
private lemma exists_nat_coloring_of_finite_common_nbrs (m : ℕ) (hm : 1 ≤ m) :
    ∀ (κ : Cardinal.{u}) (V : Type u) (G : SimpleGraph V),
      #V = κ →
      (∀ A : Finset V, A.card = m → {v : V | ∀ a ∈ A, G.Adj a v}.Finite) →
      Nonempty (G.Coloring (ULift.{u} ℕ)) := by
  intro κ
  refine WellFoundedLT.induction
    (motive := fun κ => ∀ (V : Type u) (G : SimpleGraph V), #V = κ →
      (∀ A : Finset V, A.card = m → {v : V | ∀ a ∈ A, G.Adj a v}.Finite) →
      Nonempty (G.Coloring (ULift.{u} ℕ))) κ ?_
  intro κ ih V G hV hfin
  by_cases hκ : κ ≤ ℵ₀
  · have hle : #V ≤ #(ULift.{u} ℕ) := by
      rw [hV, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact hκ
    obtain ⟨f⟩ := (Cardinal.le_def V (ULift.{u} ℕ)).mp hle
    exact ⟨SimpleGraph.Coloring.mk f (fun h => f.injective.ne (G.ne_of_adj h))⟩
  · push Not at hκ
    -- Closure under taking common neighbors of m-element subsets.
    let step : Set V → Set V := fun T =>
      T ∪ ⋃ (A : Finset V) (_ : (A : Set V) ⊆ T ∧ A.card = m), {v : V | ∀ a ∈ A, G.Adj a v}
    have hstep_sub : ∀ T, T ⊆ step T := fun T => Set.subset_union_left
    have hstep_mono : Monotone step := by
      intro S T hST x hx
      rcases hx with hx | hx
      · exact Or.inl (hST hx)
      · simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨A, ⟨hAS, hAc⟩, hv⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨⟨hAS.trans hST, hAc⟩, hv⟩⟩)
    have hstep_card : ∀ T : Set V, #(step T) ≤ max #T ℵ₀ := by
      intro T
      let U : Set V := ⋃ (A : {A : Finset V // (A : Set V) ⊆ T ∧ A.card = m}),
        {v : V | ∀ a ∈ A.1, G.Adj a v}
      have hsub : step T ⊆ T ∪ U := by
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · simp only [Set.mem_iUnion] at hx
          rcases hx with ⟨A, hA, hv⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hv⟩)
      have hUcard : #U ≤ max #T ℵ₀ := by
        have hidx : #{A : Finset V // (A : Set V) ⊆ T ∧ A.card = m} ≤ max #T ℵ₀ := by
          have hinj : Function.Injective
              (fun A : {A : Finset V // (A : Set V) ⊆ T ∧ A.card = m} =>
                (⟨A.1, A.2.1⟩ : {A : Finset V // (A : Set V) ⊆ T})) := by
            intro a b h
            exact Subtype.ext (congrArg (fun x : {A : Finset V // (A : Set V) ⊆ T} => x.1) h)
          exact (Cardinal.mk_le_of_injective hinj).trans (card_finset_subset_le T)
        calc #U
            ≤ Cardinal.sum (fun A : {A : Finset V // (A : Set V) ⊆ T ∧ A.card = m} =>
                #{v : V | ∀ a ∈ A.1, G.Adj a v}) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : {A : Finset V // (A : Set V) ⊆ T ∧ A.card = m} => (ℵ₀ : Cardinal.{u})) := by
              refine Cardinal.sum_le_sum _ _ fun A => ?_
              exact (Cardinal.lt_aleph0_iff_set_finite.mpr (hfin A.1 A.2.2)).le
          _ = #{A : Finset V // (A : Set V) ⊆ T ∧ A.card = m} * ℵ₀ := by
              simp [Cardinal.sum_const]
          _ ≤ max #T ℵ₀ * ℵ₀ := mul_le_mul_left hidx ℵ₀
          _ = max #T ℵ₀ := Cardinal.mul_eq_left (le_max_right _ _) (le_max_right _ _) Cardinal.aleph0_ne_zero
      calc #(step T)
          ≤ #(T ∪ U : Set V) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #T + #U := Cardinal.mk_union_le T U
        _ ≤ max #T ℵ₀ + max #T ℵ₀ := add_le_add (le_max_left _ _) hUcard
        _ = max #T ℵ₀ := Cardinal.add_eq_self (le_max_right _ _)
    let cl : Set V → Set V := fun S => ⋃ k : ℕ, step^[k] S
    have hcl_sub : ∀ S, S ⊆ cl S := fun S => Set.subset_iUnion_of_subset 0 (by simp)
    have hstep_iter_mono : ∀ S k₁ k₂, k₁ ≤ k₂ → step^[k₁] S ⊆ step^[k₂] S := by
      intro S k₁ k₂ hle
      induction hle with
      | refl => exact Subset.rfl
      | @step n _ ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hstep_sub _)
    have hcl_closed : ∀ S (A : Finset V), (A : Set V) ⊆ cl S → A.card = m →
        ∀ v, (∀ a ∈ A, G.Adj a v) → v ∈ cl S := by
      intro S A hA hAc v hv
      have hex : ∀ a ∈ A, ∃ k : ℕ, a ∈ step^[k] S := fun a ha => Set.mem_iUnion.mp (hA ha)
      choose k hk using hex
      let K : ℕ := A.attach.sup (fun a => k a.1 a.2)
      have hAK : (A : Set V) ⊆ step^[K] S := by
        intro a ha
        have hle : k a ha ≤ K := Finset.le_sup (f := fun x : {x // x ∈ A} => k x.1 x.2)
          (Finset.mem_attach A ⟨a, ha⟩)
        exact hstep_iter_mono S (k a ha) K hle (hk a ha)
      refine Set.mem_iUnion.mpr ⟨K + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact Or.inr (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨⟨hAK, hAc⟩, hv⟩⟩)
    have hcl_card : ∀ S : Set V, #(cl S) ≤ max #S ℵ₀ := by
      intro S
      have hiter : ∀ k : ℕ, #(step^[k] S) ≤ max #S ℵ₀ := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          calc #(step (step^[k] S))
              ≤ max #(step^[k] S) ℵ₀ := hstep_card _
            _ ≤ max (max #S ℵ₀) ℵ₀ := max_le_max_right ℵ₀ ihk
            _ = max #S ℵ₀ := max_eq_left (le_max_right _ _)
      have hcl_eq : cl S = ⋃ k : ULift.{u} ℕ, step^[k.down] S := by
        ext x
        simp only [cl, Set.mem_iUnion]
        exact ⟨fun ⟨k, hk⟩ => ⟨ULift.up k, hk⟩, fun ⟨k, hk⟩ => ⟨k.down, hk⟩⟩
      rw [hcl_eq]
      calc #(⋃ k : ULift.{u} ℕ, step^[k.down] S : Set V)
          ≤ Cardinal.sum (fun k : ULift.{u} ℕ => #(step^[k.down] S)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ => max #S ℵ₀) :=
            Cardinal.sum_le_sum _ _ (fun k => hiter k.down)
        _ = #(ULift.{u} ℕ) * max #S ℵ₀ := by
            simp [Cardinal.sum_const]
        _ = ℵ₀ * max #S ℵ₀ := by
            rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        _ = max #S ℵ₀ :=
            Cardinal.mul_eq_right (le_max_right _ _) (le_max_right _ _) Cardinal.aleph0_ne_zero
    -- Enumerate V by the initial ordinal o = κ.ord via o.ToType : Type u.
    let o : Ordinal.{u} := κ.ord
    let ι : Type u := o.ToType
    have ho_card : #ι = #V := by
      rw [Cardinal.mk_toType, Cardinal.card_ord, hV]
    obtain ⟨e⟩ := Cardinal.eq.mp ho_card
    -- Define closed chain C : ι → Set V by well-founded recursion on <.
    let C : ι → Set V :=
      (wellFounded_lt (α := ι)).fix (C := fun _ => Set V) fun α ih =>
        cl ((⋃ (β : ι) (h : β < α), ih β h) ∪ {e α})
    have hC_def : ∀ α : ι,
        C α = cl ((⋃ (β : ι) (_ : β < α), C β) ∪ {e α}) := by
      intro α
      change (wellFounded_lt (α := ι)).fix (C := fun _ => Set V) _ α = _
      rw [WellFounded.fix_eq]
    let prev : ι → Set V := fun α => ⋃ (β : ι) (_ : β < α), C β
    have hC_sub_cl : ∀ α, prev α ∪ {e α} ⊆ C α := fun α => by
      rw [hC_def α]; exact hcl_sub _
    have hC_cover : ∀ v : V, ∃ α : ι, v ∈ C α := fun v =>
      ⟨e.symm v, hC_sub_cl (e.symm v) (Or.inr (by simp))⟩
    have hC_mono : ∀ {β α : ι}, β < α → C β ⊆ C α := by
      intro β α hba x hx
      exact hC_sub_cl α (Or.inl (Set.mem_iUnion.mpr ⟨β, Set.mem_iUnion.mpr ⟨hba, hx⟩⟩))
    have hprev_closed : ∀ (α : ι) (A : Finset V), (A : Set V) ⊆ prev α → A.card = m →
        ∀ v, (∀ a ∈ A, G.Adj a v) → v ∈ prev α := by
      intro α A hA hAc v hv
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hex : ∀ a ∈ A, ∃ β : ι, β < α ∧ a ∈ C β := by
        intro a ha
        obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp (hA ha)
        obtain ⟨hba, haβ⟩ := Set.mem_iUnion.mp hβ
        exact ⟨β, hba, haβ⟩
      choose β hβlt hβmem using hex
      let B : Finset ι := A.attach.image (fun x => β x.1 x.2)
      have hBne : B.Nonempty := by
        obtain ⟨a, ha⟩ := hAne
        exact ⟨β a ha, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
      let βmax : ι := B.max' hBne
      have hβmax_lt : βmax < α := by
        have hmem := Finset.max'_mem B hBne
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        change B.max' hBne < α
        rw [← hx]
        exact hβlt x.1 x.2
      have hA_sub : (A : Set V) ⊆ C βmax := by
        intro a ha
        have hle : β a ha ≤ βmax := Finset.le_max' B _
          (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hC_mono hlt (hβmem a ha)
        · exact heq ▸ hβmem a ha
      have hv_mem : v ∈ C βmax := by
        rw [hC_def βmax] at hA_sub ⊢
        exact hcl_closed _ A hA_sub hAc v hv
      exact Set.mem_iUnion.mpr ⟨βmax, Set.mem_iUnion.mpr ⟨hβmax_lt, hv_mem⟩⟩
    -- Ordinal position of α : ι.
    let ordOf : ι → Ordinal.{u} := fun α => (Ordinal.ToType.mk.symm α).1
    have hordOf_lt : ∀ α : ι, ordOf α < o := fun α => (Ordinal.ToType.mk.symm α).2
    have hordOf_mono : ∀ {β α : ι}, β < α → ordOf β < ordOf α := by
      intro β α hba
      exact (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hba
    -- Cardinality bound: #(C α) ≤ max (ordOf α).card ℵ₀ < κ.
    have hC_card : ∀ α : ι, #(C α) ≤ max (ordOf α).card ℵ₀ := by
      intro α
      refine WellFoundedLT.induction (motive := fun α => #(C α) ≤ max (ordOf α).card ℵ₀) α ?_
      intro α ihα
      have hprev_card : #(prev α) ≤ max (ordOf α).card ℵ₀ := by
        let U : Set V := ⋃ (β : {β : ι // β < α}), C β.1
        have hpeq : prev α = U := by
          ext x; simp [prev, U]
        rw [hpeq]
        have hidx_card : #{β : ι // β < α} ≤ (ordOf α).card := by
          let g : {β : ι // β < α} → (ordOf α).ToType := fun β =>
            Ordinal.ToType.mk ⟨ordOf β.1, hordOf_mono β.2⟩
          have hg : Function.Injective g := by
            intro x y h
            have h1 : (⟨ordOf x.1, hordOf_mono x.2⟩ : Set.Iio (ordOf α)) =
                ⟨ordOf y.1, hordOf_mono y.2⟩ := Ordinal.ToType.mk.injective h
            have h2 : ordOf x.1 = ordOf y.1 := congrArg (fun p : Set.Iio (ordOf α) => p.1) h1
            exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h2))
          calc #{β : ι // β < α}
              ≤ #(ordOf α).ToType := Cardinal.mk_le_of_injective hg
            _ = (ordOf α).card := Cardinal.mk_toType (ordOf α)
        calc #U
            ≤ Cardinal.sum (fun β : {β : ι // β < α} => #(C β.1)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : {β : ι // β < α} => max (ordOf α).card ℵ₀) := by
              refine Cardinal.sum_le_sum _ _ fun β => ?_
              exact (ihα β.1 β.2).trans (max_le_max_right ℵ₀ (Ordinal.card_le_card (hordOf_mono β.2).le))
          _ = #{β : ι // β < α} * max (ordOf α).card ℵ₀ := by
              simp [Cardinal.sum_const]
          _ ≤ max (ordOf α).card ℵ₀ * max (ordOf α).card ℵ₀ :=
              mul_le_mul_left (hidx_card.trans (le_max_left _ _)) _
          _ = max (ordOf α).card ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
      have hunion_card : #(prev α ∪ {e α} : Set V) ≤ max (ordOf α).card ℵ₀ := by
        calc #(prev α ∪ {e α} : Set V)
            ≤ #(prev α) + #({e α} : Set V) := Cardinal.mk_union_le _ _
          _ ≤ max (ordOf α).card ℵ₀ + 1 := by
              rw [Cardinal.mk_singleton]
              exact add_le_add hprev_card le_rfl
          _ ≤ max (ordOf α).card ℵ₀ + max (ordOf α).card ℵ₀ :=
              add_le_add le_rfl (Cardinal.one_lt_aleph0.le.trans (le_max_right _ _))
          _ = max (ordOf α).card ℵ₀ := Cardinal.add_eq_self (le_max_right _ _)
      rw [hC_def α]
      calc #(cl (prev α ∪ {e α}))
          ≤ max #(prev α ∪ {e α} : Set V) ℵ₀ := hcl_card _
        _ ≤ max (max (ordOf α).card ℵ₀) ℵ₀ := max_le_max_right ℵ₀ hunion_card
        _ = max (ordOf α).card ℵ₀ := max_eq_left (le_max_right _ _)
    have hC_lt : ∀ α : ι, #(C α) < κ := fun α =>
      (hC_card α).trans_lt (max_lt (Cardinal.lt_ord.mp (hordOf_lt α)) hκ)
    -- Layers D α = C α \ prev α.
    let D : ι → Set V := fun α => C α \ prev α
    -- Every vertex belongs to a unique layer.
    have hC_cover_ne : ∀ v : V, ({α : ι | v ∈ C α}).Nonempty := fun v => hC_cover v
    let layer : V → ι := fun v =>
      (wellFounded_lt (α := ι)).min {α : ι | v ∈ C α} (hC_cover_ne v)
    have hlayer_mem : ∀ v, v ∈ D (layer v) := by
      intro v
      refine ⟨(wellFounded_lt (α := ι)).min_mem {α : ι | v ∈ C α} (hC_cover_ne v), ?_⟩
      intro hvprev
      simp only [prev, Set.mem_iUnion] at hvprev
      rcases hvprev with ⟨β, hβlt, hvβ⟩
      exact (wellFounded_lt (α := ι)).not_lt_min {α : ι | v ∈ C α} hvβ hβlt
    -- By outer IH, each layer D α has a proper ULift ℕ-coloring.
    have hlocal_ex : ∀ α : ι, Nonempty ((G.induce (D α)).Coloring (ULift.{u} ℕ)) := by
      intro α
      have hDlt : #(D α) < κ :=
        (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_lt (hC_lt α)
      refine ih #(D α) hDlt (D α) (G.induce (D α)) rfl ?_
      intro A hAc
      let A' : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
      have hA'c : A'.card = m := by simp [A', hAc]
      have hfinA' := hfin A' hA'c
      refine (hfinA'.preimage (Subtype.val_injective.injOn)).subset ?_
      intro v hv
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      intro a ha
      rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      exact hv a₀ ha₀
    let cLocal : ∀ α : ι, (G.induce (D α)).Coloring (ULift.{u} ℕ) :=
      fun α => Classical.choice (hlocal_ex α)
    -- Each x ∈ D α has strictly fewer than m neighbors in prev α.
    have hprev_nbrs_fin : ∀ (α : ι) (x : V), x ∈ D α →
        {y : V | y ∈ prev α ∧ G.Adj y x}.Finite := by
      intro α x hx
      by_contra hinf
      obtain ⟨A, hAS, hAc⟩ := Set.Infinite.exists_subset_card_eq hinf m
      exact hx.2 (hprev_closed α A (fun y hy => (hAS hy).1) hAc x (fun y hy => (hAS hy).2))
    have hprev_nbrs_lt : ∀ (α : ι) (x : V) (hx : x ∈ D α),
        (hprev_nbrs_fin α x hx).toFinset.card < m := by
      intro α x hx
      by_contra hge
      push Not at hge
      obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hge
      have hAsub : (A : Set V) ⊆ {y : V | y ∈ prev α ∧ G.Adj y x} := by
        intro y hy
        exact (hprev_nbrs_fin α x hx).mem_toFinset.mp (hAS hy)
      exact hx.2 (hprev_closed α A (fun y hy => (hAsub hy).1) hAc x (fun y hy => (hAsub hy).2))
    -- Define second-coordinate greedy coloring r : ∀ α, D α → Fin m by WF recursion on α.
    let r : ∀ α : ι, D α → Fin m :=
      (wellFounded_lt (α := ι)).fix (C := fun α => D α → Fin m) fun α ih x =>
        have hfinN : {y : V | y ∈ prev α ∧ G.Adj y x.1}.Finite := hprev_nbrs_fin α x.1 x.2
        have hltN : hfinN.toFinset.card < m := hprev_nbrs_lt α x.1 x.2
        have hlay_lt : ∀ y : {y // y ∈ hfinN.toFinset}, layer y.1 < α := by
          intro y
          have hyprev : y.1 ∈ prev α := (hfinN.mem_toFinset.mp y.2).1
          simp only [prev, Set.mem_iUnion] at hyprev
          rcases hyprev with ⟨β, hβα, hyβ⟩
          exact lt_of_le_of_lt (not_lt.mp fun hlt =>
            (wellFounded_lt (α := ι)).not_lt_min {γ | y.1 ∈ C γ} hyβ hlt) hβα
        let used : Finset (Fin m) :=
          hfinN.toFinset.attach.image fun y => ih (layer y.1) (hlay_lt y) ⟨y.1, hlayer_mem y.1⟩
        have hused_lt : used.card < Fintype.card (Fin m) := by
          rw [Fintype.card_fin]
          calc used.card
              ≤ hfinN.toFinset.attach.card := Finset.card_image_le
            _ = hfinN.toFinset.card := Finset.card_attach
            _ < m := hltN
        have hne : (Finset.univ \ used).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
          exact absurd (Finset.card_le_card hsub) (not_le.mpr hused_lt)
        Classical.choose hne
    have hr_avoid : ∀ (α : ι) (x : D α) (y : V),
        y ∈ prev α → G.Adj y x.1 → r α x ≠ r (layer y) ⟨y, hlayer_mem y⟩ := by
      intro α x y hyprev hadj
      have hfinN := hprev_nbrs_fin α x.1 x.2
      have hy_mem : y ∈ hfinN.toFinset := hfinN.mem_toFinset.mpr ⟨hyprev, hadj⟩
      have hne : (Finset.univ \
        (hfinN.toFinset.attach.image fun z =>
          r (layer z.1) ⟨z.1, hlayer_mem z.1⟩)).Nonempty := by
        have hltN : hfinN.toFinset.card < m := hprev_nbrs_lt α x.1 x.2
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ _ := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard : Fintype.card (Fin m) ≤ hfinN.toFinset.card := by
          calc Fintype.card (Fin m)
              = (Finset.univ : Finset (Fin m)).card := (Finset.card_univ).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ ≤ hfinN.toFinset.attach.card := Finset.card_image_le
            _ = hfinN.toFinset.card := Finset.card_attach
        rw [Fintype.card_fin] at hcard
        exact absurd hcard (not_le.mpr hltN)
      have hspec := Classical.choose_spec hne
      have hr_eq : r α x = Classical.choose hne := by
        change (wellFounded_lt (α := ι)).fix (C := fun α => D α → Fin m) _ α x = _
        rw [WellFounded.fix_eq]
      rw [hr_eq]
      have hnotmem : Classical.choose hne ∉ hfinN.toFinset.attach.image
          (fun z => r (layer z.1) ⟨z.1, hlayer_mem z.1⟩) :=
        (Finset.mem_sdiff.mp hspec).2
      intro heq
      apply hnotmem
      rw [heq]
      exact Finset.mem_image.mpr ⟨⟨y, hy_mem⟩, Finset.mem_attach _ _, rfl⟩
    -- Assemble global coloring into ULift (ℕ × Fin m), then encode into ULift ℕ.
    let colProd : G.Coloring (ULift.{u} (ℕ × Fin m)) := SimpleGraph.Coloring.mk
      (fun v => ULift.up ((cLocal (layer v) ⟨v, hlayer_mem v⟩).down, r (layer v) ⟨v, hlayer_mem v⟩))
      (by
        intro u v huv
        rcases lt_trichotomy (layer u) (layer v) with hlt | heq | hgt
        · have huprev : u ∈ prev (layer v) :=
            Set.mem_iUnion.mpr ⟨layer u, Set.mem_iUnion.mpr ⟨hlt, (hlayer_mem u).1⟩⟩
          intro hpair
          have hr_eq : r (layer u) ⟨u, hlayer_mem u⟩ = r (layer v) ⟨v, hlayer_mem v⟩ :=
            congrArg (fun p => p.down.2) hpair
          exact hr_avoid (layer v) ⟨v, hlayer_mem v⟩ u huprev huv hr_eq.symm
        · intro hpair
          have hc_eq : (cLocal (layer u) ⟨u, hlayer_mem u⟩).down =
              (cLocal (layer v) ⟨v, hlayer_mem v⟩).down := congrArg (fun p => p.down.1) hpair
          have hv_mem : v ∈ D (layer u) := heq ▸ hlayer_mem v
          have hval_eq : (cLocal (layer u) ⟨v, hv_mem⟩).down =
              (cLocal (layer v) ⟨v, hlayer_mem v⟩).down := by
            have h1 : ∀ (β : ι) (hβ : layer u = β) (hv1 : v ∈ D (layer u)) (hv2 : v ∈ D β),
                (cLocal (layer u) ⟨v, hv1⟩).down = (cLocal β ⟨v, hv2⟩).down := by
              rintro _ rfl _ _; rfl
            exact h1 (layer v) heq hv_mem (hlayer_mem v)
          have hne := (cLocal (layer u)).valid (v := ⟨u, hlayer_mem u⟩) (w := ⟨v, hv_mem⟩) huv
          exact hne (ULift.ext (hc_eq.trans hval_eq.symm))
        · have hvprev : v ∈ prev (layer u) :=
            Set.mem_iUnion.mpr ⟨layer v, Set.mem_iUnion.mpr ⟨hgt, (hlayer_mem v).1⟩⟩
          intro hpair
          have hr_eq : r (layer u) ⟨u, hlayer_mem u⟩ = r (layer v) ⟨v, hlayer_mem v⟩ :=
            congrArg (fun p => p.down.2) hpair
          exact hr_avoid (layer u) ⟨u, hlayer_mem u⟩ v hvprev huv.symm hr_eq)
    have hcard_prod : #(ULift.{u} (ℕ × Fin m)) ≤ #(ULift.{u} ℕ) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_uLift, Cardinal.mk_prod, Cardinal.mk_nat,
          Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_aleph0, Cardinal.lift_natCast]
      have hm0 : (m : Cardinal.{0}) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [Cardinal.mul_eq_left le_rfl Cardinal.natCast_le_aleph0 hm0]
    obtain ⟨enc⟩ := (Cardinal.le_def (ULift.{u} (ℕ × Fin m)) (ULift.{u} ℕ)).mp hcard_prod
    exact ⟨SimpleGraph.Coloring.mk (fun v => enc (colProd v))
      (fun h => enc.injective.ne (colProd.valid h))⟩

end BipartiteObligatory

end Erdos593Proof

/-! ### Target theorems (verbatim from `FormalConjectures/ErdosProblems/593.lean`) -/

namespace Erdos593

/-- The 3-uniform hypergraph on four vertices consisting of two triples sharing a pair,
`{0,1,2}` and `{0,1,3}`. -/
def commonPair : UniformHypergraph (Fin 4) 3 :=
  UniformHypergraph.ofFinset {{0, 1, 2}, {0, 1, 3}} (by unfold Finset.IsUniform; decide)

/-- Two triples sharing a pair are 2-colorable. -/
theorem erdos_593.variants.commonPair_isTwoColorable : commonPair.IsNColorable 2 :=
  ⟨fun i => if i.val < 2 then 0 else 1, by
    exact (UniformHypergraph.isProperColoring_ofFinset_iff
      ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4)))
      (by unfold Finset.IsUniform; decide) _).mpr (by unfold Finset.IsProperHypergraphColoring; decide)⟩

/--
Two triples sharing a pair are **not** obligatory: by [EHR73] (see [EGH75, p. 426]) there are
3-uniform hypergraphs of arbitrarily large chromatic number consisting of edge-disjoint
triples, and `commonPair` does not appear in any of them.
-/
theorem erdos_593.variants.common_pair_not_obligatory : ¬ commonPair.IsObligatory := by
  intro hobl
  obtain ⟨φ, hφinj, hφedge⟩ :=
    @hobl Erdos593Proof.PairV (Classical.decEq _) Erdos593Proof.triHypergraph
      Erdos593Proof.aleph0_lt_triHypergraph_chromaticCardinal
  have he1 : ({0, 1, 2} : Finset (Fin 4)) ∈
      ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) := by decide
  have he2 : ({0, 1, 3} : Finset (Fin 4)) ∈
      ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) := by decide
  have him1 : φ '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∈
      Erdos593Proof.triHypergraph.toHypergraph.edgeSet := by
    apply hφedge
    refine ⟨(({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)), ?_, rfl⟩
    exact ⟨{0, 1, 2}, he1, rfl⟩
  have him2 : φ '' (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∈
      Erdos593Proof.triHypergraph.toHypergraph.edgeSet := by
    apply hφedge
    refine ⟨(({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)), ?_, rfl⟩
    exact ⟨{0, 1, 3}, he2, rfl⟩
  rcases him1 with ⟨a₁, b₁, c₁, hab₁, hbc₁, h1eq⟩
  rcases him2 with ⟨a₂, b₂, c₂, hab₂, hbc₂, h2eq⟩
  have h01 : φ 0 ∈ Erdos593Proof.triEdge hab₁ hbc₁ := h1eq ▸ ⟨0, by simp, rfl⟩
  have h11 : φ 1 ∈ Erdos593Proof.triEdge hab₁ hbc₁ := h1eq ▸ ⟨1, by simp, rfl⟩
  have h02 : φ 0 ∈ Erdos593Proof.triEdge hab₂ hbc₂ := h2eq ▸ ⟨0, by simp, rfl⟩
  have h12 : φ 1 ∈ Erdos593Proof.triEdge hab₂ hbc₂ := h2eq ▸ ⟨1, by simp, rfl⟩
  have hne01 : φ 0 ≠ φ 1 := hφinj.ne (by decide)
  have heq_edges : Erdos593Proof.triEdge hab₁ hbc₁ = Erdos593Proof.triEdge hab₂ hbc₂ :=
    Erdos593Proof.triEdge_eq_of_two_mem hab₁ hbc₁ hab₂ hbc₂ h01 h11 h02 h12 hne01
  have h3_in_1 : φ 3 ∈ φ '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [h1eq, heq_edges, ← h2eq]
    exact ⟨3, by simp, rfl⟩
  rcases h3_in_1 with ⟨x, hx, hfx⟩
  have hx3 : x = 3 := hφinj hfx
  subst hx3
  simp at hx

/--
**Sufficient direction fails**: it is not the case that every finite 2-colorable 3-uniform
hypergraph is obligatory.
-/
theorem erdos_593.variants.two_colorable_implies_obligatory :
    ¬ ∀ (W : Type) [Fintype W] (F : UniformHypergraph W 3),
      F.IsNColorable 2 → F.IsObligatory := by
  intro hall
  exact erdos_593.variants.common_pair_not_obligatory
    (hall (Fin 4) commonPair erdos_593.variants.commonPair_isTwoColorable)

/--
**Graph analogue — bipartite graphs are obligatory (Erdős–Galvin–Hajnal [EGH75])**:
For the 2-uniform (graph) case, a graph of chromatic cardinal `> ℵ₀` must contain all
finite bipartite graphs.
-/
theorem erdos_593.variants.graph_case_bipartite_obligatory :
    ∀ (V : Type*) (G : SimpleGraph V),
      ℵ₀ < G.chromaticCardinal →
      ∀ (W : Type*) [Fintype W] (F : SimpleGraph W), F.IsBipartite →
        F ⊑ G := by
  intro V G hχ W _ F hBip
  obtain ⟨col⟩ := hBip
  classical
  let W0 : Finset W := Finset.univ.filter fun w => col w = 0
  let W1 : Finset W := Finset.univ.filter fun w => col w = 1
  let m : ℕ := max W0.card 1
  have hm : 1 ≤ m := le_max_right _ _
  -- There must exist an m-subset A of V with infinitely many common neighbors in G.
  have hex : ∃ A : Finset V, A.card = m ∧ {v : V | ∀ a ∈ A, G.Adj a v}.Infinite := by
    by_contra hall
    push Not at hall
    obtain ⟨c⟩ := Erdos593Proof.exists_nat_coloring_of_finite_common_nbrs m hm #V V G rfl hall
    have hle : G.chromaticCardinal ≤ ℵ₀ := by
      unfold SimpleGraph.chromaticCardinal
      have hmem : #(ULift ℕ) ∈ {κ : Cardinal | ∃ (C : Type _) (_ : #C = κ), Nonempty (G.Coloring C)} :=
        ⟨ULift ℕ, rfl, ⟨c⟩⟩
      calc sInf {κ : Cardinal | ∃ (C : Type _) (_ : #C = κ), Nonempty (G.Coloring C)}
          ≤ #(ULift ℕ) := csInf_le' hmem
        _ = ℵ₀ := by rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact absurd (lt_of_lt_of_le hχ hle) (lt_irrefl _)
  obtain ⟨A, hAc, hBinf⟩ := hex
  obtain ⟨B, hBsub, hBc⟩ := Set.Infinite.exists_subset_card_eq hBinf W1.card
  -- A and B are disjoint because G is loopless and every a ∈ A is adjacent to every b ∈ B.
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact G.loopless.irrefl x (hBsub hxB x hxA)
  -- Inject W0 into A (since W0.card ≤ m = A.card) and W1 into B (since W1.card = B.card).
  have hW0le : W0.card ≤ A.card := hAc ▸ le_max_left _ _
  have h0_emb : Nonempty (W0 ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_coe] using hW0le)
  have h1_emb : Nonempty (W1 ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_coe, hBc])
  obtain ⟨e0⟩ := h0_emb
  obtain ⟨e1⟩ := h1_emb
  have hmemW1 : ∀ {w : W}, col w ≠ 0 → w ∈ W1 := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : (col w).val < 2 := (col w).2
    have hne : (col w).val ≠ 0 := fun hz => hw (Fin.ext hz)
    exact Fin.ext (by omega)
  let f : W → V := fun w =>
    if h : col w = 0 then (e0 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1
    else (e1 ⟨w, hmemW1 h⟩).1
  have hfinj : Function.Injective f := by
    intro w₁ w₂ hEq
    by_cases h1 : col w₁ = 0 <;> by_cases h2 : col w₂ = 0
    · simp only [f, h1, h2, dite_true] at hEq
      exact congrArg Subtype.val (e0.injective (Subtype.ext hEq))
    · simp only [f, h1, h2, dite_true, dite_false] at hEq
      have hA : (e0 ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 ∈ A := (e0 _).2
      have hB : (e1 ⟨w₂, hmemW1 h2⟩).1 ∈ B := (e1 ⟨w₂, hmemW1 h2⟩).2
      exact absurd (hEq ▸ hA) (Finset.disjoint_left.mp hdisj.symm hB)
    · simp only [f, h1, h2, dite_true, dite_false] at hEq
      have hA : (e0 ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 ∈ A := (e0 _).2
      have hB : (e1 ⟨w₁, hmemW1 h1⟩).1 ∈ B := (e1 ⟨w₁, hmemW1 h1⟩).2
      exact absurd (hEq.symm ▸ hA) (Finset.disjoint_left.mp hdisj.symm hB)
    · simp only [f, h1, h2, dite_false] at hEq
      exact congrArg Subtype.val (e1.injective (Subtype.ext hEq))
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro w₁ w₂ hadj
  have hne : col w₁ ≠ col w₂ := col.valid hadj
  by_cases h1 : col w₁ = 0
  · have h2 : col w₂ ≠ 0 := fun h => hne (h1.trans h.symm)
    simp only [f, h1, h2, dite_true, dite_false]
    exact hBsub (e1 _).2 _ (e0 _).2
  · have h2 : col w₂ = 0 := by
      have hv1 : (col w₁).val < 2 := (col w₁).2
      have hv2 : (col w₂).val < 2 := (col w₂).2
      have hne1 : (col w₁).val ≠ 0 := fun hz => h1 (Fin.ext hz)
      have hne12 : (col w₁).val ≠ (col w₂).val := fun h => hne (Fin.ext h)
      exact Fin.ext (by omega)
    simp only [f, h1, h2, dite_true, dite_false]
    exact (hBsub (e1 _).2 _ (e0 _).2).symm

end Erdos593

#print axioms Erdos593.erdos_593.variants.common_pair_not_obligatory
#print axioms Erdos593.erdos_593.variants.two_colorable_implies_obligatory
#print axioms Erdos593.erdos_593.variants.graph_case_bipartite_obligatory
