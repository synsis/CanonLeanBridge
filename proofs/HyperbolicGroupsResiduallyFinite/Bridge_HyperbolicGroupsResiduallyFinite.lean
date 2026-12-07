import OAI.GroupTheory.Hyperbolic.Main
import Mathlib.Geometry.Group.WordMetric
import Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `HyperbolicGroupsResiduallyFinite`

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Other/HyperbolicGroupsResiduallyFinite.lean`, lines 58–61,
tagged `@[category research solved, question, AMS 20]`, unlinked `sorry`):

  theorem hyperbolic_residuallyFinite :
      ¬ ∀ (G : Type) [Group G] [Group.IsHyperbolic G], Group.ResiduallyFinite G

with supporting definitions ported verbatim from:
- `FormalConjecturesForMathlib/Topology/MetricSpace/Hyperbolic.lean` (`Metric.IsHyperbolicWith`)
- `FormalConjecturesForMathlib/Geometry/Group/Hyperbolic.lean`
  (`Group.Generators.IsHyperbolicWith`, `Group.IsHyperbolic`)
(Note: `Mathlib.Geometry.Group.WordMetric` and `Mathlib.Topology.MetricSpace.GromovProduct` are
already upstream in Mathlib `v4.34.1`.)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/GroupTheory/Hyperbolic/Main.lean`, line 7):

  OAI.Release075.main :
      ∃ (G : Type) (_ : Group G),
        OAI.Release075.TorsionFree G ∧
        OAI.Release075.WordHyperbolic G ∧
        ¬ Group.ResiduallyFinite G

## Mathematical Bridge Provided Here

`FormalConjectures/Other/HyperbolicGroupsResiduallyFinite.lean` explicitly notes:
> "The Lean proof of [OAI26a] defines hyperbolicity by uniformly thin geodesic triangles in a
> Cayley graph. That definition is equivalent to `Group.IsHyperbolic`, but the equivalence is
> not part of the Lean proof."

This file supplies the missing formal bridge in two self-contained steps:
1. **Cayley graph distance equals word metric** (`wordLength_eq_mulCayley_dist`):
   For any finite generating set `S` with connected Cayley graph `SimpleGraph.mulCayley S`,
   enumerating `S` as `P : Group.Generators G (Fin n)` satisfies
   `P.wordLength (u⁻¹ * v) = (SimpleGraph.mulCayley S).dist u v` for all `u, v : G`.
2. **Thin geodesic triangles imply Gromov 4-point hyperbolicity**
   (`metricIsHyperbolicWith_of_thin_triangles`, Bridson–Haefliger Prop. III.H.1.22):
   In any connected simple graph whose geodesic triangles are `δ`-thin (`OAI.Release075.SideThin`),
   the graph metric satisfies Gromov's four-point condition with constant `2 * δ + 1 / 2`.
-/

namespace LeanHarvest.HyperbolicResiduallyFiniteBridge

open OAI.Release075

/-! ### Verbatim target definitions from `FormalConjecturesForMathlib` -/

/-- Verbatim from `FormalConjecturesForMathlib/Topology/MetricSpace/Hyperbolic.lean`. -/
def MetricIsHyperbolicWith (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ w x y z : X,
    min (Metric.gromovProduct w x y) (Metric.gromovProduct w y z) - δ ≤
      Metric.gromovProduct w x z

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Group/Hyperbolic.lean`. -/
def GeneratorsIsHyperbolicWith {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (δ : ℝ) : Prop :=
  letI := P.normedGroup
  MetricIsHyperbolicWith G δ

/-- Verbatim from `FormalConjecturesForMathlib/Geometry/Group/Hyperbolic.lean`. -/
class GroupIsHyperbolic (G : Type*) [Group G] : Prop where
  exists_isHyperbolicWith (G) :
    ∃ (n : ℕ) (P : Group.Generators G (Fin n)) (δ : ℝ), GeneratorsIsHyperbolicWith P δ

/-! ### Part 1: Cayley graph distance equals word metric -/

private lemma mulCayley_walk_mem_closure {G : Type*} [Group G] {S : Set G}
    {u v : G} (w : (SimpleGraph.mulCayley S).Walk u v) :
    u⁻¹ * v ∈ Subgroup.closure S := by
  induction w with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hstep : a⁻¹ * b ∈ Subgroup.closure S := by
      rcases (SimpleGraph.mulCayley_adj' S a b).mp hadj with ⟨_, s, hs, rfl | rfl⟩
      · simpa using Subgroup.subset_closure hs
      · have : (b * s)⁻¹ * b = s⁻¹ := by group
        rw [this]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure hs)
    have hmul : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
    rw [hmul]
    exact Subgroup.mul_mem _ hstep ih

private lemma exists_word_of_mulCayley_walk {G ι : Type*} [Group G]
    {S : Set G} (P : Group.Generators G ι) (hrange : Set.range P.val = S)
    {u v : G} (w : (SimpleGraph.mulCayley S).Walk u v) :
    ∃ l : List (ι × Bool), l.length = w.length ∧ P.wordProd l = u⁻¹ * v := by
  induction w with
  | nil =>
    exact ⟨[], rfl, by simp⟩
  | @cons a b c hadj w' ih =>
    rcases ih with ⟨l', hlen', hprod'⟩
    rcases (SimpleGraph.mulCayley_adj' S a b).mp hadj with ⟨_, s, hs, hrel⟩
    have hs' : s ∈ Set.range P.val := hrange.symm ▸ hs
    rcases hs' with ⟨i, hi⟩
    rcases hrel with h1 | h2
    · refine ⟨(i, true) :: l', by simp [hlen'], ?_⟩
      rw [Group.Generators.wordProd_cons, hprod']
      simp only [Bool.cond_true, hi]
      rw [← h1]
      group
    · refine ⟨(i, false) :: l', by simp [hlen'], ?_⟩
      rw [Group.Generators.wordProd_cons, hprod']
      simp only [Bool.cond_false, hi]
      rw [h2]
      group

private lemma connected_dist_triangle {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) (u v w : V) :
    X.dist u w ≤ X.dist u v + X.dist v w := by
  obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist v w
  have h := SimpleGraph.dist_le (p₁.append p₂)
  rw [SimpleGraph.Walk.length_append, hp₁, hp₂] at h
  exact h

private lemma mulCayley_dist_wordProd_le {G ι : Type*} [Group G]
    {S : Set G} (hconn : (SimpleGraph.mulCayley S).Connected)
    (P : Group.Generators G ι) (hrange : Set.range P.val = S)
    (l : List (ι × Bool)) :
    ∀ u : G, (SimpleGraph.mulCayley S).dist u (u * P.wordProd l) ≤ l.length := by
  induction l with
  | nil =>
    intro u
    simp
  | cons hd tl ih =>
    intro u
    rcases hd with ⟨i, b⟩
    let step : G := cond b (P.val i) (P.val i)⁻¹
    have hmul : u * P.wordProd ((i, b) :: tl) = (u * step) * P.wordProd tl := by
      rw [Group.Generators.wordProd_cons, mul_assoc]
    rw [hmul]
    have hstep_dist : (SimpleGraph.mulCayley S).dist u (u * step) ≤ 1 := by
      by_cases heq : u = u * step
      · rw [← heq, SimpleGraph.dist_self]
        omega
      · have hadj : (SimpleGraph.mulCayley S).Adj u (u * step) := by
          rw [SimpleGraph.mulCayley_adj']
          refine ⟨heq, P.val i, hrange ▸ Set.mem_range_self i, ?_⟩
          cases b
          · right
            simp only [step, Bool.cond_false]
            group
          · left
            simp only [step, Bool.cond_true]
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    calc (SimpleGraph.mulCayley S).dist u ((u * step) * P.wordProd tl)
        ≤ (SimpleGraph.mulCayley S).dist u (u * step) +
          (SimpleGraph.mulCayley S).dist (u * step) ((u * step) * P.wordProd tl) :=
            connected_dist_triangle hconn u (u * step) ((u * step) * P.wordProd tl)
      _ ≤ 1 + tl.length := Nat.add_le_add hstep_dist (ih (u * step))
      _ = ((i, b) :: tl).length := by simp [Nat.add_comm]

private lemma wordLength_eq_mulCayley_dist {G ι : Type*} [Group G]
    {S : Set G} (hconn : (SimpleGraph.mulCayley S).Connected)
    (P : Group.Generators G ι) (hrange : Set.range P.val = S)
    (u v : G) :
    P.wordLength (u⁻¹ * v) = (SimpleGraph.mulCayley S).dist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
    obtain ⟨l, hlen, hprod⟩ := exists_word_of_mulCayley_walk P hrange w
    calc P.wordLength (u⁻¹ * v)
        = P.wordLength (P.wordProd l) := by rw [hprod]
      _ ≤ l.length := P.wordLength_wordProd_le l
      _ = (SimpleGraph.mulCayley S).dist u v := hlen.trans hw
  · obtain ⟨l, hlgeo, hprod⟩ := P.exists_isGeodesic (u⁻¹ * v)
    have hdist := mulCayley_dist_wordProd_le hconn P hrange l u
    rw [hprod, mul_inv_cancel_left] at hdist
    calc (SimpleGraph.mulCayley S).dist u v
        ≤ l.length := hdist
      _ = P.wordLength (u⁻¹ * v) := by rw [← hprod, hlgeo.eq]

/-! ### Part 2: Thin geodesic triangles imply Gromov 4-point hyperbolicity -/

private lemma dist_add_dist_le_length_of_mem_support {V : Type*} (X : SimpleGraph V)
    (hconn : X.Connected) {x y : V} (p : X.Walk x y) :
    ∀ a ∈ p.support, X.dist x a + X.dist a y ≤ p.length := by
  induction p with
  | nil =>
    intro a ha
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
    subst ha
    simp
  | @cons u v w hadj p' ih =>
    intro a ha
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · rw [SimpleGraph.dist_self, zero_add]
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p')
    · have hih := ih a ha'
      have hstep : X.dist u v ≤ 1 :=
        by simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have htri : X.dist u a ≤ X.dist u v + X.dist v a := connected_dist_triangle hconn u v a
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma exists_mem_support_dist_le {V : Type*} (X : SimpleGraph V)
    (hconn : X.Connected) {x y : V} (p : X.Walk x y) :
    ∀ k ≤ p.length, ∃ u ∈ p.support, X.dist x u ≤ k ∧ X.dist u y ≤ p.length - k := by
  induction p with
  | @nil v =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨v, by simp, by simp, by simp⟩
  | @cons a b c hadj p' ih =>
    intro k hk
    cases k with
    | zero =>
      refine ⟨a, by simp, by simp, ?_⟩
      simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p')
    | succ k' =>
      have hk' : k' ≤ p'.length := by simpa using hk
      obtain ⟨u, hu_mem, hbu, huc⟩ := ih k' hk'
      have hstep : X.dist a b ≤ 1 :=
        by simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have htri : X.dist a u ≤ X.dist a b + X.dist b u := connected_dist_triangle hconn a b u
      refine ⟨u, by simp [hu_mem], by omega, ?_⟩
      simpa [SimpleGraph.Walk.length_cons] using huc

private lemma exists_geodesic_walk {V : Type*} (X : SimpleGraph V) (hconn : X.Connected)
    (x y : V) : ∃ p : X.Walk x y, Geodesic X p :=
  hconn.exists_walk_length_eq_dist x y

/-- Key estimate from a single `δ`-thin geodesic triangle `(w, y, x)`:
if `u` lies on a geodesic `[w, y]` at distance `k` from `w` with `2 * k ≤ d(w,x) + d(w,y) - d(x,y)`,
then `d(u, x) + k ≤ d(w, x) + 2 * δ`. -/
private lemma dist_to_vertex_of_thin_triangle {V : Type*} (X : SimpleGraph V)
    (hconn : X.Connected) (δ : ℕ)
    (hthin : ∀ (x y z : V) (p : X.Walk x y) (q : X.Walk y z) (r : X.Walk z x),
      Geodesic X p → Geodesic X q → Geodesic X r →
      SideThin X δ p q r ∧ SideThin X δ q r p ∧ SideThin X δ r p q)
    {w y x u : V} {p_wy : X.Walk w y} (hp_wy : Geodesic X p_wy)
    (hu_mem : u ∈ p_wy.support) {k : ℕ}
    (hwu : X.dist w u = k) (huy : X.dist u y = X.dist w y - k)
    (hk_le : 2 * k + X.dist x y ≤ X.dist w x + X.dist w y) :
    X.dist u x + k ≤ X.dist w x + 2 * δ := by
  obtain ⟨p_yx, hp_yx⟩ := exists_geodesic_walk X hconn y x
  obtain ⟨p_xw, hp_xw⟩ := exists_geodesic_walk X hconn x w
  have hside := (hthin w y x p_wy p_yx p_xw hp_wy hp_yx hp_xw).1
  obtain ⟨a, ha_mem, hua⟩ := hside u hu_mem
  have hux_tri : X.dist u x ≤ X.dist u a + X.dist a x := connected_dist_triangle hconn u a x
  have hwu_tri : X.dist w u ≤ X.dist w a + X.dist a u := connected_dist_triangle hconn w a u
  have huy_tri : X.dist u y ≤ X.dist u a + X.dist a y := connected_dist_triangle hconn u a y
  have hau : X.dist a u = X.dist u a := SimpleGraph.dist_comm
  have hay : X.dist a y = X.dist y a := SimpleGraph.dist_comm
  have hax : X.dist a x = X.dist x a := SimpleGraph.dist_comm
  have hwa : X.dist w a = X.dist a w := SimpleGraph.dist_comm
  have hwx : X.dist w x = X.dist x w := SimpleGraph.dist_comm
  have hxy : X.dist x y = X.dist y x := SimpleGraph.dist_comm
  have hwy_tri : X.dist w y ≤ X.dist w u + X.dist u y := connected_dist_triangle hconn w u y
  rcases ha_mem with ha_yx | ha_xw
  · have hsum : X.dist y a + X.dist a x ≤ X.dist y x := by
      rw [← hp_yx]
      exact dist_add_dist_le_length_of_mem_support X hconn p_yx a ha_yx
    omega
  · have hsum : X.dist x a + X.dist a w ≤ X.dist x w := by
      rw [← hp_xw]
      exact dist_add_dist_le_length_of_mem_support X hconn p_xw a ha_xw
    omega

/-- Bridson–Haefliger Prop. III.H.1.22: in a connected simple graph with `δ`-thin geodesic
triangles, the graph distance satisfies the integer Gromov 4-point inequality with error `4δ + 1`. -/
private lemma four_point_nat_of_thin_triangles {V : Type*} (X : SimpleGraph V)
    (hconn : X.Connected) (δ : ℕ)
    (hthin : ∀ (x y z : V) (p : X.Walk x y) (q : X.Walk y z) (r : X.Walk z x),
      Geodesic X p → Geodesic X q → Geodesic X r →
      SideThin X δ p q r ∧ SideThin X δ q r p ∧ SideThin X δ r p q)
    (w x y z : V) :
    min (X.dist w x + X.dist w y - X.dist x y) (X.dist w y + X.dist w z - X.dist y z) ≤
      (X.dist w x + X.dist w z - X.dist x z) + 4 * δ + 1 := by
  let m₁ := X.dist w x + X.dist w y - X.dist x y
  let m₂ := X.dist w y + X.dist w z - X.dist y z
  let k := min m₁ m₂ / 2
  have htri_xy : X.dist x y ≤ X.dist w x + X.dist w y := by
    calc X.dist x y ≤ X.dist x w + X.dist w y := connected_dist_triangle hconn x w y
      _ = X.dist w x + X.dist w y := by rw [SimpleGraph.dist_comm]
  have htri_wx : X.dist w x ≤ X.dist w y + X.dist x y := by
    calc X.dist w x ≤ X.dist w y + X.dist y x := connected_dist_triangle hconn w y x
      _ = X.dist w y + X.dist x y := by rw [SimpleGraph.dist_comm (u := y) (v := x)]
  have htri_yz : X.dist y z ≤ X.dist w y + X.dist w z := by
    calc X.dist y z ≤ X.dist y w + X.dist w z := connected_dist_triangle hconn y w z
      _ = X.dist w y + X.dist w z := by rw [SimpleGraph.dist_comm]
  have htri_xz : X.dist x z ≤ X.dist w x + X.dist w z := by
    calc X.dist x z ≤ X.dist x w + X.dist w z := connected_dist_triangle hconn x w z
      _ = X.dist w x + X.dist w z := by rw [SimpleGraph.dist_comm]
  have hk_le_wy : k ≤ X.dist w y := by
    have : 2 * k ≤ m₁ := by
      have h1 : 2 * (min m₁ m₂ / 2) ≤ min m₁ m₂ := Nat.mul_div_le _ 2
      exact h1.trans (min_le_left _ _)
    omega
  obtain ⟨p_wy, hp_wy⟩ := exists_geodesic_walk X hconn w y
  obtain ⟨u, hu_mem, hwu_le, huy_le⟩ :=
    exists_mem_support_dist_le X hconn p_wy k (by rw [hp_wy]; exact hk_le_wy)
  have hwy_tri : X.dist w y ≤ X.dist w u + X.dist u y := connected_dist_triangle hconn w u y
  have hwu : X.dist w u = k := by
    rw [hp_wy] at huy_le
    omega
  have huy : X.dist u y = X.dist w y - k := by
    rw [hp_wy] at huy_le
    omega
  have hk_m1 : 2 * k + X.dist x y ≤ X.dist w x + X.dist w y := by
    have h1 : 2 * (min m₁ m₂ / 2) ≤ min m₁ m₂ := Nat.mul_div_le _ 2
    have h2 : min m₁ m₂ ≤ m₁ := min_le_left _ _
    omega
  have hk_m2 : 2 * k + X.dist z y ≤ X.dist w z + X.dist w y := by
    have h1 : 2 * (min m₁ m₂ / 2) ≤ min m₁ m₂ := Nat.mul_div_le _ 2
    have h2 : min m₁ m₂ ≤ m₂ := min_le_right _ _
    have hzy : X.dist z y = X.dist y z := SimpleGraph.dist_comm
    omega
  have hux := dist_to_vertex_of_thin_triangle X hconn δ hthin hp_wy hu_mem hwu huy hk_m1
  have huz := dist_to_vertex_of_thin_triangle X hconn δ hthin hp_wy hu_mem hwu huy hk_m2
  have hxz_tri : X.dist x z ≤ X.dist u x + X.dist u z := by
    calc X.dist x z ≤ X.dist x u + X.dist u z := connected_dist_triangle hconn x u z
      _ = X.dist u x + X.dist u z := by rw [SimpleGraph.dist_comm]
  have hdiv : min m₁ m₂ ≤ 2 * k + 1 := by omega
  omega

/-- Full bridge theorem: OpenAI's Cayley-graph thin-triangle `WordHyperbolic G` implies
FormalConjectures' Gromov 4-point `GroupIsHyperbolic G`. -/
theorem groupIsHyperbolic_of_wordHyperbolic {G : Type*} [Group G]
    (hW : WordHyperbolic G) : GroupIsHyperbolic G := by
  classical
  rcases hW with ⟨S, hSfin, hconn, δ, hthin⟩
  let F : Finset G := hSfin.toFinset
  let n : ℕ := F.card
  let e : Fin n ≃ F := F.equivFin.symm
  let val : Fin n → G := fun i => (e i).val
  have hrange : Set.range val = S := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      exact hSfin.mem_toFinset.mp (e i).property
    · intro hg
      refine ⟨e.symm ⟨g, hSfin.mem_toFinset.mpr hg⟩, ?_⟩
      simp [val]
  have hgen : Subgroup.closure (Set.range val) = ⊤ := by
    rw [hrange, eq_top_iff]
    intro g _
    obtain ⟨w⟩ := hconn 1 g
    simpa using mulCayley_walk_mem_closure w
  let P : Group.Generators G (Fin n) := ⟨val, hgen⟩
  refine ⟨⟨n, P, 2 * (δ : ℝ) + 1 / 2, ?_⟩⟩
  let _ : NormedGroup G := P.normedGroup
  have hdist_eq : ∀ u v : G, dist u v = ((SimpleGraph.mulCayley S).dist u v : ℝ) := by
    intro u v
    change (P.wordLength (u⁻¹ * v) : ℝ) = ((SimpleGraph.mulCayley S).dist u v : ℝ)
    exact_mod_cast wordLength_eq_mulCayley_dist hconn P hrange u v
  intro w x y z
  unfold Metric.gromovProduct
  rw [hdist_eq w x, hdist_eq w y, hdist_eq x y, hdist_eq y z, hdist_eq w z, hdist_eq x z]
  have hnat := four_point_nat_of_thin_triangles (SimpleGraph.mulCayley S) hconn δ hthin w x y z
  have htri_xy : (SimpleGraph.mulCayley S).dist x y ≤
      (SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w y := by
    calc (SimpleGraph.mulCayley S).dist x y
        ≤ (SimpleGraph.mulCayley S).dist x w + (SimpleGraph.mulCayley S).dist w y :=
            connected_dist_triangle hconn x w y
      _ = (SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w y := by
            rw [SimpleGraph.dist_comm]
  have htri_yz : (SimpleGraph.mulCayley S).dist y z ≤
      (SimpleGraph.mulCayley S).dist w y + (SimpleGraph.mulCayley S).dist w z := by
    calc (SimpleGraph.mulCayley S).dist y z
        ≤ (SimpleGraph.mulCayley S).dist y w + (SimpleGraph.mulCayley S).dist w z :=
            connected_dist_triangle hconn y w z
      _ = (SimpleGraph.mulCayley S).dist w y + (SimpleGraph.mulCayley S).dist w z := by
            rw [SimpleGraph.dist_comm]
  have htri_xz : (SimpleGraph.mulCayley S).dist x z ≤
      (SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w z := by
    calc (SimpleGraph.mulCayley S).dist x z
        ≤ (SimpleGraph.mulCayley S).dist x w + (SimpleGraph.mulCayley S).dist w z :=
            connected_dist_triangle hconn x w z
      _ = (SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w z := by
            rw [SimpleGraph.dist_comm]
  have hreal : (min ((SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w y -
      (SimpleGraph.mulCayley S).dist x y)
      ((SimpleGraph.mulCayley S).dist w y + (SimpleGraph.mulCayley S).dist w z -
      (SimpleGraph.mulCayley S).dist y z) : ℝ) ≤
      (((SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w z -
        (SimpleGraph.mulCayley S).dist x z : ℕ) : ℝ) + 4 * (δ : ℝ) + 1 := by
    exact_mod_cast hnat
  have hcast_xz : (((SimpleGraph.mulCayley S).dist w x + (SimpleGraph.mulCayley S).dist w z -
      (SimpleGraph.mulCayley S).dist x z : ℕ) : ℝ) =
      ((SimpleGraph.mulCayley S).dist w x : ℝ) + ((SimpleGraph.mulCayley S).dist w z : ℝ) -
      ((SimpleGraph.mulCayley S).dist x z : ℝ) := by
    rw [Nat.cast_sub htri_xz, Nat.cast_add]
  rw [hcast_xz] at hreal
  rcases le_total
    (((SimpleGraph.mulCayley S).dist w x : ℝ) + ((SimpleGraph.mulCayley S).dist w y : ℝ) -
      ((SimpleGraph.mulCayley S).dist x y : ℝ))
    (((SimpleGraph.mulCayley S).dist w y : ℝ) + ((SimpleGraph.mulCayley S).dist w z : ℝ) -
      ((SimpleGraph.mulCayley S).dist y z : ℝ)) with hle | hle
  · rw [min_eq_left hle] at hreal
    have hle2 : (((SimpleGraph.mulCayley S).dist w x : ℝ) + ((SimpleGraph.mulCayley S).dist w y : ℝ) -
        ((SimpleGraph.mulCayley S).dist x y : ℝ)) / 2 ≤
        (((SimpleGraph.mulCayley S).dist w y : ℝ) + ((SimpleGraph.mulCayley S).dist w z : ℝ) -
        ((SimpleGraph.mulCayley S).dist y z : ℝ)) / 2 := by linarith
    rw [min_eq_left hle2]
    linarith
  · rw [min_eq_right hle] at hreal
    have hle2 : (((SimpleGraph.mulCayley S).dist w y : ℝ) + ((SimpleGraph.mulCayley S).dist w z : ℝ) -
        ((SimpleGraph.mulCayley S).dist y z : ℝ)) / 2 ≤
        (((SimpleGraph.mulCayley S).dist w x : ℝ) + ((SimpleGraph.mulCayley S).dist w y : ℝ) -
        ((SimpleGraph.mulCayley S).dist x y : ℝ)) / 2 := by linarith
    rw [min_eq_right hle2]
    linarith

/-! ### Certified Closure of `HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite` -/

/-- Verbatim statement of `HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite`
from `FormalConjectures/Other/HyperbolicGroupsResiduallyFinite.lean` (unlinked `sorry`). -/
theorem hyperbolic_residuallyFinite :
    ¬ ∀ (G : Type) [Group G] [GroupIsHyperbolic G], Group.ResiduallyFinite G := by
  intro hall
  obtain ⟨G, hGrp, _, hW, hnotRF⟩ := OAI.Release075.main
  have : GroupIsHyperbolic G := groupIsHyperbolic_of_wordHyperbolic hW
  exact hnotRF (hall G)

#print axioms hyperbolic_residuallyFinite

end LeanHarvest.HyperbolicResiduallyFiniteBridge
