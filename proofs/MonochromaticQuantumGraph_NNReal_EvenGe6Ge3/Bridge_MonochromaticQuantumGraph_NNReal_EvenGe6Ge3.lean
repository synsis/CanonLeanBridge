import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Monochromatic Quantum Graph over `ℝ≥0` (Bogdanov's Theorem for Even `N ≥ 6`, `D ≥ 3`)

Standalone pure-Mathlib proof of `MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3`
from `FormalConjectures/Paper/MonochromaticQuantumGraph.lean`.
-/

open scoped NNReal

namespace MonochromaticQuantumGraph

/-- Vertices of $K_N$. -/
abbrev V (N : Nat) := Fin N

/-- Edge label for $K_N$ with endpoint indices in `Fin D`. -/
structure EdgeN (N D : Nat) where
  u : V N
  v : V N
  i : Fin D
  j : Fin D
deriving DecidableEq

/-- Weights on edges. -/
abbrev WeightsN (N D : Nat) (α : Type) := EdgeN N D → α

/-- Helper: build an `EdgeN` from endpoints and endpoint indices. -/
def mkEdge {N D : Nat} (u v : V N) (i j : Fin D) : EdgeN N D :=
  ⟨u, v, i, j⟩

/-- Ordered vertex list $[0, 1, \ldots, N-1]$. -/
def vertices : (N : Nat) → List (V N)
  | 0 => []
  | N + 1 =>
      (0 : Fin (N + 1)) :: (vertices N).map Fin.succ

/-- Chain-equality along a list of vertices. -/
def allEqualList {N D : Nat} (ι : V N → Fin D) (L : List (V N)) : Prop :=
  List.IsChain (fun v w => ι v = ι w) L

/-- All indices equal on `Fin N` (using the canonical ordered vertex list). -/
def allEqual {N D : Nat} (ι : V N → Fin D) : Prop :=
  allEqualList ι (vertices N)

/-- Instance: `allEqualList ι L` is decidable. -/
instance {N D : Nat} (ι : V N → Fin D) (L : List (V N)) :
    Decidable (allEqualList ι L) := by
  letI : DecidableRel (fun v w : V N => ι v = ι w) := fun v w => inferInstance
  unfold allEqualList
  infer_instance

/-- Instance: `allEqual ι` is decidable. -/
instance {N D : Nat} (ι : V N → Fin D) : Decidable (allEqual ι) := by
  unfold allEqual
  infer_instance

/-- Auxiliary perfect-matching sum on a vertex list, using a fuel parameter `n` for termination. -/
def pmSumListAux {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) :
    Nat → List (V N) → α
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs =>
      (vs.map (fun u =>
          W (mkEdge v u (ι v) (ι u)) *
            pmSumListAux W ι n (vs.erase u)
        )).sum

/-- Perfect-matching sum on a list: run `pmSumListAux` with `fuel = L.length`. -/
def pmSumList {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) : α :=
  pmSumListAux W ι L.length L

/-- The perfect-matching sum for $K_N$: use the canonical ordered vertex list `vertices N`. -/
def pmSumN {α : Type} [Semiring α] (N D : Nat)
    (W : WeightsN N D α) (ι : V N → Fin D) : α :=
  pmSumList W ι (vertices N)

/-- The monochromatic quantum graph equation system for $K_N$. -/
def EqSystemN {α : Type} [Semiring α] (N D : Nat) (W : WeightsN N D α) : Prop :=
  ∀ ι : V N → Fin D,
    pmSumN N D W ι =
      (if allEqual ι then (1 : α) else (0 : α))

section ProofHelpers

/-! ### 1. Properties of `vertices` and `allEqual` -/

private lemma vertices_length (N : Nat) : (vertices N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [vertices, ih]

private lemma mem_vertices {N : Nat} (x : V N) : x ∈ vertices N := by
  induction N with
  | zero => exact x.elim0
  | succ N ih =>
    cases x using Fin.cases with
    | zero => simp [vertices]
    | succ i =>
      simp only [vertices, List.mem_cons, List.mem_map]
      exact Or.inr ⟨i, ih i, rfl⟩

private lemma vertices_pairwise_lt (N : Nat) : (vertices N).Pairwise (· < ·) := by
  induction N with
  | zero => simp [vertices]
  | succ N ih =>
    simp only [vertices, List.pairwise_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact Fin.succ_pos i
    · rw [List.pairwise_map]
      exact ih.imp (fun h => Fin.succ_lt_succ_iff.mpr h)

private lemma allEqual_const {N D : Nat} (c : Fin D) :
    allEqual (N := N) (fun _ => c) := by
  unfold allEqual allEqualList
  exact List.isChain_iff_getElem.mpr fun _ _ => rfl

private lemma eq_of_allEqualList {N D : Nat} {ι : V N → Fin D} {L : List (V N)}
    (h : allEqualList ι L) {a b : V N} (ha : a ∈ L) (hb : b ∈ L) : ι a = ι b := by
  induction L generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      rw [ha, hb]
    | cons y ys =>
      have hxy : ι x = ι y := by
        simpa [allEqualList] using (List.isChain_cons_cons.mp h).1
      have htail : allEqualList ι (y :: ys) := (List.isChain_cons_cons.mp h).2
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact hxy.trans (ih htail List.mem_cons_self hb')
      · exact (hxy.trans (ih htail List.mem_cons_self ha')).symm
      · exact ih htail ha' hb'

private lemma notMem_erase_of_pairwise_lt {N : Nat} {L : List (V N)}
    (hpair : L.Pairwise (· < ·)) (u : V N) : u ∉ L.erase u := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hlt := (List.pairwise_cons.mp hpair).1
    have hxs := (List.pairwise_cons.mp hpair).2
    by_cases hxu : x = u
    · subst hxu
      simp only [List.erase_cons_head]
      exact fun hu => lt_irrefl x (hlt x hu)
    · rw [List.erase_cons_tail (by simp [hxu])]
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hxu, ih hxs⟩

private lemma not_allEqual_of_ne {N D : Nat} {ι : V N → Fin D} {a b : V N} (hab : ι a ≠ ι b) :
    ¬ allEqual ι := fun h =>
  hab (eq_of_allEqualList h (mem_vertices a) (mem_vertices b))

/-! ### 2. Bridging `pmSumN` over `ℝ≥0` to Fixed-Point-Free Involutions -/

/-- A fixed-point-free involution on `Fin N` (a perfect matching of `K_N`). -/
private structure PerfMatch (N : Nat) where
  toFun : V N → V N
  invol : ∀ x, toFun (toFun x) = x
  no_fix : ∀ x, toFun x ≠ x

private lemma pmSumListAux_extract {N D : Nat} (W : WeightsN N D ℝ≥0) (ι : V N → Fin D) :
    ∀ (k : Nat) (L : List (V N)),
      L.length = 2 * k → L.Pairwise (· < ·) → pmSumListAux W ι (2 * k) L ≠ 0 →
      ∃ f : V N → V N,
        (∀ x ∈ L, f x ∈ L ∧ f (f x) = x ∧ f x ≠ x) ∧
        (∀ x ∈ L, x < f x → W (mkEdge x (f x) (ι x) (ι (f x))) ≠ 0) := by
  intro k
  induction k with
  | zero =>
    intro L hlen _ _
    have hL : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hL
    exact ⟨id, by simp, by simp⟩
  | succ k ih =>
    intro L hlen hpair hne
    rcases L with _ | ⟨v, _ | ⟨u0, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · set vs := u0 :: rest
      have hvs_len : vs.length = 2 * k + 1 := by simp [vs] at hlen ⊢; omega
      have hv_lt : ∀ w ∈ vs, v < w := (List.pairwise_cons.mp hpair).1
      have hvs_pair : vs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hvs_nodup : vs.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hvs_pair
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k] at hne
      have hsum_ne : (vs.map (fun u =>
          W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι (2 * k) (vs.erase u))).sum ≠ 0 := by
        simpa [pmSumListAux, vs] using hne
      have hex : ∃ u ∈ vs,
          W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι (2 * k) (vs.erase u) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hsum_ne
        exact List.sum_eq_zero fun r hr => by
          rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
          exact hall u hu
      obtain ⟨u, hu_mem, hprod_ne⟩ := hex
      have hW_ne : W (mkEdge v u (ι v) (ι u)) ≠ 0 := left_ne_zero_of_mul hprod_ne
      have hrec_ne : pmSumListAux W ι (2 * k) (vs.erase u) ≠ 0 := right_ne_zero_of_mul hprod_ne
      have herase_len : (vs.erase u).length = 2 * k := by
        rw [List.length_erase_of_mem hu_mem, hvs_len]; omega
      have herase_pair : (vs.erase u).Pairwise (· < ·) := hvs_pair.sublist List.erase_sublist
      obtain ⟨g, hg_inv, hg_W⟩ := ih (vs.erase u) herase_len herase_pair hrec_ne
      let f : V N → V N := fun x => if x = v then u else if x = u then v else g x
      have hvu : v < u := hv_lt u hu_mem
      have hv_ne_u : v ≠ u := ne_of_lt hvu
      have hv_not_vs : v ∉ vs := fun h => lt_irrefl v (hv_lt v h)
      have hv_not_er : v ∉ vs.erase u := fun h => hv_not_vs (List.mem_of_mem_erase h)
      have hu_not_er : u ∉ vs.erase u := notMem_erase_of_pairwise_lt hvs_pair u
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        by_cases hxv : x = v
        · have hfx : f x = u := by simp [f, hxv]
          rw [hfx]
          refine ⟨List.mem_cons_of_mem v hu_mem, ?_, ?_⟩
          · simp [f, hv_ne_u.symm, hxv]
          · exact hxv ▸ hv_ne_u.symm
        · by_cases hxu : x = u
          · have hfx : f x = v := by simp [f, hxu, hv_ne_u.symm]
            rw [hfx]
            refine ⟨List.mem_cons_self, ?_, ?_⟩
            · simp [f, hxu]
            · exact hxu ▸ hv_ne_u
          · have hx_vs : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hx_er : x ∈ vs.erase u := (List.mem_erase_of_ne hxu).mpr hx_vs
            obtain ⟨hgx_er, hggx, hgx_ne⟩ := hg_inv x hx_er
            have hgx_ne_v : g x ≠ v := fun h => hv_not_er (h ▸ hgx_er)
            have hgx_ne_u : g x ≠ u := fun h => hu_not_er (h ▸ hgx_er)
            have hfx : f x = g x := by simp [f, hxv, hxu]
            rw [hfx]
            refine ⟨List.mem_cons_of_mem v (List.mem_of_mem_erase hgx_er), ?_, hgx_ne⟩
            simp [f, hgx_ne_v, hgx_ne_u, hggx]
      · intro x hx hx_lt
        by_cases hxv : x = v
        · subst hxv
          simpa [f] using hW_ne
        · by_cases hxu : x = u
          · have hfx : f x = v := by simp [f, hxu, hv_ne_u.symm]
            rw [hfx, hxu] at hx_lt
            exact absurd (lt_trans hvu hx_lt) (lt_irrefl v)
          · have hx_vs : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hx_er : x ∈ vs.erase u := (List.mem_erase_of_ne hxu).mpr hx_vs
            have hfx : f x = g x := by simp [f, hxv, hxu]
            rw [hfx] at hx_lt ⊢
            exact hg_W x hx_er hx_lt

private lemma exists_matching_of_color {N D : Nat} (hEven : Even N)
    {W : WeightsN N D ℝ≥0} (hW : EqSystemN N D W) (c : Fin D) :
    ∃ M : PerfMatch N, ∀ x : V N, x < M.toFun x → W (mkEdge x (M.toFun x) c c) ≠ 0 := by
  rcases hEven with ⟨k, hk⟩
  have h1 : pmSumN N D W (fun _ => c) = 1 := by
    rw [hW (fun _ => c), ite_eq_left (allEqual_const c)]
  have hne : pmSumListAux W (fun _ => c) (2 * k) (vertices N) ≠ 0 := by
    have hlen : (vertices N).length = 2 * k := by rw [vertices_length]; omega
    have hpm : pmSumN N D W (fun _ => c) = pmSumListAux W (fun _ => c) (2 * k) (vertices N) := by
      unfold pmSumN pmSumList; rw [hlen]
    rw [← hpm, h1]
    exact one_ne_zero
  obtain ⟨f, hf_inv, hf_W⟩ := pmSumListAux_extract W (fun _ => c) k (vertices N)
    (by rw [vertices_length]; omega) (vertices_pairwise_lt N) hne
  exact ⟨⟨f, fun x => (hf_inv x (mem_vertices x)).2.1, fun x => (hf_inv x (mem_vertices x)).2.2⟩,
    fun x hx => hf_W x (mem_vertices x) hx⟩

private lemma pmSumListAux_ne_zero_of_matching {N D : Nat} (W : WeightsN N D ℝ≥0)
    (ι : V N → Fin D) (M : PerfMatch N)
    (hM_W : ∀ x : V N, x < M.toFun x → W (mkEdge x (M.toFun x) (ι x) (ι (M.toFun x))) ≠ 0) :
    ∀ (k : Nat) (L : List (V N)),
      L.length = 2 * k → L.Pairwise (· < ·) → (∀ x ∈ L, M.toFun x ∈ L) →
      pmSumListAux W ι (2 * k) L ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro L hlen _ _
    simp [pmSumListAux]
  | succ k ih =>
    intro L hlen hpair hclosed
    rcases L with _ | ⟨v, _ | ⟨u0, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · set vs := u0 :: rest
      have hvs_len : vs.length = 2 * k + 1 := by simp [vs] at hlen ⊢; omega
      have hv_lt : ∀ w ∈ vs, v < w := (List.pairwise_cons.mp hpair).1
      have hvs_pair : vs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hvs_nodup : vs.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hvs_pair
      set u := M.toFun v
      have hu_in_L : u ∈ v :: vs := hclosed v List.mem_cons_self
      have hu_mem : u ∈ vs := (List.mem_cons.mp hu_in_L).resolve_left (M.no_fix v)
      have hvu : v < u := hv_lt u hu_mem
      have hW_ne : W (mkEdge v u (ι v) (ι u)) ≠ 0 := hM_W v hvu
      have herase_len : (vs.erase u).length = 2 * k := by
        rw [List.length_erase_of_mem hu_mem, hvs_len]; omega
      have herase_pair : (vs.erase u).Pairwise (· < ·) := hvs_pair.sublist List.erase_sublist
      have herase_closed : ∀ x ∈ vs.erase u, M.toFun x ∈ vs.erase u := by
        intro x hx
        have hx_vs : x ∈ vs := List.mem_of_mem_erase hx
        have hx_ne_v : x ≠ v := fun h => lt_irrefl v (h ▸ hv_lt x hx_vs)
        have hx_ne_u : x ≠ u := fun h => notMem_erase_of_pairwise_lt hvs_pair u (h ▸ hx)
        have hMx_in_L : M.toFun x ∈ v :: vs := hclosed x (List.mem_cons_of_mem v hx_vs)
        have hMx_ne_v : M.toFun x ≠ v := fun h => hx_ne_u (by rw [← M.invol x, h])
        have hMx_ne_u : M.toFun x ≠ u := fun h => hx_ne_v (by rw [← M.invol x, h, M.invol v])
        exact (List.mem_erase_of_ne hMx_ne_u).mpr ((List.mem_cons.mp hMx_in_L).resolve_left hMx_ne_v)
      have hrec_ne : pmSumListAux W ι (2 * k) (vs.erase u) ≠ 0 :=
        ih (vs.erase u) herase_len herase_pair herase_closed
      have hterm_ne : W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι (2 * k) (vs.erase u) ≠ 0 :=
        mul_ne_zero hW_ne hrec_ne
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      intro hzero
      have hsum_zero : (vs.map (fun w =>
          W (mkEdge v w (ι v) (ι w)) * pmSumListAux W ι (2 * k) (vs.erase w))).sum = 0 := by
        simpa [pmSumListAux, vs] using hzero
      have hall_zero : ∀ r ∈ vs.map (fun w =>
          W (mkEdge v w (ι v) (ι w)) * pmSumListAux W ι (2 * k) (vs.erase w)), r = 0 := by
        intro r hr
        have hle : r ≤ (vs.map (fun w =>
            W (mkEdge v w (ι v) (ι w)) * pmSumListAux W ι (2 * k) (vs.erase w))).sum :=
          List.single_le_sum (fun _ _ => bot_le) r hr
        rw [hsum_zero] at hle
        exact le_antisymm hle bot_le
      exact hterm_ne (hall_zero _ (List.mem_map_of_mem hu_mem))

/-- **Forbidden Principle (★)**: No non-constant coloring `ι` can admit a perfect matching `M`
whose every edge `{x, M x}` is a monochromatic edge of one of `M₀, M₁, M₂`. -/
private lemma no_mixed_matching {N D : Nat} (hEven : Even N)
    {W : WeightsN N D ℝ≥0} (hW : EqSystemN N D W)
    {c₀ c₁ c₂ : Fin D} {M₀ M₁ M₂ : PerfMatch N}
    (hM₀ : ∀ x, x < M₀.toFun x → W (mkEdge x (M₀.toFun x) c₀ c₀) ≠ 0)
    (hM₁ : ∀ x, x < M₁.toFun x → W (mkEdge x (M₁.toFun x) c₁ c₁) ≠ 0)
    (hM₂ : ∀ x, x < M₂.toFun x → W (mkEdge x (M₂.toFun x) c₂ c₂) ≠ 0)
    (M : PerfMatch N) (ι : V N → Fin D)
    (hnonconst : ∃ a b : V N, ι a ≠ ι b)
    (hcompat : ∀ x : V N, ι (M.toFun x) = ι x ∧
      ((ι x = c₀ ∧ M.toFun x = M₀.toFun x) ∨
       (ι x = c₁ ∧ M.toFun x = M₁.toFun x) ∨
       (ι x = c₂ ∧ M.toFun x = M₂.toFun x))) :
    False := by
  rcases hnonconst with ⟨a, b, hab⟩
  have hzero : pmSumN N D W ι = 0 := by
    rw [hW ι, ite_eq_right (not_allEqual_of_ne hab)]
  rcases hEven with ⟨k, hk⟩
  have hlen : (vertices N).length = 2 * k := by rw [vertices_length]; omega
  have hpm_ne : pmSumN N D W ι ≠ 0 := by
    unfold pmSumN pmSumList
    rw [hlen]
    refine pmSumListAux_ne_zero_of_matching W ι M ?_ k (vertices N) hlen
      (vertices_pairwise_lt N) (fun x _ => mem_vertices _)
    intro x hx
    rcases hcompat x with ⟨hι_eq, ⟨h0, hm0⟩ | ⟨h1, hm1⟩ | ⟨h2, hm2⟩⟩
    · rw [hι_eq, h0, hm0]; exact hM₀ x (hm0 ▸ hx)
    · rw [hι_eq, h1, hm1]; exact hM₁ x (hm1 ▸ hx)
    · rw [hι_eq, h2, hm2]; exact hM₂ x (hm2 ▸ hx)
  exact hpm_ne hzero

/-! ### 3. Cyclic Geometry of `M₀ ∪ M₁` and Crossing Chords of `M₂` -/

/-- Clockwise distance from `a` to `b` on `Fin N`. -/
private def distCW {N : Nat} (a b : V N) : Nat := (b.1 + N - a.1) % N

private lemma distCW_lt {N : Nat} (hN : 0 < N) (a b : V N) : distCW a b < N :=
  Nat.mod_lt _ hN

private lemma distCW_self {N : Nat} (a : V N) : distCW a a = 0 := by
  unfold distCW
  have : a.1 + N - a.1 = N := by omega
  rw [this, Nat.mod_self]

private lemma distCW_eq_zero_iff {N : Nat} (a b : V N) : distCW a b = 0 ↔ a = b := by
  unfold distCW
  constructor
  · intro h
    have ha := a.2; have hb := b.2
    have hdvd : N ∣ b.1 + N - a.1 := Nat.dvd_of_mod_eq_zero h
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0] at hq; omega
    have hq_lt2 : q < 2 := by
      by_contra h2
      have : 2 * N ≤ N * q := by nlinarith
      omega
    have hq1 : q = 1 := by omega
    rw [hq1, Nat.mul_one] at hq
    exact Fin.ext (by omega)
  · rintro rfl; exact distCW_self a

private lemma distCW_add_symm {N : Nat} {a b : V N} (hab : a ≠ b) :
    distCW a b + distCW b a = N := by
  unfold distCW
  have ha := a.2; have hb := b.2
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  by_cases hlt : a.1 < b.1
  · have h1 : (b.1 + N - a.1) % N = b.1 - a.1 := by
      have : b.1 + N - a.1 = (b.1 - a.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.1 + N - b.1) % N = a.1 + N - b.1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have h1 : (b.1 + N - a.1) % N = b.1 + N - a.1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (a.1 + N - b.1) % N = a.1 - b.1 := by
      have : a.1 + N - b.1 = (a.1 - b.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

private lemma distCW_parity {N : Nat} (hEven : Even N) (a b : V N) :
    distCW a b % 2 = (a.1 + b.1) % 2 := by
  rcases hEven with ⟨k, hk⟩
  unfold distCW
  have ha := a.2; have hb := b.2
  by_cases hle : a.1 ≤ b.1
  · have h1 : (b.1 + N - a.1) % N = b.1 - a.1 := by
      have : b.1 + N - a.1 = (b.1 - a.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]; omega
  · have h1 : (b.1 + N - a.1) % N = b.1 + N - a.1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega

private lemma distCW_inj {N : Nat} (u x y : V N) (heq : distCW u x = distCW u y) : x = y := by
  unfold distCW at heq
  have hu := u.2; have hx := x.2; have hy := y.2
  apply Fin.ext
  by_cases h1 : u.1 ≤ x.1 <;> by_cases h2 : u.1 ≤ y.1
  · have e1 : (x.1 + N - u.1) % N = x.1 - u.1 := by
      have : x.1 + N - u.1 = (x.1 - u.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (y.1 + N - u.1) % N = y.1 - u.1 := by
      have : y.1 + N - u.1 = (y.1 - u.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2] at heq; omega
  · have e1 : (x.1 + N - u.1) % N = x.1 - u.1 := by
      have : x.1 + N - u.1 = (x.1 - u.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (y.1 + N - u.1) % N = y.1 + N - u.1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2] at heq; omega
  · have e1 : (x.1 + N - u.1) % N = x.1 + N - u.1 := Nat.mod_eq_of_lt (by omega)
    have e2 : (y.1 + N - u.1) % N = y.1 - u.1 := by
      have : y.1 + N - u.1 = (y.1 - u.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2] at heq; omega
  · have e1 : (x.1 + N - u.1) % N = x.1 + N - u.1 := Nat.mod_eq_of_lt (by omega)
    have e2 : (y.1 + N - u.1) % N = y.1 + N - u.1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2] at heq; omega

private def finNext {N : Nat} (hN : 0 < N) (x : V N) : V N :=
  ⟨(x.1 + 1) % N, Nat.mod_lt _ hN⟩

private def finPrev {N : Nat} (hN : 0 < N) (x : V N) : V N :=
  ⟨(x.1 + N - 1) % N, Nat.mod_lt _ hN⟩

private lemma finNext_val {N : Nat} (hN : 0 < N) (x : V N) :
    (finNext hN x).1 = (x.1 + 1) % N := rfl

private lemma finPrev_val {N : Nat} (hN : 0 < N) (x : V N) :
    (finPrev hN x).1 = (x.1 + N - 1) % N := rfl

private lemma distCW_finNext {N : Nat} (hN : 0 < N) (a x : V N) :
    distCW a (finNext hN x) = (distCW a x + 1) % N := by
  unfold distCW
  rw [finNext_val]
  have ha := a.2; have hx := x.2
  by_cases hlast : x.1 + 1 = N
  · rw [hlast, Nat.mod_self]
    have h2 : (0 + N - a.1) % N = (N - a.1) % N := by simp
    have h3 : (x.1 + N - a.1) % N = (2 * N - 1 - a.1) % N := by congr 1; omega
    rw [h2, h3]
    by_cases ha0 : a.1 = 0
    · rw [ha0]; simp
      rw [show 2 * N - 1 + 1 = 2 * N by omega, Nat.mul_mod_left]
    · have hA : (N - a.1) % N = N - a.1 := Nat.mod_eq_of_lt (by omega)
      have hB : (2 * N - 1 - a.1) % N = N - 1 - a.1 := by
        have hr : 2 * N - 1 - a.1 = (N - 1 - a.1) + N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hA, hB]
      have : N - 1 - a.1 + 1 = N - a.1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hlt : x.1 + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : (x.1 + 1) + N - a.1 = (x.1 + N - a.1) + 1 := by omega
    rw [h2]
    simp [Nat.add_mod]

private lemma distCW_finPrev {N : Nat} (hN : 0 < N) (a x : V N) :
    distCW a (finPrev hN x) = (distCW a x + N - 1) % N := by
  have hnext : finNext hN (finPrev hN x) = x := by
    apply Fin.ext
    rw [finNext_val, finPrev_val]
    have hx := x.2
    by_cases hx0 : x.1 = 0
    · rw [hx0]; simp [Nat.mod_eq_of_lt (show N - 1 < N by omega), Nat.sub_add_cancel hN]
    · have h1 : (x.1 + N - 1) % N = x.1 - 1 := by
        have hr : x.1 + N - 1 = (x.1 - 1) + N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hx]
  have hd := distCW_finNext hN a (finPrev hN x)
  rw [hnext] at hd
  have hlt1 := distCW_lt hN a (finPrev hN x)
  have hlt2 := distCW_lt hN a x
  by_cases h0 : distCW a (finPrev hN x) + 1 = N
  · have hx0 : distCW a x = 0 := by rw [hd, h0, Nat.mod_self]
    rw [hx0]; simp [Nat.mod_eq_of_lt (show N - 1 < N by omega)]; omega
  · have hstep : distCW a x = distCW a (finPrev hN x) + 1 := by
      rw [hd, Nat.mod_eq_of_lt (by omega)]
    rw [hstep]
    have hr : distCW a (finPrev hN x) + 1 + N - 1 = distCW a (finPrev hN x) + N := by omega
    rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]

/-- Canonical alternating matchings on `Fin N` (for even `N > 0`):
`stdM₀` pairs `2j ↔ 2j + 1`, `stdM₁` pairs `2j + 1 ↔ (2j + 2) % N`. -/
private def stdM₀ {N : Nat} (hEven : Even N) (hN : 0 < N) : PerfMatch N where
  toFun x := if x.1 % 2 = 0 then finNext hN x else finPrev hN x
  invol x := by
    rcases hEven with ⟨k, hk⟩
    have hx := x.2
    by_cases he : x.1 % 2 = 0
    · have h1 : (finNext hN x).1 = x.1 + 1 := by
        rw [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
      have ho : (finNext hN x).1 % 2 ≠ 0 := by rw [h1]; omega
      simp only [he, ↓reduceIte, ho]
      apply Fin.ext
      rw [finPrev_val, h1]
      have hr : x.1 + 1 + N - 1 = x.1 + N := by omega
      rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have h1 : (finPrev hN x).1 = x.1 - 1 := by
        rw [finPrev_val]
        have hr : x.1 + N - 1 = (x.1 - 1) + N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have he' : (finPrev hN x).1 % 2 = 0 := by rw [h1]; omega
      simp only [he, ↓reduceIte, he']
      apply Fin.ext
      rw [finNext_val, h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hx]
  no_fix x := by
    rcases hEven with ⟨k, hk⟩
    have hx := x.2
    by_cases he : x.1 % 2 = 0
    · simp only [he, ↓reduceIte]
      intro h
      have h1 : (finNext hN x).1 = x.1 + 1 := by rw [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg Fin.val h
      omega
    · simp only [he, ↓reduceIte]
      intro h
      have h1 : (finPrev hN x).1 = x.1 - 1 := by
        rw [finPrev_val]
        have hr : x.1 + N - 1 = (x.1 - 1) + N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have := congrArg Fin.val h
      omega

private def stdM₁ {N : Nat} (hEven : Even N) (hN : 0 < N) : PerfMatch N where
  toFun x := if x.1 % 2 = 1 then finNext hN x else finPrev hN x
  invol x := by
    rcases hEven with ⟨k, hk⟩
    have hx := x.2
    by_cases ho : x.1 % 2 = 1
    · have hnext_even : (finNext hN x).1 % 2 ≠ 1 := by
        rw [finNext_val]
        by_cases hlast : x.1 + 1 = N
        · rw [hlast, Nat.mod_self]; omega
        · have hlt : x.1 + 1 < N := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
      simp only [ho, ↓reduceIte, hnext_even]
      apply Fin.ext
      rw [finPrev_val, finNext_val]
      by_cases hlast : x.1 + 1 = N
      · rw [hlast, Nat.mod_self]
        have hlt : N - 1 < N := by omega
        simp [Nat.mod_eq_of_lt hlt]; omega
      · have hlt : x.1 + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hr : x.1 + 1 + N - 1 = x.1 + N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hprev_odd : (finPrev hN x).1 % 2 = 1 := by
        rw [finPrev_val]
        by_cases hx0 : x.1 = 0
        · rw [hx0]; simp [Nat.mod_eq_of_lt (show N - 1 < N by omega)]; omega
        · have hr : x.1 + N - 1 = (x.1 - 1) + N := by omega
          have hlt : x.1 - 1 < N := by omega
          rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
      simp only [ho, ↓reduceIte, hprev_odd]
      apply Fin.ext
      rw [finNext_val, finPrev_val]
      by_cases hx0 : x.1 = 0
      · rw [hx0]; simp [Nat.mod_eq_of_lt (show N - 1 < N by omega), Nat.sub_add_cancel hN]
      · have hr : x.1 + N - 1 = (x.1 - 1) + N := by omega
        have hlt : x.1 - 1 < N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
          Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hx]
  no_fix x := by
    rcases hEven with ⟨k, hk⟩
    have hx := x.2
    by_cases ho : x.1 % 2 = 1
    · simp only [ho, ↓reduceIte]
      intro h
      have hv := congrArg Fin.val h
      rw [finNext_val] at hv
      by_cases hlast : x.1 + 1 = N
      · rw [hlast, Nat.mod_self] at hv; omega
      · have hlt : x.1 + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · simp only [ho, ↓reduceIte]
      intro h
      have hv := congrArg Fin.val h
      rw [finPrev_val] at hv
      by_cases hx0 : x.1 = 0
      · rw [hx0] at hv; simp [Nat.mod_eq_of_lt (show N - 1 < N by omega)] at hv; omega
      · have hr : x.1 + N - 1 = (x.1 - 1) + N := by omega
        have hlt : x.1 - 1 < N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hv; omega

/-- Crossing-chord theorem on the standard alternating Hamiltonian cycle `stdM₀ ∪ stdM₁` of even
length `N ≥ 6`: for any third perfect matching `σ`, there is a mixed perfect matching using edges
of `stdM₀, stdM₁, σ` with at least two distinct colors. -/
private lemma exists_mixed_of_std_cycle {N : Nat} (hN6 : 6 ≤ N) (hEven : Even N)
    (σ : PerfMatch N) :
    ∃ (M : PerfMatch N) (col : V N → Fin 3),
      (∃ a b : V N, col a ≠ col b) ∧
      ∀ x : V N, col (M.toFun x) = col x ∧
        ((col x = 0 ∧ M.toFun x = (stdM₀ hEven (by omega)).toFun x) ∨
         (col x = 1 ∧ M.toFun x = (stdM₁ hEven (by omega)).toFun x) ∨
         (col x = 2 ∧ M.toFun x = σ.toFun x)) := by
  have hN : 0 < N := by omega
  set m0 := stdM₀ hEven hN
  set m1 := stdM₁ hEven hN
  by_cases h_opp : ∃ u : V N, u.1 % 2 ≠ (σ.toFun u).1 % 2
  · -- Case 1: Some chord {u, v} of σ connects opposite parities on the cycle.
    obtain ⟨u, hu_opp⟩ := h_opp
    set v := σ.toFun u
    let fA1 : PerfMatch N := if u.1 % 2 = 0 then m1 else m0
    let cA1 : Fin 3 := if u.1 % 2 = 0 then 1 else 0
    let fA2 : PerfMatch N := if u.1 % 2 = 0 then m0 else m1
    let cA2 : Fin 3 := if u.1 % 2 = 0 then 0 else 1
    have hA1_closed : ∀ x : V N, (0 < distCW u x ∧ distCW u x < distCW u v) →
        0 < distCW u (fA1.toFun x) ∧ distCW u (fA1.toFun x) < distCW u v := by
      intro x ⟨hpos, hlt⟩
      have huv_odd : distCW u v % 2 = 1 := by rw [distCW_parity hEven]; omega
      have huv_lt := distCW_lt hN u v
      by_cases hue : u.1 % 2 = 0
      · simp only [fA1, hue, ↓reduceIte, m1, stdM₁]
        by_cases hxo : x.1 % 2 = 1
        · simp only [hxo, ↓reduceIte]
          rw [distCW_finNext]
          have hux_odd : distCW u x % 2 = 1 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + 1 < N := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · simp only [hxo, ↓reduceIte]
          rw [distCW_finPrev]
          have hux_even : distCW u x % 2 = 0 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [fA1, hue, ↓reduceIte, m0, stdM₀]
        by_cases hxe : x.1 % 2 = 0
        · simp only [hxe, ↓reduceIte]
          rw [distCW_finNext]
          have hux_odd : distCW u x % 2 = 1 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + 1 < N := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · simp only [hxe, ↓reduceIte]
          rw [distCW_finPrev]
          have hux_even : distCW u x % 2 = 0 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hA2_closed : ∀ x : V N, distCW u v < distCW u x →
        distCW u v < distCW u (fA2.toFun x) := by
      intro x hgt
      have huv_odd : distCW u v % 2 = 1 := by rw [distCW_parity hEven]; omega
      have hux_lt := distCW_lt hN u x
      by_cases hue : u.1 % 2 = 0
      · simp only [fA2, hue, ↓reduceIte, m0, stdM₀]
        by_cases hxe : x.1 % 2 = 0
        · simp only [hxe, ↓reduceIte]
          rw [distCW_finNext]
          have hux_even : distCW u x % 2 = 0 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + 1 < N := by rcases hEven with ⟨k, hk⟩; omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · simp only [hxe, ↓reduceIte]
          rw [distCW_finPrev]
          have hux_odd : distCW u x % 2 = 1 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [fA2, hue, ↓reduceIte, m1, stdM₁]
        by_cases hxo : x.1 % 2 = 1
        · simp only [hxo, ↓reduceIte]
          rw [distCW_finNext]
          have hux_even : distCW u x % 2 = 0 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + 1 < N := by rcases hEven with ⟨k, hk⟩; omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · simp only [hxo, ↓reduceIte]
          rw [distCW_finPrev]
          have hux_odd : distCW u x % 2 = 1 := by rw [distCW_parity hEven]; omega
          have h1 : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    let fM : V N → V N := fun x =>
      if x = u ∨ x = v then σ.toFun x
      else if distCW u x < distCW u v then fA1.toFun x
      else fA2.toFun x
    let col : V N → Fin 3 := fun x =>
      if x = u ∨ x = v then 2
      else if distCW u x < distCW u v then cA1
      else cA2
    have hM_invol : ∀ x, fM (fM x) = x := by
      intro x
      by_cases huv_x : x = u ∨ x = v
      · have hσ : σ.toFun x = u ∨ σ.toFun x = v := by
          rcases huv_x with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (σ.invol u)
        simp only [fM, huv_x, hσ, ↓reduceIte, σ.invol]
      · have hpos : 0 < distCW u x := by
          have := (distCW_eq_zero_iff u x).not.mpr (fun h => huv_x (Or.inl h.symm)); omega
        have hne_uv : distCW u x ≠ distCW u v := fun heq => huv_x (Or.inr (distCW_inj u x v heq))
        by_cases hlt : distCW u x < distCW u v
        · have ⟨h1, h2⟩ := hA1_closed x ⟨hpos, hlt⟩
          have hnot : ¬(fA1.toFun x = u ∨ fA1.toFun x = v) := by
            rintro (he | he)
            · rw [he, distCW_self] at h1; omega
            · rw [he] at h2; omega
          simp only [fM, huv_x, hlt, hnot, h2, ↓reduceIte, fA1.invol]
        · have hgt : distCW u v < distCW u x := by omega
          have h2 := hA2_closed x hgt
          have hnot : ¬(fA2.toFun x = u ∨ fA2.toFun x = v) := by
            rintro (he | he)
            · rw [he, distCW_self] at h2; omega
            · rw [he] at h2; omega
          have hnot_lt : ¬(distCW u (fA2.toFun x) < distCW u v) := by omega
          simp only [fM, huv_x, hlt, hnot, hnot_lt, ↓reduceIte, fA2.invol]
    have hM_nofix : ∀ x, fM x ≠ x := by
      intro x
      dsimp only [fM]
      split_ifs
      · exact σ.no_fix x
      · exact fA1.no_fix x
      · exact fA2.no_fix x
    refine ⟨⟨fM, hM_invol, hM_nofix⟩, col, ?_, ?_⟩
    · have hex_y : ∃ y : V N, y ≠ u ∧ y ≠ v := by
        have hlt : ({u, v} : Finset (V N)).card < (Finset.univ : Finset (V N)).card := by
          have hc : ({u, v} : Finset (V N)).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨y, by simp_all⟩
      obtain ⟨y, hyu, hyv⟩ := hex_y
      refine ⟨u, y, ?_⟩
      have hcu : col u = 2 := by simp [col]
      have hcy : col y ≠ 2 := by
        have hnot : ¬(y = u ∨ y = v) := by tauto
        dsimp only [col]
        rw [ite_eq_right hnot]
        split_ifs <;> (dsimp only [cA1, cA2]; split_ifs <;> decide)
      omega
    · intro x
      by_cases huv_x : x = u ∨ x = v
      · have hσ : σ.toFun x = u ∨ σ.toFun x = v := by
          rcases huv_x with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (σ.invol u)
        simp [fM, col, huv_x, hσ]
      · have hpos : 0 < distCW u x := by
          have := (distCW_eq_zero_iff u x).not.mpr (fun h => huv_x (Or.inl h.symm)); omega
        have hne_uv : distCW u x ≠ distCW u v := fun heq => huv_x (Or.inr (distCW_inj u x v heq))
        by_cases hlt : distCW u x < distCW u v
        · have ⟨h1, h2⟩ := hA1_closed x ⟨hpos, hlt⟩
          have hnot : ¬(fA1.toFun x = u ∨ fA1.toFun x = v) := by
            rintro (he | he)
            · rw [he, distCW_self] at h1; omega
            · rw [he] at h2; omega
          simp only [fM, col, huv_x, hlt, hnot, h2, ↓reduceIte, true_and]
          by_cases hue : u.1 % 2 = 0
          · exact Or.inr (Or.inl ⟨by simp [cA1, hue], by simp [fA1, hue, m1]⟩)
          · exact Or.inl ⟨by simp [cA1, hue], by simp [fA1, hue, m0]⟩
        · have hgt : distCW u v < distCW u x := by omega
          have h2 := hA2_closed x hgt
          have hnot : ¬(fA2.toFun x = u ∨ fA2.toFun x = v) := by
            rintro (he | he)
            · rw [he, distCW_self] at h2; omega
            · rw [he] at h2; omega
          have hnot_lt : ¬(distCW u (fA2.toFun x) < distCW u v) := by omega
          simp only [fM, col, huv_x, hlt, hnot, hnot_lt, ↓reduceIte, true_and]
          by_cases hue : u.1 % 2 = 0
          · exact Or.inl ⟨by simp [cA2, hue], by simp [fA2, hue, m0]⟩
          · exact Or.inr (Or.inl ⟨by simp [cA2, hue], by simp [fA2, hue, m1]⟩)
  · -- Case 2: Every chord of σ connects same-parity vertices.
    push Not at h_opp
    have hne_univ : (Finset.univ : Finset (V N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image (Finset.univ : Finset (V N))
      (fun x => distCW x (σ.toFun x)) hne_univ
    set v := σ.toFun u
    have huv : u ≠ v := (σ.no_fix u).symm
    have hduv_even : distCW u v % 2 = 0 := by
      have hp := h_opp u
      rw [distCW_parity hEven]; omega
    have hduv_ge2 : 2 ≤ distCW u v := by
      have := (distCW_eq_zero_iff u v).not.mpr huv; omega
    set w := finNext hN u
    set z := σ.toFun w
    have hduw : distCW u w = 1 := by
      rw [distCW_finNext, distCW_self]; exact Nat.mod_eq_of_lt (by omega)
    have hw_par : w.1 % 2 ≠ u.1 % 2 := by
      rcases hEven with ⟨k, hk⟩
      have hu := u.2
      rw [finNext_val]
      by_cases hlast : u.1 + 1 = N
      · rw [hlast, Nat.mod_self]; omega
      · have hlt : u.1 + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
    have hz_par : z.1 % 2 ≠ u.1 % 2 := by rw [← h_opp w]; exact hw_par
    have hduz_odd : distCW u z % 2 = 1 := by rw [distCW_parity hEven]; omega
    have hduz_gt_duv : distCW u v < distCW u z := by
      by_contra hle
      have hlt_z : distCW u z < distCW u v := by omega
      have hlt_z_ne1 : distCW u z ≠ 1 := fun h1 =>
        σ.no_fix w (distCW_inj u z w (h1.trans hduw.symm))
      have hduz_ge3 : 3 ≤ distCW u z := by omega
      have hdwz : distCW w z = distCW u z - 1 := by
        have htri : (distCW u w + distCW w z) % N = distCW u z := by
          unfold distCW
          have hu := u.2; have hw2 := w.2; have hz2 := z.2
          rw [← Nat.add_mod]
          have hr : (w.1 + N - u.1) + (z.1 + N - w.1) = (z.1 + N - u.1) + N := by omega
          rw [hr, Nat.add_mod_right]
        rw [hduw] at htri
        have hlt_wz := distCW_lt hN w z
        by_cases hlast : 1 + distCW w z = N
        · rw [hlast, Nat.mod_self] at htri; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at htri; omega
      have hmin_w : distCW u v ≤ distCW w z := hu_min w (Finset.mem_univ w)
      omega
    let fU : PerfMatch N := if u.1 % 2 = 0 then m0 else m1
    let cU : Fin 3 := if u.1 % 2 = 0 then 0 else 1
    let fW : PerfMatch N := if u.1 % 2 = 0 then m1 else m0
    let cW : Fin 3 := if u.1 % 2 = 0 then 1 else 0
    have hfU_step : ∀ x : V N,
        (distCW u x % 2 = 0 → distCW u (fU.toFun x) = (distCW u x + 1) % N) ∧
        (distCW u x % 2 = 1 → distCW u (fU.toFun x) = (distCW u x + N - 1) % N) := by
      intro x
      by_cases hue : u.1 % 2 = 0
      · simp only [fU, hue, ↓reduceIte, m0, stdM₀]
        refine ⟨fun he => ?_, fun ho => ?_⟩
        · have hxe : x.1 % 2 = 0 := by rw [distCW_parity hEven] at he; omega
          simp only [hxe, ↓reduceIte]; exact distCW_finNext hN u x
        · have hxo : x.1 % 2 ≠ 0 := by rw [distCW_parity hEven] at ho; omega
          simp only [hxo, ↓reduceIte]; exact distCW_finPrev hN u x
      · simp only [fU, hue, ↓reduceIte, m1, stdM₁]
        refine ⟨fun he => ?_, fun ho => ?_⟩
        · have hxo : x.1 % 2 = 1 := by rw [distCW_parity hEven] at he; omega
          simp only [hxo, ↓reduceIte]; exact distCW_finNext hN u x
        · have hxe : x.1 % 2 ≠ 1 := by rw [distCW_parity hEven] at ho; omega
          simp only [hxe, ↓reduceIte]; exact distCW_finPrev hN u x
    have hfW_step : ∀ x : V N,
        (distCW u x % 2 = 1 → distCW u (fW.toFun x) = (distCW u x + 1) % N) ∧
        (distCW u x % 2 = 0 → distCW u (fW.toFun x) = (distCW u x + N - 1) % N) := by
      intro x
      by_cases hue : u.1 % 2 = 0
      · simp only [fW, hue, ↓reduceIte, m1, stdM₁]
        refine ⟨fun ho => ?_, fun he => ?_⟩
        · have hxo : x.1 % 2 = 1 := by rw [distCW_parity hEven] at ho; omega
          simp only [hxo, ↓reduceIte]; exact distCW_finNext hN u x
        · have hxe : x.1 % 2 ≠ 1 := by rw [distCW_parity hEven] at he; omega
          simp only [hxe, ↓reduceIte]; exact distCW_finPrev hN u x
      · simp only [fW, hue, ↓reduceIte, m0, stdM₀]
        refine ⟨fun ho => ?_, fun he => ?_⟩
        · have hxe : x.1 % 2 = 0 := by rw [distCW_parity hEven] at ho; omega
          simp only [hxe, ↓reduceIte]; exact distCW_finNext hN u x
        · have hxo : x.1 % 2 ≠ 0 := by rw [distCW_parity hEven] at he; omega
          simp only [hxo, ↓reduceIte]; exact distCW_finPrev hN u x
    let isSpec : V N → Bool := fun x =>
      decide (x = u ∨ x = w ∨ x = v ∨ x = z)
    let isP3 : V N → Bool := fun x =>
      decide (distCW u v < distCW u x ∧ distCW u x < distCW u z)
    have hP3_closed : ∀ x : V N, isP3 x = true →
        isP3 (fW.toFun x) = true ∧ isSpec (fW.toFun x) = false := by
      intro x hx
      simp only [isP3, decide_eq_true_eq] at hx
      have hlt_z := distCW_lt hN u z
      have hstep := hfW_step x
      have hbd : distCW u v < distCW u (fW.toFun x) ∧ distCW u (fW.toFun x) < distCW u z := by
        by_cases ho : distCW u x % 2 = 1
        · rw [hstep.1 ho, Nat.mod_eq_of_lt (by omega)]; omega
        · have he : distCW u x % 2 = 0 := by omega
          rw [hstep.2 he]
          have hr : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
          rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨by simp [isP3, hbd], ?_⟩
      simp only [isSpec, decide_eq_false_iff_not]
      rintro (he | he | he | he)
      · rw [he, distCW_self] at hbd; omega
      · rw [he, hduw] at hbd; omega
      · rw [he] at hbd; omega
      · rw [he] at hbd; omega
    have hP24_closed : ∀ x : V N, isSpec x = false → isP3 x = false →
        isSpec (fU.toFun x) = false ∧ isP3 (fU.toFun x) = false := by
      intro x hns hnp3
      simp only [isSpec, decide_eq_false_iff_not] at hns
      simp only [isP3, decide_eq_false_iff_not] at hnp3
      have hx0 : distCW u x ≠ 0 := fun h => hns (Or.inl (distCW_inj u x u (h.trans (distCW_self u).symm)))
      have hx1 : distCW u x ≠ 1 := fun h => hns (Or.inr (Or.inl (distCW_inj u x w (h.trans hduw.symm))))
      have hxv : distCW u x ≠ distCW u v := fun h => hns (Or.inr (Or.inr (Or.inl (distCW_inj u x v h))))
      have hxz : distCW u x ≠ distCW u z := fun h => hns (Or.inr (Or.inr (Or.inr (distCW_inj u x z h))))
      have hlt_x := distCW_lt hN u x
      have hlt_z := distCW_lt hN u z
      have hstep := hfU_step x
      have hcases : (2 ≤ distCW u x ∧ distCW u x < distCW u v) ∨ distCW u z < distCW u x := by omega
      have hbd : (2 ≤ distCW u (fU.toFun x) ∧ distCW u (fU.toFun x) < distCW u v) ∨
          distCW u z < distCW u (fU.toFun x) := by
        rcases hcases with ⟨h2, hltv⟩ | hgtz
        · left
          by_cases he : distCW u x % 2 = 0
          · rw [hstep.1 he, Nat.mod_eq_of_lt (by omega)]; omega
          · have ho : distCW u x % 2 = 1 := by omega
            rw [hstep.2 ho]
            have hr : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
            rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · right
          rcases hEven with ⟨k, hk⟩
          by_cases he : distCW u x % 2 = 0
          · rw [hstep.1 he, Nat.mod_eq_of_lt (by omega)]; omega
          · have ho : distCW u x % 2 = 1 := by omega
            rw [hstep.2 ho]
            have hr : distCW u x + N - 1 = (distCW u x - 1) + N := by omega
            rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨?_, ?_⟩
      · simp only [isSpec, decide_eq_false_iff_not]
        rintro (he | he | he | he)
        · rw [he, distCW_self] at hbd; omega
        · rw [he, hduw] at hbd; omega
        · rw [he] at hbd; omega
        · rw [he] at hbd; omega
      · simp only [isP3, decide_eq_false_iff_not]; omega
    let fM : V N → V N := fun x =>
      if isSpec x then σ.toFun x
      else if isP3 x then fW.toFun x
      else fU.toFun x
    let col : V N → Fin 3 := fun x =>
      if isSpec x then 2
      else if isP3 x then cW
      else cU
    have hSpec_closed : ∀ x, isSpec x = true → isSpec (σ.toFun x) = true := by
      intro x hx
      simp only [isSpec, decide_eq_true_eq] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (σ.invol u)
      · exact Or.inr (Or.inl (σ.invol w))
    have hM_invol : ∀ x, fM (fM x) = x := by
      intro x
      cases hs : isSpec x
      · cases hp3 : isP3 x
        · have ⟨h1, h2⟩ := hP24_closed x hs hp3
          simp only [fM, hs, hp3, h1, h2, Bool.false_eq_true, ↓reduceIte, fU.invol]
        · have ⟨h1, h2⟩ := hP3_closed x hp3
          simp only [fM, hs, hp3, h1, h2, Bool.false_eq_true, ↓reduceIte, fW.invol]
      · have hs' := hSpec_closed x hs
        simp only [fM, hs, hs', ↓reduceIte, σ.invol]
    have hM_nofix : ∀ x, fM x ≠ x := by
      intro x
      dsimp only [fM]
      split_ifs
      · exact σ.no_fix x
      · exact fW.no_fix x
      · exact fU.no_fix x
    refine ⟨⟨fM, hM_invol, hM_nofix⟩, col, ?_, ?_⟩
    · have hex_y : ∃ y : V N, isSpec y = false := by
        have hlt : ({u, w, v, z} : Finset (V N)).card < (Finset.univ : Finset (V N)).card := by
          have hc : ({u, w, v, z} : Finset (V N)).card ≤ 4 := by
            calc ({u, w, v, z} : Finset (V N)).card
                ≤ ({w, v, z} : Finset (V N)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({v, z} : Finset (V N)).card + 1 + 1 := by
                  have := Finset.card_insert_le w ({v, z} : Finset (V N)); omega
              _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := v) (b := z); omega
              _ = 4 := rfl
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨y, ?_⟩
        simp only [isSpec, decide_eq_false_iff_not]
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
      obtain ⟨y, hy⟩ := hex_y
      refine ⟨u, y, ?_⟩
      have hsu : isSpec u = true := decide_eq_true (Or.inl rfl)
      have hcu : col u = 2 := by dsimp only [col]; rw [hsu]; rfl
      have hcy : col y ≠ 2 := by
        simp only [col, hy, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> (dsimp only [cU, cW]; split_ifs <;> decide)
      omega
    · intro x
      cases hs : isSpec x
      · cases hp3 : isP3 x
        · have ⟨h1, h2⟩ := hP24_closed x hs hp3
          simp only [fM, col, hs, hp3, h1, h2, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hue : u.1 % 2 = 0
          · exact Or.inl ⟨by simp [cU, hue], by simp [fU, hue, m0]⟩
          · exact Or.inr (Or.inl ⟨by simp [cU, hue], by simp [fU, hue, m1]⟩)
        · have ⟨h1, h2⟩ := hP3_closed x hp3
          simp only [fM, col, hs, hp3, h1, h2, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hue : u.1 % 2 = 0
          · exact Or.inr (Or.inl ⟨by simp [cW, hue], by simp [fW, hue, m1]⟩)
          · exact Or.inl ⟨by simp [cW, hue], by simp [fW, hue, m0]⟩
      · have hs' := hSpec_closed x hs
        simp [fM, col, hs, hs']

/-- Construct the Hamiltonian cycle equivalence `e : Fin N ≃ Fin N` conjugating `M₀, M₁` to
`stdM₀, stdM₁` whenever `M₀ ∪ M₁` has no proper closed nonempty subset. -/
private lemma exists_cycle_equiv {N : Nat} (hEven : Even N) (hN : 0 < N)
    (M₀ M₁ : PerfMatch N)
    (hconn : ∀ S : Finset (V N), S.Nonempty →
      (∀ x ∈ S, M₀.toFun x ∈ S) → (∀ x ∈ S, M₁.toFun x ∈ S) → S = Finset.univ) :
    ∃ e : V N ≃ V N,
      (∀ i, M₀.toFun (e i) = e ((stdM₀ hEven hN).toFun i)) ∧
      (∀ i, M₁.toFun (e i) = e ((stdM₁ hEven hN).toFun i)) := by
  classical
  let φ : V N → V N := fun x => M₁.toFun (M₀.toFun x)
  have hφ_inj : Function.Injective φ := fun a b h => by
    have h1 : M₀.toFun a = M₀.toFun b := by
      have := congrArg M₁.toFun h; simpa [φ, M₁.invol] using this
    have := congrArg M₀.toFun h1; simpa [M₀.invol] using this
  let v0 : V N := ⟨0, hN⟩
  have hex_ret : ∃ r : Nat, 0 < r ∧ φ^[r] v0 = v0 := by
    have hcard : (Finset.univ : Finset (V N)).card < (Finset.range (N + 1)).card := by simp
    obtain ⟨i, hi, j, hj, hij, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := fun t : Nat => φ^[t] v0)
        hcard (fun _ _ => Finset.mem_univ _)
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm heq.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    have hrw : j = i + (j - i) := by omega
    rw [hrw, Function.iterate_add_apply] at heq
    exact (Function.Injective.iterate hφ_inj i) heq.symm
  let r := Nat.find hex_ret
  have hr_spec : 0 < r ∧ φ^[r] v0 = v0 := Nat.find_spec hex_ret
  have hr_pos : 0 < r := hr_spec.1
  have hr_ret : φ^[r] v0 = v0 := hr_spec.2
  have hiter_inj : ∀ i j : Nat, i < r → j < r → φ^[i] v0 = φ^[j] v0 → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    have hrw : j = i + (j - i) := by omega
    rw [hrw, Function.iterate_add_apply] at heq
    have hret' : φ^[j - i] v0 = v0 := (Function.Injective.iterate hφ_inj i) heq.symm
    exact Nat.find_min hex_ret (show j - i < r by omega) ⟨by omega, hret'⟩
  have hmod_it : ∀ m, φ^[m % r] v0 = φ^[m] v0 := by
    intro m
    have hdiv : ∀ q s, φ^[r * q + s] v0 = φ^[s] v0 := by
      intro q
      induction q with
      | zero => intro s; simp
      | succ q ihq =>
        intro s
        have hrw : r * (q + 1) + s = r * q + s + r := by ring
        rw [hrw, Function.iterate_add_apply, hr_ret, ihq]
    have hdm := (Nat.div_add_mod m r).symm
    conv_rhs => rw [hdm]
    exact (hdiv (m / r) (m % r)).symm
  have hM₀_disj_orb : ∀ i j : Nat, i < r → j < r → M₀.toFun (φ^[i] v0) ≠ φ^[j] v0 := by
    intro i j hi hj heq
    have hstep_fwd : ∀ a b : Nat, M₀.toFun (φ^[a] v0) = φ^[b] v0 →
        M₀.toFun (φ^[a + 1] v0) = φ^[(b + r - 1) % r] v0 := by
      intro a b hab
      have h1 : φ (M₀.toFun (φ^[a + 1] v0)) = M₀.toFun (φ^[a] v0) := by
        rw [Function.iterate_succ_apply' φ a v0]
        change M₁.toFun (M₀.toFun (M₀.toFun (M₁.toFun (M₀.toFun (φ^[a] v0))))) = M₀.toFun (φ^[a] v0)
        simp [M₀.invol, M₁.invol]
      have h2 : φ (φ^[(b + r - 1) % r] v0) = φ^[b] v0 := by
        rw [← Function.iterate_succ_apply' φ ((b + r - 1) % r) v0]
        have hr1 : ((b + r - 1) % r + 1) % r = b % r := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : b + r - 1 + 1 = b + r := by omega
          rw [this, Nat.add_mod_right]
        rw [← hmod_it ((b + r - 1) % r + 1), hr1, hmod_it b]
      exact hφ_inj (h1.trans (hab.trans h2.symm))
    have h0 : M₀.toFun v0 = φ^[(i + j) % r] v0 := by
      have hrev : ∀ k a b : Nat, M₀.toFun (φ^[a + k] v0) = φ^[b] v0 →
          M₀.toFun (φ^[a] v0) = φ^[(b + k) % r] v0 := by
        intro k
        induction k with
        | zero => intro a b hab; simpa [hmod_it] using hab
        | succ k ihk =>
          intro a b hab
          have h1 : M₀.toFun (φ^[a + k] v0) = φ^[b + 1] v0 := by
            have hleft : φ (M₀.toFun (φ^[a + (k + 1)] v0)) = M₀.toFun (φ^[a + k] v0) := by
              have hrw : a + (k + 1) = (a + k) + 1 := by omega
              rw [hrw, Function.iterate_succ_apply' φ (a + k) v0]
              change M₁.toFun (M₀.toFun (M₀.toFun (M₁.toFun (M₀.toFun (φ^[a + k] v0))))) = _
              simp [M₀.invol, M₁.invol]
            rw [← hleft, hab, ← Function.iterate_succ_apply' φ b v0]
          have h2 := ihk a (b + 1) h1
          have : b + 1 + k = b + (k + 1) := by omega
          rwa [this] at h2
      simpa [Nat.add_comm] using hrev i 0 j (by simpa using heq)
    set s := (i + j) % r
    have hs_lt : s < r := Nat.mod_lt _ hr_pos
    have hshift : ∀ t ≤ s, M₀.toFun (φ^[t] v0) = φ^[s - t] v0 := by
      intro t
      induction t with
      | zero => intro _; simpa using h0
      | succ t iht =>
        intro ht
        have h1 := hstep_fwd t (s - t) (iht (by omega))
        rw [h1]
        have hmod_eq : (s - t + r - 1) % r = s - (t + 1) := by
          have hrw : s - t + r - 1 = (s - (t + 1)) + r := by omega
          rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]
    by_cases hs_even : s % 2 = 0
    · set t := s / 2
      have hfix := hshift t (by omega)
      have hst : s - t = t := by omega
      rw [hst] at hfix
      exact M₀.no_fix (φ^[t] v0) hfix
    · set t := s / 2
      have h1 := hshift t (by omega)
      have hst : s - t = t + 1 := by omega
      rw [hst] at h1
      have hstep : φ^[t + 1] v0 = M₁.toFun (M₀.toFun (φ^[t] v0)) :=
        Function.iterate_succ_apply' φ t v0
      have hfix1 : M₁.toFun (M₀.toFun (φ^[t] v0)) = M₀.toFun (φ^[t] v0) :=
        hstep.symm.trans h1.symm
      exact M₁.no_fix _ hfix1
  let S : Finset (V N) :=
    (Finset.range r).image (fun j => φ^[j] v0) ∪ (Finset.range r).image (fun j => M₀.toFun (φ^[j] v0))
  have hS_ne : S.Nonempty := ⟨v0, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr_pos, rfl⟩)⟩
  have hS_M₀ : ∀ x ∈ S, M₀.toFun x ∈ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      rw [M₀.invol]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hS_M₁ : ∀ x ∈ S, M₁.toFun x ∈ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Function.iterate_zero, id_eq]
        have hstep : M₁.toFun v0 = M₀.toFun (φ^[r - 1] v0) := by
          have : φ^[r] v0 = M₁.toFun (M₀.toFun (φ^[r - 1] v0)) := by
            have hrw : r = (r - 1) + 1 := by omega
            conv_lhs => rw [hrw]
            exact Function.iterate_succ_apply' φ (r - 1) v0
          rw [hr_ret] at this
          have := congrArg M₁.toFun this
          simpa [M₁.invol] using this
        rw [hstep]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), rfl⟩)
      · have hstep : M₁.toFun (φ^[j] v0) = M₀.toFun (φ^[j - 1] v0) := by
          have : φ^[j] v0 = M₁.toFun (M₀.toFun (φ^[j - 1] v0)) := by
            have hrw : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hrw]
            exact Function.iterate_succ_apply' φ (j - 1) v0
          have := congrArg M₁.toFun this
          simpa [M₁.invol] using this
        rw [hstep]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_range.mp hj
      have hstep : M₁.toFun (M₀.toFun (φ^[j] v0)) = φ^[j + 1] v0 :=
        (Function.iterate_succ_apply' φ j v0).symm
      rw [hstep]
      by_cases hlast : j + 1 = r
      · rw [hlast, hr_ret]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr_pos, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩)
  have hS_univ : S = Finset.univ := hconn S hS_ne hS_M₀ hS_M₁
  have hdisj_img : Disjoint ((Finset.range r).image (fun j => φ^[j] v0))
      ((Finset.range r).image (fun j => M₀.toFun (φ^[j] v0))) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i, hi, heq⟩
    exact hM₀_disj_orb i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
  have hcard1 : ((Finset.range r).image (fun j => φ^[j] v0)).card = r := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hiter_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h),
      Finset.card_range]
  have hcard2 : ((Finset.range r).image (fun j => M₀.toFun (φ^[j] v0))).card = r := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => by
      have h' : φ^[a] v0 = φ^[b] v0 := by
        have := congrArg M₀.toFun h; simpa [M₀.invol] using this
      exact hiter_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h'), Finset.card_range]
  have h2r_eq_N : 2 * r = N := by
    have hcardS : S.card = N := by rw [hS_univ, Finset.card_univ, Fintype.card_fin]
    have hunion := Finset.card_union_of_disjoint hdisj_img
    change S.card = _ at hunion
    rw [hcard1, hcard2] at hunion
    omega
  let ef : V N → V N := fun i =>
    if i.1 % 2 = 0 then φ^[i.1 / 2] v0 else M₀.toFun (φ^[i.1 / 2] v0)
  have hef_inj : Function.Injective ef := by
    intro a b hab
    have ha := a.2; have hb := b.2
    by_cases hae : a.1 % 2 = 0 <;> by_cases hbe : b.1 % 2 = 0
    · simp only [ef, hae, hbe, ↓reduceIte] at hab
      have hdiv := hiter_inj (a.1 / 2) (b.1 / 2) (by omega) (by omega) hab
      exact Fin.ext (by omega)
    · simp only [ef, hae, hbe, ↓reduceIte] at hab
      exact absurd hab.symm (hM₀_disj_orb (b.1 / 2) (a.1 / 2) (by omega) (by omega))
    · simp only [ef, hae, hbe, ↓reduceIte] at hab
      exact absurd hab (hM₀_disj_orb (a.1 / 2) (b.1 / 2) (by omega) (by omega))
    · simp only [ef, hae, hbe, ↓reduceIte] at hab
      have h' : φ^[a.1 / 2] v0 = φ^[b.1 / 2] v0 := by
        have := congrArg M₀.toFun hab; simpa [M₀.invol] using this
      have hdiv := hiter_inj (a.1 / 2) (b.1 / 2) (by omega) (by omega) h'
      exact Fin.ext (by omega)
  let e : V N ≃ V N := Equiv.ofBijective ef (Finite.injective_iff_bijective.mp hef_inj)
  refine ⟨e, ?_, ?_⟩
  · intro i
    have hi := i.2
    by_cases hie : i.1 % 2 = 0
    · have hnext : ((stdM₀ hEven hN).toFun i).1 = i.1 + 1 := by
        dsimp [stdM₀]; simp only [hie, ↓reduceIte]; rw [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
      have ho : ((stdM₀ hEven hN).toFun i).1 % 2 ≠ 0 := by rw [hnext]; omega
      have hdiv : ((stdM₀ hEven hN).toFun i).1 / 2 = i.1 / 2 := by rw [hnext]; omega
      change M₀.toFun (ef i) = ef ((stdM₀ hEven hN).toFun i)
      simp only [ef, hie, ho, hdiv, ↓reduceIte]
    · have hprev : ((stdM₀ hEven hN).toFun i).1 = i.1 - 1 := by
        dsimp [stdM₀]; simp only [hie, ↓reduceIte]; rw [finPrev_val]
        have hr : i.1 + N - 1 = (i.1 - 1) + N := by omega
        rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have he : ((stdM₀ hEven hN).toFun i).1 % 2 = 0 := by rw [hprev]; omega
      have hdiv : ((stdM₀ hEven hN).toFun i).1 / 2 = i.1 / 2 := by rw [hprev]; omega
      change M₀.toFun (ef i) = ef ((stdM₀ hEven hN).toFun i)
      simp only [ef, hie, he, hdiv, ↓reduceIte, M₀.invol]
  · intro i
    have hi := i.2
    by_cases hio : i.1 % 2 = 1
    · have hie : i.1 % 2 ≠ 0 := by omega
      change M₁.toFun (ef i) = ef ((stdM₁ hEven hN).toFun i)
      simp only [ef, hie, ↓reduceIte]
      have hstep : M₁.toFun (M₀.toFun (φ^[i.1 / 2] v0)) = φ^[i.1 / 2 + 1] v0 :=
        (Function.iterate_succ_apply' φ (i.1 / 2) v0).symm
      rw [hstep]
      by_cases hlast : i.1 + 1 = N
      · have hval : ((stdM₁ hEven hN).toFun i).1 = 0 := by
          dsimp [stdM₁]; simp only [hio, ↓reduceIte]; rw [finNext_val, hlast, Nat.mod_self]
        have he : ((stdM₁ hEven hN).toFun i).1 % 2 = 0 := by rw [hval]
        have hdiv : ((stdM₁ hEven hN).toFun i).1 / 2 = 0 := by rw [hval]
        have hir : i.1 / 2 + 1 = r := by omega
        simp only [he, hdiv, ↓reduceIte, hir, hr_ret]
        rfl
      · have hval : ((stdM₁ hEven hN).toFun i).1 = i.1 + 1 := by
          dsimp [stdM₁]; simp only [hio, ↓reduceIte]; rw [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
        have he : ((stdM₁ hEven hN).toFun i).1 % 2 = 0 := by rw [hval]; omega
        have hdiv : ((stdM₁ hEven hN).toFun i).1 / 2 = i.1 / 2 + 1 := by rw [hval]; omega
        simp only [he, hdiv, ↓reduceIte]
    · have hie : i.1 % 2 = 0 := by omega
      change M₁.toFun (ef i) = ef ((stdM₁ hEven hN).toFun i)
      simp only [ef, hie, ↓reduceIte]
      by_cases hi0 : i.1 = 0
      · have hval : ((stdM₁ hEven hN).toFun i).1 = N - 1 := by
          dsimp [stdM₁]; simp only [hio, ↓reduceIte]; rw [finPrev_val, hi0]
          simp [Nat.mod_eq_of_lt (show N - 1 < N by omega)]
        have ho : ((stdM₁ hEven hN).toFun i).1 % 2 ≠ 0 := by rw [hval]; omega
        have hdiv : ((stdM₁ hEven hN).toFun i).1 / 2 = r - 1 := by rw [hval]; omega
        simp only [ho, hdiv, hi0, ↓reduceIte]
        have : φ^[r] v0 = M₁.toFun (M₀.toFun (φ^[r - 1] v0)) := by
          have hrw : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hrw]
          exact Function.iterate_succ_apply' φ (r - 1) v0
        rw [hr_ret] at this
        have := congrArg M₁.toFun this
        simpa [M₁.invol] using this
      · have hval : ((stdM₁ hEven hN).toFun i).1 = i.1 - 1 := by
          dsimp [stdM₁]; simp only [hio, ↓reduceIte]; rw [finPrev_val]
          have hr : i.1 + N - 1 = (i.1 - 1) + N := by omega
          rw [hr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have ho : ((stdM₁ hEven hN).toFun i).1 % 2 ≠ 0 := by rw [hval]; omega
        have hdiv : ((stdM₁ hEven hN).toFun i).1 / 2 = i.1 / 2 - 1 := by rw [hval]; omega
        simp only [ho, hdiv, ↓reduceIte]
        have : φ^[i.1 / 2] v0 = M₁.toFun (M₀.toFun (φ^[i.1 / 2 - 1] v0)) := by
          have hrw : i.1 / 2 = (i.1 / 2 - 1) + 1 := by omega
          conv_lhs => rw [hrw]
          exact Function.iterate_succ_apply' φ (i.1 / 2 - 1) v0
        have := congrArg M₁.toFun this
        simpa [M₁.invol] using this

end ProofHelpers

/-- Bogdanov: for all even $N \geq 6$ and $D \geq 3$, no solution exists over $\mathbb{R}_{\geq 0}$. -/
theorem eqSystem_no_solution_nnreal_even_ge6_ge3 :
    ∀ N D : Nat,
      N ≥ 6 → Even N → D ≥ 3 →
        ¬ ∃ W : WeightsN N D ℝ≥0, EqSystemN N D W := by
  intro N D hN6 hEven hD3 ⟨W, hW⟩
  have hN : 0 < N := by omega
  let c₀ : Fin D := ⟨0, by omega⟩
  let c₁ : Fin D := ⟨1, by omega⟩
  let c₂ : Fin D := ⟨2, by omega⟩
  have hc01 : c₀ ≠ c₁ := by intro h; have hv := congrArg Fin.val h; dsimp [c₀, c₁] at hv; omega
  have hc02 : c₀ ≠ c₂ := by intro h; have hv := congrArg Fin.val h; dsimp [c₀, c₂] at hv; omega
  have hc12 : c₁ ≠ c₂ := by intro h; have hv := congrArg Fin.val h; dsimp [c₁, c₂] at hv; omega
  obtain ⟨M₀, hM₀⟩ := exists_matching_of_color hEven hW c₀
  obtain ⟨M₁, hM₁⟩ := exists_matching_of_color hEven hW c₁
  obtain ⟨M₂, hM₂⟩ := exists_matching_of_color hEven hW c₂
  -- Step 1: M₀ ∪ M₁ is connected
  have hconn01 : ∀ S : Finset (V N), S.Nonempty →
      (∀ x ∈ S, M₀.toFun x ∈ S) → (∀ x ∈ S, M₁.toFun x ∈ S) → S = Finset.univ := by
    intro S hne hS0 hS1
    by_contra hne_univ
    obtain ⟨a, ha⟩ := hne
    have hex_b : ∃ b : V N, b ∉ S := by
      by_contra hall
      push Not at hall
      apply hne_univ
      ext x; simp [hall x]
    obtain ⟨b, hb⟩ := hex_b
    let fM : V N → V N := fun x => if x ∈ S then M₀.toFun x else M₁.toFun x
    let ι : V N → Fin D := fun x => if x ∈ S then c₀ else c₁
    have hM_notS : ∀ x, x ∉ S → M₁.toFun x ∉ S := fun x hx hmem =>
      hx (M₁.invol x ▸ hS1 (M₁.toFun x) hmem)
    have hM_invol : ∀ x, fM (fM x) = x := by
      intro x
      by_cases hx : x ∈ S
      · simp only [fM, hx, hS0 x hx, ↓reduceIte, M₀.invol]
      · simp only [fM, hx, hM_notS x hx, ↓reduceIte, M₁.invol]
    have hM_nofix : ∀ x, fM x ≠ x := by
      intro x; dsimp only [fM]; split_ifs
      · exact M₀.no_fix x
      · exact M₁.no_fix x
    apply no_mixed_matching hEven hW hM₀ hM₁ hM₂ ⟨fM, hM_invol, hM_nofix⟩ ι
    · exact ⟨a, b, by simp [ι, ha, hb, hc01]⟩
    · intro x
      by_cases hx : x ∈ S
      · simp [fM, ι, hx, hS0 x hx]
      · simp [fM, ι, hx, hM_notS x hx]
  -- Step 2: Conjugate (M₀, M₁, M₂) to (stdM₀, stdM₁, σ) and apply crossing-chord lemma
  obtain ⟨e, he0, he1⟩ := exists_cycle_equiv hEven hN M₀ M₁ hconn01
  let σ : PerfMatch N :=
    { toFun := fun i => e.symm (M₂.toFun (e i))
      invol := fun i => by simp [M₂.invol]
      no_fix := fun i h => M₂.no_fix (e i) (by have := congrArg e h; simpa using this) }
  obtain ⟨M', col', ⟨a', b', hab'⟩, hcompat'⟩ := exists_mixed_of_std_cycle hN6 hEven σ
  let M : PerfMatch N :=
    { toFun := fun x => e (M'.toFun (e.symm x))
      invol := fun x => by simp [M'.invol]
      no_fix := fun x h => M'.no_fix (e.symm x) (by
        have := congrArg e.symm h; simpa using this) }
  let colMap : Fin 3 → Fin D := fun k =>
    if k = 0 then c₀ else if k = 1 then c₁ else c₂
  let ι : V N → Fin D := fun x => colMap (col' (e.symm x))
  have hcolMap_inj : Function.Injective colMap := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [colMap, hc01, hc02, hc12, hc01.symm, hc02.symm, hc12.symm] at hxy ⊢
  apply no_mixed_matching hEven hW hM₀ hM₁ hM₂ M ι
  · refine ⟨e a', e b', ?_⟩
    simp only [ι, Equiv.symm_apply_apply]
    exact fun h => hab' (hcolMap_inj h)
  · intro x
    set i := e.symm x
    rcases hcompat' i with ⟨hcol_eq, ⟨h0, hm0⟩ | ⟨h1, hm1⟩ | ⟨h2, hm2⟩⟩
    · refine ⟨by simp [M, ι, i, hcol_eq], Or.inl ⟨by simp [ι, i, h0, colMap], ?_⟩⟩
      simp only [M, i, hm0, ← he0, Equiv.apply_symm_apply]
    · refine ⟨by simp [M, ι, i, hcol_eq], Or.inr (Or.inl ⟨by simp [ι, i, h1, colMap], ?_⟩)⟩
      simp only [M, i, hm1, ← he1, Equiv.apply_symm_apply]
    · refine ⟨by simp [M, ι, i, hcol_eq], Or.inr (Or.inr ⟨by simp [ι, i, h2, colMap], ?_⟩)⟩
      simp only [M, i, hm2, σ, Equiv.apply_symm_apply]

end MonochromaticQuantumGraph

#print axioms MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3
