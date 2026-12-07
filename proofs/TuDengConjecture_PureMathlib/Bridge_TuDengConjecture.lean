import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field

/-!
# Pure-Mathlib Bridge for `FormalConjectures/Paper/TuDengConjecture.lean` (`tu_deng_conjecture`)

Self-contained proof of the Tu–Deng conjecture following Liu–Luo–Xie (2026),
`arXiv:2608.05187v2`:
1. Bivariate enumerator algebra on `((ℕ × ℕ) →₀ ℤ)` with directional boundaries `∂₀ D(v), ∂₁ D(v)`
   of subsequence ideals `D(v) = {u | u <+ v}`.
2. Cross-boundary factorization `C_v = 1 + Λ (I_v + H_v) + s_v`, lexicographic language model
   `ℋ(v) = {y ∈ ∂₁ D(v) | y <ₗₑₓ v}`, one-sided `1`-deletion closure of `ℒ(v) = D(v) ∪ ℋ(v)`,
   marked-deletion inequality `j_{m,m} ≤ 2 j_{m,m-1}`, and strict negative half-plane bound
   `ΦNeg (C_v) ≤ 1/2`.
3. Cyclic rotation to `t = 10v`, complementing change of variables `A = (2^k - 1) - x`, `B = y`,
   and greedy first-exit bijection showing `|S_{t,k}| / 2^k = ΦNeg (C_v) ≤ 1/2`.
-/

namespace TuDengConjecture

/-! ### Verbatim definition from `FormalConjectures/Paper/TuDengConjecture.lean` -/

/-- The binary weight of a natural number: the number of ones in its binary expansion. -/
def binaryWeight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-! ### Part 1: Binary words, subsequence ideals, and directional boundaries -/

noncomputable section WordsAndPoly

private abbrev Word := List Bool
local infixl:50 " <+ " => List.Sublist

private def zCount (u : Word) : ℕ := u.count false
private def oCount (u : Word) : ℕ := u.count true

private lemma zCount_nil : zCount [] = 0 := rfl
private lemma oCount_nil : oCount [] = 0 := rfl

private lemma zCount_append (u v : Word) : zCount (u ++ v) = zCount u + zCount v := by
  simp [zCount, List.count_append]

private lemma oCount_append (u v : Word) : oCount (u ++ v) = oCount u + oCount v := by
  simp [oCount, List.count_append]

private lemma zCount_add_oCount (u : Word) : zCount u + oCount u = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp [zCount, oCount] at ih ⊢ <;> omega

private lemma oCount_le_of_sublist {u v : Word} (h : u <+ v) : oCount u ≤ oCount v :=
  List.Sublist.count_le true h

private lemma zCount_le_of_sublist {u v : Word} (h : u <+ v) : zCount u ≤ zCount v :=
  List.Sublist.count_le false h

/-- Finite set of all subsequences (sublists) of `v`. -/
private def DSet (v : Word) : Finset Word :=
  v.sublists.toFinset

private lemma mem_DSet {u v : Word} : u ∈ DSet v ↔ u <+ v := by
  simp [DSet, List.mem_sublists]

private lemma nil_mem_DSet (v : Word) : ([] : Word) ∈ DSet v := by
  rw [mem_DSet]; exact List.nil_sublist v

private lemma DSet_prefix_closed {u v : Word} {b : Bool} (h : u ++ [b] ∈ DSet v) : u ∈ DSet v := by
  rw [mem_DSet] at h ⊢
  exact (List.sublist_append_left u [b]).trans h

/-- Directional boundary `∂_b D(v) = {u ++ [b] | u ∈ D(v), u ++ [b] ∉ D(v)}`. -/
private def bdSet (b : Bool) (v : Word) : Finset Word :=
  (DSet v).image (· ++ [b]) |>.filter (· ∉ DSet v)

private lemma mem_bdSet {b : Bool} {v w : Word} :
    w ∈ bdSet b v ↔ ∃ u, u <+ v ∧ w = u ++ [b] ∧ ¬(u ++ [b] <+ v) := by
  simp only [bdSet, Finset.mem_filter, Finset.mem_image, mem_DSet]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
    exact ⟨u, hu, rfl, hnot⟩
  · rintro ⟨u, hu, rfl, hnot⟩
    exact ⟨⟨u, hu, rfl⟩, hnot⟩

private lemma bdSet_nil (b : Bool) : bdSet b [] = {[b]} := by
  ext w
  rw [mem_bdSet, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl, -⟩
    rw [List.sublist_nil.mp hu]; rfl
  · rintro rfl
    exact ⟨[], List.Sublist.slnil, rfl, by simp⟩

/-- Key characterization of `u ++ [c] <+ v ++ [b]`. -/
private lemma sublist_snoc_snoc {u v : Word} {c b : Bool} :
    u ++ [c] <+ v ++ [b] ↔ (c = b ∧ u <+ v) ∨ u ++ [c] <+ v := by
  constructor
  · intro h
    have hrev := h.reverse
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
    cases hrev with
    | cons _ htail =>
      right
      simpa using htail.reverse
    | cons_cons _ htail =>
      left
      exact ⟨rfl, by simpa using htail.reverse⟩
  · rintro (⟨rfl, huv⟩ | huv)
    · exact huv.append (List.Sublist.refl [c])
    · exact huv.trans (List.sublist_append_left v [b])

private lemma sublist_snoc_iff {w v : Word} {b : Bool} :
    w <+ v ++ [b] ↔ w <+ v ∨ ∃ u, w = u ++ [b] ∧ u <+ v := by
  cases w using List.reverseRecOn with
  | nil => simp
  | append_singleton u c =>
    rw [sublist_snoc_snoc]
    constructor
    · rintro (⟨rfl, huv⟩ | h)
      · exact Or.inr ⟨u, rfl, huv⟩
      · exact Or.inl h
    · rintro (h | ⟨u', hu', huv⟩)
      · exact Or.inr h
      · have h1 := List.append_inj_left' hu' rfl
        have h2 := List.append_inj_right' hu' rfl
        have hc : c = b := by simpa using h2
        subst hc; subst h1
        exact Or.inl ⟨rfl, huv⟩

/-- Boundary decomposition: `∂_b D(v ++ [b]) = {x ++ [b] | x ∈ ∂_b D(v)}`. -/
private lemma bdSet_snoc_same (v : Word) (b : Bool) :
    bdSet b (v ++ [b]) = (bdSet b v).image (· ++ [b]) := by
  ext w
  rw [mem_bdSet, Finset.mem_image]
  constructor
  · rintro ⟨u, huvb, rfl, hnot⟩
    have hu_not_v : ¬(u <+ v) := fun huv => hnot (sublist_snoc_snoc.mpr (Or.inl ⟨rfl, huv⟩))
    rcases sublist_snoc_iff.mp huvb with huv | ⟨u', rfl, hu'v⟩
    · exact absurd huv hu_not_v
    · exact ⟨u' ++ [b], mem_bdSet.mpr ⟨u', hu'v, rfl, hu_not_v⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases mem_bdSet.mp hx with ⟨u, huv, rfl, hnot⟩
    refine ⟨u ++ [b], sublist_snoc_snoc.mpr (Or.inl ⟨rfl, huv⟩), rfl, ?_⟩
    intro h
    rcases sublist_snoc_snoc.mp h with ⟨_, h1⟩ | h2
    · exact hnot h1
    · exact hnot ((List.sublist_append_left (u ++ [b]) [b]).trans h2)

/-- Boundary decomposition: `∂_{!b} D(v ++ [b]) = ∂_{!b} D(v) ⊔ {x ++ [!b] | x ∈ ∂_b D(v)}`. -/
private lemma bdSet_snoc_diff (v : Word) (b : Bool) :
    bdSet (!b) (v ++ [b]) = bdSet (!b) v ∪ (bdSet b v).image (· ++ [!b]) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_image, mem_bdSet]
  constructor
  · rintro ⟨u, huvb, rfl, hnot⟩
    by_cases huv : u <+ v
    · left
      refine ⟨u, huv, rfl, fun h => hnot (h.trans (List.sublist_append_left v [b]))⟩
    · right
      rcases sublist_snoc_iff.mp huvb with h | ⟨u', rfl, hu'v⟩
      · exact absurd h huv
      · exact ⟨u' ++ [b], ⟨u', hu'v, rfl, huv⟩, rfl⟩
  · rintro (⟨u, huv, rfl, hnot⟩ | ⟨x, ⟨u, huv, rfl, hnot⟩, rfl⟩)
    · refine ⟨u, huv.trans (List.sublist_append_left v [b]), rfl, ?_⟩
      intro h
      rcases sublist_snoc_snoc.mp h with ⟨hbb, _⟩ | h2
      · cases b <;> cases hbb
      · exact hnot h2
    · refine ⟨u ++ [b], sublist_snoc_snoc.mpr (Or.inl ⟨rfl, huv⟩), rfl, ?_⟩
      intro h
      rcases sublist_snoc_snoc.mp h with ⟨hbb, _⟩ | h2
      · cases b <;> cases hbb
      · exact hnot ((List.sublist_append_left (u ++ [b]) [!b]).trans h2)

private lemma bdSet_snoc_diff_disjoint (v : Word) (b : Bool) :
    Disjoint (bdSet (!b) v) ((bdSet b v).image (· ++ [!b])) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rcases mem_bdSet.mp hw1 with ⟨u1, hu1v, rfl, _⟩
  rcases Finset.mem_image.mp hw2 with ⟨x, hx, hxw⟩
  rcases mem_bdSet.mp hx with ⟨u2, _, rfl, hnot2⟩
  have hEq : u2 ++ [b] = u1 := by
    have := List.append_inj_left' hxw rfl
    exact this
  rw [hEq] at hnot2
  exact hnot2 hu1v

/-! ### Bivariate polynomial ring `Poly := (ℕ × ℕ) →₀ ℤ` -/

private abbrev Poly := (ℕ × ℕ) →₀ ℤ

private def ω (u : Word) : Poly := Finsupp.single (zCount u, oCount u) 1

private def mulX (f : Poly) : Poly := f.mapDomain (fun p => (p.1 + 1, p.2))
private def mulY (f : Poly) : Poly := f.mapDomain (fun p => (p.1, p.2 + 1))
private def Λ (f : Poly) : Poly := mulX f + mulY f - f

private lemma mulX_inj : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1, p.2)) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩ h; simp at h; exact Prod.ext h.1 h.2

private lemma mulY_inj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2 + 1)) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩ h; simp at h; exact Prod.ext h.1 h.2

private lemma mulX_zero : mulX 0 = 0 := by simp [mulX]
private lemma mulY_zero : mulY 0 = 0 := by simp [mulY]
private lemma mulX_add (f g : Poly) : mulX (f + g) = mulX f + mulX g := Finsupp.mapDomain_add
private lemma mulY_add (f g : Poly) : mulY (f + g) = mulY f + mulY g := Finsupp.mapDomain_add
private lemma mulX_sub (f g : Poly) : mulX (f - g) = mulX f - mulX g := by
  apply eq_sub_of_add_eq; rw [← mulX_add, sub_add_cancel]
private lemma mulY_sub (f g : Poly) : mulY (f - g) = mulY f - mulY g := by
  apply eq_sub_of_add_eq; rw [← mulY_add, sub_add_cancel]
private lemma mulX_neg (f : Poly) : mulX (-f) = -mulX f := by
  rw [neg_eq_zero_sub, mulX_sub, mulX_zero, zero_sub]
private lemma mulY_neg (f : Poly) : mulY (-f) = -mulY f := by
  rw [neg_eq_zero_sub, mulY_sub, mulY_zero, zero_sub]

private lemma mulX_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    mulX (∑ i ∈ s, f i) = ∑ i ∈ s, mulX (f i) :=
  map_sum (AddMonoidHom.mk' mulX mulX_add) f s

private lemma mulY_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    mulY (∑ i ∈ s, f i) = ∑ i ∈ s, mulY (f i) :=
  map_sum (AddMonoidHom.mk' mulY mulY_add) f s

private lemma mulX_single (a b : ℕ) (c : ℤ) :
    mulX (Finsupp.single (a, b) c) = Finsupp.single (a + 1, b) c :=
  Finsupp.mapDomain_single

private lemma mulY_single (a b : ℕ) (c : ℤ) :
    mulY (Finsupp.single (a, b) c) = Finsupp.single (a, b + 1) c :=
  Finsupp.mapDomain_single

private lemma mulX_mulY (f : Poly) : mulX (mulY f) = mulY (mulX f) := by
  simp only [mulX, mulY, ← Finsupp.mapDomain_comp]
  rfl

private lemma Λ_add (f g : Poly) : Λ (f + g) = Λ f + Λ g := by
  simp only [Λ, mulX_add, mulY_add]; abel

private lemma Λ_sub (f g : Poly) : Λ (f - g) = Λ f - Λ g := by
  simp only [Λ, mulX_sub, mulY_sub]; abel

private lemma mulX_Λ (f : Poly) : mulX (Λ f) = Λ (mulX f) := by
  simp only [Λ, mulX_sub, mulX_add, mulX_mulY]

private lemma mulY_Λ (f : Poly) : mulY (Λ f) = Λ (mulY f) := by
  simp only [Λ, mulY_sub, mulY_add, mulX_mulY]

private lemma ω_snoc_false (u : Word) : ω (u ++ [false]) = mulX (ω u) := by
  simp [ω, zCount, oCount, mulX_single]

private lemma ω_snoc_true (u : Word) : ω (u ++ [true]) = mulY (ω u) := by
  simp [ω, zCount, oCount, mulY_single]

private def enumSet (S : Finset Word) : Poly := ∑ u ∈ S, ω u

private def IPoly (v : Word) : Poly := enumSet (DSet v)
private def BPoly (b : Bool) (v : Word) : Poly := enumSet (bdSet b v)

private lemma BPoly_nil_false : BPoly false [] = Finsupp.single (1, 0) 1 := by
  simp [BPoly, enumSet, bdSet_nil, ω, zCount, oCount]

private lemma BPoly_nil_true : BPoly true [] = Finsupp.single (0, 1) 1 := by
  simp [BPoly, enumSet, bdSet_nil, ω, zCount, oCount]

private lemma enumSet_image_snoc_false (S : Finset Word) :
    enumSet (S.image (· ++ [false])) = mulX (enumSet S) := by
  rw [enumSet, Finset.sum_image (fun _ _ _ _ h => List.append_inj_left' h rfl)]
  rw [enumSet, mulX_sum]
  exact Finset.sum_congr rfl fun u _ => ω_snoc_false u

private lemma enumSet_image_snoc_true (S : Finset Word) :
    enumSet (S.image (· ++ [true])) = mulY (enumSet S) := by
  rw [enumSet, Finset.sum_image (fun _ _ _ _ h => List.append_inj_left' h rfl)]
  rw [enumSet, mulY_sum]
  exact Finset.sum_congr rfl fun u _ => ω_snoc_true u

private lemma BPoly_snoc_false_false (v : Word) :
    BPoly false (v ++ [false]) = mulX (BPoly false v) := by
  rw [BPoly, bdSet_snoc_same, enumSet_image_snoc_false, BPoly]

private lemma BPoly_snoc_false_true (v : Word) :
    BPoly true (v ++ [false]) = mulY (BPoly false v) + BPoly true v := by
  rw [BPoly, show true = !false from rfl, bdSet_snoc_diff, enumSet,
    Finset.sum_union (bdSet_snoc_diff_disjoint v false)]
  change BPoly true v + enumSet ((bdSet false v).image (· ++ [true])) = _
  rw [enumSet_image_snoc_true, add_comm]; rfl

private lemma BPoly_snoc_true_false (v : Word) :
    BPoly false (v ++ [true]) = BPoly false v + mulX (BPoly true v) := by
  rw [BPoly, show false = !true from rfl, bdSet_snoc_diff, enumSet,
    Finset.sum_union (bdSet_snoc_diff_disjoint v true)]
  change BPoly false v + enumSet ((bdSet true v).image (· ++ [false])) = _
  rw [enumSet_image_snoc_false]; rfl

private lemma BPoly_snoc_true_true (v : Word) :
    BPoly true (v ++ [true]) = mulY (BPoly true v) := by
  rw [BPoly, bdSet_snoc_same, enumSet_image_snoc_true, BPoly]

/-- Tree identity (`lem:tree-identity`): `B_v^0 + B_v^1 = 1 + Λ I_v`. -/
private lemma tree_identity (v : Word) :
    BPoly false v + BPoly true v = Finsupp.single (0, 0) 1 + Λ (IPoly v) := by
  -- Every nonempty word in DSet v ends in false or true and its prefix is in DSet v.
  have hpart : (DSet v).image (· ++ [false]) ∪ (DSet v).image (· ++ [true]) =
      (DSet v \ {[]}) ∪ bdSet false v ∪ bdSet true v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton,
      bdSet, Finset.mem_filter]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · by_cases hmem : u ++ [false] ∈ DSet v
        · left; left; exact ⟨hmem, by simp⟩
        · left; right; exact ⟨⟨u, hu, rfl⟩, hmem⟩
      · by_cases hmem : u ++ [true] ∈ DSet v
        · left; left; exact ⟨hmem, by simp⟩
        · right; exact ⟨⟨u, hu, rfl⟩, hmem⟩
    · rintro ((⟨hw, hne⟩ | ⟨⟨u, hu, rfl⟩, _⟩) | ⟨⟨u, hu, rfl⟩, _⟩)
      · cases w using List.reverseRecOn with
        | nil => exact absurd rfl hne
        | append_singleton u b =>
          cases b
          · left; exact ⟨u, DSet_prefix_closed hw, rfl⟩
          · right; exact ⟨u, DSet_prefix_closed hw, rfl⟩
      · left; exact ⟨u, hu, rfl⟩
      · right; exact ⟨u, hu, rfl⟩
  have hdisj_lhs : Disjoint ((DSet v).image (· ++ [false])) ((DSet v).image (· ++ [true])) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u2, _, h⟩
    have := congrArg List.getLast? h
    simp at this
  have hdisj_rhs1 : Disjoint (DSet v \ {[]}) (bdSet false v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hdisj_rhs2 : Disjoint ((DSet v \ {[]}) ∪ bdSet false v) (bdSet true v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact (Finset.mem_filter.mp h2).2 (Finset.mem_sdiff.mp h1a).1
    · rcases mem_bdSet.mp h1b with ⟨u1, _, rfl, _⟩
      rcases mem_bdSet.mp h2 with ⟨u2, _, h, _⟩
      have := congrArg List.getLast? h
      simp at this
  have hsum := congrArg enumSet hpart
  simp only [enumSet] at hsum
  rw [Finset.sum_union hdisj_lhs, Finset.sum_union hdisj_rhs2, Finset.sum_union hdisj_rhs1] at hsum
  change enumSet ((DSet v).image (· ++ [false])) + enumSet ((DSet v).image (· ++ [true])) =
    (∑ u ∈ DSet v \ {[]}, ω u) + BPoly false v + BPoly true v at hsum
  rw [enumSet_image_snoc_false, enumSet_image_snoc_true] at hsum
  have hnil : IPoly v = Finsupp.single (0, 0) 1 + ∑ u ∈ DSet v \ {[]}, ω u := by
    unfold IPoly enumSet
    rw [← Finset.add_sum_erase _ _ (nil_mem_DSet v)]
    have herase : (DSet v).erase [] = DSet v \ {[]} := by ext; simp [and_comm]
    rw [herase]; rfl
  change mulX (IPoly v) + mulY (IPoly v) = _ at hsum
  unfold Λ
  -- From hsum and hnil: mulX I + mulY I = (I - 1) + B0 + B1
  have : BPoly false v + BPoly true v + (∑ u ∈ DSet v \ {[]}, ω u) = mulX (IPoly v) + mulY (IPoly v) := by
    rw [hsum]; abel
  have h2 : ∑ u ∈ DSet v \ {[]}, ω u = IPoly v - Finsupp.single (0, 0) 1 := by
    rw [hnil]; abel
  rw [h2] at this
  calc BPoly false v + BPoly true v
      = (BPoly false v + BPoly true v + (IPoly v - Finsupp.single (0, 0) 1)) -
          (IPoly v - Finsupp.single (0, 0) 1) := by abel
    _ = (mulX (IPoly v) + mulY (IPoly v)) - (IPoly v - Finsupp.single (0, 0) 1) := by rw [this]
    _ = Finsupp.single (0, 0) 1 + (mulX (IPoly v) + mulY (IPoly v) - IPoly v) := by abel

/-! ### Part 2: Cross-boundary factorization (`lem:positive-lift` & `cor:cross-factor`) -/

private def dPoly (v : Word) : Poly := Finsupp.single (zCount v + 1, oCount v) 1
private def sPoly (v : Word) : Poly := Finsupp.single (zCount v + 1, oCount v + 1) 1

private lemma sPoly_eq_mulY_dPoly (v : Word) : sPoly v = mulY (dPoly v) := by
  simp [sPoly, dPoly, mulY_single]

private lemma dPoly_snoc_false (v : Word) : dPoly (v ++ [false]) = mulX (dPoly v) := by
  simp [dPoly, zCount, oCount, mulX_single]

private lemma dPoly_snoc_true (v : Word) : dPoly (v ++ [true]) = mulY (dPoly v) := by
  simp [dPoly, zCount, oCount, mulY_single]

private lemma sPoly_snoc_false (v : Word) : sPoly (v ++ [false]) = mulX (sPoly v) := by
  simp [sPoly, zCount, oCount, mulX_single]

private lemma sPoly_snoc_true (v : Word) : sPoly (v ++ [true]) = mulY (sPoly v) := by
  simp [sPoly, zCount, oCount, mulY_single]

private def UHRev : Word → Poly × Poly
  | [] => (0, 0)
  | false :: r =>
    let (u, h) := UHRev r
    (mulX u, h + mulY u)
  | true :: r =>
    let (u, h) := UHRev r
    (u + mulX h + dPoly r.reverse, mulY h)

private def UPoly (v : Word) : Poly := (UHRev v.reverse).1
private def HPoly (v : Word) : Poly := (UHRev v.reverse).2

private lemma UPoly_nil : UPoly [] = 0 := rfl
private lemma HPoly_nil : HPoly [] = 0 := rfl

private lemma UPoly_snoc_false (v : Word) : UPoly (v ++ [false]) = mulX (UPoly v) := by
  simp [UPoly, UHRev]

private lemma HPoly_snoc_false (v : Word) : HPoly (v ++ [false]) = HPoly v + mulY (UPoly v) := by
  simp [UPoly, HPoly, UHRev]

private lemma UPoly_snoc_true (v : Word) :
    UPoly (v ++ [true]) = UPoly v + mulX (HPoly v) + dPoly v := by
  simp [UPoly, HPoly, UHRev]

private lemma HPoly_snoc_true (v : Word) : HPoly (v ++ [true]) = mulY (HPoly v) := by
  simp [HPoly, UHRev]

private lemma positive_lift (v : Word) :
    BPoly false (false :: v) - BPoly false v = -sPoly v + Λ (UPoly v + dPoly v) ∧
    BPoly true (false :: v) - BPoly true v = sPoly v + Λ (HPoly v) := by
  induction v using List.reverseRecOn with
  | nil =>
    have h0 : BPoly false [false] = Finsupp.single (2, 0) 1 := by
      rw [show ([false] : Word) = [] ++ [false] from rfl, BPoly_snoc_false_false,
        BPoly_nil_false, mulX_single]
    have h1 : BPoly true [false] = Finsupp.single (1, 1) 1 + Finsupp.single (0, 1) 1 := by
      rw [show ([false] : Word) = [] ++ [false] from rfl, BPoly_snoc_false_true,
        BPoly_nil_false, BPoly_nil_true, mulY_single]
    constructor
    · rw [h0, BPoly_nil_false, sPoly, UPoly_nil, zero_add, dPoly, Λ,
        mulX_single, mulY_single]
      simp [zCount, oCount]; abel
    · rw [h1, BPoly_nil_true, sPoly, HPoly_nil, Λ, mulX_zero, mulY_zero]
      simp [zCount, oCount]
  | append_singleton v b ih =>
    rcases ih with ⟨ih0, ih1⟩
    cases b
    · have hc0 : false :: (v ++ [false]) = (false :: v) ++ [false] := rfl
      constructor
      · rw [hc0, BPoly_snoc_false_false, BPoly_snoc_false_false, ← mulX_sub, ih0,
          mulX_add, mulX_neg, mulX_Λ, mulX_add, sPoly_snoc_false, UPoly_snoc_false, dPoly_snoc_false]
      · rw [hc0, BPoly_snoc_false_true, BPoly_snoc_false_true]
        have hsub : mulY (BPoly false (false :: v)) + BPoly true (false :: v) -
            (mulY (BPoly false v) + BPoly true v) =
            mulY (BPoly false (false :: v) - BPoly false v) +
              (BPoly true (false :: v) - BPoly true v) := by
          rw [mulY_sub]; abel
        rw [hsub, ih0, ih1, mulY_add, mulY_neg, mulY_Λ, mulY_add,
          ← sPoly_eq_mulY_dPoly, sPoly_snoc_false, HPoly_snoc_false, Λ_add]
        -- Need: -mulY (sPoly v) + Λ (mulY U) + Λ (sPoly v) + sPoly v + Λ H = mulX (sPoly v) + Λ H + Λ (mulY U)
        -- Notice Λ (sPoly v) + sPoly v - mulY (sPoly v) = mulX (sPoly v)!
        have hkey : -mulY (sPoly v) + Λ (sPoly v) + sPoly v = mulX (sPoly v) := by
          simp only [Λ]; abel
        calc -mulY (sPoly v) + (Λ (mulY (UPoly v)) + Λ (sPoly v)) + (sPoly v + Λ (HPoly v))
            = (-mulY (sPoly v) + Λ (sPoly v) + sPoly v) + (Λ (HPoly v) + Λ (mulY (UPoly v))) := by abel
          _ = mulX (sPoly v) + (Λ (HPoly v) + Λ (mulY (UPoly v))) := by rw [hkey]
          _ = mulX (sPoly v) + Λ (HPoly v + mulY (UPoly v)) := by rw [Λ_add]
    · have hc1 : false :: (v ++ [true]) = (false :: v) ++ [true] := rfl
      constructor
      · rw [hc1, BPoly_snoc_true_false, BPoly_snoc_true_false]
        have hsub : BPoly false (false :: v) + mulX (BPoly true (false :: v)) -
            (BPoly false v + mulX (BPoly true v)) =
            (BPoly false (false :: v) - BPoly false v) +
              mulX (BPoly true (false :: v) - BPoly true v) := by
          rw [mulX_sub]; abel
        rw [hsub, ih0, ih1, mulX_add, mulX_Λ, sPoly_snoc_true, UPoly_snoc_true, dPoly_snoc_true,
          ← sPoly_eq_mulY_dPoly, Λ_add, Λ_add, Λ_add, Λ_add]
        have hkey : -sPoly v + mulX (sPoly v) = -mulY (sPoly v) + Λ (sPoly v) := by
          simp only [Λ]; abel
        calc -sPoly v + (Λ (UPoly v) + Λ (dPoly v)) + (mulX (sPoly v) + Λ (mulX (HPoly v)))
            = (-sPoly v + mulX (sPoly v)) + (Λ (UPoly v) + Λ (mulX (HPoly v)) + Λ (dPoly v)) := by abel
          _ = -mulY (sPoly v) + Λ (sPoly v) + (Λ (UPoly v) + Λ (mulX (HPoly v)) + Λ (dPoly v)) := by rw [hkey]
          _ = -mulY (sPoly v) + (Λ (UPoly v) + Λ (mulX (HPoly v)) + Λ (dPoly v) + Λ (sPoly v)) := by abel
      · rw [hc1, BPoly_snoc_true_true, BPoly_snoc_true_true, ← mulY_sub, ih1,
          mulY_add, mulY_Λ, sPoly_snoc_true, HPoly_snoc_true]

private def CPoly (v : Word) : Poly := BPoly true (false :: v) + BPoly false v
private def JPoly (v : Word) : Poly := IPoly v + HPoly v

private lemma cross_factor (v : Word) :
    CPoly v = Finsupp.single (0, 0) 1 + Λ (JPoly v) + sPoly v := by
  have h2 := (positive_lift v).2
  have ht := tree_identity v
  unfold CPoly JPoly
  rw [Λ_add]
  have hB1 : BPoly true (false :: v) = BPoly true v + sPoly v + Λ (HPoly v) := by
    calc BPoly true (false :: v)
        = (BPoly true (false :: v) - BPoly true v) + BPoly true v := by abel
      _ = (sPoly v + Λ (HPoly v)) + BPoly true v := by rw [h2]
      _ = BPoly true v + sPoly v + Λ (HPoly v) := by abel
  rw [hB1]
  calc BPoly true v + sPoly v + Λ (HPoly v) + BPoly false v
      = (BPoly false v + BPoly true v) + Λ (HPoly v) + sPoly v := by abel
    _ = (Finsupp.single (0, 0) 1 + Λ (IPoly v)) + Λ (HPoly v) + sPoly v := by rw [ht]
    _ = Finsupp.single (0, 0) 1 + (Λ (IPoly v) + Λ (HPoly v)) + sPoly v := by abel

/-! ### Part 3: Lexicographic language model for `HPoly v` -/

/-- Lexicographic order on `Word`: `false < true` and proper prefix is smaller. -/
private def lexLt : Word → Word → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then lexLt as bs else !a

private lemma lexLt_trans {x y z : Word} (hxy : lexLt x y = true) (hyz : lexLt y z = true) :
    lexLt x z = true := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [lexLt] at hxy
    | cons b ys =>
      cases z with
      | nil => simp [lexLt] at hyz
      | cons c zs => rfl
  | cons a xs ih =>
    cases y with
    | nil => simp [lexLt] at hxy
    | cons b ys =>
      cases z with
      | nil => simp [lexLt] at hyz
      | cons c zs =>
        unfold lexLt at hxy hyz ⊢
        cases a <;> cases b <;> cases c <;> simp_all
        · exact ih hxy hyz
        · exact ih hxy hyz

private lemma lexLt_append_left (p x y : Word) : lexLt (p ++ x) (p ++ y) = lexLt x y := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [lexLt, ih]

private lemma lexLt_false_true (p x y : Word) :
    lexLt (p ++ false :: x) (p ++ true :: y) = true := by
  rw [lexLt_append_left]; rfl

private lemma lexLt_iff_split (x y : Word) :
    lexLt x y = true ↔
      (∃ s, s ≠ [] ∧ y = x ++ s) ∨
      (∃ p sx sy, x = p ++ false :: sx ∧ y = p ++ true :: sy) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [lexLt]
    | cons b ys =>
      simp only [lexLt, true_iff]
      left; exact ⟨b :: ys, by simp, rfl⟩
  | cons a xs ih =>
    cases y with
    | nil => simp [lexLt]
    | cons b ys =>
      unfold lexLt
      cases a <;> cases b
      · simp only [beq_self_eq_true, ↓reduceIte, ih]
        constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨p, sx, sy, rfl, rfl⟩)
          · left; exact ⟨s, hs, rfl⟩
          · right; exact ⟨false :: p, sx, sy, rfl, rfl⟩
        · rintro (⟨s, hs, h⟩ | ⟨p, sx, sy, hx, hy⟩)
          · injection h with _ htl; left; exact ⟨s, hs, htl⟩
          · cases p with
            | nil => simp at hy
            | cons c ps =>
              injection hx with _ hxt; injection hy with _ hyt
              right; exact ⟨ps, sx, sy, hxt, hyt⟩
      · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, true_iff]
        right; exact ⟨[], xs, ys, rfl, rfl⟩
      · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Bool.not_true, false_iff]
        rintro (⟨s, _, h⟩ | ⟨p, sx, sy, hx, hy⟩)
        · cases h
        · cases p with
          | nil => simp at hx
          | cons c ps =>
            injection hx with h1 _; injection hy with h2 _; rw [← h1] at h2; cases h2
      · simp only [beq_self_eq_true, ↓reduceIte, ih]
        constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨p, sx, sy, rfl, rfl⟩)
          · left; exact ⟨s, hs, rfl⟩
          · right; exact ⟨true :: p, sx, sy, rfl, rfl⟩
        · rintro (⟨s, hs, h⟩ | ⟨p, sx, sy, hx, hy⟩)
          · injection h with _ htl; left; exact ⟨s, hs, htl⟩
          · cases p with
            | nil => simp at hx
            | cons c ps =>
              injection hx with _ hxt; injection hy with _ hyt
              right; exact ⟨ps, sx, sy, hxt, hyt⟩

private def startsZero (w : Word) : Bool := w.head? == some false

private def RSet (b : Bool) (w : Word) : Finset Word :=
  (bdSet b w).filter (fun u => startsZero u = true)

private def RPoly (b : Bool) (w : Word) : Poly := enumSet (RSet b w)

private lemma startsZero_append_singleton {u : Word} {c : Bool} (hu : u ≠ []) :
    startsZero (u ++ [c]) = startsZero u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a us => rfl

private lemma bdSet_ne_nil {b : Bool} {v w : Word} (hw : w ∈ bdSet b v) : w ≠ [] := by
  rcases mem_bdSet.mp hw with ⟨u, _, rfl, _⟩; simp

private lemma RSet_nil_false : RSet false [] = {[false]} := by
  ext w; simp [RSet, bdSet_nil, startsZero]; rintro rfl; rfl

private lemma RSet_nil_true : RSet true [] = ∅ := by
  ext w; simp [RSet, bdSet_nil, startsZero]; rintro rfl; simp

private lemma RPoly_nil_false : RPoly false [] = Finsupp.single (1, 0) 1 := by
  simp [RPoly, enumSet, RSet_nil_false, ω, zCount, oCount]

private lemma RPoly_nil_true : RPoly true [] = 0 := by
  simp [RPoly, enumSet, RSet_nil_true]

private lemma RSet_snoc_same (w : Word) (b : Bool) :
    RSet b (w ++ [b]) = (RSet b w).image (· ++ [b]) := by
  ext u
  simp only [RSet, bdSet_snoc_same, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hsz⟩
    rw [startsZero_append_singleton (bdSet_ne_nil hx)] at hsz
    exact ⟨x, ⟨hx, hsz⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hsz⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [startsZero_append_singleton (bdSet_ne_nil hx)]
    exact hsz

private lemma RSet_snoc_diff (w : Word) (b : Bool) :
    RSet (!b) (w ++ [b]) = RSet (!b) w ∪ (RSet b w).image (· ++ [!b]) := by
  ext u
  simp only [RSet, bdSet_snoc_diff, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h | ⟨x, hx, rfl⟩, hsz⟩
    · left; exact ⟨h, hsz⟩
    · right
      rw [startsZero_append_singleton (bdSet_ne_nil hx)] at hsz
      exact ⟨x, ⟨hx, hsz⟩, rfl⟩
  · rintro (⟨h, hsz⟩ | ⟨x, ⟨hx, hsz⟩, rfl⟩)
    · exact ⟨Or.inl h, hsz⟩
    · refine ⟨Or.inr ⟨x, hx, rfl⟩, ?_⟩
      rw [startsZero_append_singleton (bdSet_ne_nil hx)]
      exact hsz

private lemma RPoly_snoc_false_false (w : Word) :
    RPoly false (w ++ [false]) = mulX (RPoly false w) := by
  rw [RPoly, RSet_snoc_same, enumSet_image_snoc_false, RPoly]

private lemma RPoly_snoc_false_true (w : Word) :
    RPoly true (w ++ [false]) = mulY (RPoly false w) + RPoly true w := by
  have hdisj : Disjoint (RSet true w) ((RSet false w).image (· ++ [true])) := by
    apply Disjoint.mono (Finset.filter_subset _ _)
      (Finset.image_subset_image (Finset.filter_subset _ _))
    exact bdSet_snoc_diff_disjoint w false
  have hset : RSet true (w ++ [false]) = RSet true w ∪ (RSet false w).image (· ++ [true]) :=
    RSet_snoc_diff w false
  rw [RPoly, hset, enumSet, Finset.sum_union hdisj]
  change RPoly true w + enumSet ((RSet false w).image (· ++ [true])) = _
  rw [enumSet_image_snoc_true, add_comm]; rfl

private lemma RPoly_snoc_true_false (w : Word) :
    RPoly false (w ++ [true]) = RPoly false w + mulX (RPoly true w) := by
  have hdisj : Disjoint (RSet false w) ((RSet true w).image (· ++ [false])) := by
    apply Disjoint.mono (Finset.filter_subset _ _)
      (Finset.image_subset_image (Finset.filter_subset _ _))
    exact bdSet_snoc_diff_disjoint w true
  have hset : RSet false (w ++ [true]) = RSet false w ∪ (RSet true w).image (· ++ [false]) :=
    RSet_snoc_diff w true
  rw [RPoly, hset, enumSet, Finset.sum_union hdisj]
  change RPoly false w + enumSet ((RSet true w).image (· ++ [false])) = _
  rw [enumSet_image_snoc_false]; rfl

private lemma RPoly_snoc_true_true (w : Word) :
    RPoly true (w ++ [true]) = mulY (RPoly true w) := by
  rw [RPoly, RSet_snoc_same, enumSet_image_snoc_true, RPoly]

/-- Shift a polynomial by `(zCount p, oCount p)` (multiplication by `ω(p)`). -/
private def mulWord (p : Word) (f : Poly) : Poly :=
  f.mapDomain (fun q => (zCount p + q.1, oCount p + q.2))

private lemma mulWord_zero (p : Word) : mulWord p 0 = 0 := by simp [mulWord]
private lemma mulWord_add (p : Word) (f g : Poly) :
    mulWord p (f + g) = mulWord p f + mulWord p g := Finsupp.mapDomain_add
private lemma mulWord_sum {ι : Type*} (p : Word) (s : Finset ι) (f : ι → Poly) :
    mulWord p (∑ i ∈ s, f i) = ∑ i ∈ s, mulWord p (f i) :=
  map_sum (AddMonoidHom.mk' (mulWord p) (mulWord_add p)) f s
private lemma mulWord_single (p : Word) (a b : ℕ) (c : ℤ) :
    mulWord p (Finsupp.single (a, b) c) = Finsupp.single (zCount p + a, oCount p + b) c :=
  Finsupp.mapDomain_single
private lemma mulWord_ω (p u : Word) : mulWord p (ω u) = ω (p ++ u) := by
  simp [mulWord_single, ω, zCount_append, oCount_append]
private lemma mulX_mulWord (p : Word) (f : Poly) : mulX (mulWord p f) = mulWord p (mulX f) := by
  simp only [mulX, mulWord, ← Finsupp.mapDomain_comp]
  congr 1
private lemma mulY_mulWord (p : Word) (f : Poly) : mulY (mulWord p f) = mulWord p (mulY f) := by
  simp only [mulY, mulWord, ← Finsupp.mapDomain_comp]
  congr 1

/-- `lem:source-expansion`: `(U_v, H_v)` as sum over `1`-positions of `v`. -/
private lemma source_expansion (v : Word) :
    UPoly v = ∑ i ∈ (Finset.range v.length).filter (fun i => v[i]? == some true),
      mulWord (v.take i) (RPoly false (v.drop (i + 1))) ∧
    HPoly v = ∑ i ∈ (Finset.range v.length).filter (fun i => v[i]? == some true),
      mulWord (v.take i) (RPoly true (v.drop (i + 1))) := by
  induction v using List.reverseRecOn with
  | nil => simp [UPoly_nil, HPoly_nil]
  | append_singleton v b ih =>
    rcases ih with ⟨ihU, ihH⟩
    have hlen : (v ++ [b]).length = v.length + 1 := by simp
    have hfilt_false : (Finset.range (v ++ [b]).length).filter (fun i => (v ++ [b])[i]? == some true) =
        if b = true then
          insert v.length ((Finset.range v.length).filter (fun i => v[i]? == some true))
        else
          (Finset.range v.length).filter (fun i => v[i]? == some true) := by
      ext i
      rw [hlen, Finset.mem_filter, Finset.mem_range]
      by_cases hi : i < v.length
      · have hget : (v ++ [b])[i]? = v[i]? := List.getElem?_append_left hi
        split_ifs <;> simp [hi, Nat.lt_succ_of_lt hi, ne_of_lt hi]
      · by_cases heq : i = v.length
        · subst heq
          have hget : (v ++ [b])[v.length]? = some b := by simp
          cases b <;> simp
        · have hgt : ¬ i < v.length + 1 := by omega
          split_ifs <;> simp [hgt, hi, heq]
    have htake : ∀ i ∈ (Finset.range v.length).filter (fun i => v[i]? == some true),
        (v ++ [b]).take i = v.take i := by
      intro i hi
      have hlt : i < v.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      exact List.take_append_of_le_length (le_of_lt hlt)
    have hdrop : ∀ i ∈ (Finset.range v.length).filter (fun i => v[i]? == some true),
        (v ++ [b]).drop (i + 1) = v.drop (i + 1) ++ [b] := by
      intro i hi
      have hlt : i < v.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [List.drop_append_of_le_length (by omega)]
    cases b
    · rw [hfilt_false, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      constructor
      · rw [UPoly_snoc_false, ihU, mulX_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, RPoly_snoc_false_false, mulX_mulWord]
      · rw [HPoly_snoc_false, ihH, ihU, mulY_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, RPoly_snoc_false_true, mulWord_add, mulY_mulWord, add_comm]
    · rw [hfilt_false]; simp only [↓reduceIte]
      have hnotmem : v.length ∉ (Finset.range v.length).filter (fun i => v[i]? == some true) := by
        simp
      constructor
      · rw [UPoly_snoc_true, ihU, ihH, mulX_sum, ← Finset.sum_add_distrib,
          Finset.sum_insert hnotmem]
        have hlast : mulWord ((v ++ [true]).take v.length) (RPoly false ((v ++ [true]).drop (v.length + 1))) =
            dPoly v := by
          have ht : (v ++ [true]).take v.length = v := by simp
          have hd : (v ++ [true]).drop (v.length + 1) = [] := by simp
          rw [ht, hd, RPoly_nil_false, mulWord_single, dPoly]; simp
        rw [hlast, add_comm (dPoly v)]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, RPoly_snoc_true_false, mulWord_add, mulX_mulWord]
      · rw [HPoly_snoc_true, ihH, mulY_sum, Finset.sum_insert hnotmem]
        have hlast : mulWord ((v ++ [true]).take v.length) (RPoly true ((v ++ [true]).drop (v.length + 1))) = 0 := by
          have hd : (v ++ [true]).drop (v.length + 1) = [] := by simp
          rw [hd, RPoly_nil_true, mulWord_zero]
        rw [hlast, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, RPoly_snoc_true_true, mulY_mulWord]

/-- `lem:embedding-position`: if `r` starts with `false` and `a ++ r <+ a ++ true :: s`, then `r <+ s`. -/
private lemma embedding_position {a r s : Word} (hr : startsZero r = true)
    (hsub : a ++ r <+ a ++ true :: s) : r <+ s := by
  induction a with
  | nil =>
    cases r with
    | nil => simp [startsZero] at hr
    | cons c rs =>
      have hc : c = false := by simpa [startsZero] using hr
      subst hc
      cases hsub with
      | cons _ htail => exact htail
  | cons x xs ih =>
    cases hsub with
    | cons_cons _ htail => exact ih htail
    | cons _ htail =>
      exact ih ((List.sublist_cons_self x (xs ++ r)).trans htail)

private def HSet (v : Word) : Finset Word :=
  (bdSet true v).filter (fun y => lexLt y v = true)

private def LSet (v : Word) : Finset Word := DSet v ∪ HSet v

private lemma DSet_HSet_disjoint (v : Word) : Disjoint (DSet v) (HSet v) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2 hw1

private lemma take_append_drop_eq {v : Word} {i : ℕ} (hi : v[i]? = some true) :
    v.take i ++ true :: v.drop (i + 1) = v := by
  have hlt : i < v.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hget : v[i] = true := by
    have := List.getElem?_eq_getElem hlt
    rw [this] at hi
    exact Option.some.inj hi
  conv_rhs => rw [← List.take_append_drop i v]
  congr 1
  rw [List.drop_eq_getElem_cons hlt, hget]

/-- `prop:H-lex`: `HPoly v = ∑_{y ∈ HSet v} ω y`. -/
private lemma HPoly_eq_enumSet (v : Word) : HPoly v = enumSet (HSet v) := by
  rw [(source_expansion v).2]
  let idxSet := (Finset.range v.length).filter (fun i => v[i]? == some true)
  -- Express each term as sum over `RSet true (v.drop (i + 1))`
  have hterm : ∀ i ∈ idxSet,
      mulWord (v.take i) (RPoly true (v.drop (i + 1))) =
      enumSet ((RSet true (v.drop (i + 1))).image (fun x => v.take i ++ x)) := by
    intro i _
    rw [RPoly, enumSet, mulWord_sum, enumSet,
      Finset.sum_image (fun x1 _ x2 _ h => List.append_cancel_left h)]
    exact Finset.sum_congr rfl fun x _ => mulWord_ω (v.take i) x
  rw [Finset.sum_congr rfl hterm]
  -- Pairwise disjointness and exact union = HSet v
  let f : ℕ → Finset Word := fun i => (RSet true (v.drop (i + 1))).image (fun x => v.take i ++ x)
  have hdisj : Set.PairwiseDisjoint (idxSet : Set ℕ) f := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyi hyj
    rcases Finset.mem_image.mp hyi with ⟨xi, hxi, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨xj, hxj, heq⟩
    have hxi0 : startsZero xi = true := (Finset.mem_filter.mp hxi).2
    have hxj0 : startsZero xj = true := (Finset.mem_filter.mp hxj).2
    have hvi : v[i]? = some true := eq_of_beq (Finset.mem_filter.mp hi).2
    have hvj : v[j]? = some true := eq_of_beq (Finset.mem_filter.mp hj).2
    have hli : i < v.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hlj : j < v.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    -- Look at position `min i j`: one side has `false` (head of x), other has `true` (from v.take)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (v.take i ++ xi)[i]? = some false := by
        cases xi with
        | nil => simp [startsZero] at hxi0
        | cons c xs =>
          have hc : c = false := by simpa [startsZero] using hxi0
          subst hc
          rw [List.getElem?_append_right (by simp [le_of_lt hli])]
          simp [Nat.min_eq_left (le_of_lt hli)]
      have h2 : (v.take j ++ xj)[i]? = some true := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hlt, hvi]
      rw [heq] at h2; rw [h1] at h2; cases h2
    · have h1 : (v.take j ++ xj)[j]? = some false := by
        cases xj with
        | nil => simp [startsZero] at hxj0
        | cons c xs =>
          have hc : c = false := by simpa [startsZero] using hxj0
          subst hc
          rw [List.getElem?_append_right (by simp [le_of_lt hlj])]
          simp [Nat.min_eq_left (le_of_lt hlj)]
      have h2 : (v.take i ++ xi)[j]? = some true := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hgt, hvj]
      rw [← heq] at h2; rw [h1] at h2; cases h2
  have hunion : idxSet.biUnion f = HSet v := by
    ext y
    simp only [Finset.mem_biUnion, f, Finset.mem_image, idxSet, Finset.mem_filter,
      Finset.mem_range, HSet]
    constructor
    · rintro ⟨i, ⟨hlt, hvi⟩, x, hxR, rfl⟩
      have hvi' : v[i]? = some true := eq_of_beq hvi
      have hv_split := take_append_drop_eq hvi'
      have hxbd : x ∈ bdSet true (v.drop (i + 1)) := (Finset.mem_filter.mp hxR).1
      have hx0 : startsZero x = true := (Finset.mem_filter.mp hxR).2
      rcases mem_bdSet.mp hxbd with ⟨xm, hxm, rfl, hxnot⟩
      refine ⟨mem_bdSet.mpr ⟨v.take i ++ xm, ?_, by simp, ?_⟩, ?_⟩
      · conv_rhs => rw [← hv_split]
        exact (List.Sublist.refl (v.take i)).append (List.Sublist.cons true hxm)
      · intro hsub
        rw [List.append_assoc] at hsub
        have hsub' : v.take i ++ (xm ++ [true]) <+ v.take i ++ true :: v.drop (i + 1) := by
          rwa [hv_split]
        exact hxnot (embedding_position hx0 hsub')
      · cases hxm_eq : xm ++ [true] with
        | nil => simp at hxm_eq
        | cons c cs =>
          have hc : c = false := by rw [hxm_eq] at hx0; simpa [startsZero] using hx0
          subst hc
          have hlex := lexLt_false_true (v.take i) cs (v.drop (i + 1))
          rwa [hv_split] at hlex
    · rintro ⟨hybd, hylex⟩
      rcases mem_bdSet.mp hybd with ⟨ym, hym, rfl, hynot⟩
      rcases (lexLt_iff_split _ v).mp hylex with ⟨s, _, hv_eq⟩ | ⟨p, sx, sy, hy_eq, hv_eq⟩
      · exact absurd (by rw [hv_eq]; exact List.sublist_append_left _ s) hynot
      · let i := p.length
        have hlt : i < v.length := by rw [hv_eq]; simp [i]
        have hvi : v[i]? = some true := by
          rw [hv_eq, List.getElem?_append_right (le_refl _)]; simp
        have htake_eq : v.take i = p := by rw [hv_eq, List.take_append_of_le_length (le_refl _)]; simp
        have hdrop_eq : v.drop (i + 1) = sy := by
          rw [hv_eq]; simp [i]
        refine ⟨i, ⟨hlt, beq_iff_eq.mpr hvi⟩, false :: sx, ?_, by rw [htake_eq, hy_eq]⟩
        rw [RSet, Finset.mem_filter]
        refine ⟨?_, rfl⟩
        cases sx using List.reverseRecOn with
        | nil =>
          have h1 : ym ++ [true] = p ++ [false] := hy_eq
          have h2 := List.append_inj_right' h1 rfl
          simp at h2
        | append_singleton sx' c =>
          have h1 : ym ++ [true] = (p ++ false :: sx') ++ [c] := by
            simpa [List.append_assoc] using hy_eq
          have hc : c = true := by
            have := List.append_inj_right' h1 rfl; simpa using this.symm
          subst hc
          have hym_eq : ym = p ++ false :: sx' := List.append_inj_left' h1 rfl
          rw [mem_bdSet]
          refine ⟨false :: sx', ?_, rfl, ?_⟩
          · rw [hdrop_eq]
            rw [hym_eq, hv_eq] at hym
            exact embedding_position rfl hym
          · intro hsub
            apply hynot
            rw [hy_eq, hv_eq]
            rw [hdrop_eq] at hsub
            exact (List.Sublist.refl p).append (List.Sublist.cons true hsub)
  change ∑ i ∈ idxSet, enumSet (f i) = enumSet (HSet v)
  rw [← hunion, enumSet, Finset.sum_biUnion hdisj]
  rfl

private lemma JPoly_eq_enumSet (v : Word) : JPoly v = enumSet (LSet v) := by
  rw [JPoly, IPoly, HPoly_eq_enumSet, LSet, enumSet, enumSet, enumSet,
    Finset.sum_union (DSet_HSet_disjoint v)]

private lemma oCount_le_of_mem_LSet {v y : Word} (hy : y ∈ LSet v) : oCount y ≤ oCount v := by
  rcases Finset.mem_union.mp hy with hD | hH
  · exact oCount_le_of_sublist (mem_DSet.mp hD)
  · have hybd : y ∈ bdSet true v := (Finset.mem_filter.mp hH).1
    have hylex : lexLt y v = true := (Finset.mem_filter.mp hH).2
    rcases mem_bdSet.mp hybd with ⟨ym, hym, rfl, hynot⟩
    rcases (lexLt_iff_split _ v).mp hylex with ⟨s, _, hv_eq⟩ | ⟨p, sx, sy, hy_eq, hv_eq⟩
    · exact absurd (by rw [hv_eq]; exact List.sublist_append_left _ s) hynot
    · cases sx using List.reverseRecOn with
      | nil =>
        have h2 := List.append_inj_right' hy_eq rfl; simp at h2
      | append_singleton sx' c =>
        have h1 : ym ++ [true] = (p ++ false :: sx') ++ [c] := by
          simpa [List.append_assoc] using hy_eq
        have hc : c = true := by
          have := List.append_inj_right' h1 rfl; simpa using this.symm
        subst hc
        have hym_eq : ym = p ++ false :: sx' := List.append_inj_left' h1 rfl
        rw [hym_eq, hv_eq] at hym
        have hsub : false :: sx' <+ sy := embedding_position rfl hym
        have ho1 := oCount_le_of_sublist hsub
        rw [hy_eq, hv_eq]
        simp [oCount] at ho1 ⊢
        omega

/-! ### Part 4: One-sided `1`-deletion, marked deletion inequality, and `ΦNeg (C_v) ≤ 1/2` -/

/-- `lem:lex-delete`: deleting one `true` strictly decreases a word in `lexLt`. -/
private lemma lexLt_delete_true (A B : Word) : lexLt (A ++ B) (A ++ true :: B) = true := by
  rw [lexLt_append_left]
  induction B with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · rfl
    · simpa [lexLt] using ih

/-- `prop:delete-one`: `LSet v` is closed under deleting any single occurrence of `true`. -/
private lemma delete_true_mem_LSet {v A B : Word} (h : A ++ true :: B ∈ LSet v) :
    A ++ B ∈ LSet v := by
  rcases Finset.mem_union.mp h with hD | hH
  · exact Finset.mem_union_left _ (mem_DSet.mpr ((List.Sublist.refl A).append
      (List.Sublist.cons true (List.Sublist.refl B)) |>.trans (mem_DSet.mp hD)))
  · have hybd : A ++ true :: B ∈ bdSet true v := (Finset.mem_filter.mp hH).1
    have hylex : lexLt (A ++ true :: B) v = true := (Finset.mem_filter.mp hH).2
    rcases mem_bdSet.mp hybd with ⟨ym, hym, heq, _⟩
    cases B using List.reverseRecOn with
    | nil =>
      have hA : A = ym := List.append_inj_left' heq rfl
      rw [List.append_nil, hA]
      exact Finset.mem_union_left _ (mem_DSet.mpr hym)
    | append_singleton B' c =>
      have h1 : (A ++ true :: B') ++ [c] = ym ++ [true] := by
        simpa [List.append_assoc] using heq
      have hc : c = true := by
        have := List.append_inj_right' h1 rfl; simpa using this
      subst hc
      have hym_eq : A ++ true :: B' = ym := List.append_inj_left' h1 rfl
      have hsub : A ++ B' <+ v := by
        rw [← hym_eq] at hym
        exact ((List.Sublist.refl A).append (List.Sublist.cons true (List.Sublist.refl B'))).trans hym
      by_cases hmem : A ++ B' ++ [true] <+ v
      · exact Finset.mem_union_left _ (mem_DSet.mpr (by simpa [List.append_assoc] using hmem))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · rw [mem_bdSet]
          exact ⟨A ++ B', hsub, by simp [List.append_assoc], hmem⟩
        · exact lexLt_trans (lexLt_delete_true A (B' ++ [true])) hylex

private def layerSet (v : Word) (a b : ℕ) : Finset Word :=
  (LSet v).filter (fun y => zCount y = a ∧ oCount y = b)

private lemma JPoly_apply (v : Word) (a b : ℕ) :
    JPoly v (a, b) = ((layerSet v a b).card : ℤ) := by
  rw [JPoly_eq_enumSet, enumSet, show (∑ u ∈ LSet v, ω u) (a, b) = ∑ u ∈ LSet v, (ω u) (a, b) from map_sum (Finsupp.applyAddHom (a, b)) ω (LSet v)]
  have h1 : ∀ y ∈ LSet v, (ω y) (a, b) = if zCount y = a ∧ oCount y = b then (1 : ℤ) else 0 := by
    intro y _
    simp [ω, Finsupp.single_apply, Prod.ext_iff, eq_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- `cor:marked-deletion`: `b * j_{a,b} ≤ (a + b) * j_{a, b-1}` for `b ≥ 1`. -/
private lemma marked_deletion (v : Word) (a b : ℕ) (hb : 1 ≤ b) :
    b * (layerSet v a b).card ≤ (a + b) * (layerSet v a (b - 1)).card := by
  -- Pairs (y, pos) with y ∈ layerSet v a b and y[pos]? = some true
  let P := (layerSet v a b).sigma (fun y => (Finset.range y.length).filter (fun i => y[i]? == some true))
  let Q := (layerSet v a (b - 1)) ×ˢ Finset.range (a + b)
  have hcardP : P.card = b * (layerSet v a b).card := by
    rw [Finset.card_sigma]
    have hcnt : ∀ y ∈ layerSet v a b,
        ((Finset.range y.length).filter (fun i => y[i]? == some true)).card = b := by
      intro y hy
      have ho : y.count true = b := (Finset.mem_filter.mp hy).2.2
      rw [← ho]
      have aux : ∀ l : Word, ((Finset.range l.length).filter (fun i => l[i]? == some true)).card =
          l.count true := by
        intro l
        induction l with
        | nil => simp
        | cons c ys ih =>
          rw [List.length_cons]
          have hsplit : (Finset.range (ys.length + 1)).filter (fun i => (c :: ys)[i]? == some true) =
              (if c = true then {0} else ∅) ∪
              ((Finset.range ys.length).filter (fun i => ys[i]? == some true)).image (· + 1) := by
            ext i
            cases i with
            | zero => cases c <;> simp
            | succ i => cases c <;> simp
          rw [hsplit, Finset.card_union_of_disjoint (by cases c <;> simp)]
          rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), ih]
          cases c <;> simp [add_comm]
      exact aux y

    rw [Finset.sum_congr rfl hcnt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcardQ : Q.card = (a + b) * (layerSet v a (b - 1)).card := by
    simp [Q, mul_comm]
  rw [← hcardP, ← hcardQ]
  -- Map `(y, i) ↦ (y.take i ++ y.drop (i + 1), i)` is injective into `Q`
  refine Finset.card_le_card_of_injOn (fun p => (p.1.take p.2 ++ p.1.drop (p.2 + 1), p.2)) ?_ ?_
  · rintro ⟨y, i⟩ hp
    simp only [P, layerSet, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hyL, hz, ho⟩, hi, hget⟩
    have hget' : y[i]? = some true := eq_of_beq hget
    have hsplit := take_append_drop_eq hget'
    have hdelL : y.take i ++ y.drop (i + 1) ∈ LSet v := by
      apply delete_true_mem_LSet
      rwa [hsplit]
    have hdelZ : zCount (y.take i ++ y.drop (i + 1)) = a := by
      have h1 := congrArg zCount hsplit
      rw [zCount_append] at h1 ⊢
      simp [zCount] at h1 hz
      simp [zCount]; omega
    have hdelO : oCount (y.take i ++ y.drop (i + 1)) = b - 1 := by
      have h1 := congrArg oCount hsplit
      rw [oCount_append] at h1 ⊢
      simp [oCount] at h1 ho
      simp [oCount]; omega
    have hylen : y.length = a + b := by rw [← zCount_add_oCount y, hz, ho]
    simp only [Q, Finset.mem_coe, Finset.mem_product, layerSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hdelL, hdelZ, hdelO⟩, by omega⟩
  · rintro ⟨y1, i1⟩ hp1 ⟨y2, i2⟩ hp2 heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hword, rfl⟩
    simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp1 hp2
    have h1 := take_append_drop_eq (eq_of_beq hp1.2.2)
    have h2 := take_append_drop_eq (eq_of_beq hp2.2.2)
    have ht1 : (y1.take i1).length = i1 := List.length_take_of_le (le_of_lt hp1.2.1)
    have ht2 : (y2.take i1).length = i1 := List.length_take_of_le (le_of_lt hp2.2.1)
    have htake_eq : y1.take i1 = y2.take i1 := by
      have := congrArg (List.take i1) hword
      simpa [List.take_append_of_le_length, ht1, ht2] using this
    have hdrop_eq : y1.drop (i1 + 1) = y2.drop (i1 + 1) := by
      have := congrArg (List.drop i1) hword
      simpa [List.drop_append_of_le_length, ht1, ht2] using this
    have hy_eq : y1 = y2 := by rw [← h1, ← h2, htake_eq, hdrop_eq]
    subst hy_eq; rfl

/-! ### Strict negative half-plane functional `ΦNeg` -/

private def ΦNeg (f : Poly) : ℚ :=
  f.sum (fun p c => if p.2 < p.1 then (c : ℚ) / (2 : ℚ) ^ (p.1 + p.2) else 0)

private lemma ΦNeg_zero : ΦNeg 0 = 0 := by simp [ΦNeg]

private lemma ΦNeg_add (f g : Poly) : ΦNeg (f + g) = ΦNeg f + ΦNeg g := by
  unfold ΦNeg
  rw [Finsupp.sum_add_index']
  · intro p; split_ifs <;> simp
  · intro p c1 c2; split_ifs <;> push_cast <;> ring

private lemma ΦNeg_single (a b : ℕ) (c : ℤ) :
    ΦNeg (Finsupp.single (a, b) c) = if b < a then (c : ℚ) / (2 : ℚ) ^ (a + b) else 0 := by
  unfold ΦNeg
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma ΦNeg_sub (f g : Poly) : ΦNeg (f - g) = ΦNeg f - ΦNeg g := by
  apply eq_sub_of_add_eq
  rw [← ΦNeg_add, sub_add_cancel]

private lemma ΦNeg_Λ_single (a b : ℕ) (c : ℤ) :
    ΦNeg (Λ (Finsupp.single (a, b) c)) =
      if a = b then (c : ℚ) / (2 : ℚ) ^ (2 * a + 1)
      else if a = b + 1 then -((c : ℚ) / (2 : ℚ) ^ (2 * b + 2))
      else 0 := by
  unfold Λ
  rw [mulX_single, mulY_single, ΦNeg_sub, ΦNeg_add, ΦNeg_single, ΦNeg_single, ΦNeg_single]
  by_cases h1 : a = b
  · subst h1
    have ha1 : a < a + 1 := by omega
    have ha2 : ¬ (a + 1 < a) := by omega
    have ha3 : ¬ (a < a) := by omega
    simp only [ha1, ha2, ha3, ↓reduceIte, add_zero, sub_zero]
    have : a + 1 + a = 2 * a + 1 := by omega
    rw [this]
  · by_cases h2 : a = b + 1
    · subst h2
      have hb1 : b < b + 1 + 1 := by omega
      have hb2 : ¬ (b + 1 < b + 1) := by omega
      have hb3 : b < b + 1 := by omega
      simp only [h1, hb1, hb2, hb3, ↓reduceIte, add_zero]
      have e1 : b + 1 + 1 + b = 2 * b + 2 := by omega
      have e2 : b + 1 + b = 2 * b + 1 := by omega
      rw [e1, e2, pow_succ]
      ring
    · simp only [h1, h2, ↓reduceIte]
      by_cases hgt : b + 2 ≤ a
      · have g1 : b < a + 1 := by omega
        have g2 : b + 1 < a := by omega
        have g3 : b < a := by omega
        simp only [g1, g2, g3, ↓reduceIte]
        have e1 : a + 1 + b = (a + b) + 1 := by omega
        have e2 : a + (b + 1) = (a + b) + 1 := by omega
        rw [e1, e2, pow_succ]
        ring
      · have l1 : ¬ (b < a + 1) := by omega
        have l2 : ¬ (b + 1 < a) := by omega
        have l3 : ¬ (b < a) := by omega
        simp [l1, l2, l3]

private lemma ΦNeg_Λ_eq (f : Poly) (N : ℕ) (hsupp : ∀ p ∈ f.support, p.1 ≤ N ∧ p.2 ≤ N) :
    ΦNeg (Λ f) =
      ∑ m ∈ Finset.range (N + 1), (f (m, m) : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
      ∑ m ∈ Finset.range N, (f (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2) := by
  have hΛ_sum : Λ f = ∑ p ∈ f.support, Λ (Finsupp.single p (f p)) := by
    have hf : f = ∑ p ∈ f.support, Finsupp.single p (f p) := (Finsupp.sum_single f).symm
    conv_lhs => rw [hf]
    unfold Λ
    rw [mulX_sum, mulY_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hΛ_sum]
  have hΦ_sum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → Poly),
      ΦNeg (∑ p ∈ s, g p) = ∑ p ∈ s, ΦNeg (g p) := fun s g =>
    map_sum (AddMonoidHom.mk' ΦNeg ΦNeg_add) g s
  rw [hΦ_sum]
  have hterm : ∀ p ∈ f.support,
      ΦNeg (Λ (Finsupp.single p (f p))) =
      (if p.1 = p.2 then (f p : ℚ) / (2 : ℚ) ^ (2 * p.1 + 1) else 0) -
      (if p.1 = p.2 + 1 then (f p : ℚ) / (2 : ℚ) ^ (2 * p.2 + 2) else 0) := by
    intro ⟨a, b⟩ _
    rw [ΦNeg_Λ_single]
    dsimp only
    by_cases h1 : a = b
    · subst h1
      simp
    · by_cases h2 : a = b + 1
      · simp [h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  congr 1
  · -- Diagonal sum
    have hdiag : ∑ p ∈ f.support, (if p.1 = p.2 then (f p : ℚ) / (2 : ℚ) ^ (2 * p.1 + 1) else 0) =
        ∑ p ∈ (Finset.range (N + 1)).image (fun m => (m, m)),
          (f p : ℚ) / (2 : ℚ) ^ (2 * p.1 + 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset ?_ ?_
      · intro ⟨a, b⟩ hp
        rw [Finset.mem_filter] at hp
        have hle := hsupp (a, b) hp.1
        rw [Finset.mem_image]
        exact ⟨a, Finset.mem_range.mpr (by omega), Prod.ext rfl hp.2⟩
      · intro ⟨a, b⟩ himg hnot
        rcases Finset.mem_image.mp himg with ⟨m, _, hm⟩
        have h1 : a = m ∧ b = m := Prod.mk.inj hm.symm
        have hzero : f (a, b) = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz, by omega⟩)
        simp [hzero]
    rw [hdiag, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  · -- Subdiagonal sum
    have hsub : ∑ p ∈ f.support, (if p.1 = p.2 + 1 then (f p : ℚ) / (2 : ℚ) ^ (2 * p.2 + 2) else 0) =
        ∑ p ∈ (Finset.range N).image (fun m => (m + 1, m)),
          (f p : ℚ) / (2 : ℚ) ^ (2 * p.2 + 2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset ?_ ?_
      · intro ⟨a, b⟩ hp
        rw [Finset.mem_filter] at hp
        have hle := hsupp (a, b) hp.1
        rw [Finset.mem_image]
        exact ⟨b, Finset.mem_range.mpr (by omega), Prod.ext hp.2.symm rfl⟩
      · intro ⟨a, b⟩ himg hnot
        rcases Finset.mem_image.mp himg with ⟨m, _, hm⟩
        have h1 : a = m + 1 ∧ b = m := Prod.mk.inj hm.symm
        have hzero : f (a, b) = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz, by omega⟩)
        simp [hzero]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]

/-- Main analytic-combinatorial bound: `ΦNeg (C_v) ≤ 1/2` for every binary word `v`. -/
private theorem ΦNeg_CPoly_le_half (v : Word) : ΦNeg (CPoly v) ≤ 1 / 2 := by
  rw [cross_factor, ΦNeg_add, ΦNeg_add, ΦNeg_single]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add]
  let N := v.length + 1
  have hsupp : ∀ p ∈ (JPoly v).support, p.1 ≤ N ∧ p.2 ≤ N := by
    intro ⟨a, b⟩ hp
    rw [Finsupp.mem_support_iff, JPoly_apply] at hp
    have hne : (layerSet v a b).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨y, hy⟩
    rcases Finset.mem_filter.mp hy with ⟨hyL, rfl, rfl⟩
    have hylen : y.length ≤ v.length + 1 := by
      rcases Finset.mem_union.mp hyL with hD | hH
      · have := (mem_DSet.mp hD).length_le; omega
      · rcases mem_bdSet.mp (Finset.mem_filter.mp hH).1 with ⟨u, hu, rfl, _⟩
        have := hu.length_le; simp; omega
    have hsum := zCount_add_oCount y
    omega
  rw [ΦNeg_Λ_eq (JPoly v) N hsupp]
  -- Split off `m = 0` from the first sum and pair `m ≥ 1` terms
  have hsum_split :
      ∑ m ∈ Finset.range (N + 1), (JPoly v (m, m) : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
      ∑ m ∈ Finset.range N, (JPoly v (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2) =
      (JPoly v (0, 0) : ℚ) / 2 +
      ∑ m ∈ Finset.range N,
        ((JPoly v (m + 1, m + 1) : ℚ) / (2 : ℚ) ^ (2 * (m + 1) + 1) -
         (JPoly v (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2)) := by
    rw [Finset.sum_range_succ', Finset.sum_sub_distrib]
    simp only [Nat.mul_zero, zero_add, pow_one]
    ring
  rw [hsum_split]
  -- Check `JPoly v (0, 0) = 1`
  have h00 : JPoly v (0, 0) = 1 := by
    rw [JPoly_apply]
    have hset : layerSet v 0 0 = {[]} := by
      ext y
      simp only [layerSet, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hz, ho⟩
        have := zCount_add_oCount y
        exact List.eq_nil_of_length_eq_zero (by omega)
      · rintro rfl
        exact ⟨Finset.mem_union_left _ (nil_mem_DSet v), rfl, rfl⟩
    rw [hset]; simp
  rw [h00]; push_cast
  -- Each defect term is `≤ 0` by `marked_deletion`
  have hdef : ∀ m : ℕ,
      (JPoly v (m + 1, m + 1) : ℚ) / (2 : ℚ) ^ (2 * (m + 1) + 1) -
      (JPoly v (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2) ≤ 0 := by
    intro m
    rw [JPoly_apply, JPoly_apply]
    have hmd := marked_deletion v (m + 1) (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hmd
    have h2 : (layerSet v (m + 1) (m + 1)).card ≤ 2 * (layerSet v (m + 1) m).card := by
      have : (m + 1) * (layerSet v (m + 1) (m + 1)).card ≤ (m + 1) * (2 * (layerSet v (m + 1) m).card) := by
        linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have h2q : ((layerSet v (m + 1) (m + 1)).card : ℚ) ≤ 2 * ((layerSet v (m + 1) m).card : ℚ) := by
      exact_mod_cast h2
    have hpow : (2 : ℚ) ^ (2 * (m + 1) + 1) = 2 * (2 : ℚ) ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ]; ring
    rw [hpow]
    have hp : (0 : ℚ) < (2 : ℚ) ^ (2 * m + 2) := by positivity
    have hdiv : ((layerSet v (m + 1) (m + 1)).card : ℚ) / (2 * (2 : ℚ) ^ (2 * m + 2)) ≤
        ((layerSet v (m + 1) m).card : ℚ) / (2 : ℚ) ^ (2 * m + 2) := by
      rw [div_le_div_iff₀ (by positivity) hp]
      nlinarith
    push_cast; linarith
  -- Now split on `zCount v ≤ oCount v` vs `oCount v < zCount v`
  by_cases hzo : zCount v ≤ oCount v
  · have hs0 : ΦNeg (sPoly v) = 0 := by
      rw [sPoly, ΦNeg_single, ite_eq_right (fun h => by omega)]
    rw [hs0, add_zero]
    have hsum0 : ∑ m ∈ Finset.range N,
        ((JPoly v (m + 1, m + 1) : ℚ) / (2 : ℚ) ^ (2 * (m + 1) + 1) -
         (JPoly v (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2)) ≤ 0 :=
      Finset.sum_nonpos fun m _ => hdef m
    linarith
  · push Not at hzo
    -- `o := oCount v < zCount v`, so `o < N` and the `m = o` defect is `≤ -1 / 2^(2o+2)`
    let o := oCount v
    have ho_lt_N : o < N := by
      have := zCount_add_oCount v; dsimp [N, o]; omega
    have hdiag_zero : JPoly v (o + 1, o + 1) = 0 := by
      rw [JPoly_apply]
      have hemp : layerSet v (o + 1) (o + 1) = ∅ := by
        ext y; simp only [layerSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hyL _ ho'
        have := oCount_le_of_mem_LSet hyL
        dsimp [o] at ho'; omega
      rw [hemp]; simp
    have hsub_ge1 : 1 ≤ (layerSet v (o + 1) o).card := by
      -- Build a subsequence of `v` with all `o` ones and `o + 1` zeros!
      have exists_sub : ∀ (w : Word) (kz : ℕ), kz ≤ zCount w →
          ∃ u, u <+ w ∧ zCount u = kz ∧ oCount u = oCount w := by
        intro w
        induction w with
        | nil =>
          intro kz hkz
          have : kz = 0 := by simp [zCount] at hkz; omega
          subst this; exact ⟨[], List.Sublist.slnil, rfl, rfl⟩
        | cons b ws ih =>
          intro kz hkz
          cases b
          · simp only [zCount, List.count_cons, oCount] at hkz ⊢
            by_cases h0 : kz = 0
            · subst h0
              obtain ⟨u, hu, huz, huo⟩ := ih 0 (Nat.zero_le _)
              exact ⟨u, List.Sublist.cons false hu, huz, by simpa [oCount] using huo⟩
            · obtain ⟨u, hu, huz, huo⟩ := ih (kz - 1) (by simp [zCount] at hkz ⊢; omega)
              exact ⟨false :: u, List.Sublist.cons_cons false hu,
                by simp [zCount] at huz ⊢; omega, by simpa [oCount] using huo⟩
          · obtain ⟨u, hu, huz, huo⟩ := ih kz (by simpa [zCount] using hkz)
            exact ⟨true :: u, List.Sublist.cons_cons true hu,
              by simpa [zCount] using huz, by simp [oCount] at huo ⊢; omega⟩
      obtain ⟨u, huv, huz, huo⟩ := exists_sub v (o + 1) (by dsimp [o]; omega)
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (mem_DSet.mpr huv), huz, huo⟩⟩
    have hterm_o :
        (JPoly v (o + 1, o + 1) : ℚ) / (2 : ℚ) ^ (2 * (o + 1) + 1) -
        (JPoly v (o + 1, o) : ℚ) / (2 : ℚ) ^ (2 * o + 2) ≤ -(1 / (2 : ℚ) ^ (2 * o + 2)) := by
      rw [hdiag_zero, JPoly_apply]
      simp only [Int.cast_zero, zero_div, zero_sub, Int.cast_natCast, neg_le_neg_iff]
      have h1q : (1 : ℚ) ≤ ((layerSet v (o + 1) o).card : ℚ) := by exact_mod_cast hsub_ge1
      exact div_le_div_of_nonneg_right h1q (by positivity)
    have hsum_le :
        ∑ m ∈ Finset.range N,
          ((JPoly v (m + 1, m + 1) : ℚ) / (2 : ℚ) ^ (2 * (m + 1) + 1) -
           (JPoly v (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2)) ≤
        -(1 / (2 : ℚ) ^ (2 * o + 2)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ho_lt_N)]
      have hrest : ∑ m ∈ (Finset.range N).erase o,
          ((JPoly v (m + 1, m + 1) : ℚ) / (2 : ℚ) ^ (2 * (m + 1) + 1) -
           (JPoly v (m + 1, m) : ℚ) / (2 : ℚ) ^ (2 * m + 2)) ≤ 0 :=
        Finset.sum_nonpos fun m _ => hdef m
      linarith
    have hs_le : ΦNeg (sPoly v) ≤ 1 / (2 : ℚ) ^ (2 * o + 2) := by
      rw [sPoly, ΦNeg_single]; simp only [show oCount v + 1 < zCount v + 1 by omega, ↓reduceIte]
      simp only [Int.cast_one]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by dsimp [o]; omega)
    linarith


/-! ### Part 5: Binary words, carry automaton, and first-exit fiber counting -/

private def allWords : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (allWords n).image (false :: ·) ∪ (allWords n).image (true :: ·)

private lemma mem_allWords {n : ℕ} {w : Word} : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allWords]
  | succ n ih =>
    simp only [allWords, Finset.mem_union, Finset.mem_image, ih]
    cases w with
    | nil => simp
    | cons b ws =>
      cases b <;> simp

private lemma allWords_succ_disjoint (n : ℕ) :
    Disjoint ((allWords n).image (false :: ·)) ((allWords n).image (true :: ·)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
  cases h

private def ofWord : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofWord bs

private def toWord : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: toWord k (n / 2)

private lemma toWord_length (k n : ℕ) : (toWord k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toWord, ih]

private lemma ofWord_lt (w : Word) : ofWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofWord]
  | cons b ws ih =>
    cases b <;> simp only [ofWord, List.length_cons, pow_succ, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma ofWord_toWord (k n : ℕ) : ofWord (toWord k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [toWord, ofWord, Nat.mod_one]
  | succ k ih =>
    simp only [toWord, ofWord, ih]
    have hdiv : n % 2 ^ (k + 1) = n % 2 + 2 * ((n / 2) % 2 ^ k) := by
      rw [pow_succ', Nat.mod_mul]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma ofWord_toWord_of_lt {k n : ℕ} (hn : n < 2 ^ k) : ofWord (toWord k n) = n := by
  rw [ofWord_toWord, Nat.mod_eq_of_lt hn]

private lemma toWord_ofWord (w : Word) : toWord w.length (ofWord w) = w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    cases b
    · simp only [List.length_cons, ofWord, Bool.false_eq_true, ↓reduceIte, zero_add, toWord]
      have h1 : (2 * ofWord ws) % 2 = 0 := by omega
      have h2 : (2 * ofWord ws) / 2 = ofWord ws := by omega
      simp [h1, h2, ih]
    · simp only [List.length_cons, ofWord, ↓reduceIte, toWord]
      have h1 : (1 + 2 * ofWord ws) % 2 = 1 := by omega
      have h2 : (1 + 2 * ofWord ws) / 2 = ofWord ws := by omega
      simp [h1, h2, ih]

private lemma binaryWeight_zero : binaryWeight 0 = 0 := by
  simp [binaryWeight]

private lemma binaryWeight_step (n : ℕ) :
    binaryWeight n = n % 2 + binaryWeight (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [binaryWeight]
  · unfold binaryWeight
    rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn), List.sum_cons]

private lemma oCount_toWord {k n : ℕ} (hn : n < 2 ^ k) : oCount (toWord k n) = binaryWeight n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst this; simp [toWord, oCount, binaryWeight]
  | succ k ih =>
    rw [toWord, binaryWeight_step n]
    have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
    have ih' := ih hdiv
    simp only [oCount, List.count_cons] at ih' ⊢
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0, ih']
    · simp [h1, ih', add_comm]

private lemma ofWord_map_not (w : Word) : ofWord (w.map (!·)) + ofWord w = 2 ^ w.length - 1 := by
  induction w with
  | nil => simp [ofWord]
  | cons b ws ih =>
    have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by omega)
    cases b <;> simp only [List.map_cons, ofWord, List.length_cons, pow_succ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma oCount_map_not (w : Word) : oCount (w.map (!·)) = zCount w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    cases b <;> simp [oCount, zCount] at ih ⊢ <;> omega

private lemma oCount_toWord_comp {k n : ℕ} (hn : n < 2 ^ k) :
    oCount (toWord k (2 ^ k - 1 - n)) = k - binaryWeight n := by
  let w := toWord k n
  have hwlen : w.length = k := toWord_length k n
  have hcomp : ofWord (w.map (!·)) = 2 ^ k - 1 - n := by
    have h1 := ofWord_map_not w
    have h2 : ofWord w = n := ofWord_toWord_of_lt hn
    rw [hwlen, h2] at h1
    omega
  have htw : toWord k (2 ^ k - 1 - n) = w.map (!·) := by
    rw [← hcomp, show k = (w.map (!·)).length by simp [hwlen], toWord_ofWord]
  rw [htw, oCount_map_not]
  have hsum := zCount_add_oCount w
  have ho : oCount w = binaryWeight n := oCount_toWord hn
  omega

/-- Single-bit full adder: `(a, t, c) ↦ (b, c_next)`. -/
private def addBit (a t c : Bool) : Bool × Bool :=
  let s := (if a then 1 else 0) + (if t then 1 else 0) + (if c then 1 else 0)
  (s % 2 == 1, decide (2 ≤ s))

private def runAdd : Word → Word → Bool → Word × Bool
  | [], _, c => ([], c)
  | _, [], c => ([], c)
  | a :: as, t :: ts, c =>
    let p := addBit a t c
    let q := runAdd as ts p.2
    (p.1 :: q.1, q.2)

private def activeWord : Word → Word → Bool → Word
  | [], _, _ => []
  | _, [], _ => []
  | a :: as, t :: ts, c =>
    let p := addBit a t c
    if c != t then (!a) :: activeWord as ts p.2
    else activeWord as ts p.2

private lemma runAdd_length {aw tw : Word} (hlen : aw.length = tw.length) (c : Bool) :
    (runAdd aw tw c).1.length = aw.length := by
  induction aw generalizing tw c with
  | nil => simp [runAdd]
  | cons a as ih =>
    cases tw with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons] at hlen
      simp [runAdd, ih (tw := ts) (by omega)]

private lemma runAdd_ofWord {aw tw : Word} (hlen : aw.length = tw.length) (c : Bool) :
    ofWord (runAdd aw tw c).1 + (if (runAdd aw tw c).2 then 2 ^ aw.length else 0) =
      ofWord aw + ofWord tw + (if c then 1 else 0) := by
  induction aw generalizing tw c with
  | nil =>
    cases tw with
    | nil => cases c <;> simp [runAdd, ofWord]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases tw with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons] at hlen
      have ih' := ih (tw := ts) (by omega) (addBit a t c).2
      simp only [runAdd, ofWord, List.length_cons, pow_succ]
      cases a <;> cases t <;> cases c <;> simp only [addBit, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, beq_self_eq_true, Nat.reduceLeDiff, decide_true, decide_false, Nat.zero_add, Nat.add_zero] at ih' ⊢ <;> (cases h : (runAdd as ts _).2 <;> simp [h] at ih' ⊢ <;> omega)

private lemma runAdd_weight_diff {aw tw : Word} (hlen : aw.length = tw.length) (c : Bool) :
    (oCount (runAdd aw tw c).1 : ℤ) - (oCount aw : ℤ) =
      (oCount (activeWord aw tw c) : ℤ) - (zCount (activeWord aw tw c) : ℤ) := by
  induction aw generalizing tw c with
  | nil => simp [runAdd, activeWord, oCount, zCount]
  | cons a as ih =>
    cases tw with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons] at hlen
      have ih' := ih (tw := ts) (by omega) (addBit a t c).2
      simp only [runAdd, activeWord]
      cases a <;> cases t <;> cases c <;>
        simp [addBit, oCount, zCount] at ih' ⊢ <;> omega

private lemma runAdd_final_carry {aw tw : Word} (hlen : aw.length = tw.length) (c : Bool)
    {u : Word} {ξ : Bool} (hact : activeWord aw tw c = u ++ [ξ]) :
    (runAdd aw tw c).2 = !ξ := by
  induction aw generalizing tw c u with
  | nil => simp [activeWord] at hact
  | cons a as ih =>
    cases tw with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons] at hlen
      simp only [activeWord] at hact
      simp only [runAdd]
      by_cases hct : (c != t) = true
      · simp only [hct] at hact
        cases u with
        | nil =>
          injection hact with hξ htail
          have hp2 : (addBit a t c).2 = !ξ := by
            cases a <;> cases t <;> cases c <;> simp [addBit] at hct hξ ⊢ <;> subst hξ <;> rfl
          have hstay : ∀ {as' ts' : Word} (_ : as'.length = ts'.length) (c' : Bool),
              activeWord as' ts' c' = [] → (runAdd as' ts' c').2 = c' := by
            intro as'
            induction as' with
            | nil => intro ts' _ c' _; simp [runAdd]
            | cons a' as'' ih' =>
              intro ts' hl' c' ha'
              cases ts' with
              | nil => simp at hl'
              | cons t' ts'' =>
                simp only [activeWord] at ha'
                by_cases hct' : (c' != t') = true
                · simp only [hct'] at ha'; cases ha'
                · simp only [hct'] at ha'
                  have hc' : (addBit a' t' c').2 = c' := by
                    cases a' <;> cases t' <;> cases c' <;> simp [addBit] at hct' ⊢
                  rw [runAdd, hc']
                  exact ih' (ts' := ts'') (by simp at hl'; omega) c' (by rwa [hc'] at ha')
          rw [hstay (ts' := ts) (by omega) (addBit a t c).2 htail, hp2]
        | cons u0 us =>
          injection hact with _ htail
          exact ih (tw := ts) (by omega) (addBit a t c).2 htail
      · simp only [hct] at hact
        exact ih (tw := ts) (by omega) (addBit a t c).2 hact

/-- Core 25-line structural induction for first-exit fiber counting (`prop:first-exit`). -/
private lemma countAw_prefix (q : Word) : ∀ (ξ : Bool) (ws : Word),
    ((allWords q.length).filter (fun aw => activeWord aw q (!ξ) = ws)).card =
      if (ξ :: ws).dropLast <+ q ∧ ¬(ξ :: ws <+ q) then 2 ^ (q.length - ws.length) else 0 := by
  induction q with
  | nil =>
    intro ξ ws
    cases ws with
    | nil =>
      have : ({[]} : Finset Word).filter (fun aw => activeWord aw [] (!ξ) = []) = {[]} := by
        ext aw; simp; rintro rfl; rfl
      simp [allWords, this]
    | cons w0 ws' =>
      have : ({[]} : Finset Word).filter (fun aw => activeWord aw [] (!ξ) = w0 :: ws') = ∅ := by
        ext aw; simp; rintro rfl; simp [activeWord]
      simp [allWords, this]
  | cons b qs ih =>
    intro ξ ws
    rw [List.length_cons, allWords, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (allWords_succ_disjoint qs.length))]
    have hfilt_cons : ∀ (a : Bool),
        (((allWords qs.length).image (a :: ·)).filter (fun aw => activeWord aw (b :: qs) (!ξ) = ws)).card =
        ((allWords qs.length).filter (fun as => activeWord (a :: as) (b :: qs) (!ξ) = ws)).card := by
      intro a
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
    rw [hfilt_cons false, hfilt_cons true]
    by_cases hb : b = !ξ
    · -- Inactive bit: `c = !ξ == b`, both `a = false` and `a = true` keep carry `!ξ` and emit nothing!
      subst hb
      have hact_inact : ∀ (a : Bool) (as : Word),
          activeWord (a :: as) ((!ξ) :: qs) (!ξ) = activeWord as qs (!ξ) := by
        intro a as; cases a <;> cases ξ <;> simp [activeWord, addBit]
      simp only [hact_inact, ih ξ ws]
      have hiff1 : (ξ :: ws).dropLast <+ (!ξ) :: qs ↔ (ξ :: ws).dropLast <+ qs := by
        cases ws with
        | nil => simp
        | cons w0 ws' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          constructor
          · intro h; cases ξ <;> cases h with
            | cons _ ht => exact ht
          · exact List.Sublist.cons (!ξ)
      have hiff2 : ξ :: ws <+ (!ξ) :: qs ↔ ξ :: ws <+ qs := by
        constructor
        · intro h; cases ξ <;> cases h with
          | cons _ ht => exact ht
        · exact List.Sublist.cons (!ξ)
      simp only [hiff1, hiff2]
      by_cases hc : (ξ :: ws).dropLast <+ qs ∧ ¬(ξ :: ws <+ qs)
      · simp only [hc.1, hc.2, and_self, not_false_eq_true, ↓reduceIte]
        have hlen : ws.length ≤ qs.length := by
          have := hc.1.length_le; simp at this; exact this
        have hpow : qs.length + 1 - ws.length = (qs.length - ws.length) + 1 := by omega
        rw [hpow, pow_succ]; ring
      · simp [hc]
    · -- Active bit: `b = ξ ≠ !ξ`, emits `!a` and transitions carry to `!a`!
      have hbq : b = ξ := by cases b <;> cases ξ <;> simp_all
      subst hbq
      have hact_act : ∀ (a : Bool) (as : Word),
          activeWord (a :: as) (b :: qs) (!b) = (!a) :: activeWord as qs a := by
        intro a as; cases a <;> cases b <;> simp [activeWord, addBit]
      simp only [hact_act]
      cases ws with
      | nil =>
        have hsub : [b] <+ b :: qs := List.Sublist.cons_cons b (List.nil_sublist qs)
        simp [hsub]
      | cons ξ' ws' =>
        have hiff1' : (b :: ξ' :: ws').dropLast <+ b :: qs ↔ (ξ' :: ws').dropLast <+ qs := by
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_sublist_cons]
        have hiff2' : b :: ξ' :: ws' <+ b :: qs ↔ ξ' :: ws' <+ qs := List.cons_sublist_cons
        simp only [hiff1', hiff2']
        have hsublen : qs.length + 1 - (ξ' :: ws').length = qs.length - ws'.length := by simp
        rw [hsublen]
        cases ξ'
        · -- `ξ' = false`: only `a = true` (`!a = false`) matches!
          simp only [Bool.not_false, Bool.not_true, List.cons.injEq, Bool.true_eq_false, false_and,
            true_and, Finset.filter_false, Finset.card_empty, zero_add]
          simpa using ih false ws'
        · -- `ξ' = true`: only `a = false` (`!a = true`) matches!
          simp only [Bool.not_false, Bool.not_true, List.cons.injEq, Bool.false_eq_true, false_and,
            true_and, Finset.filter_false, Finset.card_empty, add_zero]
          simpa using ih true ws'

private lemma countAw_c0 (v : Word) (w : Word) :
    ((allWords (v.length + 2)).filter (fun aw => activeWord aw (true :: false :: v) false = w)).card =
      if w ≠ [] ∧ w.dropLast <+ (false :: v) ∧ ¬(w <+ (false :: v)) then
        2 ^ (v.length + 2 - w.length)
      else 0 := by
  rw [allWords, Finset.filter_union,
    Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (allWords_succ_disjoint (v.length + 1)))]
  have hfilt : ∀ (a : Bool),
      (((allWords (v.length + 1)).image (a :: ·)).filter
        (fun aw => activeWord aw (true :: false :: v) false = w)).card =
      ((allWords (v.length + 1)).filter
        (fun as => (!a) :: activeWord as (false :: v) a = w)).card := by
    intro a
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
    cases a <;> simp [activeWord, addBit]
  rw [hfilt false, hfilt true]
  cases w with
  | nil => simp
  | cons ξ ws =>
    have hlen : (false :: v).length = v.length + 1 := rfl
    have hsub : v.length + 2 - (ξ :: ws).length = (false :: v).length - ws.length := by simp
    cases ξ
    · simp only [Bool.not_false, Bool.not_true, List.cons.injEq, Bool.true_eq_false, false_and,
        true_and, Finset.filter_false, Finset.card_empty, zero_add, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hsub]; exact countAw_prefix (false :: v) false ws
    · simp only [Bool.not_false, Bool.not_true, List.cons.injEq, Bool.false_eq_true, false_and,
        true_and, Finset.filter_false, Finset.card_empty, add_zero, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hsub]; exact countAw_prefix (false :: v) true ws

private lemma countAw_c1 (v : Word) (w : Word) :
    ((allWords (v.length + 2)).filter (fun aw => activeWord aw (true :: false :: v) true = w)).card =
      if w ≠ [] ∧ w.dropLast <+ v ∧ ¬(w <+ v) then
        2 ^ (v.length + 2 - w.length)
      else 0 := by
  -- Step 1: bit 0 is `true = c₀` (inactive: multiplies count by 2!)
  rw [allWords, Finset.filter_union,
    Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (allWords_succ_disjoint (v.length + 1)))]
  have hstep1 : ∀ (a : Bool),
      (((allWords (v.length + 1)).image (a :: ·)).filter
        (fun aw => activeWord aw (true :: false :: v) true = w)).card =
      ((allWords (v.length + 1)).filter
        (fun as => activeWord as (false :: v) true = w)).card := by
    intro a
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
    cases a <;> simp [activeWord, addBit]
  rw [hstep1 false, hstep1 true]
  -- Step 2: bit 1 is `false ≠ true` (active!)
  have hinner : ((allWords (v.length + 1)).filter
      (fun as => activeWord as (false :: v) true = w)).card =
      if w ≠ [] ∧ w.dropLast <+ v ∧ ¬(w <+ v) then 2 ^ (v.length + 1 - w.length) else 0 := by
    rw [allWords, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (allWords_succ_disjoint v.length))]
    have hfilt : ∀ (a : Bool),
        (((allWords v.length).image (a :: ·)).filter
          (fun as => activeWord as (false :: v) true = w)).card =
        ((allWords v.length).filter
          (fun bs => (!a) :: activeWord bs v a = w)).card := by
      intro a
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      congr 1; ext bs; cases a <;> simp [activeWord, addBit]
    rw [hfilt false, hfilt true]
    cases w with
    | nil => simp
    | cons ξ ws =>
      have hsub : v.length + 1 - (ξ :: ws).length = v.length - ws.length := by simp
      cases ξ
      · simp only [Bool.not_false, Bool.not_true, List.cons.injEq, Bool.true_eq_false, false_and,
          true_and, Finset.filter_false, Finset.card_empty, zero_add, ne_eq, reduceCtorEq, not_false_eq_true]
        rw [hsub]; exact countAw_prefix v false ws
      · simp only [Bool.not_false, Bool.not_true, List.cons.injEq, Bool.false_eq_true, false_and,
          true_and, Finset.filter_false, Finset.card_empty, add_zero, ne_eq, reduceCtorEq, not_false_eq_true]
        rw [hsub]; exact countAw_prefix v true ws
  rw [hinner]
  split_ifs with hc
  · have hlen : w.length ≤ v.length + 1 := by
      have h1 := hc.2.1.length_le
      have h2 : w.dropLast.length = w.length - 1 := List.length_dropLast
      omega
    have hpow : v.length + 2 - w.length = (v.length + 1 - w.length) + 1 := by omega
    rw [hpow, pow_succ]; ring
  · simp

/-- Connect `ΦNeg (enumSet S)` to the rational weighted sum over `S`. -/
private lemma ΦNeg_enumSet (S : Finset Word) :
    ΦNeg (enumSet S) =
      ∑ w ∈ S, if oCount w < zCount w then (1 : ℚ) / (2 : ℚ) ^ w.length else 0 := by
  unfold enumSet
  have hΦ_sum : ∀ (s : Finset Word) (g : Word → Poly),
      ΦNeg (∑ w ∈ s, g w) = ∑ w ∈ s, ΦNeg (g w) := fun s g =>
    map_sum (AddMonoidHom.mk' ΦNeg ΦNeg_add) g s
  rw [hΦ_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ω, ΦNeg_single, zCount_add_oCount]
  simp

/-- Fiber-sum bound for `tw = true :: false :: v`: total count of cyclic solutions with
`oCount B < oCount A` is at most `2 ^ (v.length + 1)`. -/
private lemma cyclic_count_le (v : Word) :
    ((allWords (v.length + 2)).filter (fun aw =>
      (runAdd aw (true :: false :: v) false).2 = false ∧
      oCount (runAdd aw (true :: false :: v) false).1 < oCount aw)).card +
    ((allWords (v.length + 2)).filter (fun aw =>
      (runAdd aw (true :: false :: v) true).2 = true ∧
      oCount (runAdd aw (true :: false :: v) true).1 < oCount aw)).card ≤
    2 ^ (v.length + 1) := by
  let tw := true :: false :: v
  let k := v.length + 2
  let S0 := (allWords k).filter (fun aw =>
    (runAdd aw tw false).2 = false ∧ oCount (runAdd aw tw false).1 < oCount aw)
  let S1 := (allWords k).filter (fun aw =>
    (runAdd aw tw true).2 = true ∧ oCount (runAdd aw tw true).1 < oCount aw)
  have hS0 : (S0.card : ℚ) / (2 : ℚ) ^ k = ΦNeg (BPoly true (false :: v)) := by
    rw [BPoly, ΦNeg_enumSet]
    -- Partition S0 by `activeWord aw tw false ∈ bdSet true (false :: v)`
    have hmap : ∀ aw ∈ S0, activeWord aw tw false ∈ bdSet true (false :: v) := by
      intro aw haw
      have hmem := (Finset.mem_filter.mp haw).1
      have hcf := (Finset.mem_filter.mp haw).2.1
      have hlen : aw.length = k := mem_allWords.mp hmem
      have hpos : 0 < ((allWords k).filter (fun x => activeWord x tw false = activeWord aw tw false)).card :=
        Finset.card_pos.mpr ⟨aw, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
      rw [countAw_c0] at hpos
      have hc : activeWord aw tw false ≠ [] ∧ (activeWord aw tw false).dropLast <+ false :: v ∧
          ¬(activeWord aw tw false <+ false :: v) := by
        by_contra h; rw [ite_eq_right (fun h' => absurd h' h)] at hpos; omega
      cases hw : activeWord aw tw false using List.reverseRecOn with
      | nil => exact absurd hw hc.1
      | append_singleton u b =>
        have hb : b = true := by
          have := runAdd_final_carry (show aw.length = tw.length by simp [tw, k, hlen]) false hw
          rw [hcf] at this; cases b <;> simp at this; rfl
        subst hb
        rw [mem_bdSet]
        refine ⟨u, ?_, rfl, ?_⟩
        · simpa [hw] using hc.2.1
        · simpa [hw] using hc.2.2
    have hcard0 : S0.card = ∑ w ∈ bdSet true (false :: v),
        if oCount w < zCount w then 2 ^ (k - w.length) else 0 := by
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases mem_bdSet.mp hw with ⟨u, hu, rfl, hnot⟩
      by_cases hlt : oCount (u ++ [true]) < zCount (u ++ [true])
      · simp only [hlt, ↓reduceIte]
        have hfeq : S0.filter (fun aw => activeWord aw tw false = u ++ [true]) =
            (allWords k).filter (fun aw => activeWord aw tw false = u ++ [true]) := by
          ext aw
          simp only [S0, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hm, _, _⟩, ha⟩; exact ⟨hm, ha⟩
          · rintro ⟨hm, ha⟩
            have hlen : aw.length = tw.length := by simp [tw, k, mem_allWords.mp hm]
            refine ⟨⟨hm, ?_, ?_⟩, ha⟩
            · exact runAdd_final_carry hlen false ha
            · have hd := runAdd_weight_diff hlen false; rw [ha] at hd; omega
        rw [hfeq, countAw_c0]
        have hcond : u ++ [true] ≠ [] ∧ (u ++ [true]).dropLast <+ false :: v ∧ ¬(u ++ [true] <+ false :: v) :=
          ⟨by simp, by simpa using hu, hnot⟩
        split_ifs with h
        · rfl
        · exact absurd hcond h
      · simp only [hlt, ↓reduceIte]
        have hemp : S0.filter (fun aw => activeWord aw tw false = u ++ [true]) = ∅ := by
          ext aw; simp only [S0, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hm, _, hwo⟩ ha
          have hlen : aw.length = tw.length := by simp [tw, k, mem_allWords.mp hm]
          have hd := runAdd_weight_diff hlen false; rw [ha] at hd; omega
        rw [hemp]; simp
    rw [hcard0, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases mem_bdSet.mp hw with ⟨u, hu, rfl, _⟩
    have hwlen : (u ++ [true]).length ≤ k := by
      have := hu.length_le; simp [k] at this ⊢; omega
    split_ifs
    · push_cast
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, Nat.sub_add_cancel hwlen]
    · simp
  have hS1 : (S1.card : ℚ) / (2 : ℚ) ^ k = ΦNeg (BPoly false v) := by
    rw [BPoly, ΦNeg_enumSet]
    have hmap : ∀ aw ∈ S1, activeWord aw tw true ∈ bdSet false v := by
      intro aw haw
      have hmem := (Finset.mem_filter.mp haw).1
      have hcf := (Finset.mem_filter.mp haw).2.1
      have hlen : aw.length = k := mem_allWords.mp hmem
      have hpos : 0 < ((allWords k).filter (fun x => activeWord x tw true = activeWord aw tw true)).card :=
        Finset.card_pos.mpr ⟨aw, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
      rw [countAw_c1] at hpos
      have hc : activeWord aw tw true ≠ [] ∧ (activeWord aw tw true).dropLast <+ v ∧
          ¬(activeWord aw tw true <+ v) := by
        by_contra h; rw [ite_eq_right (fun h' => absurd h' h)] at hpos; omega
      cases hw : activeWord aw tw true using List.reverseRecOn with
      | nil => exact absurd hw hc.1
      | append_singleton u b =>
        have hb : b = false := by
          have := runAdd_final_carry (show aw.length = tw.length by simp [tw, k, hlen]) true hw
          rw [hcf] at this; cases b <;> simp at this; rfl
        subst hb
        rw [mem_bdSet]
        refine ⟨u, ?_, rfl, ?_⟩
        · simpa [hw] using hc.2.1
        · simpa [hw] using hc.2.2
    have hcard1 : S1.card = ∑ w ∈ bdSet false v,
        if oCount w < zCount w then 2 ^ (k - w.length) else 0 := by
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases mem_bdSet.mp hw with ⟨u, hu, rfl, hnot⟩
      by_cases hlt : oCount (u ++ [false]) < zCount (u ++ [false])
      · simp only [hlt, ↓reduceIte]
        have hfeq : S1.filter (fun aw => activeWord aw tw true = u ++ [false]) =
            (allWords k).filter (fun aw => activeWord aw tw true = u ++ [false]) := by
          ext aw
          simp only [S1, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hm, _, _⟩, ha⟩; exact ⟨hm, ha⟩
          · rintro ⟨hm, ha⟩
            have hlen : aw.length = tw.length := by simp [tw, k, mem_allWords.mp hm]
            refine ⟨⟨hm, ?_, ?_⟩, ha⟩
            · exact runAdd_final_carry hlen true ha
            · have hd := runAdd_weight_diff hlen true; rw [ha] at hd; omega
        rw [hfeq, countAw_c1]
        have hcond : u ++ [false] ≠ [] ∧ (u ++ [false]).dropLast <+ v ∧ ¬(u ++ [false] <+ v) :=
          ⟨by simp, by simpa using hu, hnot⟩
        split_ifs with h
        · rfl
        · exact absurd hcond h
      · simp only [hlt, ↓reduceIte]
        have hemp : S1.filter (fun aw => activeWord aw tw true = u ++ [false]) = ∅ := by
          ext aw; simp only [S1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hm, _, hwo⟩ ha
          have hlen : aw.length = tw.length := by simp [tw, k, mem_allWords.mp hm]
          have hd := runAdd_weight_diff hlen true; rw [ha] at hd; omega
        rw [hemp]; simp
    rw [hcard1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases mem_bdSet.mp hw with ⟨u, hu, rfl, _⟩
    have hwlen : (u ++ [false]).length ≤ k := by
      have := hu.length_le; simp [k] at this ⊢; omega
    split_ifs
    · push_cast
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, Nat.sub_add_cancel hwlen]
    · simp
  have hsum : ((S0.card + S1.card : ℕ) : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 := by
    rw [Nat.cast_add, add_div, hS0, hS1, ← ΦNeg_add]
    exact ΦNeg_CPoly_le_half v
  have hle_q : ((S0.card + S1.card : ℕ) : ℚ) ≤ (2 ^ (v.length + 1) : ℚ) := by
    have h1 : ((S0.card + S1.card : ℕ) : ℚ) ≤ (2 : ℚ) ^ k / 2 := by
      have hp : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      have := (div_le_iff₀ hp).mp hsum
      linarith
    have h2 : (2 : ℚ) ^ k / 2 = (2 : ℚ) ^ (v.length + 1) := by
      dsimp [k]; rw [pow_succ]; ring
    linarith
  exact_mod_cast hle_q

/-! ### Part 6: Cyclic rotation and final reduction to `tu_deng_conjecture` -/

private lemma val_two_mul_zmod {k : ℕ} (hk : 2 ≤ k) (x : ZMod (2 ^ k - 1)) :
    ((2 : ZMod (2 ^ k - 1)) * x).val = (2 * x.val) % (2 ^ k - 1) := by
  have hN : 2 < 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  rw [ZMod.val_mul, show (2 : ZMod (2 ^ k - 1)).val = 2 from by
    simpa using ZMod.val_natCast_of_lt hN]

private lemma binaryWeight_two_mul_zmod {k : ℕ} (hk : 2 ≤ k) (x : ZMod (2 ^ k - 1)) :
    binaryWeight ((2 : ZMod (2 ^ k - 1)) * x).val = binaryWeight x.val := by
  have hN : 1 < 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  have hxlt : x.val < 2 ^ k - 1 := x.val_lt
  have hval : ((2 : ZMod (2 ^ k - 1)) * x).val = (2 * x.val) % (2 ^ k - 1) :=
    val_two_mul_zmod hk x
  rw [hval]
  by_cases hlt : 2 * x.val < 2 ^ k - 1
  · rw [Nat.mod_eq_of_lt hlt, binaryWeight_step (2 * x.val)]
    simp
  · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hge : 2 ^ (k - 1) ≤ x.val := by omega
    have hmod : (2 * x.val) % (2 ^ k - 1) = 2 * (x.val - 2 ^ (k - 1)) + 1 := by
      have h1 : 2 * x.val = (2 ^ k - 1) + (2 * (x.val - 2 ^ (k - 1)) + 1) := by omega
      have h2 : 2 * (x.val - 2 ^ (k - 1)) + 1 < 2 ^ k - 1 := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    rw [hmod]
    -- Compare binaryWeight via `oCount (toWord k _)`!
    have hlt1 : 2 * (x.val - 2 ^ (k - 1)) + 1 < 2 ^ k := by omega
    have hlt2 : x.val < 2 ^ k := by omega
    rw [binaryWeight_step (2 * (x.val - 2 ^ (k - 1)) + 1)]
    have hrem : (2 * (x.val - 2 ^ (k - 1)) + 1) % 2 = 1 := by omega
    have hquot : (2 * (x.val - 2 ^ (k - 1)) + 1) / 2 = x.val - 2 ^ (k - 1) := by omega
    rw [hrem, hquot]
    -- Also `binaryWeight x.val = 1 + binaryWeight (x.val - 2^(k-1))` since `x.val = 2^(k-1) + r` with `r < 2^(k-1)`
    have hr_lt : x.val - 2 ^ (k - 1) < 2 ^ (k - 1) := by omega
    have hadd : ∀ (m r : ℕ), r < 2 ^ m → binaryWeight (2 ^ m + r) = 1 + binaryWeight r := by
      intro m
      induction m with
      | zero =>
        intro r hr; have : r = 0 := by omega
        subst this; simp [binaryWeight]
      | succ m ih =>
        intro r hr
        rw [binaryWeight_step (2 ^ (m + 1) + r), binaryWeight_step r]
        have h1 : (2 ^ (m + 1) + r) % 2 = r % 2 := by rw [pow_succ']; omega
        have h2 : (2 ^ (m + 1) + r) / 2 = 2 ^ m + r / 2 := by rw [pow_succ']; omega
        rw [h1, h2, ih (r / 2) (by rw [pow_succ'] at hr; omega)]
        omega
    have hx_eq : x.val = 2 ^ (k - 1) + (x.val - 2 ^ (k - 1)) := by omega
    conv_rhs => rw [hx_eq, hadd (k - 1) (x.val - 2 ^ (k - 1)) hr_lt]

private lemma binaryWeight_two_pow_mul_zmod {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (x : ZMod (2 ^ k - 1)) :
    binaryWeight (((2 : ZMod (2 ^ k - 1)) ^ r) * x).val = binaryWeight x.val := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, binaryWeight_two_mul_zmod hk, ih]

private lemma two_zmod_mul_inv {k : ℕ} (hk : 2 ≤ k) :
    (2 : ZMod (2 ^ k - 1)) * (2 : ZMod (2 ^ k - 1)) ^ (k - 1) = 1 := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hcast : ((2 * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) = (2 : ZMod (2 ^ k - 1)) * (2 : ZMod (2 ^ k - 1)) ^ (k - 1) := by
    push_cast; rfl
  rw [← hcast, hpow]
  have h1 : 2 ^ k = (2 ^ k - 1) + 1 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega); omega
  rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- Rotating a nonzero `t : ZMod (2 ^ k - 1)` into the form `toWord k t'.val = true :: false :: v`. -/
private lemma exists_rot_true_false {k : ℕ} (hk : 2 ≤ k) (t : ZMod (2 ^ k - 1)) (ht : t ≠ 0) :
    ∃ (r : ℕ) (v : Word), v.length = k - 2 ∧
      toWord k (((2 : ZMod (2 ^ k - 1)) ^ r) * t).val = true :: false :: v := by
  have hN : 1 < 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  -- For any `r`, multiplying by 2 cyclically shifts `toWord k` by 1 right (so bit 0 becomes old bit k-1).
  -- Equivalently, `∃ r < k` such that bit 0 is `true` and bit 1 is `false`!
  -- Look at the sequence `b i := (((2 : ZMod N) ^ i) * t).val % 2 = 1` for `i : ℕ` (periodic of period `k`).
  have hperiod : ∀ x : ZMod (2 ^ k - 1), (2 : ZMod (2 ^ k - 1)) ^ k * x = x := by
    intro x
    have h2 : (2 : ZMod (2 ^ k - 1)) ^ k = 1 := by
      rw [show (2 : ZMod (2 ^ k - 1)) ^ k = 2 * 2 ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)], two_zmod_mul_inv hk]
    rw [h2, one_mul]
  -- If bit 0 is `true` at `r` and bit 0 is `false` at `r - 1`... Wait: check relation between bit 0 of `2*x` and bit 1 of `2*x`!
  -- Specifically, for `x : ZMod N`: `(2 * x).val = 2 * x.val` (if `x.val < 2^(k-1)`) or `2 * (x.val - 2^(k-1)) + 1`!
  -- So bit 1 of `(2 * x).val` IS bit 0 of `x.val`!!
  have hbit1 : ∀ x : ZMod (2 ^ k - 1),
      (((2 : ZMod (2 ^ k - 1)) * x).val / 2) % 2 = x.val % 2 := by
    intro x
    have hxlt : x.val < 2 ^ k - 1 := x.val_lt
    have hval : ((2 : ZMod (2 ^ k - 1)) * x).val = (2 * x.val) % (2 ^ k - 1) :=
      val_two_mul_zmod hk x
    rw [hval]
    by_cases hlt : 2 * x.val < 2 ^ k - 1
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hge : 2 ^ (k - 1) ≤ x.val := by omega
      have hmod : (2 * x.val) % (2 ^ k - 1) = 2 * (x.val - 2 ^ (k - 1)) + 1 := by
        have h1 : 2 * x.val = (2 ^ k - 1) + (2 * (x.val - 2 ^ (k - 1)) + 1) := by omega
        have h2 : 2 * (x.val - 2 ^ (k - 1)) + 1 < 2 ^ k - 1 := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      rw [hmod]
      have heven : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
      omega
  -- Define `f i := ((2^i * t).val) % 2`.
  -- Claim 1: `∃ i < k, f i = 1` (since `t.val > 0`, some bit of `t.val` is 1, wait: `∑_{i=0}^{k-1} f i = binaryWeight t.val > 0`!).
  -- Claim 2: `∃ j < k, f j = 0` (since `t.val < 2^k - 1`, `binaryWeight t.val < k`!).
  let f : ℕ → ℕ := fun i => (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val % 2
  have hf_per : ∀ i, f (i + k) = f i := by
    intro i; dsimp [f]; rw [pow_add, mul_assoc, hperiod]
  have hbw_pos : 0 < binaryWeight t.val := by
    have ht0 : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).mp h)
    have hlt : t.val < 2 ^ k := lt_trans t.val_lt (by omega)
    rw [← oCount_toWord hlt]
    by_contra h0
    have ho : oCount (toWord k t.val) = 0 := by omega
    have hall0 : ∀ w : Word, oCount w = 0 → ofWord w = 0 := by
      intro w; induction w with
      | nil => intro _; rfl
      | cons b ws ih =>
        cases b
        · intro h; simp [ofWord, ih (by simpa [oCount] using h)]
        · intro h; simp [oCount] at h
    have := hall0 (toWord k t.val) ho
    rw [ofWord_toWord_of_lt hlt] at this
    exact ht0 this
  have hbw_lt : binaryWeight t.val < k := by
    have hlt : t.val < 2 ^ k := lt_trans t.val_lt (by omega)
    have hne : t.val ≠ 2 ^ k - 1 := ne_of_lt t.val_lt
    rw [← oCount_toWord hlt]
    by_contra hge
    have hsum := zCount_add_oCount (toWord k t.val)
    rw [toWord_length] at hsum
    have hz0 : zCount (toWord k t.val) = 0 := by omega
    have hall1 : ∀ w : Word, zCount w = 0 → ofWord w = 2 ^ w.length - 1 := by
      intro w; induction w with
      | nil => intro _; simp [ofWord]
      | cons b ws ih =>
        cases b
        · intro h; simp [zCount] at h
        · intro h
          have h1 := ih (by simpa [zCount] using h)
          have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by omega)
          simp only [ofWord, ↓reduceIte, List.length_cons, pow_succ]; omega
    have := hall1 (toWord k t.val) hz0
    rw [ofWord_toWord_of_lt hlt, toWord_length] at this
    exact hne this
  -- Relate `f i` to bits of `t.val`? Even simpler:
  -- For any `x`, `x.val = 0` if `f i = 0` for all `i < k`? YES: by induction, if `f i = 0` for all `i`,
  -- then `2^r * x` is always even! Wait: `(2*x).val = 2*x.val` when `(2*x).val` is even (since the wraparound case is `2*(...) + 1` which is ODD!!)!
  -- OMG!! THAT'S SO EASY!!
  -- Look: `(2 * x).val % 2 = 0 ↔ 2 * x.val < 2 ^ k - 1`!!
  have heven_iff : ∀ x : ZMod (2 ^ k - 1),
      ((2 : ZMod (2 ^ k - 1)) * x).val % 2 = 0 ↔ 2 * x.val < 2 ^ k - 1 := by
    intro x
    have hxlt : x.val < 2 ^ k - 1 := x.val_lt
    have hval : ((2 : ZMod (2 ^ k - 1)) * x).val = (2 * x.val) % (2 ^ k - 1) :=
      val_two_mul_zmod hk x
    rw [hval]
    by_cases hlt : 2 * x.val < 2 ^ k - 1
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hge : 2 ^ (k - 1) ≤ x.val := by omega
      have hmod : (2 * x.val) % (2 ^ k - 1) = 2 * (x.val - 2 ^ (k - 1)) + 1 := by
        have h1 : 2 * x.val = (2 ^ k - 1) + (2 * (x.val - 2 ^ (k - 1)) + 1) := by omega
        have h2 : 2 * (x.val - 2 ^ (k - 1)) + 1 < 2 ^ k - 1 := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      rw [hmod]; omega
  -- If `f i = 0` for all `i`: then `((2^i)*t).val = 2^i * t.val < 2^k - 1` for all `i`, impossible for `i = k` since `t.val ≥ 1`!
  have hex1 : ∃ i, f i = 1 := by
    by_contra hall
    have hall0 : ∀ i, f i = 0 := by
      intro i
      rcases Nat.mod_two_eq_zero_or_one (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val with h0 | h1
      · exact h0
      · exact absurd ⟨i, h1⟩ hall
    have hgrow : ∀ i, (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val = 2 ^ i * t.val := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hev : ((2 : ZMod (2 ^ k - 1)) * (((2 : ZMod (2 ^ k - 1)) ^ i) * t)).val % 2 = 0 := by
          simpa [pow_succ', mul_assoc, f] using hall0 (i + 1)
        have hlt := (heven_iff _).mp hev
        rw [pow_succ', mul_assoc, val_two_mul_zmod hk,
          Nat.mod_eq_of_lt hlt, ih, pow_succ']
        ring
    have hk_eq := hgrow k
    rw [hperiod] at hk_eq
    have htpos : 1 ≤ t.val := Nat.pos_of_ne_zero (fun h => ht ((ZMod.val_eq_zero t).mp h))
    have : 2 ^ k * t.val ≥ 2 ^ k := by nlinarith
    have := t.val_lt
    omega
  -- If `f i = 1` for all `i`: then `2 * ((2^i)*t).val ≥ 2^k - 1` for all `i`, so `((2^(i+1))*t).val = 2 * ((2^i)*t).val - (2^k - 1)`,
  -- meaning `(2^k - 1) - ((2^i)*t).val = 2^i * ((2^k - 1) - t.val)`, impossible at `i = k` since `t.val < 2^k - 1`!
  have hex0 : ∃ j, f j = 0 := by
    by_contra hall
    have hall1 : ∀ i, f i = 1 := by
      intro i
      rcases Nat.mod_two_eq_zero_or_one (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val with h0 | h1
      · exact absurd ⟨i, h0⟩ hall
      · exact h1
    have hgrow : ∀ i, (2 ^ k - 1) - (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val =
        2 ^ i * ((2 ^ k - 1) - t.val) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hodd : ((2 : ZMod (2 ^ k - 1)) * (((2 : ZMod (2 ^ k - 1)) ^ i) * t)).val % 2 = 1 := by
          simpa [pow_succ', mul_assoc, f] using hall1 (i + 1)
        have hnotlt : ¬ 2 * (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val < 2 ^ k - 1 := by
          intro h; have := (heven_iff _).mpr h; omega
        have hxlt := (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val_lt
        have hval : ((2 : ZMod (2 ^ k - 1)) * (((2 : ZMod (2 ^ k - 1)) ^ i) * t)).val =
            2 * (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val - (2 ^ k - 1) := by
          rw [val_two_mul_zmod hk]
          have h1 : 2 * (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val =
              (2 ^ k - 1) + (2 * (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val - (2 ^ k - 1)) := by omega
          have h2 : 2 * (((2 : ZMod (2 ^ k - 1)) ^ i) * t).val - (2 ^ k - 1) < 2 ^ k - 1 := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        rw [pow_succ', mul_assoc, hval, pow_succ',
          show 2 * 2 ^ i * (2 ^ k - 1 - t.val) = 2 * (2 ^ i * (2 ^ k - 1 - t.val)) by ring, ← ih]
        omega
    have hk_eq := hgrow k
    rw [hperiod] at hk_eq
    have hdiff : 1 ≤ (2 ^ k - 1) - t.val := by have := t.val_lt; omega
    have : 2 ^ k * ((2 ^ k - 1) - t.val) ≥ 2 ^ k := by nlinarith
    omega
  -- Since `∃ j, f j = 0` and `∃ i, f i = 1` and `f` is periodic of period `k`,
  -- there exists `r` with `f r = 0` and `f (r + 1) = 1`!
  -- Wait: at `x = 2^(r+1) * t = 2 * (2^r * t)`:
  --   bit 0 of `x` is `f (r + 1) = 1` (`true`)!
  --   bit 1 of `x` is bit 0 of `2^r * t` (by `hbit1`!) = `f r = 0` (`false`)!!
  obtain ⟨j, hj⟩ := hex0
  obtain ⟨i, hi⟩ := hex1
  have hex_trans' : ∃ r, f r = 0 ∧ f (r + 1) = 1 := by
    have hper_mul : ∀ m a, f (a + m * k) = f a := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [Nat.succ_mul, ← add_assoc, hf_per, ih]
    have hex_d : ∃ d, f (j + d) = 1 := by
      refine ⟨i + (j + 1) * k - j, ?_⟩
      have heq : j + (i + (j + 1) * k - j) = i + (j + 1) * k := by
        have : j ≤ (j + 1) * k := by nlinarith
        omega
      rw [heq, hper_mul, hi]
    let d := Nat.find hex_d
    have hd1 : f (j + d) = 1 := Nat.find_spec hex_d
    have hd0 : d ≠ 0 := by intro h; rw [h, add_zero, hj] at hd1; omega
    have hprev : f (j + (d - 1)) = 0 := by
      have hlt : d - 1 < d := by omega
      have hne1 : f (j + (d - 1)) ≠ 1 := Nat.find_min hex_d hlt
      rcases Nat.mod_two_eq_zero_or_one (((2 : ZMod (2 ^ k - 1)) ^ (j + (d - 1))) * t).val with h0 | h1
      · exact h0
      · exact absurd h1 hne1
    refine ⟨j + (d - 1), hprev, ?_⟩
    have : j + (d - 1) + 1 = j + d := by omega
    rwa [this]
  obtain ⟨r, hr0, hr1⟩ := hex_trans'
  let t' := (2 : ZMod (2 ^ k - 1)) ^ (r + 1) * t
  have hb0 : t'.val % 2 = 1 := hr1
  have hb1 : (t'.val / 2) % 2 = 0 := by
    dsimp [t']
    rw [pow_succ', mul_assoc, hbit1]
    exact hr0
  refine ⟨r + 1, toWord (k - 2) (t'.val / 2 / 2), toWord_length _ _, ?_⟩
  have hk2 : k = (k - 2) + 2 := by omega
  have htw : toWord k t'.val = toWord ((k - 2) + 2) t'.val := by rw [← hk2]
  rw [htw]; simp [toWord, hb0, hb1]

end WordsAndPoly

/--
**The Tu-Deng conjecture.** For $k \ge 2$ and a nonzero residue $t$ modulo $2^k - 1$, there
are at most $2^{k-1}$ pairs of residues $(a, b)$ with $a + b = t$ whose binary weights
(of their representatives in $0, \dots, 2^k - 2$) sum to at most $k - 1$.

Proved in [LLX26] and independently in [Cu26]; see also the Lean development [Lean26].
-/
theorem tu_deng_conjecture (k : ℕ) (hk : 2 ≤ k) (t : ZMod (2 ^ k - 1)) (ht : t ≠ 0) :
    {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) |
        p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1}.ncard
      ≤ 2 ^ (k - 1) := by
  have hN : 1 < 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  obtain ⟨r, v, hvlen, hrot⟩ := exists_rot_true_false hk t ht
  let t' : ZMod (2 ^ k - 1) := (2 : ZMod (2 ^ k - 1)) ^ r * t
  let Pset := {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) |
    p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1}
  let Pset' := {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) |
    p.1 + p.2 = t' ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1}
  -- Step 1: Rotation preserves `ncard`
  have hcard_eq : Pset.ncard = Pset'.ncard := by
    let rot : ZMod (2 ^ k - 1) → ZMod (2 ^ k - 1) := fun x => (2 : ZMod (2 ^ k - 1)) ^ r * x
    have hrot_inj : Function.Injective rot := by
      intro x y hxy
      have hmul : (2 : ZMod (2 ^ k - 1)) ^ (r * (k - 1)) * (rot x) =
          (2 : ZMod (2 ^ k - 1)) ^ (r * (k - 1)) * (rot y) := congrArg _ hxy
      have hinv : (2 : ZMod (2 ^ k - 1)) ^ (r * (k - 1)) * (2 : ZMod (2 ^ k - 1)) ^ r = 1 := by
        rw [← pow_add, show r * (k - 1) + r = r * k by
          calc r * (k - 1) + r = r * (k - 1 + 1) := by ring
            _ = r * k := by rw [Nat.sub_add_cancel (by omega)]]
        rw [mul_comm r k, pow_mul]
        have h2k : (2 : ZMod (2 ^ k - 1)) ^ k = 1 := by
          rw [show (2 : ZMod (2 ^ k - 1)) ^ k = 2 * 2 ^ (k - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)], two_zmod_mul_inv hk]
        rw [h2k, one_pow]
      dsimp [rot] at hmul
      rw [← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at hmul
      exact hmul
    have himg : (fun p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) => (rot p.1, rot p.2)) '' Pset = Pset' := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, Pset, Pset', Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hxy, hw⟩, rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · dsimp [rot, t']; rw [← mul_add, hxy]
        · rwa [binaryWeight_two_pow_mul_zmod hk, binaryWeight_two_pow_mul_zmod hk]
      · rintro ⟨hab, hw⟩
        have hsurj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrot_inj
        obtain ⟨x, rfl⟩ := hsurj a
        obtain ⟨y, rfl⟩ := hsurj b
        refine ⟨(x, y), ⟨?_, ?_⟩, rfl, rfl⟩
        · apply hrot_inj; dsimp [rot]; rw [mul_add]; exact hab
        · rwa [binaryWeight_two_pow_mul_zmod hk, binaryWeight_two_pow_mul_zmod hk] at hw
    rw [← himg, Set.ncard_image_of_injective _ (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hrot_inj h.1) (hrot_inj h.2))]
  rw [hcard_eq]
  -- Step 2: Inject `Pset'.toFinset` into `S0 ⊕ S1`
  have hkv : k = v.length + 2 := by omega
  let tw := true :: false :: v
  let S0 := (allWords (v.length + 2)).filter (fun aw =>
    (runAdd aw tw false).2 = false ∧ oCount (runAdd aw tw false).1 < oCount aw)
  let S1 := (allWords (v.length + 2)).filter (fun aw =>
    (runAdd aw tw true).2 = true ∧ oCount (runAdd aw tw true).1 < oCount aw)
  have htw_val : ofWord tw = t'.val := by
    have hlt : t'.val < 2 ^ k := lt_trans t'.val_lt (by omega)
    have : tw = toWord k t'.val := hrot.symm
    rw [this, ofWord_toWord_of_lt hlt]
  have hPfin : Pset'.Finite := Set.toFinite Pset'
  rw [Set.ncard_eq_toFinset_card _ hPfin]
  have hcard_le : hPfin.toFinset.card ≤ (S0.image Sum.inl ∪ S1.image Sum.inr).card := by
    let φ : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) → Sum Word Word := fun p =>
      let A := (2 ^ k - 1) - p.1.val
      let aw := toWord k A
      if A + t'.val = p.2.val then Sum.inl aw else Sum.inr aw
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
      rcases hp with ⟨hadd, hw⟩
      let A := (2 ^ k - 1) - p.1.val
      let B := p.2.val
      let aw := toWord k A
      have hAlt : A < 2 ^ k := by omega
      have hBlt : B < 2 ^ k := lt_trans p.2.val_lt (by omega)
      have hA_ge1 : 1 ≤ A := by have := p.1.val_lt; omega
      have ht'_ge1 : 1 ≤ t'.val := by
        have ht'ne : t' ≠ 0 := by
          intro h0
          have h2k : (2 : ZMod (2 ^ k - 1)) ^ k = 1 := by
            rw [show (2 : ZMod (2 ^ k - 1)) ^ k = 2 * 2 ^ (k - 1) by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)], two_zmod_mul_inv hk]
          have hinv : (2 : ZMod (2 ^ k - 1)) ^ (r * (k - 1)) * (2 : ZMod (2 ^ k - 1)) ^ r = 1 := by
            rw [← pow_add, show r * (k - 1) + r = r * k by
              calc r * (k - 1) + r = r * (k - 1 + 1) := by ring
                _ = r * k := by rw [Nat.sub_add_cancel (by omega)], mul_comm r k, pow_mul, h2k, one_pow]
          have : t = 0 := by
            calc t = 1 * t := (one_mul t).symm
              _ = (2 ^ (r * (k - 1)) * 2 ^ r) * t := by rw [hinv]
              _ = 2 ^ (r * (k - 1)) * t' := by rw [mul_assoc]
              _ = 0 := by rw [h0, mul_zero]
          exact ht this
        exact Nat.pos_of_ne_zero (fun h => ht'ne ((ZMod.val_eq_zero t').mp h))
      -- From `p.1 + p.2 = t'` in `ZMod (2^k - 1)`, `A + t'.val` equals either `B` or `B + (2^k - 1)`!
      have hmod : (p.1.val + B) % (2 ^ k - 1) = t'.val := by
        have := congrArg ZMod.val hadd
        rwa [ZMod.val_add] at this
      have hcases : A + t'.val = B ∨ A + t'.val = B + (2 ^ k - 1) := by
        have h1 : p.1.val < 2 ^ k - 1 := p.1.val_lt
        have h2 : B < 2 ^ k - 1 := p.2.val_lt
        have h3 : t'.val < 2 ^ k - 1 := t'.val_lt
        by_cases hsum : p.1.val + B < 2 ^ k - 1
        · rw [Nat.mod_eq_of_lt hsum] at hmod; right; omega
        · have hsub : p.1.val + B - (2 ^ k - 1) < 2 ^ k - 1 := by omega
          have heq : p.1.val + B = (2 ^ k - 1) + (p.1.val + B - (2 ^ k - 1)) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hsub] at hmod
          left; omega
      have haw_len : aw.length = tw.length := by simp [aw, tw, toWord_length, hkv]
      have haw_mem : aw ∈ allWords (v.length + 2) := mem_allWords.mpr (by simp [aw, toWord_length, hkv])
      have hoA : oCount aw = k - binaryWeight p.1.val := oCount_toWord_comp (lt_trans p.1.val_lt (by omega))
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, φ]
      rcases hcases with hcase0 | hcase1
      · left
        refine ⟨aw, ?_, by simp [A, B, aw] at hcase0 ⊢; simp [hcase0]⟩
        simp only [S0, Finset.mem_filter]
        have hnum := runAdd_ofWord haw_len false
        rw [ofWord_toWord_of_lt hAlt, htw_val, toWord_length] at hnum
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hnum
        have hblen := runAdd_length haw_len false
        have hblt : ofWord (runAdd aw tw false).1 < 2 ^ k := by
          have := ofWord_lt (runAdd aw tw false).1; rwa [hblen, toWord_length] at this
        have hcf0 : (runAdd aw tw false).2 = false := by
          cases hc : (runAdd aw tw false).2
          · rfl
          · rw [hc] at hnum; simp at hnum; omega
        have hbout : ofWord (runAdd aw tw false).1 = B := by
          rw [hcf0] at hnum; simp at hnum; omega
        have hbw : (runAdd aw tw false).1 = toWord k B := by
          rw [← hbout, show k = (runAdd aw tw false).1.length by rw [hblen, toWord_length], toWord_ofWord]
        refine ⟨haw_mem, hcf0, ?_⟩
        rw [hbw, oCount_toWord hBlt, hoA]
        dsimp only [B]; omega
      · right
        have hne0 : A + t'.val ≠ B := by omega
        refine ⟨aw, ?_, by simp [A, B, aw] at hne0 ⊢; simp [hne0]⟩
        simp only [S1, Finset.mem_filter]
        have hnum := runAdd_ofWord haw_len true
        rw [ofWord_toWord_of_lt hAlt, htw_val, toWord_length] at hnum
        simp only [↓reduceIte] at hnum
        have hblen := runAdd_length haw_len true
        have hblt : ofWord (runAdd aw tw true).1 < 2 ^ k := by
          have := ofWord_lt (runAdd aw tw true).1; rwa [hblen, toWord_length] at this
        have hcf1 : (runAdd aw tw true).2 = true := by
          cases hc : (runAdd aw tw true).2
          · rw [hc] at hnum; simp at hnum; omega
          · rfl
        have hbout : ofWord (runAdd aw tw true).1 = B := by
          rw [hcf1] at hnum; simp at hnum; omega
        have hbw : (runAdd aw tw true).1 = toWord k B := by
          rw [← hbout, show k = (runAdd aw tw true).1.length by rw [hblen, toWord_length], toWord_ofWord]
        refine ⟨haw_mem, hcf1, ?_⟩
        rw [hbw, oCount_toWord hBlt, hoA]
        dsimp only [B]; omega
    · intro p hp q hq heq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hp hq
      have haw_eq : toWord k ((2 ^ k - 1) - p.1.val) = toWord k ((2 ^ k - 1) - q.1.val) := by
        dsimp [φ] at heq
        by_cases h1 : 2 ^ k - 1 - p.1.val + t'.val = p.2.val <;>
        by_cases h2 : 2 ^ k - 1 - q.1.val + t'.val = q.2.val
        · simp [h1, h2] at heq; exact heq
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq; exact heq
      have hA_eq : (2 ^ k - 1) - p.1.val = (2 ^ k - 1) - q.1.val := by
        have h1 := congrArg ofWord haw_eq
        rwa [ofWord_toWord_of_lt (by omega), ofWord_toWord_of_lt (by omega)] at h1
      have hp1v : p.1.val = q.1.val := by have := p.1.val_lt; have := q.1.val_lt; omega
      have hp1 : p.1 = q.1 := ZMod.val_injective _ hp1v
      have hp2 : p.2 = q.2 := by
        have h1 := hp.1; have h2 := hq.1
        rw [hp1] at h1
        exact add_left_cancel (h1.trans h2.symm)
      exact Prod.ext hp1 hp2
  have hunion_le : (S0.image Sum.inl ∪ S1.image Sum.inr).card ≤ S0.card + S1.card := by
    calc (S0.image Sum.inl ∪ S1.image Sum.inr).card
        ≤ (S0.image Sum.inl).card + (S1.image Sum.inr).card := Finset.card_union_le _ _
      _ ≤ S0.card + S1.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hcyc : S0.card + S1.card ≤ 2 ^ (v.length + 1) := cyclic_count_le v
  have hexp : v.length + 1 = k - 1 := by omega
  rw [hexp] at hcyc
  omega

end TuDengConjecture

#print axioms TuDengConjecture.tu_deng_conjecture
