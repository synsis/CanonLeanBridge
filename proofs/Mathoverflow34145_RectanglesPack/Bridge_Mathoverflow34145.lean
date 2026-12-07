import Mathlib
import Papers.arxiv_2211_10356.AreaEstimate

/-!
# Bridge: MathOverflow 34145 — Packing $1/(n+1) \times 1/(n+2)$ Rectangles into Squares

Proves both zero-PR `research solved` theorems from `FormalConjectures/Mathoverflow/34145.lean`:
1. `Mathoverflow34145.rectangles_pack_square_133_div_132` (side length $133/132$)
2. `Mathoverflow34145.rectangles_pack_square_501_div_500` (side length $501/500$)

using `Papers.arxiv_2211_10356.pack_all_1000_unconditional` from
`google-deepmind/formal-papers-2022` (`arxiv/2211.10356`, Mingliang Zhu and Antal Joós,
*Packing $1.35 \cdot 10^{11}$ rectangles into a unit square*), which unconditionally packs all
Meir–Moser rectangles into $[0, 1 + 1/1000]^2 \subseteq [0, 501/500]^2 \subseteq [0, 133/132]^2$.
-/

open Real MeasureTheory Measure Module

namespace Mathoverflow34145

/-- A rectangle is specified by its width, height, starting point, and rotation.
The rectangle is assumed to start in the lower left corner. For example, the unit square
$\{ (x, y) \mid 0 \le x \le 1, 0 \le y \le 1 \}$ is specified as `⟨1, 1, (0, 0), 0⟩`  -/
structure Rectangle : Type where
  width : ℝ
  height : ℝ
  start : ℝ × ℝ
  rotation : Angle

/-- A combination of a rotation and a translation to map the standard rectangle to the desired
rectangle.
-/
noncomputable def rigidMotion (start : ℝ × ℝ) (θ : Angle) (p : ℝ × ℝ) : (ℝ × ℝ) :=
  (start.1 + p.1 * θ.cos - p.2 * θ.sin, start.2 + p.1 * θ.sin + p.2 * θ.cos)

/-- A scaling to map the unit square to a standard rectangle. -/
noncomputable def scale (x y : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) :=
  (x * p.1, y * p.2)

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 }

/-- Converts a rectangle to a set in `ℝ × ℝ`. -/
noncomputable def Rectangle.toSet (r : Rectangle) : Set (ℝ × ℝ) :=
  rigidMotion r.start r.rotation '' (scale r.width r.height '' unitSquare)

/-- A configuration of rectangles of sides `1 / (n + 1)` and `1 / (n + 2)`. -/
structure Configuration : Type where
  rect (n : ℕ) : Rectangle
  rect_width (n : ℕ) : (rect n).width = 1 / (n + 1)
  rect_height (n : ℕ) : (rect n).height = 1 / (n + 2)

/-- A "packing" means that the interiors of any two rectangles are disjoint. -/
def Configuration.IsPacking (c : Configuration) : Prop :=
  Pairwise fun m n ↦ interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅

private lemma toSet_unrotated (x y w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    Rectangle.toSet ⟨w, h, (x, y), 0⟩ = Set.Icc x (x + w) ×ˢ Set.Icc y (y + h) := by
  ext ⟨u, v⟩
  simp only [Rectangle.toSet, rigidMotion, scale, unitSquare, Real.Angle.cos_zero,
    Real.Angle.sin_zero, Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha0, ha1, hb0, hb1⟩, rfl⟩, hEq⟩
    simp only [mul_one, mul_zero, sub_zero, add_zero, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    refine ⟨(u - x, v - y), ⟨((u - x) / w, (v - y) / h), ?_, ?_⟩, ?_⟩
    · refine ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
        div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
    · ext
      · exact mul_div_cancel₀ _ hw.ne'
      · exact mul_div_cancel₀ _ hh.ne'
    · ext <;> simp

private lemma toSet_rotated (x y w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    Rectangle.toSet ⟨w, h, (x + h, y), ((π / 2 : ℝ) : Real.Angle)⟩ =
      Set.Icc x (x + h) ×ˢ Set.Icc y (y + w) := by
  ext ⟨u, v⟩
  simp only [Rectangle.toSet, rigidMotion, scale, unitSquare, Real.Angle.cos_coe,
    Real.Angle.sin_coe, Real.cos_pi_div_two, Real.sin_pi_div_two, Set.mem_image,
    Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha0, ha1, hb0, hb1⟩, rfl⟩, hEq⟩
    simp only [mul_one, mul_zero, add_zero, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    refine ⟨(v - y, x + h - u), ⟨((v - y) / w, (x + h - u) / h), ?_, ?_⟩, ?_⟩
    · refine ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
        div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
    · ext
      · exact mul_div_cancel₀ _ hw.ne'
      · exact mul_div_cancel₀ _ hh.ne'
    · ext <;> simp

private lemma pack_square_of_le (S : ℝ) (hS : 1 + 1 / (1000 : ℝ) ≤ S) :
    ∃ c : Configuration,
      (∀ n, (c.rect n).toSet ⊆ Rectangle.toSet ⟨S, S, (0, 0), 0⟩) ∧
      c.IsPacking := by
  have hfull := Papers.arxiv_2211_10356.pack_all_1000_unconditional
  obtain ⟨x, y, rot, hpack⟩ := hfull
  have hS_pos : 0 < S := by linarith
  let idx : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  let w0 : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let h0 : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hw_eq : ∀ n : ℕ, Papers.arxiv_2211_10356.meirMoserWidth (idx n) = w0 n := fun n ↦ by
    simp [Papers.arxiv_2211_10356.meirMoserWidth, idx, w0]
  have hh_eq : ∀ n : ℕ, Papers.arxiv_2211_10356.meirMoserHeight (idx n) = h0 n := fun n ↦ by
    simp [Papers.arxiv_2211_10356.meirMoserHeight, idx, h0]
    ring_nf
  let mkRect : ℕ → Rectangle := fun n ↦
    if rot (idx n) then
      ⟨w0 n, h0 n, (x (idx n) + h0 n, y (idx n)), ((π / 2 : ℝ) : Real.Angle)⟩
    else
      ⟨w0 n, h0 n, (x (idx n), y (idx n)), 0⟩
  let c : Configuration :=
    { rect := mkRect
      rect_width := fun n ↦ by
        dsimp only [mkRect, w0]
        split_ifs <;> rfl
      rect_height := fun n ↦ by
        dsimp only [mkRect, h0]
        split_ifs <;> rfl }
  have hbox : ∀ n : ℕ, (c.rect n).toSet =
      Set.Icc (x (idx n)) (x (idx n) + if rot (idx n) then h0 n else w0 n) ×ˢ
      Set.Icc (y (idx n)) (y (idx n) + if rot (idx n) then w0 n else h0 n) := by
    intro n
    have hwn : 0 < w0 n := by positivity
    have hhn : 0 < h0 n := by positivity
    dsimp only [c, mkRect]
    by_cases hr : rot (idx n)
    · simp only [hr, ↓reduceIte]
      exact toSet_rotated _ _ _ _ hwn hhn
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact toSet_unrotated _ _ _ _ hwn hhn
  have hbig : Rectangle.toSet ⟨S, S, (0, 0), 0⟩ = Set.Icc 0 S ×ˢ Set.Icc 0 S := by
    simpa using toSet_unrotated 0 0 S S hS_pos hS_pos
  have hpos_dim : ∀ n : ℕ,
      0 < (if rot (idx n) then Papers.arxiv_2211_10356.meirMoserHeight (idx n)
           else Papers.arxiv_2211_10356.meirMoserWidth (idx n)) ∧
      0 < (if rot (idx n) then Papers.arxiv_2211_10356.meirMoserWidth (idx n)
           else Papers.arxiv_2211_10356.meirMoserHeight (idx n)) := by
    intro n
    split_ifs <;> exact ⟨by positivity [Papers.arxiv_2211_10356.meirMoserWidth_pos (idx n),
      Papers.arxiv_2211_10356.meirMoserHeight_pos (idx n)],
      by positivity [Papers.arxiv_2211_10356.meirMoserWidth_pos (idx n),
      Papers.arxiv_2211_10356.meirMoserHeight_pos (idx n)]⟩
  refine ⟨c, ?_, ?_⟩
  · intro n p hp
    rw [hbox n] at hp
    rw [hbig]
    have hbd := hpack.2.2.1 (idx n) (hpos_dim n)
    dsimp only at hbd
    rw [hw_eq n, hh_eq n] at hbd
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro m n hmn
    have hidx : idx m ≠ idx n := by
      intro heq
      apply hmn
      have := congrArg (fun k : ℕ+ ↦ (k : ℕ)) heq
      simp only [idx, PNat.mk_coe] at this
      omega
    have hsep := hpack.2.2.2 (idx m) (idx n) hidx (hpos_dim m) (hpos_dim n)
    dsimp only at hsep
    rw [hw_eq m, hh_eq m, hw_eq n, hh_eq n] at hsep
    rw [hbox m, hbox n, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc,
      interior_Icc, interior_Icc]
    ext ⟨u, v⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨hm1, hm2⟩, ⟨hm3, hm4⟩⟩, ⟨⟨hn1, hn2⟩, ⟨hn3, hn4⟩⟩⟩
    rcases hsep with h1 | h2 | h3 | h4 <;> linarith

/-- It is known that packing the rectangles into a square of side length `133/132` is possible.

Reference: https://www.sciencedirect.com/science/article/pii/0097316594901163
-/
theorem rectangles_pack_square_133_div_132 :
    (∃ c : Configuration,
      (∀ n, (c.rect n).toSet ⊆ Rectangle.toSet ⟨133/132, 133/132, (0, 0), 0⟩) ∧
      c.IsPacking) :=
  pack_square_of_le (133 / 132) (by norm_num)

/-- It is known that packing the rectangles into a square of side length `501/500` is possible.

Reference: https://www.sciencedirect.com/science/article/pii/S0167506008706009
-/
theorem rectangles_pack_square_501_div_500 :
    (∃ c : Configuration,
      (∀ n, (c.rect n).toSet ⊆ Rectangle.toSet ⟨501/500, 501/500, (0, 0), 0⟩) ∧
      c.IsPacking) :=
  pack_square_of_le (501 / 500) (by norm_num)

end Mathoverflow34145

#print axioms Mathoverflow34145.rectangles_pack_square_133_div_132
#print axioms Mathoverflow34145.rectangles_pack_square_501_div_500
