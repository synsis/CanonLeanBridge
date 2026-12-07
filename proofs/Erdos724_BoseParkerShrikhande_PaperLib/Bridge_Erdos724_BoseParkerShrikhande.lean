import PaperLib.Combinatorics.LatinSquare.MolsExistence

/-!
# Bridge for `FormalConjectures/ErdosProblems/724.lean` (`bose_parker_shrikhande`)

Closes `Erdos724.erdos_724.variants.bose_parker_shrikhande` (**Bose–Shrikhande–Parker 1960**,
*Canadian J. Math.* 12, 189–203):
$$\forall n \ge 7,\quad 2 \le \operatorname{maxMOLS}(n)$$
via `LatinSquare.exists_orthogonal_latinSquare_of_ne_two_ne_six` from
`PaperLib.Combinatorics.LatinSquare.MolsExistence`.
-/

open Finset

namespace BridgeErdos724

/-! ### Verbatim definitions from `FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean` and `ErdosProblems/724.lean` -/

structure FCLatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  row_injective : ∀ i, Function.Injective (mat i)
  col_injective : ∀ j, Function.Injective (mat.transpose j)

set_option backward.isDefEq.respectTransparency false in
instance {n : ℕ} : Fintype (FCLatinSquare n) :=
  Fintype.ofEquiv
    {mat : Matrix (Fin n) (Fin n) (Fin n) //
      (∀ i, Function.Injective (mat i)) ∧ (∀ j, Function.Injective (mat.transpose j))}
    { toFun     := fun ⟨mat, h⟩ => ⟨mat, h.1, h.2⟩
      invFun    := fun L => ⟨L.mat, L.row_injective, L.col_injective⟩
      left_inv  := fun _ => rfl
      right_inv := fun _ => rfl }

namespace Erdos724

def IsOrthogonal {n : ℕ} (L M : FCLatinSquare n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L.mat p.1 p.2, M.mat p.1 p.2)

noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (FCLatinSquare n), #S = k ∧
    (S : Set (FCLatinSquare n)).Pairwise IsOrthogonal}

private def toFC {n : ℕ} (L : LatinSquare (Fin n)) : FCLatinSquare n where
  mat := L.toFun
  row_injective := fun i => (L.row_bijective i).injective
  col_injective := fun j => (L.col_bijective j).injective

/-- Bose, Parker, and Shrikhande (1960): for all $n \ge 7$, there exist at least two
mutually orthogonal Latin squares of order $n$. -/
theorem erdos_724.variants.bose_parker_shrikhande :
    ∀ n : ℕ, 7 ≤ n → 2 ≤ maxMOLS n := by
  classical
  intro n hn
  obtain ⟨L, hL⟩ := LatinSquare.exists_orthogonal_latinSquare_of_ne_two_ne_six
    (n := n) (by omega) (by omega)
  have h01_orth : (L 0).Orthogonal (L 1) := hL (by decide : (0 : Fin 2) ≠ 1)
  let A : FCLatinSquare n := toFC (L 0)
  let B : FCLatinSquare n := toFC (L 1)
  have hAB : IsOrthogonal A B := h01_orth.injective
  have hBA : IsOrthogonal B A := fun p q hpq => hAB (congrArg Prod.swap hpq)
  have hne : A ≠ B := by
    intro heq
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    obtain ⟨j, hj⟩ := (L 0).row_bijective i1 |>.surjective (L 0 |>.toFun i0 i0)
    have hmat : B.mat = A.mat := congrArg FCLatinSquare.mat heq.symm
    have hpair : (A.mat i1 j, B.mat i1 j) = (A.mat i0 i0, B.mat i0 i0) := by
      rw [hmat]
      exact Prod.ext hj hj
    have hcell := @hAB (i1, j) (i0, i0) hpair
    have hi : i1 = i0 := congrArg Prod.fst hcell
    have : (1 : ℕ) = 0 := congrArg Fin.val hi
    omega
  refine le_csSup ⟨Fintype.card (FCLatinSquare n), ?_⟩
    ⟨{A, B}, Finset.card_pair hne, ?_⟩
  · rintro k ⟨S, rfl, -⟩
    exact Finset.card_le_univ S
  · rw [Finset.coe_pair, Set.pairwise_pair]
    exact fun _ => ⟨hAB, hBA⟩

end Erdos724

end BridgeErdos724

#print axioms BridgeErdos724.Erdos724.erdos_724.variants.bose_parker_shrikhande
