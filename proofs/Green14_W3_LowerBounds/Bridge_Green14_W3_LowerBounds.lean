import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Mathlib Bridge for `FormalConjectures/GreensOpenProblems/14.lean` (`W_3_21_lower`–`W_3_39_lower`)

Closes all 18 unlinked zero-PR `@[category research solved]` off-diagonal van der Waerden lower
bounds from Ahmed–Kullmann–Snevily [AKS14, Tables 2 & 3, Appendix A]:
`W_3_21_lower`, `W_3_22_lower`, `W_3_23_lower`, `W_3_24_lower`, `W_3_25_lower`,
`W_3_26_lower`, `W_3_27_lower`, `W_3_28_lower`, `W_3_29_lower`, `W_3_30_lower`,
`W_3_31_lower`, `W_3_32_lower`, `W_3_34_lower`, `W_3_35_lower`, `W_3_36_lower`,
`W_3_37_lower`, `W_3_38_lower`, and `W_3_39_lower`.

## Proof Architecture
1. **Van der Waerden's theorem** (`vdw`, `mixedMonoAPGuaranteeSet_nonempty`): self-contained
   Graham–Rothschild / Lukomskaya color-focused fan induction proving that `mixedMonoAPGuaranteeSet 3 r`
   is nonempty for every `r ≥ 1`.
2. **Bitmask AP-free verifier & soundness** (`checkCert`, `W_lower_of_cert`): encodes a 2-coloring
   of `{1, ..., L}` as a single natural number bitmask `B`, verifies no red 3-AP via
   `R &&& (R >>> d) &&& (R >>> (2 * d)) = 0` for `1 ≤ d ≤ (L - 1) / 2` and no blue `r`-AP via
   `apMask B d (r - 1) B = 0` for `1 ≤ d ≤ (L - 1) / (r - 1)`, purely inside the Lean kernel (`rfl`,
   pure kernel reduction).
-/

open Set

/-! ### Verbatim definitions from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` -/

def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace Green14

/-! ### Verbatim definitions from `FormalConjectures/GreensOpenProblems/14.lean` -/

def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

/-! ### Van der Waerden's theorem (pure Mathlib) -/

section VanDerWaerden

private def HasMonoAP {c N : ℕ} (f : Fin N → Fin c) (l : ℕ) : Prop :=
  ∃ (a d : ℕ) (hd : 0 < d) (hdN : d ≤ N) (hbound : ∀ i < l, a + i * d < N),
    ∀ (i : ℕ) (hi : i < l), f ⟨a + i * d, hbound i hi⟩ = f ⟨a, by
      have := hbound 0 (by omega); simpa using this⟩

private def HasFan {c N : ℕ} (f : Fin N → Fin c) (l k : ℕ) : Prop :=
  ∃ (x : ℕ) (hx : x < N) (d : Fin k → ℕ),
    (∀ j, 0 < d j) ∧
    (∀ j, l * d j ≤ x) ∧
    (∀ j, ∀ i < l,
      f ⟨x - (l - i) * d j, by omega⟩ = f ⟨x - l * d j, by omega⟩) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ →
      f ⟨x - l * d j₁, by omega⟩ ≠ f ⟨x - l * d j₂, by omega⟩)

private lemma vdw_step {l : ℕ} (hl : 1 ≤ l)
    (ih : ∀ c : ℕ, 0 < c → ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin c, HasMonoAP f l)
    (c : ℕ) (hc : 0 < c) :
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin c, HasMonoAP f (l + 1) ∨ HasFan f l k := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, by omega, fun f => Or.inr ⟨0, by omega, Fin.elim0, ?_, ?_, ?_, ?_⟩⟩
    · intro j; exact j.elim0
    · intro j; exact j.elim0
    · intro j; exact j.elim0
    · intro j; exact j.elim0
  | succ k ihk =>
    obtain ⟨M, hMpos, hM⟩ := ihk
    have hCpos : 0 < Fintype.card (Fin M → Fin c) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact pow_pos hc M
    obtain ⟨B, hBpos, hB⟩ := ih (Fintype.card (Fin M → Fin c)) hCpos
    let e : (Fin M → Fin c) ≃ Fin (Fintype.card (Fin M → Fin c)) := Fintype.equivFin _
    refine ⟨(2 * B) * M, by positivity, fun f => ?_⟩
    let blk : Fin B → Fin (Fintype.card (Fin M → Fin c)) :=
      fun b => e (fun t => f ⟨b.1 * M + t.1, by nlinarith [b.2, t.2]⟩)
    obtain ⟨A, D, hDpos, hDB, hAD_bound, hAP⟩ := hB blk
    have hA_lt_B : A < B := by simpa using hAD_bound 0 (by omega)
    have hAD_last : A + (l - 1) * D < B := hAD_bound (l - 1) (by omega)
    have hAlD_lt : A + l * D < 2 * B := by
      have : l * D = (l - 1) * D + D := by
        have := Nat.sub_add_cancel hl
        calc l * D = (l - 1 + 1) * D := by rw [this]
          _ = (l - 1) * D + D := by ring
      omega
    let fA : Fin M → Fin c := fun t => f ⟨A * M + t.1, by nlinarith [t.2]⟩
    rcases hM fA with ⟨a0, d0, hd0, hd0M, hb0, hfA⟩ | ⟨x0, hx0, d0, hd0pos, hd0le, hfan_eq, hfan_inj⟩
    · left
      refine ⟨A * M + a0, d0, hd0, by nlinarith, fun i hi => ?_, fun i hi => ?_⟩
      · have := hb0 i hi; nlinarith
      · have h1 := hfA i hi
        have h2 : A * M + a0 + i * d0 = A * M + (a0 + i * d0) := by ring
        simpa [fA, h2] using h1
    · by_cases hhit : ∃ j : Fin k, fA ⟨x0, hx0⟩ = fA ⟨x0 - l * d0 j, by omega⟩
      · obtain ⟨j, hj⟩ := hhit
        left
        have hdj_le_M : d0 j ≤ M := by nlinarith [hd0le j]
        refine ⟨A * M + (x0 - l * d0 j), d0 j, hd0pos j, by nlinarith, fun i hi => ?_, fun i hi => ?_⟩
        · have h1 : i * d0 j ≤ l * d0 j := Nat.mul_le_mul_right _ (by omega)
          have h2 := hd0le j
          have h3 : x0 - l * d0 j + i * d0 j ≤ x0 := by omega
          have h4 : A * M + x0 < (2 * B) * M := by nlinarith
          omega
        · by_cases hil : i < l
          · have hidx : x0 - l * d0 j + i * d0 j = x0 - (l - i) * d0 j := by
              have h1 := hd0le j
              have h2 : i * d0 j ≤ l * d0 j := Nat.mul_le_mul_right _ (le_of_lt hil)
              have h3 : (l - i) * d0 j = l * d0 j - i * d0 j := Nat.sub_mul l i (d0 j)
              omega
            have hstep := hfan_eq j i hil
            have hidx2 : A * M + (x0 - l * d0 j) + i * d0 j = A * M + (x0 - (l - i) * d0 j) := by omega
            simpa [fA, hidx2] using hstep
          · have hi_eq : i = l := by omega
            have hidx2 : A * M + (x0 - l * d0 j) + i * d0 j = A * M + x0 := by
              have := hd0le j; rw [hi_eq]; omega
            simpa [fA, hidx2] using hj
      · have hhit' : ∀ j : Fin k, fA ⟨x0, hx0⟩ ≠ fA ⟨x0 - l * d0 j, by omega⟩ :=
          fun j hj => hhit ⟨j, hj⟩
        right
        let x : ℕ := (A + l * D) * M + x0
        have hx : x < (2 * B) * M := by
          have : A + l * D + 1 ≤ 2 * B := by omega
          have : (A + l * D) * M + M ≤ (2 * B) * M := by nlinarith
          dsimp only [x]; omega
        let d' : Fin (k + 1) → ℕ := Fin.snoc (fun j => d0 j + D * M) (D * M)
        have hblk_eq : ∀ i (hi : i < l), ∀ t : Fin M,
            f ⟨(A + i * D) * M + t.1, by
              have := hAD_bound i hi
              nlinarith [t.2]⟩ =
            f ⟨A * M + t.1, by nlinarith [t.2]⟩ := by
          intro i hi t
          have hbi := hAP i hi
          have hfun := e.injective hbi
          exact congrFun hfun t
        refine ⟨x, hx, d', ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [d', Fin.snoc_last]; exact Nat.mul_pos hDpos hMpos
          · intro j0; simp only [d', Fin.snoc_castSucc]; have := hd0pos j0; omega
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [d', Fin.snoc_last, x]; nlinarith
          · intro j0
            simp only [d', Fin.snoc_castSucc, x]
            have := hd0le j0
            nlinarith
        · intro j i hi
          refine Fin.lastCases ?_ ?_ j
          · simp only [d', Fin.snoc_last, x]
            have hidx1 : (A + l * D) * M + x0 - (l - i) * (D * M) = (A + i * D) * M + x0 := by
              apply Nat.sub_eq_of_eq_add
              have h2 : l * D = i * D + (l - i) * D := by
                rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hi)]
              calc (A + l * D) * M + x0
                  = (A + (i * D + (l - i) * D)) * M + x0 := by rw [h2]
                _ = (A + i * D) * M + x0 + (l - i) * (D * M) := by ring
            have hidx2 : (A + l * D) * M + x0 - l * (D * M) = A * M + x0 := by
              apply Nat.sub_eq_of_eq_add; ring
            have hb1 := hblk_eq i hi ⟨x0, hx0⟩
            convert hb1 using 2 <;> exact Fin.ext (by omega)
          · intro j0
            simp only [d', Fin.snoc_castSucc, x]
            have hle0 := hd0le j0
            have hle_i : (l - i) * d0 j0 ≤ x0 := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le l i)) hle0
            have hidx1 : (A + l * D) * M + x0 - (l - i) * (d0 j0 + D * M) =
                (A + i * D) * M + (x0 - (l - i) * d0 j0) := by
              apply Nat.sub_eq_of_eq_add
              have h2 : l * D = i * D + (l - i) * D := by
                rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hi)]
              have hxsub : x0 - (l - i) * d0 j0 + (l - i) * d0 j0 = x0 := Nat.sub_add_cancel hle_i
              calc (A + l * D) * M + x0
                  = (A + (i * D + (l - i) * D)) * M + (x0 - (l - i) * d0 j0 + (l - i) * d0 j0) := by
                      rw [h2, hxsub]
                _ = (A + i * D) * M + (x0 - (l - i) * d0 j0) + (l - i) * (d0 j0 + D * M) := by ring
            have hidx2 : (A + l * D) * M + x0 - l * (d0 j0 + D * M) =
                A * M + (x0 - l * d0 j0) := by
              apply Nat.sub_eq_of_eq_add
              have hxsub : x0 - l * d0 j0 + l * d0 j0 = x0 := Nat.sub_add_cancel hle0
              calc (A + l * D) * M + x0
                  = (A + l * D) * M + (x0 - l * d0 j0 + l * d0 j0) := by rw [hxsub]
                _ = A * M + (x0 - l * d0 j0) + l * (d0 j0 + D * M) := by ring
            have hb1 := hblk_eq i hi ⟨x0 - (l - i) * d0 j0, by omega⟩
            have hf1 := hfan_eq j0 i hi
            trans f ⟨A * M + (x0 - (l - i) * d0 j0), Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) (by nlinarith)⟩
            · convert hb1 using 2; exact Fin.ext (by omega)
            · convert hf1 using 2; exact Fin.ext (by omega)
        · intro j₁ j₂ hne
          have hval_last :
              f ⟨x - l * d' (Fin.last k), by
                exact lt_of_le_of_lt (Nat.sub_le _ _) hx⟩ = fA ⟨x0, hx0⟩ := by
            simp only [d', Fin.snoc_last, x, fA]
            congr 1
            apply Fin.ext
            apply Nat.sub_eq_of_eq_add; ring
          have hval_cast : ∀ j0 : Fin k,
              f ⟨x - l * d' j0.castSucc, by
                exact lt_of_le_of_lt (Nat.sub_le _ _) hx⟩ =
              fA ⟨x0 - l * d0 j0, by omega⟩ := by
            intro j0
            simp only [d', Fin.snoc_castSucc, x, fA]
            congr 1
            apply Fin.ext
            apply Nat.sub_eq_of_eq_add
            have hxsub : x0 - l * d0 j0 + l * d0 j0 = x0 := Nat.sub_add_cancel (hd0le j0)
            calc (A + l * D) * M + x0
                = (A + l * D) * M + (x0 - l * d0 j0 + l * d0 j0) := by rw [hxsub]
              _ = A * M + (x0 - l * d0 j0) + l * (d0 j0 + D * M) := by ring
          revert hne
          refine Fin.lastCases ?_ ?_ j₁
          · refine Fin.lastCases ?_ ?_ j₂
            · intro hne; exact absurd rfl hne
            · intro j2 _; rw [hval_last, hval_cast j2]; exact hhit' j2
          · intro j1
            refine Fin.lastCases ?_ ?_ j₂
            · intro _; rw [hval_cast j1, hval_last]; exact Ne.symm (hhit' j1)
            · intro j2 hne
              rw [hval_cast j1, hval_cast j2]
              exact hfan_inj j1 j2 (fun h => hne (congrArg Fin.castSucc h))

private theorem vdw (l : ℕ) (hl : 1 ≤ l) : ∀ c : ℕ, 0 < c →
    ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin c, HasMonoAP f l := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro c _
    refine ⟨1, by omega, fun f => ⟨0, 1, by omega, by omega, fun i hi => by omega, fun i hi => ?_⟩⟩
    have : i = 0 := by omega
    subst this; rfl
  | succ l hl ih =>
    intro c hc
    obtain ⟨N, hNpos, hN⟩ := vdw_step hl ih c hc c
    refine ⟨N, hNpos, fun f => ?_⟩
    rcases hN f with h | ⟨x, hx, d, hdpos, hdle, hfan_eq, hfan_inj⟩
    · exact h
    · let g : Fin c → Fin c := fun j => f ⟨x - l * d j, by omega⟩
      have hginj : Function.Injective g := fun j₁ j₂ h => by
        by_contra hne
        exact hfan_inj j₁ j₂ hne h
      have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
      obtain ⟨j, hj⟩ := hgsurj (f ⟨x, hx⟩)
      have hdj_le_N : d j ≤ N := by nlinarith [hdle j]
      refine ⟨x - l * d j, d j, hdpos j, hdj_le_N, fun i hi => ?_, fun i hi => ?_⟩
      · have h1 : i * d j ≤ l * d j := Nat.mul_le_mul_right _ (by omega)
        have h2 := hdle j
        omega
      · by_cases hil : i < l
        · have hidx : x - l * d j + i * d j = x - (l - i) * d j := by
            have h1 := hdle j
            have h2 : i * d j ≤ l * d j := Nat.mul_le_mul_right _ (le_of_lt hil)
            have h3 : (l - i) * d j = l * d j - i * d j := Nat.sub_mul l i (d j)
            omega
          convert hfan_eq j i hil using 2
          exact Fin.ext hidx
        · have hi_eq : i = l := by omega
          have hidx : x - l * d j + i * d j = x := by have := hdle j; rw [hi_eq]; omega
          simpa [g, hidx] using hj.symm

private lemma mixedMonoAPGuaranteeSet_nonempty (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (mixedMonoAPGuaranteeSet k r).Nonempty := by
  obtain ⟨N, hNpos, hN⟩ := vdw (max k r) (by omega) 2 (by omega)
  refine ⟨N, fun coloring => ?_⟩
  let f : Fin N → Fin 2 := fun i => coloring ⟨i.1 + 1, by omega, by omega⟩
  obtain ⟨a, d, hdpos, _, hbound, hmono⟩ := hN f
  have makeAP : ∀ (l : ℕ) (_ : l ≤ max k r) (col : Fin 2)
      (_ : f ⟨a, by simpa using hbound 0 (by omega)⟩ = col),
      ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, coloring x = col := by
    intro l hl_le col hcol
    let g : Fin l → Icc 1 N := fun i =>
      ⟨a + i.1 * d + 1, by omega, by have := hbound i.1 (by omega); omega⟩
    refine ⟨Finset.univ.image g, ⟨a + 1, d, ?_, ?_⟩, ?_⟩
    · have hset_eq : ({(s' : ℕ) | s' ∈ Finset.univ.image g} : Set ℕ) =
          (fun i : Fin l => a + 1 + i.1 * d) '' Set.univ := by
        ext m
        simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_ofPred_eq, mem_image]
        constructor
        · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, by simp [g]; ring⟩
        · rintro ⟨i, -, rfl⟩
          exact ⟨g i, ⟨i, rfl⟩, by simp [g]; ring⟩
      rw [hset_eq, ENat.card_image_of_injective]
      · simp
      · intro i j hij
        dsimp only at hij
        have : i.1 * d = j.1 * d := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hdpos this)
    · ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
        exact ⟨i.1, by exact_mod_cast i.2, by simp [g]; ring⟩
      · rintro ⟨n, hn, rfl⟩
        have hn' : n < l := by exact_mod_cast hn
        exact ⟨g ⟨n, hn'⟩, ⟨⟨n, hn'⟩, rfl⟩, by simp [g]; ring⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      have h1 := hmono i.1 (by omega)
      rw [hcol] at h1
      exact h1
  match hcol : f ⟨a, by simpa using hbound 0 (by omega)⟩ with
  | ⟨0, _⟩ => exact Or.inl (makeAP k (le_max_left k r) 0 hcol)
  | ⟨1, _⟩ => exact Or.inr (makeAP r (le_max_right k r) 1 hcol)

end VanDerWaerden

/-! ### Bitmask checker & soundness -/

section BitmaskVerifier

private def apMask (B d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    if acc == 0 then 0
    else apMask B d k (acc &&& (B >>> ((k + 1) * d)))

private lemma apMask_testBit (B d : ℕ) : ∀ (k acc a : ℕ),
    (∀ j, 1 ≤ j → j ≤ k → B.testBit (a + j * d) = true) →
    acc.testBit a = true →
    (apMask B d k acc).testBit a = true
  | 0, acc, a, _, hacc => hacc
  | k + 1, acc, a, hB, hacc => by
    unfold apMask
    have hne : acc ≠ 0 := by
      intro h0; subst h0; simp at hacc
    have hbeq : (acc == 0) = false := beq_false_of_ne hne
    rw [hbeq, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    apply apMask_testBit B d k _ a (fun j hj1 hjk => hB j hj1 (by omega))
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hacc, add_comm ((k + 1) * d) a,
      hB (k + 1) (by omega) (le_refl _)]
    rfl

private def checkRed3Tree (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len =>
    if len == 0 then true
    else (R &&& (R >>> lo) &&& (R >>> (2 * lo))) == 0
  | fuel + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then (R &&& (R >>> lo) &&& (R >>> (2 * lo))) == 0
    else
      let half := len / 2
      checkRed3Tree R fuel lo half && checkRed3Tree R fuel (lo + half) (len - half)

private lemma checkRed3Tree_sound (R : ℕ) : ∀ (fuel lo len : ℕ),
    len ≤ 2 ^ fuel →
    checkRed3Tree R fuel lo len = true →
    ∀ d, lo ≤ d → d < lo + len → R &&& (R >>> d) &&& (R >>> (2 * d)) = 0
  | 0, lo, len, hlen, h, d, hlo, hhi => by
    have hlen1 : len = 1 := by simp at hlen; omega
    subst hlen1
    have hd : d = lo := by omega
    subst hd
    simp only [checkRed3Tree] at h
    exact eq_of_beq h
  | fuel + 1, lo, len, hlen, h, d, hlo, hhi => by
    have hlen0 : len ≠ 0 := by omega
    by_cases hlen1 : len = 1
    · subst hlen1
      have hd : d = lo := by omega
      subst hd
      simp only [checkRed3Tree] at h
      exact eq_of_beq h
    · unfold checkRed3Tree at h
      have hb0 : (len == 0) = false := beq_false_of_ne hlen0
      have hb1 : (len == 1) = false := beq_false_of_ne hlen1
      rw [hb0, hb1] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      by_cases hlt : d < lo + len / 2
      · exact checkRed3Tree_sound R fuel lo (len / 2) (by omega) h.1 d hlo hlt
      · exact checkRed3Tree_sound R fuel (lo + len / 2) (len - len / 2) (by omega) h.2 d (by omega) (by omega)

private def checkBlueR (B r : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (apMask B (d + 1) (r - 1) B == 0) && checkBlueR B r d

private lemma checkBlueR_sound (B r : ℕ) : ∀ (D : ℕ),
    checkBlueR B r D = true →
    ∀ d, 1 ≤ d → d ≤ D → apMask B d (r - 1) B = 0
  | 0, _, _, hd1, hd0 => by omega
  | D + 1, h, d, hd1, hdD => by
    unfold checkBlueR at h
    rw [Bool.and_eq_true] at h
    by_cases heq : d = D + 1
    · subst heq; exact eq_of_beq h.1
    · exact checkBlueR_sound B r D h.2 d hd1 (by omega)

private def checkCert (r L B : ℕ) : Bool :=
  let mask := (1 <<< L) - 1
  let R := mask ^^^ (B &&& mask)
  checkRed3Tree R 11 1 ((L - 1) / 2) && checkBlueR B r ((L - 1) / (r - 1))

private lemma ap_d_pos {s : Set ℕ} {l : ℕ} {a d : ℕ} (hl : 2 ≤ l)
    (h : s.IsAPOfLengthWith (l : ℕ∞) a d) : 1 ≤ d := by
  by_contra hd0
  have hd : d = 0 := by omega
  subst hd
  have hsub : s = {a} := by
    rw [h.2]
    ext x
    simp only [smul_zero, add_zero, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < l by omega), rfl⟩
  have hcard := h.1
  rw [hsub] at hcard
  have h1 : ENat.card ({a} : Set ℕ) = 1 := by simp
  rw [h1] at hcard
  have h2 : (1 : ℕ) = l := by exact_mod_cast hcard
  omega

private theorem W_lower_of_cert (r L B : ℕ) (hr : 2 ≤ r) (hL : (L - 1) / 2 ≤ 2 ^ 11) (hcert : checkCert r L B = true) :
    L + 1 ≤ W 3 r := by
  unfold checkCert at hcert
  rw [Bool.and_eq_true] at hcert
  have hred : ∀ d, 1 ≤ d → d ≤ (L - 1) / 2 → (((1 <<< L) - 1) ^^^ (B &&& ((1 <<< L) - 1))) &&& (((1 <<< L) - 1) ^^^ (B &&& ((1 <<< L) - 1))) >>> d &&& (((1 <<< L) - 1) ^^^ (B &&& ((1 <<< L) - 1))) >>> (2 * d) = 0 := fun d hd1 hdle => checkRed3Tree_sound _ 11 1 ((L - 1) / 2) hL hcert.1 d hd1 (by omega)
  have hblue := checkBlueR_sound _ _ _ hcert.2
  have hne := mixedMonoAPGuaranteeSet_nonempty 3 r (by omega) (by omega)
  refine le_csInf hne fun N hN => ?_
  by_contra hlt
  have hNL : N ≤ L := by omega
  let coloring : Icc 1 N → Fin 2 := fun x => if B.testBit (x.1 - 1) then 1 else 0
  rcases hN coloring with ⟨s, ⟨a, d, hap⟩, hs⟩ | ⟨s, ⟨a, d, hap⟩, hs⟩
  · have hd1 : 1 ≤ d := ap_d_pos (by omega) hap
    have hmem : ∀ j < 3, ∃ x ∈ s, (x : ℕ) = a + j * d := by
      intro j hj
      have hxj : a + j * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [hap.2]
        exact ⟨j, by exact_mod_cast hj, by simp⟩
      rcases hxj with ⟨x, hx, hxv⟩
      exact ⟨x, hx, hxv⟩
    obtain ⟨x0, hx0, hv0⟩ := hmem 0 (by omega)
    obtain ⟨x2, hx2, hv2⟩ := hmem 2 (by omega)
    have ha1 : 1 ≤ a := by have := x0.2.1; omega
    have ha2 : a + 2 * d ≤ L := by have := x2.2.2; omega
    have hd_le : d ≤ (L - 1) / 2 := by omega
    have hR0 : ∀ j < 3, (((1 <<< L) - 1) ^^^ (B &&& ((1 <<< L) - 1))).testBit ((a - 1) + j * d) = true := by
      intro j hj
      obtain ⟨xj, hxj, hvj⟩ := hmem j hj
      have hcj := hs xj hxj
      have hBj : B.testBit (xj.1 - 1) = false := by
        simp only [coloring] at hcj
        split_ifs at hcj with hb
        · cases hcj
        · exact Bool.eq_false_iff.mpr hb
      have hidx : xj.1 - 1 = (a - 1) + j * d := by omega
      have hltL : (a - 1) + j * d < L := by have := xj.2.2; omega
      have hmask : ((1 <<< L) - 1).testBit ((a - 1) + j * d) = true := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hltL
      rw [Nat.testBit_xor, Nat.testBit_and, hmask, ← hidx, hBj]
      rfl
    have hzero := hred d hd1 hd_le
    have hbit := congrArg (fun m => m.testBit (a - 1)) hzero
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hbit
    have r0 := hR0 0 (by omega)
    have r1 := hR0 1 (by omega)
    have r2 := hR0 2 (by omega)
    simp only [zero_mul, add_zero, one_mul] at r0 r1
    rw [add_comm d (a - 1), add_comm (2 * d) (a - 1), r0, r1, r2] at hbit
    cases hbit
  · have hd1 : 1 ≤ d := ap_d_pos hr hap
    have hmem : ∀ j < r, ∃ x ∈ s, (x : ℕ) = a + j * d := by
      intro j hj
      have hxj : a + j * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [hap.2]
        exact ⟨j, by exact_mod_cast hj, by simp⟩
      rcases hxj with ⟨x, hx, hxv⟩
      exact ⟨x, hx, hxv⟩
    obtain ⟨x0, hx0, hv0⟩ := hmem 0 (by omega)
    obtain ⟨xl, hxl, hvl⟩ := hmem (r - 1) (by omega)
    have ha1 : 1 ≤ a := by have := x0.2.1; omega
    have hal : a + (r - 1) * d ≤ L := by have := xl.2.2; omega
    have hd_le : d ≤ (L - 1) / (r - 1) := by
      have : (r - 1) * d ≤ L - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
    have hBtrue : ∀ j < r, B.testBit ((a - 1) + j * d) = true := by
      intro j hj
      obtain ⟨xj, hxj, hvj⟩ := hmem j hj
      have hcj := hs xj hxj
      have hBj : B.testBit (xj.1 - 1) = true := by
        simp only [coloring] at hcj
        split_ifs at hcj with hb
        · exact hb
        · cases hcj
      have hidx : xj.1 - 1 = (a - 1) + j * d := by omega
      rwa [← hidx]
    have hzero := hblue d hd1 hd_le
    have hbit := apMask_testBit B d (r - 1) B (a - 1)
      (fun j _ hj => hBtrue j (by omega)) (by simpa using hBtrue 0 (by omega))
    rw [hzero, Nat.zero_testBit] at hbit
    cases hbit

end BitmaskVerifier

/-! ### Certificates and 18 target theorems from [AKS14, Tables 2 & 3, Appendix A] -/

private def cert_21 : ℕ := 0x7ffffbffaf5fffdfbffcfdf7f977fffeffffa7ffbfdfd77fffefffff7ffbfcbbffff7fe9f3ffdaeffffdffffcfff7fd7ebfffeff
theorem W_3_21_lower : W 3 21 ≥ 416 :=
  W_lower_of_cert 21 415 cert_21 (by omega) (by omega) rfl

private def cert_22 : ℕ := 0x7ff7f7dffeffbeff75ff7ffbefef7fedfffdffebffdff3fffe7fdffebffdfffdbff7bfbefff7fd77fbaffbffdf7f7bff6fffefff5ffeff9ffff3
theorem W_3_22_lower : W 3 22 ≥ 464 :=
  W_lower_of_cert 22 463 cert_22 (by omega) (by omega) rfl

private def cert_23 : ℕ := 0x5dffffbefffff7fdfeebffef7e7fdffcfffbffffd797ffb7effffe7ffffdfffeffffebf7fffdfdffbfebff7fdfffef6fffef4ff6bffffdf7bfffdfffd7bfffecf
theorem W_3_23_lower : W 3 23 ≥ 516 :=
  W_lower_of_cert 23 515 cert_23 (by omega) (by omega) rfl

private def cert_24 : ℕ := 0xfffffbffff7fffbdfdfafffdcff7f76fffff3bfbfffbfb9ffffeddfdff7fffebf7ffffdfdffbfbffffefd7fffeffbfbb7ffff9dfdfffdfdcfffff6efeff3bfff5fbfbdfffeffffdfffff
theorem W_3_24_lower : W 3 24 ≥ 593 :=
  W_lower_of_cert 24 592 cert_24 (by omega) (by omega) rfl

private def cert_25 : ℕ := 0x7fdfeffffff3f75ffff7bffeeffefefddefffdf7feb3ffbfeffdfffdfd7bfdffffdfdfe7ffdedfffbffefeff7fffdf9fbaffffbdfff77ff7f7eef7ffbfbff59fffff7feffffbebdfeffffefeff7ffff6ffff
theorem W_3_25_lower : W 3 25 ≥ 656 :=
  W_lower_of_cert 25 655 cert_25 (by omega) (by omega) rfl

private def cert_26 : ℕ := 0x3fffffeeffffdbfdffffdeffff7ffbfff7fdffffb7bacffebfffd7fff7f5efffffefbf7d9ffdffffbdffffebfff7ffde5feffffef7fffbffdfffbeeffffdbdd67ff5fffeffffbfaf7fffff7dfbecffefdffdefffff5ffbfffffbff
theorem W_3_26_lower : W 3 26 ≥ 727 :=
  W_lower_of_cert 26 726 cert_26 (by omega) (by omega) rfl

private def cert_27 : ℕ := 0x1f7fffbfffbffffdfefdfffffe97ddfdfffeff7ffffbeff3bfffff7ffdfbfeefffffdfffdffe7ffffb5f77fffddaffffbfefffcdfffff4beefeffff5fbffffdf7f9dfffffbffefdff77ff7fefffefff3ffffdbfbbffffed7fffdffffbeeffffff
theorem W_3_27_lower : W 3 27 ≥ 770 :=
  W_lower_of_cert 27 769 cert_27 (by omega) (by omega) rfl

private def cert_28 : ℕ := 0x3ff7fffbffdff7fefffffebdff7ff7fffeffffffaf7fdffff97ffdfffbdfffefff7ffefbbffff7f759fff7bffbfffefebff7fffdfdeebbffbffff7fffffd7bfffffbcbffefffdfffff7ffbfff7ddffff9fbacffebfffdefffff7fffbffeffff5fffffbff7ffffff
theorem W_3_28_lower : W 3 28 ≥ 827 :=
  W_lower_of_cert 28 826 cert_28 (by omega) (by omega) rfl

private def cert_29 : ℕ := 0x7fbffffffbf7fffffdffefdfffeeffffffbfb7fffffdffff6bffffdefefdff7f7fdafffbf7fe9f7fffd9fffbffffdfb5ffffef7feeffff37fffffdffbfffffeffefb5ffffef7f7fffbfffed7ffdfbff4fbfffecfefdffff7ffaffffffbfb7ffffdffffbfffeffffdfffff7fff
theorem W_3_29_lower : W 3 29 ≥ 868 :=
  W_lower_of_cert 29 867 cert_29 (by omega) (by omega) rfl

private def cert_30 : ℕ := 0x3fff7feffffffeefff7ffcf7fffbfffffbd7fffffdfffebffbaff6ffffcdf7f7ffffffbf7fffff7fefefffdbff4fdffffffefaffe7fffbdffffddfffbffbfffff5ffcd7fbfffff7bbfbffffffdfbfffffaff7f7ffcfffe7effeffbf7f7fffbffdfffffaff5fdffffffbfffff7fffbfffff
theorem W_3_30_lower : W 3 30 ≥ 903 :=
  W_lower_of_cert 30 902 cert_30 (by omega) (by omega) rfl

private def cert_31 : ℕ := 0x3ffdffffdfffeffdff77bfff7ffbfff7fffe7fef7ffdfefaffdffff7fff7fffbfdf7faf7fbffffbfffdf7fffef7fffffdfffbfffddff7efffbffb7ff7ffdfbfeeffff7ffeffffffbdffffbeffff7ffff7fbd7fbeff7fffbfffbfffeffd7dfefffbdff9ffffbfff7ffbfff7bbfeffdfffeffffefff
theorem W_3_31_lower : W 3 31 > 930 :=
  W_lower_of_cert 31 930 cert_31 (by omega) (by omega) rfl

private def cert_32 : ℕ := 0x3ffffffdfefffffdefb7ffffbffffffdfdffedfffffbff77ffdfffefbffefff77fffdfffbffffffcbff77ff7f7eff3ffbfefffffff79ffbfffebeffdfffffedfff7ffefeff5bffffffbffffefdfff67fffe5ffbfffbfbffffffdfffbfefffbdfddf7ffdfffeb7ffff7f7dbfffff7ffffffbfffdefffdeffefbffffff7fff
theorem W_3_32_lower : W 3 32 > 1006 :=
  W_lower_of_cert 32 1006 cert_32 (by omega) (by omega) rfl

private def cert_34 : ℕ := 0x7fffffffddfdfffefff7ffffbffbff7ffdff5bfffffb7feffffffbf7fffffbfffffffdf6ffffffee97dffffffeff7feffbffff7f7ffffff9ffffedfdebffffcbffffffbfff77f7ffffff9fbffff7fefffff7ff7feffffff7ffffddbf9fffffeb7effffffcfeeffffbf7ffbf7fffefffffffe9fecfffff7fff7fffbeffb7fffddff9dfffffdfffffff7fafeffffffff
theorem W_3_34_lower : W 3 34 > 1143 :=
  W_lower_of_cert 34 1143 cert_34 (by omega) (by omega) rfl

private def cert_35 : ℕ := 0xffffffffdfffffe7efffffefffffbffdfffffefffbdfff7fff7f7febfffbfefffdfff7d7fafffffdffdffffdffefffffbfbf7fbfffff7ffdffffebfdffff5ffeeffffff7fffbffffffbecffffffff77fffefffffffaffffddffffb7feffffbebfdffffdffffffffbf6f77dffffbfbbcffefefff6fff5fffffbffefbf7ffffdfdfffdfffbdfdfffffff7fe77ffffeff7fffffbffffffff
theorem W_3_35_lower : W 3 35 > 1204 :=
  W_lower_of_cert 35 1204 cert_35 (by omega) (by omega) rfl

private def cert_36 : ℕ := 0x1ffffffff5ffffffefffff7fffbfffff5fedefff9eeffffffdfffefaffffffdfffff7fffbfbfffeef4ffffeffff7fffffbbf7ffffb7fedffffffff6fdffdff7fffffefbbfffffff7feffbffffffff5ffddffefbffeffff7ffffbdfffeffffbff7f7ffedf7fffffffbff7fffffdde9ffffdbfffffffdfffefbffe6bbffd7ffffdffffffbfffef5fffffff7efff6fbd7fffffdffdfbffdfffeffffffffbff
theorem W_3_36_lower : W 3 36 > 1257 :=
  W_lower_of_cert 36 1257 cert_36 (by omega) (by omega) rfl

private def cert_37 : ℕ := 0x3effe7ffffdfffbffff7fffbfff7bffffffefe5ffffffdedfeb3fffffff7ffffff7fedfffbefff77ff5ffefffffffeffdfffffd7bbffffbfffdf7ffffffff7ffefef7ffffdfffbbfffefdfffffffde7ffffffafffffdfffffffefffffdfdd67fffeffffbffbfff77fffffffbadfffffbffffff7f7ffb3ffffefffdffffdfbbfffffffdfefffffdffb7ffafe7f7fffdffffdfffffefffefff7fdfffbffff3ffdbfffff7fffffffdf
theorem W_3_37_lower : W 3 37 > 1338 :=
  W_lower_of_cert 37 1338 cert_37 (by omega) (by omega) rfl

private def cert_38 : ℕ := 0x3fffffff7fffbffff9fafeffffffefbfff5fdffffffff7fefffff79fff7fffbffdfefffffdefffffefbff7ffffff73effffffbdf7fffffffef3ffefeffddffdfbffffffffefffffff7fffef3ffffeffddffffdf7bfffffffdfefff7efffbfffbf7ffffffffdfbffffebffdff7fffeffff7ffffbff5dffffffbcffffbfbffefffdfffff3ffff6ff7ffff7bffffffefeffdfffffedefffffff2fffbffdfffffdffebfffff7ffdfdfffbffffffff
theorem W_3_38_lower : W 3 38 > 1378 :=
  W_lower_of_cert 38 1378 cert_38 (by omega) (by omega) rfl

private def cert_39 : ℕ := 0x3fffffff7ffbfffffffdefffffdfefffffffbdfdefffedf37fffffffb9f3ffffffefdffffffeffffff7ff3fffff7ffffffff97fffdff76bffffffbfffbfffffdbffbfbfeefffeffff7dbf7ffffffffbffffff7fffffffebffefdfffeff7fffffbffffffffdefddfffffb7dffdfffefeeffffbffffff7fffefdbdbffffffcf7fffffef7fffbefffffffdfbfbffbffff7ffffff7dffeffffff7f9bffffdffffffffedfdffffdfffff7ffffaffffffffdfff7b
theorem W_3_39_lower : W 3 39 > 1418 :=
  W_lower_of_cert 39 1418 cert_39 (by omega) (by omega) rfl

end Green14

#print axioms Green14.W_3_21_lower
#print axioms Green14.W_3_22_lower
#print axioms Green14.W_3_23_lower
#print axioms Green14.W_3_24_lower
#print axioms Green14.W_3_25_lower
#print axioms Green14.W_3_26_lower
#print axioms Green14.W_3_27_lower
#print axioms Green14.W_3_28_lower
#print axioms Green14.W_3_29_lower
#print axioms Green14.W_3_30_lower
#print axioms Green14.W_3_31_lower
#print axioms Green14.W_3_32_lower
#print axioms Green14.W_3_34_lower
#print axioms Green14.W_3_35_lower
#print axioms Green14.W_3_36_lower
#print axioms Green14.W_3_37_lower
#print axioms Green14.W_3_38_lower
#print axioms Green14.W_3_39_lower
