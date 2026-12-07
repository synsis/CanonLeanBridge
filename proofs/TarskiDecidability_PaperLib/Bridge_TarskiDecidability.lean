import PaperLib.ModelTheory.Algebra.IsRealClosed.Decidability
import Mathlib.ModelTheory.Encoding
import Mathlib.Computability.Primrec.List

/-!
# Bridge: PaperLib (`IsRealClosed.Decidability`) -> FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem

This file reproduces verbatim the Gödel encoding instances from
`FormalConjecturesForMathlib/ModelTheory/Encoding.lean`, the real ordered-ring structure instances
from `FormalConjecturesForMathlib/ModelTheory/Real.lean`, the `IsRecursive` / `IsDecidable`
definitions from `FormalConjecturesForMathlib/ModelTheory/Decidability.lean`, and the unlinked
`research solved` theorem statement `isDecidable_completeTheory_real_orderedField` from
`FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem.lean` (zero open PRs!).

We construct an explicit primitive-recursive translator `translateSentence : ℕ → ℕ` converting
Mathlib's prefix-list Gödel code (`Encodable.encode φ` via `BoundedFormula.encoding`) to
PaperLib's tree-pair Gödel code (`FirstOrder.Language.encodeSentence φ`), and compose it with
PaperLib's unconditional Tarski decidability theorem
`FirstOrder.OrderedRing.computablePred_realize_code_real`.

The proof depends strictly on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open FirstOrder

-- ============================================================================
-- Verbatim instances from FormalConjecturesForMathlib/ModelTheory/Encoding.lean
-- and FormalConjecturesForMathlib/ModelTheory/Real.lean
-- ============================================================================

namespace FirstOrder.Language

open Encodable

section Symbols

variable {L : Language}

instance sum.encodableFunctions {L' : Language} [Encodable (Σ n, L.Functions n)]
    [Encodable (Σ n, L'.Functions n)] : Encodable (Σ n, (L.sum L').Functions n) :=
  ofEquiv _ (Equiv.sigmaSumDistrib L.Functions L'.Functions)

instance sum.encodableRelations {L' : Language} [Encodable (Σ n, L.Relations n)]
    [Encodable (Σ n, L'.Relations n)] : Encodable (Σ n, (L.sum L').Relations n) :=
  ofEquiv _ (Equiv.sigmaSumDistrib L.Relations L'.Relations)

instance IsRelational.encodableFunctions [L.IsRelational] : Encodable (Σ n, L.Functions n) :=
  ⟨fun f => isEmptyElim f.2, fun _ => none, fun f => isEmptyElim f.2⟩

instance IsAlgebraic.encodableRelations [L.IsAlgebraic] : Encodable (Σ n, L.Relations n) :=
  ⟨fun r => isEmptyElim r.2, fun _ => none, fun r => isEmptyElim r.2⟩

instance ring.encodableFunctions : Encodable (Σ n, Language.ring.Functions n) :=
  ofLeftInjection
    (fun f => match f with
      | ⟨_, .add⟩ => 0
      | ⟨_, .mul⟩ => 1
      | ⟨_, .neg⟩ => 2
      | ⟨_, .zero⟩ => 3
      | ⟨_, .one⟩ => 4)
    (fun n => match n with
      | 0 => some ⟨2, Ring.addFunc⟩
      | 1 => some ⟨2, Ring.mulFunc⟩
      | 2 => some ⟨1, Ring.negFunc⟩
      | 3 => some ⟨0, Ring.zeroFunc⟩
      | 4 => some ⟨0, Ring.oneFunc⟩
      | _ => none)
    (fun f => by rcases f with ⟨_, f⟩; cases f <;> rfl)

instance order.encodableRelations : Encodable (Σ n, Language.order.Relations n) :=
  ofLeftInjection (fun _ => (0 : ℕ)) (fun _ => some default) fun _ =>
    congrArg some (Subsingleton.elim _ _)

end Symbols

namespace BoundedFormula

variable {L : Language} {α : Type*}
  [Encodable α] [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]

instance encodableSigma : Encodable (Σ n, L.BoundedFormula α n) :=
  ofLeftInjection BoundedFormula.encoding.encode BoundedFormula.encoding.decode
    BoundedFormula.encoding.decode_encode

instance encodable (n : ℕ) : Encodable (L.BoundedFormula α n) :=
  ofLeftInjection (fun φ => (⟨n, φ⟩ : Σ n, L.BoundedFormula α n))
    (fun ψ => if h : ψ.1 = n then some (h ▸ ψ.2) else none) fun _ => dite_eq_left rfl

end BoundedFormula

noncomputable section RealInstances

instance compatibleRingReal : Ring.CompatibleRing ℝ := Ring.compatibleRingOfRing ℝ
instance orderStructureReal : Language.order.Structure ℝ := orderStructure ℝ
instance orderOrderedStructureReal : Language.order.OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩

end RealInstances

end FirstOrder.Language

-- ============================================================================
-- Verbatim definitions from FormalConjecturesForMathlib/ModelTheory/Decidability.lean
-- (placed in namespace `FC` to avoid colliding with PaperLib's `Theory.IsDecidable`)
-- ============================================================================

namespace FC

open FirstOrder.Language

variable {L : Language} [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]

def Theory.IsRecursive (T : L.Theory) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : L.Sentence, f (Encodable.encode φ) = true ↔ φ ∈ T

def Theory.IsDecidable (T : L.Theory) : Prop :=
  Theory.IsRecursive {φ | T ⊨ᵇ φ}

end FC

-- ============================================================================
-- Primitive-recursive Gödel code translator: Mathlib listEncode -> PaperLib tree code
-- ============================================================================

namespace TarskiBridge

open FirstOrder FirstOrder.Language

private abbrev LRO : Language.{0, 0} := Language.ring.sum Language.order

private lemma encode_list_nil {α : Type*} [Encodable α] :
    Encodable.encode ([] : List α) = 0 := rfl

private lemma encode_list_cons {α : Type*} [Encodable α] (a : α) (l : List α) :
    Encodable.encode (a :: l) = (Nat.pair (Encodable.encode a) (Encodable.encode l)).succ := rfl

private lemma encode_list_singleton (a : ℕ) :
    Encodable.encode [a] = (Nat.pair a 0).succ := rfl

private lemma encode_list_pair (a b : ℕ) :
    Encodable.encode [a, b] = (Nat.pair a (Nat.pair b 0).succ).succ := rfl

private lemma snd_unpair_lt_succ (k : ℕ) : (Nat.unpair k).2 < k + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_right_le k)

/-! ### Step 1: Translating term list-codes to PaperLib `encodeTerm` -/

private def termStep (tok : ℕ) (st : List ℕ) : List ℕ :=
  if tok % 2 = 0 then
    varCode (tok / 2) :: st
  else
    let fc := tok / 2
    if fc = 0 then
      funcCode 2 6 (Nat.pair ((st[0]?).getD 0) (Nat.pair ((st[1]?).getD 0) 0).succ).succ ::
        st.tail.tail
    else if fc = 2 then
      funcCode 2 8 (Nat.pair ((st[0]?).getD 0) (Nat.pair ((st[1]?).getD 0) 0).succ).succ ::
        st.tail.tail
    else if fc = 4 then
      funcCode 1 4 (Nat.pair ((st[0]?).getD 0) 0).succ :: st.tail
    else if fc = 6 then
      funcCode 0 0 0 :: st
    else if fc = 8 then
      funcCode 0 2 0 :: st
    else
      []

private def decodeTermCode : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let p := Nat.unpair k
    termStep p.1 (decodeTermCode p.2)
termination_by n => n
decreasing_by exact snd_unpair_lt_succ k

private lemma primrec₂_getElemD : Primrec₂ (fun (st : List ℕ) (i : ℕ) => (st[i]?).getD 0) := by
  have h1 : Primrec₂ (fun (st : List ℕ) (i : ℕ) => st[i]?) := Primrec.list_getElem?
  have h2 : Primrec (fun o : Option ℕ => o.getD 0) :=
    (Primrec.option_casesOn Primrec.id (Primrec.const 0) Primrec.snd.to₂).of_eq fun o => by
      cases o <;> rfl
  exact (h2.comp h1).to₂

private lemma primrec_list_tail : Primrec (fun st : List ℕ => st.tail) :=
  (Primrec.list_casesOn Primrec.id (Primrec.const []) (Primrec.snd.comp Primrec.snd).to₂).of_eq
    fun st => by cases st <;> rfl

private lemma primrec_option_getD_list : Primrec (fun o : Option (List ℕ) => o.getD []) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const []) Primrec.snd.to₂).of_eq fun o => by
    cases o <;> rfl

private lemma primrec₂_termStep : Primrec₂ termStep := by
  unfold termStep
  have htok : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
  have hst : Primrec (fun p : ℕ × List ℕ => p.2) := Primrec.snd
  have hmod : Primrec (fun p : ℕ × List ℕ => p.1 % 2 == 0) :=
    Primrec.beq.comp (Primrec.nat_mod.comp htok (Primrec.const 2)) (Primrec.const 0)
  have hfc : Primrec (fun p : ℕ × List ℕ => p.1 / 2) :=
    Primrec.nat_div.comp htok (Primrec.const 2)
  have hs0 : Primrec (fun p : ℕ × List ℕ => (p.2[0]?).getD 0) :=
    primrec₂_getElemD.comp hst (Primrec.const 0)
  have hs1 : Primrec (fun p : ℕ × List ℕ => (p.2[1]?).getD 0) :=
    primrec₂_getElemD.comp hst (Primrec.const 1)
  have ht1 : Primrec (fun p : ℕ × List ℕ => p.2.tail) := primrec_list_tail.comp hst
  have ht2 : Primrec (fun p : ℕ × List ℕ => p.2.tail.tail) := primrec_list_tail.comp ht1
  have hpair2 : Primrec (fun p : ℕ × List ℕ =>
      (Nat.pair ((p.2[0]?).getD 0) (Nat.pair ((p.2[1]?).getD 0) 0).succ).succ) :=
    Primrec.succ.comp (Primrec₂.natPair.comp hs0
      (Primrec.succ.comp (Primrec₂.natPair.comp hs1 (Primrec.const 0))))
  have hpair1 : Primrec (fun p : ℕ × List ℕ => (Nat.pair ((p.2[0]?).getD 0) 0).succ) :=
    Primrec.succ.comp (Primrec₂.natPair.comp hs0 (Primrec.const 0))
  have hvar : Primrec (fun p : ℕ × List ℕ => varCode (p.1 / 2) :: p.2) :=
    Primrec.list_cons.comp (primrec_varCode.comp hfc) hst
  have hadd : Primrec (fun p : ℕ × List ℕ =>
      funcCode 2 6 (Nat.pair ((p.2[0]?).getD 0) (Nat.pair ((p.2[1]?).getD 0) 0).succ).succ ::
        p.2.tail.tail) :=
    Primrec.list_cons.comp
      (primrec_funcCode.comp
        (Primrec.pair (Primrec.pair (Primrec.const 2) (Primrec.const 6)) hpair2))
      ht2
  have hmul : Primrec (fun p : ℕ × List ℕ =>
      funcCode 2 8 (Nat.pair ((p.2[0]?).getD 0) (Nat.pair ((p.2[1]?).getD 0) 0).succ).succ ::
        p.2.tail.tail) :=
    Primrec.list_cons.comp
      (primrec_funcCode.comp
        (Primrec.pair (Primrec.pair (Primrec.const 2) (Primrec.const 8)) hpair2))
      ht2
  have hneg : Primrec (fun p : ℕ × List ℕ =>
      funcCode 1 4 (Nat.pair ((p.2[0]?).getD 0) 0).succ :: p.2.tail) :=
    Primrec.list_cons.comp
      (primrec_funcCode.comp
        (Primrec.pair (Primrec.pair (Primrec.const 1) (Primrec.const 4)) hpair1))
      ht1
  have hzero : Primrec (fun p : ℕ × List ℕ => funcCode 0 0 0 :: p.2) :=
    Primrec.list_cons.comp (Primrec.const (funcCode 0 0 0)) hst
  have hone : Primrec (fun p : ℕ × List ℕ => funcCode 0 2 0 :: p.2) :=
    Primrec.list_cons.comp (Primrec.const (funcCode 0 2 0)) hst
  have hbeq (c : ℕ) : Primrec (fun p : ℕ × List ℕ => p.1 / 2 == c) :=
    Primrec.beq.comp hfc (Primrec.const c)
  have hbody : Primrec (fun p : ℕ × List ℕ =>
      cond (p.1 % 2 == 0) (varCode (p.1 / 2) :: p.2)
        (cond (p.1 / 2 == 0)
          (funcCode 2 6 (Nat.pair ((p.2[0]?).getD 0) (Nat.pair ((p.2[1]?).getD 0) 0).succ).succ ::
            p.2.tail.tail)
          (cond (p.1 / 2 == 2)
            (funcCode 2 8 (Nat.pair ((p.2[0]?).getD 0) (Nat.pair ((p.2[1]?).getD 0) 0).succ).succ ::
              p.2.tail.tail)
            (cond (p.1 / 2 == 4)
              (funcCode 1 4 (Nat.pair ((p.2[0]?).getD 0) 0).succ :: p.2.tail)
              (cond (p.1 / 2 == 6)
                (funcCode 0 0 0 :: p.2)
                (cond (p.1 / 2 == 8)
                  (funcCode 0 2 0 :: p.2)
                  [])))))) :=
    Primrec.cond hmod hvar <|
      Primrec.cond (hbeq 0) hadd <|
        Primrec.cond (hbeq 2) hmul <|
          Primrec.cond (hbeq 4) hneg <|
            Primrec.cond (hbeq 6) hzero <|
              Primrec.cond (hbeq 8) hone (Primrec.const [])
  exact hbody.to₂.of_eq fun tok st => by
    simp only [Bool.cond_eq_ite, beq_iff_eq]

private lemma primrec_decodeTermCode : Primrec decodeTermCode := by
  let g : Unit → List (List ℕ) → Option (List ℕ) := fun _ ih =>
    match ih.length with
    | 0 => some []
    | k + 1 =>
      let p := Nat.unpair k
      some (termStep p.1 ((ih[p.2]?).getD []))
  have hg : Primrec₂ g := by
    have hlen : Primrec (fun p : Unit × List (List ℕ) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hstep : Primrec (fun q : (Unit × List (List ℕ)) × ℕ =>
        some (termStep (Nat.unpair q.2).1 ((q.1.2[(Nat.unpair q.2).2]?).getD []))) := by
      have hp : Primrec (fun q : (Unit × List (List ℕ)) × ℕ => Nat.unpair q.2) :=
        Primrec.unpair.comp Primrec.snd
      have hp1 : Primrec (fun q : (Unit × List (List ℕ)) × ℕ => (Nat.unpair q.2).1) :=
        Primrec.fst.comp hp
      have hp2 : Primrec (fun q : (Unit × List (List ℕ)) × ℕ => (Nat.unpair q.2).2) :=
        Primrec.snd.comp hp
      have hl : Primrec (fun q : (Unit × List (List ℕ)) × ℕ =>
          (q.1.2[(Nat.unpair q.2).2]?).getD []) :=
        primrec_option_getD_list.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) hp2)
      exact Primrec.option_some.comp (primrec₂_termStep.comp hp1 hl)
    have hrec : Primrec (fun p : Unit × List (List ℕ) =>
        Nat.casesOn (motive := fun _ => Option (List ℕ)) p.2.length (some ([] : List ℕ)) fun k =>
          some (termStep (Nat.unpair k).1 ((p.2[(Nat.unpair k).2]?).getD []))) :=
      Primrec.nat_casesOn hlen (Primrec.const (some [])) hstep.to₂
    exact hrec.to₂.of_eq fun _ ih => by dsimp [g]; cases ih.length <;> rfl
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => decodeTermCode n) :=
    Primrec.nat_strong_rec (fun (_ : Unit) n => decodeTermCode n) hg fun _ n => by
      cases n with
      | zero => simp [g, decodeTermCode]
      | succ k =>
        dsimp [g]
        rw [List.length_map, List.length_range]
        have hlt : (Nat.unpair k).2 < k + 1 := snd_unpair_lt_succ k
        rw [decodeTermCode]
        simp [List.getElem?_map, List.getElem?_range hlt]
  exact h2.comp (Primrec.const ()) Primrec.id

private def translateTerm (m : ℕ) : ℕ :=
  ((decodeTermCode m)[0]?).getD 0

private lemma primrec_translateTerm : Primrec translateTerm :=
  primrec₂_getElemD.comp primrec_decodeTermCode (Primrec.const 0)

private lemma decodeTermCode_append {k : ℕ} (t : LRO.Term (Empty ⊕ Fin k))
    (rest : List ((Empty ⊕ Fin k) ⊕ (Σ i, LRO.Functions i))) :
    decodeTermCode (Encodable.encode (t.listEncode ++ rest)) =
      encodeTerm t :: decodeTermCode (Encodable.encode rest) := by
  induction t generalizing rest with
  | var a =>
    simp only [Term.listEncode, List.singleton_append, encode_list_cons]
    rw [decodeTermCode]
    simp only [Nat.unpair_pair, termStep]
    change (if (2 * Encodable.encode a) % 2 = 0 then _ else _) = _
    simp [encodeTerm]
  | @func n f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        simp only [Term.listEncode, List.finRange_zero, List.flatMap_nil, List.singleton_append,
          encode_list_cons]
        rw [decodeTermCode]
        simp only [Nat.unpair_pair]
        have htok : Encodable.encode (Sum.inr ⟨0, Sum.inl Ring.zeroFunc⟩ :
            (Empty ⊕ Fin k) ⊕ (Σ i, LRO.Functions i)) = 13 := rfl
        rw [htok]
        have henc : encodeTerm (Term.func (L := LRO) (Sum.inl Ring.zeroFunc) ts) =
            funcCode 0 0 0 := rfl
        rw [henc]
        rfl
      | one =>
        simp only [Term.listEncode, List.finRange_zero, List.flatMap_nil, List.singleton_append,
          encode_list_cons]
        rw [decodeTermCode]
        simp only [Nat.unpair_pair]
        have htok : Encodable.encode (Sum.inr ⟨0, Sum.inl Ring.oneFunc⟩ :
            (Empty ⊕ Fin k) ⊕ (Σ i, LRO.Functions i)) = 17 := rfl
        rw [htok]
        have henc : encodeTerm (Term.func (L := LRO) (Sum.inl Ring.oneFunc) ts) =
            funcCode 0 2 0 := rfl
        rw [henc]
        rfl
      | neg =>
        simp only [Term.listEncode, List.finRange_succ, List.finRange_zero, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          encode_list_cons]
        rw [decodeTermCode]
        simp only [Nat.unpair_pair, ih]
        have htok : Encodable.encode (Sum.inr ⟨1, Sum.inl Ring.negFunc⟩ :
            (Empty ⊕ Fin k) ⊕ (Σ i, LRO.Functions i)) = 9 := rfl
        rw [htok]
        have henc : encodeTerm (Term.func (L := LRO) (Sum.inl Ring.negFunc) ts) =
            funcCode 1 4 (Nat.pair (encodeTerm (ts 0)) 0).succ := rfl
        rw [henc]
        rfl
      | add =>
        simp only [Term.listEncode, List.finRange_succ, List.finRange_zero, List.map_nil,
          List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.append_assoc, encode_list_cons]
        rw [decodeTermCode]
        simp only [Nat.unpair_pair, ih]
        have htok : Encodable.encode (Sum.inr ⟨2, Sum.inl Ring.addFunc⟩ :
            (Empty ⊕ Fin k) ⊕ (Σ i, LRO.Functions i)) = 1 := rfl
        rw [htok]
        have henc : encodeTerm (Term.func (L := LRO) (Sum.inl Ring.addFunc) ts) =
            funcCode 2 6 (Nat.pair (encodeTerm (ts 0)) (Nat.pair (encodeTerm (ts 1)) 0).succ).succ := rfl
        rw [henc]
        rfl
      | mul =>
        simp only [Term.listEncode, List.finRange_succ, List.finRange_zero, List.map_nil,
          List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.append_assoc, encode_list_cons]
        rw [decodeTermCode]
        simp only [Nat.unpair_pair, ih]
        have htok : Encodable.encode (Sum.inr ⟨2, Sum.inl Ring.mulFunc⟩ :
            (Empty ⊕ Fin k) ⊕ (Σ i, LRO.Functions i)) = 5 := rfl
        rw [htok]
        have henc : encodeTerm (Term.func (L := LRO) (Sum.inl Ring.mulFunc) ts) =
            funcCode 2 8 (Nat.pair (encodeTerm (ts 0)) (Nat.pair (encodeTerm (ts 1)) 0).succ).succ := rfl
        rw [henc]
        rfl
    · exact f.elim

private lemma translateTerm_encode {k : ℕ} (t : LRO.Term (Empty ⊕ Fin k)) :
    translateTerm (Encodable.encode t) = encodeTerm t := by
  have h := decodeTermCode_append t []
  rw [List.append_nil] at h
  change ((decodeTermCode (Encodable.encode t.listEncode))[0]?).getD 0 = encodeTerm t
  rw [h]
  rfl

/-! ### Step 2: Translating bounded-formula list-codes to PaperLib `encodeBoundedFormula` -/

private def extractTermCode (tok : ℕ) : ℕ :=
  translateTerm (Nat.unpair (tok / 2)).2

private lemma primrec_extractTermCode : Primrec extractTermCode :=
  primrec_translateTerm.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))))

private lemma extractTermCode_inl {k : ℕ} (t : LRO.Term (Empty ⊕ Fin k)) :
    extractTermCode (Encodable.encode (Sum.inl (⟨k, t⟩ : Σ m, LRO.Term (Empty ⊕ Fin m)) :
      (Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ))) = encodeTerm t := by
  unfold extractTermCode
  change translateTerm (Nat.unpair ((2 * Nat.pair k (Encodable.encode t)) / 2)).2 = encodeTerm t
  rw [Nat.mul_div_right _ Nat.two_pos, Nat.unpair_pair]
  exact translateTerm_encode t

private def decodeFormStep (ih : List (List ℕ)) (k : ℕ) : List ℕ :=
  let p := Nat.unpair k
  let tok := p.1
  let rest := p.2
  if tok % 2 = 0 then
    let q := Nat.unpair (rest - 1)
    equalCode (extractTermCode tok) (extractTermCode q.1) :: (ih[q.2]?).getD []
  else
    let u := tok / 2
    if u % 2 = 0 then
      let rest₁ := (Nat.unpair (rest - 1)).2
      let q₀ := Nat.unpair (rest₁ - 1)
      let q₁ := Nat.unpair (q₀.2 - 1)
      relCode 2 1 (Nat.pair (extractTermCode q₀.1)
        (Nat.pair (extractTermCode q₁.1) 0).succ).succ :: (ih[q₁.2]?).getD []
    else
      let v := u / 2
      let r := (ih[rest]?).getD []
      if v = 0 then
        impCode ((r[0]?).getD 0) ((r[1]?).getD 0) :: r.tail.tail
      else if v = 1 then
        allCode ((r[0]?).getD 0) :: r.tail
      else
        falsumCode :: r

private lemma primrec₂_decodeFormStep : Primrec₂ decodeFormStep := by
  unfold decodeFormStep
  have hih : Primrec (fun p : List (List ℕ) × ℕ => p.1) := Primrec.fst
  have hk : Primrec (fun p : List (List ℕ) × ℕ => p.2) := Primrec.snd
  have hp : Primrec (fun p : List (List ℕ) × ℕ => Nat.unpair p.2) := Primrec.unpair.comp hk
  have htok : Primrec (fun p : List (List ℕ) × ℕ => (Nat.unpair p.2).1) := Primrec.fst.comp hp
  have hrest : Primrec (fun p : List (List ℕ) × ℕ => (Nat.unpair p.2).2) := Primrec.snd.comp hp
  have hq : Primrec (fun p : List (List ℕ) × ℕ => Nat.unpair ((Nat.unpair p.2).2 - 1)) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp hrest (Primrec.const 1))
  have hq1 : Primrec (fun p : List (List ℕ) × ℕ => (Nat.unpair ((Nat.unpair p.2).2 - 1)).1) :=
    Primrec.fst.comp hq
  have hq2 : Primrec (fun p : List (List ℕ) × ℕ => (Nat.unpair ((Nat.unpair p.2).2 - 1)).2) :=
    Primrec.snd.comp hq
  have hq₀ : Primrec (fun p : List (List ℕ) × ℕ =>
      Nat.unpair ((Nat.unpair ((Nat.unpair p.2).2 - 1)).2 - 1)) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp hq2 (Primrec.const 1))
  have hq₀1 := Primrec.fst.comp hq₀
  have hq₀2 := Primrec.snd.comp hq₀
  have hq₁ : Primrec (fun p : List (List ℕ) × ℕ =>
      Nat.unpair ((Nat.unpair ((Nat.unpair ((Nat.unpair p.2).2 - 1)).2 - 1)).2 - 1)) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp hq₀2 (Primrec.const 1))
  have hq₁1 := Primrec.fst.comp hq₁
  have hq₁2 := Primrec.snd.comp hq₁
  have hlook_q2 := primrec_option_getD_list.comp (Primrec.list_getElem?.comp hih hq2)
  have hlook_q₁2 := primrec_option_getD_list.comp (Primrec.list_getElem?.comp hih hq₁2)
  have hr := primrec_option_getD_list.comp (Primrec.list_getElem?.comp hih hrest)
  have hr0 := primrec₂_getElemD.comp hr (Primrec.const 0)
  have hr1 := primrec₂_getElemD.comp hr (Primrec.const 1)
  have hrt1 := primrec_list_tail.comp hr
  have hrt2 := primrec_list_tail.comp hrt1
  have heq_branch := Primrec.list_cons.comp
    (primrec₂_equalCode.comp (primrec_extractTermCode.comp htok) (primrec_extractTermCode.comp hq1))
    hlook_q2
  have hrel_args := Primrec.succ.comp (Primrec₂.natPair.comp
    (primrec_extractTermCode.comp hq₀1)
    (Primrec.succ.comp (Primrec₂.natPair.comp (primrec_extractTermCode.comp hq₁1) (Primrec.const 0))))
  have hrel_branch := Primrec.list_cons.comp
    (primrec_relCode.comp
      (Primrec.pair (Primrec.pair (Primrec.const 2) (Primrec.const 1)) hrel_args))
    hlook_q₁2
  have himp_branch := Primrec.list_cons.comp (primrec₂_impCode.comp hr0 hr1) hrt2
  have hall_branch := Primrec.list_cons.comp (primrec_allCode.comp hr0) hrt1
  have hfalsum_branch := Primrec.list_cons.comp (Primrec.const falsumCode) hr
  have hu := Primrec.nat_div.comp htok (Primrec.const 2)
  have hv := Primrec.nat_div.comp hu (Primrec.const 2)
  have hc1 := Primrec.beq.comp (Primrec.nat_mod.comp htok (Primrec.const 2)) (Primrec.const 0)
  have hc2 := Primrec.beq.comp (Primrec.nat_mod.comp hu (Primrec.const 2)) (Primrec.const 0)
  have hc3 := Primrec.beq.comp hv (Primrec.const 0)
  have hc4 := Primrec.beq.comp hv (Primrec.const 1)
  have hbody := Primrec.cond hc1 heq_branch <|
    Primrec.cond hc2 hrel_branch <|
      Primrec.cond hc3 himp_branch <|
        Primrec.cond hc4 hall_branch hfalsum_branch
  exact hbody.to₂.of_eq fun ih k => by
    simp only [Bool.cond_eq_ite, beq_iff_eq]

private def decodeFormCode : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let p := Nat.unpair k
    let tok := p.1
    let rest := p.2
    if tok % 2 = 0 then
      let q := Nat.unpair (rest - 1)
      equalCode (extractTermCode tok) (extractTermCode q.1) :: decodeFormCode q.2
    else
      let u := tok / 2
      if u % 2 = 0 then
        let rest₁ := (Nat.unpair (rest - 1)).2
        let q₀ := Nat.unpair (rest₁ - 1)
        let q₁ := Nat.unpair (q₀.2 - 1)
        relCode 2 1 (Nat.pair (extractTermCode q₀.1)
          (Nat.pair (extractTermCode q₁.1) 0).succ).succ :: decodeFormCode q₁.2
      else
        let v := u / 2
        let r := decodeFormCode rest
        if v = 0 then
          impCode ((r[0]?).getD 0) ((r[1]?).getD 0) :: r.tail.tail
        else if v = 1 then
          allCode ((r[0]?).getD 0) :: r.tail
        else
          falsumCode :: r
termination_by n => n
decreasing_by
  · exact lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) (snd_unpair_lt_succ k)
  · have hrest : (Nat.unpair k).2 < k + 1 := snd_unpair_lt_succ k
    have hr1 : (Nat.unpair ((Nat.unpair k).2 - 1)).2 < k + 1 :=
      lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) hrest
    have hr2 : (Nat.unpair ((Nat.unpair ((Nat.unpair k).2 - 1)).2 - 1)).2 < k + 1 :=
      lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) hr1
    exact lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) hr2
  · exact snd_unpair_lt_succ k

private lemma primrec_decodeFormCode : Primrec decodeFormCode := by
  let g : Unit → List (List ℕ) → Option (List ℕ) := fun _ ih =>
    match ih.length with
    | 0 => some []
    | k + 1 => some (decodeFormStep ih k)
  have hg : Primrec₂ g := by
    have hlen : Primrec (fun p : Unit × List (List ℕ) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hstep : Primrec (fun q : (Unit × List (List ℕ)) × ℕ =>
        some (decodeFormStep q.1.2 q.2)) :=
      Primrec.option_some.comp (primrec₂_decodeFormStep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hrec : Primrec (fun p : Unit × List (List ℕ) =>
        Nat.casesOn (motive := fun _ => Option (List ℕ)) p.2.length (some ([] : List ℕ)) fun k =>
          some (decodeFormStep p.2 k)) :=
      Primrec.nat_casesOn hlen (Primrec.const (some [])) hstep.to₂
    exact hrec.to₂.of_eq fun _ ih => by dsimp [g]; cases ih.length <;> rfl
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => decodeFormCode n) :=
    Primrec.nat_strong_rec (fun (_ : Unit) n => decodeFormCode n) hg fun _ n => by
      cases n with
      | zero => simp [g, decodeFormCode]
      | succ k =>
        dsimp [g, decodeFormStep]
        rw [List.length_map, List.length_range]
        have hrest : (Nat.unpair k).2 < k + 1 := snd_unpair_lt_succ k
        have hq2 : (Nat.unpair ((Nat.unpair k).2 - 1)).2 < k + 1 :=
          lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) hrest
        have hr2 : (Nat.unpair ((Nat.unpair ((Nat.unpair k).2 - 1)).2 - 1)).2 < k + 1 :=
          lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) hq2
        have hr3 : (Nat.unpair ((Nat.unpair ((Nat.unpair ((Nat.unpair k).2 - 1)).2 - 1)).2 - 1)).2 <
            k + 1 :=
          lt_of_le_of_lt ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)) hr2
        rw [decodeFormCode]
        simp [List.getElem?_map, List.getElem?_range hrest,
          List.getElem?_range hq2, List.getElem?_range hr3]
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma decodeFormCode_append {k : ℕ} (φ : LRO.BoundedFormula Empty k)
    (rest : List ((Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ))) :
    decodeFormCode (Encodable.encode (φ.listEncode ++ rest)) =
      encodeBoundedFormula φ :: decodeFormCode (Encodable.encode rest) := by
  induction φ generalizing rest with
  | @falsum n =>
    simp only [BoundedFormula.listEncode, List.singleton_append, encode_list_cons]
    rw [decodeFormCode]
    simp only [Nat.unpair_pair]
    have htok : Encodable.encode (Sum.inr (Sum.inr (n + 2)) :
        (Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ)) =
        2 * (2 * (n + 2) + 1) + 1 := rfl
    rw [htok]
    have h2 : (2 * (2 * (n + 2) + 1) + 1) / 2 = 2 * (n + 2) + 1 := by omega
    have h4 : (2 * (n + 2) + 1) / 2 = n + 2 := by omega
    simp [h2, h4, encodeBoundedFormula]
  | @equal n t₁ t₂ =>
    simp only [BoundedFormula.listEncode, List.cons_append, List.nil_append, encode_list_cons]
    rw [decodeFormCode]
    simp only [Nat.unpair_pair]
    have hmod : (Encodable.encode (Sum.inl (⟨n, t₁⟩ : Σ m, LRO.Term (Empty ⊕ Fin m)) :
        (Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ))) % 2 = 0 := by
      change (2 * Encodable.encode (⟨n, t₁⟩ : Σ m, LRO.Term (Empty ⊕ Fin m))) % 2 = 0
      omega
    simp only [hmod, ↓reduceIte, Nat.succ_sub_one, Nat.unpair_pair, extractTermCode_inl]
    rfl
  | @rel n l R ts =>
    rcases R with R | R
    · exact R.elim
    · cases R with
      | le =>
        simp only [BoundedFormula.listEncode, List.finRange_succ, List.finRange_zero,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, encode_list_cons]
        rw [decodeFormCode]
        simp only [Nat.unpair_pair]
        have htok : Encodable.encode (Sum.inr (Sum.inl ⟨2, (Sum.inr orderRel.le : LRO.Relations 2)⟩) :
            (Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ)) = 5 := rfl
        rw [htok]
        simp only [show (5 % 2 = 0) ↔ False by decide, ↓reduceIte,
          show (5 / 2) % 2 = 0 by decide, Nat.succ_sub_one, Nat.unpair_pair, extractTermCode_inl]
        rfl
  | @imp n φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.listEncode, List.append_assoc, List.cons_append, encode_list_cons]
    rw [decodeFormCode]
    simp only [Nat.unpair_pair]
    have htok : Encodable.encode (Sum.inr (Sum.inr 0) :
        (Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ)) = 3 := rfl
    rw [htok]
    simp only [show (3 % 2 = 0) ↔ False by decide, ↓reduceIte, show (3 / 2) / 2 = 0 by decide]
    rw [ih₁, ih₂]
    rfl
  | @all n φ ih =>
    simp only [BoundedFormula.listEncode, List.cons_append, encode_list_cons]
    rw [decodeFormCode]
    simp only [Nat.unpair_pair]
    have htok : Encodable.encode (Sum.inr (Sum.inr 1) :
        (Σ m, LRO.Term (Empty ⊕ Fin m)) ⊕ ((Σ m, LRO.Relations m) ⊕ ℕ)) = 7 := rfl
    rw [htok]
    simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte, show (7 / 2) / 2 = 1 by decide]
    rw [ih]
    rfl

private def translateSentence (m : ℕ) : ℕ :=
  ((decodeFormCode m)[0]?).getD 0

private lemma primrec_translateSentence : Primrec translateSentence :=
  primrec₂_getElemD.comp primrec_decodeFormCode (Primrec.const 0)

private lemma translateSentence_encode (φ : LRO.Sentence) :
    translateSentence (Encodable.encode φ) = encodeSentence φ := by
  have h := decodeFormCode_append φ []
  rw [List.append_nil] at h
  change ((decodeFormCode (Encodable.encode φ.listEncode))[0]?).getD 0 = encodeSentence φ
  rw [h]
  rfl

end TarskiBridge

-- ============================================================================
-- Target theorem (verbatim statement from
-- FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem.lean)
-- ============================================================================

namespace TarskiExponentialFunctionProblem

open FirstOrder

/--
**Tarski's theorem.** The first-order theory of the real ordered field
$(\mathbb{R}, +, \cdot, -, 0, 1, \le)$ is decidable.
-/
theorem isDecidable_completeTheory_real_orderedField :
    FC.Theory.IsDecidable ((Language.ring.sum Language.order).completeTheory ℝ) := by
  have hpred := FirstOrder.OrderedRing.computablePred_realize_code_real
  obtain ⟨g, hg_comp, hg_eq⟩ := ComputablePred.computable_iff.mp hpred
  refine ⟨fun n => g (TarskiBridge.translateSentence n),
    hg_comp.comp TarskiBridge.primrec_translateSentence.to_comp, fun φ => ?_⟩
  dsimp only
  rw [TarskiBridge.translateSentence_encode φ]
  have hiff : (g (Language.encodeSentence φ) = true) ↔
      ∃ σ : (Language.ring.sum Language.order).Sentence,
        ℝ ⊨ σ ∧ Language.encodeSentence σ = Language.encodeSentence φ := by
    have h1 := congrFun hg_eq (Language.encodeSentence φ)
    simpa [Bool.decide_eq_true] using h1.symm
  rw [hiff]
  constructor
  · rintro ⟨σ, hσ, heq⟩
    have hσeq : σ = φ := Language.encodeSentence_injective heq
    subst hσeq
    exact Language.Theory.models_sentence_of_mem (Language.mem_completeTheory.mpr hσ)
  · intro hmod
    exact ⟨φ, hmod.realize_sentence ℝ, rfl⟩

#print axioms isDecidable_completeTheory_real_orderedField

end TarskiExponentialFunctionProblem
