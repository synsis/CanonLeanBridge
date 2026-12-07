# Bridge Summary: `TarskiDecidability_PaperLib` (Tarski's Theorem, 1948/1951)

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem.lean` (0 open PRs!)
- **Theorem closed**:
  - `TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField` (`@[category research solved, AMS 3 12]`, lines 65–68):
    $$((\text{Language.ring.sum Language.order}).\text{completeTheory } \mathbb{R}).\text{IsDecidable}$$
    **Tarski's Theorem**: the first-order theory of the real ordered field $(\mathbb{R}, +, \cdot, -, 0, 1, \le)$ is decidable.
- **Verbatim instances & definitions reproduced**:
  - All Gödel-encoding `Encodable` instances from `FormalConjecturesForMathlib/ModelTheory/Encoding.lean` (`sum.encodableFunctions`, `sum.encodableRelations`, `IsRelational.encodableFunctions`, `IsAlgebraic.encodableRelations`, `ring.encodableFunctions`, `order.encodableRelations`, `BoundedFormula.encodableSigma`, `BoundedFormula.encodable`).
  - All real ordered-ring `Structure` instances from `FormalConjecturesForMathlib/ModelTheory/Real.lean` (`compatibleRingReal`, `orderStructureReal`, `orderOrderedStructureReal`).
  - `Theory.IsRecursive` and `Theory.IsDecidable` from `FormalConjecturesForMathlib/ModelTheory/Decidability.lean` (placed in `namespace FC` to avoid name collision with PaperLib's `FirstOrder.Language.Theory.IsDecidable`).

## Upstream Proof (0 `sorry`, 0 custom `axiom`, 0 `@[megatheorem]`, 0 `native_decide`)
- `PaperLib.ModelTheory.Algebra.IsRealClosed.Decidability`:
  - `FirstOrder.OrderedRing.computablePred_realize_code_real`: proves unconditionally under standard Lean axioms that the set of PaperLib tree-pair Gödel codes (`FirstOrder.Language.encodeSentence σ`) of ordered-ring sentences true in `ℝ` is `ComputablePred`.

## Bridge Architecture (Primitive-Recursive Gödel-Code Translator)
```
  Encodable.encode (φ : LRO.Sentence)                 [Mathlib BoundedFormula.encoding prefix-list]
       │
       │  TarskiBridge.translateSentence : ℕ → ℕ       [proved Primrec via Primrec.nat_strong_rec!]
       │    • decodeTermCode : ℕ → List ℕ  (reconstructs encodeTerm from Term.listEncode)
       │    • decodeFormCode : ℕ → List ℕ  (reconstructs encodeBoundedFormula from BoundedFormula.listEncode)
       ▼
  FirstOrder.Language.encodeSentence φ                [PaperLib tree-pair Gödel code]
       │
       │  FirstOrder.OrderedRing.computablePred_realize_code_real
       ▼
  g (translateSentence (Encodable.encode φ)) = true  ↔  ℝ ⊨ φ  ↔  completeTheory ℝ ⊨ᵇ φ
```

## Verification (`leanprover/lean4:v4.36.0`)
Command:
```bash
PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean -j 1 Bridge_TarskiDecidability.lean
```
Result: **exit code 0, zero warnings**.
```
'TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
