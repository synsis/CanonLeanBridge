# Certified Cross-Repo Bridge: `KaplanskyDirectFiniteness` (`Wikipedia/Kaplansky.lean`)

## Target Statements (`FormalConjectures`)
- **Repository:** `google-deepmind/formal-conjectures` (SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`)
- **File:** `FormalConjectures/Wikipedia/Kaplansky.lean` (lines 205–221)
- **Declarations (ZERO open PRs in `fc_open_prs.json`):**
  1. `Kaplansky.direct_finiteness_conjecture.variants.char_two` — `@[category research solved, AMS 16 20]` — **unlinked `sorry`**
  2. `Kaplansky.direct_finiteness_conjecture` — `@[category research solved, AMS 16 20]` — **unlinked `sorry`**
- **Verbatim Statements:**
  ```lean
  theorem direct_finiteness_conjecture.variants.char_two :
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
        ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
          ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1

  theorem direct_finiteness_conjecture :
      ¬ ∀ (K : Type) [Field K] (G : Type) [Group G],
        IsDedekindFiniteMonoid (MonoidAlgebra K G)
  ```

## Upstream Certified Proof (`openai/math`)
- **Repository:** `openai/math` (SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`, Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **File:** `lean/OAI/RingTheory/DirectFiniteness/FinitelyPresented.lean` (line 32)
- **Declaration:** `OAI.KaplanskyCounterexample.finitelyPresented_counterexample`
- **Transitive Upstream Slice:** 126 OAI modules (`OAI.RingTheory.DirectFiniteness.*`), audited clean (0 `sorry`, 0 custom `axiom`, 0 `native_decide`).

## Composition Diagram
```
OpenAI Math (`OAI.KaplanskyCounterexample.finitelyPresented_counterexample`)
  ∃ K [Field K] [Fintype K] [CharP K 2], ∃ G [Group G] [Group.IsFinitelyPresented G],
    (odd torsion witness) ∧ ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1
        │
        │  fg_of_isFinitelyPresented : Group.IsFinitelyPresented G → Group.FG G
        ▼  (via FreeGroup.induction_on on the finite generating image)
FormalConjectures (`Kaplansky.direct_finiteness_conjecture.variants.char_two`)
  ∃ K [Field K] [Fintype K] [CharP K 2], ∃ G [Group G] [Group.FG G],
    ∃ a b : MonoidAlgebra K G, a * b = 1 ∧ b * a ≠ 1
        │
        │  isDedekindFiniteMonoid_iff
        ▼
FormalConjectures (`Kaplansky.direct_finiteness_conjecture`)
  ¬ ∀ (K : Type) [Field K] (G : Type) [Group G],
      IsDedekindFiniteMonoid (MonoidAlgebra K G)
```

## Our Contribution
- Audited and built the minimal 126-module upstream slice (`OAI.RingTheory.DirectFiniteness.FinitelyPresented`) against Mathlib `d13f23b7` (`v4.34.1`).
- Formalized the bridge `fg_of_isFinitelyPresented` (`Group.IsFinitelyPresented G → Group.FG G`) and closed both unlinked `sorry` declarations verbatim in standalone `Bridge_KaplanskyDirectFiniteness.lean`.

## Kernel Verification Output
Verified with Lean `v4.34.1` (`lake env lean -j 4 Bridge_KaplanskyDirectFiniteness.lean`, exit code `0`, zero warnings):
```
'LeanHarvest.KaplanskyDirectFinitenessBridge.direct_finiteness_conjecture_variants_char_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LeanHarvest.KaplanskyDirectFinitenessBridge.direct_finiteness_conjecture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
