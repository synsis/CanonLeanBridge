import OAI.LinearAlgebra.Barker.Main

/-!
# Certified Cross-Repo Bridge: Closure of FormalConjectures `BarkerSequence` (Even Case)

Target statement (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean`, lines 48–77,
tagged `@[category research solved, AMS 5 11 94]`, unlinked `sorry`):

  def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
    (List.zipWith (· * ·) a (a.drop k)).sum

  def IsBarkerSequence (a : List ℤ) : Prop :=
    (∀ x ∈ a, x = 1 ∨ x = -1) ∧
      ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

  theorem barker_conjecture.variants.even (a : List ℤ) (hpos : 0 < a.length)
      (heven : Even a.length) (ha : IsBarkerSequence a) : a.length = 2 ∨ a.length = 4

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/LinearAlgebra/Barker/Main.lean`, line 64, backed by
`OAI.CirculantHadamard.exists_iff_order_one_or_four`):

  OAI.CirculantHadamard.Barker.even_length_eq_two_or_four :
    ∀ {n : ℕ} (h : Fin n → ℤ), 0 < n → Even n →
      OAI.CirculantHadamard.Barker.IsBarker h → n = 2 ∨ n = 4

## Bridge Provided Here

Transports FormalConjectures' `List ℤ` representation (`List.zipWith (· * ·) a (a.drop k)`)
to OpenAI's indexed `Fin n → ℤ` sum representation (`∑ j : Fin (n - k), h j * h (j + k)`).
-/

namespace LeanHarvest.BarkerSequenceEvenBridge

open OAI.CirculantHadamard

/-! ### Verbatim target definitions from `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean` -/

/-- The aperiodic autocorrelation $C_k(a)=\sum_i a_i a_{i+k}$. -/
def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
  (List.zipWith (· * ·) a (a.drop k)).sum

/-- A Barker sequence has `±1` entries and nontrivial autocorrelations of magnitude at most one. -/
def IsBarkerSequence (a : List ℤ) : Prop :=
  (∀ x ∈ a, x = 1 ∨ x = -1) ∧
    ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

/-! ### Representation transport: `List ℤ` (`zipWith`/`drop`) ↔ `Fin n → ℤ` (`Finset.sum`) -/

lemma aperiodicAutocorrelation_eq_oai (a : List ℤ) (k : ℕ) :
    aperiodicAutocorrelation a k =
      Barker.aperiodic (fun i : Fin a.length => a[i]) k := by
  unfold aperiodicAutocorrelation Barker.aperiodic
  have hlist :
      List.zipWith (· * ·) a (a.drop k) =
        List.ofFn (fun j : Fin (a.length - k) =>
          a[j.val]'(by omega) * a[j.val + k]'(by omega)) := by
    apply List.ext_getElem
    · simp only [List.length_zipWith, List.length_drop, List.length_ofFn]
      omega
    · intro i hi1 hi2
      simp only [List.getElem_zipWith, List.getElem_drop, List.getElem_ofFn]
      congr 2
      omega
  rw [hlist, List.sum_ofFn]
  rfl

lemma isBarker_of_isBarkerSequence (a : List ℤ) (ha : IsBarkerSequence a) :
    Barker.IsBarker (fun i : Fin a.length => a[i]) := by
  refine ⟨?_, ?_⟩
  · intro j
    exact ha.1 a[j] (List.getElem_mem j.isLt)
  · intro k hkpos hklt
    rw [← aperiodicAutocorrelation_eq_oai a k]
    exact ha.2 k hkpos hklt

/-! ### Certified Closure of `barker_conjecture.variants.even` -/

/-- Verbatim statement of `Arxiv.«2104.00502».barker_conjecture.variants.even`
from `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean` (unlinked `sorry`). -/
theorem barker_conjecture_variants_even (a : List ℤ) (hpos : 0 < a.length)
    (heven : Even a.length) (ha : IsBarkerSequence a) :
    a.length = 2 ∨ a.length = 4 :=
  Barker.even_length_eq_two_or_four (fun i : Fin a.length => a[i])
    hpos heven (isBarker_of_isBarkerSequence a ha)

#print axioms barker_conjecture_variants_even

end LeanHarvest.BarkerSequenceEvenBridge
