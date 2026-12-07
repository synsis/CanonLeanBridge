import Mathlib
import Papers.arxiv_2205_03159.CH

/-!
# Bridge: Erdős Problem 1119 — Wetzel's Problem & the Continuum Hypothesis (`Erdős 1964`)

Proves two zero-PR `research solved` theorems from `FormalConjectures/ErdosProblems/1119.lean`:
1. `Erdos1119.erdos_1119.variants.erdos_wetzel` ($\aleph_1 < \mathfrak{c} \implies$ every Wetzel
   family of entire functions is countable)
2. `Erdos1119.erdos_1119.variants.erdos_wetzel_ch` ($\mathfrak{c} = \aleph_1 \implies$ there
   exists an uncountable Wetzel family of entire functions)

using `Papers.arxiv_2205_03159.erdos_wetzel_nonCH` and `Papers.arxiv_2205_03159.erdos_wetzel_CH`
from `google-deepmind/formal-papers-2022` (`arxiv/2205.03159`, Lawrence C. Paulson, *Wetzel:
Formalisation of an Undecidable Problem Linked to the Continuum Hypothesis*).
-/

open Cardinal Order
open scoped Cardinal

namespace Erdos1119

/--
Erdős's theorem [Er64g], answering a question of Wetzel: if $\mathfrak{c} > \aleph_1$,
then every family of entire functions taking only countably many distinct values at each
point $z_0 \in \mathbb{C}$ is itself countable.
-/
theorem erdos_1119.variants.erdos_wetzel (h : ℵ_ 1 < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) :
    F.Countable := by
  have hW : Papers.arxiv_2205_03159.IsWetzel F :=
    Papers.arxiv_2205_03159.isWetzel_iff_differentiable.mpr ⟨hF, fun z₀ ↦ hval z₀⟩
  have h0 : (ℵ_ 1 : Cardinal.{0}) < (𝔠 : Cardinal.{0}) := by
    rw [← Cardinal.lift_lt]
    simpa [Cardinal.lift_aleph, Cardinal.lift_continuum] using h
  exact Papers.arxiv_2205_03159.erdos_wetzel_nonCH hW h0

/--
Erdős [Er64g] also showed that the previous statement fails under the continuum
hypothesis: if $\mathfrak{c} = \aleph_1$, then there is an **uncountable** family of
entire functions taking only countably many distinct values at each point
$z_0 \in \mathbb{C}$.
-/
theorem erdos_1119.variants.erdos_wetzel_ch (h : 𝔠 = ℵ_ 1) :
    ∃ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) ∧
      (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) ∧
      ¬ F.Countable := by
  have h0 : (𝔠 : Cardinal.{0}) = (ℵ_ 1 : Cardinal.{0}) := by
    rw [← Cardinal.lift_inj]
    simpa [Cardinal.lift_aleph, Cardinal.lift_continuum] using h
  obtain ⟨F, hW, hunc⟩ := Papers.arxiv_2205_03159.erdos_wetzel_CH h0
  obtain ⟨hdiff, hval⟩ := Papers.arxiv_2205_03159.isWetzel_iff_differentiable.mp hW
  exact ⟨F, hdiff, fun z₀ ↦ hval z₀, hunc⟩

end Erdos1119

#print axioms Erdos1119.erdos_1119.variants.erdos_wetzel
#print axioms Erdos1119.erdos_1119.variants.erdos_wetzel_ch
