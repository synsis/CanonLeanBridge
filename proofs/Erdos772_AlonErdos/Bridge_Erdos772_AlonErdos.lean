/-
Verified Lean 4 bridge for FormalConjectures/ErdosProblems/772.lean
(`Erdos772.erdos_772.variants.alon_erdos`, Alon–Erdős 1985: `H_k(n) ≫_k n^{2/3}`).

Upstream formalization:
  google-deepmind/formal-papers-2021 :: arxiv/2103.13066
  (Oliver Roche-Newton and Audie Warren, "Additive and multiplicative Sidon sets",
  arXiv:2103.13066v1)
  Specifically `Papers.arxiv_2103_13066.maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy`:
  for every nonempty finite `A ⊆ ℝ`, `(3 / 8) * (#A)^(4/3) / E[A]^(1/3) ≤ A.maxAddSidonCard`.

Bridge proof:
  For any `A : Finset ℕ` with `#A = n ≥ 1` and `∀ m, sumRep (A : Set ℕ) m ≤ k`,
  counting additive quadruples fiberwise over `(a, b) ∈ A ×ˢ A` yields
  `E[A.image (Nat.cast : ℕ → ℝ)] ≤ k * n^2`. Applying
  `maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy` gives a Sidon subset of `A`
  of size at least `(3 / 8 / k^(1/3)) * n^(2/3)`.
-/

import Papers.arxiv_2103_13066.ProbabilisticSidonBounds
import Mathlib.Algebra.Group.Indicator
import Mathlib.Order.Lattice.Nat

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

open scoped Classical in
lemma sumRep_eq_card_filter (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
  simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
  have hterm : ∀ p ∈ antidiagonal n,
      (if p.2 ∈ A then if p.1 ∈ A then (1 : ℕ) else 0 else 0) =
      if p.1 ∈ A ∧ p.2 ∈ A then 1 else 0 := by
    intro p _
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]

end AdditiveCombinatorics

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos772

open Filter Real AdditiveCombinatorics Finset
open scoped Combinatorics.Additive

/-- $H_k(n)$ is the maximal $r$ such that if $A\subset\mathbb{N}$ has $\lvert A\rvert=n$ and
$\| 1_A\ast 1_A\|_\infty \leq k$ then $A$ contains a Sidon set of size at least $r$. -/
noncomputable def H (k n : ℕ) : ℕ :=
  sSup {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card}

private lemma addEnergy_image_natCast_le (A : Finset ℕ) (k : ℕ)
    (hrep : ∀ m, sumRep (A : Set ℕ) m ≤ k) :
    E[A.image (Nat.cast : ℕ → ℝ)] ≤ k * A.card ^ 2 := by
  classical
  set AR : Finset ℝ := A.image (Nat.cast : ℕ → ℝ)
  have heq : E[AR] =
      ∑ p ∈ A ×ˢ A, ((A ×ˢ A).filter fun q => q.1 + q.2 = p.1 + p.2).card := by
    rw [Finset.addEnergy_eq_card_filter]
    let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun x => (((x.1.1 : ℝ), (x.1.2 : ℝ)), ((x.2.1 : ℝ), (x.2.2 : ℝ)))
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h11 : x.1.1 = y.1.1 := Nat.cast_injective (congrArg (fun z => z.1.1) hxy)
      have h12 : x.1.2 = y.1.2 := Nat.cast_injective (congrArg (fun z => z.1.2) hxy)
      have h21 : x.2.1 = y.2.1 := Nat.cast_injective (congrArg (fun z => z.2.1) hxy)
      have h22 : x.2.2 = y.2.2 := Nat.cast_injective (congrArg (fun z => z.2.2) hxy)
      cases x with | mk x1 x2 =>
      cases y with | mk y1 y2 =>
      cases x1; cases x2; cases y1; cases y2
      simp_all
    have himg :
        (((AR ×ˢ AR) ×ˢ (AR ×ˢ AR)).filter fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2) =
          (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2).image f := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, AR, f]
      constructor
      · rintro ⟨⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, ⟨⟨c', hc', rfl⟩, ⟨d', hd', rfl⟩⟩⟩, hsum⟩
        have hnat : a' + b' = c' + d' := by exact_mod_cast hsum
        exact ⟨((a', b'), (c', d')), ⟨⟨⟨ha', hb'⟩, ⟨hc', hd'⟩⟩, hnat⟩, rfl⟩
      · rintro ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, ⟨⟨⟨ha', hb'⟩, ⟨hc', hd'⟩⟩, hnat⟩, heq'⟩
        rcases Prod.mk.inj heq' with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, ⟨⟨c', hc', rfl⟩, ⟨d', hd', rfl⟩⟩⟩,
          by exact_mod_cast hnat⟩
    rw [himg, Finset.card_image_of_injective _ hf_inj]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [eq_comm]
  rw [heq]
  have hfiber : ∀ p ∈ A ×ˢ A, ((A ×ˢ A).filter fun q => q.1 + q.2 = p.1 + p.2).card ≤ k := by
    intro p _
    have hsub : ((A ×ˢ A).filter fun q => q.1 + q.2 = p.1 + p.2) ⊆
        (antidiagonal (p.1 + p.2)).filter (fun q : ℕ × ℕ => q.1 ∈ (A : Set ℕ) ∧ q.2 ∈ (A : Set ℕ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqprod, hqsum⟩
      rcases Finset.mem_product.mp hqprod with ⟨hq1, hq2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hqsum, hq1, hq2⟩
    have hle := Finset.card_le_card hsub
    have hsr := sumRep_eq_card_filter (A : Set ℕ) (p.1 + p.2)
    have hle' : ((antidiagonal (p.1 + p.2)).filter
        (fun q : ℕ × ℕ => q.1 ∈ (A : Set ℕ) ∧ q.2 ∈ (A : Set ℕ))).card = sumRep (A : Set ℕ) (p.1 + p.2) := by
      convert hsr.symm
    exact le_trans (hle.trans_eq hle') (hrep (p.1 + p.2))
  calc
    ∑ p ∈ A ×ˢ A, ((A ×ˢ A).filter fun q => q.1 + q.2 = p.1 + p.2).card
        ≤ ∑ _p ∈ A ×ˢ A, k := Finset.sum_le_sum hfiber
    _ = (A ×ˢ A).card * k := by simp
    _ = k * A.card ^ 2 := by rw [Finset.card_product, sq, mul_comm]

/-- Alon and Erdős [AlEr85] proved that $H_k(n) \gg_k n^{2/3}$. -/
theorem erdos_772.variants.alon_erdos (k : ℕ) (hk : 1 ≤ k) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ H k n := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (3 / 8 : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set r : ℕ := ⌈c * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
  have hr_le_n : r ≤ n := by
    apply Nat.ceil_le.mpr
    have hk_ge_1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
    have hc_le : c ≤ 3 / 8 := by
      dsimp only [c]
      exact div_le_self (by norm_num) hk_ge_1
    have hn_rpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    have hmul : c * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 / 8 : ℝ) * (n : ℝ) :=
      mul_le_mul hc_le hn_rpow_le (by positivity) (by norm_num)
    linarith
  have hr_mem : r ∈ {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
      ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card} := by
    refine ⟨hr_le_n, fun A hAcard hrep => ?_⟩
    set AR : Finset ℝ := A.image (Nat.cast : ℕ → ℝ)
    have hAR_card : AR.card = n := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, hAcard]
    have hAR_ne : AR.Nonempty := Finset.card_pos.mp (by omega)
    have hE_le : (E[AR] : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
      have hnat := addEnergy_image_natCast_le A k hrep
      rw [hAcard] at hnat
      exact_mod_cast hnat
    have hE_pos : (0 : ℝ) < (E[AR] : ℝ) := by
      exact_mod_cast Finset.addEnergy_self_pos hAR_ne
    have hE_rpow_le : (E[AR] : ℝ) ^ ((1 : ℝ) / 3) ≤
        (k : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow hE_pos.le hE_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow hk_pos.le (sq_nonneg (n : ℝ)),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
      exact h1
    have hsid_bound := Papers.arxiv_2103_13066.maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy hAR_ne
    rw [hAR_card] at hsid_bound
    have hcrpow_le : c * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (AR.maxAddSidonCard : ℝ) := by
      have hstep : c * (n : ℝ) ^ ((2 : ℝ) / 3) =
          (3 / 8 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) /
            ((k : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
        dsimp only [c]
        have hsplit : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add hn_pos]
          norm_num
        rw [hsplit]
        have hne1 : (k : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        have hne2 : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hne1, hne2]
      rw [hstep]
      have hdiv :
          (3 / 8 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) /
            ((k : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
          (3 / 8 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) / (E[AR] : ℝ) ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hE_pos _) hE_rpow_le
      exact le_trans hdiv hsid_bound
    obtain ⟨BR, hBR_sub, hBR_sid, hBR_card⟩ := Finset.exists_subset_isAddSidon_card_eq AR
    let S : Finset ℕ := A.filter fun a => (a : ℝ) ∈ BR
    have hS_sub : S ⊆ A := Finset.filter_subset _ _
    have hS_img : S.image (Nat.cast : ℕ → ℝ) = BR := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, S]
      constructor
      · rintro ⟨a, ⟨_, haBR⟩, rfl⟩; exact haBR
      · intro hxBR
        rcases Finset.mem_image.mp (hBR_sub hxBR) with ⟨a, haA, rfl⟩
        exact ⟨a, ⟨haA, hxBR⟩, rfl⟩
    have hS_card : S.card = AR.maxAddSidonCard := by
      have h1 := Finset.card_image_of_injective S (Nat.cast_injective (R := ℝ))
      rw [hS_img, hBR_card] at h1
      exact h1.symm
    have hS_sid : IsSidon (S : Set ℕ) := by
      intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      have hi₁' : (i₁ : ℝ) ∈ (BR : Set ℝ) := by
        simpa [S] using (Finset.mem_filter.mp hi₁).2
      have hj₁' : (j₁ : ℝ) ∈ (BR : Set ℝ) := by
        simpa [S] using (Finset.mem_filter.mp hj₁).2
      have hi₂' : (i₂ : ℝ) ∈ (BR : Set ℝ) := by
        simpa [S] using (Finset.mem_filter.mp hi₂).2
      have hj₂' : (j₂ : ℝ) ∈ (BR : Set ℝ) := by
        simpa [S] using (Finset.mem_filter.mp hj₂).2
      have hsumR : (i₁ : ℝ) + (i₂ : ℝ) = (j₁ : ℝ) + (j₂ : ℝ) := by exact_mod_cast hsum
      rcases hBR_sid hi₁' hi₂' hj₁' hj₂' hsumR with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
      · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
    refine ⟨S, hS_sub, hS_sid, ?_⟩
    rw [hS_card]
    exact Nat.ceil_le.mpr hcrpow_le
  have hbdd : BddAbove {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
      ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card} :=
    ⟨n, fun _ hx => hx.1⟩
  have hr_le_H : r ≤ H k n := le_csSup hbdd hr_mem
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast hr_le_H)

end Erdos772

#print axioms Erdos772.erdos_772.variants.alon_erdos
