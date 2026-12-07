import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-!
# Formal proof of `Green26.green_26.variants.alm91`

Proves the Alon–Linial–Meshulam (1991) logarithmic bound for the Additive Basis Problem over
prime fields: for every prime $p$, there exists $k(n) = O_p(\log n)$ such that for all
sufficiently large $n$, the sum of any $k(n)$ cubes $A_j = \varphi_j(\{0,1\}^n)$
($\varphi_j \in \mathrm{GL}_n(\mathbb{F}_p)$) equals all of $\mathbb{F}_p^n$.

## Proof outline
- For $p = 2$, $\{0,1\}^n = \mathbb{F}_2^n$, so $k(n) = 1$ already covers $\mathbb{F}_2^n$.
- For an odd prime $p \ge 3$, let $\rho = \cos(\pi/p) \in (0, 1)$ and $\psi(a) = e^{2\pi i a / p}$.
  For any target $w \in \mathbb{F}_p^n$, Fourier inversion counts representations
  $w = \sum_{j=1}^k \varphi_j(\varepsilon_j)$ ($\varepsilon_j \in \{0,1\}^n$) as
  $$p^n N(w) = 2^{kn} + \sum_{\xi \neq 0} \psi(-\xi \cdot w) \prod_{j=1}^k \prod_{r=1}^n (1 + \psi(y_j(\xi)_r)),$$
  where $y_j(\xi)_r = \xi \cdot \varphi_j(e_r)$ defines a bijection $y_j : \mathbb{F}_p^n \xrightarrow{\sim} \mathbb{F}_p^n$.
  Since $|1 + \psi(a)| \le 2\rho$ for $a \ne 0$, AM-GM yields
  $$\sum_{\xi \neq 0} \prod_{j=1}^k \rho^{|\operatorname{supp}(y_j(\xi))|}
    \le \frac{1}{k} \sum_{j=1}^k \sum_{\xi \neq 0} \rho^{k |\operatorname{supp}(y_j(\xi))|}
    = (1 + (p - 1)\rho^k)^n - 1.$$
  Choosing $k(n) = \lceil (\log n + \log(p / \log 2 + 1)) / \log(1/\rho) \rceil + 1 = O_p(\log n)$
  makes $(1 + (p - 1)\rho^{k(n)})^n \le \exp(n(p-1)\rho^{k(n)}) < 2$, hence $p^n N(w) > 0$.
-/

/-- Verbatim from `FormalConjecturesForMathlib.Data.ZMod.Fp`. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

open Set Asymptotics Filter
open scoped Pointwise

namespace Green26

/-- Verbatim from `FormalConjectures/GreensOpenProblems/26.lean`. -/
def StandardCube {p : ℕ} [Fact p.Prime] (n : ℕ) : Set (𝔽 p n) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- Verbatim from `FormalConjectures/GreensOpenProblems/26.lean`. -/
def IsCube {p n : ℕ} [Fact p.Prime] (A : Set (𝔽 p n)) : Prop :=
  ∃ φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n, A = φ '' StandardCube n

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma sum_mem_finset_sum {ι α : Type*} [AddCommMonoid α]
    (s : Finset ι) (f : ι → α) (A : ι → Set α) (hf : ∀ i ∈ s, f i ∈ A i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Set.mem_singleton 0
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact Set.add_mem_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def psi (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ))

private def dot {p n : ℕ} (x y : 𝔽 p n) : ZMod p :=
  ∑ r : Fin n, x r * y r

private def boolVec {p n : ℕ} (e : Fin n → Bool) : 𝔽 p n :=
  fun r => if e r then 1 else 0

private lemma boolVec_mem_standardCube {p n : ℕ} [Fact p.Prime] (e : Fin n → Bool) :
    boolVec (p := p) e ∈ StandardCube n := by
  intro r
  dsimp only [boolVec]
  cases e r <;> simp

private lemma psi_zero {p : ℕ} : psi p 0 = 1 := by
  simp [psi]

private lemma psi_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    psi p (a + b) = psi p a * psi p b := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
  unfold psi
  rw [← Complex.exp_add]
  set q : ℕ := (a.val + b.val) / p
  have hval : ((a + b).val : ℕ) = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : a.val + b.val = p * q + (a.val + b.val) % p := (Nat.div_add_mod (a.val + b.val) p).symm
  have hdiff : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (p : ℂ) * (q : ℂ) := by
    have hC : ((a.val + b.val : ℕ) : ℂ) =
        (p : ℂ) * (q : ℂ) + (((a.val + b.val) % p : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hval]
    push_cast at hC ⊢
    linear_combination -hC
  have hexp :
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) =
        (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
         2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ)) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiff]
    push_cast
    field_simp [hp_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma psi_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ZMod p) :
    psi p (∑ i ∈ s, f i) = ∏ i ∈ s, psi p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [psi_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, psi_add, ih]

private lemma norm_psi {p : ℕ} (a : ZMod p) : ‖psi p a‖ = 1 := by
  unfold psi
  have harg : 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma psi_ne_one_of_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    psi p a ≠ 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
  have hval_lt : a.val < p := ZMod.val_lt a
  intro h
  unfold psi at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hratio : ((a.val : ℂ) / (p : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      2 * Real.pi * Complex.I * ((a.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hre := congrArg Complex.re hratio
  have hreal : (a.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hpR : ((p : ℂ)) = ((p : ℝ) : ℂ) := by norm_cast
    have haR : ((a.val : ℂ)) = ((a.val : ℝ) : ℂ) := by norm_cast
    rw [hpR, haR, ← Complex.ofReal_div] at hre
    simpa using hre
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hreal, div_lt_one (Nat.cast_pos.mpr hp_pos)]
    exact_mod_cast hval_lt
  have hgt0 : (0 : ℝ) < (k : ℝ) := by
    rw [← hreal]
    exact div_pos (Nat.cast_pos.mpr hval_pos) (Nat.cast_pos.mpr hp_pos)
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hgt0
  have hk1 : k < 1 := by exact_mod_cast hlt1
  omega

private lemma sum_psi_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ t : ZMod p, psi p (t * a) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, psi_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
  · simp only [ha, ↓reduceIte]
    have hshift : psi p a * ∑ t : ZMod p, psi p (t * a) = ∑ t : ZMod p, psi p (t * a) := by
      rw [Finset.mul_sum]
      have h1 : ∀ t : ZMod p, psi p a * psi p (t * a) = psi p ((t + 1) * a) := fun t => by
        rw [← psi_add]
        congr 1
        ring
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hsub : (psi p a - 1) * ∑ t : ZMod p, psi p (t * a) = 0 := by
      linear_combination hshift
    have hne : psi p a - 1 ≠ 0 := sub_ne_zero.mpr (psi_ne_one_of_ne_zero ha)
    exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma sum_psi_dot {p n : ℕ} [Fact p.Prime] (v : 𝔽 p n) :
    ∑ ξ : 𝔽 p n, psi p (dot ξ v) = if v = 0 then (p : ℂ) ^ n else 0 := by
  have hrew : ∀ ξ : 𝔽 p n, psi p (dot ξ v) = ∏ r : Fin n, psi p (ξ r * v r) :=
    fun ξ => psi_sum Finset.univ (fun r => ξ r * v r)
  simp_rw [hrew]
  rw [(Fintype.prod_sum (fun (r : Fin n) (t : ZMod p) => psi p (t * v r))).symm]
  simp_rw [sum_psi_mul]
  by_cases hv : v = 0
  · subst hv
    simp
  · simp only [hv, ↓reduceIte]
    have hex : ∃ r : Fin n, v r ≠ 0 := by
      by_contra! hall
      exact hv (funext hall)
    rcases hex with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

private lemma norm_one_add_psi_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a : ZMod p} (ha : a ≠ 0) :
    ‖1 + psi p a‖ ≤ 2 * Real.cos (Real.pi / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hval_pos : 1 ≤ a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
  have hval_le : a.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt a)
  set θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have h2θ : 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  have hsq : ‖1 + psi p a‖ ^ 2 = (2 * Real.cos θ) ^ 2 := by
    unfold psi
    rw [h2θ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (1 + ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I)).re =
        1 + Real.cos (2 * θ) := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have him : (1 + ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I)).im =
        Real.sin (2 * θ) := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * θ)
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    nlinarith
  have hcos_pos : 0 ≤ Real.cos (Real.pi / (p : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos hp_pos]
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
      exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hp2
  have hθ_lo : Real.pi / (p : ℝ) ≤ θ := by
    dsimp only [θ]
    have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hval_pos
    rw [div_le_div_iff_of_pos_right hp_pos]
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi - Real.pi / (p : ℝ) := by
    dsimp only [θ]
    have h1 : (a.val : ℝ) ≤ (p : ℝ) - 1 := by
      have : a.val + 1 ≤ p := by omega
      have hR : (a.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hrew : Real.pi - Real.pi / (p : ℝ) = Real.pi * ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp [ne_of_gt hp_pos]
    rw [hrew, div_le_div_iff_of_pos_right hp_pos]
    nlinarith [Real.pi_pos]
  have hpi_div_le : Real.pi / (p : ℝ) ≤ Real.pi :=
    div_le_self (le_of_lt Real.pi_pos) (by exact_mod_cast (by omega : 1 ≤ p))
  have hcos_ub : Real.cos θ ≤ Real.cos (Real.pi / (p : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, hpi_div_le⟩
      ⟨le_trans (by positivity) hθ_lo, le_trans hθ_hi (by linarith [div_pos Real.pi_pos hp_pos])⟩
      hθ_lo
  have hcos_lb : -Real.cos (Real.pi / (p : ℝ)) ≤ Real.cos θ := by
    have hsym : Real.cos (Real.pi - Real.pi / (p : ℝ)) = -Real.cos (Real.pi / (p : ℝ)) :=
      Real.cos_pi_sub _
    rw [← hsym]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨le_trans (by positivity) hθ_lo, le_trans hθ_hi (by linarith [div_pos Real.pi_pos hp_pos])⟩
      ⟨by linarith, by linarith [div_pos Real.pi_pos hp_pos]⟩
      hθ_hi
  have hsq_le : ‖1 + psi p a‖ ^ 2 ≤ (2 * Real.cos (Real.pi / (p : ℝ))) ^ 2 := by
    rw [hsq]
    nlinarith
  nlinarith [norm_nonneg (1 + psi p a)]

private lemma cube_char_sum {p n : ℕ} [Fact p.Prime] (φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n) (ξ : 𝔽 p n) :
    ∑ e : Fin n → Bool, psi p (dot ξ (φ (boolVec e))) =
      ∏ r : Fin n, (1 + psi p (dot ξ (φ (Pi.single r 1)))) := by
  have hbv : ∀ e : Fin n → Bool,
      boolVec (p := p) e = ∑ r : Fin n, (if e r then (1 : ZMod p) else 0) • Pi.single r (1 : ZMod p) := by
    intro e
    ext r
    simp only [boolVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdot : ∀ e : Fin n → Bool,
      dot ξ (φ (boolVec e)) = ∑ r : Fin n, (if e r then dot ξ (φ (Pi.single r 1)) else 0) := by
    intro e
    rw [hbv e, map_sum]
    dsimp only [dot]
    simp_rw [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul]
    cases e r <;> simp
  have hpsi : ∀ e : Fin n → Bool,
      psi p (dot ξ (φ (boolVec e))) =
        ∏ r : Fin n, (if e r then psi p (dot ξ (φ (Pi.single r 1))) else 1) := by
    intro e
    rw [hdot e, psi_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases e r <;> simp [psi_zero]
  simp_rw [hpsi]
  rw [(Fintype.prod_sum (fun (r : Fin n) (b : Bool) =>
    if b then psi p (dot ξ (φ (Pi.single r 1))) else 1)).symm]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp [add_comm]

private lemma adjoint_bijective {p n : ℕ} [Fact p.Prime] (φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n) :
    Function.Bijective (fun ξ : 𝔽 p n => fun r : Fin n => dot ξ (φ (Pi.single r 1))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro ξ₁ ξ₂ heq
  have hlin : ∀ v : 𝔽 p n, dot (ξ₁ - ξ₂) (φ v) = 0 := by
    intro v
    have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : ZMod p) := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hv, map_sum]
    dsimp only [dot]
    simp_rw [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr := congrFun heq r
    dsimp only at hr
    have hdiff : ∑ i : Fin n, (ξ₁ i - ξ₂ i) * (φ (Pi.single r 1)) i = 0 := by
      have : ∑ i : Fin n, (ξ₁ i - ξ₂ i) * (φ (Pi.single r 1)) i =
          dot ξ₁ (φ (Pi.single r 1)) - dot ξ₂ (φ (Pi.single r 1)) := by
        dsimp only [dot]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hr, sub_self]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    calc
      ∑ i : Fin n, (ξ₁ i - ξ₂ i) * (v r * (φ (Pi.single r 1)) i)
          = v r * ∑ i : Fin n, (ξ₁ i - ξ₂ i) * (φ (Pi.single r 1)) i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hdiff, mul_zero]
  ext i
  have h1 := hlin (φ.symm (Pi.single i 1))
  rw [φ.apply_symm_apply] at h1
  dsimp only [dot] at h1
  simp only [Pi.sub_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact sub_eq_zero.mp h1

private lemma prod_le_avg_pow {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∏ j : Fin k, a j ≤ (1 / (k : ℝ)) * ∑ j : Fin k, (a j) ^ k := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum_w : ∑ _j : Fin k, (1 / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ (ne_of_gt hkR)]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin k => (1 / (k : ℝ)))
    (fun j : Fin k => (a j) ^ k) (fun _ _ => by positivity) hsum_w (fun j _ => pow_nonneg (ha j) k)
  have hlhs : ∏ j : Fin k, ((a j) ^ k) ^ (1 / (k : ℝ)) = ∏ j : Fin k, a j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_natCast (a j) k, ← Real.rpow_mul (ha j),
      mul_one_div_cancel (ne_of_gt hkR), Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at ham
  exact ham

private lemma sum_rho_pow_supp {p n k : ℕ} [Fact p.Prime] (ρ : ℝ) :
    ∑ y : 𝔽 p n, ρ ^ (k * (Finset.univ.filter fun r : Fin n => y r ≠ 0).card) =
      (1 + ((p : ℝ) - 1) * ρ ^ k) ^ n := by
  have hrew : ∀ y : 𝔽 p n,
      ρ ^ (k * (Finset.univ.filter fun r : Fin n => y r ≠ 0).card) =
        ∏ r : Fin n, (if y r = 0 then (1 : ℝ) else ρ ^ k) := by
    intro y
    rw [pow_mul, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hrew]
  rw [(Fintype.prod_sum (fun (_r : Fin n) (t : ZMod p) => if t = 0 then (1 : ℝ) else ρ ^ k)).symm]
  have hinner : ∑ t : ZMod p, (if t = 0 then (1 : ℝ) else ρ ^ k) = 1 + ((p : ℝ) - 1) * ρ ^ k := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcard0 : (Finset.univ.filter (fun t : ZMod p => t = 0)).card = 1 := by
      have : Finset.univ.filter (fun t : ZMod p => t = 0) = {0} := by
        ext t; simp
      rw [this, Finset.card_singleton]
    have hcardne : (Finset.univ.filter (fun t : ZMod p => ¬ t = 0)).card = p - 1 := by
      have : Finset.univ.filter (fun t : ZMod p => ¬ t = 0) = Finset.univ.erase (0 : ZMod p) := by
        ext t; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hcard0, hcardne, one_smul, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le,
      Nat.cast_one]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_cubes_eq_univ_of_bound {p n k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hk : 0 < k)
    (hbound : (1 + ((p : ℝ) - 1) * (Real.cos (Real.pi / (p : ℝ))) ^ k) ^ n < 2)
    (A : Fin k → Set (𝔽 p n)) (hA : ∀ j, IsCube (A j)) :
    ∑ j : Fin k, A j = Set.univ := by
  classical
  choose φ hφ using hA
  set ρ : ℝ := Real.cos (Real.pi / (p : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := by
    apply Real.cos_pos_of_mem_Ioo
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    have hlt : Real.pi / (p : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) hp2
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hp_pos], hlt⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  by_contra hw
  have hne_w : ∀ ε : Fin k → Fin n → Bool,
      (∑ j : Fin k, φ j (boolVec (ε j))) - w ≠ 0 := by
    intro ε heq
    apply hw
    have hsum_eq : ∑ j : Fin k, φ j (boolVec (ε j)) = w := sub_eq_zero.mp heq
    rw [← hsum_eq]
    refine sum_mem_finset_sum Finset.univ (fun j => φ j (boolVec (ε j))) A fun j _ => ?_
    rw [hφ j]
    exact ⟨boolVec (ε j), boolVec_mem_standardCube (ε j), rfl⟩
  have hzero :
      (∑ ξ : 𝔽 p n, psi p (dot ξ (-w)) *
        ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))) = 0 := by
    have h1 : ∀ ε : Fin k → Fin n → Bool,
        ∑ ξ : 𝔽 p n, psi p (dot ξ ((∑ j : Fin k, φ j (boolVec (ε j))) - w)) = 0 := by
      intro ε
      rw [sum_psi_dot]
      simp [hne_w ε]
    have hsum0 : ∑ ε : Fin k → Fin n → Bool,
        ∑ ξ : 𝔽 p n, psi p (dot ξ ((∑ j : Fin k, φ j (boolVec (ε j))) - w)) = 0 :=
      Finset.sum_eq_zero fun ε _ => h1 ε
    rw [Finset.sum_comm] at hsum0
    rw [← hsum0]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsplit : ∀ ε : Fin k → Fin n → Bool,
        psi p (dot ξ ((∑ j : Fin k, φ j (boolVec (ε j))) - w)) =
          psi p (dot ξ (-w)) * ∏ j : Fin k, psi p (dot ξ (φ j (boolVec (ε j)))) := by
      intro ε
      have hdot_sub : dot ξ ((∑ j : Fin k, φ j (boolVec (ε j))) - w) =
          dot ξ (-w) + ∑ j : Fin k, dot ξ (φ j (boolVec (ε j))) := by
        dsimp only [dot]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.neg_apply]
        rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_sub, Finset.mul_sum]
        ring
      rw [hdot_sub, psi_add, psi_sum]
    simp_rw [hsplit]
    rw [← Finset.mul_sum, (Fintype.prod_sum (fun (j : Fin k) (e : Fin n → Bool) =>
      psi p (dot ξ (φ j (boolVec e))))).symm]
  have h0_term :
      psi p (dot (0 : 𝔽 p n) (-w)) *
        ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot (0 : 𝔽 p n) (φ j (boolVec e))) =
      ((2 : ℂ) ^ n) ^ k := by
    have hdot0 : ∀ v : 𝔽 p n, dot (0 : 𝔽 p n) v = 0 := fun v => by simp [dot]
    simp [hdot0, psi_zero, Fintype.card_bool, Fintype.card_fin]
  have hsplit0 := Finset.add_sum_erase Finset.univ
    (fun ξ : 𝔽 p n => psi p (dot ξ (-w)) *
      ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e))))
    (Finset.mem_univ (0 : 𝔽 p n))
  rw [hzero, h0_term] at hsplit0
  have hnorm_eq : (2 : ℝ) ^ (k * n) =
      ‖∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
        psi p (dot ξ (-w)) *
          ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖ := by
    have hneg : ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
        psi p (dot ξ (-w)) *
          ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e))) = -(((2 : ℂ) ^ n) ^ k) :=
      eq_neg_of_add_eq_zero_right hsplit0
    rw [hneg, norm_neg, norm_pow, norm_pow, Complex.norm_ofNat, ← pow_mul, mul_comm]
  let y : Fin k → 𝔽 p n → 𝔽 p n := fun j ξ r => dot ξ (φ j (Pi.single r 1))
  have hterm_le : ∀ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
      ‖psi p (dot ξ (-w)) *
        ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖ ≤
      (2 : ℝ) ^ (k * n) *
        ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card := by
    intro ξ _
    rw [norm_mul, norm_psi, one_mul, norm_prod]
    have hfactor : ∀ j : Fin k,
        ‖∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖ ≤
          (2 : ℝ) ^ n * ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card := by
      intro j
      rw [cube_char_sum, norm_prod]
      have hcoord : ∀ r : Fin n,
          ‖1 + psi p (y j ξ r)‖ ≤ 2 * (if y j ξ r = 0 then (1 : ℝ) else ρ) := by
        intro r
        by_cases hr : y j ξ r = 0
        · simp only [hr, ↓reduceIte, mul_one, psi_zero]
          norm_num
        · simp only [hr, ↓reduceIte]
          exact norm_one_add_psi_le hp3 hr
      have hprod_le :
          ∏ r : Fin n, ‖1 + psi p (y j ξ r)‖ ≤
            ∏ r : Fin n, (2 * (if y j ξ r = 0 then (1 : ℝ) else ρ)) :=
        finset_prod_le_prod_real _ _ _ (fun r _ => norm_nonneg _) (fun r _ => hcoord r)
      calc
        ∏ r : Fin n, ‖1 + psi p (y j ξ r)‖
            ≤ ∏ r : Fin n, (2 * (if y j ξ r = 0 then (1 : ℝ) else ρ)) := hprod_le
        _ = (∏ _r : Fin n, (2 : ℝ)) * ∏ r : Fin n, (if y j ξ r = 0 then (1 : ℝ) else ρ) :=
          Finset.prod_mul_distrib
        _ = (2 : ℝ) ^ n * ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hprod_k :
        ∏ j : Fin k, ‖∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖ ≤
          ∏ j : Fin k, ((2 : ℝ) ^ n * ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card) :=
      finset_prod_le_prod_real _ _ _ (fun j _ => norm_nonneg _) (fun j _ => hfactor j)
    calc
      ∏ j : Fin k, ‖∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖
          ≤ ∏ j : Fin k, ((2 : ℝ) ^ n * ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card) :=
        hprod_k
      _ = (∏ _j : Fin k, (2 : ℝ) ^ n) *
          ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card :=
        Finset.prod_mul_distrib
      _ = (2 : ℝ) ^ (k * n) *
          ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm n k]
  have hsum_er_le :
      ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
        ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card ≤
      (1 + ((p : ℝ) - 1) * ρ ^ k) ^ n - 1 := by
    have ham : ∀ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
        ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card ≤
          (1 / (k : ℝ)) * ∑ j : Fin k,
            ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card) := by
      intro ξ _
      have h1 := prod_le_avg_pow hk
        (fun j => ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card)
        (fun _ => pow_nonneg (le_of_lt hρ_pos) _)
      refine h1.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
    calc
      ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
          ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card
          ≤ ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
              (1 / (k : ℝ)) * ∑ j : Fin k,
                ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card) :=
        Finset.sum_le_sum ham
      _ = (1 / (k : ℝ)) * ∑ j : Fin k,
            ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
              ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / (k : ℝ)) * ∑ _j : Fin k, ((1 + ((p : ℝ) - 1) * ρ ^ k) ^ n - 1) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbij := adjoint_bijective (φ j)
        let e : 𝔽 p n ≃ 𝔽 p n := Equiv.ofBijective (y j) hbij
        have hfull :
            ∑ ξ : 𝔽 p n, ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card) =
              (1 + ((p : ℝ) - 1) * ρ ^ k) ^ n := by
          have h1 := Fintype.sum_equiv e
            (fun ξ => ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card))
            (fun z => ρ ^ (k * (Finset.univ.filter fun r : Fin n => z r ≠ 0).card))
            (fun _ => rfl)
          rw [h1, sum_rho_pow_supp]
        have hsp := Finset.add_sum_erase Finset.univ
          (fun ξ : 𝔽 p n => ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card))
          (Finset.mem_univ (0 : 𝔽 p n))
        have h0val : ρ ^ (k * (Finset.univ.filter fun r : Fin n => y j 0 r ≠ 0).card) = 1 := by
          have hy0 : ∀ r, y j 0 r = 0 := fun r => by simp [y, dot]
          simp [hy0]
        linarith
      _ = (1 + ((p : ℝ) - 1) * ρ ^ k) ^ n - 1 := by
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hkR]
  have htri :
      ‖∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
        psi p (dot ξ (-w)) *
          ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖ ≤
      (2 : ℝ) ^ (k * n) * ((1 + ((p : ℝ) - 1) * ρ ^ k) ^ n - 1) := by
    calc
      ‖∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
          psi p (dot ξ (-w)) *
            ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖
          ≤ ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
              ‖psi p (dot ξ (-w)) *
                ∏ j : Fin k, ∑ e : Fin n → Bool, psi p (dot ξ (φ j (boolVec e)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
            (2 : ℝ) ^ (k * n) *
              ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card :=
        Finset.sum_le_sum hterm_le
      _ = (2 : ℝ) ^ (k * n) *
            ∑ ξ ∈ Finset.univ.erase (0 : 𝔽 p n),
              ∏ j : Fin k, ρ ^ (Finset.univ.filter fun r : Fin n => y j ξ r ≠ 0).card := by
        rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (k * n) * ((1 + ((p : ℝ) - 1) * ρ ^ k) ^ n - 1) :=
        mul_le_mul_of_nonneg_left hsum_er_le (by positivity)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k * n) := by positivity
  rw [← hnorm_eq] at htri
  nlinarith

/--
[ALM91] showed that if 100 is replaced by $\leq c(p) \log n$ then the result is true for
$\mathbb{F}^n_p$.
-/
theorem green_26.variants.alm91 :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (k : ℕ → ℕ),
        ((fun n ↦ (k n : ℝ)) =O[atTop] fun n ↦ Real.log n) ∧
        ∀ᶠ n in atTop,
          ∀ A : Fin (k n) → Set (𝔽 p n), (∀ i, IsCube (A i)) →
          ∑ i, A i = univ := by
  intro p _
  have hpPrime : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨fun _ => 1, ?_, ?_⟩
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with n hn
      have hexp_le : Real.exp 1 ≤ (n : ℝ) :=
        (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hn)
      have hlog : 1 ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 1) hexp_le
        rwa [Real.log_exp] at this
      rw [Nat.cast_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
        abs_of_nonneg (by linarith)]
      exact hlog
    · filter_upwards with n A hA
      rcases hA 0 with ⟨φ, hφ⟩
      have hstd : StandardCube (p := 2) n = Set.univ := by
        ext x
        simp only [StandardCube, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro i
        have hlt := ZMod.val_lt (x i)
        have h01 : (x i).val = 0 ∨ (x i).val = 1 := by omega
        rcases h01 with h | h
        · exact Or.inl ((ZMod.val_eq_zero _).mp h)
        · right
          rw [← ZMod.natCast_zmod_val (x i), h, Nat.cast_one]
      have hA0 : A 0 = Set.univ := by
        rw [hφ, hstd, Set.image_univ]
        exact φ.surjective.range_eq
      simp [hA0]
  · have hp3 : 3 ≤ p := by
      have := hpPrime.two_le
      omega
    set ρ : ℝ := Real.cos (Real.pi / (p : ℝ))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hρ_pos : 0 < ρ := by
      apply Real.cos_pos_of_mem_Ioo
      have hp2' : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      have hlt : Real.pi / (p : ℝ) < Real.pi / 2 :=
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) hp2'
      exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hp_pos], hlt⟩
    have hρ_lt1 : ρ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩
        ⟨by positivity, div_le_self (le_of_lt Real.pi_pos) (by exact_mod_cast (by omega : 1 ≤ p))⟩
        (div_pos Real.pi_pos hp_pos)
    set L : ℝ := Real.log (1 / ρ)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt1)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set B : ℝ := (p : ℝ) / Real.log 2 + 1
    have hB_pos : 0 < B := by positivity
    let C₀ : ℕ := Nat.ceil (Real.log B / L) + 1
    let k : ℕ → ℕ := fun n => Nat.ceil (Real.log (n : ℝ) / L) + C₀
    refine ⟨k, ?_, ?_⟩
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1 / L + (C₀ : ℝ) + 1, ?_⟩
      filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with n hn
      have hexp_le : Real.exp 1 ≤ (n : ℝ) :=
        (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hn)
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 1) hexp_le
        rwa [Real.log_exp] at this
      have hceil_lt : (Nat.ceil (Real.log (n : ℝ) / L) : ℝ) < Real.log (n : ℝ) / L + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (k n)),
        abs_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ))]
      dsimp only [k]
      push_cast
      have hrew : Real.log (n : ℝ) / L = (1 / L) * Real.log (n : ℝ) := by ring
      nlinarith
    · filter_upwards [eventually_ge_atTop 2] with n hn A hA
      have hk_pos : 0 < k n := by dsimp only [k, C₀]; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_bound : Real.log ((n : ℝ) * B) < (k n : ℝ) * L := by
        have h1 : Real.log (n : ℝ) / L ≤ (Nat.ceil (Real.log (n : ℝ) / L) : ℝ) := Nat.le_ceil _
        have h2 : Real.log B / L ≤ (Nat.ceil (Real.log B / L) : ℝ) := Nat.le_ceil _
        have hk_gt : Real.log (n : ℝ) / L + Real.log B / L < (k n : ℝ) := by
          dsimp only [k, C₀]
          push_cast
          linarith
        have hmul := mul_lt_mul_of_pos_right hk_gt hL_pos
        rw [Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hB_pos)]
        have hrew : (Real.log (n : ℝ) / L + Real.log B / L) * L =
            Real.log (n : ℝ) + Real.log B := by
          field_simp [ne_of_gt hL_pos]
        linarith
      have hrho_pow : (n : ℝ) * ((p : ℝ) - 1) * ρ ^ (k n) < Real.log 2 := by
        have hexp_eq : ρ ^ (k n) = Real.exp (-((k n : ℝ) * L)) := by
          dsimp only [L]
          rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.rpow_natCast,
            Real.rpow_def_of_pos hρ_pos]
          ring_nf
        have hprod_lt : (n : ℝ) * B * ρ ^ (k n) < 1 := by
          rw [hexp_eq]
          have hlt : Real.exp (-((k n : ℝ) * L)) < ((n : ℝ) * B)⁻¹ := by
            calc
              Real.exp (-((k n : ℝ) * L))
                  < Real.exp (-Real.log ((n : ℝ) * B)) :=
                Real.exp_lt_exp.mpr (by linarith)
              _ = (Real.exp (Real.log ((n : ℝ) * B)))⁻¹ := Real.exp_neg _
              _ = ((n : ℝ) * B)⁻¹ := by rw [Real.exp_log (by positivity)]
          calc
            (n : ℝ) * B * Real.exp (-((k n : ℝ) * L))
                < (n : ℝ) * B * ((n : ℝ) * B)⁻¹ :=
              mul_lt_mul_of_pos_left hlt (by positivity)
            _ = 1 := mul_inv_cancel₀ (by positivity)
        have hlt_B : (p : ℝ) - 1 < B * Real.log 2 := by
          have h1 : B * Real.log 2 = (p : ℝ) + Real.log 2 := by
            dsimp only [B]
            field_simp [ne_of_gt hlog2_pos]
          linarith
        have hstep : (n : ℝ) * ((p : ℝ) - 1) * ρ ^ (k n) <
            (n : ℝ) * (B * Real.log 2) * ρ ^ (k n) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_B hn_pos) (pow_pos hρ_pos _)
        have hrew : (n : ℝ) * (B * Real.log 2) * ρ ^ (k n) =
            ((n : ℝ) * B * ρ ^ (k n)) * Real.log 2 := by ring
        rw [hrew] at hstep
        nlinarith
      have hpow_lt2 : (1 + ((p : ℝ) - 1) * ρ ^ (k n)) ^ n < 2 := by
        have h1 : 1 + ((p : ℝ) - 1) * ρ ^ (k n) ≤ Real.exp (((p : ℝ) - 1) * ρ ^ (k n)) := by
          linarith [Real.add_one_le_exp (((p : ℝ) - 1) * ρ ^ (k n))]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hnonneg : 0 ≤ 1 + ((p : ℝ) - 1) * ρ ^ (k n) := by
          have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          positivity
        calc
          (1 + ((p : ℝ) - 1) * ρ ^ (k n)) ^ n
              ≤ (Real.exp (((p : ℝ) - 1) * ρ ^ (k n))) ^ n := pow_le_pow_left₀ hnonneg h1 n
          _ = Real.exp ((n : ℝ) * (((p : ℝ) - 1) * ρ ^ (k n))) := by
            rw [← Real.exp_nat_mul]
          _ < Real.exp (Real.log 2) := by
            apply Real.exp_lt_exp.mpr
            linarith
          _ = 2 := Real.exp_log (by norm_num)
      exact sum_cubes_eq_univ_of_bound hp3 hk_pos hpow_lt2 A hA

end Green26

#print axioms Green26.green_26.variants.alm91
