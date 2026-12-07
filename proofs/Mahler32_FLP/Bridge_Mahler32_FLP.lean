import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Formal proof of `Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington`

Proves the theorem of Flatto, Lagarias and Pollington (1995): for coprime integers $1 < q < p$,
$$\Omega(p/q) = \inf_{\theta > 0}
  \left(\limsup_{n \to \infty} \{\theta (p/q)^n\} - \liminf_{n \to \infty} \{\theta (p/q)^n\}\right)
  \ge \frac{1}{p}.$$

## Proof outline
Assume for contradiction that for some $\theta > 0$, $\limsup r_n - \liminf r_n < 1/p$, where
$x_n = \theta (p/q)^n = k_n + r_n$ with $k_n = \lfloor x_n \rfloor$ and $r_n = \{x_n\}$.
Choose $a < b$ with $b - a < 1/p$ such that $r_n \in [a, b]$ for all $n \ge N$.
1. The integer sequence $c_n = q k_{n+1} - p k_n = p r_n - q r_{n+1}$ lies in $[pa - qb, pb - qa]$,
   an interval of length $(p + q)(b - a) < 2$, so $c_n \in \{c_0, c_0 + 1\}$ for all $n \ge N$.
2. Thus $r_{n+1} = f_{w_n}(r_n)$ follows an injective piecewise-affine expanding map of slope
   $p/q > 1$ on two disjoint intervals $A_0 < B_0$ with a positive output gap
   $g_0 = f_A(a_1) - f_B(b_2) \ge (1 - p(b - a))/q > 0$ satisfying $f_B(B_0) < f_A(A_0)$.
3. **Rauzy-style first-return induction:** At each step where the gap $(f_B(b_2), f_A(a_1))$ cuts
   one of the two intervals, passing to the first-return sequence on the uncut interval plus the
   outer piece of the cut interval preserves all invariants while multiplying the gap by at least
   $p/q > 1$ without increasing the total span $b_2 - a_1$. Thus the induction terminates in
   finitely many steps, forcing $w_n$ (hence $c_n$) to be eventually periodic.
4. **Arithmetic contradiction:** Eventual periodicity $c_{n+T} = c_n$ ($T \ge 1$) yields
   $q^T k_{M + (m+1)T} - p^T k_{M + mT} = C_T$ for all $m \ge 0$. Shifting by $C_T$ gives
   $(q^T)^m u_m = (p^T)^m u_0$ where $u_m = (p^T - q^T) k_{M+mT} + C_T$. Since $\gcd(p, q) = 1$
   and $q^T \ge 2$, $(q^T)^m \mid u_0$ for all $m$, forcing $u_0 = 0$ and $k_{M+mT}$ constant,
   contradicting $\theta (p/q)^n \to \infty$.
-/

open Filter

namespace Mahler32

/-- Verbatim from `FormalConjectures/Wikipedia/Mahler32.lean`. -/
noncomputable def Ω (α : ℝ) : ℝ :=
  sInf {Filter.atTop.limsup (fun n ↦ Int.fract (θ * α ^ n))
    - Filter.atTop.liminf (fun n ↦ Int.fract (θ * α ^ n)) | (θ : ℝ) (_ : 0 < θ)}

private def EventuallyPeriodic {α : Type*} (w : ℕ → α) : Prop :=
  ∃ M T : ℕ, 0 < T ∧ ∀ n ≥ M, w (n + T) = w n

/-- Lifting eventual periodicity across a step-1 / step-2 return-time sequence `t`. -/
private lemma eventuallyPeriodic_of_return (w : ℕ → Bool) (keep : Bool)
    (hstep : ∀ n, w n = !keep → w (n + 1) = keep)
    (t : ℕ → ℕ)
    (ht_step : ∀ m, t (m + 1) = if w (t m) = keep then t m + 1 else t m + 2)
    (hper : EventuallyPeriodic (fun m => w (t m))) :
    EventuallyPeriodic w := by
  rcases hper with ⟨M', T', hT'_pos, hT'⟩
  dsimp only at hT'
  have ht_mono : ∀ m, t m < t (m + 1) := by
    intro m
    rw [ht_step m]
    split_ifs <;> omega
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ ht_mono
  let T : ℕ := t (M' + T') - t M'
  have hT_pos : 0 < T := by
    have : t M' < t (M' + T') := ht_strict (by omega)
    omega
  have ht_shift : ∀ m ≥ M', t (m + T') = t m + T := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero =>
      simp only [add_zero, T]
      have : t M' ≤ t (M' + T') := le_of_lt (ht_strict (by omega))
      omega
    | succ d ih =>
      have h1 : M' + (d + 1) + T' = (M' + d + T') + 1 := by omega
      have h2 : M' + (d + 1) = (M' + d) + 1 := by omega
      rw [h1, h2, ht_step (M' + d + T'), ht_step (M' + d), hT' (M' + d) (by omega), ih]
      split_ifs <;> omega
  have hcover : ∀ n ≥ t M', ∃ m ≥ M',
      n = t m ∨ (n = t m + 1 ∧ w (t m) = !keep) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d with
    | zero => exact ⟨M', le_rfl, Or.inl (by omega)⟩
    | succ d ih =>
      rcases ih with ⟨m, hm, hcase | ⟨heq, hnot⟩⟩
      · by_cases hw : w (t m) = keep
        · refine ⟨m + 1, by omega, Or.inl ?_⟩
          have := ht_step m
          simp only [hw, ↓reduceIte] at this
          omega
        · have hne : w (t m) = !keep := by cases hk : keep <;> cases hwm : w (t m) <;> simp_all
          exact ⟨m, hm, Or.inr ⟨by omega, hne⟩⟩
      · refine ⟨m + 1, by omega, Or.inl ?_⟩
        have hne : w (t m) ≠ keep := by cases hk : keep <;> simp_all
        have := ht_step m
        simp only [hne, ↓reduceIte] at this
        omega
  refine ⟨t M', T, hT_pos, fun n hn => ?_⟩
  rcases hcover n hn with ⟨m, hm, rfl | ⟨rfl, hnot⟩⟩
  · rw [← ht_shift m hm]
    exact hT' m hm
  · have h1 : t m + 1 + T = t (m + T') + 1 := by
      have := ht_shift m hm
      omega
    rw [h1]
    have hnot' : w (t (m + T')) = !keep := by rw [hT' m hm, hnot]
    rw [hstep (t (m + T')) hnot', hstep (t m) hnot]

/-- Recursive return-time sequence skipping indices immediately after `!keep`. -/
private def returnTime (w : ℕ → Bool) (keep : Bool) (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | m + 1 =>
    let k := returnTime w keep n₀ m
    if w k = keep then k + 1 else k + 2

/-- If either output image lies strictly outside `[a₁, b₂]`, then `w` is constant. -/
private lemma eventuallyPeriodic_of_outside (a₁ a₂ b₁ b₂ lA μA lB μB : ℝ)
    (s : ℕ → ℝ) (w : ℕ → Bool)
    (ha : a₁ ≤ a₂) (hab : a₂ < b₁) (hb : b₁ ≤ b₂)
    (hlA : 0 ≤ lA) (hlB : 0 ≤ lB)
    (horb : ∀ n, if w n = false then a₁ ≤ s n ∧ s n ≤ a₂ ∧ s (n + 1) = lA * s n + μA
          else b₁ ≤ s n ∧ s n ≤ b₂ ∧ s (n + 1) = lB * s n + μB)
    (hout : lB * b₂ + μB < a₁ ∨ b₂ < lA * a₁ + μA) :
    EventuallyPeriodic w := by
  rcases hout with hL | hR
  · refine ⟨0, 1, Nat.zero_lt_one, fun n _ => ?_⟩
    have hfalse : ∀ m, w m = false := by
      intro m
      by_contra hwm
      have hwt : w m = true := by cases h : w m <;> simp_all
      have hm := horb m
      simp only [hwt, Bool.true_eq_false, ↓reduceIte] at hm
      have hm1 := horb (m + 1)
      have hs_ge : a₁ ≤ s (m + 1) := by
        split_ifs at hm1 <;> linarith
      have hs_le : s (m + 1) ≤ lB * b₂ + μB := by
        rw [hm.2.2]
        nlinarith [hm.2.1]
      linarith
    rw [hfalse (n + 1), hfalse n]
  · refine ⟨0, 1, Nat.zero_lt_one, fun n _ => ?_⟩
    have htrue : ∀ m, w m = true := by
      intro m
      by_contra hwm
      have hwf : w m = false := by cases h : w m <;> simp_all
      have hm := horb m
      simp only [hwf, ↓reduceIte] at hm
      have hm1 := horb (m + 1)
      have hs_le : s (m + 1) ≤ b₂ := by
        split_ifs at hm1 <;> linarith
      have hs_ge : lA * a₁ + μA ≤ s (m + 1) := by
        rw [hm.2.2]
        nlinarith [hm.1]
      linarith
    rw [htrue (n + 1), htrue n]

/-- Core Rauzy-induction theorem: any infinite orbit of a two-branch injective expanding affine
interval map with a positive output gap has an eventually periodic symbolic itinerary. -/
private lemma rauzy_eventuallyPeriodic (α : ℝ) (hα : 1 < α) :
    ∀ (K : ℕ) (a₁ a₂ b₁ b₂ lA μA lB μB : ℝ) (s : ℕ → ℝ) (w : ℕ → Bool),
      a₁ ≤ a₂ → a₂ < b₁ → b₁ ≤ b₂ →
      α ≤ lA → α ≤ lB →
      0 < (lA * a₁ + μA) - (lB * b₂ + μB) →
      b₂ - a₁ < ((lA * a₁ + μA) - (lB * b₂ + μB)) * α ^ K →
      (∀ n, if w n = false then a₁ ≤ s n ∧ s n ≤ a₂ ∧ s (n + 1) = lA * s n + μA
            else b₁ ≤ s n ∧ s n ≤ b₂ ∧ s (n + 1) = lB * s n + μB) →
      EventuallyPeriodic w := by
  intro K
  induction K with
  | zero =>
    intro a₁ a₂ b₁ b₂ lA μA lB μB s w ha hab hb hlA hlB hg hspan horb
    simp only [pow_zero, mul_one] at hspan
    have hout : lB * b₂ + μB < a₁ ∨ b₂ < lA * a₁ + μA := by
      by_contra! h
      linarith
    exact eventuallyPeriodic_of_outside a₁ a₂ b₁ b₂ lA μA lB μB s w ha hab hb
      (by linarith) (by linarith) horb hout
  | succ K ih =>
    intro a₁ a₂ b₁ b₂ lA μA lB μB s w ha hab hb hlA hlB hg hspan horb
    set xL : ℝ := lB * b₂ + μB
    set xR : ℝ := lA * a₁ + μA
    have hlA_pos : 0 < lA := by linarith
    have hlB_pos : 0 < lB := by linarith
    by_cases hout : xL < a₁ ∨ b₂ < xR
    · exact eventuallyPeriodic_of_outside a₁ a₂ b₁ b₂ lA μA lB μB s w ha hab hb
        (by linarith) (by linarith) horb hout
    · push Not at hout
      rcases hout with ⟨ha_le_xL, hxR_le_b₂⟩
      have hsucc_bound : ∀ n, (w n = false → xR ≤ s (n + 1)) ∧ (w n = true → s (n + 1) ≤ xL) := by
        intro n
        have hn := horb n
        constructor
        · intro hwf
          simp only [hwf, ↓reduceIte] at hn
          rw [hn.2.2]
          nlinarith [hn.1]
        · intro hwt
          simp only [hwt, Bool.true_eq_false, ↓reduceIte] at hn
          rw [hn.2.2]
          nlinarith [hn.2.1]
      -- Case 1: `a₂ < xR ∧ xL < b₁` ⇒ alternating period 2.
      by_cases h1 : a₂ < xR ∧ xL < b₁
      · rcases h1 with ⟨haR, hLb⟩
        have halt : ∀ n, w (n + 1) = !w n := by
          intro n
          cases hwn : w n
          · have hge : xR ≤ s (n + 1) := (hsucc_bound n).1 hwn
            have hn1 := horb (n + 1)
            cases hwn1 : w (n + 1)
            · simp only [hwn1, ↓reduceIte] at hn1; linarith
            · rfl
          · have hle : s (n + 1) ≤ xL := (hsucc_bound n).2 hwn
            have hn1 := horb (n + 1)
            cases hwn1 : w (n + 1)
            · rfl
            · simp only [hwn1, Bool.true_eq_false, ↓reduceIte] at hn1; linarith
        refine ⟨0, 2, by norm_num, fun n _ => ?_⟩
        rw [show n + 2 = (n + 1) + 1 by omega, halt (n + 1), halt n, Bool.not_not]
      · have hcut : xR ≤ a₂ ∨ b₁ ≤ xL := by
          by_contra! h
          exact h1 ⟨h.1, h.2⟩
        rcases hcut with hLeft | hRight
        · -- Left cut: `a₁ ≤ xL < xR ≤ a₂ < b₁ ≤ b₂`, so `w n = true → w (n + 1) = false`.
          have hstep : ∀ n, w n = true → w (n + 1) = false := by
            intro n hwt
            have hle : s (n + 1) ≤ xL := (hsucc_bound n).2 hwt
            have hn1 := horb (n + 1)
            cases hwn1 : w (n + 1)
            · rfl
            · simp only [hwn1, Bool.true_eq_false, ↓reduceIte] at hn1; linarith
          let n₀ : ℕ := if w 0 = false then 1 else 2
          have hn₀_prev : 1 ≤ n₀ ∧ w (n₀ - 1) = false := by
            dsimp only [n₀]
            cases hw0 : w 0
            · simp [hw0]
            · simp only [Bool.true_eq_false, ↓reduceIte]
              exact ⟨by omega, hstep 0 hw0⟩
          let t : ℕ → ℕ := returnTime w false n₀
          have ht_step : ∀ m, t (m + 1) = if w (t m) = false then t m + 1 else t m + 2 :=
            fun _ => rfl
          have ht_prev : ∀ m, 1 ≤ t m ∧ w (t m - 1) = false := by
            intro m
            induction m with
            | zero => exact hn₀_prev
            | succ m ihm =>
              rw [ht_step m]
              split_ifs with hwf
              · exact ⟨by omega, by simpa using hwf⟩
              · have hwt : w (t m) = true := by cases h : w (t m) <;> simp_all
                exact ⟨by omega, by simpa using hstep (t m) hwt⟩
          let s' : ℕ → ℝ := fun m => s (t m)
          let w' : ℕ → Bool := fun m => w (t m)
          let lB' : ℝ := lA * lB
          let μB' : ℝ := lA * μB + μA
          have hlB' : α ≤ lB' := by dsimp only [lB']; nlinarith
          have hg' : 0 < (lA * xR + μA) - (lB' * b₂ + μB') := by
            have heq : (lA * xR + μA) - (lB' * b₂ + μB') = lA * (xR - xL) := by
              dsimp only [lB', μB', xL, xR]; ring
            rw [heq]
            exact mul_pos hlA_pos hg
          have hspan' : b₂ - xR < ((lA * xR + μA) - (lB' * b₂ + μB')) * α ^ K := by
            have heq : (lA * xR + μA) - (lB' * b₂ + μB') = lA * (xR - xL) := by
              dsimp only [lB', μB', xL, xR]; ring
            rw [heq]
            have hα_pow_pos : 0 < α ^ K := pow_pos (by linarith) K
            calc
              b₂ - xR ≤ b₂ - a₁ := by linarith
              _ < (xR - xL) * α ^ (K + 1) := hspan
              _ = (α * (xR - xL)) * α ^ K := by rw [pow_succ]; ring
              _ ≤ (lA * (xR - xL)) * α ^ K :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlA (le_of_lt hg))
                  (le_of_lt hα_pow_pos)
          have horb' : ∀ m, if w' m = false then xR ≤ s' m ∧ s' m ≤ a₂ ∧ s' (m + 1) = lA * s' m + μA
              else b₁ ≤ s' m ∧ s' m ≤ b₂ ∧ s' (m + 1) = lB' * s' m + μB' := by
            intro m
            dsimp only [s', w']
            have hm := horb (t m)
            by_cases hwf : w (t m) = false
            · simp only [hwf, ↓reduceIte] at hm ⊢
              have hprev := ht_prev m
              have hs_ge : xR ≤ s (t m) := by
                have h1 := (hsucc_bound (t m - 1)).1 hprev.2
                rwa [Nat.sub_add_cancel hprev.1] at h1
              have ht1 : t (m + 1) = t m + 1 := by rw [ht_step m]; simp [hwf]
              rw [ht1]
              exact ⟨hs_ge, hm.2.1, hm.2.2⟩
            · simp only [hwf] at hm ⊢
              have hwt : w (t m) = true := by cases h : w (t m) <;> simp_all
              have hnext_f : w (t m + 1) = false := hstep (t m) hwt
              have hm1 := horb (t m + 1)
              simp only [hnext_f, ↓reduceIte] at hm1
              have ht1 : t (m + 1) = t m + 2 := by rw [ht_step m]; simp [hwf]
              rw [ht1, show t m + 2 = (t m + 1) + 1 by omega, hm1.2.2, hm.2.2]
              refine ⟨hm.1, hm.2.1, ?_⟩
              dsimp only [lB', μB']; ring
          have hper' := ih xR a₂ b₁ b₂ lA μA lB' μB' s' w' hLeft hab hb hlA hlB' hg' hspan' horb'
          exact eventuallyPeriodic_of_return w false (by simpa using hstep) t ht_step hper'
        · -- Right cut: `a₁ ≤ a₂ < b₁ ≤ xL < xR ≤ b₂`, so `w n = false → w (n + 1) = true`.
          have hstep : ∀ n, w n = false → w (n + 1) = true := by
            intro n hwf
            have hge : xR ≤ s (n + 1) := (hsucc_bound n).1 hwf
            have hn1 := horb (n + 1)
            cases hwn1 : w (n + 1)
            · simp only [hwn1, ↓reduceIte] at hn1; linarith
            · rfl
          let n₀ : ℕ := if w 0 = true then 1 else 2
          have hn₀_prev : 1 ≤ n₀ ∧ w (n₀ - 1) = true := by
            dsimp only [n₀]
            cases hw0 : w 0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨by omega, hstep 0 hw0⟩
            · simp [hw0]
          let t : ℕ → ℕ := returnTime w true n₀
          have ht_step : ∀ m, t (m + 1) = if w (t m) = true then t m + 1 else t m + 2 :=
            fun _ => rfl
          have ht_prev : ∀ m, 1 ≤ t m ∧ w (t m - 1) = true := by
            intro m
            induction m with
            | zero => exact hn₀_prev
            | succ m ihm =>
              rw [ht_step m]
              split_ifs with hwt
              · exact ⟨by omega, by simpa using hwt⟩
              · have hwf : w (t m) = false := by cases h : w (t m) <;> simp_all
                exact ⟨by omega, by simpa using hstep (t m) hwf⟩
          let s' : ℕ → ℝ := fun m => s (t m)
          let w' : ℕ → Bool := fun m => w (t m)
          let lA' : ℝ := lB * lA
          let μA' : ℝ := lB * μA + μB
          have hlA' : α ≤ lA' := by dsimp only [lA']; nlinarith
          have hg' : 0 < (lA' * a₁ + μA') - (lB * xL + μB) := by
            have heq : (lA' * a₁ + μA') - (lB * xL + μB) = lB * (xR - xL) := by
              dsimp only [lA', μA', xL, xR]; ring
            rw [heq]
            exact mul_pos hlB_pos hg
          have hspan' : xL - a₁ < ((lA' * a₁ + μA') - (lB * xL + μB)) * α ^ K := by
            have heq : (lA' * a₁ + μA') - (lB * xL + μB) = lB * (xR - xL) := by
              dsimp only [lA', μA', xL, xR]; ring
            rw [heq]
            have hα_pow_pos : 0 < α ^ K := pow_pos (by linarith) K
            calc
              xL - a₁ ≤ b₂ - a₁ := by linarith
              _ < (xR - xL) * α ^ (K + 1) := hspan
              _ = (α * (xR - xL)) * α ^ K := by rw [pow_succ]; ring
              _ ≤ (lB * (xR - xL)) * α ^ K :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlB (le_of_lt hg))
                  (le_of_lt hα_pow_pos)
          have horb' : ∀ m, if w' m = false then a₁ ≤ s' m ∧ s' m ≤ a₂ ∧ s' (m + 1) = lA' * s' m + μA'
              else b₁ ≤ s' m ∧ s' m ≤ xL ∧ s' (m + 1) = lB * s' m + μB := by
            intro m
            dsimp only [s', w']
            have hm := horb (t m)
            by_cases hwf : w (t m) = false
            · simp only [hwf, ↓reduceIte] at hm ⊢
              have hnext_t : w (t m + 1) = true := hstep (t m) hwf
              have hm1 := horb (t m + 1)
              simp only [hnext_t, Bool.true_eq_false, ↓reduceIte] at hm1
              have ht1 : t (m + 1) = t m + 2 := by rw [ht_step m]; simp [hwf]
              rw [ht1, show t m + 2 = (t m + 1) + 1 by omega, hm1.2.2, hm.2.2]
              refine ⟨hm.1, hm.2.1, ?_⟩
              dsimp only [lA', μA']; ring
            · simp only [hwf] at hm ⊢
              have hwt : w (t m) = true := by cases h : w (t m) <;> simp_all
              have hprev := ht_prev m
              have hs_le : s (t m) ≤ xL := by
                have h1 := (hsucc_bound (t m - 1)).2 hprev.2
                rwa [Nat.sub_add_cancel hprev.1] at h1
              have ht1 : t (m + 1) = t m + 1 := by rw [ht_step m]; simp [hwt]
              rw [ht1]
              exact ⟨hm.1, hs_le, hm.2.2⟩
          have hper' := ih a₁ a₂ b₁ xL lA' μA' lB μB s' w' ha hab hRight hlA' hlB hg' hspan' horb'
          exact eventuallyPeriodic_of_return w true (by simpa using hstep) t ht_step hper'

/-- Telescoping identity for `q * k (n + 1) - p * k n = c n`. -/
private lemma linear_recurrence_iter (p q : ℤ) (k c : ℕ → ℤ)
    (hrec : ∀ n, q * k (n + 1) - p * k n = c n) (n : ℕ) :
    ∀ t : ℕ, ∃ C : ℤ,
      ∀ n', (∀ j < t, c (n' + j) = c (n + j)) → q ^ t * k (n' + t) - p ^ t * k n' = C := by
  intro t
  induction t with
  | zero =>
    exact ⟨0, fun n' _ => by simp⟩
  | succ t ih =>
    rcases ih with ⟨C, hC⟩
    refine ⟨p * C + q ^ t * c (n + t), fun n' hn' => ?_⟩
    have hprev := hC n' (fun j hj => hn' j (by omega))
    have hlast := hrec (n' + t)
    have hclast : c (n' + t) = c (n + t) := hn' t (by omega)
    rw [show n' + (t + 1) = (n' + t) + 1 by omega, pow_succ, pow_succ]
    linear_combination p * hprev + q ^ t * hlast + q ^ t * hclast

/-- An eventually periodic sequence `c n = q * k (n + 1) - p * k n` forces `k` to be bounded
along an arithmetic progression, contradicting `k n = ⌊θ (p/q)^n⌋ → ∞`. -/
private lemma not_eventuallyPeriodic_diff (p q : ℕ) (hq : 1 < q) (hpq : p.Coprime q)
    (hpq' : q < p) (θ : ℝ) (hθ : 0 < θ) :
    ¬ EventuallyPeriodic (fun n : ℕ =>
      (q : ℤ) * ⌊θ * ((p : ℝ) / (q : ℝ)) ^ (n + 1)⌋ -
      (p : ℤ) * ⌊θ * ((p : ℝ) / (q : ℝ)) ^ n⌋) := by
  let k : ℕ → ℤ := fun n => ⌊θ * ((p : ℝ) / (q : ℝ)) ^ n⌋
  let c : ℕ → ℤ := fun n => (q : ℤ) * k (n + 1) - (p : ℤ) * k n
  rintro ⟨M, T, hT_pos, hT⟩
  have hT_c : ∀ n ≥ M, c (n + T) = c n := fun n hn => hT n hn
  have hper_mul : ∀ m j : ℕ, c (M + m * T + j) = c (M + j) := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      have h1 : M + (m + 1) * T + j = (M + m * T + j) + T := by ring
      rw [h1, hT_c (M + m * T + j) (by omega), ih j]
  obtain ⟨CT, hCT⟩ := linear_recurrence_iter (p : ℤ) (q : ℤ) k c (fun _ => rfl) M T
  have hstep : ∀ m : ℕ, (q : ℤ) ^ T * k (M + (m + 1) * T) - (p : ℤ) ^ T * k (M + m * T) = CT := by
    intro m
    have h1 := hCT (M + m * T) (fun j _ => hper_mul m j)
    rwa [show M + m * T + T = M + (m + 1) * T by ring] at h1
  let P : ℤ := (p : ℤ) ^ T
  let Q : ℤ := (q : ℤ) ^ T
  let u : ℕ → ℤ := fun m => (P - Q) * k (M + m * T) + CT
  have hu_rec : ∀ m : ℕ, Q * u (m + 1) = P * u m := by
    intro m
    dsimp only [u, P, Q]
    linear_combination ((p : ℤ) ^ T - (q : ℤ) ^ T) * hstep m
  have hu_pow : ∀ m : ℕ, Q ^ m * u m = P ^ m * u 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        Q ^ (m + 1) * u (m + 1) = Q ^ m * (Q * u (m + 1)) := by rw [pow_succ]; ring
        _ = Q ^ m * (P * u m) := by rw [hu_rec m]
        _ = P * (Q ^ m * u m) := by ring
        _ = P * (P ^ m * u 0) := by rw [ih]
        _ = P ^ (m + 1) * u 0 := by rw [pow_succ]; ring
  have hu0_zero : u 0 = 0 := by
    by_contra hne
    have hcop_nat : ∀ m : ℕ, Nat.Coprime ((q ^ T) ^ m) ((p ^ T) ^ m) := fun m =>
      ((hpq.symm.pow T T).pow m m)
    have hdvd_nat : ∀ m : ℕ, (q ^ T) ^ m ∣ (u 0).natAbs := by
      intro m
      have h1 : ((q ^ T) ^ m : ℤ) ∣ P ^ m * u 0 := by
        refine ⟨u m, ?_⟩
        have hQcast : ((q ^ T) ^ m : ℤ) = Q ^ m := by simp [Q]
        rw [hQcast]
        exact (hu_pow m).symm
      have h2 : (q ^ T) ^ m ∣ (p ^ T) ^ m * (u 0).natAbs := by
        have hPcast : (P ^ m).natAbs = (p ^ T) ^ m := by
          simp only [P, Int.natAbs_pow, Int.natAbs_natCast]
        have hnat := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul, hPcast] at hnat
      exact (hcop_nat m).dvd_of_dvd_mul_left h2
    have hqT_gt1 : 1 < q ^ T := one_lt_pow₀ hq (by omega)
    have hpos : 0 < (u 0).natAbs := Int.natAbs_pos.mpr hne
    have hle : (q ^ T) ^ (u 0).natAbs ≤ (u 0).natAbs :=
      Nat.le_of_dvd hpos (hdvd_nat (u 0).natAbs)
    have hlt : (u 0).natAbs < (q ^ T) ^ (u 0).natAbs := Nat.lt_pow_self hqT_gt1
    omega
  have hk_const : ∀ m : ℕ, k (M + m * T) = k M := by
    intro m
    have hQpos : (0 : ℤ) < Q ^ m := by
      dsimp [Q]
      have : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
      positivity
    have hum : u m = 0 := by
      have h1 := hu_pow m
      rw [hu0_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hQpos)
    have hPQ_pos : (0 : ℤ) < P - Q := by
      dsimp [P, Q]
      have h1 : (q : ℤ) < (p : ℤ) := by exact_mod_cast hpq'
      have h2 : (q : ℤ) ^ T < (p : ℤ) ^ T := pow_lt_pow_left₀ h1 (by positivity) (by omega)
      linarith
    have hdiff : (P - Q) * (k (M + m * T) - k M) = 0 := by
      dsimp only [u] at hum hu0_zero
      simp only [zero_mul, add_zero] at hu0_zero
      linarith
    have hzero := (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hPQ_pos)
    linarith
  -- Contradict `θ * (p / q) ^ (M + m * T) → ∞`.
  have hα_gt1 : 1 < (p : ℝ) / (q : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (q : ℝ))]
    exact_mod_cast hpq'
  have htend : Tendsto (fun m : ℕ => θ * ((p : ℝ) / (q : ℝ)) ^ (M + m * T)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((p : ℝ) / (q : ℝ)) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hα_gt1
    have hsub : Tendsto (fun m : ℕ => M + m * T) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by nlinarith⟩
    exact Tendsto.const_mul_atTop hθ (h1.comp hsub)
  obtain ⟨m, hm⟩ := (htend.eventually_gt_atTop ((k M : ℝ) + 2)).exists
  have hfl : (k (M + m * T) : ℝ) ≤ θ * ((p : ℝ) / (q : ℝ)) ^ (M + m * T) := Int.floor_le _
  have hlt_fl : θ * ((p : ℝ) / (q : ℝ)) ^ (M + m * T) < (k (M + m * T) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hkm : (k (M + m * T) : ℝ) = (k M : ℝ) := by exact_mod_cast hk_const m
  linarith

/-- For every `θ > 0` and coprime `1 < q < p`, `1 / p ≤ limsup {θ (p/q)^n} - liminf {θ (p/q)^n}`. -/
private lemma one_div_p_le_oscillation (p q : ℕ) (hq : 1 < q) (hpq : p.Coprime q) (hpq' : q < p)
    (θ : ℝ) (hθ : 0 < θ) :
    (1 : ℝ) / (p : ℝ) ≤
      Filter.atTop.limsup (fun n ↦ Int.fract (θ * ((p : ℝ) / (q : ℝ)) ^ n)) -
      Filter.atTop.liminf (fun n ↦ Int.fract (θ * ((p : ℝ) / (q : ℝ)) ^ n)) := by
  by_contra! hlt
  let α : ℝ := (p : ℝ) / (q : ℝ)
  let r : ℕ → ℝ := fun n => Int.fract (θ * α ^ n)
  let U : ℝ := Filter.atTop.limsup r
  let L : ℝ := Filter.atTop.liminf r
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    rw [one_lt_div hq_pos]
    exact_mod_cast hpq'
  have hr_bddAbove : IsBoundedUnder (· ≤ ·) atTop r :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => le_of_lt (Int.fract_lt_one _))⟩
  have hr_bddBelow : IsBoundedUnder (· ≥ ·) atTop r :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n => Int.fract_nonneg _)⟩
  let ε : ℝ := (1 / (p : ℝ) - (U - L)) / 4
  have hε : 0 < ε := by dsimp only [ε, U, L]; linarith
  let a : ℝ := L - ε
  let b : ℝ := U + ε
  have hba_lt : b - a < 1 / (p : ℝ) := by dsimp only [a, b, ε, U, L]; linarith
  have h_ev_le : ∀ᶠ n in atTop, r n < b :=
    Filter.eventually_lt_of_limsup_lt (by dsimp only [b, U]; linarith) hr_bddAbove
  have h_ev_ge : ∀ᶠ n in atTop, a < r n :=
    Filter.eventually_lt_of_lt_liminf (by dsimp only [a, L]; linarith) hr_bddBelow
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_ev_ge.and h_ev_le)
  let k : ℕ → ℤ := fun n => ⌊θ * α ^ n⌋
  let c : ℕ → ℤ := fun n => (q : ℤ) * k (n + 1) - (p : ℤ) * k n
  have h_cr : ∀ n : ℕ, (c n : ℝ) = (p : ℝ) * r n - (q : ℝ) * r (n + 1) := by
    intro n
    have hxn : θ * α ^ n = (k n : ℝ) + r n := by
      dsimp only [k, r, Int.fract]; ring
    have hxn1 : θ * α ^ (n + 1) = (k (n + 1) : ℝ) + r (n + 1) := by
      dsimp only [k, r, Int.fract]; ring
    have hmul : (q : ℝ) * (θ * α ^ (n + 1)) = (p : ℝ) * (θ * α ^ n) := by
      dsimp only [α]
      rw [pow_succ]
      field_simp [ne_of_gt hq_pos]
    rw [hxn, hxn1] at hmul
    dsimp only [c]
    push_cast
    linarith
  let c₀ : ℤ := ⌈(p : ℝ) * a - (q : ℝ) * b⌉
  have hc_dichotomy : ∀ n ≥ N, c n = c₀ ∨ c n = c₀ + 1 := by
    intro n hn
    have hrn := hN n hn
    have hrn1 := hN (n + 1) (by omega)
    have hlo : (p : ℝ) * a - (q : ℝ) * b < (c n : ℝ) := by
      rw [h_cr n]; nlinarith
    have hhi : (c n : ℝ) < (p : ℝ) * b - (q : ℝ) * a := by
      rw [h_cr n]; nlinarith
    have hwidth : ((p : ℝ) * b - (q : ℝ) * a) - ((p : ℝ) * a - (q : ℝ) * b) < 2 := by
      have h1 : ((p : ℝ) * b - (q : ℝ) * a) - ((p : ℝ) * a - (q : ℝ) * b) =
          ((p : ℝ) + (q : ℝ)) * (b - a) := by ring
      rw [h1]
      have hqpR : (q : ℝ) < (p : ℝ) := by exact_mod_cast hpq'
      have hmul : ((p : ℝ) + (q : ℝ)) * (b - a) < ((p : ℝ) + (q : ℝ)) * (1 / (p : ℝ)) :=
        mul_lt_mul_of_pos_left hba_lt (by linarith)
      have h2 : ((p : ℝ) + (q : ℝ)) * (1 / (p : ℝ)) < 2 := by
        rw [mul_one_div, div_lt_iff₀ hp_pos]
        linarith
      exact hmul.trans h2
    have hc_ge : c₀ ≤ c n := Int.ceil_le.mpr (le_of_lt hlo)
    have hc₀_ge : (p : ℝ) * a - (q : ℝ) * b ≤ (c₀ : ℝ) := Int.le_ceil _
    have hc_lt2 : (c n : ℝ) < (c₀ : ℝ) + 2 := by linarith
    have hc_lt2' : c n < c₀ + 2 := by exact_mod_cast hc_lt2
    omega
  -- We prove `EventuallyPeriodic c`, contradicting `not_eventuallyPeriodic_diff`.
  have hc_per : EventuallyPeriodic c := by
    by_cases hall0 : ∀ n ≥ N, c n = c₀
    · exact ⟨N, 1, Nat.zero_lt_one, fun n hn => by rw [hall0 (n + 1) (by omega), hall0 n hn]⟩
    · by_cases hall1 : ∀ n ≥ N, c n = c₀ + 1
      · exact ⟨N, 1, Nat.zero_lt_one, fun n hn => by rw [hall1 (n + 1) (by omega), hall1 n hn]⟩
      · push Not at hall0 hall1
        rcases hall0 with ⟨n₁, hn₁, hc₁⟩
        rcases hall1 with ⟨n₀, hn₀, hc₀⟩
        have hc_n₀ : c n₀ = c₀ := (hc_dichotomy n₀ hn₀).resolve_right hc₀
        have hc_n₁ : c n₁ = c₀ + 1 := (hc_dichotomy n₁ hn₁).resolve_left hc₁
        let a₁ : ℝ := max a (((c₀ : ℝ) + (q : ℝ) * a) / (p : ℝ))
        let a₂ : ℝ := min b (((c₀ : ℝ) + (q : ℝ) * b) / (p : ℝ))
        let b₁ : ℝ := max a ((((c₀ : ℝ) + 1) + (q : ℝ) * a) / (p : ℝ))
        let b₂ : ℝ := min b ((((c₀ : ℝ) + 1) + (q : ℝ) * b) / (p : ℝ))
        have hr_in_A : ∀ n ≥ N, c n = c₀ → a₁ ≤ r n ∧ r n ≤ a₂ := by
          intro n hn hcn
          have hrn := hN n hn
          have hrn1 := hN (n + 1) (by omega)
          have heq := h_cr n
          rw [hcn] at heq
          constructor
          · apply max_le (le_of_lt hrn.1)
            rw [div_le_iff₀ hp_pos]; nlinarith
          · apply le_min (le_of_lt hrn.2)
            rw [le_div_iff₀ hp_pos]; nlinarith
        have hr_in_B : ∀ n ≥ N, c n = c₀ + 1 → b₁ ≤ r n ∧ r n ≤ b₂ := by
          intro n hn hcn
          have hrn := hN n hn
          have hrn1 := hN (n + 1) (by omega)
          have heq := h_cr n
          rw [hcn] at heq
          push_cast at heq
          constructor
          · apply max_le (le_of_lt hrn.1)
            rw [div_le_iff₀ hp_pos]; nlinarith
          · apply le_min (le_of_lt hrn.2)
            rw [le_div_iff₀ hp_pos]; nlinarith
        have ha_le : a₁ ≤ a₂ := (hr_in_A n₀ hn₀ hc_n₀).1.trans (hr_in_A n₀ hn₀ hc_n₀).2
        have hb_le : b₁ ≤ b₂ := (hr_in_B n₁ hn₁ hc_n₁).1.trans (hr_in_B n₁ hn₁ hc_n₁).2
        have hab_lt : a₂ < b₁ := by
          have h1 : a₂ ≤ ((c₀ : ℝ) + (q : ℝ) * b) / (p : ℝ) := min_le_right _ _
          have h2 : (((c₀ : ℝ) + 1) + (q : ℝ) * a) / (p : ℝ) ≤ b₁ := le_max_right _ _
          have hqba : (q : ℝ) * (b - a) < 1 := by
            have hqpR : (q : ℝ) < (p : ℝ) := by exact_mod_cast hpq'
            calc
              (q : ℝ) * (b - a) < (q : ℝ) * (1 / (p : ℝ)) := mul_lt_mul_of_pos_left hba_lt hq_pos
              _ = (q : ℝ) / (p : ℝ) := by ring
              _ < 1 := (div_lt_one hp_pos).mpr hqpR
          have hmid : ((c₀ : ℝ) + (q : ℝ) * b) / (p : ℝ) <
              (((c₀ : ℝ) + 1) + (q : ℝ) * a) / (p : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hp_pos]
            linarith
          linarith
        let μA : ℝ := -(c₀ : ℝ) / (q : ℝ)
        let μB : ℝ := -((c₀ : ℝ) + 1) / (q : ℝ)
        have hgap : 0 < (α * a₁ + μA) - (α * b₂ + μB) := by
          have ha₁_ge : a ≤ a₁ := le_max_left _ _
          have hb₂_le : b₂ ≤ b := min_le_left _ _
          have h1 : (α * a + μA) - (α * b + μB) = (1 - (p : ℝ) * (b - a)) / (q : ℝ) := by
            dsimp only [α, μA, μB]
            field_simp [ne_of_gt hq_pos]
            ring
          have hpba : (p : ℝ) * (b - a) < 1 := by
            have := mul_lt_mul_of_pos_left hba_lt hp_pos
            rwa [mul_one_div_cancel (ne_of_gt hp_pos)] at this
          have hpos_ab : 0 < (α * a + μA) - (α * b + μB) := by
            rw [h1]
            exact div_pos (by linarith) hq_pos
          have hα_pos : 0 < α := by linarith
          nlinarith
        obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hα_gt1).const_mul_atTop hgap |>.eventually_gt_atTop (b₂ - a₁)).exists
        let s : ℕ → ℝ := fun m => r (N + m)
        let w : ℕ → Bool := fun m => decide (c (N + m) = c₀ + 1)
        have horb : ∀ m, if w m = false then a₁ ≤ s m ∧ s m ≤ a₂ ∧ s (m + 1) = α * s m + μA
            else b₁ ≤ s m ∧ s m ≤ b₂ ∧ s (m + 1) = α * s m + μB := by
          intro m
          have hdic := hc_dichotomy (N + m) (by omega)
          have hstep_eq : s (m + 1) = α * s m - (c (N + m) : ℝ) / (q : ℝ) := by
            dsimp only [s, α]
            have h1 := h_cr (N + m)
            rw [show N + (m + 1) = (N + m) + 1 by omega]
            field_simp [ne_of_gt hq_pos]
            linarith
          by_cases hwm : w m = false
          · simp only [hwm, ↓reduceIte]
            have hc_ne : c (N + m) ≠ c₀ + 1 := of_decide_eq_false hwm
            have hc_eq : c (N + m) = c₀ := hdic.resolve_right hc_ne
            have hin := hr_in_A (N + m) (by omega) hc_eq
            refine ⟨hin.1, hin.2, ?_⟩
            rw [hstep_eq, hc_eq]
            dsimp only [μA]; ring
          · simp only [hwm]
            have hwt : w m = true := by cases h : w m <;> simp_all
            have hc_eq : c (N + m) = c₀ + 1 := of_decide_eq_true hwt
            have hin := hr_in_B (N + m) (by omega) hc_eq
            refine ⟨hin.1, hin.2, ?_⟩
            rw [hstep_eq, hc_eq]
            dsimp only [μB]; push_cast; ring
        have hw_per := rauzy_eventuallyPeriodic α hα_gt1 K a₁ a₂ b₁ b₂ α μA α μB s w
          ha_le hab_lt hb_le le_rfl le_rfl hgap hK horb
        rcases hw_per with ⟨M', T, hT_pos, hT⟩
        refine ⟨N + M', T, hT_pos, fun n hn => ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
        have hm' : M' ≤ m := by omega
        have hwm := hT m hm'
        have h1 : N + m + T = N + (m + T) := by omega
        rw [h1]
        have hd1 := hc_dichotomy (N + (m + T)) (by omega)
        have hd2 := hc_dichotomy (N + m) (by omega)
        by_cases hcm : c (N + m) = c₀ + 1
        · have hwt : w m = true := decide_eq_true hcm
          rw [hwt] at hwm
          have hcm' : c (N + (m + T)) = c₀ + 1 := of_decide_eq_true hwm
          rw [hcm', hcm]
        · have hwf : w m = false := decide_eq_false hcm
          rw [hwf] at hwm
          have hcm' : c (N + (m + T)) ≠ c₀ + 1 := of_decide_eq_false hwm
          rw [hd1.resolve_right hcm', hd2.resolve_right hcm]
  exact not_eventuallyPeriodic_diff p q hq hpq hpq' θ hθ hc_per

/-- Flatto, Lagarias and Pollington proved that for all rational `p/q > 1` in lowest terms with
`q ≥ 2`, we have `Ω(p/q) ≥ 1/p`: for every `θ > 0`, the limit points of `{θ (p/q)^n}` are not
contained in any interval of length less than `1/p`. -/
theorem mahler_conjecture.variants.flatto_lagarias_pollington (p q : ℕ) (hq : 1 < q)
    (hpq : p.Coprime q) (hpq' : q < p) : 1 / p ≤ Ω (p / q) := by
  unfold Ω
  refine le_csInf ?_ ?_
  · exact ⟨_, 1, zero_lt_one, rfl⟩
  · rintro y ⟨θ, hθ, rfl⟩
    exact one_div_p_le_oscillation p q hq hpq hpq' θ hθ

end Mahler32

#print axioms Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington
