import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos650.erdos_650.variants.erdos_selfridge`

Target: `FormalConjectures/ErdosProblems/650.lean#L106-L107`
(`Erdos650.erdos_650.variants.erdos_selfridge`, `@[category research solved, AMS 5 11]`).

Proof: For $m \ge 1$, set $P = (m^2 + m)!$, $u_i = i P$ ($1 \le i \le m$), $v_j = m j P$
($1 \le j \le m$), $M_0 = 4(m^2 + m)P + 1$, and $N = 6(m^2 + m)P$.
The $m^2$ integers $a_{i, j} = M_0 + u_i + v_j \in [1, N]$ are pairwise coprime (each is
$\equiv 1 \pmod P$, while $|a_{i,j} - a_{i',j'}| = |(i+mj)-(i'+mj')| P$ with the factor
$\le m^2 + m$ dividing $P$). By the Chinese remainder theorem, pick $c > M_0 + N + 10$ with
$c \equiv u_i \pmod{a_{i, j}}$ for all $i, j$. Set $x = c - M_0 \ge 1$, $x_i = c - u_i$, and
$y_j = c + M_0 + v_j$. Then $x_i$ and $y_j = x_i + a_{i,j}$ are consecutive multiples of
$a_{i, j}$, while $x_i - a_{i,j} < x$ and $y_j + a_{i,j} > x + 2N$. Hence every multiple of
any $a_{i, j} \in A$ in $(x, x + 2N)$ belongs to the $2m$-element set $\{x_i\} \cup \{y_j\}$,
forcing $r \le 2m$.
-/

namespace Erdos650

/-- Verbatim definition from `FormalConjectures/ErdosProblems/650.lean`. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  unfold f
  have hnonempty : {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m ^ 2 → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}.Nonempty :=
    ⟨0, fun _ _ _ _ _ _ => ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  refine csSup_le hnonempty ?_
  intro r hr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `m = 0`: `A = ∅`, so `r = 0`.
    obtain ⟨a, _, _, _, ha, _, _⟩ := hr 1 ∅ (Finset.empty_subset _) (by simp) 1 le_rfl
    by_contra hpos
    have hr0 : 0 < r := by omega
    exact Finset.notMem_empty _ (ha ⟨0, hr0⟩)
  · -- `m ≥ 1`: CRT construction of `m^2` pairwise coprime `a_{i, j}` in `[1, N]`.
    let K : ℕ := m ^ 2 + m
    have hK_ge : 2 ≤ K := by simp only [K]; nlinarith
    let P : ℕ := K.factorial
    have hP_pos : 0 < P := Nat.factorial_pos K
    let u : Fin m → ℕ := fun i => (i.1 + 1) * P
    let v : Fin m → ℕ := fun j => m * (j.1 + 1) * P
    let M₀ : ℕ := 4 * K * P + 1
    let N : ℕ := 6 * K * P
    let w : Fin m × Fin m → ℕ := fun p => (p.1.1 + 1) + m * (p.2.1 + 1)
    let aFun : Fin m × Fin m → ℕ := fun p => M₀ + u p.1 + v p.2
    have haFun_eq : ∀ p : Fin m × Fin m, aFun p = 1 + (4 * K + w p) * P := by
      intro ⟨i, j⟩
      simp only [aFun, M₀, u, v, w]
      ring
    have hw_inj : Function.Injective w := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      simp only [w] at heq
      have hi1 := i₁.isLt
      have hi2 := i₂.isLt
      have hmod : i₁.1 = i₂.1 := by
        have h1 : (i₁.1 + m * (j₁.1 + 1)) % m = i₁.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi1]
        have h2 : (i₂.1 + m * (j₂.1 + 1)) % m = i₂.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi2]
        have heq' : i₁.1 + m * (j₁.1 + 1) = i₂.1 + m * (j₂.1 + 1) := by omega
        rw [← h1, ← h2, heq']
      have hj : j₁.1 = j₂.1 := by nlinarith
      exact Prod.ext (Fin.ext hmod) (Fin.ext hj)
    have haFun_inj : Function.Injective aFun := by
      intro p₁ p₂ heq
      rw [haFun_eq, haFun_eq] at heq
      have hw_eq : w p₁ = w p₂ := by nlinarith
      exact hw_inj hw_eq
    have hw_le : ∀ p : Fin m × Fin m, w p ≤ K := by
      intro ⟨i, j⟩
      have hi := i.isLt
      have hj := j.isLt
      simp only [w, K]
      nlinarith
    have haFun_mem_Icc : ∀ p : Fin m × Fin m, aFun p ∈ Finset.Icc 1 N := by
      intro p
      rw [Finset.mem_Icc, haFun_eq]
      have hwp := hw_le p
      constructor
      · omega
      · have h1 : (4 * K + w p) * P ≤ 5 * K * P := by nlinarith
        have h2 : 1 ≤ K * P := by nlinarith
        simp only [N]
        nlinarith
    have haFun_pos : ∀ p : Fin m × Fin m, aFun p ≠ 0 := by
      intro p
      rw [haFun_eq]
      omega
    -- Pairwise coprimality of `aFun p`.
    have haFun_coprime : Set.Pairwise (Finset.univ : Finset (Fin m × Fin m))
        (Function.onFun Nat.Coprime aFun) := by
      intro p₁ _ p₂ _ hp
      show Nat.Coprime (aFun p₁) (aFun p₂)
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hq1 : q ∣ aFun p₁ := hq_dvd.trans (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ aFun p₂ := hq_dvd.trans (Nat.gcd_dvd_right _ _)
      have hq_not_P : ¬ q ∣ P := by
        intro hqP
        have hq_mul : q ∣ (4 * K + w p₁) * P := dvd_mul_of_dvd_right hqP _
        rw [haFun_eq] at hq1
        have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp hq1
        exact hq_prime.not_dvd_one hq_one
      have hw_ne : w p₁ ≠ w p₂ := fun h => hp (hw_inj h)
      rcases lt_or_gt_of_ne hw_ne with hlt | hgt
      · have hsub : aFun p₂ - aFun p₁ = (w p₂ - w p₁) * P := by
          rw [haFun_eq, haFun_eq]
          have : (4 * K + w p₂) * P - (4 * K + w p₁) * P = (w p₂ - w p₁) * P := by
            rw [← Nat.sub_mul]
            congr 1
            omega
          omega
        have hq_sub : q ∣ (w p₂ - w p₁) * P := hsub ▸ Nat.dvd_sub hq2 hq1
        have hq_diff : q ∣ w p₂ - w p₁ := (hq_prime.dvd_mul.mp hq_sub).resolve_right hq_not_P
        have hdiff_le : w p₂ - w p₁ ≤ K := by have := hw_le p₂; omega
        have hdiff_dvd_P : w p₂ - w p₁ ∣ P := Nat.dvd_factorial (by omega) hdiff_le
        exact hq_not_P (hq_diff.trans hdiff_dvd_P)
      · have hsub : aFun p₁ - aFun p₂ = (w p₁ - w p₂) * P := by
          rw [haFun_eq, haFun_eq]
          have : (4 * K + w p₁) * P - (4 * K + w p₂) * P = (w p₁ - w p₂) * P := by
            rw [← Nat.sub_mul]
            congr 1
            omega
          omega
        have hq_sub : q ∣ (w p₁ - w p₂) * P := hsub ▸ Nat.dvd_sub hq1 hq2
        have hq_diff : q ∣ w p₁ - w p₂ := (hq_prime.dvd_mul.mp hq_sub).resolve_right hq_not_P
        have hdiff_le : w p₁ - w p₂ ≤ K := by have := hw_le p₁; omega
        have hdiff_dvd_P : w p₁ - w p₂ ∣ P := Nat.dvd_factorial (by omega) hdiff_le
        exact hq_not_P (hq_diff.trans hdiff_dvd_P)
    -- Apply Chinese Remainder Theorem to get `c₀` with `c₀ ≡ u p.1 [MOD aFun p]`.
    let c₀ := Nat.chineseRemainderOfFinset (fun p : Fin m × Fin m => u p.1) aFun Finset.univ
      (fun p _ => haFun_pos p) haFun_coprime
    let L : ℕ := ∏ p : Fin m × Fin m, aFun p
    have hL_pos : 0 < L := Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (haFun_pos p)
    let c : ℕ := c₀.1 + L * (M₀ + N + 2)
    have hc_mod : ∀ p : Fin m × Fin m, c ≡ u p.1 [MOD aFun p] := by
      intro p
      have h1 : c₀.1 ≡ u p.1 [MOD aFun p] := c₀.2 p (Finset.mem_univ p)
      have h2 : aFun p ∣ L := Finset.dvd_prod_of_mem aFun (Finset.mem_univ p)
      have h3 : aFun p ∣ L * (M₀ + N + 2) := dvd_mul_of_dvd_left h2 _
      have h4 : L * (M₀ + N + 2) ≡ 0 [MOD aFun p] := Nat.modEq_zero_iff_dvd.mpr h3
      simpa [c] using h1.add h4
    have hc_big : M₀ + N + 2 ≤ c := by
      have : M₀ + N + 2 ≤ L * (M₀ + N + 2) := Nat.le_mul_of_pos_left _ hL_pos
      omega
    -- Construct `A = Finset.univ.image aFun` and `x = (c - M₀ : ℕ)`.
    let A : Finset ℕ := Finset.univ.image aFun
    have hA_sub : A ⊆ Finset.Icc 1 N := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨p, _, rfl⟩ := hz
      exact haFun_mem_Icc p
    have hA_card : A.card = m ^ 2 := by
      rw [Finset.card_image_of_injective _ haFun_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, sq]
    let xNat : ℕ := c - M₀
    have hx_ge : (1 : ℝ) ≤ (xNat : ℝ) := by
      have : 1 ≤ xNat := by omega
      exact_mod_cast this
    -- Apply `hr` to `N, A, xNat`.
    obtain ⟨a, b, _, hb_inj, ha_mem, hb_mem, hdvd⟩ := hr N A hA_sub hA_card (xNat : ℝ) hx_ge
    -- Show every `b t` lies in `S = (image (c - u ·)) ∪ (image (c + M₀ + v ·))` of size ≤ `2 * m`.
    let S₁ : Finset ℕ := Finset.univ.image (fun i : Fin m => c - u i)
    let S₂ : Finset ℕ := Finset.univ.image (fun j : Fin m => c + M₀ + v j)
    let S : Finset ℕ := S₁ ∪ S₂
    have hS_card : S.card ≤ 2 * m := by
      calc S.card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ m + m := add_le_add
            ((Finset.card_image_le).trans (by simp))
            ((Finset.card_image_le).trans (by simp))
        _ = 2 * m := by omega
    have hb_in_S : ∀ t : Fin r, b t ∈ S := by
      intro t
      have hat := ha_mem t
      rw [Finset.mem_image] at hat
      obtain ⟨⟨i, j⟩, _, hp_eq⟩ := hat
      have hbt_dvd : aFun (i, j) ∣ b t := hp_eq ▸ hdvd t
      have hbt_Ioo : xNat < b t ∧ b t < xNat + 2 * N := by
        have h := hb_mem t
        rw [Set.mem_Ioo] at h
        have h1 : (xNat : ℝ) < (b t : ℝ) := h.1
        have h2 : (b t : ℝ) < ((xNat + 2 * N : ℕ) : ℝ) := by push_cast; exact h.2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hui_le_c : u i ≤ c := by
        have : u i ≤ N := by
          have : i.1 + 1 ≤ m := i.isLt
          have : m ≤ K := by simp [K]
          simp only [u, N]
          nlinarith
        omega
      have hxi_dvd : aFun (i, j) ∣ c - u i := by
        have hmod := hc_mod (i, j)
        exact (Nat.modEq_iff_dvd' hui_le_c).mp hmod.symm
      have hyj_eq : c + M₀ + v j = (c - u i) + aFun (i, j) := by
        simp only [aFun]
        omega
      have hxi_sub_lt : c - u i < xNat + aFun (i, j) := by
        have hui_pos : 0 < u i := by simp [u]; positivity
        have hvj_pos : 0 < v j := by simp only [v]; positivity
        simp only [xNat, aFun]
        omega
      have hyj_add_gt : xNat + 2 * N < (c + M₀ + v j) + aFun (i, j) := by
        have h3M0 : 2 * N < 3 * M₀ := by simp only [N, M₀]; linarith
        simp only [xNat, aFun]
        omega
      -- Since `aFun (i, j)` divides both `b t` and `c - u i`, `b t` must equal `c - u i` or
      -- `(c - u i) + aFun (i, j) = c + M₀ + v j`.
      rcases hxi_dvd with ⟨q₀, hq₀⟩
      rcases hbt_dvd with ⟨q, hq⟩
      have hq_ge : q₀ ≤ q := by
        by_contra hlt
        have hq_le : q + 1 ≤ q₀ := by omega
        have hbt_le : b t + aFun (i, j) ≤ c - u i := by
          rw [hq, hq₀]
          calc aFun (i, j) * q + aFun (i, j) = aFun (i, j) * (q + 1) := by ring
            _ ≤ aFun (i, j) * q₀ := Nat.mul_le_mul_left _ hq_le
        omega
      have hq_le : q ≤ q₀ + 1 := by
        by_contra hgt
        have hq_ge2 : q₀ + 2 ≤ q := by omega
        have hbt_ge : (c + M₀ + v j) + aFun (i, j) ≤ b t := by
          rw [hyj_eq, hq₀, hq]
          calc aFun (i, j) * q₀ + aFun (i, j) + aFun (i, j)
              = aFun (i, j) * (q₀ + 2) := by ring
            _ ≤ aFun (i, j) * q := Nat.mul_le_mul_left _ hq_ge2
        omega
      have hcases : q = q₀ ∨ q = q₀ + 1 := by omega
      rcases hcases with rfl | rfl
      · exact Finset.mem_union_left S₂ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hq₀.trans hq.symm⟩)
      · refine Finset.mem_union_right S₁ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        rw [hyj_eq, hq₀, hq]
        ring
    have hcard_le : (Finset.univ.image b).card ≤ S.card :=
      Finset.card_le_card (fun z hz => by
        rw [Finset.mem_image] at hz
        obtain ⟨t, _, rfl⟩ := hz
        exact hb_in_S t)
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega

end Erdos650

#print axioms Erdos650.erdos_650.variants.erdos_selfridge
