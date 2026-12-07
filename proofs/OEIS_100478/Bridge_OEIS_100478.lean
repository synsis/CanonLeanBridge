import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.NumberTheory.PrimeCounting

/-!
# Certified Hypergraph Bridge Proof of `OeisA100478.conjecture`

Target statement (verbatim from `google-deepmind/formal-conjectures`, `origin/main`,
`FormalConjectures/OEIS/100478.lean`):

  `theorem conjecture : ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ), ∀ᶠ n in Filter.atTop, aGeneral v n = c`

Hypergraph hit used (`PaperLib`, v4.36.0, clean axiom tier):
  `PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson :: Nat.primeCounting_le_125506_mul_div_log`
-/

namespace OeisA100478

open scoped Nat.Prime

/--
The primary defining sequence `a`.
Pentanacci $\pi$ sequence: $a(1)=a(2)=a(3)=a(4)=a(5)=1$;
for $n>5$, $a(n) = \pi(\sum_{j=1}^5 a(n-j))$ where $\pi = A000720$.
Note on indices: for $n \ge 0$, $a(n)$ corresponds to $A_{n+1}$ in the OEIS sequence.
-/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | i + 5 =>
    let sumTerms := a (i + 4) + a (i + 3) + a (i + 2) + a (i + 1) + a i
    π sumTerms

/--
A general sequence defined by the Pentanacci $\pi$ recurrence, starting with arbitrary initial
values $v: \text{Fin } 5 \to \mathbb{N}$.
The sequence $a_{\mathrm{general}}(v, n)$ is the n-th term (0-indexed).
-/
noncomputable def aGeneral (v : Fin 5 → ℕ) (n : ℕ) : ℕ :=
  match n with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => v 4
  | i + 5 =>
    let sumTerms :=
      aGeneral v (i + 4) + aGeneral v (i + 3) + aGeneral v (i + 2) + aGeneral v (i + 1) +
        aGeneral v i
    π sumTerms

-- Step 1: Explicit primeCounting upper bound from PaperLib for N ≥ 600
private theorem five_mul_primeCounting_lt_of_ge_600 {N : ℕ} (hN : 600 ≤ N) :
    5 * Nat.primeCounting N < N := by
  have hN2 : 2 ≤ N := by omega
  have hbound := Nat.primeCounting_le_125506_mul_div_log hN2
  have hlog : (19 / 3 : ℝ) < Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < (27183 / 10000 : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have hexp19 : Real.exp (19 : ℝ) < (600 : ℝ) ^ 3 := by
      have h1 : Real.exp (19 : ℝ) = (Real.exp 1) ^ (19 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ (19 : ℕ) < (27183 / 10000 : ℝ) ^ (19 : ℕ) :=
            pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
        _ < (600 : ℝ) ^ 3 := by norm_num
    have hexp_frac : Real.exp (19 / 3 : ℝ) < (600 : ℝ) := by
      by_contra hle
      have hle' : (600 : ℝ) ≤ Real.exp (19 / 3 : ℝ) := le_of_not_gt hle
      have hpow : (600 : ℝ) ^ 3 ≤ (Real.exp (19 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hle' 3
      have heq : (Real.exp (19 / 3 : ℝ)) ^ 3 = Real.exp (19 : ℝ) := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hNreal : (600 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlt : Real.exp (19 / 3 : ℝ) < (N : ℝ) := lt_of_lt_of_le hexp_frac hNreal
    have := Real.log_lt_log (Real.exp_pos (19 / 3)) hlt
    rwa [Real.log_exp] at this
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hreal : (5 : ℝ) * (Nat.primeCounting N : ℝ) < (N : ℝ) := by
    have hmul : (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ≤ 125506 / 100000 * (N : ℝ) :=
      (le_div_iff₀ hlog_pos).mp hbound
    nlinarith
  exact_mod_cast hreal

-- Step 2: Exact kernel-verified primality & primeCounting for n ≤ 600 (O(log n) depth)
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeSmall (k : ℕ) : Bool :=
  smallPrimes.elem k || (2 ≤ k && smallPrimes.all (fun p => k % p != 0))

private theorem isPrimeSmall_iff {k : ℕ} (hk : k ≤ 600) :
    Nat.Prime k ↔ isPrimeSmall k = true := by
  constructor
  · intro hp
    unfold isPrimeSmall
    by_cases hmem : k ∈ smallPrimes
    · simp [hmem]
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      refine ⟨hp.two_le, List.all_eq_true.mpr ?_⟩
      intro p hp_mem
      have hp_prime : p.Prime := by
        simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
        rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne : p ≠ k := fun h => hmem (h ▸ hp_mem)
      have hndvd : ¬ p ∣ k := fun hd =>
        hne ((hp.eq_one_or_self_of_dvd p hd).resolve_left hp_prime.ne_one)
      have hmod : k % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      exact bne_iff_ne.mpr hmod
  · intro h
    unfold isPrimeSmall at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hmem | ⟨h2, hall⟩
    · have hmem' : k ∈ smallPrimes := List.elem_iff.mp hmem
      simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hmem'
      rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · by_contra hnp
      have hm_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : k.minFac ∣ k := Nat.minFac_dvd k
      have hm_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
      have hm_le : k.minFac ≤ 24 := by nlinarith
      have hfin : ∀ m ≤ 24, m.Prime → m ∈ smallPrimes := by decide
      have hm_mem : k.minFac ∈ smallPrimes := hfin k.minFac hm_le hm_prime
      have hmod := List.all_eq_true.mp hall k.minFac hm_mem
      have hmod0 : k % k.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
      rw [bne_iff_ne] at hmod
      exact hmod hmod0

private def countPrimesAux : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len == 0 then 0 else if isPrimeSmall lo then 1 else 0
  | fuel + 1, lo, len =>
    if len ≤ 1 then
      if len == 0 then 0 else if isPrimeSmall lo then 1 else 0
    else
      let half := len / 2
      countPrimesAux fuel lo half + countPrimesAux fuel (lo + half) (len - half)

private theorem countPrimesAux_eq_card (fuel : ℕ) :
    ∀ lo len, len ≤ 2 ^ fuel →
      countPrimesAux fuel lo len =
        ((Finset.Ico lo (lo + len)).filter (fun k => isPrimeSmall k = true)).card := by
  induction fuel with
  | zero =>
    intro lo len hlen
    have hle1 : len = 0 ∨ len = 1 := by omega
    rcases hle1 with rfl | rfl
    · simp [countPrimesAux]
    · simp only [countPrimesAux, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [show Finset.Ico lo (lo + 1) = {lo} by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
      by_cases hp : isPrimeSmall lo = true
      · simp [hp, Finset.filter_singleton]
      · simp [hp, Finset.filter_singleton]
  | succ fuel ih =>
    intro lo len hlen
    unfold countPrimesAux
    by_cases h1 : len ≤ 1
    · simp only [h1, ↓reduceIte]
      have hle1 : len = 0 ∨ len = 1 := by omega
      rcases hle1 with rfl | rfl
      · simp
      · simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [show Finset.Ico lo (lo + 1) = {lo} by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        by_cases hp : isPrimeSmall lo = true
        · simp [hp, Finset.filter_singleton]
        · simp [hp, Finset.filter_singleton]
    · simp only [h1, ↓reduceIte]
      set half := len / 2
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by ring
      have hlo : half ≤ 2 ^ fuel := by omega
      have hhi : len - half ≤ 2 ^ fuel := by omega
      rw [ih lo half hlo, ih (lo + half) (len - half) hhi]
      have hunion : Finset.Ico lo (lo + len) =
          Finset.Ico lo (lo + half) ∪ Finset.Ico (lo + half) (lo + half + (len - half)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico lo (lo + half))
          (Finset.Ico (lo + half) (lo + half + (len - half))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private def piSmall (n : ℕ) : ℕ := countPrimesAux 10 0 (n + 1)

private theorem primeCounting_eq_piSmall {n : ℕ} (hn : n ≤ 600) :
    Nat.primeCounting n = piSmall n := by
  unfold Nat.primeCounting Nat.primeCounting' piSmall
  rw [Nat.count_eq_card_filter_range, countPrimesAux_eq_card 10 0 (n + 1) (by omega),
    zero_add, Nat.Ico_zero_eq_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hlt, hp⟩ => ⟨hlt, (isPrimeSmall_iff (by omega)).mp hp⟩,
         fun ⟨hlt, hp⟩ => ⟨hlt, (isPrimeSmall_iff (by omega)).mpr hp⟩⟩

private theorem h_low_check : (List.range' 1 65).all (fun x => decide (x < piSmall (5 * x))) = true := by
  decide

private theorem h_mid_0 : (List.range' 73 8).all (fun x => decide (piSmall (5 * x) < x)) = true := by decide
private theorem h_mid_1 : (List.range' 81 8).all (fun x => decide (piSmall (5 * x) < x)) = true := by decide
private theorem h_mid_2 : (List.range' 89 8).all (fun x => decide (piSmall (5 * x) < x)) = true := by decide
private theorem h_mid_3 : (List.range' 97 8).all (fun x => decide (piSmall (5 * x) < x)) = true := by decide
private theorem h_mid_4 : (List.range' 105 8).all (fun x => decide (piSmall (5 * x) < x)) = true := by decide
private theorem h_mid_5 : (List.range' 113 8).all (fun x => decide (piSmall (5 * x) < x)) = true := by decide

private theorem h_mid_check {x : ℕ} (hlo : 73 ≤ x) (hhi : x ≤ 120) : piSmall (5 * x) < x := by
  by_cases c0 : x < 81
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp h_mid_0 x (List.mem_range'.mpr ⟨x - 73, by omega, by omega⟩))
  · by_cases c1 : x < 89
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp h_mid_1 x (List.mem_range'.mpr ⟨x - 81, by omega, by omega⟩))
    · by_cases c2 : x < 97
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp h_mid_2 x (List.mem_range'.mpr ⟨x - 89, by omega, by omega⟩))
      · by_cases c3 : x < 105
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp h_mid_3 x (List.mem_range'.mpr ⟨x - 97, by omega, by omega⟩))
        · by_cases c4 : x < 113
          · exact decide_eq_true_eq.mp (List.all_eq_true.mp h_mid_4 x (List.mem_range'.mpr ⟨x - 105, by omega, by omega⟩))
          · exact decide_eq_true_eq.mp (List.all_eq_true.mp h_mid_5 x (List.mem_range'.mpr ⟨x - 113, by omega, by omega⟩))

private theorem lt_primeCounting_five_mul {x : ℕ} (hx1 : 1 ≤ x) (hx65 : x ≤ 65) :
    x < π (5 * x) := by
  rw [primeCounting_eq_piSmall (by omega)]
  have hmem : x ∈ List.range' 1 65 := List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h_low_check x hmem)

private theorem primeCounting_five_mul_lt {x : ℕ} (hx : 73 ≤ x) :
    π (5 * x) < x := by
  by_cases h120 : x ≤ 120
  · rw [primeCounting_eq_piSmall (by omega)]
    exact h_mid_check hx h120
  · have h5 := five_mul_primeCounting_lt_of_ge_600 (N := 5 * x) (by omega)
    omega

private def piWin (s : ℕ) : ℕ :=
  if s ≤ 330 then 66
  else if s ≤ 336 then 67
  else if s ≤ 346 then 68
  else if s ≤ 348 then 69
  else if s ≤ 352 then 70
  else if s ≤ 358 then 71
  else 72

private theorem h_win_0 : (List.range' 330 16).all (fun s => piWin s == piSmall s) = true := by decide
private theorem h_win_1 : (List.range' 346 15).all (fun s => piWin s == piSmall s) = true := by decide

private theorem primeCounting_eq_piWin {s : ℕ} (hlo : 330 ≤ s) (hhi : s ≤ 360) :
    π s = piWin s := by
  rw [primeCounting_eq_piSmall (by omega)]
  by_cases hs : s < 346
  · have hmem : s ∈ List.range' 330 16 := List.mem_range'.mpr ⟨s - 330, by omega, by omega⟩
    exact (beq_iff_eq.mp (List.all_eq_true.mp h_win_0 s hmem)).symm
  · have hmem : s ∈ List.range' 346 15 := List.mem_range'.mpr ⟨s - 346, by omega, by omega⟩
    exact (beq_iff_eq.mp (List.all_eq_true.mp h_win_1 s hmem)).symm

private theorem pi_360 : π 360 = 72 := by
  rw [primeCounting_eq_piWin (by omega) (by omega)]; rfl

-- Step 3: Window contraction into [66, 72]
private theorem aGeneral_succ5 (v : Fin 5 → ℕ) (i : ℕ) :
    aGeneral v (i + 5) =
      π (aGeneral v (i + 4) + aGeneral v (i + 3) + aGeneral v (i + 2) +
          aGeneral v (i + 1) + aGeneral v i) := rfl

private theorem aGeneral_pos (v : Fin 5 → ℕ) (hv : ∀ i, 0 < v i) : ∀ n, 0 < aGeneral v n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact hv 0
    | 1 => exact hv 1
    | 2 => exact hv 2
    | 3 => exact hv 3
    | 4 => exact hv 4
    | i + 5 =>
      rw [aGeneral_succ5]
      have h0 := ih i (by omega)
      have h1 := ih (i + 1) (by omega)
      have h2 := ih (i + 2) (by omega)
      have h3 := ih (i + 3) (by omega)
      have h4 := ih (i + 4) (by omega)
      have hsum : 5 ≤ aGeneral v (i + 4) + aGeneral v (i + 3) + aGeneral v (i + 2) +
          aGeneral v (i + 1) + aGeneral v i := by omega
      have hpi : 1 < π 5 := by
        simpa using lt_primeCounting_five_mul (x := 1) (by omega) (by omega)
      have hmono := Nat.monotone_primeCounting hsum
      omega

private theorem le_of_window_le (v : Fin 5 → ℕ) (n M : ℕ) (hM : 72 ≤ M)
    (hw : ∀ j < 5, aGeneral v (n + j) ≤ M) : ∀ k ≥ n, aGeneral v k ≤ M := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd : d < 5
    · exact hw d hd
    · have h5 : n + d = (n + (d - 5)) + 5 := by omega
      rw [h5, aGeneral_succ5]
      have h0 := ih (d - 5) (by omega)
      have h1 := ih (d - 4) (by omega)
      have h2 := ih (d - 3) (by omega)
      have h3 := ih (d - 2) (by omega)
      have h4 := ih (d - 1) (by omega)
      have hsum : aGeneral v (n + (d - 5) + 4) + aGeneral v (n + (d - 5) + 3) +
          aGeneral v (n + (d - 5) + 2) + aGeneral v (n + (d - 5) + 1) +
          aGeneral v (n + (d - 5)) ≤ 5 * M := by
        have e1 : n + (d - 5) + 1 = n + (d - 4) := by omega
        have e2 : n + (d - 5) + 2 = n + (d - 3) := by omega
        have e3 : n + (d - 5) + 3 = n + (d - 2) := by omega
        have e4 : n + (d - 5) + 4 = n + (d - 1) := by omega
        rw [e1, e2, e3, e4]; omega
      have hmono := Nat.monotone_primeCounting hsum
      by_cases hM72 : M = 72
      · subst hM72; rw [show 5 * 72 = 360 by rfl, pi_360] at hmono; exact hmono
      · have hlt := primeCounting_five_mul_lt (x := M) (by omega)
        omega

private theorem eventually_le_72 (v : Fin 5 → ℕ) :
    ∃ N, ∀ k ≥ N, aGeneral v k ≤ 72 := by
  suffices ∀ B, ∀ N, (∀ k ≥ N, aGeneral v k ≤ 72 + B) → ∃ N', ∀ k ≥ N', aGeneral v k ≤ 72 by
    let M0 := max 72 (max (v 0) (max (v 1) (max (v 2) (max (v 3) (v 4)))))
    have hinit : ∀ j < 5, aGeneral v (0 + j) ≤ M0 := by
      intro j hj
      interval_cases j <;> simp [aGeneral, M0]
    have hall := le_of_window_le v 0 M0 (le_max_left _ _) hinit
    exact this (M0 - 72) 0 (fun k hk => by have := hall k hk; omega)
  intro B
  induction B with
  | zero => intro N hN; exact ⟨N, by simpa using hN⟩
  | succ B ih =>
    intro N hN
    apply ih (N + 5)
    intro k hk
    have h5 : k = (k - 5) + 5 := by omega
    rw [h5, aGeneral_succ5]
    have h0 := hN (k - 5) (by omega)
    have h1 := hN (k - 5 + 1) (by omega)
    have h2 := hN (k - 5 + 2) (by omega)
    have h3 := hN (k - 5 + 3) (by omega)
    have h4 := hN (k - 5 + 4) (by omega)
    have hsum : aGeneral v (k - 5 + 4) + aGeneral v (k - 5 + 3) + aGeneral v (k - 5 + 2) +
        aGeneral v (k - 5 + 1) + aGeneral v (k - 5) ≤ 5 * (72 + (B + 1)) := by omega
    have hmono := Nat.monotone_primeCounting hsum
    have hlt := primeCounting_five_mul_lt (x := 72 + (B + 1)) (by omega)
    omega

private theorem eventually_ge_66 (v : Fin 5 → ℕ) (hv : ∀ i, 0 < v i) :
    ∃ N, ∀ k ≥ N, 66 ≤ aGeneral v k := by
  suffices ∀ d, d ≤ 65 → ∀ N, (∀ k ≥ N, 66 - d ≤ aGeneral v k) → ∃ N', ∀ k ≥ N', 66 ≤ aGeneral v k by
    exact this 65 (by omega) 0 (fun k _ => by have := aGeneral_pos v hv k; omega)
  intro d
  induction d with
  | zero => intro _ N hN; exact ⟨N, by simpa using hN⟩
  | succ d ih =>
    intro hd N hN
    apply ih (by omega) (N + 5)
    intro k hk
    have h5 : k = (k - 5) + 5 := by omega
    rw [h5, aGeneral_succ5]
    have h0 := hN (k - 5) (by omega)
    have h1 := hN (k - 5 + 1) (by omega)
    have h2 := hN (k - 5 + 2) (by omega)
    have h3 := hN (k - 5 + 3) (by omega)
    have h4 := hN (k - 5 + 4) (by omega)
    have hsum : 5 * (66 - (d + 1)) ≤ aGeneral v (k - 5 + 4) + aGeneral v (k - 5 + 3) +
        aGeneral v (k - 5 + 2) + aGeneral v (k - 5 + 1) + aGeneral v (k - 5) := by omega
    have hmono := Nat.monotone_primeCounting hsum
    have hlt := lt_primeCounting_five_mul (x := 66 - (d + 1)) (by omega) (by omega)
    omega

-- Step 4: Finite basin [66, 72]^5 converges in 14 steps to a constant in {66, 67, 68, 70, 71, 72}
private def step5 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (x0, x1, x2, x3, x4) := s
  (x1, x2, x3, x4, piWin (x4 + x3 + x2 + x1 + x0))

private def isFixedTarget (c : ℕ) : Bool :=
  c == 66 || c == 67 || c == 68 || c == 70 || c == 71 || c == 72

private def isConstantFixed (s : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x0, x1, x2, x3, x4) := s
  x0 == x1 && x1 == x2 && x2 == x3 && x3 == x4 && isFixedTarget x0

private def iter14 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  step5 (step5 (step5 (step5 (step5 (step5 (step5
    (step5 (step5 (step5 (step5 (step5 (step5 (step5 s)))))))))))))

private def checkBasinPair (x0 x1 : ℕ) : Bool :=
  (List.range' 66 7).all fun x2 =>
    (List.range' 66 7).all fun x3 =>
      (List.range' 66 7).all fun x4 =>
        isConstantFixed (iter14 (x0, x1, x2, x3, x4))

private theorem h_bp_0_0 : checkBasinPair 66 66 = true := by decide
private theorem h_bp_0_1 : checkBasinPair 66 67 = true := by decide
private theorem h_bp_0_2 : checkBasinPair 66 68 = true := by decide
private theorem h_bp_0_3 : checkBasinPair 66 69 = true := by decide
private theorem h_bp_0_4 : checkBasinPair 66 70 = true := by decide
private theorem h_bp_0_5 : checkBasinPair 66 71 = true := by decide
private theorem h_bp_0_6 : checkBasinPair 66 72 = true := by decide
private theorem h_bp_1_0 : checkBasinPair 67 66 = true := by decide
private theorem h_bp_1_1 : checkBasinPair 67 67 = true := by decide
private theorem h_bp_1_2 : checkBasinPair 67 68 = true := by decide
private theorem h_bp_1_3 : checkBasinPair 67 69 = true := by decide
private theorem h_bp_1_4 : checkBasinPair 67 70 = true := by decide
private theorem h_bp_1_5 : checkBasinPair 67 71 = true := by decide
private theorem h_bp_1_6 : checkBasinPair 67 72 = true := by decide
private theorem h_bp_2_0 : checkBasinPair 68 66 = true := by decide
private theorem h_bp_2_1 : checkBasinPair 68 67 = true := by decide
private theorem h_bp_2_2 : checkBasinPair 68 68 = true := by decide
private theorem h_bp_2_3 : checkBasinPair 68 69 = true := by decide
private theorem h_bp_2_4 : checkBasinPair 68 70 = true := by decide
private theorem h_bp_2_5 : checkBasinPair 68 71 = true := by decide
private theorem h_bp_2_6 : checkBasinPair 68 72 = true := by decide
private theorem h_bp_3_0 : checkBasinPair 69 66 = true := by decide
private theorem h_bp_3_1 : checkBasinPair 69 67 = true := by decide
private theorem h_bp_3_2 : checkBasinPair 69 68 = true := by decide
private theorem h_bp_3_3 : checkBasinPair 69 69 = true := by decide
private theorem h_bp_3_4 : checkBasinPair 69 70 = true := by decide
private theorem h_bp_3_5 : checkBasinPair 69 71 = true := by decide
private theorem h_bp_3_6 : checkBasinPair 69 72 = true := by decide
private theorem h_bp_4_0 : checkBasinPair 70 66 = true := by decide
private theorem h_bp_4_1 : checkBasinPair 70 67 = true := by decide
private theorem h_bp_4_2 : checkBasinPair 70 68 = true := by decide
private theorem h_bp_4_3 : checkBasinPair 70 69 = true := by decide
private theorem h_bp_4_4 : checkBasinPair 70 70 = true := by decide
private theorem h_bp_4_5 : checkBasinPair 70 71 = true := by decide
private theorem h_bp_4_6 : checkBasinPair 70 72 = true := by decide
private theorem h_bp_5_0 : checkBasinPair 71 66 = true := by decide
private theorem h_bp_5_1 : checkBasinPair 71 67 = true := by decide
private theorem h_bp_5_2 : checkBasinPair 71 68 = true := by decide
private theorem h_bp_5_3 : checkBasinPair 71 69 = true := by decide
private theorem h_bp_5_4 : checkBasinPair 71 70 = true := by decide
private theorem h_bp_5_5 : checkBasinPair 71 71 = true := by decide
private theorem h_bp_5_6 : checkBasinPair 71 72 = true := by decide
private theorem h_bp_6_0 : checkBasinPair 72 66 = true := by decide
private theorem h_bp_6_1 : checkBasinPair 72 67 = true := by decide
private theorem h_bp_6_2 : checkBasinPair 72 68 = true := by decide
private theorem h_bp_6_3 : checkBasinPair 72 69 = true := by decide
private theorem h_bp_6_4 : checkBasinPair 72 70 = true := by decide
private theorem h_bp_6_5 : checkBasinPair 72 71 = true := by decide
private theorem h_bp_6_6 : checkBasinPair 72 72 = true := by decide

private theorem basin_converges {x0 x1 x2 x3 x4 : ℕ}
    (h0 : 66 ≤ x0 ∧ x0 ≤ 72) (h1 : 66 ≤ x1 ∧ x1 ≤ 72) (h2 : 66 ≤ x2 ∧ x2 ≤ 72)
    (h3 : 66 ≤ x3 ∧ x3 ≤ 72) (h4 : 66 ≤ x4 ∧ x4 ≤ 72) :
    isConstantFixed (iter14 (x0, x1, x2, x3, x4)) = true := by
  have hpair : checkBasinPair x0 x1 = true := by
    have hx0 : x0 = 66 ∨ x0 = 67 ∨ x0 = 68 ∨ x0 = 69 ∨ x0 = 70 ∨ x0 = 71 ∨ x0 = 72 := by omega
    have hx1 : x1 = 66 ∨ x1 = 67 ∨ x1 = 68 ∨ x1 = 69 ∨ x1 = 70 ∨ x1 = 71 ∨ x1 = 72 := by omega
    rcases hx0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_0_0
      · exact h_bp_0_1
      · exact h_bp_0_2
      · exact h_bp_0_3
      · exact h_bp_0_4
      · exact h_bp_0_5
      · exact h_bp_0_6
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_1_0
      · exact h_bp_1_1
      · exact h_bp_1_2
      · exact h_bp_1_3
      · exact h_bp_1_4
      · exact h_bp_1_5
      · exact h_bp_1_6
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_2_0
      · exact h_bp_2_1
      · exact h_bp_2_2
      · exact h_bp_2_3
      · exact h_bp_2_4
      · exact h_bp_2_5
      · exact h_bp_2_6
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_3_0
      · exact h_bp_3_1
      · exact h_bp_3_2
      · exact h_bp_3_3
      · exact h_bp_3_4
      · exact h_bp_3_5
      · exact h_bp_3_6
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_4_0
      · exact h_bp_4_1
      · exact h_bp_4_2
      · exact h_bp_4_3
      · exact h_bp_4_4
      · exact h_bp_4_5
      · exact h_bp_4_6
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_5_0
      · exact h_bp_5_1
      · exact h_bp_5_2
      · exact h_bp_5_3
      · exact h_bp_5_4
      · exact h_bp_5_5
      · exact h_bp_5_6
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_bp_6_0
      · exact h_bp_6_1
      · exact h_bp_6_2
      · exact h_bp_6_3
      · exact h_bp_6_4
      · exact h_bp_6_5
      · exact h_bp_6_6
  have m2 : x2 ∈ List.range' 66 7 := List.mem_range'.mpr ⟨x2 - 66, by omega, by omega⟩
  have m3 : x3 ∈ List.range' 66 7 := List.mem_range'.mpr ⟨x3 - 66, by omega, by omega⟩
  have m4 : x4 ∈ List.range' 66 7 := List.mem_range'.mpr ⟨x4 - 66, by omega, by omega⟩
  exact List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp hpair x2 m2) x3 m3) x4 m4

private noncomputable def winTuple (v : Fin 5 → ℕ) (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (aGeneral v n, aGeneral v (n + 1), aGeneral v (n + 2), aGeneral v (n + 3), aGeneral v (n + 4))

private theorem winTuple_step (v : Fin 5 → ℕ) (n : ℕ)
    (h : ∀ j < 5, 66 ≤ aGeneral v (n + j) ∧ aGeneral v (n + j) ≤ 72) :
    winTuple v (n + 1) = step5 (winTuple v n) := by
  unfold winTuple step5
  simp only [Prod.mk.injEq, true_and]
  have h5 : n + 1 + 4 = n + 5 := by omega
  rw [h5, aGeneral_succ5]
  have h0 : 66 ≤ aGeneral v n ∧ aGeneral v n ≤ 72 := by simpa using h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  exact primeCounting_eq_piWin (by omega) (by omega)

private theorem winTuple_iter14 (v : Fin 5 → ℕ) (N : ℕ)
    (h : ∀ k ≥ N, 66 ≤ aGeneral v k ∧ aGeneral v k ≤ 72) :
    winTuple v (N + 14) = iter14 (winTuple v N) := by
  have step_at : ∀ d, winTuple v (N + (d + 1)) = step5 (winTuple v (N + d)) := fun d => by
    rw [show N + (d + 1) = (N + d) + 1 by omega]
    exact winTuple_step v (N + d) (fun j _ => h (N + d + j) (by omega))
  unfold iter14
  rw [step_at 13, step_at 12, step_at 11, step_at 10, step_at 9, step_at 8, step_at 7,
      step_at 6, step_at 5, step_at 4, step_at 3, step_at 2, step_at 1, step_at 0]
  simp

private theorem fixed_point_pi {c : ℕ} (hc : c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ)) :
    π (5 * c) = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [primeCounting_eq_piWin (by omega) (by omega)]; rfl)

private theorem constant_forever (v : Fin 5 → ℕ) (N c : ℕ)
    (hc : c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ))
    (hw : winTuple v N = (c, c, c, c, c)) :
    ∀ k ≥ N, aGeneral v k = c := by
  unfold winTuple at hw
  simp only [Prod.mk.injEq] at hw
  obtain ⟨h0, h1, h2, h3, h4⟩ := hw
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simpa using h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | i + 5 =>
      rw [show N + (i + 5) = (N + i) + 5 by omega, aGeneral_succ5]
      have a0 := ih i (by omega)
      have a1 := ih (i + 1) (by omega)
      have a2 := ih (i + 2) (by omega)
      have a3 := ih (i + 3) (by omega)
      have a4 := ih (i + 4) (by omega)
      rw [show N + i + 4 = N + (i + 4) by omega,
          show N + i + 3 = N + (i + 3) by omega,
          show N + i + 2 = N + (i + 2) by omega,
          show N + i + 1 = N + (i + 1) by omega,
          a4, a3, a2, a1, a0,
          show c + c + c + c + c = 5 * c by omega]
      exact fixed_point_pi hc

/--
Starting with other values of $a(1)$, $a(2)$, $a(3)$, $a(4)$, $a(5)$ what behaviors are possible?
Does the sequence always stick at a single integer after some point, or can it go into a loop,
or is there a third pattern?
-/
theorem conjecture :
  ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ),
  ∀ᶠ n in Filter.atTop, aGeneral v n = c := by
  intro v hv
  obtain ⟨N1, hN1⟩ := eventually_le_72 v
  obtain ⟨N2, hN2⟩ := eventually_ge_66 v hv
  let N := max N1 N2
  have hbox : ∀ k ≥ N, 66 ≤ aGeneral v k ∧ aGeneral v k ≤ 72 := fun k hk =>
    ⟨hN2 k (le_trans (le_max_right N1 N2) hk), hN1 k (le_trans (le_max_left N1 N2) hk)⟩
  have h14 := winTuple_iter14 v N hbox
  have hconv := basin_converges (hbox N (by omega)) (hbox (N + 1) (by omega))
    (hbox (N + 2) (by omega)) (hbox (N + 3) (by omega)) (hbox (N + 4) (by omega))
  change isConstantFixed (iter14 (winTuple v N)) = true at hconv
  rw [← h14] at hconv
  unfold winTuple isConstantFixed isFixedTarget at hconv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hconv
  obtain ⟨⟨⟨⟨he01, he12⟩, he23⟩, he34⟩, htarget⟩ := hconv
  let c := aGeneral v (N + 14)
  have hc : c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases htarget with ((((h | h) | h) | h) | h) | h <;> simp [c, h]
  have hconst : winTuple v (N + 14) = (c, c, c, c, c) := by
    unfold winTuple
    simp only [Prod.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · exact he01.symm
    · exact (he01.trans he12).symm
    · exact ((he01.trans he12).trans he23).symm
    · exact (((he01.trans he12).trans he23).trans he34).symm
  refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨N + 14, constant_forever v (N + 14) c hc hconst⟩⟩

end OeisA100478

#print axioms OeisA100478.conjecture
