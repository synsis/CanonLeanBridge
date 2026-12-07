import Mathlib

/-!
# Standalone Lean 4 Proof of `Erdos1033.erdos_1033.variants.erdos_laskar`

Target: `FormalConjectures/ErdosProblems/1033.lean#L93-L96`
(`Erdos1033.erdos_1033.variants.erdos_laskar`, `@[category research solved, AMS 5]`).

Proof:
Deterministic regular circulant blow-up of the 5-vertex butterfly graph (two triangles `ABC` and
`ADE` sharing vertex `A`), with rational block ratios `(4273, 2472, 709, 1273, 1273) / 10000` and
circulant bipartite densities `f_AC = 435 / 1000` and `f_DE = 301 / 1000`, plus `< 10^7` isolated
remainder vertices.
- Edge count (via handshaking): `4 * |E(G_n)| = (10^14 + 794096000) * m^2 > n^2` for all
  `n ≥ 4 * 10^12` (where `m = n / 10^7`).
- Every triangle lies in `{A, B, C}` (degree sum `14639170 * m`) or `{A, D, E}` (degree sum
  `14638761 * m`). Since `14639170 / 10^7 = 1.463917 < 2 * (√3 - 1) ≈ 1.4641016`, every triangle
  has degree sum `≤ 2 * (√3 - 1) * n` (yielding the theorem with `C = 0`).
-/

open Filter Finset SimpleGraph
open scoped Classical

namespace Erdos1033

private abbrev qC : ℕ := 1000
private abbrev kaC : ℕ := 4273
private abbrev kbC : ℕ := 2472
private abbrev kcC : ℕ := 709
private abbrev kdC : ℕ := 1273
private abbrev pacC : ℕ := 435
private abbrev pdeC : ℕ := 301
private abbrev QC : ℕ := 10000000

-- Block boundaries scaled by `m` (with `qC * (kaC + kbC + kcC + kdC + kdC) = QC`).
private def b1 (m : ℕ) : ℕ := 4273000 * m
private def b2 (m : ℕ) : ℕ := 6745000 * m
private def b3 (m : ℕ) : ℕ := 7454000 * m
private def b4 (m : ℕ) : ℕ := 8727000 * m
private def b5 (m : ℕ) : ℕ := 10000000 * m

/-- Partition `Fin n` into 5 active parts (`0..4`) plus isolated remainder (`5`). -/
private def vPart {n : ℕ} (m : ℕ) (v : Fin n) : Fin 6 :=
  if v.1 < b1 m then 0
  else if v.1 < b2 m then 1
  else if v.1 < b3 m then 2
  else if v.1 < b4 m then 3
  else if v.1 < b5 m then 4
  else 5

/-- Local 0-based index of `v` within its block. -/
private def vIdx {n : ℕ} (m : ℕ) (v : Fin n) : ℕ :=
  if v.1 < b1 m then v.1
  else if v.1 < b2 m then v.1 - b1 m
  else if v.1 < b3 m then v.1 - b2 m
  else if v.1 < b4 m then v.1 - b3 m
  else if v.1 < b5 m then v.1 - b4 m
  else v.1 - b5 m

/-- Symmetric adjacency relation on the 5 active parts with circulant densities on `(0, 2)` and `(3, 4)`. -/
private def bfAdj {n : ℕ} (m : ℕ) (u v : Fin n) : Prop :=
  let pu := vPart m u
  let pv := vPart m v
  (pu = 0 ∧ pv = 1) ∨ (pu = 1 ∧ pv = 0) ∨
  (pu = 1 ∧ pv = 2) ∨ (pu = 2 ∧ pv = 1) ∨
  (pu = 0 ∧ pv = 3) ∨ (pu = 3 ∧ pv = 0) ∨
  (pu = 0 ∧ pv = 4) ∨ (pu = 4 ∧ pv = 0) ∨
  ((pu = 0 ∧ pv = 2) ∨ (pu = 2 ∧ pv = 0)) ∧ (vIdx m u + vIdx m v) % qC < pacC ∨
  ((pu = 3 ∧ pv = 4) ∨ (pu = 4 ∧ pv = 3)) ∧ (vIdx m u + vIdx m v) % qC < pdeC

private def bfGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj := bfAdj (n / QC)
  symm := ⟨fun u v h => by
    dsimp [bfAdj] at h ⊢
    rcases h with h | h | h | h | h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))))
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
      · rwa [Nat.add_comm]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))))))
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
      · rwa [Nat.add_comm]⟩
  loopless := ⟨fun u hu => by
    dsimp [bfAdj] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ <;>
    · rw [h1] at h2; cases h2⟩

/-! ### Circulant counting lemma -/

private lemma card_circulant_block {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (i : ℕ) :
    ((Finset.range q).filter (fun t => (i + t) % q < p)).card = p := by
  let g : ℕ → ℕ := fun t => (i + t) % q
  let gInv : ℕ → ℕ := fun s => (s + q - i % q) % q
  have hbij : Finset.card ((Finset.range q).filter (fun t => g t < p)) =
      Finset.card (Finset.range p) := by
    refine Finset.card_bij (fun t _ => g t) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · intro t₁ ht₁ t₂ ht₂ hEq
      have h1 : t₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
      have h2 : t₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
      have hmod1 : (i + t₁) % q = (i % q + t₁) % q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
      have hmod2 : (i + t₂) % q = (i % q + t₂) % q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
      have hi : i % q < q := Nat.mod_lt i hq
      dsimp [g] at hEq
      rw [hmod1, hmod2] at hEq
      have hsub : ∀ a b, a < q → b < q → (a + b) % q = if a + b < q then a + b else a + b - q := by
        intro a b ha hb
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have h1' : a + b - q < q := by omega
          have h2' : a + b = (a + b - q) + q := by omega
          rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt h1']
          omega
      rw [hsub (i % q) t₁ hi h1, hsub (i % q) t₂ hi h2] at hEq
      split_ifs at hEq <;> omega
    · intro s hs
      have hs_lt : s < p := Finset.mem_range.mp hs
      have hsq : s < q := lt_of_lt_of_le hs_lt hp
      have hi : i % q < q := Nat.mod_lt i hq
      have hcalc : g (gInv s) = s := by
        dsimp [g, gInv]
        have hsum : i % q + (s + q - i % q) = s + q := by omega
        calc (i + (s + q - i % q) % q) % q
            = (i % q + (s + q - i % q) % q % q) % q := Nat.add_mod i _ q
          _ = (i % q + (s + q - i % q) % q) % q := by rw [Nat.mod_mod]
          _ = (i % q % q + (s + q - i % q) % q) % q := by rw [Nat.mod_mod]
          _ = (i % q + (s + q - i % q)) % q := (Nat.add_mod (i % q) _ q).symm
          _ = (s + q) % q := by rw [hsum]
          _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsq]
      refine ⟨gInv s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩, hcalc⟩
      rw [hcalc]
      exact hs_lt
  simpa [Finset.card_range] using hbij

private lemma card_circulant_mul {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (i : ℕ) :
    ∀ K : ℕ, ((Finset.range (q * K)).filter (fun j => (i + j) % q < p)).card = p * K := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.range (q * (K + 1)) = Finset.range (q * K) ∪
        Finset.Ico (q * K) (q * K + q) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : q * (K + 1) = q * K + q := by ring
      omega
    have hdisj : Disjoint (Finset.range (q * K)) (Finset.Ico (q * K) (q * K + q)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih]
    have hshift : ((Finset.Ico (q * K) (q * K + q)).filter (fun j => (i + j) % q < p)).card =
        ((Finset.range q).filter (fun t => (i + t) % q < p)).card := by
      refine Finset.card_bij (fun j _ => j - q * K) ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hI := Finset.mem_Ico.mp hj'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hjeq : i + j = (i + (j - q * K)) + q * K := by omega
        have hmod : (i + j) % q = (i + (j - q * K)) % q := by
          rw [hjeq, Nat.add_mul_mod_self_left]
        rw [← hmod]
        exact hj'.2
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1
        omega
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        have htlt := Finset.mem_range.mp ht'.1
        refine ⟨q * K + t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        have hmod : (i + (q * K + t)) % q = (i + t) % q := by
          rw [show i + (q * K + t) = (i + t) + q * K by ring, Nat.add_mul_mod_self_left]
        rw [hmod]
        exact ht'.2
    rw [hshift, card_circulant_block hq hp i]
    ring

/-! ### Block fibers and exact vertex degrees -/

private def partSet (n : ℕ) (k : Fin 6) : Finset (Fin n) :=
  Finset.univ.filter (fun v => vPart (n / QC) v = k)

private lemma b5_le (n : ℕ) : b5 (n / QC) ≤ n := by
  dsimp [b5, QC]
  exact Nat.mul_div_le n 10000000

private lemma card_part_Ico {n a b : ℕ} (_hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun v : Fin n => a ≤ v.1 ∧ v.1 < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun v : Fin n => a ≤ v.1 ∧ v.1 < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ hEq
      exact Fin.ext hEq
    · intro x hx
      have hx' := Finset.mem_Ico.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hx'.2 hbn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma vPart_eq_0_iff {n : ℕ} (m : ℕ) (v : Fin n) :
    vPart m v = 0 ↔ v.1 < b1 m := by
  unfold vPart b1 b2 b3 b4 b5
  by_cases h1 : v.1 < 4273000 * m
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 6745000 * m
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 7454000 * m
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 8727000 * m
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v.1 < 10000000 * m <;> simp [h5]

private lemma vPart_eq_1_iff {n : ℕ} (m : ℕ) (v : Fin n) :
    vPart m v = 1 ↔ b1 m ≤ v.1 ∧ v.1 < b2 m := by
  unfold vPart b1 b2 b3 b4 b5
  by_cases h1 : v.1 < 4273000 * m
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 6745000 * m
    · simp [h2]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 7454000 * m
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 8727000 * m
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v.1 < 10000000 * m <;> simp [h5]

private lemma vPart_eq_2_iff {n : ℕ} (m : ℕ) (v : Fin n) :
    vPart m v = 2 ↔ b2 m ≤ v.1 ∧ v.1 < b3 m := by
  unfold vPart b1 b2 b3 b4 b5
  by_cases h1 : v.1 < 4273000 * m
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 6745000 * m
    · simp only [h2, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 7454000 * m
      · simp [h3]; omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 8727000 * m
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v.1 < 10000000 * m <;> simp [h5]

private lemma vPart_eq_3_iff {n : ℕ} (m : ℕ) (v : Fin n) :
    vPart m v = 3 ↔ b3 m ≤ v.1 ∧ v.1 < b4 m := by
  unfold vPart b1 b2 b3 b4 b5
  by_cases h1 : v.1 < 4273000 * m
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 6745000 * m
    · simp only [h2, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 7454000 * m
      · simp only [h3, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 8727000 * m
        · simp [h4]; omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v.1 < 10000000 * m <;> simp [h5]

private lemma vPart_eq_4_iff {n : ℕ} (m : ℕ) (v : Fin n) :
    vPart m v = 4 ↔ b4 m ≤ v.1 ∧ v.1 < b5 m := by
  unfold vPart b1 b2 b3 b4 b5
  by_cases h1 : v.1 < 4273000 * m
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.1 < 6745000 * m
    · simp only [h2, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v.1 < 7454000 * m
      · simp only [h3, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v.1 < 8727000 * m
        · simp only [h4, ↓reduceIte]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v.1 < 10000000 * m
          · simp [h5]; omega
          · simp [h5]

private lemma vIdx_of_lt_b1 {n : ℕ} {m : ℕ} {v : Fin n} (h : v.1 < b1 m) :
    vIdx m v = v.1 := by
  unfold vIdx; simp [h]

private lemma vIdx_of_part2 {n : ℕ} {m : ℕ} {v : Fin n} (h1 : b2 m ≤ v.1) (h2 : v.1 < b3 m) :
    vIdx m v = v.1 - b2 m := by
  dsimp [vIdx, b1, b2, b3, b4, b5] at h1 h2 ⊢
  simp [show ¬ v.1 < 4273000 * m by omega, show ¬ v.1 < 6745000 * m by omega, h2]

private lemma vIdx_of_part3 {n : ℕ} {m : ℕ} {v : Fin n} (h1 : b3 m ≤ v.1) (h2 : v.1 < b4 m) :
    vIdx m v = v.1 - b3 m := by
  dsimp [vIdx, b1, b2, b3, b4, b5] at h1 h2 ⊢
  simp [show ¬ v.1 < 4273000 * m by omega, show ¬ v.1 < 6745000 * m by omega,
    show ¬ v.1 < 7454000 * m by omega, h2]

private lemma vIdx_of_part4 {n : ℕ} {m : ℕ} {v : Fin n} (h1 : b4 m ≤ v.1) (h2 : v.1 < b5 m) :
    vIdx m v = v.1 - b4 m := by
  dsimp [vIdx, b1, b2, b3, b4, b5] at h1 h2 ⊢
  simp [show ¬ v.1 < 4273000 * m by omega, show ¬ v.1 < 6745000 * m by omega,
    show ¬ v.1 < 7454000 * m by omega, show ¬ v.1 < 8727000 * m by omega, h2]

private lemma card_partSet_0 (n : ℕ) : (partSet n 0).card = 4273000 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : partSet n 0 = Finset.univ.filter (fun v : Fin n => 0 ≤ v.1 ∧ v.1 < b1 (n / QC)) := by
    ext v; simp [partSet, vPart_eq_0_iff]
  rw [heq, card_part_Ico (Nat.zero_le _) (by dsimp [b1]; omega)]
  rfl

private lemma card_partSet_1 (n : ℕ) : (partSet n 1).card = 2472000 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : partSet n 1 = Finset.univ.filter (fun v : Fin n =>
      b1 (n / QC) ≤ v.1 ∧ v.1 < b2 (n / QC)) := by
    ext v; simp [partSet, vPart_eq_1_iff]
  rw [heq, card_part_Ico (by dsimp [b1, b2]; omega) (by dsimp [b2]; omega)]
  dsimp [b1, b2]; omega

private lemma card_partSet_2 (n : ℕ) : (partSet n 2).card = 709000 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : partSet n 2 = Finset.univ.filter (fun v : Fin n =>
      b2 (n / QC) ≤ v.1 ∧ v.1 < b3 (n / QC)) := by
    ext v; simp [partSet, vPart_eq_2_iff]
  rw [heq, card_part_Ico (by dsimp [b2, b3]; omega) (by dsimp [b3]; omega)]
  dsimp [b2, b3]; omega

private lemma card_partSet_3 (n : ℕ) : (partSet n 3).card = 1273000 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : partSet n 3 = Finset.univ.filter (fun v : Fin n =>
      b3 (n / QC) ≤ v.1 ∧ v.1 < b4 (n / QC)) := by
    ext v; simp [partSet, vPart_eq_3_iff]
  rw [heq, card_part_Ico (by dsimp [b3, b4]; omega) (by dsimp [b4]; omega)]
  dsimp [b3, b4]; omega

private lemma card_partSet_4 (n : ℕ) : (partSet n 4).card = 1273000 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : partSet n 4 = Finset.univ.filter (fun v : Fin n =>
      b4 (n / QC) ≤ v.1 ∧ v.1 < b5 (n / QC)) := by
    ext v; simp [partSet, vPart_eq_4_iff]
  rw [heq, card_part_Ico (by dsimp [b4, b5]; omega) (by dsimp [b5]; omega)]
  dsimp [b4, b5]; omega

private lemma card_circulant_part {n a b p K : ℕ} (hba : b - a = qC * K) (hab : a ≤ b) (hbn : b ≤ n)
    (hp : p ≤ qC) (i : ℕ) :
    (Finset.univ.filter (fun v : Fin n => (a ≤ v.1 ∧ v.1 < b) ∧ (i + (v.1 - a)) % qC < p)).card =
      p * K := by
  have hbij : (Finset.univ.filter (fun v : Fin n => (a ≤ v.1 ∧ v.1 < b) ∧ (i + (v.1 - a)) % qC < p)).card =
      ((Finset.range (qC * K)).filter (fun j => (i + j) % qC < p)).card := by
    refine Finset.card_bij (fun v _ => v.1 - a) ?_ ?_ ?_
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv'.2⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      have h1 := (Finset.mem_filter.mp hv₁).2.1
      have h2 := (Finset.mem_filter.mp hv₂).2.1
      exact Fin.ext (by omega)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjlt := Finset.mem_range.mp hj'.1
      refine ⟨⟨a + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩,
        by dsimp; omega⟩
      simpa [Nat.add_sub_cancel_left] using hj'.2
  rw [hbij, card_circulant_mul (by decide : 0 < qC) hp i K]

private lemma card_circ_0 (n : ℕ) (i : ℕ) :
    ((partSet n 0).filter (fun v => (i + vIdx (n / QC) v) % qC < pacC)).card =
      435 * 4273 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : (partSet n 0).filter (fun v => (i + vIdx (n / QC) v) % qC < pacC) =
      Finset.univ.filter (fun v : Fin n => (0 ≤ v.1 ∧ v.1 < b1 (n / QC)) ∧
        (i + (v.1 - 0)) % qC < pacC) := by
    ext v
    simp only [partSet, Finset.mem_filter, Finset.mem_univ, true_and, vPart_eq_0_iff, Nat.zero_le,
      Nat.sub_zero]
    constructor
    · rintro ⟨h1, h2⟩; rw [vIdx_of_lt_b1 h1] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [vIdx_of_lt_b1 h1]; exact ⟨h1, h2⟩
  rw [heq, card_circulant_part (K := 4273 * (n / QC)) (by dsimp [b1, qC]; ring)
    (Nat.zero_le _) (by dsimp [b1]; omega) (by decide : pacC ≤ qC) i]
  ring

private lemma card_circ_2 (n : ℕ) (i : ℕ) :
    ((partSet n 2).filter (fun v => (i + vIdx (n / QC) v) % qC < pacC)).card =
      435 * 709 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : (partSet n 2).filter (fun v => (i + vIdx (n / QC) v) % qC < pacC) =
      Finset.univ.filter (fun v : Fin n => (b2 (n / QC) ≤ v.1 ∧ v.1 < b3 (n / QC)) ∧
        (i + (v.1 - b2 (n / QC))) % qC < pacC) := by
    ext v
    simp only [partSet, Finset.mem_filter, Finset.mem_univ, true_and, vPart_eq_2_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [vIdx_of_part2 h1 h2] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [vIdx_of_part2 h1 h2]; exact ⟨⟨h1, h2⟩, h3⟩
  rw [heq, card_circulant_part (K := 709 * (n / QC)) (by dsimp [b2, b3, qC]; omega)
    (by dsimp [b2, b3]; omega) (by dsimp [b3]; omega) (by decide : pacC ≤ qC) i]
  ring

private lemma card_circ_3 (n : ℕ) (i : ℕ) :
    ((partSet n 3).filter (fun v => (i + vIdx (n / QC) v) % qC < pdeC)).card =
      301 * 1273 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : (partSet n 3).filter (fun v => (i + vIdx (n / QC) v) % qC < pdeC) =
      Finset.univ.filter (fun v : Fin n => (b3 (n / QC) ≤ v.1 ∧ v.1 < b4 (n / QC)) ∧
        (i + (v.1 - b3 (n / QC))) % qC < pdeC) := by
    ext v
    simp only [partSet, Finset.mem_filter, Finset.mem_univ, true_and, vPart_eq_3_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [vIdx_of_part3 h1 h2] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [vIdx_of_part3 h1 h2]; exact ⟨⟨h1, h2⟩, h3⟩
  rw [heq, card_circulant_part (K := 1273 * (n / QC)) (by dsimp [b3, b4, qC]; omega)
    (by dsimp [b3, b4]; omega) (by dsimp [b4]; omega) (by decide : pdeC ≤ qC) i]
  ring

private lemma card_circ_4 (n : ℕ) (i : ℕ) :
    ((partSet n 4).filter (fun v => (i + vIdx (n / QC) v) % qC < pdeC)).card =
      301 * 1273 * (n / QC) := by
  have hb5 := b5_le n; dsimp [b5] at hb5
  have heq : (partSet n 4).filter (fun v => (i + vIdx (n / QC) v) % qC < pdeC) =
      Finset.univ.filter (fun v : Fin n => (b4 (n / QC) ≤ v.1 ∧ v.1 < b5 (n / QC)) ∧
        (i + (v.1 - b4 (n / QC))) % qC < pdeC) := by
    ext v
    simp only [partSet, Finset.mem_filter, Finset.mem_univ, true_and, vPart_eq_4_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [vIdx_of_part4 h1 h2] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [vIdx_of_part4 h1 h2]; exact ⟨⟨h1, h2⟩, h3⟩
  rw [heq, card_circulant_part (K := 1273 * (n / QC)) (by dsimp [b4, b5, qC]; omega)
    (by dsimp [b4, b5]; omega) (by dsimp [b5]; omega) (by decide : pdeC ≤ qC) i]
  ring

private lemma partSet_disjoint (n : ℕ) {j k : Fin 6} (hjk : j ≠ k) :
    Disjoint (partSet n j) (partSet n k) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hjk ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)

private lemma deg_part_0 (n : ℕ) (u : Fin n) (hu : vPart (n / QC) u = 0) :
    (bfGraph n).degree u = 5326415 * (n / QC) := by
  rw [SimpleGraph.degree]
  let F2 := (partSet n 2).filter (fun v => (vIdx (n / QC) u + vIdx (n / QC) v) % qC < pacC)
  have hnb : (bfGraph n).neighborFinset u =
      partSet n 1 ∪ F2 ∪ partSet n 3 ∪ partSet n 4 := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    change bfAdj (n / QC) u v ↔ _
    simp only [F2, bfAdj, hu, Finset.mem_union, partSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize vPart (n / QC) v = pv
    fin_cases pv <;> simp
  rw [hnb]
  have hd12 : Disjoint (partSet n 1) F2 :=
    (partSet_disjoint n (by decide)).mono_right (Finset.filter_subset _ _)
  have hd12_3 : Disjoint (partSet n 1 ∪ F2) (partSet n 3) :=
    Finset.disjoint_union_left.mpr ⟨partSet_disjoint n (by decide),
      (partSet_disjoint n (by decide)).mono_left (Finset.filter_subset _ _)⟩
  have hd123_4 : Disjoint ((partSet n 1 ∪ F2) ∪ partSet n 3) (partSet n 4) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨partSet_disjoint n (by decide),
        (partSet_disjoint n (by decide)).mono_left (Finset.filter_subset _ _)⟩,
      partSet_disjoint n (by decide)⟩
  rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, card_partSet_1, card_circ_2, card_partSet_3, card_partSet_4]
  ring

private lemma deg_part_1 (n : ℕ) (u : Fin n) (hu : vPart (n / QC) u = 1) :
    (bfGraph n).degree u = 4982000 * (n / QC) := by
  rw [SimpleGraph.degree]
  have hnb : (bfGraph n).neighborFinset u = partSet n 0 ∪ partSet n 2 := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    change bfAdj (n / QC) u v ↔ _
    simp only [bfAdj, hu, Finset.mem_union, partSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize vPart (n / QC) v = pv
    fin_cases pv <;> simp
  rw [hnb, Finset.card_union_of_disjoint (partSet_disjoint n (by decide)),
    card_partSet_0, card_partSet_2]
  ring

private lemma deg_part_2 (n : ℕ) (u : Fin n) (hu : vPart (n / QC) u = 2) :
    (bfGraph n).degree u = 4330755 * (n / QC) := by
  rw [SimpleGraph.degree]
  have hnb : (bfGraph n).neighborFinset u =
      partSet n 1 ∪ (partSet n 0).filter (fun v => (vIdx (n / QC) u + vIdx (n / QC) v) % qC < pacC) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    change bfAdj (n / QC) u v ↔ _
    simp only [bfAdj, hu, Finset.mem_union, partSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize vPart (n / QC) v = pv
    fin_cases pv <;> simp
  rw [hnb, Finset.card_union_of_disjoint
    ((partSet_disjoint n (by decide)).mono_right (Finset.filter_subset _ _)),
    card_partSet_1, card_circ_0]
  ring

private lemma deg_part_3 (n : ℕ) (u : Fin n) (hu : vPart (n / QC) u = 3) :
    (bfGraph n).degree u = 4656173 * (n / QC) := by
  rw [SimpleGraph.degree]
  have hnb : (bfGraph n).neighborFinset u =
      partSet n 0 ∪ (partSet n 4).filter (fun v => (vIdx (n / QC) u + vIdx (n / QC) v) % qC < pdeC) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    change bfAdj (n / QC) u v ↔ _
    simp only [bfAdj, hu, Finset.mem_union, partSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize vPart (n / QC) v = pv
    fin_cases pv <;> simp
  rw [hnb, Finset.card_union_of_disjoint
    ((partSet_disjoint n (by decide)).mono_right (Finset.filter_subset _ _)),
    card_partSet_0, card_circ_4]
  ring

private lemma deg_part_4 (n : ℕ) (u : Fin n) (hu : vPart (n / QC) u = 4) :
    (bfGraph n).degree u = 4656173 * (n / QC) := by
  rw [SimpleGraph.degree]
  have hnb : (bfGraph n).neighborFinset u =
      partSet n 0 ∪ (partSet n 3).filter (fun v => (vIdx (n / QC) u + vIdx (n / QC) v) % qC < pdeC) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    change bfAdj (n / QC) u v ↔ _
    simp only [bfAdj, hu, Finset.mem_union, partSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize vPart (n / QC) v = pv
    fin_cases pv <;> simp
  rw [hnb, Finset.card_union_of_disjoint
    ((partSet_disjoint n (by decide)).mono_right (Finset.filter_subset _ _)),
    card_partSet_0, card_circ_3]
  ring

private lemma deg_part_5 (n : ℕ) (u : Fin n) (hu : vPart (n / QC) u = 5) :
    (bfGraph n).degree u = 0 := by
  rw [SimpleGraph.degree]
  have hnb : (bfGraph n).neighborFinset u = ∅ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    change bfAdj (n / QC) u v ↔ _
    simp only [bfAdj, hu, Finset.notMem_empty, iff_false]
    generalize vPart (n / QC) v = pv
    fin_cases pv <;> simp
  rw [hnb, Finset.card_empty]

/-- Exact sum of degrees of `bfGraph n`. -/
private lemma sum_degrees_bfGraph (n : ℕ) :
    ∑ v : Fin n, (bfGraph n).degree v = 50000397048000 * (n / QC) ^ 2 := by
  have hpart : ∑ v : Fin n, (bfGraph n).degree v =
      ∑ k : Fin 6, ∑ v ∈ partSet n k, (bfGraph n).degree v := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) (vPart (n / QC))]
    rfl
  rw [hpart, Fin.sum_univ_six]
  have h0 : ∑ v ∈ partSet n 0, (bfGraph n).degree v = (partSet n 0).card * (5326415 * (n / QC)) := by
    calc ∑ v ∈ partSet n 0, (bfGraph n).degree v
        = ∑ _v ∈ partSet n 0, (5326415 * (n / QC)) :=
          Finset.sum_congr rfl fun v hv => deg_part_0 n v (Finset.mem_filter.mp hv).2
      _ = (partSet n 0).card * (5326415 * (n / QC)) := by simp
  have h1 : ∑ v ∈ partSet n 1, (bfGraph n).degree v = (partSet n 1).card * (4982000 * (n / QC)) := by
    calc ∑ v ∈ partSet n 1, (bfGraph n).degree v
        = ∑ _v ∈ partSet n 1, (4982000 * (n / QC)) :=
          Finset.sum_congr rfl fun v hv => deg_part_1 n v (Finset.mem_filter.mp hv).2
      _ = (partSet n 1).card * (4982000 * (n / QC)) := by simp
  have h2 : ∑ v ∈ partSet n 2, (bfGraph n).degree v = (partSet n 2).card * (4330755 * (n / QC)) := by
    calc ∑ v ∈ partSet n 2, (bfGraph n).degree v
        = ∑ _v ∈ partSet n 2, (4330755 * (n / QC)) :=
          Finset.sum_congr rfl fun v hv => deg_part_2 n v (Finset.mem_filter.mp hv).2
      _ = (partSet n 2).card * (4330755 * (n / QC)) := by simp
  have h3 : ∑ v ∈ partSet n 3, (bfGraph n).degree v = (partSet n 3).card * (4656173 * (n / QC)) := by
    calc ∑ v ∈ partSet n 3, (bfGraph n).degree v
        = ∑ _v ∈ partSet n 3, (4656173 * (n / QC)) :=
          Finset.sum_congr rfl fun v hv => deg_part_3 n v (Finset.mem_filter.mp hv).2
      _ = (partSet n 3).card * (4656173 * (n / QC)) := by simp
  have h4 : ∑ v ∈ partSet n 4, (bfGraph n).degree v = (partSet n 4).card * (4656173 * (n / QC)) := by
    calc ∑ v ∈ partSet n 4, (bfGraph n).degree v
        = ∑ _v ∈ partSet n 4, (4656173 * (n / QC)) :=
          Finset.sum_congr rfl fun v hv => deg_part_4 n v (Finset.mem_filter.mp hv).2
      _ = (partSet n 4).card * (4656173 * (n / QC)) := by simp
  have h5 : ∑ v ∈ partSet n 5, (bfGraph n).degree v = 0 := by
    calc ∑ v ∈ partSet n 5, (bfGraph n).degree v
        = ∑ _v ∈ partSet n 5, 0 :=
          Finset.sum_congr rfl fun v hv => deg_part_5 n v (Finset.mem_filter.mp hv).2
      _ = 0 := by simp
  rw [h0, h1, h2, h3, h4, h5, card_partSet_0, card_partSet_1, card_partSet_2,
    card_partSet_3, card_partSet_4]
  ring

private def pairAdj (a b : Fin 6) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 1 && b == 2) || (a == 2 && b == 1) ||
  (a == 0 && b == 3) || (a == 3 && b == 0) ||
  (a == 0 && b == 4) || (a == 4 && b == 0) ||
  (a == 0 && b == 2) || (a == 2 && b == 0) ||
  (a == 3 && b == 4) || (a == 4 && b == 3)

private def degCoeff : Fin 6 → ℕ
  | 0 => 5326415
  | 1 => 4982000
  | 2 => 4330755
  | 3 => 4656173
  | 4 => 4656173
  | 5 => 0

private lemma triangle_coeff_le :
    ∀ a b c : Fin 6, pairAdj a b = true → pairAdj a c = true → pairAdj b c = true →
      degCoeff a + degCoeff b + degCoeff c ≤ 14639170 := by
  decide

/-- Degree bound on any triangle in `bfGraph n`: at most `14639170 * (n / QC)`. -/
private lemma triangle_deg_sum_le (n : ℕ) (t : Finset (Fin n)) (ht : (bfGraph n).IsNClique 3 t) :
    ∑ v ∈ t, (bfGraph n).degree v ≤ 14639170 * (n / QC) := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_uv : (bfGraph n).Adj u v := ht.1 (by simp) (by simp) huv
  have hadj_uw : (bfGraph n).Adj u w := ht.1 (by simp) (by simp) huw
  have hadj_vw : (bfGraph n).Adj v w := ht.1 (by simp) (by simp) hvw
  have hsum : ∑ x ∈ ({u, v, w} : Finset (Fin n)), (bfGraph n).degree x =
      (bfGraph n).degree u + (bfGraph n).degree v + (bfGraph n).degree w := by
    rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
      Finset.sum_singleton]
    ring
  rw [hsum]
  have hpart_adj : ∀ {x y : Fin n}, (bfGraph n).Adj x y →
      pairAdj (vPart (n / QC) x) (vPart (n / QC) y) = true := by
    intro x y h
    dsimp [bfGraph, bfAdj] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ <;>
    · rw [h1, h2]; rfl
  have hdeg_val : ∀ x : Fin n, (bfGraph n).degree x = degCoeff (vPart (n / QC) x) * (n / QC) := by
    intro x
    generalize hx : vPart (n / QC) x = px
    fin_cases px
    · exact deg_part_0 n x hx
    · exact deg_part_1 n x hx
    · exact deg_part_2 n x hx
    · exact deg_part_3 n x hx
    · exact deg_part_4 n x hx
    · simpa [degCoeff] using deg_part_5 n x hx
  rw [hdeg_val u, hdeg_val v, hdeg_val w]
  have hcoeff := triangle_coeff_le _ _ _ (hpart_adj hadj_uv) (hpart_adj hadj_uw) (hpart_adj hadj_vw)
  calc degCoeff (vPart (n / QC) u) * (n / QC) + degCoeff (vPart (n / QC) v) * (n / QC) +
        degCoeff (vPart (n / QC) w) * (n / QC)
      = (degCoeff (vPart (n / QC) u) + degCoeff (vPart (n / QC) v) +
          degCoeff (vPart (n / QC) w)) * (n / QC) := by ring
    _ ≤ 14639170 * (n / QC) := Nat.mul_le_mul_right (n / QC) hcoeff

/--
Erdős and Laskar [ErLa85] gave a construction showing that $h(n) \leq 2(\sqrt{3}-1)n+O(1)$:
for all large $n$ there is a graph on $n$ vertices with $>n^2/4$ edges in which every triangle
has degree sum at most $2(\sqrt{3}-1)n+O(1)$.
-/
theorem erdos_1033.variants.erdos_laskar :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), n ^ 2 < 4 * #G.edgeFinset ∧
      ∀ t, G.IsNClique 3 t → ∑ v ∈ t, (G.degree v : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * n + C := by
  refine ⟨0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4000000000000 : ℕ)] with n hn
  refine ⟨bfGraph n, ?_, ?_⟩
  · -- Edge count: `4 * #edgeFinset = 2 * sum_degrees > n^2`.
    have hhand : ∑ v : Fin n, (bfGraph n).degree v = 2 * #(bfGraph n).edgeFinset :=
      SimpleGraph.sum_degrees_eq_twice_card_edges (bfGraph n)
    have hsum : ∑ v : Fin n, (bfGraph n).degree v = 50000397048000 * (n / QC) ^ 2 :=
      sum_degrees_bfGraph n
    have h4e : 4 * #(bfGraph n).edgeFinset = 100000794096000 * (n / QC) ^ 2 := by
      linarith
    have hm : 400000 ≤ n / QC := by dsimp [QC]; omega
    have hr : n % QC < QC := Nat.mod_lt n (by decide : 0 < QC)
    have hn_eq : n = QC * (n / QC) + n % QC := (Nat.div_add_mod n QC).symm
    have hn_sq : n ^ 2 < 100000794096000 * (n / QC) ^ 2 := by
      dsimp [QC] at hm hr hn_eq ⊢
      nlinarith
    rw [h4e]
    exact hn_sq
  · -- Triangle degree sum: `≤ 14639170 * (n / QC) ≤ 1.463917 * n < 2 * (√3 - 1) * n`.
    intro t ht
    have htri_nat : ∑ v ∈ t, (bfGraph n).degree v ≤ 14639170 * (n / QC) :=
      triangle_deg_sum_le n t ht
    have hcast : ∑ v ∈ t, ((bfGraph n).degree v : ℝ) ≤ (14639170 : ℝ) * ((n / QC : ℕ) : ℝ) := by
      exact_mod_cast htri_nat
    have hm_le : ((n / QC : ℕ) : ℝ) * (QC : ℝ) ≤ (n : ℝ) := by
      have : n / QC * QC ≤ n := Nat.div_mul_le_self n QC
      exact_mod_cast this
    have hsqrt : (14639170 : ℝ) < 2 * (Real.sqrt 3 - 1) * (QC : ℝ) := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      dsimp [QC]
      nlinarith
    have hbound : (14639170 : ℝ) * ((n / QC : ℕ) : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * (n : ℝ) := by
      have h1 : (14639170 : ℝ) * ((n / QC : ℕ) : ℝ) ≤
          (2 * (Real.sqrt 3 - 1) * (QC : ℝ)) * ((n / QC : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hsqrt) (Nat.cast_nonneg _)
      have h2 : (2 * (Real.sqrt 3 - 1) * (QC : ℝ)) * ((n / QC : ℕ) : ℝ) =
          2 * (Real.sqrt 3 - 1) * (((n / QC : ℕ) : ℝ) * (QC : ℝ)) := by ring
      have h3 : 0 ≤ 2 * (Real.sqrt 3 - 1) := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 3]
      linarith [mul_le_mul_of_nonneg_left hm_le h3]
    rw [add_zero]
    exact le_trans hcast hbound

end Erdos1033

#print axioms Erdos1033.erdos_1033.variants.erdos_laskar
