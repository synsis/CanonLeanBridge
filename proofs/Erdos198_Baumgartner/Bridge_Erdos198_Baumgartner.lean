import Mathlib

/-!
# Erdős Problem 198 — Baumgartner's Strong Vector Space Partition Theorem

Proves `Erdos198.baumgartner_strong` (and its immediate corollary `Erdos198.baumgartner_headline`)
for every `ℚ`-vector space `V` and every `k : ℕ` (Baumgartner 1975, *Partitioning vector spaces*,
J. Combin. Theory Ser. A 18, 231–233):

There exists `X : Set V` that intersects every infinite arithmetic progression in `V` and
intersects every `k`-element arithmetic progression in `V` in at most `2` points.

## Proof outline
Fix a Hamel basis `b` of `V` over `ℚ` with a linear order on its index set `ι`. Each `v : V`
yields a finite nonzero-coordinate profile `vec v : Σ m : ℕ, Fin m → ℚ` obtained by listing the
coordinates of `b.repr v` on its support in increasing index order. Along any infinite arithmetic
progression `{a + t • d | t : ℕ}` (`d ≠ 0`), for all sufficiently large `t` the support is
constant (`supp a ∪ supp d`) and `vec (a + t • d)` traces a tail of an infinite arithmetic
progression in `ℚ^m` whose coordinates are not identically zero.

Since the set of all such coordinate-profile progressions across all `m : ℕ` is countable, we
inductively pick one nowhere-zero point `u_n = a_n + t • d_n` from each progression while avoiding
a finite set of bad `t : ℕ` so that no linear relation
`p • pad e₁ u_{n₁} + q • pad e₃ u_{n₃} = (p + q) • pad e₂ u_{n₂}` (`1 ≤ p, q < k`) can hold among
any three distinct elements of `X = {v : V | vec v ∈ range u}`.
-/

open Function Set Nat

section FormalConjecturesDefs

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end FormalConjecturesDefs

namespace Erdos198

section Helpers

private abbrev Vec := Σ m : ℕ, Fin m → ℚ

private def pad {m r : ℕ} (e : Fin m ↪o Fin r) (u : Fin m → ℚ) (i : Fin r) : ℚ :=
  ∑ j : Fin m, if e j = i then u j else 0

private lemma pad_apply_emb {m r : ℕ} (e : Fin m ↪o Fin r) (u : Fin m → ℚ) (j : Fin m) :
    pad e u (e j) = u j := by
  unfold pad
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [e.injective.ne hj']
  · intro h
    exact (h (Finset.mem_univ j)).elim

private lemma pad_apply_not_mem {m r : ℕ} (e : Fin m ↪o Fin r) (u : Fin m → ℚ) {i : Fin r}
    (hi : ∀ j, e j ≠ i) : pad e u i = 0 := by
  unfold pad
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [hi j]

private lemma pad_add {m r : ℕ} (e : Fin m ↪o Fin r) (u v : Fin m → ℚ) :
    pad e (u + v) = pad e u + pad e v := by
  ext i
  simp only [pad, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma pad_smul {m r : ℕ} (e : Fin m ↪o Fin r) (c : ℚ) (u : Fin m → ℚ) :
    pad e (c • u) = c • pad e u := by
  ext i
  simp only [pad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma pad_ne_zero {m r : ℕ} (e : Fin m ↪o Fin r) {d : Fin m → ℚ} (hd : d ≠ 0) :
    pad e d ≠ 0 := by
  intro h
  apply hd
  ext j
  have h1 : pad e d (e j) = 0 := congrFun h (e j)
  rw [pad_apply_emb] at h1
  exact h1

/-- Key non-cancellation lemma for two order-embedded copies of a nonzero vector `d`. -/
private lemma lincomb_pad_ne_zero {m r : ℕ} (e₁ e₂ : Fin m ↪o Fin r)
    {d : Fin m → ℚ} (hd : d ≠ 0) {c₁ c₂ : ℚ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₁₂ : c₁ + c₂ ≠ 0) :
    c₁ • pad e₁ d + c₂ • pad e₂ d ≠ 0 := by
  classical
  have hne : (Finset.univ.filter fun j : Fin m => d j ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hd
    ext j
    by_contra hj
    have hj' : d j ≠ 0 := by simpa using hj
    have : j ∈ Finset.univ.filter fun j : Fin m => d j ≠ 0 := by simp [hj']
    rw [hemp] at this
    exact Finset.notMem_empty j this
  let j₀ : Fin m := (Finset.univ.filter fun j : Fin m => d j ≠ 0).min' hne
  have hj₀_ne : d j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hj₀_min : ∀ j : Fin m, j < j₀ → d j = 0 := by
    intro j hj
    by_contra hdj
    have hmem : j ∈ Finset.univ.filter fun j : Fin m => d j ≠ 0 := by simp [hdj]
    exact not_le_of_gt hj (Finset.min'_le _ j hmem)
  intro hzero
  rcases lt_trichotomy (e₁ j₀) (e₂ j₀) with hlt | heq | hgt
  · have heval := congrFun hzero (e₁ j₀)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pad_apply_emb] at heval
    have hpad2 : pad e₂ d (e₁ j₀) = 0 := by
      unfold pad
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · have hjlt : j < j₀ := e₂.lt_iff_lt.mp (h.symm ▸ hlt)
        exact hj₀_min j hjlt
      · rfl
    rw [hpad2, mul_zero, add_zero] at heval
    exact mul_ne_zero hc₁ hj₀_ne heval
  · have heval := congrFun hzero (e₁ j₀)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pad_apply_emb] at heval
    rw [heq, pad_apply_emb] at heval
    have : (c₁ + c₂) * d j₀ = 0 := by linarith
    exact mul_ne_zero hc₁₂ hj₀_ne this
  · have heval := congrFun hzero (e₂ j₀)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pad_apply_emb] at heval
    have hpad1 : pad e₁ d (e₂ j₀) = 0 := by
      unfold pad
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · have hjlt : j < j₀ := e₁.lt_iff_lt.mp (h.symm ▸ hgt)
        exact hj₀_min j hjlt
      · rfl
    rw [hpad1, mul_zero, zero_add] at heval
    exact mul_ne_zero hc₂ hj₀_ne heval

/-- Case 1 (all three vectors share the same nowhere-zero profile `u`): forces all three order
embeddings to coincide. -/
private lemma same_profile_eq_embs {m r : ℕ} (e₁ e₂ e₃ : Fin m ↪o Fin r)
    {u : Fin m → ℚ} (hu : ∀ j, u j ≠ 0) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrel : (p : ℚ) • pad e₁ u + (q : ℚ) • pad e₃ u = ((p + q : ℕ) : ℚ) • pad e₂ u) :
    e₁ = e₂ ∧ e₂ = e₃ := by
  have hpoint : ∀ j : Fin m, e₁ j = e₂ j ∧ e₂ j = e₃ j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      let i : Fin r := min (e₁ j) (min (e₂ j) (e₃ j))
      have hi1 : i ≤ e₁ j := min_le_left _ _
      have hi2 : i ≤ e₂ j := le_trans (min_le_right _ _) (min_le_left _ _)
      have hi3 : i ≤ e₃ j := le_trans (min_le_right _ _) (min_le_right _ _)
      have hpad_at : ∀ e : Fin m ↪o Fin r,
          (∀ j' < j, e j' < i) → i ≤ e j →
          pad e u i = if e j = i then u j else 0 := by
        intro e hlt hle
        unfold pad
        rw [Finset.sum_eq_single j]
        · intro j' _ hj'
          rcases lt_or_gt_of_ne hj' with h1 | h2
          · simp [_root_.ne_of_lt (hlt j' h1)]
          · simp [_root_.ne_of_gt (lt_of_le_of_lt hle (e.strictMono h2))]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hlt_all : ∀ j' < j, e₁ j' < i ∧ e₂ j' < i ∧ e₃ j' < i := by
        intro j' hj'
        obtain ⟨h12, h23⟩ := ih j' hj'
        have hlt1 : e₁ j' < e₁ j := e₁.strictMono hj'
        have hlt2 : e₂ j' < e₂ j := e₂.strictMono hj'
        have hlt3 : e₃ j' < e₃ j := e₃.strictMono hj'
        have hlti : e₁ j' < i := lt_min hlt1 (lt_min (h12 ▸ hlt2) ((h12.trans h23) ▸ hlt3))
        exact ⟨hlti, h12 ▸ hlti, (h12.trans h23) ▸ hlti⟩
      have hp1 := hpad_at e₁ (fun j' h => (hlt_all j' h).1) hi1
      have hp2 := hpad_at e₂ (fun j' h => (hlt_all j' h).2.1) hi2
      have hp3 := hpad_at e₃ (fun j' h => (hlt_all j' h).2.2) hi3
      have heval := congrFun hrel i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp1, hp2, hp3] at heval
      have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp
      have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
      have hne_uj : u j ≠ 0 := hu j
      have hor : e₁ j = i ∨ e₂ j = i ∨ e₃ j = i := by
        rcases min_choice (e₁ j) (min (e₂ j) (e₃ j)) with h | h
        · exact Or.inl h.symm
        · rcases min_choice (e₂ j) (e₃ j) with h' | h'
          · exact Or.inr (Or.inl (h.trans h').symm)
          · exact Or.inr (Or.inr (h.trans h').symm)
      have hall : e₁ j = i ∧ e₂ j = i ∧ e₃ j = i := by
        by_cases h1 : e₁ j = i <;> by_cases h2 : e₂ j = i <;> by_cases h3 : e₃ j = i
        · exact ⟨h1, h2, h3⟩
        · simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero, Nat.cast_add] at heval
          have : (q : ℚ) * u j = 0 := by linarith
          exact (mul_ne_zero (ne_of_gt hq_pos) hne_uj this).elim
        · simp only [h1, h2, h3, ↓reduceIte, mul_zero, Nat.cast_add] at heval
          have : ((p : ℚ) + (q : ℚ)) * u j = 0 := by linarith
          exact (mul_ne_zero (by linarith) hne_uj this).elim
        · simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero] at heval
          exact (mul_ne_zero (ne_of_gt hp_pos) hne_uj heval).elim
        · simp only [h1, h2, h3, ↓reduceIte, mul_zero, zero_add, Nat.cast_add] at heval
          have : (p : ℚ) * u j = 0 := by linarith
          exact (mul_ne_zero (ne_of_gt hp_pos) hne_uj this).elim
        · simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero, Nat.cast_add] at heval
          have : ((p : ℚ) + (q : ℚ)) * u j = 0 := by linarith
          exact (mul_ne_zero (by linarith) hne_uj this).elim
        · simp only [h1, h2, h3, ↓reduceIte, mul_zero, zero_add] at heval
          exact (mul_ne_zero (ne_of_gt hq_pos) hne_uj heval).elim
        · rcases hor with h | h | h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
      exact ⟨hall.1.trans hall.2.1.symm, hall.2.1.trans hall.2.2.symm⟩
  exact ⟨DFunLike.ext _ _ fun j => (hpoint j).1, DFunLike.ext _ _ fun j => (hpoint j).2⟩

/-- For any fixed nonzero `v` and any `w`, at most one `t : ℕ` satisfies `(t : ℚ) • v = w`. -/
private lemma finite_nat_smul_eq {r : ℕ} {v w : Fin r → ℚ} (hv : v ≠ 0) :
    {t : ℕ | (t : ℚ) • v = w}.Finite := by
  refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
  have hdiff : ((t₁ : ℚ) - (t₂ : ℚ)) • v = 0 := by
    rw [sub_smul, Set.mem_ofPred_eq.mp ht₁, Set.mem_ofPred_eq.mp ht₂, sub_self]
  rcases smul_eq_zero.mp hdiff with h | h
  · exact Nat.cast_injective (sub_eq_zero.mp h)
  · exact (hv h).elim

private abbrev GoodAP :=
  { p : Σ m : ℕ, (Fin m → ℚ) × (Fin m → ℚ) //
    p.2.2 ≠ 0 ∧ ∀ j : Fin p.1, p.2.1 j ≠ 0 ∨ p.2.2 j ≠ 0 }

private lemma nonempty_goodAP : Nonempty GoodAP :=
  ⟨⟨⟨1, (fun _ => 0, fun _ => 1)⟩,
    fun h => one_ne_zero (congrFun h ⟨0, Nat.zero_lt_one⟩),
    fun _ => Or.inr one_ne_zero⟩⟩

/-- Predicate that step `t : ℕ` for progression `ap` is nowhere-zero and creates no forbidden
`p • x₁ + q • x₃ = (p + q) • x₂` relation (`1 ≤ p, q < k`) with previously chosen profiles. -/
private def GoodStep (k n : ℕ) (prev : Fin n → Vec) (ap : GoodAP) (t : ℕ) : Prop :=
  let m := ap.1.1
  let u : Fin m → ℚ := fun j => ap.1.2.1 j + (t : ℚ) * ap.1.2.2 j
  (∀ j : Fin m, u j ≠ 0) ∧
  (∀ p q : ℕ, 1 ≤ p → p < k → 1 ≤ q → q < k →
    ∀ i₁ i₂ : Fin n, ∀ r : ℕ, r ≤ (prev i₁).1 + (prev i₂).1 + m →
    ∀ (e₁ : Fin (prev i₁).1 ↪o Fin r) (e₂ : Fin (prev i₂).1 ↪o Fin r) (e₃ : Fin m ↪o Fin r),
      (p : ℚ) • pad e₁ (prev i₁).2 + (q : ℚ) • pad e₂ (prev i₂).2 ≠
          ((p + q : ℕ) : ℚ) • pad e₃ u ∧
      (p : ℚ) • pad e₁ (prev i₁).2 + (q : ℚ) • pad e₃ u ≠
          ((p + q : ℕ) : ℚ) • pad e₂ (prev i₂).2 ∧
      (p : ℚ) • pad e₃ u + (q : ℚ) • pad e₂ (prev i₂).2 ≠
          ((p + q : ℕ) : ℚ) • pad e₁ (prev i₁).2) ∧
  (∀ p q : ℕ, 1 ≤ p → p < k → 1 ≤ q → q < k →
    ∀ i₀ : Fin n, ∀ r : ℕ, r ≤ m + m + (prev i₀).1 →
    ∀ (e₁ : Fin m ↪o Fin r) (e₂ : Fin m ↪o Fin r) (e₀ : Fin (prev i₀).1 ↪o Fin r),
      (p : ℚ) • pad e₁ u + (q : ℚ) • pad e₂ u ≠
          ((p + q : ℕ) : ℚ) • pad e₀ (prev i₀).2 ∧
      (p : ℚ) • pad e₁ u + (q : ℚ) • pad e₀ (prev i₀).2 ≠
          ((p + q : ℕ) : ℚ) • pad e₂ u ∧
      (p : ℚ) • pad e₀ (prev i₀).2 + (q : ℚ) • pad e₂ u ≠
          ((p + q : ℕ) : ℚ) • pad e₁ u)

private lemma finite_orderEmbedding (m r : ℕ) : Finite (Fin m ↪o Fin r) :=
  Finite.of_injective (fun e : Fin m ↪o Fin r => (e : Fin m → Fin r)) DFunLike.coe_injective

private lemma exists_goodStep (k n : ℕ) (prev : Fin n → Vec) (ap : GoodAP) :
    ∃ t : ℕ, GoodStep k n prev ap t := by
  let m := ap.1.1
  let a := ap.1.2.1
  let d := ap.1.2.2
  have hd : d ≠ 0 := ap.2.1
  have had : ∀ j : Fin m, a j ≠ 0 ∨ d j ≠ 0 := ap.2.2
  let u : ℕ → Fin m → ℚ := fun t j => a j + (t : ℚ) * d j
  have hu_eq : ∀ t : ℕ, u t = a + (t : ℚ) • d := by
    intro t; ext j; simp [u]
  -- Bad set 1: some coordinate vanishes
  let B₁ : Set ℕ := ⋃ j : Fin m, {t : ℕ | u t j = 0}
  have hB₁ : B₁.Finite := by
    refine Set.finite_iUnion fun j => ?_
    rcases had j with haj | hdj
    · by_cases hdj0 : d j = 0
      · have hemp : {t : ℕ | u t j = 0} = ∅ := by
          ext t; simp [u, hdj0, haj]
        rw [hemp]; exact Set.finite_empty
      · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        have h1 : a j + (t₁ : ℚ) * d j = 0 := ht₁
        have h2 : a j + (t₂ : ℚ) * d j = 0 := ht₂
        have : ((t₁ : ℚ) - (t₂ : ℚ)) * d j = 0 := by linarith
        exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdj0))
    · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
      have h1 : a j + (t₁ : ℚ) * d j = 0 := ht₁
      have h2 : a j + (t₂ : ℚ) * d j = 0 := ht₂
      have : ((t₁ : ℚ) - (t₂ : ℚ)) * d j = 0 := by linarith
      exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdj))
  -- Bad set 2: 1 copy of u t with 2 earlier profiles
  let B₂ : Set ℕ :=
    ⋃ (p : Fin k) (_ : 1 ≤ (p : ℕ)) (q : Fin k) (_ : 1 ≤ (q : ℕ))
      (i₁ : Fin n) (i₂ : Fin n) (r : Fin ((prev i₁).1 + (prev i₂).1 + m + 1))
      (e₁ : Fin (prev i₁).1 ↪o Fin r) (e₂ : Fin (prev i₂).1 ↪o Fin r) (e₃ : Fin m ↪o Fin r),
      {t : ℕ |
        ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 + ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 =
            (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₃ (u t) ∨
        ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 + ((q : ℕ) : ℚ) • pad e₃ (u t) =
            (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ (prev i₂).2 ∨
        ((p : ℕ) : ℚ) • pad e₃ (u t) + ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 =
            (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ (prev i₁).2}
  have hB₂ : B₂.Finite := by
    refine Set.finite_iUnion fun p => Set.finite_iUnion fun hp =>
      Set.finite_iUnion fun q => Set.finite_iUnion fun hq =>
      Set.finite_iUnion fun i₁ => Set.finite_iUnion fun i₂ =>
      Set.finite_iUnion fun r => ?_
    have := finite_orderEmbedding (prev i₁).1 r
    have := finite_orderEmbedding (prev i₂).1 r
    have := finite_orderEmbedding m r
    refine Set.finite_iUnion fun e₁ => Set.finite_iUnion fun e₂ =>
      Set.finite_iUnion fun e₃ => ?_
    have hne_d : pad e₃ d ≠ 0 := pad_ne_zero e₃ hd
    have hp_ne : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : ((q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpq_ne : (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf1 : {t : ℕ | ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 + ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 =
        (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₃ (u t)}.Finite := by
      refine (finite_nat_smul_eq (v := (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₃ d)
        (w := ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 + ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 -
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₃ a)
        (smul_ne_zero hpq_ne hne_d)).subset fun t ht => ?_
      change ((t : ℚ) • ((((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₃ d)) = _
      have h' : ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 + ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 =
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • (pad e₃ a + (t : ℚ) • pad e₃ d) := by
        simpa [hu_eq, pad_add, pad_smul] using ht
      ext j
      have hj := congrFun h' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hf2 : {t : ℕ | ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 + ((q : ℕ) : ℚ) • pad e₃ (u t) =
        (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ (prev i₂).2}.Finite := by
      refine (finite_nat_smul_eq (v := ((q : ℕ) : ℚ) • pad e₃ d)
        (w := (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ (prev i₂).2 -
          ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 - ((q : ℕ) : ℚ) • pad e₃ a)
        (smul_ne_zero hq_ne hne_d)).subset fun t ht => ?_
      change ((t : ℚ) • (((q : ℕ) : ℚ) • pad e₃ d)) = _
      have h' : ((p : ℕ) : ℚ) • pad e₁ (prev i₁).2 +
          ((q : ℕ) : ℚ) • (pad e₃ a + (t : ℚ) • pad e₃ d) =
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ (prev i₂).2 := by
        simpa [hu_eq, pad_add, pad_smul] using ht
      ext j
      have hj := congrFun h' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hf3 : {t : ℕ | ((p : ℕ) : ℚ) • pad e₃ (u t) + ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 =
        (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ (prev i₁).2}.Finite := by
      refine (finite_nat_smul_eq (v := ((p : ℕ) : ℚ) • pad e₃ d)
        (w := (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ (prev i₁).2 -
          ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 - ((p : ℕ) : ℚ) • pad e₃ a)
        (smul_ne_zero hp_ne hne_d)).subset fun t ht => ?_
      change ((t : ℚ) • (((p : ℕ) : ℚ) • pad e₃ d)) = _
      have h' : ((p : ℕ) : ℚ) • (pad e₃ a + (t : ℚ) • pad e₃ d) +
          ((q : ℕ) : ℚ) • pad e₂ (prev i₂).2 =
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ (prev i₁).2 := by
        simpa [hu_eq, pad_add, pad_smul] using ht
      ext j
      have hj := congrFun h' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    exact (hf1.union (hf2.union hf3)).subset fun t ht => by
      rcases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  -- Bad set 3: 2 copies of u t with 1 earlier profile
  let B₃ : Set ℕ :=
    ⋃ (p : Fin k) (_ : 1 ≤ (p : ℕ)) (q : Fin k) (_ : 1 ≤ (q : ℕ))
      (i₀ : Fin n) (r : Fin (m + m + (prev i₀).1 + 1))
      (e₁ : Fin m ↪o Fin r) (e₂ : Fin m ↪o Fin r) (e₀ : Fin (prev i₀).1 ↪o Fin r),
      {t : ℕ |
        ((p : ℕ) : ℚ) • pad e₁ (u t) + ((q : ℕ) : ℚ) • pad e₂ (u t) =
            (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₀ (prev i₀).2 ∨
        ((p : ℕ) : ℚ) • pad e₁ (u t) + ((q : ℕ) : ℚ) • pad e₀ (prev i₀).2 =
            (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ (u t) ∨
        ((p : ℕ) : ℚ) • pad e₀ (prev i₀).2 + ((q : ℕ) : ℚ) • pad e₂ (u t) =
            (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ (u t)}
  have hB₃ : B₃.Finite := by
    refine Set.finite_iUnion fun p => Set.finite_iUnion fun hp =>
      Set.finite_iUnion fun q => Set.finite_iUnion fun hq =>
      Set.finite_iUnion fun i₀ => Set.finite_iUnion fun r => ?_
    have := finite_orderEmbedding m r
    have := finite_orderEmbedding (prev i₀).1 r
    refine Set.finite_iUnion fun e₁ => Set.finite_iUnion fun e₂ =>
      Set.finite_iUnion fun e₀ => ?_
    have hp_ne : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : ((q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpq_ne : (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf1 : {t : ℕ | ((p : ℕ) : ℚ) • pad e₁ (u t) + ((q : ℕ) : ℚ) • pad e₂ (u t) =
        (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₀ (prev i₀).2}.Finite := by
      have hv : ((p : ℕ) : ℚ) • pad e₁ d + ((q : ℕ) : ℚ) • pad e₂ d ≠ 0 :=
        lincomb_pad_ne_zero e₁ e₂ hd hp_ne hq_ne (by exact_mod_cast hpq_ne)
      refine (finite_nat_smul_eq hv (w := (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₀ (prev i₀).2 -
        ((p : ℕ) : ℚ) • pad e₁ a - ((q : ℕ) : ℚ) • pad e₂ a)).subset fun t ht => ?_
      change (t : ℚ) • _ = _
      have h' : ((p : ℕ) : ℚ) • (pad e₁ a + (t : ℚ) • pad e₁ d) +
          ((q : ℕ) : ℚ) • (pad e₂ a + (t : ℚ) • pad e₂ d) =
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₀ (prev i₀).2 := by
        simpa [hu_eq, pad_add, pad_smul] using ht
      ext j
      have hj := congrFun h' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hf2 : {t : ℕ | ((p : ℕ) : ℚ) • pad e₁ (u t) + ((q : ℕ) : ℚ) • pad e₀ (prev i₀).2 =
        (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ (u t)}.Finite := by
      have hsum_ne : ((p : ℕ) : ℚ) + (-(((p : ℕ) + (q : ℕ) : ℕ) : ℚ)) ≠ 0 := by
        push_cast; linarith [show (0 : ℚ) < ((q : ℕ) : ℚ) from Nat.cast_pos.mpr (by omega)]
      have hv : ((p : ℕ) : ℚ) • pad e₁ d + (-(((p : ℕ) + (q : ℕ) : ℕ) : ℚ)) • pad e₂ d ≠ 0 :=
        lincomb_pad_ne_zero e₁ e₂ hd hp_ne (neg_ne_zero.mpr hpq_ne) hsum_ne
      refine (finite_nat_smul_eq hv (w := (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₂ a -
        ((p : ℕ) : ℚ) • pad e₁ a - ((q : ℕ) : ℚ) • pad e₀ (prev i₀).2)).subset fun t ht => ?_
      change (t : ℚ) • _ = _
      have h' : ((p : ℕ) : ℚ) • (pad e₁ a + (t : ℚ) • pad e₁ d) +
          ((q : ℕ) : ℚ) • pad e₀ (prev i₀).2 =
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • (pad e₂ a + (t : ℚ) • pad e₂ d) := by
        simpa [hu_eq, pad_add, pad_smul] using ht
      ext j
      have hj := congrFun h' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hf3 : {t : ℕ | ((p : ℕ) : ℚ) • pad e₀ (prev i₀).2 + ((q : ℕ) : ℚ) • pad e₂ (u t) =
        (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ (u t)}.Finite := by
      have hsum_ne : (-(((p : ℕ) + (q : ℕ) : ℕ) : ℚ)) + ((q : ℕ) : ℚ) ≠ 0 := by
        push_cast; linarith [show (0 : ℚ) < ((p : ℕ) : ℚ) from Nat.cast_pos.mpr (by omega)]
      have hv : (-(((p : ℕ) + (q : ℕ) : ℕ) : ℚ)) • pad e₁ d + ((q : ℕ) : ℚ) • pad e₂ d ≠ 0 :=
        lincomb_pad_ne_zero e₁ e₂ hd (neg_ne_zero.mpr hpq_ne) hq_ne hsum_ne
      refine (finite_nat_smul_eq hv (w := (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • pad e₁ a -
        ((p : ℕ) : ℚ) • pad e₀ (prev i₀).2 - ((q : ℕ) : ℚ) • pad e₂ a)).subset fun t ht => ?_
      change (t : ℚ) • _ = _
      have h' : ((p : ℕ) : ℚ) • pad e₀ (prev i₀).2 +
          ((q : ℕ) : ℚ) • (pad e₂ a + (t : ℚ) • pad e₂ d) =
          (((p : ℕ) + (q : ℕ) : ℕ) : ℚ) • (pad e₁ a + (t : ℚ) • pad e₁ d) := by
        simpa [hu_eq, pad_add, pad_smul] using ht
      ext j
      have hj := congrFun h' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    exact (hf1.union (hf2.union hf3)).subset fun t ht => by
      rcases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hB : (B₁ ∪ (B₂ ∪ B₃)).Finite := hB₁.union (hB₂.union hB₃)
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hB).nonempty
  have ht1 : t ∉ B₁ := fun h => ht.2 (Or.inl h)
  have ht2 : t ∉ B₂ := fun h => ht.2 (Or.inr (Or.inl h))
  have ht3 : t ∉ B₃ := fun h => ht.2 (Or.inr (Or.inr h))
  refine ⟨t, ?_, ?_, ?_⟩
  · intro j hj
    exact ht1 (Set.mem_iUnion.mpr ⟨j, hj⟩)
  · intro p q hp1 hpk hq1 hqk i₁ i₂ r hr e₁ e₂ e₃
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact ht2 (Set.mem_iUnion.mpr ⟨⟨p, hpk⟩, Set.mem_iUnion.mpr ⟨hp1,
        Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, Set.mem_iUnion.mpr ⟨hq1,
        Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂,
        Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,
        Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂,
        Set.mem_iUnion.mpr ⟨e₃, Or.inl h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    · intro h
      exact ht2 (Set.mem_iUnion.mpr ⟨⟨p, hpk⟩, Set.mem_iUnion.mpr ⟨hp1,
        Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, Set.mem_iUnion.mpr ⟨hq1,
        Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂,
        Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,
        Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂,
        Set.mem_iUnion.mpr ⟨e₃, Or.inr (Or.inl h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    · intro h
      exact ht2 (Set.mem_iUnion.mpr ⟨⟨p, hpk⟩, Set.mem_iUnion.mpr ⟨hp1,
        Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, Set.mem_iUnion.mpr ⟨hq1,
        Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂,
        Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,
        Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂,
        Set.mem_iUnion.mpr ⟨e₃, Or.inr (Or.inr h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  · intro p q hp1 hpk hq1 hqk i₀ r hr e₁ e₂ e₀
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact ht3 (Set.mem_iUnion.mpr ⟨⟨p, hpk⟩, Set.mem_iUnion.mpr ⟨hp1,
        Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, Set.mem_iUnion.mpr ⟨hq1,
        Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,
        Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂,
        Set.mem_iUnion.mpr ⟨e₀, Or.inl h⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    · intro h
      exact ht3 (Set.mem_iUnion.mpr ⟨⟨p, hpk⟩, Set.mem_iUnion.mpr ⟨hp1,
        Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, Set.mem_iUnion.mpr ⟨hq1,
        Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,
        Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂,
        Set.mem_iUnion.mpr ⟨e₀, Or.inr (Or.inl h)⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    · intro h
      exact ht3 (Set.mem_iUnion.mpr ⟨⟨p, hpk⟩, Set.mem_iUnion.mpr ⟨hp1,
        Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, Set.mem_iUnion.mpr ⟨hq1,
        Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,
        Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂,
        Set.mem_iUnion.mpr ⟨e₀, Or.inr (Or.inr h)⟩⟩⟩⟩⟩⟩⟩⟩⟩)

private noncomputable def enumAP : ℕ → GoodAP :=
  have := nonempty_goodAP
  Classical.choose (exists_surjective_nat GoodAP)

private lemma enumAP_surjective : Function.Surjective enumAP := by
  have := nonempty_goodAP
  exact Classical.choose_spec (exists_surjective_nat GoodAP)

private noncomputable def buildPrefix (k : ℕ) : (n : ℕ) → Fin n → Vec
  | 0 => Fin.elim0
  | n + 1 =>
    let prev := buildPrefix k n
    let ap := enumAP n
    let t := Classical.choose (exists_goodStep k n prev ap)
    Fin.snoc prev ⟨ap.1.1, fun j => ap.1.2.1 j + (t : ℚ) * ap.1.2.2 j⟩

private noncomputable def seqVec (k : ℕ) (n : ℕ) : Vec :=
  buildPrefix k (n + 1) (Fin.last n)

private lemma buildPrefix_eq_seqVec (k : ℕ) :
    ∀ (n : ℕ) (i : Fin n), buildPrefix k n i = seqVec k i := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rfl
    · intro j
      change Fin.snoc (α := fun _ => Vec) (buildPrefix k n) _ j.castSucc = seqVec k j
      rw [Fin.snoc_castSucc]
      exact ih j

private lemma seqVec_goodStep (k n : ℕ) :
    ∃ t : ℕ, seqVec k n = ⟨(enumAP n).1.1, fun j => (enumAP n).1.2.1 j + (t : ℚ) * (enumAP n).1.2.2 j⟩ ∧
      GoodStep k n (buildPrefix k n) (enumAP n) t := by
  refine ⟨Classical.choose (exists_goodStep k n (buildPrefix k n) (enumAP n)), ?_,
    Classical.choose_spec (exists_goodStep k n (buildPrefix k n) (enumAP n))⟩
  change Fin.snoc (α := fun _ => Vec) (buildPrefix k n) _ (Fin.last n) = _
  rw [Fin.snoc_last]

private lemma mem_range_orderEmbOfFin {ι : Type*} [LinearOrder ι] {s : Finset ι} {x : ι}
    (hx : x ∈ s) : ∃ j : Fin s.card, s.orderEmbOfFin rfl j = x := by
  have hr : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact Set.mem_range.mp hr

/-- Given a linearly ordered index type `ι` and a finset `s ⊆ F`, the canonical order embedding
from `Fin s.card` into `Fin F.card` induced by `s.orderEmbOfFin` and `F.orderEmbOfFin`. -/
private noncomputable def subOrderEmb {ι : Type*} [LinearOrder ι] {s F : Finset ι} (hsF : s ⊆ F) :
    Fin s.card ↪o Fin F.card :=
  let eF := F.orderEmbOfFin rfl
  let es := s.orderEmbOfFin rfl
  let f : Fin s.card → Fin F.card := fun j =>
    Classical.choose (mem_range_orderEmbOfFin (hsF (Finset.orderEmbOfFin_mem s rfl j)))
  have hf_eq : ∀ j, eF (f j) = es j := fun j =>
    Classical.choose_spec (mem_range_orderEmbOfFin (hsF (Finset.orderEmbOfFin_mem s rfl j)))
  OrderEmbedding.ofStrictMono f fun j₁ j₂ hlt => by
    have hlt' : eF (f j₁) < eF (f j₂) := by
      rw [hf_eq j₁, hf_eq j₂]
      exact es.strictMono hlt
    exact eF.lt_iff_lt.mp hlt'

private lemma subOrderEmb_spec {ι : Type*} [LinearOrder ι] {s F : Finset ι} (hsF : s ⊆ F)
    (j : Fin s.card) :
    F.orderEmbOfFin rfl (subOrderEmb hsF j) = s.orderEmbOfFin rfl j :=
  Classical.choose_spec (mem_range_orderEmbOfFin (hsF (Finset.orderEmbOfFin_mem s rfl j)))

/-- Padding the nonzero-coordinate profile of `f : ι →₀ ℚ` into a containing finset `F` recovers
the exact restriction of `f` to `F`. -/
private lemma pad_subOrderEmb_eq {ι : Type*} [LinearOrder ι] (f : ι →₀ ℚ) {F : Finset ι}
    (hsF : f.support ⊆ F) (i : Fin F.card) :
    pad (subOrderEmb hsF) (fun j => f (f.support.orderEmbOfFin rfl j)) i =
      f (F.orderEmbOfFin rfl i) := by
  by_cases hmem : F.orderEmbOfFin rfl i ∈ f.support
  · obtain ⟨j, hj⟩ := mem_range_orderEmbOfFin hmem
    have hij : subOrderEmb hsF j = i := by
      apply (F.orderEmbOfFin rfl).injective
      rw [subOrderEmb_spec, hj]
    calc
      pad (subOrderEmb hsF) (fun j => f (f.support.orderEmbOfFin rfl j)) i
          = pad (subOrderEmb hsF) (fun j => f (f.support.orderEmbOfFin rfl j)) (subOrderEmb hsF j) := by
            rw [hij]
      _ = f (f.support.orderEmbOfFin rfl j) := pad_apply_emb _ _ _
      _ = f (F.orderEmbOfFin rfl i) := by rw [hj]
  · rw [pad_apply_not_mem]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro j hj
      apply hmem
      rw [← hj, subOrderEmb_spec]
      exact Finset.orderEmbOfFin_mem f.support rfl j

private lemma vec_eq_of_support_eq {ι : Type*} [LinearOrder ι] {s₁ s₂ : Finset ι} (hs : s₁ = s₂)
    (g₁ g₂ : ι → ℚ) (hg : ∀ x ∈ s₁, g₁ x = g₂ x) :
    (⟨s₁.card, fun j => g₁ (s₁.orderEmbOfFin rfl j)⟩ : Vec) =
    (⟨s₂.card, fun j => g₂ (s₂.orderEmbOfFin rfl j)⟩ : Vec) := by
  subst hs
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext j
  exact hg _ (Finset.orderEmbOfFin_mem s₁ rfl j)

private lemma pad_cast_vec {r : ℕ} {u w : Vec} (h : u = w) (e : Fin u.1 ↪o Fin r) :
    ∃ e' : Fin w.1 ↪o Fin r, pad e' w.2 = pad e u.2 := by
  subst h
  exact ⟨e, rfl⟩

end Helpers

/-- Let $V$ be a vector space over the rationals and let $k$ be a fixed
positive integer. Then there is a set $X_k \subseteq V$ such that $X_k$ meets
every infinite arithmetic progression in $V$ but $X_k$ intersects every
$k$-element arithmetic progression in at most two points.

At the end of [Ba75] the author claims that by "slightly modifying the method of [his proof]", one
can prove this. -/
lemma baumgartner_strong (V : Type*) [AddCommGroup V] [Module ℚ V] (k : ℕ) :
    ∃ X : Set V,
      (∀ Y, Y.IsAPOfLength ⊤ → (X ∩ Y).Nonempty) ∧
      (∀ Y, Y.IsAPOfLength k → (X ∩ Y).ncard ≤ 2) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ V
  let ι := Module.Basis.ofVectorSpaceIndex ℚ V
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let profile : V → Vec := fun v =>
    let f := b.repr v
    ⟨f.support.card, fun j => f (f.support.orderEmbOfFin rfl j)⟩
  let X : Set V := {v : V | profile v ∈ Set.range (seqVec k)}
  refine ⟨X, ?_, ?_⟩
  · -- Part 1: X meets every infinite arithmetic progression Y
    intro Y ⟨a, d, hcard, hY⟩
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hsub : Y ⊆ {a} := by
        rw [hY]
        rintro x ⟨n, _, rfl⟩
        simp [hd0]
      have hle : ENat.card Y ≤ ENat.card ({a} : Set V) :=
        ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
      rw [hcard] at hle
      have h1 : ENat.card ({a} : Set V) = 1 := by simp
      rw [h1] at hle
      exact absurd hle (by simp)
    let fa := b.repr a
    let fd := b.repr d
    let F : Finset ι := fa.support ∪ fd.support
    let m := F.card
    let a' : Fin m → ℚ := fun j => fa (F.orderEmbOfFin rfl j)
    let d' : Fin m → ℚ := fun j => fd (F.orderEmbOfFin rfl j)
    have hd'_ne : d' ≠ 0 := by
      intro h0
      apply hd_ne
      apply b.repr.injective
      ext x
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hx : x ∈ fd.support
      · have hxF : x ∈ F := Finset.mem_union_right _ hx
        obtain ⟨j, hj⟩ := mem_range_orderEmbOfFin hxF
        have := congrFun h0 j
        simpa [d', hj] using this
      · exact Finsupp.notMem_support_iff.mp hx
    have had' : ∀ j : Fin m, a' j ≠ 0 ∨ d' j ≠ 0 := by
      intro j
      have hmem : F.orderEmbOfFin rfl j ∈ F := Finset.orderEmbOfFin_mem F rfl j
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl (Finsupp.mem_support_iff.mp h)
      · exact Or.inr (Finsupp.mem_support_iff.mp h)
    let ap : GoodAP := ⟨⟨m, (a', d')⟩, hd'_ne, had'⟩
    obtain ⟨n, hn⟩ := enumAP_surjective ap
    obtain ⟨t, hseq, hgood⟩ := seqVec_goodStep k n
    have hgood_nz : ∀ j : Fin m, a' j + (t : ℚ) * d' j ≠ 0 := by
      have h1 := hgood.1
      rw [hn] at h1
      exact h1
    refine ⟨a + t • d, ?_, ?_⟩
    · -- Show a + t • d ∈ X, i.e., profile (a + t • d) = seqVec k n
      change profile (a + t • d) ∈ Set.range (seqVec k)
      refine ⟨n, ?_⟩
      rw [hseq, hn]
      set fv := b.repr (a + t • d)
      have hfv_apply : ∀ x : ι, fv x = fa x + (t : ℚ) * fd x := by
        intro x
        have hsmul : (t : ℕ) • d = (t : ℚ) • d := by
          rw [← Nat.cast_smul_eq_nsmul ℚ]
        simp [fv, fa, fd, hsmul, map_add, map_smul]
      have hsupp : fv.support = F := by
        ext x
        rw [Finsupp.mem_support_iff, hfv_apply]
        constructor
        · intro hx
          by_contra hxF
          have hxa : fa x = 0 := Finsupp.notMem_support_iff.mp (fun h => hxF (Finset.mem_union_left _ h))
          have hxd : fd x = 0 := Finsupp.notMem_support_iff.mp (fun h => hxF (Finset.mem_union_right _ h))
          simp [hxa, hxd] at hx
        · intro hxF
          obtain ⟨j, hj⟩ := mem_range_orderEmbOfFin hxF
          rw [← hj]
          exact hgood_nz j
      exact vec_eq_of_support_eq hsupp.symm (fun x => fa x + (t : ℚ) * fd x) fv
        (fun x _ => (hfv_apply x).symm)
    · rw [hY]
      exact ⟨t, WithTop.coe_lt_top t, rfl⟩
  · -- Part 2: |X ∩ Y| ≤ 2 for every k-element AP Y
    intro Y ⟨a, d, hcard, hY⟩
    have hYfin : Y.Finite := by
      refine ((Set.finite_Iio k).image (fun n : ℕ => a + n • d)).subset ?_
      rw [hY]
      rintro x ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hXYfin : (X ∩ Y).Finite := hYfin.subset Set.inter_subset_right
    by_contra hgt
    push Not at hgt
    have h3 : 2 < hXYfin.toFinset.card := by
      rwa [← Set.ncard_eq_toFinset_card (X ∩ Y) hXYfin]
    obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h3
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂ hx₃
    have hm1 := hx₁.2; have hm2 := hx₂.2; have hm3 := hx₃.2
    rw [hY] at hm1 hm2 hm3
    obtain ⟨n₁, hn₁k, rfl⟩ := hm1
    obtain ⟨n₂, hn₂k, rfl⟩ := hm2
    obtain ⟨n₃, hn₃k, rfl⟩ := hm3
    have hn₁k' : n₁ < k := by exact_mod_cast hn₁k
    have hn₂k' : n₂ < k := by exact_mod_cast hn₂k
    have hn₃k' : n₃ < k := by exact_mod_cast hn₃k
    have hne12 : n₁ ≠ n₂ := fun h => h12 (by rw [h])
    have hne13 : n₁ ≠ n₃ := fun h => h13 (by rw [h])
    have hne23 : n₂ ≠ n₃ := fun h => h23 (by rw [h])
    -- Sort the three distinct indices into strictly increasing order m₁ < m₂ < m₃ < k
    have hsorted : ∃ m₁ m₂ m₃ : ℕ, m₁ < m₂ ∧ m₂ < m₃ ∧ m₃ < k ∧
        a + m₁ • d ∈ X ∧ a + m₂ • d ∈ X ∧ a + m₃ • d ∈ X ∧
        a + m₁ • d ≠ a + m₂ • d := by
      rcases lt_or_gt_of_ne hne12 with h | h
      · rcases lt_or_gt_of_ne hne23 with h' | h'
        · exact ⟨n₁, n₂, n₃, h, h', hn₃k', hx₁.1, hx₂.1, hx₃.1, h12⟩
        · rcases lt_or_gt_of_ne hne13 with h'' | h''
          · exact ⟨n₁, n₃, n₂, h'', h', hn₂k', hx₁.1, hx₃.1, hx₂.1, h13⟩
          · exact ⟨n₃, n₁, n₂, h'', h, hn₂k', hx₃.1, hx₁.1, hx₂.1, h13.symm⟩
      · rcases lt_or_gt_of_ne hne13 with h' | h'
        · exact ⟨n₂, n₁, n₃, h, h', hn₃k', hx₂.1, hx₁.1, hx₃.1, h12.symm⟩
        · rcases lt_or_gt_of_ne hne23 with h'' | h''
          · exact ⟨n₂, n₃, n₁, h'', h', hn₁k', hx₂.1, hx₃.1, hx₁.1, h23⟩
          · exact ⟨n₃, n₂, n₁, h'', h, hn₁k', hx₃.1, hx₂.1, hx₁.1, h23.symm⟩
    obtain ⟨m₁, m₂, m₃, hm12, hm23, hm3k, hX1, hX2, hX3, hdiff12⟩ := hsorted
    set v₁ := a + m₁ • d
    set v₂ := a + m₂ • d
    set v₃ := a + m₃ • d
    let p : ℕ := m₃ - m₂
    let q : ℕ := m₂ - m₁
    have hp1 : 1 ≤ p := by omega
    have hpk : p < k := by omega
    have hq1 : 1 ≤ q := by omega
    have hqk : q < k := by omega
    -- Linear relation p • v₁ + q • v₃ = (p + q) • v₂ in V
    have hlinV : (p : ℚ) • v₁ + (q : ℚ) • v₃ = ((p + q : ℕ) : ℚ) • v₂ := by
      have h1 : p • v₁ + q • v₃ = (p + q) • v₂ := by
        simp only [v₁, v₂, v₃, smul_add, smul_smul]
        have hmul : p * m₁ + q * m₃ = (p + q) * m₂ := by
          zify [le_of_lt hm12, le_of_lt hm23, p, q]
          ring
        calc
          p • a + (p * m₁) • d + (q • a + (q * m₃) • d)
              = (p + q) • a + (p * m₁ + q * m₃) • d := by
                rw [add_smul, add_smul]; abel
          _ = (p + q) • a + ((p + q) * m₂) • d := by rw [hmul]
      simpa only [← Nat.cast_smul_eq_nsmul ℚ] using h1
    -- Project onto F = supp v₁ ∪ supp v₂ ∪ supp v₃
    let f₁ := b.repr v₁
    let f₂ := b.repr v₂
    let f₃ := b.repr v₃
    let F : Finset ι := f₁.support ∪ (f₂.support ∪ f₃.support)
    have hs1 : f₁.support ⊆ F := Finset.subset_union_left
    have hs2 : f₂.support ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
    have hs3 : f₃.support ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
    let e₁ : Fin f₁.support.card ↪o Fin F.card := subOrderEmb hs1
    let e₂ : Fin f₂.support.card ↪o Fin F.card := subOrderEmb hs2
    let e₃ : Fin f₃.support.card ↪o Fin F.card := subOrderEmb hs3
    have hlinPad : (p : ℚ) • pad e₁ (profile v₁).2 + (q : ℚ) • pad e₃ (profile v₃).2 =
        ((p + q : ℕ) : ℚ) • pad e₂ (profile v₂).2 := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [pad_subOrderEmb_eq f₁ hs1 i, pad_subOrderEmb_eq f₂ hs2 i, pad_subOrderEmb_eq f₃ hs3 i]
      have hrepr := congrArg (fun v => b.repr v (F.orderEmbOfFin rfl i)) hlinV
      simpa [f₁, f₂, f₃, map_add, map_smul] using hrepr
    have hF_le : F.card ≤ f₁.support.card + f₂.support.card + f₃.support.card := by
      change (f₁.support ∪ (f₂.support ∪ f₃.support)).card ≤ _
      have h1 := Finset.card_union_le f₁.support (f₂.support ∪ f₃.support)
      have h2 := Finset.card_union_le f₂.support f₃.support
      omega
    obtain ⟨idx₁, hidx₁⟩ := hX1
    obtain ⟨idx₂, hidx₂⟩ := hX2
    obtain ⟨idx₃, hidx₃⟩ := hX3
    set N := max idx₁ (max idx₂ idx₃)
    have hle1 : idx₁ ≤ N := le_max_left _ _
    have hle2 : idx₂ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have hle3 : idx₃ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨tN, hseqN, hgoodN⟩ := seqVec_goodStep k N
    let wN : Vec := ⟨(enumAP N).1.1, fun j => (enumAP N).1.2.1 j + (tN : ℚ) * (enumAP N).1.2.2 j⟩
    have hseqN' : seqVec k N = wN := hseqN
    have hN_nz : ∀ j, wN.2 j ≠ 0 := hgoodN.1
    have hc1 : f₁.support.card = (seqVec k idx₁).1 := congrArg Sigma.fst hidx₁.symm
    have hc2 : f₂.support.card = (seqVec k idx₂).1 := congrArg Sigma.fst hidx₂.symm
    have hc3 : f₃.support.card = (seqVec k idx₃).1 := congrArg Sigma.fst hidx₃.symm
    by_cases h1N : idx₁ = N <;> by_cases h2N : idx₂ = N <;> by_cases h3N : idx₃ = N
    · -- Case 1: idx₁ = idx₂ = idx₃ = N
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans (by rw [h1N, hseqN'])) e₁
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans (by rw [h2N, hseqN'])) e₂
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans (by rw [h3N, hseqN'])) e₃
      have hrel' : (p : ℚ) • pad e₁' wN.2 + (q : ℚ) • pad e₃' wN.2 =
          ((p + q : ℕ) : ℚ) • pad e₂' wN.2 := by
        rw [he₁', he₂', he₃']; exact hlinPad
      have ⟨he12, _⟩ := same_profile_eq_embs e₁' e₂' e₃' hN_nz (by omega) (by omega) hrel'
      apply hdiff12
      apply b.repr.injective
      ext x
      by_cases hxF : x ∈ F
      · obtain ⟨i, hi⟩ := mem_range_orderEmbOfFin hxF
        rw [← hi, ← pad_subOrderEmb_eq f₁ hs1 i, ← pad_subOrderEmb_eq f₂ hs2 i]
        change pad e₁ (profile v₁).2 i = pad e₂ (profile v₂).2 i
        rw [← he₁', ← he₂', he12]
      · have h10 : f₁ x = 0 := Finsupp.notMem_support_iff.mp fun h => hxF (hs1 h)
        have h20 : f₂ x = 0 := Finsupp.notMem_support_iff.mp fun h => hxF (hs2 h)
        exact h10.trans h20.symm
    · -- Case 3a: idx₁ = N, idx₂ = N, idx₃ < N
      have h3lt : idx₃ < N := lt_of_le_of_ne hle3 h3N
      have hprev3 : buildPrefix k N ⟨idx₃, h3lt⟩ = seqVec k idx₃ :=
        buildPrefix_eq_seqVec k N ⟨idx₃, h3lt⟩
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans (by rw [h1N, hseqN'])) e₁
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans (by rw [h2N, hseqN'])) e₂
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans hprev3.symm) e₃
      have hbad := (hgoodN.2.2 p q hp1 hpk hq1 hqk ⟨idx₃, h3lt⟩ F.card
        (by
          have hw1 : (enumAP N).1.1 = f₁.support.card := by
            rw [hc1, h1N, hseqN']
          have hw2 : (enumAP N).1.1 = f₂.support.card := by
            rw [hc2, h2N, hseqN']
          have hw3 : (buildPrefix k N ⟨idx₃, h3lt⟩).1 = f₃.support.card := by
            rw [hprev3, hc3]
          omega) e₁' e₂' e₃').2.1
      rw [he₁', he₂', he₃'] at hbad
      exact hbad hlinPad
    · -- Case 3b: idx₁ = N, idx₃ = N, idx₂ < N
      have h2lt : idx₂ < N := lt_of_le_of_ne hle2 h2N
      have hprev2 : buildPrefix k N ⟨idx₂, h2lt⟩ = seqVec k idx₂ :=
        buildPrefix_eq_seqVec k N ⟨idx₂, h2lt⟩
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans (by rw [h1N, hseqN'])) e₁
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans (by rw [h3N, hseqN'])) e₃
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans hprev2.symm) e₂
      have hbad := (hgoodN.2.2 p q hp1 hpk hq1 hqk ⟨idx₂, h2lt⟩ F.card
        (by
          have hw1 : (enumAP N).1.1 = f₁.support.card := by rw [hc1, h1N, hseqN']
          have hw3 : (enumAP N).1.1 = f₃.support.card := by rw [hc3, h3N, hseqN']
          have hw2 : (buildPrefix k N ⟨idx₂, h2lt⟩).1 = f₂.support.card := by rw [hprev2, hc2]
          omega) e₁' e₃' e₂').1
      rw [he₁', he₂', he₃'] at hbad
      exact hbad hlinPad
    · -- Case 2a: idx₁ = N, idx₂ < N, idx₃ < N
      have h2lt : idx₂ < N := lt_of_le_of_ne hle2 h2N
      have h3lt : idx₃ < N := lt_of_le_of_ne hle3 h3N
      have hprev2 : buildPrefix k N ⟨idx₂, h2lt⟩ = seqVec k idx₂ :=
        buildPrefix_eq_seqVec k N ⟨idx₂, h2lt⟩
      have hprev3 : buildPrefix k N ⟨idx₃, h3lt⟩ = seqVec k idx₃ :=
        buildPrefix_eq_seqVec k N ⟨idx₃, h3lt⟩
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans (by rw [h1N, hseqN'])) e₁
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans hprev2.symm) e₂
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans hprev3.symm) e₃
      have hbad := (hgoodN.2.1 p q hp1 hpk hq1 hqk ⟨idx₂, h2lt⟩ ⟨idx₃, h3lt⟩ F.card
        (by
          have hw1 : (enumAP N).1.1 = f₁.support.card := by rw [hc1, h1N, hseqN']
          have hw2 : (buildPrefix k N ⟨idx₂, h2lt⟩).1 = f₂.support.card := by rw [hprev2, hc2]
          have hw3 : (buildPrefix k N ⟨idx₃, h3lt⟩).1 = f₃.support.card := by rw [hprev3, hc3]
          omega) e₂' e₃' e₁').2.2
      rw [he₁', he₂', he₃'] at hbad
      exact hbad hlinPad
    · -- Case 3c: idx₂ = N, idx₃ = N, idx₁ < N
      have h1lt : idx₁ < N := lt_of_le_of_ne hle1 h1N
      have hprev1 : buildPrefix k N ⟨idx₁, h1lt⟩ = seqVec k idx₁ :=
        buildPrefix_eq_seqVec k N ⟨idx₁, h1lt⟩
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans hprev1.symm) e₁
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans (by rw [h2N, hseqN'])) e₂
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans (by rw [h3N, hseqN'])) e₃
      have hbad := (hgoodN.2.2 p q hp1 hpk hq1 hqk ⟨idx₁, h1lt⟩ F.card
        (by
          have hw2 : (enumAP N).1.1 = f₂.support.card := by rw [hc2, h2N, hseqN']
          have hw3 : (enumAP N).1.1 = f₃.support.card := by rw [hc3, h3N, hseqN']
          have hw1 : (buildPrefix k N ⟨idx₁, h1lt⟩).1 = f₁.support.card := by rw [hprev1, hc1]
          omega) e₂' e₃' e₁').2.2
      rw [he₁', he₂', he₃'] at hbad
      exact hbad hlinPad
    · -- Case 2b: idx₂ = N, idx₁ < N, idx₃ < N
      have h1lt : idx₁ < N := lt_of_le_of_ne hle1 h1N
      have h3lt : idx₃ < N := lt_of_le_of_ne hle3 h3N
      have hprev1 : buildPrefix k N ⟨idx₁, h1lt⟩ = seqVec k idx₁ :=
        buildPrefix_eq_seqVec k N ⟨idx₁, h1lt⟩
      have hprev3 : buildPrefix k N ⟨idx₃, h3lt⟩ = seqVec k idx₃ :=
        buildPrefix_eq_seqVec k N ⟨idx₃, h3lt⟩
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans hprev1.symm) e₁
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans (by rw [h2N, hseqN'])) e₂
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans hprev3.symm) e₃
      have hbad := (hgoodN.2.1 p q hp1 hpk hq1 hqk ⟨idx₁, h1lt⟩ ⟨idx₃, h3lt⟩ F.card
        (by
          have hw2 : (enumAP N).1.1 = f₂.support.card := by rw [hc2, h2N, hseqN']
          have hw1 : (buildPrefix k N ⟨idx₁, h1lt⟩).1 = f₁.support.card := by rw [hprev1, hc1]
          have hw3 : (buildPrefix k N ⟨idx₃, h3lt⟩).1 = f₃.support.card := by rw [hprev3, hc3]
          omega) e₁' e₃' e₂').1
      rw [he₁', he₂', he₃'] at hbad
      exact hbad hlinPad
    · -- Case 2c: idx₃ = N, idx₁ < N, idx₂ < N
      have h1lt : idx₁ < N := lt_of_le_of_ne hle1 h1N
      have h2lt : idx₂ < N := lt_of_le_of_ne hle2 h2N
      have hprev1 : buildPrefix k N ⟨idx₁, h1lt⟩ = seqVec k idx₁ :=
        buildPrefix_eq_seqVec k N ⟨idx₁, h1lt⟩
      have hprev2 : buildPrefix k N ⟨idx₂, h2lt⟩ = seqVec k idx₂ :=
        buildPrefix_eq_seqVec k N ⟨idx₂, h2lt⟩
      obtain ⟨e₁', he₁'⟩ := pad_cast_vec (hidx₁.symm.trans hprev1.symm) e₁
      obtain ⟨e₂', he₂'⟩ := pad_cast_vec (hidx₂.symm.trans hprev2.symm) e₂
      obtain ⟨e₃', he₃'⟩ := pad_cast_vec (hidx₃.symm.trans (by rw [h3N, hseqN'])) e₃
      have hbad := (hgoodN.2.1 p q hp1 hpk hq1 hqk ⟨idx₁, h1lt⟩ ⟨idx₂, h2lt⟩ F.card
        (by
          have hw3 : (enumAP N).1.1 = f₃.support.card := by rw [hc3, h3N, hseqN']
          have hw1 : (buildPrefix k N ⟨idx₁, h1lt⟩).1 = f₁.support.card := by rw [hprev1, hc1]
          have hw2 : (buildPrefix k N ⟨idx₂, h2lt⟩).1 = f₂.support.card := by rw [hprev2, hc2]
          omega) e₁' e₂' e₃').2.1
      rw [he₁', he₂', he₃'] at hbad
      exact hbad hlinPad
    · -- Impossible: none of idx₁, idx₂, idx₃ equals max idx₁ (max idx₂ idx₃)
      omega

/-- The statement for which Baumgartner actually writes a proof. -/
lemma baumgartner_headline (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ∃ X : Set V,
      (∀ Y, Y.IsAPOfLength ⊤ → (X ∩ Y).Nonempty) ∧
      (∀ Y, Y.IsAPOfLength 3 → (X ∩ Y).ncard ≤ 2) :=
  baumgartner_strong V 3

end Erdos198

#print axioms Erdos198.baumgartner_strong
#print axioms Erdos198.baumgartner_headline
