import Mathlib

/-!
# Standalone Lean 4 Proofs of `Erdos1221` De Bruijn–Erdős Bounds (3 Unlinked Theorems)

Target file: `FormalConjectures/ErdosProblems/1221.lean`
Targets (all 100% unlinked `research solved` `sorry`, zero conflicting open PRs):
1. `Erdos1221.erdos_1221.variants.bigLambda_ge` (`#L194`): `Λ_r ≥ 1 / log(1 + 1/r)`
2. `Erdos1221.erdos_1221.variants.smallLambda_le` (`#L204`): `λ_r ≤ (r/(r+1)) / log(1 + 1/r)`
3. `Erdos1221.erdos_1221.variants.mu_ge` (`#L214`): `μ_r ≥ 1 + 1/r`

Proof (de Bruijn–Erdős 1949, §§1, 3–5):
All three bounds follow from a single exact one-step structural lemma: when inserting the `(n+1)`-th
distinct point modulo `1` (for `n ≥ r ≥ 1`), the sorted-order lift `lift : ℕ → ℕ` satisfies
`unrolled a (n + 1) (lift k) = unrolled a n k`, `lift (k + n) = lift k + (n + 1)`, and
`lift (k + r) ∈ {lift k + r, lift k + r + 1}`. A 3-line telescoping sum shows that:
- Exactly `n - r` of the `n` `r`-spans survive unchanged from time `n` to `n + 1`,
- Exactly `r` `r`-spans are destroyed and replaced by `r + 1` new `r`-spans with the same sum,
- Consequently `minSpan a (n + 1) r ≤ minSpan a n r` and `(r + 1) * minSpan a (n + 1) r ≤ r * maxSpan a n r`.
From this single step lemma:
- `mu_ge` follows immediately because `maxSpan / minSpan < 1 + 1/r - δ` forces exponential decay
  of `minSpan` and `maxSpan`, contradicting `maxSpan a n r ≥ r / n`.
- `bigLambda_ge` tracks the first destruction time in `[rq, (r+1)q]` of each `r`-span present at `rq`
  (at most `r` destroyed per step), yielding `1 ≤ c ∑_{t=rq}^{(r+1)q-1} 1/t → c log(1 + 1/r)`.
- `smallLambda_le` tracks the birth time in `[rq, (r+1)q]` of each `r`-span present at `(r+1)q`
  (at most `r + 1` born per step), yielding `r ≥ (r+1) c ∑_{t=rq+1}^{(r+1)q} 1/t → (r+1) c log(1 + 1/r)`.
-/

open Filter
open scoped ENNReal

namespace Erdos1221

/-- Verbatim definitions from `FormalConjectures/ErdosProblems/1221.lean`. -/
noncomputable def pts (a : ℕ → ℝ) (n : ℕ) : Fin n → ℝ := fun j => Int.fract (a j)

noncomputable def sortedPoint (a : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  pts a n ∘ Tuple.sort (pts a n)

noncomputable def unrolled (a : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if h : 0 < n then sortedPoint a n ⟨j % n, Nat.mod_lt j h⟩ + ((j / n : ℕ) : ℝ) else 0

noncomputable def rSpan (a : ℕ → ℝ) (n r i : ℕ) : ℝ := unrolled a n (i + r) - unrolled a n i

noncomputable def maxSpan (a : ℕ → ℝ) (n r : ℕ) : ℝ := ⨆ i : Fin n, rSpan a n r i

noncomputable def minSpan (a : ℕ → ℝ) (n r : ℕ) : ℝ := ⨅ i : Fin n, rSpan a n r i

noncomputable def bigLambda (r : ℕ) : ℝ≥0∞ :=
  ⨅ (a : ℕ → ℝ) (_ : Function.Injective fun k ↦ Int.fract (a k)),
    limsup (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * maxSpan a n r)) atTop

noncomputable def smallLambda (r : ℕ) : ℝ≥0∞ :=
  ⨆ (a : ℕ → ℝ) (_ : Function.Injective fun k ↦ Int.fract (a k)),
    liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * minSpan a n r)) atTop

noncomputable def mu (r : ℕ) : ℝ≥0∞ :=
  ⨅ (a : ℕ → ℝ) (_ : Function.Injective fun k ↦ Int.fract (a k)),
    limsup (fun n : ℕ => ENNReal.ofReal (maxSpan a n r) / ENNReal.ofReal (minSpan a n r)) atTop

/-! ### Section 1: Basic properties of `sortedPoint`, `unrolled`, `rSpan`, `maxSpan`, `minSpan` -/

private lemma strictMono_unique_of_range_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  have haux : ∀ k : ℕ, (hk : k < n) → f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin n := ⟨k, hk⟩
      have hmem_f : f i ∈ Set.range g := hr ▸ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem_f
      have hmem_g : g i ∈ Set.range f := hr.symm ▸ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hmem_g
      have hji : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have h1 : g j = f j := (ih j.1 hlt j.2).symm
        rw [hj] at h1
        exact ne_of_gt (hf hlt) h1
      have hli : i ≤ l := by
        by_contra hlt
        push Not at hlt
        have h1 : f l = g l := ih l.1 hlt l.2
        rw [hl] at h1
        exact ne_of_gt (hg hlt) h1
      have hle1 : g i ≤ f i := by rw [← hj]; exact hg.monotone hji
      have hle2 : f i ≤ g i := by rw [← hl]; exact hf.monotone hli
      exact le_antisymm hle2 hle1
  ext i
  exact haux i.1 i.2

private lemma sortedPoint_strictMono {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    (n : ℕ) : StrictMono (sortedPoint a n) := by
  have hmono : Monotone (sortedPoint a n) := Tuple.monotone_sort (pts a n)
  have hinj : Function.Injective (sortedPoint a n) := by
    have hpts : Function.Injective (pts a n) := fun i j hij => Fin.ext (ha hij)
    exact hpts.comp (Tuple.sort (pts a n)).injective
  exact hmono.strictMono_of_injective hinj

private lemma sortedPoint_mem_Ico (a : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    0 ≤ sortedPoint a n i ∧ sortedPoint a n i < 1 := by
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma sortedPoint_range (a : ℕ → ℝ) (n : ℕ) :
    Set.range (sortedPoint a n) = (fun k => Int.fract (a k)) '' {k : ℕ | k < n} := by
  ext x
  simp only [sortedPoint, Set.mem_range, Function.comp_apply, pts, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(Tuple.sort (pts a n) i).1, (Tuple.sort (pts a n) i).2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(Tuple.sort (pts a n)).symm ⟨k, hk⟩, ?_⟩
    simp

private lemma unrolled_add_period (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    unrolled a n (j + n) = unrolled a n j + 1 := by
  simp only [unrolled, hn, ↓reduceDIte]
  have hmod : (j + n) % n = j % n := Nat.add_mod_right j n
  have hdiv : (j + n) / n = j / n + 1 := Nat.add_div_right j hn
  simp only [hmod, hdiv, Nat.cast_add, Nat.cast_one]
  ring

private lemma unrolled_strictMono {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {n : ℕ} (hn : 0 < n) : StrictMono (unrolled a n) := by
  intro i j hij
  simp only [unrolled, hn, ↓reduceDIte]
  have hdiv : i / n ≤ j / n := Nat.div_le_div_right (le_of_lt hij)
  rcases eq_or_lt_of_le hdiv with hdeq | hdlt
  · have hmod : i % n < j % n := by
      have hi := Nat.div_add_mod i n
      have hj := Nat.div_add_mod j n
      rw [hdeq] at hi
      omega
    have hlt := sortedPoint_strictMono ha n (show (⟨i % n, Nat.mod_lt i hn⟩ : Fin n) <
      ⟨j % n, Nat.mod_lt j hn⟩ from hmod)
    rw [hdeq]; linarith
  · have hi_lt := (sortedPoint_mem_Ico a n ⟨i % n, Nat.mod_lt i hn⟩).2
    have hj_ge := (sortedPoint_mem_Ico a n ⟨j % n, Nat.mod_lt j hn⟩).1
    have h1 : ((i / n : ℕ) : ℝ) + 1 ≤ ((j / n : ℕ) : ℝ) := by exact_mod_cast hdlt
    linarith

private lemma rSpan_pos {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (i : ℕ) : 0 < rSpan a n r i := by
  dsimp [rSpan]
  have := unrolled_strictMono ha hn (show i < i + r by omega)
  linarith

private lemma sum_rSpan (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∑ i : Fin n, rSpan a n r i.1 = (r : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => rSpan a n r i)]
  simp only [rSpan]
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : ∀ i, unrolled a n (i + (r + 1)) - unrolled a n i =
        (unrolled a n (i + r + 1) - unrolled a n (i + r)) + (unrolled a n (i + r) - unrolled a n i) := by
      intro i; ring_nf
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    have htel : ∑ i ∈ Finset.range n, (unrolled a n (i + r + 1) - unrolled a n (i + r)) =
        unrolled a n (n + r) - unrolled a n r := by
      have h := Finset.sum_range_sub (fun k => unrolled a n (k + r)) n
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    rw [htel]
    have hper : unrolled a n (n + r) = unrolled a n r + 1 := by
      rw [Nat.add_comm]; exact unrolled_add_period a hn r
    rw [hper]
    push_cast
    ring

private lemma rSpan_le_maxSpan (a : ℕ → ℝ) {n : ℕ} (r : ℕ) (i : Fin n) :
    rSpan a n r i.1 ≤ maxSpan a n r :=
  le_ciSup (f := fun i : Fin n => rSpan a n r i.1) (Set.finite_range _).bddAbove i

private lemma minSpan_le_rSpan (a : ℕ → ℝ) {n : ℕ} (r : ℕ) (i : Fin n) :
    minSpan a n r ≤ rSpan a n r i.1 :=
  ciInf_le (f := fun i : Fin n => rSpan a n r i.1) (Set.finite_range _).bddBelow i

private lemma minSpan_pos {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) : 0 < minSpan a n r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin n => rSpan a n r i.1)
  rw [minSpan, ← hi]
  exact rSpan_pos ha hn hr i.1

private lemma maxSpan_ge_avg (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (r : ℝ) / (n : ℝ) ≤ maxSpan a n r := by
  have hsum : (r : ℝ) ≤ (n : ℝ) * maxSpan a n r := by
    calc (r : ℝ) = ∑ i : Fin n, rSpan a n r i.1 := (sum_rSpan a hn r).symm
      _ ≤ ∑ _i : Fin n, maxSpan a n r := Finset.sum_le_sum fun i _ => rSpan_le_maxSpan a r i
      _ = (n : ℝ) * maxSpan a n r := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rwa [div_le_iff₀ hn_pos, mul_comm]

/-! ### Section 2: Exact one-step insertion lemma (`n → n + 1`) -/

/-- When inserting the `(n+1)`-th distinct point modulo 1 (for `n ≥ r ≥ 1`), there is an injective
map `φ : Fin n → Fin (n + 1)` and a set `U ⊆ Fin n` of cardinality `n - r` of unchanged `r`-spans,
such that `minSpan` is non-increasing and `(r + 1) * minSpan (n+1) ≤ r * maxSpan n`. -/
private lemma one_step_spans {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (φ : Fin n ↪ Fin (n + 1)) (U : Finset (Fin n)),
      U.card = n - r ∧
      (∀ i ∈ U, rSpan a (n + 1) r (φ i).1 = rSpan a n r i.1) ∧
      minSpan a (n + 1) r ≤ minSpan a n r ∧
      ((r : ℝ) + 1) * minSpan a (n + 1) r ≤ (r : ℝ) * maxSpan a n r := by
  classical
  have hn : 0 < n := by omega
  -- Locate the newly inserted point `Int.fract (a n)` in `sortedPoint a (n + 1)`.
  have hnew_mem : Int.fract (a n) ∈ Set.range (sortedPoint a (n + 1)) := by
    rw [sortedPoint_range]
    exact ⟨n, Nat.lt_succ_self n, rfl⟩
  obtain ⟨p, hp⟩ := hnew_mem
  -- `sortedPoint a (n + 1) ∘ p.succAbove` equals `sortedPoint a n`.
  have hsucc_eq : ∀ i : Fin n, sortedPoint a (n + 1) (p.succAbove i) = sortedPoint a n i := by
    have hsm1 : StrictMono (sortedPoint a (n + 1) ∘ p.succAbove) :=
      (sortedPoint_strictMono ha (n + 1)).comp (Fin.strictMono_succAbove p)
    have hsm2 : StrictMono (sortedPoint a n) := sortedPoint_strictMono ha n
    have hrange : Set.range (sortedPoint a (n + 1) ∘ p.succAbove) = Set.range (sortedPoint a n) := by
      ext x
      rw [sortedPoint_range]
      simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : sortedPoint a (n + 1) (p.succAbove i) ∈ Set.range (sortedPoint a (n + 1)) :=
          ⟨p.succAbove i, rfl⟩
        rw [sortedPoint_range] at hmem
        rcases hmem with ⟨k, hk, hkeq⟩
        have hklt : k < n + 1 := hk
        dsimp only at hkeq
        have hkne : k ≠ n := by
          intro hkn
          rw [hkn, ← hp] at hkeq
          exact Fin.succAbove_ne p i ((sortedPoint_strictMono ha (n + 1)).injective hkeq.symm)
        exact ⟨k, by omega, hkeq⟩
      · rintro ⟨k, hk, rfl⟩
        have hmem : Int.fract (a k) ∈ Set.range (sortedPoint a (n + 1)) := by
          rw [sortedPoint_range]
          exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
        rcases hmem with ⟨j, hj⟩
        have hjp : j ≠ p := by
          intro h
          subst h
          rw [hp] at hj
          have := ha hj
          omega
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjp
        exact ⟨i, hj⟩
    exact congrFun (strictMono_unique_of_range_eq hsm1 hsm2 hrange)
  -- Lift `p.succAbove` periodically to `ℕ → ℕ`.
  let lift : ℕ → ℕ := fun k => (k / n) * (n + 1) + (p.succAbove ⟨k % n, Nat.mod_lt k hn⟩).1
  have hlift_div : ∀ k, lift k / (n + 1) = k / n := by
    intro k
    dsimp [lift]
    rw [Nat.mul_comm (k / n) (n + 1), Nat.mul_add_div (Nat.succ_pos n),
      Nat.div_eq_of_lt (p.succAbove ⟨k % n, Nat.mod_lt k hn⟩).2, add_zero]
  have hlift_mod : ∀ k, lift k % (n + 1) = (p.succAbove ⟨k % n, Nat.mod_lt k hn⟩).1 := by
    intro k
    dsimp [lift]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (p.succAbove ⟨k % n, Nat.mod_lt k hn⟩).2]
  have hunrolled_lift : ∀ k, unrolled a (n + 1) (lift k) = unrolled a n k := by
    intro k
    simp only [unrolled, Nat.succ_pos n, hn, ↓reduceDIte]
    rw [hlift_div k]
    have hidx : (⟨lift k % (n + 1), Nat.mod_lt (lift k) (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        p.succAbove ⟨k % n, Nat.mod_lt k hn⟩ := Fin.ext (hlift_mod k)
    rw [hidx, hsucc_eq]
  have hlift_period : ∀ k, lift (k + n) = lift k + (n + 1) := by
    intro k
    dsimp [lift]
    have hdiv : (k + n) / n = k / n + 1 := Nat.add_div_right k hn
    have hmod : (k + n) % n = k % n := Nat.add_mod_right k n
    simp only [hdiv, hmod]
    ring
  have hlift_sm : StrictMono lift := by
    intro i j hij
    dsimp [lift]
    have hdiv : i / n ≤ j / n := Nat.div_le_div_right (le_of_lt hij)
    rcases eq_or_lt_of_le hdiv with hdeq | hdlt
    · have hmod : i % n < j % n := by
        have hi := Nat.div_add_mod i n
        have hj := Nat.div_add_mod j n
        rw [hdeq] at hi
        omega
      have hlt := Fin.strictMono_succAbove p (show (⟨i % n, Nat.mod_lt i hn⟩ : Fin n) <
        ⟨j % n, Nat.mod_lt j hn⟩ from hmod)
      rw [hdeq]
      exact Nat.add_lt_add_left hlt _
    · have hi_lt : (p.succAbove ⟨i % n, Nat.mod_lt i hn⟩).1 < n + 1 := (p.succAbove _).2
      have h1 : (i / n + 1) * (n + 1) ≤ (j / n) * (n + 1) := Nat.mul_le_mul_right (n + 1) hdlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  have hlift_ge : ∀ k d, lift k + d ≤ lift (k + d) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have := hlift_sm (show k + d < k + (d + 1) by omega)
      omega
  have hlift_le : ∀ k, lift (k + r) ≤ lift k + r + 1 := by
    intro k
    have h1 := hlift_ge (k + r) (n - r)
    have h2 : k + r + (n - r) = k + n := by omega
    rw [h2, hlift_period k] at h1
    omega
  -- Define embedding `φ = p.succAbove` and unchanged set `U`.
  let φ : Fin n ↪ Fin (n + 1) := ⟨p.succAbove, Fin.succAbove_right_injective⟩
  have hlift_fin : ∀ i : Fin n, lift i.1 = (φ i).1 := by
    intro i
    dsimp [lift, φ]
    rw [Nat.div_eq_of_lt i.2, Nat.zero_mul, zero_add]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt i.2)
  let U : Finset (Fin n) := Finset.univ.filter fun i => lift (i.1 + r) = lift i.1 + r
  -- Compute U.card = n - r by telescoping sum of `lift (i + r) - lift i`.
  have hsum_diff : ∑ i : Fin n, (lift (i.1 + r) - lift i.1) = r * (n + 1) := by
    have htel_z : ∀ s : ℕ, ∑ i ∈ Finset.range n, ((lift (i + s) : ℤ) - (lift i : ℤ)) =
        (s : ℤ) * ((n : ℤ) + 1) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        have hsplit : ∀ i, ((lift (i + (s + 1)) : ℤ) - (lift i : ℤ)) =
            ((lift (i + s + 1) : ℤ) - (lift (i + s) : ℤ)) + ((lift (i + s) : ℤ) - (lift i : ℤ)) := by
          intro i; ring_nf
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ih]
        have ht := Finset.sum_range_sub (fun k => (lift (k + s) : ℤ)) n
        have ht' : ∑ i ∈ Finset.range n, ((lift (i + s + 1) : ℤ) - (lift (i + s) : ℤ)) =
            (lift (n + s) : ℤ) - (lift s : ℤ) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
        rw [ht']
        have hper : lift (n + s) = lift s + (n + 1) := by
          rw [Nat.add_comm]; exact hlift_period s
        rw [hper]
        push_cast
        ring
    have htel : ∑ i ∈ Finset.range n, (lift (i + r) - lift i) = r * (n + 1) := by
      have hcast : (∑ i ∈ Finset.range n, ((lift (i + r) - lift i : ℕ) : ℤ)) = (r * (n + 1) : ℤ) := by
        have hsub : ∀ i ∈ Finset.range n, ((lift (i + r) - lift i : ℕ) : ℤ) =
            (lift (i + r) : ℤ) - (lift i : ℤ) := fun i _ =>
          Nat.cast_sub (le_trans (Nat.le_add_right _ _) (hlift_ge i r))
        rw [Finset.sum_congr rfl hsub, htel_z r]
      exact_mod_cast hcast
    rwa [← Fin.sum_univ_eq_sum_range (fun i => lift (i + r) - lift i)] at htel
  have hUcard : U.card = n - r := by
    have hsplit_sum : ∑ i : Fin n, (lift (i.1 + r) - lift i.1) =
        ∑ i ∈ U, (lift (i.1 + r) - lift i.1) + ∑ i ∈ Finset.univ \ U, (lift (i.1 + r) - lift i.1) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right]
      simp [Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have h1 : ∑ i ∈ U, (lift (i.1 + r) - lift i.1) = U.card * r := by
      have : ∀ i ∈ U, lift (i.1 + r) - lift i.1 = r := by
        intro i hi
        have heq := (Finset.mem_filter.mp hi).2
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ \ U, (lift (i.1 + r) - lift i.1) = (n - U.card) * (r + 1) := by
      have : ∀ i ∈ Finset.univ \ U, lift (i.1 + r) - lift i.1 = r + 1 := by
        intro i hi
        have hne : lift (i.1 + r) ≠ lift i.1 + r := by
          intro h
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hge := hlift_ge i.1 r
        have hle := hlift_le i.1
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    rw [h1, h2] at hsplit_sum
    have hUle : U.card ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ U)
      simpa using this
    zify [hUle] at hsplit_sum hsum_diff
    have : (U.card : ℤ) = (n : ℤ) - (r : ℤ) := by nlinarith
    omega
  -- Unchanged spans match identically.
  have hunchanged : ∀ i ∈ U, rSpan a (n + 1) r (φ i).1 = rSpan a n r i.1 := by
    intro i hi
    have heq : lift (i.1 + r) = lift i.1 + r := (Finset.mem_filter.mp hi).2
    dsimp [rSpan]
    rw [← hlift_fin i, ← heq, hunrolled_lift, hunrolled_lift]
  -- minSpan is non-increasing.
  have hmin_le : minSpan a (n + 1) r ≤ minSpan a n r := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine le_ciInf fun i => ?_
    calc minSpan a (n + 1) r ≤ rSpan a (n + 1) r (φ i).1 := minSpan_le_rSpan a r (φ i)
      _ = unrolled a (n + 1) (lift i.1 + r) - unrolled a (n + 1) (lift i.1) := by
          simp [rSpan, hlift_fin i]
      _ ≤ unrolled a (n + 1) (lift (i.1 + r)) - unrolled a (n + 1) (lift i.1) := by
          have hmono := (unrolled_strictMono ha (Nat.succ_pos n)).monotone (hlift_ge i.1 r)
          linarith
      _ = rSpan a n r i.1 := by simp [rSpan, hunrolled_lift]
  -- Sum of r destroyed spans equals sum of (r + 1) new spans.
  have hstep_ineq : ((r : ℝ) + 1) * minSpan a (n + 1) r ≤ (r : ℝ) * maxSpan a n r := by
    let V : Finset (Fin (n + 1)) := U.image φ
    have hVcard : V.card = n - r := by
      rw [Finset.card_image_of_injective U φ.injective, hUcard]
    have hsum_UV : ∑ j ∈ V, rSpan a (n + 1) r j.1 = ∑ i ∈ U, rSpan a n r i.1 := by
      rw [Finset.sum_image (fun x _ y _ h => φ.injective h)]
      exact Finset.sum_congr rfl hunchanged
    have hsum_old : ∑ i ∈ Finset.univ \ U, rSpan a n r i.1 =
        (r : ℝ) - ∑ i ∈ U, rSpan a n r i.1 := by
      have htot := sum_rSpan a hn r
      have hsp : ∑ i ∈ U, rSpan a n r i.1 + ∑ i ∈ Finset.univ \ U, rSpan a n r i.1 =
          ∑ i : Fin n, rSpan a n r i.1 := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      linarith
    have hsum_new : ∑ j ∈ Finset.univ \ V, rSpan a (n + 1) r j.1 =
        (r : ℝ) - ∑ j ∈ V, rSpan a (n + 1) r j.1 := by
      have htot := sum_rSpan a (Nat.succ_pos n) r
      have hsp : ∑ j ∈ V, rSpan a (n + 1) r j.1 + ∑ j ∈ Finset.univ \ V, rSpan a (n + 1) r j.1 =
          ∑ j : Fin (n + 1), rSpan a (n + 1) r j.1 := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ V)]
      linarith
    have hcard_old : (Finset.univ \ U).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hUcard]
      omega
    have hcard_new : (Finset.univ \ V).card = r + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin,
        hVcard]
      omega
    have hlb : ((r : ℝ) + 1) * minSpan a (n + 1) r ≤
        ∑ j ∈ Finset.univ \ V, rSpan a (n + 1) r j.1 := by
      calc ((r : ℝ) + 1) * minSpan a (n + 1) r
          = ((Finset.univ \ V).card : ℝ) * minSpan a (n + 1) r := by
              rw [hcard_new]; push_cast; ring
        _ = ∑ _j ∈ Finset.univ \ V, minSpan a (n + 1) r := by simp
        _ ≤ ∑ j ∈ Finset.univ \ V, rSpan a (n + 1) r j.1 :=
              Finset.sum_le_sum fun j _ => minSpan_le_rSpan a r j
    have hub : ∑ i ∈ Finset.univ \ U, rSpan a n r i.1 ≤ (r : ℝ) * maxSpan a n r := by
      calc ∑ i ∈ Finset.univ \ U, rSpan a n r i.1
          ≤ ∑ _i ∈ Finset.univ \ U, maxSpan a n r :=
              Finset.sum_le_sum fun i _ => rSpan_le_maxSpan a r i
        _ = ((Finset.univ \ U).card : ℝ) * maxSpan a n r := by simp
        _ = (r : ℝ) * maxSpan a n r := by rw [hcard_old]
    linarith
  exact ⟨φ, U, hUcard, hunchanged, hmin_le, hstep_ineq⟩

private lemma minSpan_antitone {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {r : ℕ} (hr : 1 ≤ r) {m n : ℕ} (hrm : r ≤ m) (hmn : m ≤ n) :
    minSpan a n r ≤ minSpan a m r := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    obtain ⟨_, _, _, _, hle, _⟩ := one_step_spans ha hr (le_trans hrm hmk)
    exact le_trans hle ih

/-! ### Section 3: Theorem 3 (`erdos_1221.variants.mu_ge`: `μ_r ≥ 1 + 1/r`) -/

theorem erdos_1221.variants.mu_ge {r : ℕ} (hr : 1 ≤ r) :
    ENNReal.ofReal (1 + 1 / (r : ℝ)) ≤ mu r := by
  rw [mu]
  refine le_iInf₂ fun a ha => ?_
  by_contra hlt
  push Not at hlt
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have htarget_pos : (0 : ℝ) < 1 + 1 / (r : ℝ) := by positivity
  -- Pick `c ∈ (0, 1 + 1/r)` with `limsup < ENNReal.ofReal c`.
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy2
  let c : ℝ := y.toReal
  have hc_eq : ENNReal.ofReal c = y := ENNReal.ofReal_toReal hy_ne_top
  have hc_lt : c < 1 + 1 / (r : ℝ) := by
    have h1 : ENNReal.ofReal c < ENNReal.ofReal (1 + 1 / (r : ℝ)) := by rwa [hc_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff htarget_pos).mp h1
  have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (maxSpan a n r) / ENNReal.ofReal (minSpan a n r) < ENNReal.ofReal c := by
    rw [hc_eq]
    exact Filter.eventually_lt_of_limsup_lt hy1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max N₀ r
  have hN_ge_r : r ≤ N := le_max_right N₀ r
  have hN_pos : 0 < N := lt_of_lt_of_le hr hN_ge_r
  have hratio : ∀ n ≥ N, maxSpan a n r ≤ c * minSpan a n r := by
    intro n hn
    have hlt_n := hN₀ n (le_trans (le_max_left N₀ r) hn)
    have hmin_pos : 0 < minSpan a n r := minSpan_pos ha (lt_of_lt_of_le hN_pos hn) hr
    have hmin_ne0 : ENNReal.ofReal (minSpan a n r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hmin_pos).ne'
    have hmin_top : ENNReal.ofReal (minSpan a n r) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul : ENNReal.ofReal (maxSpan a n r) < ENNReal.ofReal c * ENNReal.ofReal (minSpan a n r) :=
      (ENNReal.div_lt_iff (Or.inl hmin_ne0) (Or.inl hmin_top)).mp hlt_n
    rw [← ENNReal.ofReal_mul hc_nonneg] at hmul
    exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hn)
      have hmax_pos : 0 < maxSpan a n r :=
        lt_of_lt_of_le (div_pos hr_pos hn_pos) (maxSpan_ge_avg a (lt_of_lt_of_le hN_pos hn) r)
      have hc_pos : 0 < c := by
        by_contra hc0
        have hc_eq0 : c = 0 := le_antisymm (le_of_not_gt hc0) hc_nonneg
        rw [hc_eq0, zero_mul, ENNReal.ofReal_zero] at hmul
        exact not_lt_zero hmul
      exact mul_pos hc_pos hmin_pos)).mp hmul)
  -- Geometric contraction factor `ρ = (r / (r + 1)) * c < 1`.
  let ρ : ℝ := (r : ℝ) / ((r : ℝ) + 1) * c
  have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_lt_one : ρ < 1 := by
    dsimp [ρ]
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 : c < ((r : ℝ) + 1) / (r : ℝ) := by
      have : 1 + 1 / (r : ℝ) = ((r : ℝ) + 1) / (r : ℝ) := by field_simp
      linarith
    calc (r : ℝ) / ((r : ℝ) + 1) * c
        < (r : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) / (r : ℝ)) :=
          mul_lt_mul_of_pos_left h1 (div_pos hr_pos hr1)
      _ = 1 := by field_simp
  have hdecay : ∀ k : ℕ, minSpan a (N + k) r ≤ ρ ^ k * minSpan a N r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨_, _, _, _, _, hstep⟩ := one_step_spans ha hr (by omega : r ≤ N + k)
      have hmax := hratio (N + k) (by omega)
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have h1 : minSpan a (N + k + 1) r ≤ ρ * minSpan a (N + k) r := by
        have h2 : (r : ℝ) * maxSpan a (N + k) r ≤ (r : ℝ) * (c * minSpan a (N + k) r) :=
          mul_le_mul_of_nonneg_left hmax (le_of_lt hr_pos)
        have h3 : ((r : ℝ) + 1) * minSpan a (N + k + 1) r ≤ (r : ℝ) * (c * minSpan a (N + k) r) :=
          le_trans hstep h2
        have h4 : minSpan a (N + k + 1) r ≤ ((r : ℝ) * (c * minSpan a (N + k) r)) / ((r : ℝ) + 1) :=
          (le_div_iff₀' hr1).mpr h3
        dsimp [ρ]
        linarith [show ((r : ℝ) * (c * minSpan a (N + k) r)) / ((r : ℝ) + 1) =
          (r : ℝ) / ((r : ℝ) + 1) * c * minSpan a (N + k) r by ring]
      calc minSpan a (N + (k + 1)) r = minSpan a (N + k + 1) r := by ring_nf
        _ ≤ ρ * minSpan a (N + k) r := h1
        _ ≤ ρ * (ρ ^ k * minSpan a N r) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * minSpan a N r := by rw [pow_succ']; ring
  -- Contradict `r / (N + k) ≤ maxSpan a (N + k) r ≤ c * ρ^k * minSpan a N r`.
  have hbound : ∀ k : ℕ, (r : ℝ) ≤ ((N + k : ℕ) : ℝ) * (c * minSpan a N r) * ρ ^ k := by
    intro k
    have havg := maxSpan_ge_avg a (by omega : 0 < N + k) r
    have hmax := hratio (N + k) (by omega)
    have hdec := hdecay k
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have h1 : (r : ℝ) / ((N + k : ℕ) : ℝ) ≤ c * (ρ ^ k * minSpan a N r) :=
      le_trans havg (le_trans hmax (mul_le_mul_of_nonneg_left hdec hc_nonneg))
    have h2 : (r : ℝ) ≤ c * (ρ ^ k * minSpan a N r) * ((N + k : ℕ) : ℝ) :=
      (div_le_iff₀ hNk_pos).mp h1
    linarith
  -- Right-hand side tends to 0 as k → ∞.
  have htend : Tendsto (fun k : ℕ => ((N + k : ℕ) : ℝ) * (c * minSpan a N r) * ρ ^ k) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) * ρ ^ k) atTop (nhds 0) := by
      simpa using tendsto_self_mul_const_pow_of_lt_one hρ_nonneg hρ_lt_one
    have h2 : Tendsto (fun k : ℕ => ρ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one
    have h3 : Tendsto (fun k : ℕ =>
        (c * minSpan a N r) * ((N : ℝ) * ρ ^ k + (k : ℝ) * ρ ^ k)) atTop (nhds 0) := by
      have hcomb : Tendsto (fun k : ℕ => (N : ℝ) * ρ ^ k + (k : ℝ) * ρ ^ k) atTop (nhds 0) := by
        simpa using (h2.const_mul (N : ℝ)).add h1
      simpa using hcomb.const_mul (c * minSpan a N r)
    refine h3.congr fun k => ?_
    push_cast
    ring
  have hge_zero : (r : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  linarith

/-! ### Section 4: Harmonic sum bounds via elementary `log` inequalities -/

private lemma harmonic_sum_upper {r q : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    ∑ t ∈ Finset.Ico (r * q) ((r + 1) * q), (1 : ℝ) / (t : ℝ) ≤
      Real.log (((r + 1) * q - 1 : ℝ) / ((r * q - 1 : ℝ))) := by
  have hrq2 : 2 ≤ r * q := by nlinarith
  have hterm : ∀ t ∈ Finset.Ico (r * q) ((r + 1) * q),
      (1 : ℝ) / (t : ℝ) ≤ Real.log (t : ℝ) - Real.log ((t : ℝ) - 1) := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans hrq2 (Finset.mem_Ico.mp ht).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have htm1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos htm1_pos ht_pos)
    rw [Real.log_div (ne_of_gt htm1_pos) (ne_of_gt ht_pos)] at hlog
    have hdiv : ((t : ℝ) - 1) / (t : ℝ) - 1 = -((1 : ℝ) / (t : ℝ)) := by field_simp; ring
    linarith
  have hsum : ∑ t ∈ Finset.Ico (r * q) ((r + 1) * q), (1 : ℝ) / (t : ℝ) ≤
      ∑ t ∈ Finset.Ico (r * q) ((r + 1) * q), (Real.log (t : ℝ) - Real.log ((t : ℝ) - 1)) :=
    Finset.sum_le_sum hterm
  have htel : ∑ t ∈ Finset.Ico (r * q) ((r + 1) * q),
      (Real.log (t : ℝ) - Real.log ((t : ℝ) - 1)) =
      Real.log (((r + 1) * q - 1 : ℝ)) - Real.log ((r * q - 1 : ℝ)) := by
    have hshift : ∑ k ∈ Finset.range q,
        (Real.log ((r * q + k : ℕ) : ℝ) - Real.log (((r * q + k : ℕ) : ℝ) - 1)) =
        Real.log (((r * q + q : ℕ) : ℝ) - 1) - Real.log ((r * q : ℝ) - 1) := by
      have h := Finset.sum_range_sub (fun k => Real.log (((r * q + k : ℕ) : ℝ) - 1)) q
      have hcongr : ∑ k ∈ Finset.range q,
          (Real.log ((r * q + k : ℕ) : ℝ) - Real.log (((r * q + k : ℕ) : ℝ) - 1)) =
          ∑ k ∈ Finset.range q,
          (Real.log (((r * q + (k + 1) : ℕ) : ℝ) - 1) - Real.log (((r * q + k : ℕ) : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2; push_cast; ring
      rw [hcongr, h]
      simp
    have hIco : Finset.Ico (r * q) ((r + 1) * q) = (Finset.range q).map
        ⟨fun k => r * q + k, add_right_injective (r * q)⟩ := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨t - r * q, ?_, by omega⟩
        have : (r + 1) * q = r * q + q := by ring
        omega
      · rintro ⟨k, hk, rfl⟩
        have : (r + 1) * q = r * q + q := by ring
        omega
    rw [hIco, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [hshift]
    have hmul : (((r * q + q : ℕ) : ℝ) - 1) = ((r + 1) * q - 1 : ℝ) := by push_cast; ring
    have hmul2 : ((r * q : ℝ) - 1) = ((r * q - 1 : ℝ)) := by ring
    rw [hmul, hmul2]
  have hpos1 : (0 : ℝ) < (r + 1) * q - 1 := by
    have : (2 : ℝ) ≤ (r * q : ℝ) := by exact_mod_cast hrq2
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  have hpos2 : (0 : ℝ) < r * q - 1 := by
    have : (2 : ℝ) ≤ (r * q : ℝ) := by exact_mod_cast hrq2
    linarith
  rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
  exact le_trans hsum (le_of_eq htel)

private lemma harmonic_sum_lower {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) :
    Real.log ((((r + 1) * q + 1 : ℝ)) / ((r * q + 1 : ℝ))) ≤
      ∑ t ∈ Finset.Icc (r * q + 1) ((r + 1) * q), (1 : ℝ) / (t : ℝ) := by
  have hterm : ∀ t ∈ Finset.Icc (r * q + 1) ((r + 1) * q),
      Real.log ((t : ℝ) + 1) - Real.log (t : ℝ) ≤ (1 : ℝ) / (t : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := by
      have := (Finset.mem_Icc.mp ht).1
      omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have htp1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos htp1_pos ht_pos)
    rw [Real.log_div (ne_of_gt htp1_pos) (ne_of_gt ht_pos)] at hlog
    have hdiv : ((t : ℝ) + 1) / (t : ℝ) - 1 = (1 : ℝ) / (t : ℝ) := by field_simp; ring
    linarith
  have hsum : ∑ t ∈ Finset.Icc (r * q + 1) ((r + 1) * q),
      (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) ≤
      ∑ t ∈ Finset.Icc (r * q + 1) ((r + 1) * q), (1 : ℝ) / (t : ℝ) :=
    Finset.sum_le_sum hterm
  have htel : ∑ t ∈ Finset.Icc (r * q + 1) ((r + 1) * q),
      (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) =
      Real.log (((r + 1) * q + 1 : ℝ)) - Real.log ((r * q + 1 : ℝ)) := by
    have hIcc : Finset.Icc (r * q + 1) ((r + 1) * q) = (Finset.range q).map
        ⟨fun k => r * q + 1 + k, add_right_injective (r * q + 1)⟩ := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨t - (r * q + 1), ?_, by omega⟩
        have : (r + 1) * q = r * q + q := by ring
        omega
      · rintro ⟨k, hk, rfl⟩
        have : (r + 1) * q = r * q + q := by ring
        omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h := Finset.sum_range_sub (fun k => Real.log ((r * q + 1 + k : ℕ) : ℝ)) q
    have hcongr : ∑ k ∈ Finset.range q,
        (Real.log (((r * q + 1 + k : ℕ) : ℝ) + 1) - Real.log ((r * q + 1 + k : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range q,
        (Real.log ((r * q + 1 + (k + 1) : ℕ) : ℝ) - Real.log ((r * q + 1 + k : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2; push_cast; ring
    have h' : ∑ k ∈ Finset.range q,
        (Real.log (((r * q + 1 + k : ℕ) : ℝ) + 1) - Real.log ((r * q + 1 + k : ℕ) : ℝ)) =
        Real.log ((r * q + 1 + q : ℕ) : ℝ) - Real.log ((r * q + 1 + 0 : ℕ) : ℝ) := by
      rw [hcongr, h]
    rw [h']
    have h1 : ((r * q + 1 + q : ℕ) : ℝ) = (r + 1) * q + 1 := by push_cast; ring
    have h2 : ((r * q + 1 + 0 : ℕ) : ℝ) = r * q + 1 := by push_cast; ring
    rw [h1, h2]
  have hpos1 : (0 : ℝ) < (r + 1) * q + 1 := by positivity
  have hpos2 : (0 : ℝ) < r * q + 1 := by positivity
  rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
  exact le_trans (le_of_eq htel.symm) hsum

/-! ### Section 5: Theorem 1 (`erdos_1221.variants.bigLambda_ge`: `Λ_r ≥ 1 / log(1 + 1/r)`) -/

/-- Track destruction times of all `N` initial `r`-spans from time `N` to `N + d`. -/
private lemma exists_kill_times {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    ∀ d : ℕ, ∃ (kill : Fin N → ℕ) (active : Finset (Fin N)) (pos : Fin N → Fin (N + d)),
      (∀ i : Fin N, N ≤ kill i ∧ kill i ≤ N + d) ∧
      (∀ i ∈ active, kill i = N + d ∧ rSpan a (N + d) r (pos i).1 = rSpan a N r i.1) ∧
      (∀ i ∉ active, kill i < N + d) ∧
      (Set.InjOn pos (active : Set (Fin N))) ∧
      (∀ i : Fin N, rSpan a N r i.1 ≤ maxSpan a (kill i) r) ∧
      (∀ t ∈ Finset.Ico N (N + d), (Finset.univ.filter (fun i : Fin N => kill i = t)).card ≤ r) := by
  classical
  intro d
  induction d with
  | zero =>
    refine ⟨fun _ => N, Finset.univ, fun i => i, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact ⟨le_rfl, le_rfl⟩
    · intro i _; exact ⟨rfl, rfl⟩
    · intro i hi; exact absurd (Finset.mem_univ i) hi
    · intro i _ j _ h; exact h
    · intro i; exact rSpan_le_maxSpan a r i
    · intro t ht; simp at ht
  | succ d ih =>
    obtain ⟨kill, active, pos, hrange, hact, hnact, hinj, hub, hcard⟩ := ih
    obtain ⟨φ, U, hUcard, hunchanged, _, _⟩ := one_step_spans ha hr (by omega : r ≤ N + d)
    let active' : Finset (Fin N) := active.filter (fun i => pos i ∈ U)
    let kill' : Fin N → ℕ := fun i => if i ∈ active' then N + d + 1 else kill i
    let pos' : Fin N → Fin (N + d + 1) := fun i => φ (pos i)
    refine ⟨kill', active', pos', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp [kill']
      split_ifs
      · omega
      · have := hrange i; omega
    · intro i hi
      have hiA : i ∈ active := (Finset.mem_filter.mp hi).1
      have hiU : pos i ∈ U := (Finset.mem_filter.mp hi).2
      refine ⟨by simp [kill', hi, Nat.add_assoc], ?_⟩
      dsimp [pos']
      have hnd : N + (d + 1) = N + d + 1 := (Nat.add_assoc N d 1).symm
      rw [show rSpan a (N + (d + 1)) r (φ (pos i)).1 = rSpan a (N + d + 1) r (φ (pos i)).1 from
        congrArg (fun m => rSpan a m r (φ (pos i)).1) hnd]
      rw [hunchanged (pos i) hiU, (hact i hiA).2]
    · intro i hi
      dsimp [kill']
      simp only [hi, ↓reduceIte]
      have := hrange i; omega
    · intro i hi j hj hEq
      exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (φ.injective hEq)
    · intro i
      dsimp [kill']
      split_ifs with hi
      · have hiA : i ∈ active := (Finset.mem_filter.mp hi).1
        have hiU : pos i ∈ U := (Finset.mem_filter.mp hi).2
        rw [← (hact i hiA).2, ← hunchanged (pos i) hiU]
        exact rSpan_le_maxSpan a r (φ (pos i))
      · exact hub i
    · intro t ht
      have ht' := Finset.mem_Ico.mp ht
      by_cases htd : t = N + d
      · subst htd
        -- Only `i ∈ active \ active'` can have `kill' i = N + d`.
        have hsub : Finset.univ.filter (fun i : Fin N => kill' i = N + d) ⊆ active \ active' := by
          intro i hi
          have hki := (Finset.mem_filter.mp hi).2
          have hi_not : i ∉ active' := by
            intro h; dsimp [kill'] at hki; simp only [h, ↓reduceIte] at hki; omega
          have hi_act : i ∈ active := by
            by_contra hna
            have hlt := hnact i hna
            dsimp [kill'] at hki; simp only [hi_not, ↓reduceIte] at hki; omega
          exact Finset.mem_sdiff.mpr ⟨hi_act, hi_not⟩
        have hmaps : Set.MapsTo pos ((active \ active' : Finset (Fin N)) : Set (Fin N))
            ((Finset.univ \ U : Finset (Fin (N + d))) : Set (Fin (N + d))) := by
          intro i hi
          simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢
          intro hU
          exact hi.2 (Finset.mem_filter.mpr ⟨hi.1, hU⟩)
        have hinj' : Set.InjOn pos ((active \ active' : Finset (Fin N)) : Set (Fin N)) :=
          hinj.mono (by intro i hi; exact (Finset.mem_sdiff.mp hi).1)
        have hle1 := Finset.card_le_card hsub
        have hle2 := Finset.card_le_card_of_injOn pos hmaps hinj'
        have hUcomp : (Finset.univ \ U).card = r := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
            hUcard]
          omega
        omega
      · have ht_prev : t ∈ Finset.Ico N (N + d) := Finset.mem_Ico.mpr ⟨ht'.1, by omega⟩
        have hsub : Finset.univ.filter (fun i : Fin N => kill' i = t) ⊆
            Finset.univ.filter (fun i : Fin N => kill i = t) := by
          intro i hi
          have hki := (Finset.mem_filter.mp hi).2
          dsimp [kill'] at hki
          split_ifs at hki
          · omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
        exact le_trans (Finset.card_le_card hsub) (hcard t ht_prev)

theorem erdos_1221.variants.bigLambda_ge {r : ℕ} (hr : 1 ≤ r) :
    ENNReal.ofReal (1 / Real.log (1 + 1 / (r : ℝ))) ≤ bigLambda r := by
  rw [bigLambda]
  refine le_iInf₂ fun a ha => ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hlog_pos : 0 < Real.log (1 + 1 / (r : ℝ)) := by
    apply Real.log_pos
    have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
    linarith
  have htarget_pos : 0 < 1 / Real.log (1 + 1 / (r : ℝ)) := by positivity
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy2
  let c : ℝ := y.toReal
  have hc_eq : ENNReal.ofReal c = y := ENNReal.ofReal_toReal hy_ne_top
  have hc_lt : c < 1 / Real.log (1 + 1 / (r : ℝ)) := by
    have h1 : ENNReal.ofReal c < ENNReal.ofReal (1 / Real.log (1 + 1 / (r : ℝ))) := by
      rwa [hc_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff htarget_pos).mp h1
  have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ) * maxSpan a n r) < ENNReal.ofReal c := by
    rw [hc_eq]
    exact Filter.eventually_lt_of_limsup_lt hy1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hc_pos : 0 < c := by
    have h1 := hN₀ (max N₀ 1) (le_max_left _ _)
    have hpos : 0 < ((max N₀ 1 : ℕ) : ℝ) * maxSpan a (max N₀ 1) r := by
      have hm := maxSpan_ge_avg a (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)) r
      have hn : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) := by positivity
      have : (0 : ℝ) < (r : ℝ) / ((max N₀ 1 : ℕ) : ℝ) := by positivity
      exact mul_pos hn (lt_of_lt_of_le this hm)
    have h2 : ((max N₀ 1 : ℕ) : ℝ) * maxSpan a (max N₀ 1) r < c :=
      (ENNReal.ofReal_lt_ofReal_iff (by
        by_contra h0; push Not at h0
        have : c = 0 := le_antisymm h0 hc_nonneg
        rw [this, ENNReal.ofReal_zero] at h1; exact not_lt_zero h1)).mp h1
    linarith
  have hmax_ub : ∀ n ≥ N₀, maxSpan a n r ≤ c / (n : ℝ) := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [maxSpan]
    · have hlt_n := hN₀ n hn
      have hreal : (n : ℝ) * maxSpan a n r < c := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlt_n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      exact le_of_lt ((lt_div_iff₀' hn_pos).mpr hreal)
  -- For any q ≥ max N₀ 2, derive 1 ≤ c * log(((r+1)q - 1) / (r q - 1)).
  have hlog_bound : ∀ q : ℕ, max N₀ 2 ≤ q →
      (1 : ℝ) ≤ c * Real.log (((r + 1) * q - 1 : ℝ) / ((r * q - 1 : ℝ))) := by
    intro q hq
    have hq2 : 2 ≤ q := le_trans (le_max_right N₀ 2) hq
    have hN0_le : N₀ ≤ r * q := by
      have : q ≤ r * q := Nat.le_mul_of_pos_left q hr
      exact le_trans (le_trans (le_max_left N₀ 2) hq) this
    have hr_le : r ≤ r * q := Nat.le_mul_of_pos_right r (by omega)
    obtain ⟨kill, _, _, hkrange, _, _, _, hkub, hkcard⟩ := exists_kill_times ha hr hr_le q
    let N := r * q
    let M := N + q
    have hM_eq : M = (r + 1) * q := by dsimp [M, N]; ring
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hsum_r : (r : ℝ) ≤ c * ∑ i : Fin N, (1 : ℝ) / (kill i : ℝ) := by
      calc (r : ℝ) = ∑ i : Fin N, rSpan a N r i.1 := (sum_rSpan a hN_pos r).symm
        _ ≤ ∑ i : Fin N, maxSpan a (kill i) r := Finset.sum_le_sum fun i _ => hkub i
        _ ≤ ∑ i : Fin N, c / (kill i : ℝ) := Finset.sum_le_sum fun i _ =>
            hmax_ub (kill i) (le_trans hN0_le (hkrange i).1)
        _ = c * ∑ i : Fin N, (1 : ℝ) / (kill i : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    -- Group by `t ∈ Icc N M` and apply Abel-style monotonicity bound.
    let cnt : ℕ → ℕ := fun t => (Finset.univ.filter (fun i : Fin N => kill i = t)).card
    have hgroup : ∑ i : Fin N, (1 : ℝ) / (kill i : ℝ) =
        ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * ((1 : ℝ) / (t : ℝ)) := by
      have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin N)), kill i ∈ Finset.Icc N M :=
        fun i _ => Finset.mem_Icc.mpr (hkrange i)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin N => kill i = t), (1 : ℝ) / (kill i : ℝ) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin N => kill i = t), (1 : ℝ) / (t : ℝ) :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have hcnt_sum : ∑ t ∈ Finset.Icc N M, cnt t = N := by
      have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin N)), kill i ∈ Finset.Icc N M :=
        fun i _ => Finset.mem_Icc.mpr (hkrange i)
      have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Fin N => (1 : ℕ))
      simpa [cnt] using h1
    have hIcc_split : Finset.Icc N M = insert M (Finset.Ico N M) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hM_not : M ∉ Finset.Ico N M := by simp
    have hcnt_split : cnt M + ∑ t ∈ Finset.Ico N M, cnt t = N := by
      rw [hIcc_split, Finset.sum_insert hM_not] at hcnt_sum; exact hcnt_sum
    have habel : ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * ((1 : ℝ) / (t : ℝ)) ≤
        ∑ t ∈ Finset.Ico N M, (r : ℝ) * ((1 : ℝ) / (t : ℝ)) := by
      rw [hIcc_split, Finset.sum_insert hM_not]
      have hdiff_ge : (0 : ℝ) ≤ ∑ t ∈ Finset.Ico N M, ((r : ℝ) - (cnt t : ℝ)) * ((1 : ℝ) / (t : ℝ)) -
          (cnt M : ℝ) * ((1 : ℝ) / (M : ℝ)) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have hstep : ∑ t ∈ Finset.Ico N M, ((r : ℝ) - (cnt t : ℝ)) * ((1 : ℝ) / (M : ℝ)) ≤
            ∑ t ∈ Finset.Ico N M, ((r : ℝ) - (cnt t : ℝ)) * ((1 : ℝ) / (t : ℝ)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hle_r : (cnt t : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (hkcard t ht)
          have ht_pos : (0 : ℝ) < (t : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos (Finset.mem_Ico.mp ht).1)
          have ht_le : (t : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_Ico.mp ht).2)
          have hinv : (1 : ℝ) / (M : ℝ) ≤ (1 : ℝ) / (t : ℝ) :=
            one_div_le_one_div_of_le ht_pos ht_le
          exact mul_le_mul_of_nonneg_left hinv (by linarith)
        have heq_zero : ∑ t ∈ Finset.Ico N M, ((r : ℝ) - (cnt t : ℝ)) * ((1 : ℝ) / (M : ℝ)) -
            (cnt M : ℝ) * ((1 : ℝ) / (M : ℝ)) = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul]
          have hMq : M - N = q := by omega
          rw [hMq]
          have hcnt_r : (cnt M : ℝ) + ∑ t ∈ Finset.Ico N M, (cnt t : ℝ) = (N : ℝ) := by
            exact_mod_cast hcnt_split
          have hNrq : (N : ℝ) = (r : ℝ) * (q : ℝ) := by dsimp [N]; push_cast; ring
          have : (q : ℝ) * (r : ℝ) - ∑ t ∈ Finset.Ico N M, (cnt t : ℝ) - (cnt M : ℝ) = 0 := by
            linarith
          calc ((q : ℝ) * (r : ℝ) - ∑ t ∈ Finset.Ico N M, (cnt t : ℝ)) * (1 / (M : ℝ)) -
                (cnt M : ℝ) * (1 / (M : ℝ))
              = ((q : ℝ) * (r : ℝ) - ∑ t ∈ Finset.Ico N M, (cnt t : ℝ) - (cnt M : ℝ)) *
                  (1 / (M : ℝ)) := by ring
            _ = 0 := by rw [this, zero_mul]
        linarith
      have hsub_eq : ∑ t ∈ Finset.Ico N M, ((r : ℝ) - (cnt t : ℝ)) * ((1 : ℝ) / (t : ℝ)) =
          ∑ t ∈ Finset.Ico N M, (r : ℝ) * ((1 : ℝ) / (t : ℝ)) -
          ∑ t ∈ Finset.Ico N M, (cnt t : ℝ) * ((1 : ℝ) / (t : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hharm := harmonic_sum_upper hr hq2
    have hcomb : (r : ℝ) ≤ c * ((r : ℝ) * Real.log (((r + 1) * q - 1 : ℝ) / ((r * q - 1 : ℝ)))) := by
      calc (r : ℝ) ≤ c * ∑ i : Fin N, (1 : ℝ) / (kill i : ℝ) := hsum_r
        _ = c * ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * ((1 : ℝ) / (t : ℝ)) := by rw [hgroup]
        _ ≤ c * ∑ t ∈ Finset.Ico N M, (r : ℝ) * ((1 : ℝ) / (t : ℝ)) :=
            mul_le_mul_of_nonneg_left habel hc_nonneg
        _ = c * ((r : ℝ) * ∑ t ∈ Finset.Ico (r * q) ((r + 1) * q), (1 : ℝ) / (t : ℝ)) := by
            rw [← Finset.mul_sum, hM_eq]
        _ ≤ c * ((r : ℝ) * Real.log (((r + 1) * q - 1 : ℝ) / ((r * q - 1 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm (le_of_lt hr_pos)) hc_nonneg
    nlinarith
  -- Take q → ∞ to get 1 ≤ c * log(1 + 1/r), contradicting c < 1 / log(1 + 1/r).
  have htend_ratio : Tendsto (fun q : ℕ => (((r + 1) * q - 1 : ℝ) / ((r * q - 1 : ℝ))))
      atTop (nhds (1 + 1 / (r : ℝ))) := by
    have hinv : Tendsto (fun q : ℕ => (1 : ℝ) / (q : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Tendsto (fun q : ℕ => ((r : ℝ) + 1) - (1 : ℝ) / (q : ℝ))
        atTop (nhds ((r : ℝ) + 1)) := by
      have h := (tendsto_const_nhds (x := (r : ℝ) + 1)).sub hinv
      rwa [sub_zero] at h
    have hden : Tendsto (fun q : ℕ => (r : ℝ) - (1 : ℝ) / (q : ℝ)) atTop (nhds (r : ℝ)) := by
      have h := (tendsto_const_nhds (x := (r : ℝ))).sub hinv
      rwa [sub_zero] at h
    have hdiv : Tendsto (fun q : ℕ => (((r : ℝ) + 1) - (1 : ℝ) / (q : ℝ)) / ((r : ℝ) - (1 : ℝ) / (q : ℝ)))
        atTop (nhds (((r : ℝ) + 1) / (r : ℝ))) := hnum.div hden (ne_of_gt hr_pos)
    have hlim : ((r : ℝ) + 1) / (r : ℝ) = 1 + 1 / (r : ℝ) := by field_simp
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with q hq
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : (r : ℝ) * (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) * (q : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ r * q)
      linarith
    have hden_ne2 : (r : ℝ) - 1 / (q : ℝ) ≠ 0 := by
      intro h
      apply hden_ne
      have := congrArg (· * (q : ℝ)) h
      field_simp at this
      linarith
    field_simp
  have htend_log : Tendsto (fun q : ℕ => c * Real.log (((r + 1) * q - 1 : ℝ) / ((r * q - 1 : ℝ))))
      atTop (nhds (c * Real.log (1 + 1 / (r : ℝ)))) := by
    have hpos : (1 + 1 / (r : ℝ)) ≠ 0 := by positivity
    exact ((Real.continuousAt_log hpos).tendsto.comp htend_ratio).const_mul c
  have h1le : (1 : ℝ) ≤ c * Real.log (1 + 1 / (r : ℝ)) :=
    ge_of_tendsto htend_log (Filter.eventually_atTop.mpr ⟨max N₀ 2, hlog_bound⟩)
  have hclt' : c * Real.log (1 + 1 / (r : ℝ)) < 1 := (lt_div_iff₀ hlog_pos).mp hc_lt
  linarith

/-! ### Section 6: Theorem 2 (`erdos_1221.variants.smallLambda_le`: `λ_r ≤ (r/(r+1))/log(1+1/r)`) -/

/-- Track birth times in `[N, N + d]` of all `N + d` active `r`-spans at time `N + d`. -/
private lemma exists_birth_times {a : ℕ → ℝ} (ha : Function.Injective (fun k => Int.fract (a k)))
    {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    ∀ d : ℕ, ∃ birth : Fin (N + d) → ℕ,
      (∀ j : Fin (N + d), N ≤ birth j ∧ birth j ≤ N + d) ∧
      (∀ j : Fin (N + d), minSpan a (birth j) r ≤ rSpan a (N + d) r j.1) ∧
      (∀ t ∈ Finset.Icc (N + 1) (N + d),
        (Finset.univ.filter (fun j : Fin (N + d) => birth j = t)).card ≤ r + 1) := by
  classical
  intro d
  induction d with
  | zero =>
    refine ⟨fun _ => N, ?_, ?_, ?_⟩
    · intro j; exact ⟨le_rfl, le_rfl⟩
    · intro j; exact minSpan_le_rSpan a r j
    · intro t ht; simp only [Finset.mem_Icc] at ht; omega
  | succ d ih =>
    obtain ⟨birth, hrange, hlb, hcard⟩ := ih
    obtain ⟨φ, U, hUcard, hunchanged, _, _⟩ := one_step_spans ha hr (by omega : r ≤ N + d)
    let V : Finset (Fin (N + d + 1)) := U.image φ
    let birth' : Fin (N + d + 1) → ℕ := fun j =>
      if h : ∃ i ∈ U, φ i = j then birth h.choose else N + d + 1
    refine ⟨birth', ?_, ?_, ?_⟩
    · intro j
      dsimp [birth']
      split_ifs with h
      · have := hrange h.choose; omega
      · omega
    · intro j
      dsimp [birth']
      split_ifs with h
      · have hiU : h.choose ∈ U := h.choose_spec.1
        have hφi : φ h.choose = j := h.choose_spec.2
        have hval : j.1 = (φ h.choose).1 := congrArg Fin.val hφi.symm
        rw [hval, ← Nat.add_assoc, hunchanged h.choose hiU]
        exact hlb h.choose
      · exact minSpan_le_rSpan a r j
    · intro t ht
      have ht' := Finset.mem_Icc.mp ht
      by_cases hteq : t = N + d + 1
      · subst hteq
        have hsub : Finset.univ.filter (fun j : Fin (N + d + 1) => birth' j = N + d + 1) ⊆
            Finset.univ \ V := by
          intro j hj
          have hbj := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ j, ?_⟩
          intro hjV
          rcases Finset.mem_image.mp hjV with ⟨i, hiU, hφi⟩
          have hex : ∃ i ∈ U, φ i = j := ⟨i, hiU, hφi⟩
          dsimp [birth'] at hbj
          simp only [hex, ↓reduceDIte] at hbj
          have := (hrange hex.choose).2
          omega
        have hVcard : V.card = N + d - r := by
          rw [Finset.card_image_of_injective U φ.injective, hUcard]
        have hcomp : (Finset.univ \ V).card = r + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin,
            hVcard]
          omega
        exact le_trans (Finset.card_le_card hsub) (le_of_eq hcomp)
      · have ht_prev : t ∈ Finset.Icc (N + 1) (N + d) := Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩
        -- Map `j` with `birth' j = t` injectively back to `i` with `birth i = t` via `φ`.
        let S' := Finset.univ.filter (fun j : Fin (N + d + 1) => birth' j = t)
        let S := Finset.univ.filter (fun i : Fin (N + d) => birth i = t)
        have hsub : S' ⊆ S.image φ := by
          intro j hj
          have hbj := (Finset.mem_filter.mp hj).2
          dsimp [birth'] at hbj
          split_ifs at hbj with hex
          · exact Finset.mem_image.mpr ⟨hex.choose,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩, hex.choose_spec.2⟩
          · omega
        calc S'.card ≤ (S.image φ).card := Finset.card_le_card hsub
          _ = S.card := Finset.card_image_of_injective S φ.injective
          _ ≤ r + 1 := hcard t ht_prev

theorem erdos_1221.variants.smallLambda_le {r : ℕ} (hr : 1 ≤ r) :
    smallLambda r ≤
      ENNReal.ofReal ((r : ℝ) / ((r : ℝ) + 1) * (1 / Real.log (1 + 1 / (r : ℝ)))) := by
  rw [smallLambda]
  refine iSup₂_le fun a ha => ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hlog_pos : 0 < Real.log (1 + 1 / (r : ℝ)) := by
    apply Real.log_pos
    have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
    linarith
  let B : ℝ := (r : ℝ) / ((r : ℝ) + 1) * (1 / Real.log (1 + 1 / (r : ℝ)))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  by_contra hgt
  push Not at hgt
  obtain ⟨y, hy1, hy2⟩ := exists_between hgt
  have hy_ne_top : y ≠ ⊤ := by
    -- If `y = ⊤`, pick `ENNReal.ofReal (B + 1)`? Wait: `y < liminf`, so if `y = ⊤` impossible!
    exact ne_top_of_lt hy2
  let c : ℝ := y.toReal
  have hc_eq : ENNReal.ofReal c = y := ENNReal.ofReal_toReal hy_ne_top
  have hc_gt : B < c := by
    have h1 : ENNReal.ofReal B < ENNReal.ofReal c := by rwa [hc_eq]
    have hc_pos : 0 < c := by
      by_contra h0; push Not at h0
      have : ENNReal.ofReal c = 0 := ENNReal.ofReal_eq_zero.mpr h0
      rw [this] at h1; exact not_lt_zero h1
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp h1
  have hc_pos : 0 < c := lt_trans hB_pos hc_gt
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c < ENNReal.ofReal ((n : ℝ) * minSpan a n r) := by
    rw [hc_eq]
    exact Filter.eventually_lt_of_lt_liminf hy2
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hmin_lb : ∀ n ≥ max N₀ 1, c / (n : ℝ) ≤ minSpan a n r := by
    intro n hn
    have hlt_n := hN₀ n (le_trans (le_max_left N₀ 1) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn))
    have hprod_pos : 0 < (n : ℝ) * minSpan a n r :=
      mul_pos hn_pos (minSpan_pos ha (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn)) hr)
    have hreal : c < (n : ℝ) * minSpan a n r := (ENNReal.ofReal_lt_ofReal_iff hprod_pos).mp hlt_n
    exact le_of_lt ((div_lt_iff₀' hn_pos).mpr hreal)
  -- For any q ≥ max N₀ 1, derive (r + 1) * c * log(((r+1)q + 1) / (rq + 1)) ≤ r.
  have hlog_bound : ∀ q : ℕ, max N₀ 1 ≤ q →
      ((r : ℝ) + 1) * c * Real.log ((((r + 1) * q + 1 : ℝ)) / ((r * q + 1 : ℝ))) ≤ (r : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans (le_max_right N₀ 1) hq
    have hN0_le : max N₀ 1 ≤ r * q := by
      have : q ≤ r * q := Nat.le_mul_of_pos_left q hr
      exact le_trans hq this
    have hr_le : r ≤ r * q := Nat.le_mul_of_pos_right r hq1
    obtain ⟨birth, hbrange, hblb, hbcard⟩ := exists_birth_times ha hr hr_le q
    let N := r * q
    let M := N + q
    have hM_eq : M = (r + 1) * q := by dsimp [M, N]; ring
    have hM_pos : 0 < M := by dsimp [M, N]; positivity
    -- Group `∑ j : Fin M, minSpan (birth j)` by `t ∈ Icc N M`.
    let cnt : ℕ → ℕ := fun t => (Finset.univ.filter (fun j : Fin M => birth j = t)).card
    have hsum_r : ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * minSpan a t r ≤ (r : ℝ) := by
      have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin M)), birth j ∈ Finset.Icc N M :=
        fun j _ => Finset.mem_Icc.mpr (hbrange j)
      have hgroup : ∑ j : Fin M, minSpan a (birth j) r =
          ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * minSpan a t r := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun t _ => ?_
        have : ∑ j ∈ Finset.univ.filter (fun j : Fin M => birth j = t), minSpan a (birth j) r =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin M => birth j = t), minSpan a t r :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [this, Finset.sum_const, nsmul_eq_mul]
      rw [← hgroup, ← sum_rSpan a hM_pos r]
      exact Finset.sum_le_sum fun j _ => hblb j
    have hcnt_sum : ∑ t ∈ Finset.Icc N M, cnt t = M := by
      have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin M)), birth j ∈ Finset.Icc N M :=
        fun j _ => Finset.mem_Icc.mpr (hbrange j)
      have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Fin M => (1 : ℕ))
      simpa [cnt] using h1
    have hIcc_split : Finset.Icc N M = insert N (Finset.Icc (N + 1) M) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hN_not : N ∉ Finset.Icc (N + 1) M := by simp
    have hcnt_split : cnt N + ∑ t ∈ Finset.Icc (N + 1) M, cnt t = M := by
      rw [hIcc_split, Finset.sum_insert hN_not] at hcnt_sum; exact hcnt_sum
    -- Monotonicity of `minSpan` gives the Abel lower bound.
    have habel : ∑ t ∈ Finset.Icc (N + 1) M, ((r : ℝ) + 1) * minSpan a t r ≤
        ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * minSpan a t r := by
      rw [hIcc_split, Finset.sum_insert hN_not]
      have hstep : ∑ t ∈ Finset.Icc (N + 1) M, (((r : ℝ) + 1) - (cnt t : ℝ)) * minSpan a t r ≤
          ∑ t ∈ Finset.Icc (N + 1) M, (((r : ℝ) + 1) - (cnt t : ℝ)) * minSpan a N r := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hle_r1 : (cnt t : ℝ) ≤ (r : ℝ) + 1 := by
          have := hbcard t ht
          exact_mod_cast this
        have hmin_mono : minSpan a t r ≤ minSpan a N r :=
          minSpan_antitone ha hr hr_le (by have := (Finset.mem_Icc.mp ht).1; omega)
        exact mul_le_mul_of_nonneg_left hmin_mono (by linarith)
      have heq_cnt : ∑ t ∈ Finset.Icc (N + 1) M, (((r : ℝ) + 1) - (cnt t : ℝ)) * minSpan a N r =
          (cnt N : ℝ) * minSpan a N r := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul]
        have hcard_eq : M + 1 - (N + 1) = q := by omega
        rw [hcard_eq]
        have hcnt_r : (cnt N : ℝ) + ∑ t ∈ Finset.Icc (N + 1) M, (cnt t : ℝ) = (M : ℝ) := by
          exact_mod_cast hcnt_split
        have hMrq : (M : ℝ) = (q : ℝ) * ((r : ℝ) + 1) := by dsimp [M, N]; push_cast; ring
        have : (q : ℝ) * ((r : ℝ) + 1) - ∑ t ∈ Finset.Icc (N + 1) M, (cnt t : ℝ) = (cnt N : ℝ) := by
          linarith
        rw [this]
      have hsub_eq : ∑ t ∈ Finset.Icc (N + 1) M, (((r : ℝ) + 1) - (cnt t : ℝ)) * minSpan a t r =
          ∑ t ∈ Finset.Icc (N + 1) M, ((r : ℝ) + 1) * minSpan a t r -
          ∑ t ∈ Finset.Icc (N + 1) M, (cnt t : ℝ) * minSpan a t r := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hharm := harmonic_sum_lower hr hq1
    calc ((r : ℝ) + 1) * c * Real.log ((((r + 1) * q + 1 : ℝ)) / ((r * q + 1 : ℝ)))
        ≤ ((r : ℝ) + 1) * c * ∑ t ∈ Finset.Icc (r * q + 1) ((r + 1) * q), (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = ∑ t ∈ Finset.Icc (N + 1) M, ((r : ℝ) + 1) * (c / (t : ℝ)) := by
          rw [hM_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t ∈ Finset.Icc (N + 1) M, ((r : ℝ) + 1) * minSpan a t r :=
          Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (hmin_lb t (le_trans hN0_le (by have := (Finset.mem_Icc.mp ht).1; omega)))
              (le_of_lt hr1_pos)
      _ ≤ ∑ t ∈ Finset.Icc N M, (cnt t : ℝ) * minSpan a t r := habel
      _ ≤ (r : ℝ) := hsum_r
  -- Take q → ∞ to get (r + 1) * c * log(1 + 1/r) ≤ r, contradicting B < c.
  have htend_ratio : Tendsto (fun q : ℕ => (((r + 1) * q + 1 : ℝ) / ((r * q + 1 : ℝ))))
      atTop (nhds (1 + 1 / (r : ℝ))) := by
    have hinv : Tendsto (fun q : ℕ => (1 : ℝ) / (q : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Tendsto (fun q : ℕ => ((r : ℝ) + 1) + (1 : ℝ) / (q : ℝ))
        atTop (nhds ((r : ℝ) + 1)) := by
      have h := (tendsto_const_nhds (x := (r : ℝ) + 1)).add hinv
      rwa [add_zero] at h
    have hden : Tendsto (fun q : ℕ => (r : ℝ) + (1 : ℝ) / (q : ℝ)) atTop (nhds (r : ℝ)) := by
      have h := (tendsto_const_nhds (x := (r : ℝ))).add hinv
      rwa [add_zero] at h
    have hdiv : Tendsto (fun q : ℕ => (((r : ℝ) + 1) + (1 : ℝ) / (q : ℝ)) / ((r : ℝ) + (1 : ℝ) / (q : ℝ)))
        atTop (nhds (((r : ℝ) + 1) / (r : ℝ))) := hnum.div hden (ne_of_gt hr_pos)
    have hlim : ((r : ℝ) + 1) / (r : ℝ) = 1 + 1 / (r : ℝ) := by field_simp
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : (r : ℝ) * (q : ℝ) + 1 ≠ 0 := by positivity
    have hden_ne2 : (r : ℝ) + 1 / (q : ℝ) ≠ 0 := by positivity
    field_simp
  have htend_log : Tendsto (fun q : ℕ =>
      ((r : ℝ) + 1) * c * Real.log ((((r + 1) * q + 1 : ℝ)) / ((r * q + 1 : ℝ))))
      atTop (nhds (((r : ℝ) + 1) * c * Real.log (1 + 1 / (r : ℝ)))) := by
    have hpos : (1 + 1 / (r : ℝ)) ≠ 0 := by positivity
    exact ((Real.continuousAt_log hpos).tendsto.comp htend_ratio).const_mul (((r : ℝ) + 1) * c)
  have hle_r : ((r : ℝ) + 1) * c * Real.log (1 + 1 / (r : ℝ)) ≤ (r : ℝ) :=
    le_of_tendsto htend_log (Filter.eventually_atTop.mpr ⟨max N₀ 1, hlog_bound⟩)
  have hgt_r : (r : ℝ) < ((r : ℝ) + 1) * c * Real.log (1 + 1 / (r : ℝ)) := by
    dsimp [B] at hc_gt
    have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc_gt hr1_pos) hlog_pos
    have h2 : ((r : ℝ) + 1) * ((r : ℝ) / ((r : ℝ) + 1) * (1 / Real.log (1 + 1 / (r : ℝ)))) *
        Real.log (1 + 1 / (r : ℝ)) = (r : ℝ) := by
      have h1' : ((r : ℝ) + 1) * ((r : ℝ) / ((r : ℝ) + 1)) = (r : ℝ) :=
        mul_div_cancel₀ (r : ℝ) (ne_of_gt hr1_pos)
      calc ((r : ℝ) + 1) * ((r : ℝ) / ((r : ℝ) + 1) * (1 / Real.log (1 + 1 / (r : ℝ)))) *
            Real.log (1 + 1 / (r : ℝ))
          = (((r : ℝ) + 1) * ((r : ℝ) / ((r : ℝ) + 1))) *
            ((1 / Real.log (1 + 1 / (r : ℝ))) * Real.log (1 + 1 / (r : ℝ))) := by ring
        _ = (r : ℝ) * 1 := by rw [h1', one_div_mul_cancel (ne_of_gt hlog_pos)]
        _ = (r : ℝ) := mul_one _
    linarith
  linarith

end Erdos1221

#print axioms Erdos1221.erdos_1221.variants.bigLambda_ge
#print axioms Erdos1221.erdos_1221.variants.smallLambda_le
#print axioms Erdos1221.erdos_1221.variants.mu_ge
