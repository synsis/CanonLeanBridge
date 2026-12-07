import Mathlib

open Filter

/--
A list version of `Set.IsAPOfLengthWith`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
decreasing arithmetic progression of length `k`.
-/
def HasMonotoneAP {α : Type*} [AddCommMonoid α] {β : Type*} [Preorder β] (f : β → α) (k : ℕ) :
    Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

namespace Erdos195

private def zbit (x : ℤ) (k : ℕ) : Bool :=
  (x / (2 : ℤ) ^ k) % 2 == 1

private lemma zbit_succ (x : ℤ) (k : ℕ) : zbit x (k + 1) = zbit (x / 2) k := by
  unfold zbit
  have hdiv : x / (2 : ℤ) ^ (k + 1) = (x / 2) / (2 : ℤ) ^ k := by
    have hk : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    have h2 : (0 : ℤ) < (2 : ℤ) := by norm_num
    rw [pow_succ']
    have h1 := Int.emod_add_mul_ediv x 2
    have h2' := Int.emod_add_mul_ediv (x / 2) ((2 : ℤ) ^ k)
    have hr1 : 0 ≤ x % 2 ∧ x % 2 < 2 := ⟨Int.emod_nonneg x (by norm_num), Int.emod_lt_of_pos x h2⟩
    have hr2 : 0 ≤ (x / 2) % (2 : ℤ) ^ k ∧ (x / 2) % (2 : ℤ) ^ k < (2 : ℤ) ^ k :=
      ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩
    have heq : x = 2 * (2 : ℤ) ^ k * ((x / 2) / (2 : ℤ) ^ k) + (2 * ((x / 2) % (2 : ℤ) ^ k) + x % 2) := by
      linarith
    have hrem_nn : 0 ≤ 2 * ((x / 2) % (2 : ℤ) ^ k) + x % 2 := by linarith
    have hrem_lt : 2 * ((x / 2) % (2 : ℤ) ^ k) + x % 2 < 2 * (2 : ℤ) ^ k := by linarith
    calc
      x / (2 * (2 : ℤ) ^ k)
        = (2 * (2 : ℤ) ^ k * ((x / 2) / (2 : ℤ) ^ k) + (2 * ((x / 2) % (2 : ℤ) ^ k) + x % 2)) /
            (2 * (2 : ℤ) ^ k) := by rw [← heq]
      _ = (x / 2) / (2 : ℤ) ^ k + (2 * ((x / 2) % (2 : ℤ) ^ k) + x % 2) / (2 * (2 : ℤ) ^ k) := by
          rw [Int.mul_add_ediv_left _ _ (by positivity)]
      _ = (x / 2) / (2 : ℤ) ^ k := by
          rw [Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, add_zero]
  rw [hdiv]

private lemma zbit_zero_eq_iff (x y : ℤ) : zbit x 0 = zbit y 0 ↔ (2 : ℤ) ∣ (x - y) := by
  unfold zbit
  simp only [pow_zero, Int.ediv_one]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
  have hy : y % 2 = 0 ∨ y % 2 = 1 := Int.emod_two_eq_zero_or_one y
  constructor
  · intro h
    have hmod : x % 2 = y % 2 := by
      rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
      · omega
      · rw [hx0, hy1] at h; exact absurd h (by decide)
      · rw [hx1, hy0] at h; exact absurd h (by decide)
      · omega
    exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
  · intro ⟨q, hq⟩
    have : x % 2 = y % 2 := by omega
    simp [this]

private lemma zbit_eq_iff_dvd (x y : ℤ) (m : ℕ) :
    (∀ k < m, zbit x k = zbit y k) ↔ (2 : ℤ) ^ m ∣ (x - y) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    constructor
    · intro h
      have h0 : (2 : ℤ) ∣ (x - y) := (zbit_zero_eq_iff x y).mp (h 0 (Nat.zero_lt_succ m))
      have htail : ∀ k < m, zbit (x / 2) k = zbit (y / 2) k := by
        intro k hk
        rw [← zbit_succ, ← zbit_succ]
        exact h (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨q, hq⟩ := (ih (x / 2) (y / 2)).mp htail
      have hmod : x % 2 = y % 2 := by
        obtain ⟨r, hr⟩ := h0
        omega
      have hdiv : x - y = 2 * (x / 2 - y / 2) := by omega
      rw [hdiv, hq, pow_succ']
      exact ⟨q, by ring⟩
    · intro ⟨q, hq⟩
      have h0 : (2 : ℤ) ∣ (x - y) := by
        rw [pow_succ'] at hq
        exact ⟨2 ^ m * q, by linarith⟩
      have hmod : x % 2 = y % 2 := by
        obtain ⟨r, hr⟩ := h0
        omega
      have hdiv : x - y = 2 * (x / 2 - y / 2) := by omega
      have hdiv_eq : x / 2 - y / 2 = 2 ^ m * q := by
        rw [pow_succ'] at hq
        linarith
      have htail : ∀ k < m, zbit (x / 2) k = zbit (y / 2) k :=
        (ih (x / 2) (y / 2)).mpr ⟨q, hdiv_eq⟩
      intro k hk
      cases k with
      | zero => exact (zbit_zero_eq_iff x y).mpr h0
      | succ k =>
        rw [zbit_succ, zbit_succ]
        exact htail k (Nat.lt_of_succ_lt_succ hk)

private lemma exists_zbit_ne {x y : ℤ} (h : x ≠ y) : ∃ k : ℕ, zbit x k ≠ zbit y k := by
  by_contra hall
  push Not at hall
  let m : ℕ := (x - y).natAbs + 1
  have hdvd : (2 : ℤ) ^ m ∣ (x - y) := (zbit_eq_iff_dvd x y m).mp fun k _ ↦ hall k
  have hne : x - y ≠ 0 := sub_ne_zero.mpr h
  have hle : 2 ^ m ≤ (x - y).natAbs := by
    have hdvd_nat : 2 ^ m ∣ (x - y).natAbs := by
      have h1 : ((2 ^ m : ℕ) : ℤ) ∣ (x - y) := by exact_mod_cast hdvd
      exact Int.natCast_dvd.mp h1
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd_nat
  have hlt : (x - y).natAbs < 2 ^ m := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  omega

private noncomputable def firstDiff (x y : ℤ) (h : x ≠ y) : ℕ :=
  Nat.find (exists_zbit_ne h)

private lemma firstDiff_spec {x y : ℤ} (h : x ≠ y) :
    zbit x (firstDiff x y h) ≠ zbit y (firstDiff x y h) :=
  Nat.find_spec (exists_zbit_ne h)

private lemma firstDiff_lt {x y : ℤ} (h : x ≠ y) {k : ℕ} (hk : k < firstDiff x y h) :
    zbit x k = zbit y k := by
  by_contra hne
  exact Nat.find_min (exists_zbit_ne h) hk hne

private lemma firstDiff_symm {x y : ℤ} (h : x ≠ y) :
    firstDiff x y h = firstDiff y x h.symm := by
  apply le_antisymm
  · exact Nat.find_min' _ (Ne.symm (firstDiff_spec h.symm))
  · exact Nat.find_min' _ (Ne.symm (firstDiff_spec h))

private lemma firstDiff_eq_of_dvd {x y x' y' : ℤ} (h : x ≠ y) (h' : x' ≠ y')
    (heq : x - y = x' - y') : firstDiff x y h = firstDiff x' y' h' := by
  apply le_antisymm
  · apply Nat.find_min'
    intro hbit
    have hall : ∀ k < firstDiff x' y' h' + 1, zbit x k = zbit y k := by
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have hd : (2 : ℤ) ^ firstDiff x' y' h' ∣ (x' - y') :=
          (zbit_eq_iff_dvd x' y' _).mp fun j hj ↦ firstDiff_lt h' hj
        rw [← heq] at hd
        exact (zbit_eq_iff_dvd x y _).mpr hd k hlt
      · exact hbit
    have hd1 : (2 : ℤ) ^ (firstDiff x' y' h' + 1) ∣ (x - y) :=
      (zbit_eq_iff_dvd x y _).mp hall
    rw [heq] at hd1
    exact firstDiff_spec h' ((zbit_eq_iff_dvd x' y' _).mpr hd1 _ (Nat.lt_succ_self _))
  · apply Nat.find_min'
    intro hbit
    have hall : ∀ k < firstDiff x y h + 1, zbit x' k = zbit y' k := by
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have hd : (2 : ℤ) ^ firstDiff x y h ∣ (x - y) :=
          (zbit_eq_iff_dvd x y _).mp fun j hj ↦ firstDiff_lt h hj
        rw [heq] at hd
        exact (zbit_eq_iff_dvd x' y' _).mpr hd k hlt
      · exact hbit
    have hd1 : (2 : ℤ) ^ (firstDiff x y h + 1) ∣ (x' - y') :=
      (zbit_eq_iff_dvd x' y' _).mp hall
    rw [← heq] at hd1
    exact firstDiff_spec h ((zbit_eq_iff_dvd x y _).mpr hd1 _ (Nat.lt_succ_self _))

private def prec (x y : ℤ) : Prop :=
  ∃ h : x ≠ y, zbit x (firstDiff x y h) = false

private lemma prec_irrefl (x : ℤ) : ¬ prec x x := by
  rintro ⟨h, _⟩; exact h rfl

private lemma prec_asymm {x y : ℤ} (hxy : prec x y) : ¬ prec y x := by
  obtain ⟨hne, hx⟩ := hxy
  rintro ⟨hne', hy⟩
  rw [firstDiff_symm hne'] at hy
  have hspec := firstDiff_spec hne
  rw [hx, hy] at hspec
  exact hspec rfl

private lemma prec_total {x y : ℤ} (h : x ≠ y) : prec x y ∨ prec y x := by
  cases hx : zbit x (firstDiff x y h)
  · exact Or.inl ⟨h, hx⟩
  · right
    refine ⟨h.symm, ?_⟩
    rw [firstDiff_symm h.symm]
    have hspec := firstDiff_spec h
    rw [hx] at hspec
    cases hy : zbit y (firstDiff x y h)
    · rfl
    · rw [hy] at hspec; exact absurd rfl hspec

private lemma prec_trans {x y z : ℤ} (hxy : prec x y) (hyz : prec y z) : prec x z := by
  obtain ⟨h1, hx1⟩ := hxy
  obtain ⟨h2, hy2⟩ := hyz
  have hspec1 := firstDiff_spec h1
  rw [hx1] at hspec1
  have hy1 : zbit y (firstDiff x y h1) = true := by
    cases h : zbit y (firstDiff x y h1) <;> simp_all
  have hspec2 := firstDiff_spec h2
  rw [hy2] at hspec2
  have hz2 : zbit z (firstDiff y z h2) = true := by
    cases h : zbit z (firstDiff y z h2) <;> simp_all
  have hxz : x ≠ z := by
    rintro rfl
    exact prec_asymm ⟨h1, hx1⟩ ⟨h2, hy2⟩
  rcases lt_trichotomy (firstDiff x y h1) (firstDiff y z h2) with hlt | heq | hgt
  · have hfd : firstDiff x z hxz = firstDiff x y h1 := by
      apply le_antisymm
      · apply Nat.find_min'
        have hyz_eq : zbit y (firstDiff x y h1) = zbit z (firstDiff x y h1) := firstDiff_lt h2 hlt
        rw [← hyz_eq, hx1, hy1]
        decide
      · exact Nat.le_of_not_lt fun hlt' ↦
          firstDiff_spec hxz ((firstDiff_lt h1 hlt').trans (firstDiff_lt h2 (hlt'.trans hlt)))
    exact ⟨hxz, hfd ▸ hx1⟩
  · rw [heq, hy2] at hy1
    exact absurd hy1 (by decide)
  · have hfd : firstDiff x z hxz = firstDiff y z h2 := by
      apply le_antisymm
      · apply Nat.find_min'
        have hxy_eq : zbit x (firstDiff y z h2) = zbit y (firstDiff y z h2) := firstDiff_lt h1 hgt
        rw [hxy_eq, hy2, hz2]
        decide
      · exact Nat.le_of_not_lt fun hlt' ↦
          firstDiff_spec hxz ((firstDiff_lt h1 (hlt'.trans hgt)).trans (firstDiff_lt h2 hlt'))
    refine ⟨hxz, ?_⟩
    rw [hfd, firstDiff_lt h1 hgt, hy2]

private lemma prec_no_3ap {x y z : ℤ} (hap : x + z = 2 * y) :
    ¬ (prec x y ∧ prec y z) := by
  rintro ⟨⟨h1, hx1⟩, ⟨h2, hy2⟩⟩
  have hdiff : x - y = y - z := by omega
  have hfd : firstDiff x y h1 = firstDiff y z h2 := firstDiff_eq_of_dvd h1 h2 hdiff
  have hspec1 := firstDiff_spec h1
  rw [hx1, hfd, hy2] at hspec1
  exact hspec1 rfl

private lemma prec_shift_4ap {x d : ℤ} (hd : d ≠ 0) :
    prec x (x + d) ↔ prec (x + 2 * d) (x + 3 * d) := by
  have h1 : x ≠ x + d := by omega
  have h2 : x + 2 * d ≠ x + 3 * d := by omega
  have hfd : firstDiff x (x + d) h1 = firstDiff (x + 2 * d) (x + 3 * d) h2 :=
    firstDiff_eq_of_dvd h1 h2 (by ring)
  have hdvd : (2 : ℤ) ^ firstDiff x (x + d) h1 ∣ (x - (x + d)) :=
    (zbit_eq_iff_dvd x (x + d) _).mp fun k hk ↦ firstDiff_lt h1 hk
  have hdvd2 : (2 : ℤ) ^ (firstDiff x (x + d) h1 + 1) ∣ (x - (x + 2 * d)) := by
    obtain ⟨q, hq⟩ := hdvd
    rw [pow_succ']
    exact ⟨q, by linarith⟩
  have hbit : zbit x (firstDiff x (x + d) h1) = zbit (x + 2 * d) (firstDiff x (x + d) h1) :=
    (zbit_eq_iff_dvd x (x + 2 * d) _).mpr hdvd2 _ (Nat.lt_succ_self _)
  constructor
  · rintro ⟨_, hx⟩
    exact ⟨h2, by rw [← hfd, ← hbit, hx]⟩
  · rintro ⟨_, hx2⟩
    exact ⟨h1, by rw [hbit, hfd, hx2]⟩

private lemma exists_posLevel (n : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ n < 16 ^ (2 * m) := by
  refine ⟨n + 1, by omega, ?_⟩
  have h1 : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 1) ≤ 16 ^ (2 * (n + 1)) := by
    calc
      2 ^ (n + 1) ≤ 16 ^ (n + 1) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 16 ^ (2 * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma exists_negLevel (n : ℕ) : ∃ m : ℕ, n ≤ 16 ^ (2 * m + 1) := by
  refine ⟨n, ?_⟩
  have h1 : n < 2 ^ (2 * n + 1) := Nat.lt_trans (by omega) Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * n + 1) ≤ 16 ^ (2 * n + 1) := Nat.pow_le_pow_left (by norm_num) _
  omega

private noncomputable def posLevel (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.find (exists_posLevel n)

private noncomputable def negLevel (n : ℕ) : ℕ :=
  Nat.find (exists_negLevel n)

private noncomputable def block (x : ℤ) : ℕ :=
  if 0 ≤ x then 2 * posLevel x.toNat else 2 * negLevel (-x).toNat + 1

private lemma block_zero : block 0 = 0 := by
  simp [block, posLevel]

private lemma block_eq_zero_iff {x : ℤ} : block x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold block at h
    split_ifs at h with hx
    · have hp : posLevel x.toNat = 0 := by omega
      unfold posLevel at hp
      split_ifs at hp with hx0
      · omega
      · have hge := (Nat.find_spec (exists_posLevel x.toNat)).1
        omega
  · rintro rfl; exact block_zero

private lemma pos_block_bounds {x : ℤ} (hx : 0 ≤ x) {m : ℕ} (hm : block x = 2 * m) :
    (m = 0 ∧ x = 0) ∨ (1 ≤ m ∧ (16 : ℤ) ^ (2 * m - 2) ≤ x ∧ x < (16 : ℤ) ^ (2 * m)) := by
  have hp : posLevel x.toNat = m := by
    unfold block at hm
    simp only [hx, ↓reduceIte] at hm
    omega
  by_cases hx0 : x = 0
  · subst hx0
    simp [posLevel] at hp
    exact Or.inl ⟨hp.symm, rfl⟩
  · right
    have hxnat : x.toNat ≠ 0 := by omega
    have hspec : 1 ≤ m ∧ x.toNat < 16 ^ (2 * m) := by
      unfold posLevel at hp
      simp only [hxnat, ↓reduceIte] at hp
      rw [← hp]
      exact Nat.find_spec (exists_posLevel x.toNat)
    refine ⟨hspec.1, ?_, ?_⟩
    · rcases eq_or_lt_of_le hspec.1 with rfl | hm2
      · norm_num; omega
      · have hmin : ¬ (1 ≤ m - 1 ∧ x.toNat < 16 ^ (2 * (m - 1))) := by
          unfold posLevel at hp
          simp only [hxnat, ↓reduceIte] at hp
          have hlt : m - 1 < Nat.find (exists_posLevel x.toNat) := by omega
          exact Nat.find_min (exists_posLevel x.toNat) hlt
        have hge : 16 ^ (2 * (m - 1)) ≤ x.toNat := by omega
        have heq : 2 * (m - 1) = 2 * m - 2 := by omega
        rw [heq] at hge
        have hgeZ : (16 : ℤ) ^ (2 * m - 2) ≤ (x.toNat : ℤ) := by exact_mod_cast hge
        omega
    · have hltZ : (x.toNat : ℤ) < (16 : ℤ) ^ (2 * m) := by exact_mod_cast hspec.2
      omega

private lemma neg_block_bounds {x : ℤ} (hx : x < 0) {m : ℕ} (hm : block x = 2 * m + 1) :
    (m = 0 ∧ -(16 : ℤ) ≤ x ∧ x < 0) ∨
      (1 ≤ m ∧ -(16 : ℤ) ^ (2 * m + 1) ≤ x ∧ x < -(16 : ℤ) ^ (2 * m - 1)) := by
  have hn : negLevel (-x).toNat = m := by
    unfold block at hm
    have hnot : ¬ (0 ≤ x) := by omega
    simp only [hnot, ↓reduceIte] at hm
    omega
  have hspec : (-x).toNat ≤ 16 ^ (2 * m + 1) := by
    unfold negLevel at hn
    rw [← hn]
    exact Nat.find_spec (exists_negLevel (-x).toNat)
  have hlow : -(16 : ℤ) ^ (2 * m + 1) ≤ x := by
    have hZ : ((-x).toNat : ℤ) ≤ (16 : ℤ) ^ (2 * m + 1) := by exact_mod_cast hspec
    omega
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · left
    norm_num at hlow
    exact ⟨rfl, hlow, hx⟩
  · right
    have hmin : ¬ ((-x).toNat ≤ 16 ^ (2 * (m - 1) + 1)) := by
      unfold negLevel at hn
      have hlt : m - 1 < Nat.find (exists_negLevel (-x).toNat) := by omega
      exact Nat.find_min (exists_negLevel (-x).toNat) hlt
    have heq : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    rw [heq] at hmin
    have hgt : 16 ^ (2 * m - 1) < (-x).toNat := by omega
    have hgtZ : (16 : ℤ) ^ (2 * m - 1) < ((-x).toNat : ℤ) := by exact_mod_cast hgt
    exact ⟨hm1, hlow, by omega⟩

private lemma block_pos_mono {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : block x ≤ block y := by
  have hy : 0 ≤ y := le_trans hx hxy
  unfold block
  simp only [hx, hy, ↓reduceIte]
  suffices posLevel x.toNat ≤ posLevel y.toNat by omega
  unfold posLevel
  split_ifs with hx0 hy0
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · apply Nat.find_min'
    have hspec := Nat.find_spec (exists_posLevel y.toNat)
    exact ⟨hspec.1, lt_of_le_of_lt (Int.toNat_le_toNat hxy) hspec.2⟩

private lemma block_neg_antimono {x y : ℤ} (hy : y < 0) (hxy : x ≤ y) : block y ≤ block x := by
  have hx : x < 0 := lt_of_le_of_lt hxy hy
  unfold block
  have hnx : ¬ (0 ≤ x) := by omega
  have hny : ¬ (0 ≤ y) := by omega
  simp only [hnx, hny, ↓reduceIte]
  suffices negLevel (-y).toNat ≤ negLevel (-x).toNat by omega
  unfold negLevel
  apply Nat.find_min'
  have hspec := Nat.find_spec (exists_negLevel (-x).toNat)
  exact le_trans (Int.toNat_le_toNat (by omega)) hspec

private lemma abs_le_of_block_le {x : ℤ} {t : ℕ} (hb : block x ≤ t) :
    -(16 : ℤ) ^ t ≤ x ∧ x ≤ (16 : ℤ) ^ t := by
  by_cases hx : 0 ≤ x
  · have hpos : block x = 2 * posLevel x.toNat := by simp [block, hx]
    rcases pos_block_bounds hx hpos with ⟨_, rfl⟩ | ⟨hm1, _, hlt⟩
    · have hnn : (0 : ℤ) ≤ (16 : ℤ) ^ t := by positivity
      exact ⟨by linarith, hnn⟩
    · have hpow : (16 : ℤ) ^ (2 * posLevel x.toNat) ≤ (16 : ℤ) ^ t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hnn : (0 : ℤ) ≤ (16 : ℤ) ^ t := by positivity
      omega
  · push Not at hx
    have hneg : block x = 2 * negLevel (-x).toNat + 1 := by
      have hnot : ¬ (0 ≤ x) := by omega
      simp [block, hnot]
    rcases neg_block_bounds hx hneg with ⟨h0, hlow, _⟩ | ⟨hm1, hlow, _⟩
    · have ht1 : 1 ≤ t := by omega
      have hpow : (16 : ℤ) ≤ (16 : ℤ) ^ t := by
        simpa using (pow_le_pow_right₀ (a := (16 : ℤ)) (by norm_num) ht1)
      omega
    · have hpow : (16 : ℤ) ^ (2 * negLevel (-x).toNat + 1) ≤ (16 : ℤ) ^ t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hnn : (0 : ℤ) ≤ (16 : ℤ) ^ t := by positivity
      omega

private lemma block_ge_of_pos_ge {x : ℤ} {m : ℕ} (h : (16 : ℤ) ^ (2 * m) ≤ x) :
    2 * (m + 1) ≤ block x := by
  have hx : 0 ≤ x := le_trans (by positivity) h
  have hpos : block x = 2 * posLevel x.toNat := by simp [block, hx]
  rcases pos_block_bounds hx hpos with ⟨h0, hx0⟩ | ⟨hm1, _, hlt⟩
  · subst hx0
    have : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m) := one_le_pow₀ (by norm_num)
    omega
  · by_contra hltb
    have hle : posLevel x.toNat ≤ m := by omega
    have hpow : (16 : ℤ) ^ (2 * posLevel x.toNat) ≤ (16 : ℤ) ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega

private lemma block_ge_of_neg_lt {x : ℤ} {m : ℕ} (h : x < -(16 : ℤ) ^ (2 * m + 1)) :
    2 * (m + 1) + 1 ≤ block x := by
  have hx : x < 0 := by
    have : (0 : ℤ) ≤ (16 : ℤ) ^ (2 * m + 1) := by positivity
    linarith
  have hneg : block x = 2 * negLevel (-x).toNat + 1 := by
    have hnot : ¬ (0 ≤ x) := by omega
    simp [block, hnot]
  rcases neg_block_bounds hx hneg with ⟨h0, hlow, _⟩ | ⟨hm1, hlow, _⟩
  · have hpow : (16 : ℤ) ≤ (16 : ℤ) ^ (2 * m + 1) := by
      simpa using (pow_le_pow_right₀ (a := (16 : ℤ)) (by norm_num) (by omega : 1 ≤ 2 * m + 1))
    omega
  · by_contra hltb
    have hle : negLevel (-x).toNat ≤ m := by omega
    have hpow : (16 : ℤ) ^ (2 * negLevel (-x).toNat + 1) ≤ (16 : ℤ) ^ (2 * m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega

private def ltZ (x y : ℤ) : Prop :=
  block x < block y ∨ (block x = block y ∧ if Even (block x / 2) then prec x y else prec y x)

private lemma ltZ_irrefl (x : ℤ) : ¬ ltZ x x := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · split_ifs at h <;> exact prec_irrefl x h

private lemma ltZ_asymm {x y : ℤ} (h : ltZ x y) : ¬ ltZ y x := by
  rcases h with hlt | ⟨heq, hp⟩
  · rintro (hlt' | ⟨heq', _⟩) <;> omega
  · rintro (hlt' | ⟨_, hp'⟩)
    · omega
    · rw [← heq] at hp'
      split_ifs at hp hp'
      · exact prec_asymm hp hp'
      · exact prec_asymm hp hp'

private lemma ltZ_total {x y : ℤ} (h : x ≠ y) : ltZ x y ∨ ltZ y x := by
  rcases lt_trichotomy (block x) (block y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases prec_total h with hp | hp
    · by_cases hev : Even (block x / 2)
      · exact Or.inl (Or.inr ⟨heq, by simp [hev, hp]⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, by simp [← heq, hev, hp]⟩)
    · by_cases hev : Even (block x / 2)
      · exact Or.inr (Or.inr ⟨heq.symm, by simp [← heq, hev, hp]⟩)
      · exact Or.inl (Or.inr ⟨heq, by simp [hev, hp]⟩)
  · exact Or.inr (Or.inl hgt)

private lemma ltZ_trans {x y z : ℤ} (hxy : ltZ x y) (hyz : ltZ y z) : ltZ x z := by
  rcases hxy with h1 | ⟨heq1, hp1⟩
  · rcases hyz with h2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (by omega)
  · rcases hyz with h2 | ⟨heq2, hp2⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨heq1.trans heq2, ?_⟩
      rw [← heq1] at hp2
      split_ifs at hp1 hp2 ⊢
      · exact prec_trans hp1 hp2
      · exact prec_trans hp2 hp1

private lemma ltZ_no_same_block_3ap {x y z : ℤ} (hap : x + z = 2 * y)
    (hxy : ltZ x y) (hyz : ltZ y z) (hb1 : block x = block y) (hb2 : block y = block z) : False := by
  have hp1 : if Even (block x / 2) then prec x y else prec y x := by
    rcases hxy with h | ⟨_, h⟩
    · omega
    · exact h
  have hp2 : if Even (block x / 2) then prec y z else prec z y := by
    rcases hyz with h | ⟨_, h⟩
    · omega
    · rw [← hb1] at h; exact h
  split_ifs at hp1 hp2
  · exact prec_no_3ap hap ⟨hp1, hp2⟩
  · exact prec_no_3ap (by omega : z + x = 2 * y) ⟨hp2, hp1⟩

private lemma ltZ_no_adjacent_level_4ap {x d : ℤ} (hd : d ≠ 0)
    (h1 : ltZ x (x + d)) (h2 : ltZ (x + 2 * d) (x + 3 * d))
    (hb1 : block x = block (x + d)) (hb2 : block (x + 2 * d) = block (x + 3 * d))
    (hparity : block (x + 2 * d) / 2 = block x / 2 + 1) : False := by
  have hp1 : if Even (block x / 2) then prec x (x + d) else prec (x + d) x := by
    rcases h1 with h | ⟨_, h⟩
    · omega
    · exact h
  have hp2 : if Even (block (x + 2 * d) / 2) then prec (x + 2 * d) (x + 3 * d)
      else prec (x + 3 * d) (x + 2 * d) := by
    rcases h2 with h | ⟨_, h⟩
    · omega
    · exact h
  have hshift := prec_shift_4ap (x := x) hd
  by_cases hev : Even (block x / 2)
  · have hodd : ¬ Even (block (x + 2 * d) / 2) := by
      rw [hparity]; exact (Nat.even_add_one.mp · |> (·.elim hev))
    simp only [hev, ↓reduceIte] at hp1
    simp only [hodd, ↓reduceIte] at hp2
    exact prec_asymm (hshift.mp hp1) hp2
  · have hev2 : Even (block (x + 2 * d) / 2) := by
      rw [hparity]; exact Nat.even_add_one.mpr hev
    simp only [hev, ↓reduceIte] at hp1
    simp only [hev2, ↓reduceIte] at hp2
    exact prec_asymm (hshift.mpr hp2) hp1

private lemma block_le_of_ltZ {x y : ℤ} (h : ltZ x y) : block x ≤ block y := by
  rcases h with hlt | ⟨heq, _⟩ <;> omega

private noncomputable def rank (x : ℤ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc (-(16 : ℤ) ^ (block x)) ((16 : ℤ) ^ (block x))).filter (fun y ↦ ltZ y x)).card

private lemma ltZ_mem_box {x y : ℤ} (h : ltZ y x) :
    y ∈ Finset.Icc (-(16 : ℤ) ^ (block x)) ((16 : ℤ) ^ (block x)) := by
  rw [Finset.mem_Icc]
  exact abs_le_of_block_le (block_le_of_ltZ h)

private lemma rank_strictMono {x y : ℤ} (h : ltZ x y) : rank x < rank y := by
  classical
  unfold rank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨ltZ_mem_box h, h⟩
    · rw [Finset.mem_filter]
      intro hx
      exact ltZ_irrefl x hx.2
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    have hzy : ltZ z y := ltZ_trans hz.2 h
    exact ⟨ltZ_mem_box hzy, hzy⟩

private lemma rank_inj : Function.Injective rank := by
  intro x y heq
  by_contra hne
  rcases ltZ_total hne with h | h
  · exact absurd heq (ne_of_lt (rank_strictMono h))
  · exact absurd heq (ne_of_gt (rank_strictMono h))

private lemma rank_lt_iff {x y : ℤ} : rank x < rank y ↔ ltZ x y := by
  constructor
  · intro hlt
    have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rcases ltZ_total hne with h | h
    · exact h
    · exact absurd (rank_strictMono h) (not_lt.mpr hlt.le)
  · exact rank_strictMono

private lemma rank_zero : rank 0 = 0 := by
  classical
  unfold rank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hlt
  rcases hlt with h | ⟨heq, hp⟩
  · rw [block_zero] at h; omega
  · rw [block_zero] at heq
    have hy0 : y = 0 := block_eq_zero_iff.mp heq
    subst hy0
    split_ifs at hp <;> exact prec_irrefl 0 hp

private lemma rank_surj : Function.Surjective rank := by
  classical
  intro n
  induction n with
  | zero => exact ⟨0, rank_zero⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    let B : ℤ := (16 : ℤ) ^ (2 * (block x + 2))
    let T : Finset ℤ := (Finset.Icc (-B) B).filter (fun y ↦ ltZ x y)
    have hTne : T.Nonempty := by
      let w : ℤ := (16 : ℤ) ^ (2 * (block x + 1))
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩⟩
      · have hle : w ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnn : (0 : ℤ) ≤ B := by positivity
        have hwnn : (0 : ℤ) ≤ w := by positivity
        omega
      · left
        have hbw : 2 * (block x + 2) ≤ block w := block_ge_of_pos_ge le_rfl
        omega
    -- Find the ltZ-minimum of T.
    have hex_min : ∀ s : Finset ℤ, s.Nonempty → ∃ y ∈ s, ∀ z ∈ s, z = y ∨ ltZ y z := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert a s ha ihs =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hne
        · exact ⟨a, Finset.mem_singleton_self a, fun z hz ↦ Or.inl (Finset.mem_singleton.mp hz)⟩
        · obtain ⟨y, hy, hmin⟩ := ihs hne
          have hay : a ≠ y := fun h ↦ ha (h ▸ hy)
          rcases ltZ_total hay with hlt | hgt
          · refine ⟨a, Finset.mem_insert_self a s, fun z hz ↦ ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact Or.inl rfl
            · rcases hmin z hzs with rfl | hyz
              · exact Or.inr hlt
              · exact Or.inr (ltZ_trans hlt hyz)
          · refine ⟨y, Finset.mem_insert_of_mem hy, fun z hz ↦ ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact Or.inr hgt
            · exact hmin z hzs
    obtain ⟨y, hyT, hymin⟩ := hex_min T hTne
    have hxy : ltZ x y := (Finset.mem_filter.mp hyT).2
    have hpred : (Finset.Icc (-(16 : ℤ) ^ (block y)) ((16 : ℤ) ^ (block y))).filter (fun z ↦ ltZ z y) =
        insert x ((Finset.Icc (-(16 : ℤ) ^ (block x)) ((16 : ℤ) ^ (block x))).filter (fun z ↦ ltZ z x)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨_, hzy⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · rcases ltZ_total hzx with hlt | hgt
          · exact Or.inr ⟨ltZ_mem_box hlt, hlt⟩
          · exfalso
            have hzB : z ∈ T := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_Icc.mpr ?_, hgt⟩
              have hyB : y ∈ Finset.Icc (-B) B := (Finset.mem_filter.mp hyT).1
              have hby_le : block z ≤ block y := block_le_of_ltZ hzy
              -- Since y ∈ T, we know block z ≤ block y. Check if z ∈ [-B, B]:
              -- Actually y has block y ≤ 2 * (block x + 2) since w ∈ T had block w = 2*(block x+2) or we bound directly!
              have hwT : (16 : ℤ) ^ (2 * (block x + 1)) ∈ T := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_Icc.mpr ?_, Or.inl ?_⟩
                · have hle : (16 : ℤ) ^ (2 * (block x + 1)) ≤ B :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  have hnn : (0 : ℤ) ≤ B := by positivity
                  have hwnn : (0 : ℤ) ≤ (16 : ℤ) ^ (2 * (block x + 1)) := by positivity
                  omega
                · have hbw : 2 * (block x + 2) ≤ block ((16 : ℤ) ^ (2 * (block x + 1))) :=
                    block_ge_of_pos_ge le_rfl
                  omega
              have hyw : block y ≤ block ((16 : ℤ) ^ (2 * (block x + 1))) := by
                rcases hymin _ hwT with hEq | hLt
                · rw [hEq]
                · exact block_le_of_ltZ hLt
              have hbw_eq : block ((16 : ℤ) ^ (2 * (block x + 1))) ≤ 2 * (block x + 2) := by
                have hbl : ∀ z : ℤ, 0 ≤ z → block z = 2 * posLevel z.toNat := fun z hz ↦ by
                  simp [block, hz]
                rw [hbl _ (by positivity)]
                have hpl : posLevel ((16 : ℤ) ^ (2 * (block x + 1))).toNat ≤ block x + 2 := by
                  unfold posLevel
                  split_ifs
                  · omega
                  · apply Nat.find_min'
                    refine ⟨by omega, ?_⟩
                    have h1 : ((16 : ℤ) ^ (2 * (block x + 1))).toNat = 16 ^ (2 * (block x + 1)) := by
                      have : (16 : ℤ) ^ (2 * (block x + 1)) = ((16 ^ (2 * (block x + 1)) : ℕ) : ℤ) := by
                        push_cast; rfl
                      rw [this, Int.toNat_natCast]
                    rw [h1]
                    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
                omega
              exact abs_le_of_block_le (hby_le.trans (hyw.trans hbw_eq))
            rcases hymin z hzB with rfl | hyz
            · exact ltZ_irrefl z hzy
            · exact ltZ_asymm hzy hyz
      · rintro (rfl | ⟨_, hzx⟩)
        · exact ⟨ltZ_mem_box hxy, hxy⟩
        · have hzy := ltZ_trans hzx hxy
          exact ⟨ltZ_mem_box hzy, hzy⟩
    refine ⟨y, ?_⟩
    change ((Finset.Icc (-(16 : ℤ) ^ (block y)) ((16 : ℤ) ^ (block y))).filter (fun z ↦ ltZ z y)).card = n + 1
    rw [hpred, Finset.card_insert_of_notMem]
    · exact congrArg (· + 1) hx
    · intro hx'; exact ltZ_irrefl x (Finset.mem_filter.mp hx').2

private lemma no_inc_5ap {x d : ℤ} (hd : 0 < d)
    (h01 : ltZ x (x + d))
    (h12 : ltZ (x + d) (x + 2 * d))
    (h23 : ltZ (x + 2 * d) (x + 3 * d))
    (h34 : ltZ (x + 3 * d) (x + 4 * d)) : False := by
  let x₀ := x
  let x₁ := x + d
  let x₂ := x + 2 * d
  let x₃ := x + 3 * d
  let x₄ := x + 4 * d
  have hb01 : block x₀ ≤ block x₁ := block_le_of_ltZ h01
  have hb12 : block x₁ ≤ block x₂ := block_le_of_ltZ h12
  have hb23 : block x₂ ≤ block x₃ := block_le_of_ltZ h23
  have hb34 : block x₃ ≤ block x₄ := block_le_of_ltZ h34
  -- All negative terms must lie in the same block, so x₂ ≥ 0.
  have hx2_nonneg : 0 ≤ x₂ := by
    by_contra hneg
    push Not at hneg
    have h02 : block x₀ = block x₁ ∧ block x₁ = block x₂ := by
      have h10 : block x₁ ≤ block x₀ := block_neg_antimono (by omega) (by omega)
      have h21 : block x₂ ≤ block x₁ := block_neg_antimono hneg (by omega)
      omega
    exact ltZ_no_same_block_3ap (by omega : x₀ + x₂ = 2 * x₁) h01 h12 h02.1 h02.2
  have hx3_nonneg : 0 ≤ x₃ := by omega
  have hx4_nonneg : 0 ≤ x₄ := by omega
  let m₂ := posLevel x₂.toNat
  let m₃ := posLevel x₃.toNat
  let m₄ := posLevel x₄.toNat
  have hbm2 : block x₂ = 2 * m₂ := by simp [block, hx2_nonneg, m₂]
  have hbm3 : block x₃ = 2 * m₃ := by simp [block, hx3_nonneg, m₃]
  have hbm4 : block x₄ = 2 * m₄ := by simp [block, hx4_nonneg, m₄]
  have hm23 : m₂ ≤ m₃ := by omega
  have hm34 : m₃ ≤ m₄ := by omega
  have hm24 : m₂ < m₄ := by
    by_contra hge
    have heq1 : block x₂ = block x₃ := by omega
    have heq2 : block x₃ = block x₄ := by omega
    exact ltZ_no_same_block_3ap (by omega : x₂ + x₄ = 2 * x₃) h23 h34 heq1 heq2
  rcases eq_or_lt_of_le hm23 with h23eq | h23lt
  · -- Subcase 1A: m₂ = m₃ < m₄
    have hbm23 : block x₂ = block x₃ := by omega
    have hm2_ge1 : 1 ≤ m₂ := by
      by_contra h0
      have hm0 : m₂ = 0 := by omega
      have hx20 : x₂ = 0 := block_eq_zero_iff.mp (by omega)
      have hx30 : x₃ = 0 := block_eq_zero_iff.mp (by omega)
      omega
    have hx4_ge : (16 : ℤ) ^ (2 * m₂) ≤ x₄ := by
      rcases pos_block_bounds hx4_nonneg hbm4 with ⟨h0, _⟩ | ⟨_, hge, _⟩
      · omega
      · exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hge
    have hb1_lt : block x₁ < 2 * m₂ := by
      by_contra hge
      have hb1eq : block x₁ = block x₂ := by omega
      exact ltZ_no_same_block_3ap (by omega : x₁ + x₃ = 2 * x₂) h12 h23 hb1eq hbm23
    by_cases hx1_nn : 0 ≤ x₁
    · -- x₁ ≥ 0 with block x₁ < 2 * m₂, so block x₁ ≤ 2 * m₂ - 2
      have hbm1 : block x₁ = 2 * posLevel x₁.toNat := by simp [block, hx1_nn]
      have hx1_le : x₁ ≤ (16 : ℤ) ^ (2 * m₂ - 2) := (abs_le_of_block_le (by omega : block x₁ ≤ 2 * m₂ - 2)).2
      have hpow1 : (16 : ℤ) ^ (2 * m₂) = 256 * (16 : ℤ) ^ (2 * m₂ - 2) := by
        have : 2 * m₂ = (2 * m₂ - 2) + 2 := by omega
        rw [this, pow_add]; norm_num; ring
      have hpow2 : (16 : ℤ) ^ (2 * m₂ - 1) = 16 * (16 : ℤ) ^ (2 * m₂ - 2) := by
        have : 2 * m₂ - 1 = (2 * m₂ - 2) + 1 := by omega
        rw [this, pow_add]; norm_num; ring
      have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₂ - 2) := one_le_pow₀ (by norm_num)
      have hx0_lt : x₀ < -(16 : ℤ) ^ (2 * (m₂ - 1) + 1) := by
        have heq : 2 * (m₂ - 1) + 1 = 2 * m₂ - 1 := by omega
        rw [heq]; omega
      have hb0_ge : 2 * m₂ + 1 ≤ block x₀ := by
        have := block_ge_of_neg_lt hx0_lt
        have : m₂ - 1 + 1 = m₂ := by omega
        omega
      omega
    · -- x₁ < 0, so x₀ < x₁ < 0, hence block x₀ = block x₁ ≤ 2 * m₂ - 1
      push Not at hx1_nn
      have hx0_ge : -(16 : ℤ) ^ (2 * m₂ - 1) ≤ x₀ :=
        (abs_le_of_block_le (by omega : block x₀ ≤ 2 * m₂ - 1)).1
      have hpow : (16 : ℤ) ^ (2 * m₂) = 16 * (16 : ℤ) ^ (2 * m₂ - 1) := by
        have : 2 * m₂ = (2 * m₂ - 1) + 1 := by omega
        rw [this, pow_add]; norm_num; ring
      have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₂ - 1) := one_le_pow₀ (by norm_num)
      -- d = x₁ - x₀ < 16^(2m₂ - 1), so x₄ = x₁ + 3d < 3 * 16^(2m₂ - 1) < 16^(2m₂)
      omega
  · rcases eq_or_lt_of_le hm34 with h34eq | h34lt
    · -- Subcase 1B: m₂ < m₃ = m₄
      have hbm34 : block x₃ = block x₄ := by omega
      have hm3_ge1 : 1 ≤ m₃ := by omega
      have hx3_ge : (16 : ℤ) ^ (2 * m₃ - 2) ≤ x₃ := by
        rcases pos_block_bounds hx3_nonneg hbm3 with ⟨h0, _⟩ | ⟨_, hge, _⟩
        · omega
        · exact hge
      by_cases hm2_eq : m₂ = m₃ - 1
      · by_cases hm3_eq1 : m₃ = 1
        · -- m₂ = 0, so block x₂ = 0, forcing x₁ = x₂ = 0
          have hx10 : x₁ = 0 := block_eq_zero_iff.mp (by omega)
          have hx20 : x₂ = 0 := block_eq_zero_iff.mp (by omega)
          omega
        · -- m₃ ≥ 2 and m₂ = m₃ - 1 ≥ 1
          by_cases hb1_eq : block x₁ = block x₂
          · -- x₁, x₂ in P_{m₃ - 1} and x₃, x₄ in P_{m₃}: parity-shift contradiction!
            have e1 : x₁ + d = x₂ := by dsimp only [x₁, x₂]; ring
            have e2 : x₁ + 2 * d = x₃ := by dsimp only [x₁, x₃]; ring
            have e3 : x₁ + 3 * d = x₄ := by dsimp only [x₁, x₄]; ring
            exact ltZ_no_adjacent_level_4ap (x := x₁) (d := d) (by omega)
              (e1.symm ▸ h12) (e2.symm ▸ e3.symm ▸ h34)
              (e1.symm ▸ hb1_eq) (e2.symm ▸ e3.symm ▸ hbm34)
              (by rw [e2, hbm3, hb1_eq, hbm2]; omega)
          · -- block x₁ ≤ 2 * m₃ - 3
            have hx1_le : x₁ ≤ (16 : ℤ) ^ (2 * m₃ - 3) :=
              (abs_le_of_block_le (by omega : block x₁ ≤ 2 * m₃ - 3)).2
            have hpow : (16 : ℤ) ^ (2 * m₃ - 2) = 16 * (16 : ℤ) ^ (2 * m₃ - 3) := by
              have : 2 * m₃ - 2 = (2 * m₃ - 3) + 1 := by omega
              rw [this, pow_add]; norm_num; ring
            have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₃ - 3) := one_le_pow₀ (by norm_num)
            have hx0_lt : x₀ < -(16 : ℤ) ^ (2 * (m₃ - 2) + 1) := by
              have heq : 2 * (m₃ - 2) + 1 = 2 * m₃ - 3 := by omega
              rw [heq]; omega
            have hb0_ge : 2 * (m₃ - 1) + 1 ≤ block x₀ := by
              have := block_ge_of_neg_lt hx0_lt
              have : m₃ - 2 + 1 = m₃ - 1 := by omega
              omega
            omega
      · -- m₂ ≤ m₃ - 2, so m₃ ≥ 2 and block x₂ ≤ 2 * m₃ - 4
        have hx2_le : x₂ ≤ (16 : ℤ) ^ (2 * m₃ - 4) :=
          (abs_le_of_block_le (by omega : block x₂ ≤ 2 * m₃ - 4)).2
        have hpow1 : (16 : ℤ) ^ (2 * m₃ - 2) = 256 * (16 : ℤ) ^ (2 * m₃ - 4) := by
          have : 2 * m₃ - 2 = (2 * m₃ - 4) + 2 := by omega
          rw [this, pow_add]; norm_num; ring
        have hpow2 : (16 : ℤ) ^ (2 * m₃ - 3) = 16 * (16 : ℤ) ^ (2 * m₃ - 4) := by
          have : 2 * m₃ - 3 = (2 * m₃ - 4) + 1 := by omega
          rw [this, pow_add]; norm_num; ring
        have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₃ - 4) := one_le_pow₀ (by norm_num)
        have hx1_lt : x₁ < -(16 : ℤ) ^ (2 * (m₃ - 2) + 1) := by
          have heq : 2 * (m₃ - 2) + 1 = 2 * m₃ - 3 := by omega
          rw [heq]; omega
        have hb1_ge : 2 * (m₃ - 1) + 1 ≤ block x₁ := by
          have := block_ge_of_neg_lt hx1_lt
          have : m₃ - 2 + 1 = m₃ - 1 := by omega
          omega
        omega
    · -- Subcase 1C: m₂ < m₃ < m₄
      have hm3_ge1 : 1 ≤ m₃ := by omega
      have hx4_ge : (16 : ℤ) ^ (2 * m₃) ≤ x₄ := by
        rcases pos_block_bounds hx4_nonneg hbm4 with ⟨h0, _⟩ | ⟨_, hge, _⟩
        · omega
        · exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hge
      have hx2_le : x₂ ≤ (16 : ℤ) ^ (2 * m₃ - 2) :=
        (abs_le_of_block_le (by omega : block x₂ ≤ 2 * m₃ - 2)).2
      have hpow1 : (16 : ℤ) ^ (2 * m₃) = 256 * (16 : ℤ) ^ (2 * m₃ - 2) := by
        have : 2 * m₃ = (2 * m₃ - 2) + 2 := by omega
        rw [this, pow_add]; norm_num; ring
      have hpow2 : (16 : ℤ) ^ (2 * m₃ - 1) = 16 * (16 : ℤ) ^ (2 * m₃ - 2) := by
        have : 2 * m₃ - 1 = (2 * m₃ - 2) + 1 := by omega
        rw [this, pow_add]; norm_num; ring
      have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₃ - 2) := one_le_pow₀ (by norm_num)
      have hx1_lt : x₁ < -(16 : ℤ) ^ (2 * (m₃ - 1) + 1) := by
        have heq : 2 * (m₃ - 1) + 1 = 2 * m₃ - 1 := by omega
        rw [heq]; omega
      have hb1_ge : 2 * m₃ + 1 ≤ block x₁ := by
        have := block_ge_of_neg_lt hx1_lt
        have : m₃ - 1 + 1 = m₃ := by omega
        omega
      omega

private lemma no_dec_5ap {x δ : ℤ} (hδ : 0 < δ)
    (h01 : ltZ x (x - δ))
    (h12 : ltZ (x - δ) (x - 2 * δ))
    (h23 : ltZ (x - 2 * δ) (x - 3 * δ))
    (h34 : ltZ (x - 3 * δ) (x - 4 * δ)) : False := by
  let x₀ := x
  let x₁ := x - δ
  let x₂ := x - 2 * δ
  let x₃ := x - 3 * δ
  let x₄ := x - 4 * δ
  have hb01 : block x₀ ≤ block x₁ := block_le_of_ltZ h01
  have hb12 : block x₁ ≤ block x₂ := block_le_of_ltZ h12
  have hb23 : block x₂ ≤ block x₃ := block_le_of_ltZ h23
  have hb34 : block x₃ ≤ block x₄ := block_le_of_ltZ h34
  -- All nonnegative terms must lie in the same block, so x₂ < 0.
  have hx2_neg : x₂ < 0 := by
    by_contra hnn
    push Not at hnn
    have h02 : block x₀ = block x₁ ∧ block x₁ = block x₂ := by
      have h10 : block x₁ ≤ block x₀ := block_pos_mono (by omega) (by omega)
      have h21 : block x₂ ≤ block x₁ := block_pos_mono hnn (by omega)
      omega
    exact ltZ_no_same_block_3ap (by omega : x₀ + x₂ = 2 * x₁) h01 h12 h02.1 h02.2
  have hx3_neg : x₃ < 0 := by omega
  have hx4_neg : x₄ < 0 := by omega
  let m₂ := negLevel (-x₂).toNat
  let m₃ := negLevel (-x₃).toNat
  let m₄ := negLevel (-x₄).toNat
  have hbm2 : block x₂ = 2 * m₂ + 1 := by
    have h : ¬ (0 ≤ x₂) := by omega
    simp [block, h, m₂]
  have hbm3 : block x₃ = 2 * m₃ + 1 := by
    have h : ¬ (0 ≤ x₃) := by omega
    simp [block, h, m₃]
  have hbm4 : block x₄ = 2 * m₄ + 1 := by
    have h : ¬ (0 ≤ x₄) := by omega
    simp [block, h, m₄]
  have hm23 : m₂ ≤ m₃ := by omega
  have hm34 : m₃ ≤ m₄ := by omega
  have hm24 : m₂ < m₄ := by
    by_contra hge
    have heq1 : block x₂ = block x₃ := by omega
    have heq2 : block x₃ = block x₄ := by omega
    exact ltZ_no_same_block_3ap (by omega : x₂ + x₄ = 2 * x₃) h23 h34 heq1 heq2
  rcases eq_or_lt_of_le hm23 with h23eq | h23lt
  · -- Subcase 2A: m₂ = m₃ < m₄
    have hbm23 : block x₂ = block x₃ := by omega
    have hx4_lt : x₄ < -(16 : ℤ) ^ (2 * m₂ + 1) := by
      rcases neg_block_bounds hx4_neg hbm4 with ⟨h0, _, _⟩ | ⟨_, _, hlt⟩
      · omega
      · have hpow : (16 : ℤ) ^ (2 * m₂ + 1) ≤ (16 : ℤ) ^ (2 * m₄ - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        omega
    have hb1_lt : block x₁ < 2 * m₂ + 1 := by
      by_contra hge
      have hb1eq : block x₁ = block x₂ := by omega
      exact ltZ_no_same_block_3ap (by omega : x₁ + x₃ = 2 * x₂) h12 h23 hb1eq hbm23
    by_cases hx1_neg : x₁ < 0
    · -- x₁ < 0 with block x₁ ≤ 2 * m₂ - 1 (so m₂ ≥ 1)
      have hbm1 : block x₁ = 2 * negLevel (-x₁).toNat + 1 := by
        have h : ¬ (0 ≤ x₁) := by omega
        simp [block, h]
      have hm2_ge1 : 1 ≤ m₂ := by omega
      have hx1_ge : -(16 : ℤ) ^ (2 * m₂ - 1) ≤ x₁ :=
        (abs_le_of_block_le (by omega : block x₁ ≤ 2 * m₂ - 1)).1
      have hpow1 : (16 : ℤ) ^ (2 * m₂ + 1) = 256 * (16 : ℤ) ^ (2 * m₂ - 1) := by
        have : 2 * m₂ + 1 = (2 * m₂ - 1) + 2 := by omega
        rw [this, pow_add]; norm_num; ring
      have hpow2 : (16 : ℤ) ^ (2 * m₂) = 16 * (16 : ℤ) ^ (2 * m₂ - 1) := by
        have : 2 * m₂ = (2 * m₂ - 1) + 1 := by omega
        rw [this, pow_add]; norm_num; ring
      have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₂ - 1) := one_le_pow₀ (by norm_num)
      have hx0_ge : (16 : ℤ) ^ (2 * m₂) ≤ x₀ := by omega
      have hb0_ge : 2 * (m₂ + 1) ≤ block x₀ := block_ge_of_pos_ge hx0_ge
      omega
    · -- x₁ ≥ 0, so 0 ≤ x₁ < x₀ and block x₀ ≤ block x₁ ≤ 2 * m₂
      push Not at hx1_neg
      have hx0_le : x₀ ≤ (16 : ℤ) ^ (2 * m₂) :=
        (abs_le_of_block_le (by omega : block x₀ ≤ 2 * m₂)).2
      have hpow : (16 : ℤ) ^ (2 * m₂ + 1) = 16 * (16 : ℤ) ^ (2 * m₂) := by
        rw [pow_succ]; ring
      have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₂) := one_le_pow₀ (by norm_num)
      -- δ = x₀ - x₁ ≤ 16^(2m₂), so x₄ = x₁ - 3δ ≥ -3 * 16^(2m₂) > -16^(2m₂+1)
      omega
  · rcases eq_or_lt_of_le hm34 with h34eq | h34lt
    · -- Subcase 2B: m₂ < m₃ = m₄
      have hbm34 : block x₃ = block x₄ := by omega
      have hm3_ge1 : 1 ≤ m₃ := by omega
      have hx3_lt : x₃ < -(16 : ℤ) ^ (2 * m₃ - 1) := by
        rcases neg_block_bounds hx3_neg hbm3 with ⟨h0, _, _⟩ | ⟨_, _, hlt⟩
        · omega
        · exact hlt
      by_cases hm2_eq : m₂ = m₃ - 1
      · by_cases hb1_eq : block x₁ = block x₂
        · -- x₁, x₂ in N_{m₃ - 1} and x₃, x₄ in N_{m₃}: parity-shift contradiction!
          have e1 : x₁ + -δ = x₂ := by dsimp only [x₁, x₂]; ring
          have e2 : x₁ + 2 * -δ = x₃ := by dsimp only [x₁, x₃]; ring
          have e3 : x₁ + 3 * -δ = x₄ := by dsimp only [x₁, x₄]; ring
          exact ltZ_no_adjacent_level_4ap (x := x₁) (d := -δ) (by omega)
            (e1.symm ▸ h12) (e2.symm ▸ e3.symm ▸ h34)
            (e1.symm ▸ hb1_eq) (e2.symm ▸ e3.symm ▸ hbm34)
            (by rw [e2, hbm3, hb1_eq, hbm2]; omega)
        · -- block x₁ ≤ 2 * m₃ - 2
          have hx1_ge : -(16 : ℤ) ^ (2 * m₃ - 2) ≤ x₁ :=
            (abs_le_of_block_le (by omega : block x₁ ≤ 2 * m₃ - 2)).1
          have hpow : (16 : ℤ) ^ (2 * m₃ - 1) = 16 * (16 : ℤ) ^ (2 * m₃ - 2) := by
            have : 2 * m₃ - 1 = (2 * m₃ - 2) + 1 := by omega
            rw [this, pow_add]; norm_num; ring
          have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₃ - 2) := one_le_pow₀ (by norm_num)
          have hx0_ge : (16 : ℤ) ^ (2 * (m₃ - 1)) ≤ x₀ := by
            have heq : 2 * (m₃ - 1) = 2 * m₃ - 2 := by omega
            rw [heq]; omega
          have hb0_ge : 2 * m₃ ≤ block x₀ := by
            have := block_ge_of_pos_ge hx0_ge
            have : m₃ - 1 + 1 = m₃ := by omega
            omega
          omega
      · -- m₂ ≤ m₃ - 2, so m₃ ≥ 2 and block x₂ ≤ 2 * m₃ - 3
        have hx2_ge : -(16 : ℤ) ^ (2 * m₃ - 3) ≤ x₂ :=
          (abs_le_of_block_le (by omega : block x₂ ≤ 2 * m₃ - 3)).1
        have hpow1 : (16 : ℤ) ^ (2 * m₃ - 1) = 256 * (16 : ℤ) ^ (2 * m₃ - 3) := by
          have : 2 * m₃ - 1 = (2 * m₃ - 3) + 2 := by omega
          rw [this, pow_add]; norm_num; ring
        have hpow2 : (16 : ℤ) ^ (2 * m₃ - 2) = 16 * (16 : ℤ) ^ (2 * m₃ - 3) := by
          have : 2 * m₃ - 2 = (2 * m₃ - 3) + 1 := by omega
          rw [this, pow_add]; norm_num; ring
        have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₃ - 3) := one_le_pow₀ (by norm_num)
        have hx1_ge : (16 : ℤ) ^ (2 * (m₃ - 1)) ≤ x₁ := by
          have heq : 2 * (m₃ - 1) = 2 * m₃ - 2 := by omega
          rw [heq]; omega
        have hb1_ge : 2 * m₃ ≤ block x₁ := by
          have := block_ge_of_pos_ge hx1_ge
          have : m₃ - 1 + 1 = m₃ := by omega
          omega
        omega
    · -- Subcase 2C: m₂ < m₃ < m₄
      have hm3_ge1 : 1 ≤ m₃ := by omega
      have hx4_lt : x₄ < -(16 : ℤ) ^ (2 * m₃ + 1) := by
        rcases neg_block_bounds hx4_neg hbm4 with ⟨h0, _, _⟩ | ⟨_, _, hlt⟩
        · omega
        · have hpow : (16 : ℤ) ^ (2 * m₃ + 1) ≤ (16 : ℤ) ^ (2 * m₄ - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          omega
      have hx2_ge : -(16 : ℤ) ^ (2 * m₃ - 1) ≤ x₂ :=
        (abs_le_of_block_le (by omega : block x₂ ≤ 2 * m₃ - 1)).1
      have hpow1 : (16 : ℤ) ^ (2 * m₃ + 1) = 256 * (16 : ℤ) ^ (2 * m₃ - 1) := by
        have : 2 * m₃ + 1 = (2 * m₃ - 1) + 2 := by omega
        rw [this, pow_add]; norm_num; ring
      have hpow2 : (16 : ℤ) ^ (2 * m₃) = 16 * (16 : ℤ) ^ (2 * m₃ - 1) := by
        have : 2 * m₃ = (2 * m₃ - 1) + 1 := by omega
        rw [this, pow_add]; norm_num; ring
      have hbase_pos : (1 : ℤ) ≤ (16 : ℤ) ^ (2 * m₃ - 1) := one_le_pow₀ (by norm_num)
      have hx1_ge : (16 : ℤ) ^ (2 * m₃) ≤ x₁ := by omega
      have hb1_ge : 2 * (m₃ + 1) ≤ block x₁ := block_ge_of_pos_ge hx1_ge
      omega

private noncomputable def adenwallaPerm : ℕ ≃ ℤ :=
  (Equiv.ofBijective rank ⟨rank_inj, rank_surj⟩).symm

private lemma adenwallaPerm_ltZ {i j : ℕ} (hij : i < j) :
    ltZ (adenwallaPerm i) (adenwallaPerm j) := by
  rw [← rank_lt_iff]
  have hi : rank (adenwallaPerm i) = i := (Equiv.ofBijective rank ⟨rank_inj, rank_surj⟩).apply_symm_apply i
  have hj : rank (adenwallaPerm j) = j := (Equiv.ofBijective rank ⟨rank_inj, rank_surj⟩).apply_symm_apply j
  omega

private lemma no_monotone_ap_ge_five {k : ℕ} (hk : 5 ≤ k) :
    ¬ HasMonotoneAP adenwallaPerm k := by
  rintro ⟨l, ⟨a, d, hap⟩, hpair⟩
  have hlen : l.length = k := by
    have hml : (l.map adenwallaPerm).length = k := by
      rcases hap with h | h <;> simp [h]
    simpa using hml
  have hlt : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j →
      ltZ (adenwallaPerm (l[i])) (adenwallaPerm (l[j])) := by
    intro i j hi hj hij
    exact adenwallaPerm_ltZ (List.pairwise_iff_getElem.mp hpair i j hi hj hij)
  have h0 : 0 < l.length := by omega
  have h1 : 1 < l.length := by omega
  have h2 : 2 < l.length := by omega
  have h3 : 3 < l.length := by omega
  have h4 : 4 < l.length := by omega
  have h01 := hlt h0 h1 (by omega)
  have h12 := hlt h1 h2 (by omega)
  have h23 := hlt h2 h3 (by omega)
  have h34 := hlt h3 h4 (by omega)
  have hget : ∀ (i : ℕ) (hi : i < l.length),
      (l.map adenwallaPerm)[i]'(by simpa using hi) = adenwallaPerm l[i] := fun i hi ↦ by
    simp
  rcases hap with hinc | hdec
  · have hval : ∀ (i : ℕ) (hi : i < l.length), adenwallaPerm l[i] = a + (i : ℤ) * d := by
      intro i hi
      rw [← hget i hi]
      have hi' : i < ((List.range k).map (fun n ↦ a + n • d)).length := by simp; omega
      have heq : (l.map adenwallaPerm)[i]'(by simpa using hi) =
          ((List.range k).map (fun n ↦ a + n • d))[i]'hi' := by
        congr 1
      rw [heq]
      simp
    simp only [hval 0 h0, hval 1 h1, hval 2 h2, hval 3 h3, hval 4 h4,
      Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at h01 h12 h23 h34
    rcases lt_trichotomy d 0 with hdlt | rfl | hdgt
    · exact no_dec_5ap (x := a) (δ := -d) (by omega)
        (by simpa [sub_neg_eq_add] using h01)
        (by simpa [show a - 2 * -d = a + 2 * d by ring, sub_neg_eq_add] using h12)
        (by simpa [show a - 2 * -d = a + 2 * d by ring, show a - 3 * -d = a + 3 * d by ring] using h23)
        (by simpa [show a - 3 * -d = a + 3 * d by ring, show a - 4 * -d = a + 4 * d by ring] using h34)
    · simp at h01; exact ltZ_irrefl a h01
    · exact no_inc_5ap hdgt h01 h12 h23 h34
  · have hval : ∀ (i : ℕ) (hi : i < l.length),
        adenwallaPerm l[i] = a + ((k - 1 - i : ℕ) : ℤ) * d := by
      intro i hi
      rw [← hget i hi]
      have hi' : i < ((List.range k).reverse.map (fun n ↦ a + n • d)).length := by simp; omega
      have heq : (l.map adenwallaPerm)[i]'(by simpa using hi) =
          ((List.range k).reverse.map (fun n ↦ a + n • d))[i]'hi' := by
        congr 1
      rw [heq, List.getElem_map, List.getElem_reverse]
      simp
    let a' : ℤ := a + ((k - 1 : ℕ) : ℤ) * d
    have hrew : ∀ (i : ℕ) (hi : i < l.length), i ≤ 4 →
        adenwallaPerm l[i] = a' + (i : ℤ) * (-d) := by
      intro i hi hi4
      rw [hval i hi]
      have hcast : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast]
      dsimp only [a']
      ring
    simp only [hrew 0 h0 (by omega), hrew 1 h1 (by omega), hrew 2 h2 (by omega),
        hrew 3 h3 (by omega), hrew 4 h4 (by omega),
        Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at h01 h12 h23 h34
    rcases lt_trichotomy (-d) 0 with hdlt | hd0 | hdgt
    · exact no_dec_5ap (x := a') (δ := d) (by omega)
        (by simpa [sub_eq_add_neg] using h01)
        (by simpa [show a' - 2 * d = a' + 2 * -d by ring, sub_eq_add_neg] using h12)
        (by simpa [show a' - 2 * d = a' + 2 * -d by ring, show a' - 3 * d = a' + 3 * -d by ring] using h23)
        (by simpa [show a' - 3 * d = a' + 3 * -d by ring, show a' - 4 * d = a' + 4 * -d by ring] using h34)
    · have hd0' : d = 0 := by omega
      subst hd0'; simp at h01; exact ltZ_irrefl a' h01
    · exact no_inc_5ap hdgt h01 h12 h23 h34

/--
Adenwalla [Ad22] proved that k ≤ 4.
-/
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  apply csSup_le
  · refine ⟨0, fun f ↦ ⟨[], ⟨0, 0, Or.inl rfl⟩, List.Pairwise.nil⟩⟩
  · intro k hk
    by_contra hgt
    push Not at hgt
    exact no_monotone_ap_ge_five hgt (hk adenwallaPerm)

end Erdos195

#print axioms Erdos195.erdos_195.variants.leq_4_bound
