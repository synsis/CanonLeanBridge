import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Ramsey Number Lower Bound $102 \le R(6,6)$ via the Paley Graph on $\mathbb{F}_{101}$

This file proves `RamseyNumbers.ramsey_number_six_six_lower_bound` from
`FormalConjectures/Wikipedia/RamseyNumbers.lean`:
there exists a simple graph `G : SimpleGraph (Fin 101)` such that
`G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6`.

We construct `G` as the Paley graph on `ZMod 101` (definitionally `Fin 101`).
Since `101 ≡ 1 [MOD 4]` is prime and `2` is a quadratic non-residue mod `101`,
multiplication by `2` gives a graph isomorphism `G ≃g Gᶜ`.
By affine edge-transitivity (`x ↦ a * (x - u)` for `a` a nonzero square),
any `6`-clique maps to one containing `0` and `1`, hence yields a `4`-clique
inside the `24`-vertex common neighborhood of `0` and `1`, which is refuted
by finite kernel verification (`decide`, zero `native_decide`).
-/

namespace RamseyNumbers

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Bitmask of nonzero quadratic residues modulo `101`. -/
private def qrMask101 : ℕ := 1550432784880709368503235994226

/-- Fast decidable indicator for nonzero quadratic residues in `ZMod 101`. -/
private def isQR101 (x : ZMod 101) : Bool :=
  qrMask101.testBit x.val

private lemma isQR101_zero : isQR101 0 = false := by decide

private lemma isQR101_one : isQR101 1 = true := by decide

private lemma isQR101_neg (x : ZMod 101) : isQR101 (-x) = isQR101 x := by
  decide +revert

private lemma isQR101_two_mul {x : ZMod 101} (hx : x ≠ 0) :
    isQR101 (2 * x) = !isQR101 x := by
  revert x hx
  decide

private lemma isQR101_iff_pow50 (x : ZMod 101) :
    isQR101 x = true ↔ x ≠ 0 ∧ x ^ 50 = 1 := by
  revert x
  decide

private lemma isQR101_mul_of_isQR101 {a x : ZMod 101} (ha : isQR101 a = true) :
    isQR101 (a * x) = isQR101 x := by
  rcases (isQR101_iff_pow50 a).mp ha with ⟨ha0, ha50⟩
  rw [Bool.eq_iff_iff]
  simp [isQR101_iff_pow50, mul_pow, ha50, ha0]

private lemma isQR101_inv {a : ZMod 101} (ha : isQR101 a = true) :
    isQR101 a⁻¹ = true := by
  have ha0 : a ≠ 0 := ((isQR101_iff_pow50 a).mp ha).1
  have h1 : isQR101 (a * a⁻¹) = isQR101 a⁻¹ := isQR101_mul_of_isQR101 ha
  rw [mul_inv_cancel₀ ha0, isQR101_one] at h1
  exact h1.symm

/-- The Paley graph on `ZMod 101` (which is definitionally `Fin 101`). -/
private def paley101 : SimpleGraph (ZMod 101) where
  Adj u v := isQR101 (u - v) = true
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by ring
    rw [this, isQR101_neg]
    exact h⟩
  loopless := ⟨fun u h => by
    rw [sub_self, isQR101_zero] at h
    exact Bool.false_ne_true h⟩

/-- Self-complementarity of `paley101` via multiplication by the non-residue `2`. -/
private def paley101ComplIso : paley101 ≃g paley101ᶜ where
  toEquiv := Equiv.mulLeft₀ (2 : ZMod 101) (by decide)
  map_rel_iff' {u v} := by
    change (2 * u ≠ 2 * v ∧ ¬ isQR101 (2 * u - 2 * v) = true) ↔ isQR101 (u - v) = true
    by_cases huv : u = v
    · simp [huv, isQR101_zero]
    · have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
      have h2ne : (2 : ZMod 101) * u ≠ 2 * v := by
        intro h
        exact huv (mul_left_cancel₀ (by decide : (2 : ZMod 101) ≠ 0) h)
      have hfact : (2 : ZMod 101) * u - 2 * v = 2 * (u - v) := by ring
      rw [hfact, isQR101_two_mul hsub]
      cases hq : isQR101 (u - v) <;> simp [h2ne]

/-- The 24 common neighbors of `0` and `1` in `paley101` (stored by `Fin.val`). -/
private def S24 : List ℕ :=
  [5, 6, 14, 17, 20, 21, 22, 23, 24, 25, 31, 37,
   65, 71, 77, 78, 79, 80, 81, 82, 85, 88, 96, 97]

private lemma mem_S24_of_common_neighbor (x : ZMod 101)
    (h0 : isQR101 x = true) (h1 : isQR101 (x - 1) = true) :
    x.val ∈ S24 := by
  revert x h0 h1
  decide

private def isQRMod (a b : ℕ) : Bool :=
  qrMask101.testBit ((b + 101 - a) % 101)

private lemma isQRMod_eq_isQR101 (a b : ZMod 101) :
    isQRMod a.val b.val = isQR101 (b - a) := by
  unfold isQRMod isQR101
  congr 1
  have ha : a.val < 101 := a.val_lt
  have hval : (b - a).val = (b.val + 101 - a.val) % 101 := by
    have h1 : ((b.val + 101 - a.val : ℕ) : ZMod 101) = b - a := by
      have hle : a.val ≤ b.val + 101 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_self, add_zero]
    rw [← h1, ZMod.val_natCast]
  exact hval.symm

/-- Pure kernel check that the 24-vertex common neighborhood of `{0, 1}` contains no 4-clique. -/
private def checkNo4CliqueS24 : Bool :=
  S24.all fun a =>
    S24.all fun b =>
      if a < b && isQRMod a b then
        S24.all fun c =>
          if b < c && isQRMod a c && isQRMod b c then
            S24.all fun d =>
              if c < d then
                !(isQRMod a d && isQRMod b d && isQRMod c d)
              else true
          else true
      else true

private lemma checkNo4CliqueS24_eq_true : checkNo4CliqueS24 = true := by decide

private lemma no4Clique_S24 {a b c d : ZMod 101}
    (ha : a.val ∈ S24) (hb : b.val ∈ S24) (hc : c.val ∈ S24) (hd : d.val ∈ S24)
    (hab_lt : a.val < b.val) (hbc_lt : b.val < c.val) (hcd_lt : c.val < d.val)
    (hab : paley101.Adj a b) (hac : paley101.Adj a c) (had : paley101.Adj a d)
    (hbc : paley101.Adj b c) (hbd : paley101.Adj b d) (hcd : paley101.Adj c d) :
    False := by
  have hcheck := checkNo4CliqueS24_eq_true
  unfold checkNo4CliqueS24 at hcheck
  have h1 := List.all_eq_true.mp hcheck a.val ha
  have h2 := List.all_eq_true.mp h1 b.val hb
  have hab' : isQRMod a.val b.val = true := by rw [isQRMod_eq_isQR101]; exact hab.symm
  have hac' : isQRMod a.val c.val = true := by rw [isQRMod_eq_isQR101]; exact hac.symm
  have had' : isQRMod a.val d.val = true := by rw [isQRMod_eq_isQR101]; exact had.symm
  have hbc' : isQRMod b.val c.val = true := by rw [isQRMod_eq_isQR101]; exact hbc.symm
  have hbd' : isQRMod b.val d.val = true := by rw [isQRMod_eq_isQR101]; exact hbd.symm
  have hcd' : isQRMod c.val d.val = true := by rw [isQRMod_eq_isQR101]; exact hcd.symm
  simp only [hab_lt, hab', Bool.and_self, decide_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c.val hc
  simp only [hbc_lt, hac', hbc', Bool.and_self, decide_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 d.val hd
  simp only [hcd_lt, had', hbd', hcd', Bool.and_self, Bool.not_true, ↓reduceIte] at h4
  exact Bool.false_ne_true h4

private lemma paley101_cliqueFree_six : paley101.CliqueFree 6 := by
  intro s hs
  rcases hs with ⟨hclique, hcard⟩
  have hpos1 : 0 < s.card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos1
  have hpos2 : 0 < (s.erase u).card := by
    rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨v, hv_er⟩ := Finset.card_pos.mp hpos2
  have hv : v ∈ s := Finset.mem_of_mem_erase hv_er
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv_er
  have huv_adj : paley101.Adj v u := hclique hv hu hvu
  set a : ZMod 101 := (v - u)⁻¹
  have ha_qr : isQR101 a = true := isQR101_inv huv_adj
  have ha_ne : a ≠ 0 := ((isQR101_iff_pow50 a).mp ha_qr).1
  let φ : ZMod 101 → ZMod 101 := fun x => a * (x - u)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    dsimp [φ] at hxy
    exact sub_left_inj.mp (mul_left_cancel₀ ha_ne hxy)
  have hφ_adj : ∀ x y, paley101.Adj x y → paley101.Adj (φ x) (φ y) := by
    intro x y hxy
    change isQR101 (a * (x - u) - a * (y - u)) = true
    have : a * (x - u) - a * (y - u) = a * (x - y) := by ring
    rw [this, isQR101_mul_of_isQR101 ha_qr]
    exact hxy
  have hφu : φ u = 0 := by simp [φ]
  have hφv : φ v = 1 := by
    dsimp [φ, a]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hvu)
  let t : Finset (ZMod 101) := ((s.erase u).erase v).image φ
  have ht_card : t.card = 4 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_erase_of_mem hv_er,
      Finset.card_erase_of_mem hu, hcard]
  have ht_S24 : ∀ x ∈ t, x.val ∈ S24 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw
    have hw_er : w ∈ s.erase u := Finset.mem_of_mem_erase hw
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw_er
    have hws : w ∈ s := Finset.mem_of_mem_erase hw_er
    have h0 : paley101.Adj (φ w) 0 := by
      rw [← hφu]; exact hφ_adj w u (hclique hws hu hwu)
    have h1 : paley101.Adj (φ w) 1 := by
      rw [← hφv]; exact hφ_adj w v (hclique hws hv hwv)
    change isQR101 (φ w - 0) = true at h0
    rw [sub_zero] at h0
    exact mem_S24_of_common_neighbor (φ w) h0 h1
  have ht_clique : paley101.IsClique (t : Set (ZMod 101)) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨w₂, hw₂, rfl⟩
    have hw₁s : w₁ ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₁)
    have hw₂s : w₂ ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₂)
    have hw12 : w₁ ≠ w₂ := fun h => hxy (congrArg φ h)
    exact hφ_adj w₁ w₂ (hclique hw₁s hw₂s hw12)
  let tFin : Finset (Fin 101) := t
  let l := tFin.sort (· ≤ ·)
  have hl_len : l.length = 4 := by rw [Finset.length_sort]; exact ht_card
  have hl_sorted : l.Pairwise (· < ·) := by
    have hle := tFin.pairwise_sort (· ≤ ·)
    have hne : l.Pairwise (· ≠ ·) := tFin.sort_nodup (· ≤ ·)
    exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  rcases l_eq : l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    simp [l_eq] at hl_len
  rw [l_eq] at hl_sorted
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hl_sorted
  rcases hl_sorted with ⟨⟨hab_lt, hac_lt, had_lt⟩, ⟨hbc_lt, hbd_lt⟩, hcd_lt, _⟩
  have hmem : ∀ z : Fin 101, z ∈ [a, b, c, d] → (z : ZMod 101) ∈ t := by
    intro z hz
    rw [← l_eq] at hz
    exact (Finset.mem_sort (· ≤ ·)).mp hz
  have ha_t : (a : ZMod 101) ∈ t := hmem a (by simp)
  have hb_t : (b : ZMod 101) ∈ t := hmem b (by simp)
  have hc_t : (c : ZMod 101) ∈ t := hmem c (by simp)
  have hd_t : (d : ZMod 101) ∈ t := hmem d (by simp)
  exact no4Clique_S24 (ht_S24 a ha_t) (ht_S24 b hb_t) (ht_S24 c hc_t) (ht_S24 d hd_t)
    hab_lt hbc_lt hcd_lt
    (ht_clique ha_t hb_t hab_lt.ne)
    (ht_clique ha_t hc_t hac_lt.ne)
    (ht_clique ha_t hd_t had_lt.ne)
    (ht_clique hb_t hc_t hbc_lt.ne)
    (ht_clique hb_t hd_t hbd_lt.ne)
    (ht_clique hc_t hd_t hcd_lt.ne)

/--
Lower bound $102 \le R(6,6)$, equivalently: there exists a graph on $101$ vertices with no
$6$-clique and no independent set of size $6$.
-/
theorem ramsey_number_six_six_lower_bound :
    ∃ G : SimpleGraph (Fin 101), G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6 := by
  refine ⟨paley101, paley101_cliqueFree_six, ?_⟩
  exact SimpleGraph.CliqueFree.comap paley101ComplIso.symm.toEmbedding.isContained
    paley101_cliqueFree_six

end RamseyNumbers

#print axioms RamseyNumbers.ramsey_number_six_six_lower_bound
