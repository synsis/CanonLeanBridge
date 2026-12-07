import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Pure-Mathlib Bridge for `FormalConjectures/ErdosProblems/1218.lean`

Proves `Erdos1218.erdos_1218.variants.same_first_target` in ZFC:
$$\aleph_{\beta+1} \not\to (\aleph_{\beta+1}, 4, 4, \ldots)^3$$
for $\beta = \omega_{\omega+1}$ (in fact, for any ordinal $\beta$).

Proof architecture:
- Let $\kappa = \aleph_\beta$, $\alpha = \omega_\beta = \kappa.\text{ord}$, and
  $\theta = \aleph_{\beta+1} = \text{Order.succ } \kappa \le 2^\kappa = \#(\alpha.\text{ToType} \to \text{Bool})$.
- Take $A = (\omega_{\beta+1}).\text{ToType}$ (so $\#A = \theta$ and $A$ carries its canonical
  well-order $\prec$), together with an injection $e : A \hookrightarrow (\alpha.\text{ToType} \to \text{Bool})$
  inducing a second strict linear order $<_L$ on $A$ via lexicographic order on binary sequences.
- Colour each $3$-element subset $\{x <_L y <_L z\}$ by colour $1$ if $y \prec x \land y \prec z$,
  and colour $0$ otherwise.
- No $4$-set is colour-$1$ homogeneous (for $w <_L x <_L y <_L z$, $\{w,x,y\}$ forces $x \prec y$
  while $\{x,y,z\}$ forces $y \prec x$).
- No $4$-set receives any colour $\ge 2$ (colours $\ge 2$ are never used).
- Any colour-$0$ homogeneous $H \subseteq A$ decomposes as $H = H_1 \cup H_2$ where
  $H_1 = \{y \in H \mid \forall x \in H, x <_L y \to x \prec y\}$ and
  $H_2 = \{y \in H \mid \forall z \in H, y <_L z \to z \prec y\}$.
  On $H_1$, $\prec$ agrees with $<_L$; on $H_2$, $\prec$ agrees with $>_L$.
- If $\#H = \theta$, one of $H_1, H_2$ has cardinality $\theta$, hence order type $\omega_{\beta+1}$
  under $\prec$, yielding a strictly $<_L$-increasing map
  $(\omega_{\beta+1}).\text{ToType} \to (\alpha.\text{ToType} \to \text{Bool})$ (after flipping bits
  for $H_2$).
- By well-founded induction on $\gamma : \alpha.\text{ToType}$ using regularity of $\theta = \kappa^+$,
  every coordinate eventually stabilizes; taking a single upper bound above all $\kappa$
  stabilization points makes the map eventually constant, contradicting strict monotonicity.
-/

-- ============================================================================
-- Verbatim definition from FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean
-- ============================================================================

namespace Combinatorics

open Cardinal

universe u

def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

end Combinatorics

open Cardinal Ordinal Combinatorics

namespace Erdos1218

/-- Targets for a partition relation with $\aleph_0$ colours: colour $0$ has target $\kappa_0$,
and every other colour has target $\kappa$. This is the notation $(\kappa_0,\kappa,\kappa,\ldots)$
with countably many copies of $\kappa$. -/
noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

-- ============================================================================
-- Lexicographic order on `α.ToType → Bool`
-- ============================================================================

private def lexLT {α : Ordinal.{0}} (u v : α.ToType → Bool) : Prop :=
  ∃ i : α.ToType, (∀ j < i, u j = v j) ∧ u i = false ∧ v i = true

private lemma lexLT_irrefl {α : Ordinal.{0}} (u : α.ToType → Bool) : ¬ lexLT u u := by
  rintro ⟨i, _, h1, h2⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

private lemma lexLT_trans {α : Ordinal.{0}} {u v w : α.ToType → Bool}
    (huv : lexLT u v) (hvw : lexLT v w) : lexLT u w := by
  obtain ⟨i, hi_eq, hui, hvi⟩ := huv
  obtain ⟨j, hj_eq, hvj, hwj⟩ := hvw
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => ?_, hui, ?_⟩
    · rw [hi_eq k hk, hj_eq k (lt_trans hk hij)]
    · rw [← hj_eq i hij, hvi]
  · rw [hvi] at hvj
    exact Bool.noConfusion hvj
  · refine ⟨j, fun k hk => ?_, ?_, hwj⟩
    · rw [hi_eq k (lt_trans hk hji), hj_eq k hk]
    · rw [hi_eq j hji, hvj]

private lemma lexLT_trichotomy {α : Ordinal.{0}} (u v : α.ToType → Bool) :
    lexLT u v ∨ u = v ∨ lexLT v u := by
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  have hne : {k : α.ToType | u k ≠ v k}.Nonempty := by
    by_contra hemp
    apply huv
    funext k
    by_contra hdiff
    exact hemp ⟨k, hdiff⟩
  let i := WellFounded.min wellFounded_lt {k : α.ToType | u k ≠ v k} hne
  have hi_mem : u i ≠ v i := WellFounded.min_mem wellFounded_lt _ hne
  have hi_min : ∀ j < i, u j = v j := by
    intro j hj
    by_contra hdiff
    exact WellFounded.not_lt_min wellFounded_lt (s := {k : α.ToType | u k ≠ v k}) hdiff hj
  cases hui : u i <;> cases hvi : v i
  · exact absurd (hui.trans hvi.symm) hi_mem
  · exact Or.inl ⟨i, hi_min, hui, hvi⟩
  · exact Or.inr (Or.inr ⟨i, fun j hj => (hi_min j hj).symm, hvi, hui⟩)
  · exact absurd (hui.trans hvi.symm) hi_mem

private lemma lexLT_flip {α : Ordinal.{0}} {u v : α.ToType → Bool}
    (h : lexLT u v) : lexLT (fun k => !v k) (fun k => !u k) := by
  obtain ⟨i, hi, hui, hvi⟩ := h
  exact ⟨i, fun j hj => congrArg (! ·) (hi j hj).symm, by simp [hvi], by simp [hui]⟩

-- ============================================================================
-- No strictly lex-increasing sequence of length `ω_(β+1)` in `(ω_ β).ToType → Bool`
-- ============================================================================

private lemma bounded_of_lt_aleph_succ (β : Ordinal.{0}) {I : Type 0}
    (hI : #I < ℵ_ (β + 1)) (g : I → (ω_ (β + 1)).ToType) :
    ∃ M : (ω_ (β + 1)).ToType, ∀ i : I, g i ≤ M := by
  have hcof : (ω_ (β + 1)).cof = ℵ_ (β + 1) := Cardinal.cof_omega_add_one β
  let o : I → Ordinal.{0} := fun i => Ordinal.typein (α := (ω_ (β + 1)).ToType) (· < ·) (g i)
  have ho_lt : ∀ i, o i < ω_ (β + 1) := fun i => by
    have h := Ordinal.typein_lt_type (r := ((· < ·) : (ω_ (β + 1)).ToType → _ → Prop)) (g i)
    simpa only [Ordinal.type_toType] using h
  have hsup_lt : ⨆ i, o i < ω_ (β + 1) := by
    have hlt_cof : #I < (ω_ (β + 1)).cof := by rw [hcof]; exact hI
    exact Ordinal.iSup_lt_of_lt_cof hlt_cof ho_lt
  refine ⟨Ordinal.enum (α := (ω_ (β + 1)).ToType) (· < ·) ⟨⨆ i, o i, by simpa using hsup_lt⟩,
    fun i => ?_⟩
  rw [← not_lt, ← Ordinal.typein_lt_typein (· < ·), not_lt]
  erw [Ordinal.typein_enum]
  exact le_ciSup ⟨ω_ (β + 1), by rintro _ ⟨j, rfl⟩; exact le_of_lt (ho_lt j)⟩ i

private lemma no_strictMono_lex_aleph_succ (β : Ordinal.{0})
    (f : (ω_ (β + 1)).ToType → ((ω_ β).ToType → Bool))
    (hf : ∀ x y : (ω_ (β + 1)).ToType, x < y → lexLT (f x) (f y)) : False := by
  have hκ_lt : #((ω_ β).ToType) < ℵ_ (β + 1) := by
    rw [show #((ω_ β).ToType) = ℵ_ β by simp]
    exact Cardinal.aleph_lt_aleph.mpr (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ β)
  -- Well-founded induction on γ : (ω_ β).ToType: each coordinate eventually stabilizes.
  have hstab : ∀ γ : (ω_ β).ToType,
      ∃ (b : Bool) (ξ₀ : (ω_ (β + 1)).ToType), ∀ ξ ≥ ξ₀, f ξ γ = b := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      -- Choose stabilization point and limit value for every δ < γ.
      choose b_prev ξ_prev hprev using fun (δ : {d : (ω_ β).ToType // d < γ}) => ih δ.1 δ.2
      have hcard_prev : #{d : (ω_ β).ToType // d < γ} < ℵ_ (β + 1) :=
        lt_of_le_of_lt (Cardinal.mk_subtype_le _) hκ_lt
      obtain ⟨M, hM⟩ := bounded_of_lt_aleph_succ β hcard_prev ξ_prev
      -- For ξ₁ < ξ₂ both ≥ M, f ξ₁ and f ξ₂ agree on all δ < γ, so f ξ₁ γ ≤ f ξ₂ γ.
      have hmono : ∀ ξ₁ ξ₂ : (ω_ (β + 1)).ToType, M ≤ ξ₁ → ξ₁ < ξ₂ →
          f ξ₁ γ = true → f ξ₂ γ = true := by
        intro ξ₁ ξ₂ hM1 h12 h1true
        by_contra h2not
        have h2false : f ξ₂ γ = false := by
          cases h : f ξ₂ γ
          · rfl
          · exact absurd h h2not
        have hlex12 : lexLT (f ξ₁) (f ξ₂) := hf ξ₁ ξ₂ h12
        have hlex21 : lexLT (f ξ₂) (f ξ₁) := by
          refine ⟨γ, fun δ hδ => ?_, h2false, h1true⟩
          have hle1 : ξ_prev ⟨δ, hδ⟩ ≤ ξ₁ := le_trans (hM ⟨δ, hδ⟩) hM1
          have hle2 : ξ_prev ⟨δ, hδ⟩ ≤ ξ₂ := le_trans hle1 (le_of_lt h12)
          rw [hprev ⟨δ, hδ⟩ ξ₂ hle2, hprev ⟨δ, hδ⟩ ξ₁ hle1]
        exact lexLT_irrefl (f ξ₁) (lexLT_trans hlex12 hlex21)
      by_cases hex : ∃ η ≥ M, f η γ = true
      · obtain ⟨η, hηM, hηtrue⟩ := hex
        refine ⟨true, η, fun ξ hξ => ?_⟩
        rcases eq_or_lt_of_le hξ with rfl | hlt
        · exact hηtrue
        · exact hmono η ξ hηM hlt hηtrue
      · push Not at hex
        refine ⟨false, M, fun ξ hξ => ?_⟩
        cases h : f ξ γ
        · rfl
        · exact absurd h (hex ξ hξ)
  -- Collect a single upper bound above all stabilization points.
  choose b_all ξ_all hall using hstab
  obtain ⟨M, hM⟩ := bounded_of_lt_aleph_succ β hκ_lt ξ_all
  -- ω_(β+1) is a limit ordinal, so M has a strict successor M' > M.
  have hM_lt : Ordinal.typein (α := (ω_ (β + 1)).ToType) (· < ·) M + 1 < ω_ (β + 1) :=
    (Cardinal.isSuccLimit_omega _).succ_lt (by
      have h := Ordinal.typein_lt_type (r := ((· < ·) : (ω_ (β + 1)).ToType → _ → Prop)) M
      simpa only [Ordinal.type_toType] using h)
  let M' : (ω_ (β + 1)).ToType :=
    Ordinal.enum (α := (ω_ (β + 1)).ToType) (· < ·) ⟨_, by simpa using hM_lt⟩
  have hMM' : M < M' := by
    rw [← Ordinal.typein_lt_typein (· < ·)]
    erw [Ordinal.typein_enum]
    exact Order.lt_succ _
  have heq : f M = f M' := by
    funext γ
    rw [hall γ M (hM γ), hall γ M' (le_trans (hM γ) (le_of_lt hMM'))]
  have hlt := hf M M' hMM'
  rw [heq] at hlt
  exact lexLT_irrefl (f M') hlt

-- ============================================================================
-- Order isomorphism between `(ω_(β+1)).ToType` and any subset of cardinality `ℵ_(β+1)`
-- ============================================================================

private lemma orderIso_subset_of_card_aleph_succ (β : Ordinal.{0})
    (S : Set (ω_ (β + 1)).ToType) (hS : #S = ℵ_ (β + 1)) :
    Nonempty ((ω_ (β + 1)).ToType ≃o S) := by
  let τ : Ordinal.{0} := Ordinal.type (α := S) (· < ·)
  have hτ_card : τ.card = ℵ_ (β + 1) := by
    rw [Ordinal.card_type, hS]
  have hτ_ge : ω_ (β + 1) ≤ τ := by
    rw [← Cardinal.ord_aleph, Cardinal.ord_le]
    exact hτ_card.ge
  have hτ_le : τ ≤ ω_ (β + 1) := by
    have hemb : ((· < ·) : S → S → Prop) ↪r ((· < ·) : (ω_ (β + 1)).ToType → (ω_ (β + 1)).ToType → Prop) :=
      ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
    calc τ = Ordinal.type (α := S) (· < ·) := rfl
      _ ≤ Ordinal.type (α := (ω_ (β + 1)).ToType) (· < ·) := Ordinal.type_le_iff'.mpr ⟨hemb⟩
      _ = ω_ (β + 1) := Ordinal.type_toType _
  have hτ_eq : τ = ω_ (β + 1) := le_antisymm hτ_le hτ_ge
  have hrel : Nonempty (RelIso ((· < ·) : (ω_ (β + 1)).ToType → (ω_ (β + 1)).ToType → Prop)
      ((· < ·) : S → S → Prop)) := by
    rw [← Ordinal.type_eq]
    rw [Ordinal.type_toType]
    exact hτ_eq.symm
  obtain ⟨e⟩ := hrel
  exact ⟨OrderIso.ofRelIsoLT e⟩

-- ============================================================================
-- Helper: middle element of a 3-element Finset under a strict linear order
-- ============================================================================

private lemma exists_triple_ordered {A : Type*} [DecidableEq A] (lt : A → A → Prop)
    (htri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (s : Finset A) (hs : s.card = 3) :
    ∃ x y z : A, s = {x, y, z} ∧ lt x y ∧ lt y z := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  rcases htri a b with h1 | rfl | h1
  · rcases htri b c with h2 | rfl | h2
    · exact ⟨a, b, c, rfl, h1, h2⟩
    · exact absurd rfl hbc
    · rcases htri a c with h3 | rfl | h3
      · exact ⟨a, c, b, by ext u; simp; tauto, h3, h2⟩
      · exact absurd rfl hac
      · exact ⟨c, a, b, by ext u; simp; tauto, h3, h1⟩
  · exact absurd rfl hab
  · rcases htri a c with h2 | rfl | h2
    · exact ⟨b, a, c, by ext u; simp; tauto, h1, h2⟩
    · exact absurd rfl hac
    · rcases htri b c with h3 | rfl | h3
      · exact ⟨b, c, a, by ext u; simp; tauto, h3, h2⟩
      · exact absurd rfl hbc
      · exact ⟨c, b, a, by ext u; simp; tauto, h3, h1⟩

private lemma triple_ordered_unique {A : Type*} [DecidableEq A] (lt : A → A → Prop)
    (hirr : ∀ x, ¬ lt x x) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    {x₁ y₁ z₁ x₂ y₂ z₂ : A}
    (hset : ({x₁, y₁, z₁} : Finset A) = {x₂, y₂, z₂})
    (h1 : lt x₁ y₁) (h2 : lt y₁ z₁) (h3 : lt x₂ y₂) (h4 : lt y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h13 : lt x₁ z₁ := htr _ _ _ h1 h2
  have h34 : lt x₂ z₂ := htr _ _ _ h3 h4
  have hx1_mem : x₁ ∈ ({x₂, y₂, z₂} : Finset A) := hset ▸ by simp
  have hx2_mem : x₂ ∈ ({x₁, y₁, z₁} : Finset A) := hset.symm ▸ by simp
  have hz1_mem : z₁ ∈ ({x₂, y₂, z₂} : Finset A) := hset ▸ by simp
  have hz2_mem : z₂ ∈ ({x₁, y₁, z₁} : Finset A) := hset.symm ▸ by simp
  have hy1_mem : y₁ ∈ ({x₂, y₂, z₂} : Finset A) := hset ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_mem hx2_mem hz1_mem hz2_mem hy1_mem
  have hx : x₁ = x₂ := by
    rcases hx1_mem with rfl | rfl | rfl
    · rfl
    · rcases hx2_mem with h | h | h
      · exact h.symm
      · exact absurd (htr _ _ _ h3 (h ▸ h1)) (hirr _)
      · exact absurd (htr _ _ _ h3 (h ▸ h13)) (hirr _)
    · rcases hx2_mem with h | h | h
      · exact h.symm
      · exact absurd (htr _ _ _ h34 (h ▸ h1)) (hirr _)
      · exact absurd (htr _ _ _ h34 (h ▸ h13)) (hirr _)
  have hz : z₁ = z₂ := by
    rcases hz1_mem with rfl | rfl | rfl
    · rcases hz2_mem with rfl | rfl | rfl
      · exact absurd (htr _ _ _ h13 h34) (hirr _)
      · exact absurd (htr _ _ _ h2 h34) (hirr _)
      · rfl
    · rcases hz2_mem with rfl | rfl | rfl
      · exact absurd (htr _ _ _ h13 h4) (hirr _)
      · exact absurd (htr _ _ _ h2 h4) (hirr _)
      · rfl
    · rfl
  subst hx; subst hz
  have hy : y₁ = y₂ := by
    rcases hy1_mem with rfl | rfl | rfl
    · exact absurd h1 (hirr _)
    · rfl
    · exact absurd h2 (hirr _)
  exact ⟨rfl, hy, rfl⟩

-- ============================================================================
-- Main Theorem: `erdos_1218.variants.same_first_target`
-- ============================================================================

private lemma not_cardinalPartitionRel_same_first_target (β : Ordinal.{0}) :
    ¬ cardinalPartitionRel (ℵ_ (β + 1)) 3 ω (targets (ℵ_ (β + 1)) 4) := by
  intro hpart
  let A : Type 0 := (ω_ (β + 1)).ToType
  have hA_card : #A = ℵ_ (β + 1) := by
    simp [A]
  -- Embed A into (ω_ β).ToType → Bool, since ℵ_(β+1) = succ (ℵ_ β) ≤ 2^(ℵ_ β).
  have hle_pow : #A ≤ #((ω_ β).ToType → Bool) := by
    rw [hA_card, Cardinal.mk_arrow, Cardinal.mk_bool, show #((ω_ β).ToType) = ℵ_ β by simp]
    have hsucc : ℵ_ (β + 1) = Order.succ (ℵ_ β) := (Cardinal.succ_aleph β).symm
    rw [hsucc]
    simpa only [Cardinal.lift_id] using Order.succ_le_of_lt (Cardinal.cantor (ℵ_ β))
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hle_pow
  -- Induced strict linear order on A from lexLT via emb.
  let ltL (x y : A) : Prop := lexLT (emb x) (emb y)
  have hltL_irr : ∀ x : A, ¬ ltL x x := fun x => lexLT_irrefl (emb x)
  have hltL_tr : ∀ x y z : A, ltL x y → ltL y z → ltL x z :=
    fun _ _ _ h1 h2 => lexLT_trans h1 h2
  have hltL_tri : ∀ x y : A, ltL x y ∨ x = y ∨ ltL y x := by
    intro x y
    rcases lexLT_trichotomy (emb x) (emb y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (emb.injective h))
    · exact Or.inr (Or.inr h)
  -- Colours c₀ (index 0) and c₁ (index 1) in ω.ToType.
  let c₀ : (ω : Ordinal.{0}).ToType :=
    enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨0, by simp [omega0_pos]⟩
  let c₁ : (ω : Ordinal.{0}).ToType :=
    enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨1, by simp [one_lt_omega0]⟩
  have hc0_ne_c1 : c₀ ≠ c₁ := by
    intro h
    have hval := congrArg (typein (α := (ω : Ordinal.{0}).ToType) (· < ·)) h
    dsimp only [c₀, c₁] at hval
    erw [typein_enum, typein_enum] at hval
    exact zero_ne_one hval
  -- Define the 3-subset colouring.
  classical
  let col : {s : Finset A // s.card = 3} → (ω : Ordinal.{0}).ToType := fun ⟨s, hs⟩ =>
    if ∃ x y z : A, s = {x, y, z} ∧ ltL x y ∧ ltL y z ∧ y < x ∧ y < z then c₁ else c₀
  have hcol_triple : ∀ {x y z : A} (hxy : ltL x y) (hyz : ltL y z),
      let s : Finset A := {x, y, z}
      have hs : s.card = 3 := by
        have hxz : ltL x z := hltL_tr x y z hxy hyz
        have h1 : x ≠ y := fun h => hltL_irr x (h ▸ hxy)
        have h2 : x ≠ z := fun h => hltL_irr x (h ▸ hxz)
        have h3 : y ≠ z := fun h => hltL_irr y (h ▸ hyz)
        simp [s, h1, h2, h3]
      col ⟨s, hs⟩ = if y < x ∧ y < z then c₁ else c₀ := by
    intro x y z hxy hyz s hs
    simp only [col]
    have hiff : (∃ x' y' z' : A, s = {x', y', z'} ∧ ltL x' y' ∧ ltL y' z' ∧ y' < x' ∧ y' < z') ↔
        (y < x ∧ y < z) := by
      constructor
      · rintro ⟨x', y', z', hseq, h1, h2, h3, h4⟩
        obtain ⟨rfl, rfl, rfl⟩ := triple_ordered_unique ltL hltL_irr hltL_tr hseq hxy hyz h1 h2
        exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨x, y, z, rfl, hxy, hyz, h3, h4⟩
    by_cases hcond : y < x ∧ y < z
    · simp [hcond, hiff.mpr hcond]
    · simp [hcond, mt hiff.mp hcond]
  -- Apply the assumed partition relation.
  obtain ⟨i, H, hH_card, hH_hom⟩ := hpart A hA_card col
  -- Case split on whether i = c₀.
  by_cases hi0 : i = c₀
  · -- Colour 0 homogeneous set H of cardinality ℵ_(β+1): impossible!
    subst hi0
    have hH_card' : #H = ℵ_ (β + 1) := by
      rw [hH_card]
      simp only [targets, c₀]
      erw [typein_enum]
      simp
    -- Colour-0 homogeneity: no triple x <_L y <_L z in H has y < x ∧ y < z.
    have hno_dip : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, ltL x y → ltL y z → ¬ (y < x ∧ y < z) := by
      intro x hx y hy z hz hxy hyz hdip
      have hxz : ltL x z := hltL_tr x y z hxy hyz
      have hs_card : ({x, y, z} : Finset A).card = 3 := by
        have h1 : x ≠ y := fun h => hltL_irr x (h ▸ hxy)
        have h2 : x ≠ z := fun h => hltL_irr x (h ▸ hxz)
        have h3 : y ≠ z := fun h => hltL_irr y (h ▸ hyz)
        simp [h1, h2, h3]
      have hsub : (↑({x, y, z} : Finset A) : Set A) ⊆ H := by
        intro u hu
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hcol := hH_hom {x, y, z} hs_card hsub
      have hval := hcol_triple hxy hyz
      simp only [hdip, and_self, ite_true] at hval
      rw [hval] at hcol
      exact hc0_ne_c1 hcol.symm
    -- Split H into H₁ (increasing) and H₂ (decreasing).
    let H₁ : Set A := {y ∈ H | ∀ x ∈ H, ltL x y → x < y}
    let H₂ : Set A := {y ∈ H | ∀ z ∈ H, ltL y z → z < y}
    have hH_union : H ⊆ H₁ ∪ H₂ := by
      intro y hy
      by_cases h1 : ∀ x ∈ H, ltL x y → x < y
      · exact Or.inl ⟨hy, h1⟩
      · push Not at h1
        obtain ⟨x, hx, hxy, hle⟩ := h1
        have hyx : y < x := lt_of_le_of_ne hle (fun h => hltL_irr x (h ▸ hxy))
        refine Or.inr ⟨hy, fun z hz hyz => ?_⟩
        have hnot := hno_dip x hx y hy z hz hxy hyz
        have hnotyz : ¬ y < z := fun hyz' => hnot ⟨hyx, hyz'⟩
        exact lt_of_le_of_ne (le_of_not_gt hnotyz) (fun h => hltL_irr y (h ▸ hyz))
    -- One of H₁, H₂ has cardinality ℵ_(β+1).
    have hmax : #H₁ = ℵ_ (β + 1) ∨ #H₂ = ℵ_ (β + 1) := by
      have hle1 : #H₁ ≤ ℵ_ (β + 1) := hH_card' ▸ Cardinal.mk_le_mk_of_subset (fun _ h => h.1)
      have hle2 : #H₂ ≤ ℵ_ (β + 1) := hH_card' ▸ Cardinal.mk_le_mk_of_subset (fun _ h => h.1)
      by_contra hboth
      push Not at hboth
      have hlt1 : #H₁ < ℵ_ (β + 1) := lt_of_le_of_ne hle1 hboth.1
      have hlt2 : #H₂ < ℵ_ (β + 1) := lt_of_le_of_ne hle2 hboth.2
      have hunion_le : #H ≤ #H₁ + #H₂ :=
        le_trans (Cardinal.mk_le_mk_of_subset hH_union) (Cardinal.mk_union_le H₁ H₂)
      have hsum_lt : #H₁ + #H₂ < ℵ_ (β + 1) :=
        Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph _) hlt1 hlt2
      rw [hH_card'] at hunion_le
      exact not_lt_of_ge hunion_le hsum_lt
    rcases hmax with h1_card | h2_card
    · obtain ⟨e⟩ := orderIso_subset_of_card_aleph_succ β H₁ h1_card
      refine no_strictMono_lex_aleph_succ β (fun ξ => emb (e ξ).1) (fun ξ₁ ξ₂ hξ => ?_)
      have he_lt : (e ξ₁).1 < (e ξ₂).1 := e.strictMono hξ
      have hne : (e ξ₁).1 ≠ (e ξ₂).1 := ne_of_lt he_lt
      rcases hltL_tri (e ξ₁).1 (e ξ₂).1 with h | h | h
      · exact h
      · exact absurd h hne
      · have hgt : (e ξ₂).1 < (e ξ₁).1 := (e ξ₁).2.2 (e ξ₂).1 (e ξ₂).2.1 h
        exact absurd (lt_trans he_lt hgt) (lt_irrefl _)
    · obtain ⟨e⟩ := orderIso_subset_of_card_aleph_succ β H₂ h2_card
      refine no_strictMono_lex_aleph_succ β (fun ξ k => !(emb (e ξ).1 k)) (fun ξ₁ ξ₂ hξ => ?_)
      have he_lt : (e ξ₁).1 < (e ξ₂).1 := e.strictMono hξ
      have hne : (e ξ₁).1 ≠ (e ξ₂).1 := ne_of_lt he_lt
      have hrev : ltL (e ξ₂).1 (e ξ₁).1 := by
        rcases hltL_tri (e ξ₁).1 (e ξ₂).1 with h | h | h
        · have hgt : (e ξ₂).1 < (e ξ₁).1 := (e ξ₁).2.2 (e ξ₂).1 (e ξ₂).2.1 h
          exact absurd (lt_trans he_lt hgt) (lt_irrefl _)
        · exact absurd h hne
        · exact h
      exact lexLT_flip hrev
  · -- Colour i ≠ c₀: target is 4, so H has 4 distinct elements.
    have hi_typein : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i ≠ 0 := by
      intro h0
      apply hi0
      rw [← Ordinal.typein_inj (· < ·)]
      dsimp only [c₀]
      erw [typein_enum]
      exact h0
    have hH_card4 : #H = 4 := by
      rw [hH_card]
      simp [targets, hi_typein]
    -- Extract a 4-element Finset inside H.
    have hH_fin : H.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, hH_card4]
      exact Cardinal.ofNat_lt_aleph0
    have hfin_card : hH_fin.toFinset.card = 4 := by
      have h1 : (hH_fin.toFinset.card : Cardinal.{0}) = 4 := by
        rw [← Cardinal.mk_coe_finset]
        have heq : #(hH_fin.toFinset : Set A) = #H :=
          Cardinal.mk_congr (Equiv.subtypeEquivRight fun x => Set.Finite.mem_toFinset hH_fin)
        exact heq.trans hH_card4
      exact Nat.cast_injective h1
    -- Pick the smallest element w under ltL, then order the remaining 3.
    have hmemH : ∀ u ∈ hH_fin.toFinset, u ∈ H := fun u hu => (Set.Finite.mem_toFinset hH_fin).mp hu
    have hex4 : ∃ w x y z : A,
        w ∈ H ∧ x ∈ H ∧ y ∈ H ∧ z ∈ H ∧ ltL w x ∧ ltL x y ∧ ltL y z := by
      -- Sort a 4-element Finset via a minimal element and exists_triple_ordered.
      have hne4 : hH_fin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      -- Find minimal element w in hH_fin.toFinset under ltL.
      have hex_min : ∀ (t : Finset A), t.Nonempty → ∃ m ∈ t, ∀ u ∈ t, m = u ∨ ltL m u := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | insert p s hp ih =>
          intro _
          by_cases hs : s.Nonempty
          · obtain ⟨m, hm, hmin⟩ := ih hs
            rcases hltL_tri p m with hpm | heq | hmp
            · refine ⟨p, Finset.mem_insert_self p s, fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | hus
              · exact Or.inl rfl
              · rcases hmin u hus with rfl | hmu
                · exact Or.inr hpm
                · exact Or.inr (hltL_tr p m u hpm hmu)
            · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | hus
              · exact Or.inl heq.symm
              · exact hmin u hus
            · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | hus
              · exact Or.inr hmp
              · exact hmin u hus
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            exact ⟨p, Finset.mem_singleton_self p, fun u hu =>
              Or.inl (Finset.mem_singleton.mp hu).symm⟩
      obtain ⟨w, hw, hw_min⟩ := hex_min hH_fin.toFinset hne4
      have hcard3 : (hH_fin.toFinset.erase w).card = 3 := by
        rw [Finset.card_erase_of_mem hw, hfin_card]
      obtain ⟨x, y, z, h3eq, hxy, hyz⟩ :=
        exists_triple_ordered ltL hltL_tri _ hcard3
      have hx_mem : x ∈ hH_fin.toFinset.erase w := h3eq ▸ by simp
      have hy_mem : y ∈ hH_fin.toFinset.erase w := h3eq ▸ by simp
      have hz_mem : z ∈ hH_fin.toFinset.erase w := h3eq ▸ by simp
      have hwx : ltL w x := by
        rcases hw_min x (Finset.mem_of_mem_erase hx_mem) with heq | hlt
        · exact absurd heq.symm (Finset.ne_of_mem_erase hx_mem)
        · exact hlt
      exact ⟨w, x, y, z, hmemH w hw, hmemH x (Finset.mem_of_mem_erase hx_mem),
        hmemH y (Finset.mem_of_mem_erase hy_mem), hmemH z (Finset.mem_of_mem_erase hz_mem),
        hwx, hxy, hyz⟩
    obtain ⟨w, x, y, z, hw, hx, hy, hz, hwx, hxy, hyz⟩ := hex4
    -- Check triple {w, x, y} and triple {x, y, z}.
    have hwy : ltL w y := hltL_tr w x y hwx hxy
    have hxz : ltL x z := hltL_tr x y z hxy hyz
    have hs1_card : ({w, x, y} : Finset A).card = 3 := by
      have h1 : w ≠ x := fun h => hltL_irr w (h ▸ hwx)
      have h2 : w ≠ y := fun h => hltL_irr w (h ▸ hwy)
      have h3 : x ≠ y := fun h => hltL_irr x (h ▸ hxy)
      simp [h1, h2, h3]
    have hs2_card : ({x, y, z} : Finset A).card = 3 := by
      have h1 : x ≠ y := fun h => hltL_irr x (h ▸ hxy)
      have h2 : x ≠ z := fun h => hltL_irr x (h ▸ hxz)
      have h3 : y ≠ z := fun h => hltL_irr y (h ▸ hyz)
      simp [h1, h2, h3]
    have hsub1 : (↑({w, x, y} : Finset A) : Set A) ⊆ H := by
      intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hsub2 : (↑({x, y, z} : Finset A) : Set A) ⊆ H := by
      intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hcol1 := hH_hom {w, x, y} hs1_card hsub1
    have hcol2 := hH_hom {x, y, z} hs2_card hsub2
    have hv1 := hcol_triple hwx hxy
    have hv2 := hcol_triple hxy hyz
    rw [hv1] at hcol1
    rw [hv2] at hcol2
    split_ifs at hcol1 with hc1
    · split_ifs at hcol2 with hc2
      · exact absurd (lt_trans hc1.2 hc2.1) (lt_irrefl x)
      · exact hi0 hcol2.symm
    · exact hi0 hcol1.symm

/--
With first target $\aleph_{\beta+1}$ instead of $\aleph_\beta$, the negative relation holds in
ZFC:
$$\aleph_{\beta+1} \not\to (\aleph_{\beta+1},4,4,\ldots)^3.$$
-/
theorem erdos_1218.variants.same_first_target :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1) + 1)) 4) :=
  not_cardinalPartitionRel_same_first_target (ω_ (ω + 1))

end Erdos1218

#print axioms Erdos1218.erdos_1218.variants.same_first_target
