import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.Combinatorics.Ramsey.CycleClique.Construction.Main

/-!
# Certified Cross-Repo Bridge: Closure of Erdős Problem #551 (`Erdos551`)

Target statements (verbatim from `google-deepmind/formal-conjectures`,
SHA `e1528c85e79cbeb98f16943eeef9079c068c79e7`,
`FormalConjectures/ErdosProblems/551.lean` &
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`):
  - `Erdos551.erdos_551` (`@[category research open, AMS 5]`, unlinked `sorry`)
  - `Erdos551.erdos_551.variants.sufficiently_large` (`@[category research solved, AMS 5]`, `sorry`)

Source certified theorem (`openai/math`, SHA `231fff3d84657fd4e36282e32c099d048bbe6b68`,
`lean/OAI/Combinatorics/Ramsey/CycleClique/Construction/Main.lean`):
  - `OAI.CycleClique.Construction.cycle_clique_main_unconditional`

Note on environment: checked in Lean `v4.34.1` (Mathlib `d13f23b7...`, OpenAI's pinned environment;
target definitions and theorem statements ported verbatim from `formal-conjectures`).
-/

namespace LeanHarvest.Erdos551Bridge

open Filter

/-- Verbatim definition from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. -/
noncomputable def fcGraphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- For `m + 2`, `cycleNext` on `Fin (m + 2)` agrees with `+ 1` in `Fin (m + 2)`. -/
lemma cycleNext_eq_add_one {m : ℕ} (i : Fin (m + 2)) :
    OAI.CycleClique.Construction.cycleNext i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  change (i.val + 1) % (m + 2) = (i.val + 1 % (m + 2)) % (m + 2)
  rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]

/-- Interface transport: containing a copy of `SimpleGraph.cycleGraph k` (for `k ≥ 3`)
is equivalent to `OAI.CycleClique.Construction.HasCycle C k`. -/
lemma isContained_cycleGraph_iff {k N : ℕ} (hk : 3 ≤ k) (C : SimpleGraph (Fin N)) :
    (SimpleGraph.cycleGraph k).IsContained C ↔
      OAI.CycleClique.Construction.HasCycle C k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  constructor
  · rintro ⟨f⟩
    refine ⟨f, f.injective, fun i => ?_⟩
    rw [cycleNext_eq_add_one]
    apply f.toHom.map_rel
    change i - (i + 1) = 1 ∨ (i + 1) - i = 1
    right
    simp
  · rintro ⟨f, hf_inj, hf_adj⟩
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    intro a b hab
    change a - b = 1 ∨ b - a = 1 at hab
    rcases hab with h | h
    · have ha : a = b + 1 := by
        calc a = (a - b) + b := by abel
          _ = 1 + b := by rw [h]
          _ = b + 1 := add_comm 1 b
      rw [ha]
      have h' := hf_adj b
      rw [cycleNext_eq_add_one] at h'
      exact h'.symm
    · have hb : b = a + 1 := by
        calc b = (b - a) + a := by abel
          _ = 1 + a := by rw [h]
          _ = a + 1 := add_comm 1 a
      rw [hb]
      have h' := hf_adj a
      rwa [cycleNext_eq_add_one] at h'

/-- Interface transport: containing a copy of `SimpleGraph.completeGraph (Fin n)` in `Cᶜ`
is equivalent to `OAI.CycleClique.Construction.HasIndependent C n`. -/
lemma isContained_completeGraph_compl_iff {n N : ℕ} (C : SimpleGraph (Fin N)) :
    (SimpleGraph.completeGraph (Fin n)).IsContained Cᶜ ↔
      OAI.CycleClique.Construction.HasIndependent C n := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f, f.injective, fun i j hadj => ?_⟩
    by_cases hij : i = j
    · subst hij
      exact C.ne_of_adj hadj rfl
    · have hcompl : Cᶜ.Adj (f i) (f j) := f.toHom.map_rel hij
      exact hcompl.2 hadj
  · rintro ⟨f, hf_inj, hf_indep⟩
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    intro i j hij
    exact ⟨hf_inj.ne hij, hf_indep i j⟩

/-- Interface transport: `OAI.CycleClique.Construction.RamseyProperty k n N` is equivalent to
the forcing predicate inside `SimpleGraph.graphRamsey (cycleGraph k) (completeGraph (Fin n))`. -/
lemma ramseyProperty_iff {k n N : ℕ} (hk : 3 ≤ k) :
    OAI.CycleClique.Construction.RamseyProperty k n N ↔
      ∀ (C : SimpleGraph (Fin N)),
        (SimpleGraph.cycleGraph k).IsContained C ∨
        (SimpleGraph.completeGraph (Fin n)).IsContained Cᶜ := by
  constructor <;> intro h C
  · rcases h C with hc | hi
    · exact Or.inl ((isContained_cycleGraph_iff hk C).mpr hc)
    · exact Or.inr ((isContained_completeGraph_compl_iff C).mpr hi)
  · rcases h C with hc | hi
    · exact Or.inl ((isContained_cycleGraph_iff hk C).mp hc)
    · exact Or.inr ((isContained_completeGraph_compl_iff C).mp hi)

/-- Certified closure of `Erdos551.erdos_551`:
for all `3 ≤ n ≤ k` with `¬(n = 3 ∧ k = 3)`,
`R(C_k, K_n) = (k - 1) * (n - 1) + 1`. -/
theorem erdos_551 :
    ∀ (k n : ℕ), 3 ≤ n → n ≤ k → ¬(n = 3 ∧ k = 3) →
      fcGraphRamsey (SimpleGraph.cycleGraph k)
        (SimpleGraph.completeGraph (Fin n)) = (k - 1) * (n - 1) + 1 := by
  intro k n hn hnk hne
  have hk : 3 ≤ k := le_trans hn hnk
  have hexcept : (k, n) ≠ (3, 3) := by
    intro h
    exact hne ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
  have his := OAI.CycleClique.Construction.cycle_clique_main_unconditional hn hnk hexcept
  unfold fcGraphRamsey
  have hset : { m : ℕ | ∀ (C : SimpleGraph (Fin m)),
        (SimpleGraph.cycleGraph k).IsContained C ∨
        (SimpleGraph.completeGraph (Fin n)).IsContained Cᶜ } =
      { m : ℕ | OAI.CycleClique.Construction.RamseyProperty k n m } := by
    ext m
    exact (ramseyProperty_iff hk).symm
  rw [hset]
  apply Nat.le_antisymm
  · exact Nat.sInf_le his.1
  · have hmem : OAI.CycleClique.Construction.RamseyProperty k n
        (sInf { m : ℕ | OAI.CycleClique.Construction.RamseyProperty k n m }) :=
      Nat.sInf_mem (s := { m : ℕ | OAI.CycleClique.Construction.RamseyProperty k n m })
        ⟨(k - 1) * (n - 1) + 1, his.1⟩
    by_contra hlt
    exact his.2 _ (Nat.lt_of_not_ge hlt) hmem

/-- Certified closure of `Erdos551.erdos_551.variants.sufficiently_large`:
for sufficiently large `n` and every `k ≥ n`,
`R(C_k, K_n) = (k - 1) * (n - 1) + 1`. -/
theorem erdos_551_sufficiently_large :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k →
      fcGraphRamsey (SimpleGraph.cycleGraph k)
        (SimpleGraph.completeGraph (Fin n)) = (k - 1) * (n - 1) + 1 := by
  filter_upwards [eventually_ge_atTop 4] with n hn k hnk
  exact erdos_551 k n (by omega) hnk (by omega)

end LeanHarvest.Erdos551Bridge

#print axioms LeanHarvest.Erdos551Bridge.erdos_551
#print axioms LeanHarvest.Erdos551Bridge.erdos_551_sufficiently_large
