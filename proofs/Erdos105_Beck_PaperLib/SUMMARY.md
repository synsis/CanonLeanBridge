# Staged Bridge: `Erdos105_Beck_PaperLib`

## Target (`google-deepmind/formal-conjectures`)
- File: `FormalConjectures/ErdosProblems/105.lean` (**0 open PRs touching `beck_szemeredi_trotter`**; PR `#9436` only touches `hickerson`)
- Theorem closed (unlinked `research solved`):
  - `Erdos105.erdos_105.variants.beck_szemeredi_trotter` (`ErdosProblems/105.lean#L69-L73`) — **Beck (1983) / Szemerédi–Trotter (1983)**:
    ```lean
    ∃ c > (0 : ℝ), ∀ A B : Finset ℝ², Disjoint A B → (B.card : ℝ) ≤ c * A.card →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q]
    ```

## Upstream Dependency (PaperLib, Lean `v4.36.0`, 0 `sorry`, 0 `@[megatheorem]`, 0 custom `axiom`)
- `PaperLib.Combinatorics.PlanarIncidence.Beck` (`AffineSubspace.exists_line_or_planarPencilLines_ge_beck`, built on Szemerédi–Trotter via Székely's Crossing Lemma)

## Bridge Composition
- Take `c := AffineSubspace.beckConst / 2 > 0`.
- Since `¬ Collinear ℝ (A : Set ℝ²)`, `A` is nonempty, so `(B.card : ℝ) < AffineSubspace.beckConst * A.card`.
- Apply Beck's two-extremes dichotomy (`exists_line_or_planarPencilLines_ge_beck A`):
  - If some line `ℓ` contains `≥ beckConst * |A|` points of `A`, pick `p ∈ A \ ℓ` (using `¬ Collinear ℝ A`); the lines `line[ℝ, p, q]` for `q ∈ A ∩ ℓ` are pairwise distinct, yielding `|planarPencilLines p A| ≥ |A ∩ ℓ| > |B|`.
  - Otherwise, Beck directly gives `p ∈ A` with `|planarPencilLines p A| ≥ beckConst * |A| > |B|`.
- In either case, every `b ∈ B` satisfies `b ≠ p` (by `Disjoint A B`) and thus lies on at most one line in `planarPencilLines p A` (namely `line[ℝ, p, b]`). By Pigeonhole (`Finset.exists_mem_notMem_of_card_lt_card`), some `line[ℝ, p, q]` with `q ∈ A \ {p}` avoids all of `B`.

## Kernel Verification
Command: `lake env lean -j 1 Bridge_Erdos105_Beck.lean` (exit code 0, zero warnings)
```text
'BridgeErdos105.Erdos105.erdos_105.variants.beck_szemeredi_trotter' depends on axioms: [propext, Classical.choice, Quot.sound]
```
