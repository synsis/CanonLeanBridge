# LovaszConjecture_Babai

- **Target file**: `FormalConjectures/Wikipedia/LovaszConjecture.lean`
- **Target theorem**: `LovaszConjecture.lovasz_conjecture.variants.babai` (`research solved`, 0 open PRs)
- **Mathematical statement**: Every finite connected vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length at least $\sqrt{3n}$ (Babai 1979).
- **Upstream paper**: `google-deepmind/formal-papers-2023 :: arxiv/2302.04255` (Matt DeVos, *Longer cycles in vertex transitive graphs*, `arXiv:2302.04255`), declaration `Papers.arxiv_2302_04255.babai_theorem` in `Papers.arxiv_2302_04255.LongestCycleHitting`.
- **Bridge**: `Bridge_LovaszConjecture_Babai.lean` reproduces `LovaszConjecture.IsVertexTransitive` and `LovaszConjecture.lovasz_conjecture.variants.babai` verbatim and bridges directly via `Nat.card_eq_fintype_card`.
- **Verification**: Lean `v4.36.0`, exit code `0`, 0 warnings, 0 `sorry`, `#print axioms`:
  `[propext, Classical.choice, Quot.sound]`.
