# Discharge of `PaperLib.SimpleGraph.keusch_one_two_three` (1–2–3 Conjecture)

## Target

- **Upstream repository**: `google-deepmind/formal-papers`
- **Upstream PR**: https://github.com/google-deepmind/formal-papers/pull/18
- **Target module**: `PaperLib/Combinatorics/SimpleGraph/EdgeWeightingPillar.lean`
- **Discharged megatheorem**: `PaperLib.SimpleGraph.keusch_one_two_three`
- **Untagged corollary**: `PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three`
- **New proof modules**: `PaperLib/Combinatorics/SimpleGraph/KeuschOneTwoThree/{Preparations,BipartiteWeighting,MaxCutFlow,DesignatedWeighting,BasicSituations,Rearranging,LowDegreeCases,EvenBlueCases,OddBlueCases,Main}.lean`

## Attribution

- **Mathematical source**: Ralph Keusch, *A solution to the 1-2-3 conjecture*, *Journal of Combinatorial Theory, Series B* **166** (2024), 183–202 (`arXiv:2303.02611`, DOI `10.1016/j.jctb.2024.01.002`, CC BY 4.0).
- **Upstream Lean 4 formalization**: Ported cleanly into `PaperLib` from `google-deepmind/formal-papers-2023` (`arxiv/2303.02611`, Apache-2.0).

## Axiom Audit

- `#print axioms PaperLib.SimpleGraph.keusch_one_two_three`: `[propext, Classical.choice, Quot.sound]`
- `#print axioms PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three`: `[propext, Classical.choice, Quot.sound]`
- `lake exe axioms` on the 10 `KeuschOneTwoThree` modules: 989 declarations audited, `[propext, Classical.choice, Quot.sound]` only, 0 megatheorems.
- `lake exe axioms` on all 11 touched modules (`KeuschOneTwoThree.*` + `EdgeWeightingPillar`): 1133 declarations audited, `[propext, Classical.choice, Quot.sound]` + 1 remaining untouched megatheorem (`PaperLib.SimpleGraph.zhu_one_five_choosable`).
