# HyperLean Full-Corpus Provenance Manifest (66 Builds)

Generated from `hypergraph_v1.sqlite` + `hypergraph_annotations_v1.sqlite` + live git metadata.

## 1. Corpus Group Summary

| Corpus Group | Builds | Files | Total Decls | Clean Theorems | Multi-Hop Non-Trivial | Train Clean | Val Clean | Test Clean |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `google_formal_papers_shards` | 42 | 192,203 | 8,797,654 | 7,167,271 | 2,873,355 | 6,724,936 | 229,701 | 212,634 |
| `google` | 2 | 86,254 | 4,218,966 | 3,521,753 | 1,726,304 | 3,040,089 | 145,631 | 336,033 |
| `openai` | 1 | 191,856 | 3,998,721 | 2,486,977 | 504,117 | 2,342,478 | 136,350 | 8,149 |
| `anthropic` | 1 | 6,480 | 103,462 | 80,996 | 15,172 | 77,877 | 2,625 | 494 |
| `teorth` | 10 | 2,897 | 77,447 | 64,050 | 18,188 | 63,602 | 149 | 299 |
| `community` | 7 | 1,936 | 32,745 | 24,527 | 8,506 | 22,554 | 615 | 1,358 |
| `hunyuan` | 2 | 1,727 | 9,146 | 4,985 | 973 | 4,985 | 0 | 0 |
| `self_canonleanbridge` | 1 | 245 | 3,837 | 2,722 | 704 | 2,491 | 130 | 101 |
| `moonshot_numina` | 6 | 558 | 1,528 | 122 | 2 | 122 | 0 | 0 |

## 2. Per-Repo Provenance (Non-Shard Repos + Aggregated 42 Google Shards)

| Corpus Group | Repo | Indexed Commit | Lean Toolchain | Clean Theorems | Multi-Hop | Top Domains | Hop Mix (`0/1/2-3/4-8/9+`) |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | :--- |
| `google` | [google/formal-papers](https://github.com/google-deepmind/formal-papers.git) | `91adefe64612` | `v4.36.0` | 3,516,813 | 1,725,205 | Analysis(752,731), Algebra(458,279) | 517,156/680,092/1,004,710/925,964/388,891 |
| `openai` | [openai/math](https://github.com/openai/math.git) | `231fff3d8465` | `unknown` | 2,486,977 | 504,117 | GraphTheory(944,874), Analysis(359,820) | 583,132/1,027,718/502,125/319,422/54,580 |
| `anthropic` | [anthropic/formal-math](https://github.com/anthropics/formal-math.git) | `6bb031d7ecd6` | `unknown` | 80,996 | 15,172 | Algebra(52,390), Other(6,942) | 36,404/20,531/16,998/6,705/358 |
| `teorth` | [teorth/IEANTN](https://github.com/teorth/IEANTN.git) | `4563935db55f` | `v4.34.0-rc2` | 46,188 | 15,397 | Other(23,682), Logic(19,584) | 5,842/17,684/11,684/5,183/5,795 |
| `teorth` | [teorth/equational_theories](https://github.com/teorth/equational_theories.git) | `8328d7670ca8` | `v4.29.1` | 14,282 | 1,453 | Logic(11,914), Algebra(1,666) | 361/12,028/1,166/521/206 |
| `community` | [community/Seed-Prover](https://github.com/ByteDance-Seed/Seed-Prover.git) | `38c59cebaf96` | `unknown` | 11,195 | 2,343 | Other(6,629), Algebra(1,765) | 2,483/4,891/2,801/846/174 |
| `community` | [community/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git) | `471f10c8164d` | `v4.36.0` | 7,831 | 4,198 | NumberTheory(7,827), Combinatorics(4) | 1,081/1,704/1,427/3,067/552 |
| `hunyuan` | [hunyuan/Hyra-results](https://github.com/Tencent-Hunyuan/Hyra-results.git) | `c418ac717723` | `unknown` | 4,985 | 973 | Logic(2,676), Other(884) | 2,064/1,560/1,105/241/15 |
| `google` | [google/formal-conjectures](https://github.com/google-deepmind/formal-conjectures.git) | `599cfdfc8758` | `v4.33.1` | 4,940 | 1,099 | Other(3,054), NumberTheory(1,075) | 2,178/1,233/1,063/451/15 |
| `self_canonleanbridge` | `synsis/CanonLeanBridge` | `1f38652753f1` | `mixed` | 2,722 | 704 | NumberTheory(1,168), Logic(918) | 666/676/808/557/15 |
| `community` | [community/carleson](https://github.com/fpvandoorn/carleson.git) | `cda88b755539` | `v4.36.0-rc1` | 2,557 | 1,057 | Other(1,239), Probability(723) | 493/518/569/588/389 |
| `community` | [community/FLT](https://github.com/ImperialCollegeLondon/FLT.git) | `9b206551518f` | `v4.36.0-rc1` | 2,094 | 733 | Algebra(742), NumberTheory(589) | 627/440/495/347/185 |
| `teorth` | [teorth/analysis](https://github.com/teorth/analysis.git) | `554b68e71ada` | `v4.36.0` | 1,202 | 358 | Analysis(724), Probability(405) | 371/293/295/211/32 |
| `teorth` | [teorth/pfr](https://github.com/teorth/pfr.git) | `33488bffbe72` | `v4.37.0-rc1` | 902 | 385 | Probability(546), Other(181) | 172/150/175/169/236 |
| `community` | [community/Sphere-Packing-Lean](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean.git) | `7a41cfe89a71` | `v4.37.0-rc1` | 850 | 175 | Geometry(497), NumberTheory(352) | 404/189/167/72/18 |
| `teorth` | [teorth/sendov](https://github.com/teorth/sendov.git) | `1ddea92d89f9` | `v4.34.0-rc1` | 646 | 252 | Other(643), Optimization(3) | 240/116/121/52/117 |
| `teorth` | [teorth/expdb](https://github.com/teorth/expdb.git) | `b6152785cc50` | `v4.32.0` | 453 | 244 | Other(313), Analysis(140) | 57/59/125/156/56 |
| `teorth` | [teorth/estimate_tools](https://github.com/teorth/estimate_tools.git) | `5e96894c1554` | `v4.20.0-rc5` | 206 | 68 | Other(100), Analysis(99) | 45/68/53/36/4 |
| `teorth` | [teorth/symmetric_project](https://github.com/teorth/symmetric_project.git) | `10b21714fafe` | `v4.2.0-rc1` | 171 | 31 | Geometry(97), Other(27) | 83/30/30/16/12 |
| `moonshot_numina` | [moonshot_numina/kimina-lean-server](https://github.com/project-numina/kimina-lean-server.git) | `fb2393de3461` | `unknown` | 105 | 0 | Other(103), Logic(2) | 105/0/0/0/0 |
| `moonshot_numina` | [moonshot_numina/CombiBench](https://github.com/MoonshotAI/CombiBench.git) | `c67e4213597b` | `unknown` | 14 | 2 | Other(8), GraphTheory(6) | 6/6/1/1/0 |
| `moonshot_numina` | [moonshot_numina/LeanGeo](https://github.com/project-numina/LeanGeo.git) | `9212b89ef0cb` | `v4.15.0` | 2 | 0 | Other(2) | 2/0/0/0/0 |
| `moonshot_numina` | [moonshot_numina/numina-lean-agent](https://github.com/project-numina/numina-lean-agent.git) | `1c9af8a52e71` | `unknown` | 1 | 0 | Other(1) | 1/0/0/0/0 |
| `community` | [community/PutnamBench](https://github.com/trishullab/PutnamBench.git) | `a635813f5edf` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `community` | [community/Goedel-Prover-V2](https://github.com/Goedel-LM/Goedel-Prover-V2.git) | `2e9036e11846` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `hunyuan` | `hunyuan/hym140_hy4_trajectories` | `unknown` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `moonshot_numina` | [moonshot_numina/Kimina-Prover-Preview](https://github.com/MoonshotAI/Kimina-Prover-Preview.git) | `7abd61a5d986` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `moonshot_numina` | [moonshot_numina/kimina-prover-rl](https://github.com/project-numina/kimina-prover-rl.git) | `e16b605e8186` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `teorth` | [teorth/erdosproblems](https://github.com/teorth/erdosproblems.git) | `bfc2381fd730` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `teorth` | [teorth/optimizationproblems](https://github.com/teorth/optimizationproblems.git) | `82efea5e49b0` | `unknown` | 0 | 0 | — | 0/0/0/0/0 |
| `google_formal_papers_shards` | `42 arXiv shards` (all SHAs in JSON) | `42 repos` | `v4.36.0` | 7,167,271 | 2,873,355 | arXiv research papers | 1,411,860/1,793,431/2,281,865/1,495,070/185,045 |

*(All 66 individual build commit SHAs, disk HEADs, and full domain/difficulty histograms are recorded in `CORPUS_MANIFEST.json`.)*

## 3. Proof-Status, Partial/Unproved & Open-Conjecture Taxonomy (All 17,243,506 Declarations)

Every declaration in `hypergraph_v1.sqlite` carries exact provenance & transitive taint propagation (`trust_status`, `is_open_conj`, `kernel_verified`, `taint_reason`), partitioning all 17,243,506 declarations into four clean tags:

| Proof-Status Tag | Underlying Hypergraph Condition | Declarations | Notes |
| :--- | :--- | ---: | :--- |
| **`verified_proof`** | `checked_under_policy` & `kernel_verified = 1` | **21,807** | Lean 4 kernel-verified, zero `sorry`, zero nonstandard axioms |
| **`clean_source_proof`** | `source_clean_unverified` & not linter test | **17,208,736** | Zero `sorry`, zero custom `axiom`, zero transitive upstream taint (includes **139** `@[category research solved]` formalized proofs in `formal-conjectures`) |
| **`math_solved_unformalized`** | `@[category research solved]` & `assumption_dependent` | **2,060** | Mathematically proved in literature, Lean 4 statement formalized, proof still `sorry` → `dataset_v1/conjectures_math_solved_unformalized.jsonl` |
| **`open_conjecture_unsolved`** | `@[category research open]` & `assumption_dependent` | **1,902** | True unsolved open mathematical problems → `dataset_v1/open_conjectures_unsolved.jsonl` (*5 additional `is_open_conj=1` clean items audited and confirmed to be `CategoryLinter` unit-test fixtures, excluded*) |
| **`partial_sorry_or_axiom`** | Other `assumption_dependent` (non-open, non-`research solved`) | **8,996** | Direct `sorry` + **792** *transitively `sorry`-tainted* (1–7 hops upstream) + **616** custom/nonstandard `axiom`-dependent; retained in `train` only with explicit tag, strictly excluded from `val`/`test` |
| **Total** | All 72 builds | **17,243,506** | 100.00% accounted for |
