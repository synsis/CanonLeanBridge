# HyperLean Unified Tagged Dataset (`dataset_v1`)

One unified Lean 4 proof dataset + hypergraph across **72 builds / 17,243,506 declarations**, cleanly partitioned into whole-paper disjoint splits with full orthogonal tags on every record.

> **Companion Code Repository:** Training, canonical Lean 4 `v4.36.0` verification, and HyperLean `v1` statement-canonical & mid-proof subgoal retrieval live in [`synsis/hyperlean`](https://github.com/synsis/hyperlean).

## Files

- `train.jsonl.gz` *(>100MB, gitignored / external mirror)* — Full `train` split (`15,908,819` declarations; includes `verified_proof`, `clean_source_proof`, and explicitly tagged `partial_sorry_or_axiom`).
- `val.jsonl.gz` — Full `val` split (`662,436` declarations; strictly clean: **zero** `sorry`, **zero** custom/transitive axiom taint).
- `test.jsonl.gz` — Full `test` split (`669,861` declarations; strictly clean: **zero** `sorry`, **zero** custom/transitive axiom taint).
- `val_balanced_1000.jsonl` (**1,000 items, 64 papers**) & `test_balanced_1000.jsonl` (**1,000 items, 63 papers**) — 100% Lean 4 `v4.36.0` kernel-pre-verified balanced benchmarks across 10 domains & 3 difficulty tiers (`easy/medium/hard`, zero `rfl`/`sorry`, pure index-only 26-tag schema resolved locally via `loader.py`).
- `open_conjectures.jsonl` (**1,907** total `@[category research open]` records), live-audited into:
  - `open_conjectures_unsolved.jsonl` — **1,844** true unsolved mathematical open problems (`@[category research open]` + `sorry`).
  - `conjectures_already_solved_stale_open.jsonl` — **58** conjectures marked `open` upstream that are already resolved in `CanonLeanBridge` / upstream corpora.
  - `open_marked_clean_audit.jsonl` — **5** records marked `open` with complete proof bodies upstream.
- `conjectures_math_solved_unformalized.jsonl` — **2,060** mathematically proved theorems whose Lean 4 proof is not yet formalized (`@[category research solved]` + `sorry`).
- `conjectures_math_solved_formalized.jsonl` — **139** mathematically proved theorems with complete Lean 4 proofs (`@[category research solved]`, zero `sorry`).
- `rl_train_pool_index.jsonl` — **416** Lean 4 `v4.36.0` kernel-pre-verified multi-hop problems for train-only agentic RL.
- `dataset_config.json` — Local path & commit mapping template for source code resolution.
- `export_stats.json`, `balanced_1k_summary.json`, `retrieval_stats.json` — Exact split, stratification, and HyperLean `v1` retrieval/benchmark statistics.

## Quick Usage (Zero-Boilerplate Sample Assembly)

```python
from hyperlean.data.loader import iter_hyperlean_samples

# 1. Full CPT stream (all clean proofs + optionally tagged partial_sorry_or_axiom)
for ex in iter_hyperlean_samples(split="train", mode="cpt", proof_status=["verified_proof", "clean_source_proof"]):
    text = ex["text"]

# 2. Multi-hop Dependency-Cone SFT (dynamic filter + topological cone headers)
for ex in iter_hyperlean_samples(split="train", mode="sft_cone", multihop_only=True, domains=["Analysis", "Algebra"]):
    messages = ex["messages"]

# 3. CLI: materialize any filtered slice into standalone self-contained JSONL/JSONL.GZ
# python3 hyperlean/data/loader.py --split train --mode cpt --multihop-only --limit 10000 --out /tmp/sample_cpt.jsonl
```

## Dual Open-Source Hypergraph Releases (`hypergraph_release/`)

Both versions use pure `decl_id` + `repo/commit/byte` indexing (zero copied Lean source code; >100MB `.tsv.gz` archives are gitignored and hosted via external mirrors):

1. **`hypergraph_release/hypergraph_train_only/edges_train_only.tsv.gz`** *(Strictly Leak-Free Training Hypergraph)*
   - Nodes: `train.jsonl.gz` (`15,908,819` train-only declarations)
   - Edges: **32,073,837** directed `(consumer_decl_id, premise_decl_id, resolution_tier)` edges (`29,108,529` local-file, `2,965,308` imported-module) where **both endpoints are strictly in `train`** (zero `val`/`test`/`open_conjectures` nodes, zero cross-split edges). Safe for CPT, SFT, and agentic RL tool retrieval.
2. **`hypergraph_release/hypergraph_full/edges_full.tsv.gz`** *(Complete Multi-Corpus Hypergraph)*
   - Nodes: `train.jsonl.gz` + `val.jsonl.gz` + `test.jsonl.gz` + `open_conjectures.jsonl` (`17,243,506` declarations across 72 builds, including `synsis/CanonLeanBridge`)
   - Edges: **35,027,709** internal declaration-to-declaration proof hyperedges (`31,484,988` local-file, `3,542,721` imported-module).

## HyperLean `v1` Retrieval Companion & Benchmark Results

To pair the multi-corpus hypergraph with frontier reasoning provers at inference time, [`synsis/hyperlean`](https://github.com/synsis/hyperlean) builds two deterministic derived SQLite indices directly from `hypergraph_v1.sqlite` (gitignored >100MB):

1. **Canonical Name Index (`lean_names_v1.sqlite`, 1.19 GB, 17,243,506 rows)** — Built by `hyperlean/eval/canonical_names.py` (`names(family, did)`). Maps identifier families across namespaces with order-independent bag-of-subwords Jaccard fallback (`subword_hits`).
2. **Multi-View $\alpha$-Normalized Statement Index (`lean_statements_v1.sqlite`, 606.7 MB, 2,999,249 statements → 5,669,933 canonical views)** — Built by `hyperlean/eval/statement_search.py` (`statements(did, full_key, goal_key)` + `statement_views(key, did, kind)`). Indexes binder-canonicalized full signatures, conclusions, symmetric flips (`=`/`≠`/`↔`), inequality flips (`≥`/`>` ↔ `≤`/`<`), `↔` `.mp`/`.mpr` views, coercion-stripped and `∀`-peeled views, paired with:
   - Math-symbol & short-operator hypergraph tagging + transitive upstream `file_imports` DAG visibility (`proof_search.py`);
   - Relaxed conclusion-skeleton FTS retrieval (`skeleton_retrieve`) and visibility-verified 1-line proof sketches (`proof_hint`);
   - Environment-scoped `mathlib_lemma` search across all non-compiler imported modules (`Mathlib`, `Init`, `Std`, and upstream project modules, with `GUIDED_LIBRARY_DONE` sentinel in `guided_search.py`);
   - Compiler-error-guarded mid-proof Lean 4 `v4.36.0` subgoal probing (`search_subgoal` via `statement_probe.lean` with automatic `intros` for `∀`-goals) and decoupled lightweight retrieval turns.

### 0-LLM Statement-Probe Audit (`val_balanced_1000` + `test_balanced_1000`, $n = 2{,}000$)
- **2,000 / 2,000** completed probes; **1,781 / 2,000 (89.1%)** returned at least one Lean-applicable candidate (`881/1,000` val, `900/1,000` test); **74 / 2,000 (3.7%)** solved directly by single-step `apply <;> assumption` with zero LLM calls (`62` local-file, `12` library).

### Verified Frontier Evaluation on `test_balanced_1000.jsonl` (Lean 4 `v4.36.0`, Zero-Timeout)

| Model | Mode | Overall `pass@1` | Easy (`n=346`) | Medium (`n=356`) | Hard (`n=298`) | Ref. `pass@4` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `DeepSeek-V4.1-Flash` | Bare (Whole-Proof) | 63.68% | 82.44% | 69.66% | 34.73% | 78.90% |
| `Kimi K3.1` | Bare (Whole-Proof) | 74.45% | 89.60% | 78.37% | 52.18% | 86.00% |
| `Kimi K3.1` | Interactive Lean (No Retrieval) | 93.80% (938/1,000) | 99.13% | 96.63% | 84.23% (251/298) | — |
| `Kimi K3.1` | **HyperLean `v1` Subgoal Retrieval** | **97.30% (973/1,000)** | **99.42%** | **98.60%** | **93.29% (278/298)** | — |

> **Paired Comparison vs. Interactive Lean (No Retrieval):** **+3.50 pp** overall (`42` wins vs. `7` losses, exact two-sided McNemar $p = 3.63 \times 10^{-7}$, paired union `98.00%`), **+9.06 pp** on Hard (`33` wins vs. `6` losses, $p = 1.43 \times 10^{-5}$, 9/10 Hard domains won), fewer mean turns (`3.11` vs. `3.24`), `31.1%` fewer Lean probe calls (`1,387` vs. `2,013`), `117/140` (`83.6%`) bare 0/4 failures rescued, and `0/612` (`0.0%`) bare 4/4 passes lost.

> **Known Benchmark Errata (`test_balanced_1000.jsonl`):** Four records (`decl_id`s `2740589`, `3377605`, `1665808`, `1665812`) exhibit upstream `short_name` vs. declaration-header mismatches (`WRONG_NAME`) and fail 4/4 in bare mode as well as retrieval mode. They are preserved untouched to keep benchmark hashes and cross-model comparisons strictly reproducible.

## CPT & RL Dynamic Training Recipes

- **Full-Corpus CPT** (stream all clean `train` declarations, or include tagged `partial_sorry_or_axiom` for pretraining):
  ```bash
  python3 hyperlean/data/loader.py --split train --mode cpt \
    --proof-status verified_proof clean_source_proof \
    --out /path/to/hyperlean_cpt_train.jsonl.gz
  ```
- **50/50 Agentic Hypergraph-GRPO (RL)**:
  - Verified train-only RL index: `rl_train_pool_index.jsonl` (416 Lean 4 `v4.36.0` kernel-pre-verified multi-hop problems across 11 domains).
  - Use `hypergraph_release/hypergraph_train_only/` as the leak-free retrieval graph and `hyperlean/rl/train_hypergraph_grpo.py` for 50/50 tool/bare GRPO training.
- **Inference Evaluation**: See [`synsis/hyperlean`](https://github.com/synsis/hyperlean) (`hyperlean/eval/eval_api_hypergraph.py`) for reproducing the `test_balanced_1000.jsonl` evaluation and ablations.
