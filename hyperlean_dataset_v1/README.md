# HyperLean Unified Tagged Dataset (`dataset_v1`)

One unified Lean 4 proof dataset + hypergraph across **72 builds / 17,243,506 declarations**, cleanly partitioned into whole-paper disjoint splits with full orthogonal tags on every record.

## Files
- `train.jsonl.gz` — Full `train` split (includes `verified_proof`, `clean_source_proof`, and explicitly tagged `partial_sorry_or_axiom`).
- `val.jsonl.gz` — Full `val` split (strictly clean; **zero** `sorry`, **zero** custom/transitive axiom taint).
- `test.jsonl.gz` — Full `test` split (strictly clean; **zero** `sorry`, **zero** custom/transitive axiom taint).
- `val_balanced_1000.jsonl` (1,000 items, 65 papers) & `test_balanced_1000.jsonl` (1,000 items, 64 papers) — 100% Lean 4 `v4.36.0` kernel-pre-verified balanced benchmarks across 10 domains & 3 difficulty tiers (`easy/medium/hard`, zero `rfl`/`sorry`, pure index-only 26-tag schema resolved locally via `loader.py`).
- `open_conjectures_unsolved.jsonl` — **1,902** true unsolved mathematical open problems (`@[category research open]` + `sorry`).
- `conjectures_math_solved_unformalized.jsonl` — **2,060** mathematically proved theorems whose Lean 4 proof is not yet formalized (`@[category research solved]` + `sorry`).
- `conjectures_math_solved_formalized.jsonl` — **139** mathematically proved theorems with complete Lean 4 proofs (`@[category research solved]`, zero `sorry`).
- `dataset_config.json` — Local path & commit mapping for zero-config source code resolution.
- `export_stats.json` & `balanced_1k_summary.json` — Exact split and stratification histograms.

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

Both versions use pure `decl_id` + `repo/commit/byte` indexing (zero copied Lean source code):

1. **`hypergraph_release/hypergraph_train_only/edges_train_only.tsv.gz`** *(Strictly Leak-Free Training Hypergraph)*
   - Nodes: `train.jsonl.gz` (`15,908,819` train-only declarations)
   - Edges: directed `(consumer_decl_id, premise_decl_id, resolution_tier)` where **both endpoints are strictly in `train`** (zero `val`/`test`/`open_conjectures` nodes, zero cross-split edges). Safe for CPT, SFT, and agentic RL tool retrieval (`grep_hypergraph` / `expand_cone`).
2. **`hypergraph_release/hypergraph_full/edges_full.tsv.gz`** *(Complete Multi-Corpus Hypergraph)*
   - Nodes: `train.jsonl.gz` + `val.jsonl.gz` + `test.jsonl.gz` + `open_conjectures_unsolved.jsonl` (`17,243,506` declarations across 72 builds, including `synsis/CanonLeanBridge` at `1f38652753f1`)
   - Edges: all declaration-to-declaration proof hyperedges across the full corpus.

## CPT & RL Dynamic Training Recipes

- **Full-Corpus CPT** (stream all clean `train` declarations, or include tagged `partial_sorry_or_axiom` for pretraining):
  ```bash
  python3 hyperlean/data/loader.py --split train --mode cpt \
    --proof-status verified_proof clean_source_proof \
    --out /path/to/hyperlean_cpt_train.jsonl.gz
  ```
- **50/50 Agentic Hypergraph-GRPO (RL)**:
  - Verified train-only RL index: `dataset_v1/rl_train_pool_index.jsonl` (416 Lean 4 `v4.36.0` kernel-pre-verified multi-hop problems across 11 domains).
  - Use `hypergraph_release/hypergraph_train_only/` as the leak-free retrieval graph and `hyperlean/rl/train_hypergraph_grpo.py` for 50/50 tool/bare GRPO training.
