#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./fp2026_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2026 "$FP_WORK"
  git -C "$FP_WORK" checkout 8cd73ceae7ea5b64c09aafdc37ce69971b5175cc
  git -C "$FP_WORK" sparse-checkout set arxiv/2604.15042
fi
cd "$FP_WORK/arxiv/2604.15042"
lake exe cache get || true
lake build
lake env lean "$(realpath ../../../Bridge_Erdos413_PartsII.lean)"
