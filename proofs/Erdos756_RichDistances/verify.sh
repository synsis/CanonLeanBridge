#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./fp2024_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2024 "$FP_WORK"
  git -C "$FP_WORK" checkout f542402
  git -C "$FP_WORK" sparse-checkout set arxiv/2407.01174
fi
cd "$FP_WORK/arxiv/2407.01174"
lake exe cache get || true
lake build
lake env lean "$(realpath ../../../Bridge_Erdos756.lean)"
