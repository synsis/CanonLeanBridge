#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./fp2025_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2025 "$FP_WORK"
  git -C "$FP_WORK" checkout 9723d7c6
  git -C "$FP_WORK" sparse-checkout set arxiv/2501.10333
fi
cd "$FP_WORK/arxiv/2501.10333"
lake exe cache get || true
lake build
lake env lean "$(realpath ../../../Bridge_Erdos692.lean)"
