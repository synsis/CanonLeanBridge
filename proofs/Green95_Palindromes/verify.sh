#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./fp2016_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2016 "$FP_WORK"
  git -C "$FP_WORK" checkout 3d3df5b
  git -C "$FP_WORK" sparse-checkout set arxiv/1602.06208
fi
cd "$FP_WORK/arxiv/1602.06208"
lake exe cache get || true
lake build
lake env lean "$(realpath ../../../Bridge_Green95.lean)"
