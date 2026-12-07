#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./fp2022_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2022 "$FP_WORK"
  git -C "$FP_WORK" checkout 52d0e0d
  git -C "$FP_WORK" sparse-checkout set arxiv/2212.12500
fi
cd "$FP_WORK/arxiv/2212.12500"
lake exe cache get || true
lake build
lake env lean "$(realpath ../../../Bridge_Constant6a.lean)"
