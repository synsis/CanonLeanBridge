#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./fp2023_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2023 "$FP_WORK"
  git -C "$FP_WORK" sparse-checkout set arxiv/2303.02611
fi
cd "$FP_WORK/arxiv/2303.02611"
lake exe cache get || true
lake build
lake env lean "$(realpath ../../../Bridge_OneTwoThreeConjecture.lean)"
