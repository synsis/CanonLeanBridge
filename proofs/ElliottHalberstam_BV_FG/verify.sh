#!/usr/bin/env bash
set -euo pipefail
FP_WORK="${FP_WORK:-./paperlib_work}"
if [ ! -d "$FP_WORK" ]; then
  git clone https://github.com/google-deepmind/formal-papers "$FP_WORK"
  git -C "$FP_WORK" checkout 73c76b4ba5589d4214cc55baeacc7d3984d29c86
fi
cd "$FP_WORK"
lake exe cache get || true
lake build PaperLib.NumberTheory.Sieve.BombieriVinogradovLi PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
lake env lean "$(realpath ../Bridge_ElliottHalberstam.lean)"
