#!/usr/bin/env bash
set -euo pipefail
OAI_WORK="${OAI_WORK:-./oai_work}"
if [ ! -d "$OAI_WORK" ]; then
  git clone https://github.com/openai/math "$OAI_WORK"
  git -C "$OAI_WORK" checkout 231fff3d84657fd4e36282e32c099d048bbe6b68
fi
cd "$OAI_WORK/lean"
lake exe cache get || true
lake build OAI.NumberTheory.TotientAsymptotic.UnconditionalMain
lake env lean "$(realpath ../../Bridge_Erdos416_TotientAsymptotic.lean)"
