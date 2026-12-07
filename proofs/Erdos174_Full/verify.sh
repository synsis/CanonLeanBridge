#!/usr/bin/env bash
set -euo pipefail
# Reproducible verification script for Bridge_Erdos174_Full.lean
# Requires Lean v4.34.1 (elan) and a built copy of openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68
OAI_WORK="${OAI_WORK:-./oai_work}"
if [ ! -d "$OAI_WORK" ]; then
  git clone https://github.com/openai/math "$OAI_WORK"
  git -C "$OAI_WORK" checkout 231fff3d84657fd4e36282e32c099d048bbe6b68
fi
cd "$OAI_WORK/lean"
lake exe cache get || true
lake build OAI.Combinatorics.EuclideanRamsey.Spherical
lake env lean "$(realpath ../../Bridge_Erdos174_Full.lean)"
