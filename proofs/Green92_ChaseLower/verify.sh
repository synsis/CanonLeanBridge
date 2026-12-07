#!/usr/bin/env bash
set -euo pipefail

UPSTREAM_SHA="231fff3d84657fd4e36282e32c099d048bbe6b68"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="$SCRIPT_DIR/_upstream/oai_trace_recon"

if [ ! -d "$WORK_DIR/OAI/Probability/TraceReconstruction" ]; then
  mkdir -p "$WORK_DIR/OAI/Probability"
  git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$SCRIPT_DIR/_upstream/repo"
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout init --cone
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout set \
    lean/OAI/Probability/TraceReconstruction \
    lean/OAI/Probability/TraceReconstruction.lean
  git -C "$SCRIPT_DIR/_upstream/repo" checkout "$UPSTREAM_SHA"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/Probability/TraceReconstruction" "$WORK_DIR/OAI/Probability/"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/Probability/TraceReconstruction.lean" "$WORK_DIR/OAI/Probability/"
  rm -rf "$SCRIPT_DIR/_upstream/repo"
fi

cp "$SCRIPT_DIR/lean-toolchain" "$WORK_DIR/lean-toolchain"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK_DIR/lakefile.toml"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK_DIR/lake-manifest.json"

cd "$WORK_DIR"
lake exe cache get
lake build OAI.Probability.TraceReconstruction
lake env lean "$SCRIPT_DIR/Bridge_Green92_ChaseLower.lean"
