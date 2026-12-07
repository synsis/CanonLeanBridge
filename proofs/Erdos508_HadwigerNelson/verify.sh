#!/usr/bin/env bash
set -euo pipefail

UPSTREAM_SHA="231fff3d84657fd4e36282e32c099d048bbe6b68"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="$SCRIPT_DIR/_upstream/oai_plane_coloring"

if [ ! -d "$WORK_DIR/OAI/Geometry/PlaneColoring" ]; then
  mkdir -p "$WORK_DIR/OAI/Geometry" "$WORK_DIR/OAI/Analysis" "$WORK_DIR/OAI/MeasureTheory"
  git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$SCRIPT_DIR/_upstream/repo"
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout init --cone
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout set \
    lean/OAI/Geometry/PlaneColoring \
    lean/OAI/Analysis/PlaneSpectrum \
    lean/OAI/MeasureTheory/CompactFactors
  git -C "$SCRIPT_DIR/_upstream/repo" checkout "$UPSTREAM_SHA"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/Geometry/PlaneColoring" "$WORK_DIR/OAI/Geometry/"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/Analysis/PlaneSpectrum" "$WORK_DIR/OAI/Analysis/"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/MeasureTheory/CompactFactors" "$WORK_DIR/OAI/MeasureTheory/"
  rm -rf "$SCRIPT_DIR/_upstream/repo"
fi

cp "$SCRIPT_DIR/lean-toolchain" "$WORK_DIR/lean-toolchain"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK_DIR/lakefile.toml"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK_DIR/lake-manifest.json"

cd "$WORK_DIR"
lake exe cache get
lake build OAI.Geometry.PlaneColoring.Five
lake env lean "$SCRIPT_DIR/Bridge_Erdos508_HadwigerNelsonAtLeastFive.lean"
