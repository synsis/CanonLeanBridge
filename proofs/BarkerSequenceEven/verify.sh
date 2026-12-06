#!/usr/bin/env bash
set -euo pipefail

UPSTREAM_SHA="231fff3d84657fd4e36282e32c099d048bbe6b68"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="$SCRIPT_DIR/_upstream/oai_barker"

if [ ! -d "$WORK_DIR/OAI/LinearAlgebra/Barker" ]; then
  mkdir -p "$WORK_DIR/OAI/LinearAlgebra"
  git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$SCRIPT_DIR/_upstream/repo"
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout init --cone
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout set \
    lean/OAI/LinearAlgebra/Barker \
    lean/OAI/LinearAlgebra/CirculantHadamard
  git -C "$SCRIPT_DIR/_upstream/repo" checkout "$UPSTREAM_SHA"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/LinearAlgebra/Barker" "$WORK_DIR/OAI/LinearAlgebra/"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/LinearAlgebra/CirculantHadamard" "$WORK_DIR/OAI/LinearAlgebra/"
  rm -rf "$SCRIPT_DIR/_upstream/repo"
fi

cp "$SCRIPT_DIR/lean-toolchain" "$WORK_DIR/lean-toolchain"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK_DIR/lakefile.toml"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK_DIR/lake-manifest.json"

cd "$WORK_DIR"
lake exe cache get
lake build OAI.LinearAlgebra.Barker.Main
lake env lean "$SCRIPT_DIR/Bridge_BarkerSequenceEven.lean"
