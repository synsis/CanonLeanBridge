#!/usr/bin/env bash
set -euo pipefail

UPSTREAM_SHA="231fff3d84657fd4e36282e32c099d048bbe6b68"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="$SCRIPT_DIR/_upstream/oai_erdos802"

if [ ! -d "$WORK_DIR/OAI/Combinatorics/CliqueFree" ]; then
  mkdir -p "$WORK_DIR/OAI/Combinatorics"
  git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$SCRIPT_DIR/_upstream/repo"
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout init --cone
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout set lean/OAI/Combinatorics/CliqueFree
  git -C "$SCRIPT_DIR/_upstream/repo" checkout "$UPSTREAM_SHA"
  mv "$SCRIPT_DIR/_upstream/repo/lean/OAI/Combinatorics/CliqueFree" "$WORK_DIR/OAI/Combinatorics/"
  rm -rf "$SCRIPT_DIR/_upstream/repo"
fi

cp "$SCRIPT_DIR/lean-toolchain" "$WORK_DIR/lean-toolchain"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK_DIR/lakefile.toml"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK_DIR/lake-manifest.json"

cd "$WORK_DIR"
lake exe cache get
lake build OAI.Combinatorics.CliqueFree.Main
lake env lean "$SCRIPT_DIR/Bridge_Erdos802.lean"
lake env lean "$SCRIPT_DIR/Bridge_Erdos802_Alon.lean"
