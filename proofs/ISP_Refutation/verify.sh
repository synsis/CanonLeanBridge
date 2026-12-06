#!/usr/bin/env bash
set -euo pipefail

UPSTREAM_SHA="6bb031d7ecd6f25331359cd20e5d4333f389da9b"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="$SCRIPT_DIR/_upstream/isp-hilbert-spaces"

if [ ! -d "$WORK_DIR" ]; then
  mkdir -p "$SCRIPT_DIR/_upstream"
  git clone --filter=blob:none --no-checkout https://github.com/anthropics/formal-math.git "$SCRIPT_DIR/_upstream/repo"
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout init --cone
  git -C "$SCRIPT_DIR/_upstream/repo" sparse-checkout set isp-hilbert-spaces
  git -C "$SCRIPT_DIR/_upstream/repo" checkout "$UPSTREAM_SHA"
  mv "$SCRIPT_DIR/_upstream/repo/isp-hilbert-spaces" "$WORK_DIR"
  rm -rf "$SCRIPT_DIR/_upstream/repo"
fi

cd "$WORK_DIR"
lake exe cache get
lake build Solution
lake env lean "$SCRIPT_DIR/Bridge_ISP_Refutation.lean"
