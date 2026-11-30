#!/usr/bin/env bash
# Kernel-check Pebbling.lemke_square_le_94 with Lean 4.33.1 (see lean-toolchain).
set -euo pipefail
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
  echo "Install Lean 4.33.1 with elan so that 'lake' is on PATH." >&2
  exit 1
fi
exec lake build
