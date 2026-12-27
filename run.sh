#!/usr/bin/env bash
# Build and smoke-test mojo-cue with a local Mojo toolchain.
set -euo pipefail
cd "$(dirname "$0")"
MOJO_BIN="${MOJO_BIN:-$(command -v mojo || true)}"
if [[ -z "${MOJO_BIN}" ]]; then
  echo "Install Mojo or set MOJO_BIN to the mojo executable" >&2
  exit 1
fi
"${MOJO_BIN}" --version
"${MOJO_BIN}" build main.mojo
./main