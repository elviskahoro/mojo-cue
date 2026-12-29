#!/usr/bin/env bash
# Dagger entrypoint for agent-context. When a Dagger engine is available,
# this can be extended to run inside a container; today it delegates to the
# same shell script as RWX (single source of truth).
#
# Usage (from repo root):
#   ./dagger/dagger.sh agent-context [out-dir]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${2:-$ROOT/.context/agent-bootstrap-dagger}"
CMD="${1:-agent-context}"

if [ "$CMD" != "agent-context" ]; then
    echo "usage: $0 agent-context [out-dir]" >&2
    exit 1
fi

mkdir -p "$OUT"
export PATH="${PATH:-}:$HOME/.pixi/bin"
OUT_DIR="$OUT" ./scripts/agent-context.sh
echo "dagger shim wrote $OUT/brief.md"