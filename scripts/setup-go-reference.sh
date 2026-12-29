#!/usr/bin/env bash
# Shallow clone of github.com/cue-lang/cue for parity work. Not a submodule;
# re-run to refresh. See docs/go-ref.md and AGENTS.md.
set -euo pipefail
cd "$(dirname "$0")/.."
REF="${CUE_GO_REF:-master}"
DIR=third_party/cue
if [ -d "$DIR/.git" ]; then
  echo "Updating $DIR (ref=$REF) ..."
  git -C "$DIR" fetch --depth 1 origin "$REF"
  git -C "$DIR" checkout FETCH_HEAD
else
  mkdir -p third_party
  echo "Cloning cue-lang/cue into $DIR (depth=1, ref=$REF) ..."
  git clone --depth 1 --branch "$REF" https://github.com/cue-lang/cue.git "$DIR"
fi
echo "Go reference ready: $(git -C "$DIR" rev-parse --short HEAD) at $DIR"