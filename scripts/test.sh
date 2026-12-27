#!/usr/bin/env bash
# Run tests/test_*.mojo with `mojo run`; package root (cue/) is on the include path.
set -uo pipefail
shopt -s nullglob
fail=0
for f in tests/test_*.mojo; do
    echo "== $f"
    mojo run -I . "$f" || fail=1
done
exit $fail
