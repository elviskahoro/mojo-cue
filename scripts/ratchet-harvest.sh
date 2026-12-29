#!/usr/bin/env bash
# One harness process per ratchet path; stdout = paths still failing (sorted).
# PASS / TIMEOUT / CRASH lines go to stderr.
set -euo pipefail
cd "$(dirname "$0")/.."
BIN="${BIN:-/tmp/test_upstream_bin}"
LIST="${1:-tests/testdata/upstream-failures.txt}"
PER="${UPSTREAM_TIMEOUT:-45}"
PAR="${PARALLEL:-1}"
export PATH="${HOME}/.pixi/bin:${PATH}"

if [ ! -x "$BIN" ]; then
    pixi run mojo build -I . tests/test_upstream.mojo -o "$BIN" >/tmp/ratchet-harvest-build.log 2>&1
fi

run_one() {
    local rel="$1"
    local out
    out=$(mktemp)
    printf '%s\n' "$rel" >tests/testdata/upstream-filter.txt
    local code=0
    timeout "$PER" "$BIN" >"$out" 2>&1 || code=$?
    local verdict
    verdict=$(grep '^FILTER ' "$out" | awk '{print $3}' | head -n1 || true)
    if [ "$code" -eq 124 ]; then
        echo "TIMEOUT $rel" >&2
        echo "$rel"
    elif grep -q 'Assert Error\|Illegal instruction\|Killed' "$out" 2>/dev/null; then
        echo "CRASH $rel" >&2
        echo "$rel"
    elif [ "${verdict%%:*}" = "pass" ]; then
        echo "PASS $rel" >&2
    else
        echo "$rel"
    fi
    rm -f "$out"
}
export BIN PER
export -f run_one

trap 'git checkout -- tests/testdata/upstream-filter.txt 2>/dev/null || true' EXIT

mapfile -t CASES < <(grep -v '^[[:space:]]*$' "$LIST")
STILL=$(mktemp)
if [ "$PAR" -gt 1 ] && command -v xargs >/dev/null 2>&1; then
    printf '%s\n' "${CASES[@]}" | xargs -P "$PAR" -I{} bash -c 'run_one "$@"' _ {} >"$STILL"
else
    : >"$STILL"
    for rel in "${CASES[@]}"; do
        run_one "$rel" >>"$STILL"
    done
fi
sort -u "$STILL"
echo "HARVEST cases=${#CASES[@]} still=$(sort -u "$STILL" | wc -l | tr -d ' ')" >&2
rm -f "$STILL"