#!/usr/bin/env bash
# Run specific upstream txtar cases (ratchet workflow). One harness process,
# multiple cases per invocation. Does not touch upstream-failures.txt.
#
# Usage:
#   scripts/upstream-case.sh builtins/isconcrete.txtar
#   scripts/upstream-case.sh -f tests/testdata/upstream-failures.txt  # ratchet list
#   scripts/upstream-case.sh --failures   # same, from default failures file
#   scripts/upstream-case.sh -v builtins/error.txtar    # dump values even on pass
#   UPSTREAM_TIMEOUT=60 scripts/upstream-case.sh cycle/issue306.txtar
#
# Full corpus / CI shards: pixi run test (scripts/test.sh).
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=/tmp/test_upstream_bin
FILTER=tests/testdata/upstream-filter.txt
VERBOSE_MARK=tests/testdata/upstream-filter.verbose
FAILURES=tests/testdata/upstream-failures.txt
PER_CASE="${UPSTREAM_TIMEOUT:-120}"
REBUILD=1
VERBOSE=0

usage() {
    sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'
}

FAILURES_MODE=0
while getopts "vnht:f:" opt; do
    case "$opt" in
        v) VERBOSE=1 ;;
        n) REBUILD=0 ;;
        t) PER_CASE="$OPTARG" ;;
        f) CASE_FILE="$OPTARG" ;;
        h) usage; exit 0 ;;
        *) usage; exit 1 ;;
    esac
done
shift $((OPTIND - 1))

if [ -n "${CASE_FILE:-}" ]; then
    mapfile -t CASES < <(grep -v '^[[:space:]]*$' "$CASE_FILE")
elif [ "$#" -ge 1 ] && [ "$1" = "--failures" ]; then
    FAILURES_MODE=1
    mapfile -t CASES < <(grep -v '^[[:space:]]*$' tests/testdata/upstream-failures.txt)
elif [ "$#" -lt 1 ]; then
    usage
    exit 1
else
    CASES=("$@")
fi

if [ "${#CASES[@]}" -lt 1 ]; then
    echo "ERROR: no cases to run"
    exit 1
fi

out=$(mktemp)
cleanup() {
    rm -f "$VERBOSE_MARK" "$out"
    if git rev-parse --is-inside-work-tree >/dev/null 2>&1 \
        && git ls-files --error-unmatch "$FILTER" >/dev/null 2>&1; then
        git checkout -- "$FILTER" 2>/dev/null || true
    else
        rm -f "$FILTER"
    fi
}
trap cleanup EXIT

printf '%s\n' "${CASES[@]}" >"$FILTER"
if [ "$VERBOSE" -eq 1 ]; then
    : >"$VERBOSE_MARK"
fi

if [ "$REBUILD" -eq 1 ]; then
    if ! pixi run mojo build -I . tests/test_upstream.mojo -o "$BIN" >/tmp/upstream-case-build.log 2>&1; then
        echo "ERROR: harness build failed"
        cat /tmp/upstream-case-build.log
        exit 1
    fi
elif [ ! -x "$BIN" ]; then
    echo "ERROR: missing $BIN (drop -n to build)"
    exit 1
fi

budget=$((PER_CASE * ${#CASES[@]}))

htimeout=0
timeout "$budget" "$BIN" >"$out" 2>&1 || htimeout=$?
if [ "$htimeout" -ne 0 ]; then
    code=$htimeout
    if [ "$code" -eq 124 ]; then
        echo "TIMEOUT after ${budget}s ($# case(s), ${PER_CASE}s each)"
        tail -20 "$out" || true
        exit 124
    fi
    echo "ERROR: harness exited $code"
    tail -40 "$out" || true
    exit "$code"
fi

fail=0
while IFS= read -r line; do
    rel=$(printf '%s' "$line" | awk '{print $2}')
    verdict=$(printf '%s' "$line" | cut -d' ' -f3-)
    vkind=${verdict%%:*}
    echo "$line"
    if [ "$vkind" = "pass" ]; then
        if grep -qx "$rel" "$FAILURES" 2>/dev/null; then
            echo "HINT: $rel passes — remove from tests/testdata/upstream-failures.txt"
            fail=1
        fi
    elif [ "$vkind" = "skip" ]; then
        if grep -qx "$rel" "$FAILURES" 2>/dev/null; then
            echo "HINT: $rel skipped but is ratcheted — update failures list or implement"
            fail=1
        fi
    else
        if ! grep -qx "$rel" "$FAILURES" 2>/dev/null; then
            echo "HINT: $rel fails — add to upstream-failures.txt if not fixed yet"
            fail=1
        fi
    fi
done < <(grep '^FILTER ' "$out" || true)

if [ "$(grep -c '^FILTER ' "$out" || true)" -ne "${#CASES[@]}" ]; then
    echo "ERROR: expected ${#CASES[@]} FILTER line(s), got $(grep -c '^FILTER ' "$out" || true)"
    grep -E '^(CASE |FILTER |fail:)' "$out" | tail -30 || tail -30 "$out"
    exit 1
fi

exit "$fail"