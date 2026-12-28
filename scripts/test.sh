#!/usr/bin/env bash
# Run tests/test_*.mojo with `mojo run`; package root (cue/) is on the include path.
# test_upstream.mojo is sharded by corpus category (one process per category)
# because a single process over the whole corpus grows memory until OOM.
set -uo pipefail
shopt -s nullglob
fail=0
for f in tests/test_*.mojo; do
    echo "== $f"
    if [ "$f" = "tests/test_upstream.mojo" ]; then
        filter=tests/testdata/upstream-filter.txt
        failures=tests/testdata/upstream-failures.txt
        manifest=tests/testdata/upstream/manifest.txt
        verdicts=$(mktemp)
        trap 'rm -f "$filter" "$verdicts"' EXIT
        cats=$(sed 's|/.*||' "$manifest" | sort -u)
        for cat in $cats; do
            grep "^$cat/" "$manifest" > "$filter"
            mojo run -I . "$f" 2>&1 | grep '^FILTER ' >> "$verdicts" || true
        done
        rm -f "$filter"
        total=0
        while IFS= read -r line; do
            total=$((total + 1))
            rel=$(printf '%s' "$line" | awk '{print $2}')
            verdict=$(printf '%s' "$line" | cut -d' ' -f3-)
            if [ "${verdict%%:*}" = "pass" ]; then
                if grep -qx "$rel" "$failures" 2>/dev/null; then
                    echo "UNEXPECTED PASS (remove from failures list) $rel"
                    fail=1
                fi
            elif [ "${verdict%%:*}" = "fail" ]; then
                if ! grep -qx "$rel" "$failures" 2>/dev/null; then
                    echo "UNEXPECTED FAIL $rel :: $verdict"
                    fail=1
                fi
            fi
        done < "$verdicts"
        expected=$(grep -c . "$manifest")
        echo "upstream corpus sharded run done: $total/$expected cases"
        if [ "$total" != "$expected" ]; then
            echo "ERROR: harness did not report all manifest cases"
            fail=1
        fi
    else
        mojo run -I . "$f" || fail=1
    fi
done
exit $fail
