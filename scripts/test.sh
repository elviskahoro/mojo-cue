#!/usr/bin/env bash
# Run tests/test_*.mojo with `mojo run`; package root (cue/) is on the include path.
# test_upstream.mojo is built once and sharded by corpus category (one process
# per category) because a single process over the whole corpus grows memory
# until OOM. CI runs shards as parallel RWX tasks via UPSTREAM_CATS.
#   SKIP_UPSTREAM=1   local suites only
#   SKIP_LOCAL=1      upstream shards only
#   UPSTREAM_CATS="cycle eval"   restrict shards to these categories
set -uo pipefail
shopt -s nullglob
fail=0

run_upstream() {
    local f=tests/test_upstream.mojo
    local failures=tests/testdata/upstream-failures.txt
    local manifest=tests/testdata/upstream/manifest.txt
    local bin=/tmp/test_upstream_bin
    if ! mojo build -I . "$f" -o "$bin" 2>/tmp/upstream-build.log; then
        echo "ERROR: harness build failed"
        cat /tmp/upstream-build.log
        return 1
    fi
    local cats="${UPSTREAM_CATS:-$(sed 's|/.*||' "$manifest" | sort -u)}"
    local filter=tests/testdata/upstream-filter.txt
    for cat in $cats; do
        grep "^$cat/" "$manifest" > "$filter"
        local expected_cat
        expected_cat=$(grep -c "^$cat/" "$manifest")
        local verdicts
        verdicts=$(mktemp)
        timeout 1200 "$bin" 2>&1 | grep '^FILTER ' > "$verdicts" || true
        local total=0
        while IFS= read -r line; do
            total=$((total + 1))
            local rel verdict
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
        rm -f "$verdicts"
        echo "SHARD-DONE $cat $total/$expected_cat cases"
        if [ "$total" != "$expected_cat" ]; then
            echo "ERROR: shard $cat reported $total/$expected_cat cases (crash or timeout?)"
            comm -23 <(grep "^$cat/" "$manifest" | sort) \
                <(awk '{print $2}' "$verdicts" | sort) | sed 's/^/MISSING /'
            fail=1
        fi
    done
    rm -f "$filter"
}

if [ "${SKIP_LOCAL:-}" != "1" ]; then
    for f in tests/test_*.mojo; do
        if [ "$f" = "tests/test_upstream.mojo" ]; then
            continue
        fi
        echo "== $f"
        mojo run -I . "$f" || fail=1
    done
fi

if [ "${SKIP_UPSTREAM:-}" = "1" ]; then
    want=$(sed 's|/.*||' tests/testdata/upstream/manifest.txt | sort -u)
    have=$(cat scripts/upstream-cats.txt)
    if [ "$want" != "$have" ]; then
        echo "ERROR: scripts/upstream-cats.txt out of sync with manifest categories"
        fail=1
    fi
    for c in $have; do
        if ! grep -q "UPSTREAM_CATS=\"[^\"]*\\<$c\\>" .rwx/monorepo-ci.yml; then
            echo "ERROR: category $c has no upstream CI task in .rwx/monorepo-ci.yml"
            fail=1
        fi
    done
fi

if [ "${SKIP_UPSTREAM:-}" != "1" ]; then
    echo "== tests/test_upstream.mojo"
    run_upstream || fail=1
fi

exit $fail
