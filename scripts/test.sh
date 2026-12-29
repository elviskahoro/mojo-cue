#!/usr/bin/env bash
# Run tests/test_*.mojo with `mojo run`; package root (cue/) is on the include path.
# Ratchet / debug specific txtar cases: scripts/upstream-case.sh <relpaths...>
# (one process, no full category sweep). Full corpus: this script with
# SKIP_LOCAL=1.
# test_upstream.mojo is built once and sharded by corpus category (one process
# per file within each category) because a single process over the whole
# corpus grows memory until OOM. CI runs shards as parallel RWX tasks via
# UPSTREAM_CATS.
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
    # Per-file processes: a segfault/OOM/hang in one case (e.g.
    # export/issue2119 self-referential let) must not take down the
    # shard's remaining verdicts. 120s per file caps pathological cases.
    for cat in $cats; do
        local expected_cat total=0
        expected_cat=$(grep -c "^$cat/" "$manifest")
        while IFS= read -r rel; do
            printf '%s\n' "$rel" > "$filter"
            local line
            line=$(timeout 120 "$bin" 2>/dev/null | grep '^FILTER ' || true)
            if [ -z "$line" ]; then
                total=$((total + 1))
                if grep -qx "$rel" "$failures" 2>/dev/null; then
                    echo "EXPECTED CRASH/TIMEOUT (ratcheted) $rel"
                else
                    echo "CRASH/TIMEOUT $rel"
                    fail=1
                fi
                continue
            fi
            total=$((total + 1))
            local verdict
            verdict=$(printf '%s' "$line" | cut -d' ' -f3-)
            if [ "${verdict%%:*}" = "skip" ]; then
                if grep -qx "$rel" "$failures" 2>/dev/null; then
                    echo "UNEXPECTED SKIP (remove from failures list) $rel"
                    fail=1
                fi
            elif [ "${verdict%%:*}" = "pass" ]; then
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
        done < <(grep "^$cat/" "$manifest")
        echo "SHARD-DONE $cat $total/$expected_cat cases"
        if [ "$total" != "$expected_cat" ]; then
            echo "ERROR: shard $cat reported $total/$expected_cat cases"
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
    have=$(sort -u scripts/upstream-cats.txt)
    if [ "$want" != "$have" ]; then
        echo "ERROR: scripts/upstream-cats.txt out of sync with manifest categories"
        diff <(printf '%s\n' "$want") <(printf '%s\n' "$have") || true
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
