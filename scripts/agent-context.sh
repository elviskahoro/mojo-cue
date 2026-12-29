#!/usr/bin/env bash
# Deterministic agent bootstrap for upstream CUE parity (issue #3 / AGENTS.md).
# Writes a markdown brief and JSON manifest for humans and automation.
#
# Usage:
#   ./scripts/agent-context.sh
#   ./scripts/agent-context.sh --out-dir .context/agent-bootstrap
#   TARGET=comprehensions/fields.txtar ./scripts/agent-context.sh
#   SKIP_CASE=1 ./scripts/agent-context.sh   # metadata only
set -euo pipefail
cd "$(dirname "$0")/.."

OUT_DIR="${OUT_DIR:-.context/agent-bootstrap}"
TARGET="${TARGET:-}"
SKIP_CASE="${SKIP_CASE:-0}"
SKIP_GO="${SKIP_GO:-0}"
RUN_CASE="${RUN_CASE:-1}"
PER_CASE="${UPSTREAM_TIMEOUT:-120}"

while [ $# -gt 0 ]; do
    case "$1" in
        --out-dir)
            OUT_DIR="$2"
            shift 2
            ;;
        --target)
            TARGET="$2"
            shift 2
            ;;
        --skip-case)
            SKIP_CASE=1
            shift
            ;;
        --skip-go)
            SKIP_GO=1
            shift
            ;;
        -h | --help)
            sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'
            exit 0
            ;;
        *)
            echo "Unknown argument: $1" >&2
            exit 1
            ;;
    esac
done

mkdir -p "$OUT_DIR"

FAILURES=tests/testdata/upstream-failures.txt
MANIFEST=tests/testdata/upstream/manifest.txt
BRIEF="$OUT_DIR/brief.md"
JSON="$OUT_DIR/context.json"
CASE_LOG="$OUT_DIR/head-case.log"

git_sha=$(git rev-parse HEAD 2>/dev/null || echo unknown)
git_branch=$(git rev-parse --abbrev-ref HEAD 2>/dev/null || echo unknown)
ratchet_n=$(grep -cve '^[[:space:]]*$' "$FAILURES" || true)
manifest_n=$(grep -cve '^[[:space:]]*$' "$MANIFEST" || true)

if [ -z "$TARGET" ]; then
    TARGET=$(grep -v '^[[:space:]]*$' "$FAILURES" | head -n1)
fi

issue_focus="comprehensions/fields.txtar"
if grep -qx "$issue_focus" "$FAILURES" 2>/dev/null; then
    strategic_head="$issue_focus"
else
    strategic_head="$TARGET"
fi

go_ref=missing
go_ref_sha=""
if [ "$SKIP_GO" -eq 0 ]; then
    if [ -x ./scripts/setup-go-reference.sh ]; then
        ./scripts/setup-go-reference.sh >/tmp/agent-context-go-ref.log 2>&1 || true
        if [ -d third_party/cue/.git ]; then
            go_ref=ready
            go_ref_sha=$(git -C third_party/cue rev-parse --short HEAD 2>/dev/null || echo "")
        fi
    fi
fi

go_txtar=""
if [ -n "$TARGET" ] && [ -f "tests/testdata/upstream/$TARGET" ]; then
  rel="$TARGET"
  base="${rel%.txtar}"
  base_name=$(basename "$base")
  if [ -d third_party/cue ]; then
    go_txtar=$(find third_party/cue -path "*/cue/testdata/$rel" -print 2>/dev/null | head -n1)
    if [ -z "$go_txtar" ]; then
      go_txtar=$(rg -l "$base_name" third_party/cue/cue/testdata 2>/dev/null | head -n1 || true)
    fi
  fi
fi

# Category breakdown (sorted keys for stable output)
python3 - "$FAILURES" "$OUT_DIR/ratchet-by-category.txt" <<'PY'
import sys
from collections import Counter

path, out_path = sys.argv[1], sys.argv[2]
counts: Counter[str] = Counter()
with open(path) as f:
    for line in f:
        line = line.strip()
        if not line:
            continue
        cat = line.split("/", 1)[0]
        counts[cat] += 1
lines = [f"{cat}\t{counts[cat]}" for cat in sorted(counts)]
with open(out_path, "w") as out:
    out.write("\n".join(lines) + ("\n" if lines else ""))
PY

if [ "$SKIP_CASE" -eq 0 ] && [ "$RUN_CASE" -eq 1 ] && [ -n "$TARGET" ]; then
    if command -v pixi >/dev/null 2>&1; then
        UPSTREAM_TIMEOUT="$PER_CASE" scripts/upstream-case.sh -n "$TARGET" \
            >"$CASE_LOG" 2>&1 || true
    else
        echo "pixi not in PATH; skip upstream-case (install via pixi install)" >"$CASE_LOG"
    fi
else
    echo "case run skipped" >"$CASE_LOG"
fi

case_verdict=unknown
if [ -f "$CASE_LOG" ]; then
    case_verdict=$(grep '^FILTER ' "$CASE_LOG" | awk '{print $3}' | head -n1 || echo none)
fi

ratchet_sample=$(grep -v '^[[:space:]]*$' "$FAILURES" | head -n15)

{
    echo "# mojo-cue agent bootstrap"
    echo
    echo "Generated for commit \`$git_sha\` on branch \`$git_branch\`."
    echo
    echo "## Ratchet"
    echo "- **$ratchet_n** paths in \`$FAILURES\` (manifest **$manifest_n** cases)"
    echo "- Queue head (failures file): \`$TARGET\`"
    echo "- Strategic focus (if still ratcheted): \`$strategic_head\` — embed defs / comprehensions (issue #560)"
    echo
    echo "### By category"
    echo '```'
    cat "$OUT_DIR/ratchet-by-category.txt"
    echo '```'
    echo
    echo "### First 15 ratchet paths"
    echo '```'
    echo "$ratchet_sample"
    echo '```'
    echo
    echo "## Go reference"
    echo "- Status: **$go_ref** ${go_ref_sha:+(sha \`$go_ref_sha\`)}"
    echo "- Setup: \`./scripts/setup-go-reference.sh\` (optional pin: \`CUE_GO_REF=v0.17.0\`)"
    if [ -n "$go_txtar" ]; then
        echo "- Go txtar for target: \`$go_txtar\`"
    fi
    echo
    echo "## Target case"
    echo "- Path: \`tests/testdata/upstream/$TARGET\`"
    echo "- Verify: \`scripts/upstream-case.sh $TARGET\`"
    echo "- Last verdict (this run): \`$case_verdict\`"
    echo
    echo "## Mandatory reading"
    echo "1. \`AGENTS.md\`"
    echo "2. \`docs/go-ref.md\`"
    echo "3. Txtar: \`tests/testdata/upstream/$TARGET\`"
    echo "4. Go adt code under \`third_party/cue/internal/core/adt/\`"
    echo
    echo "## Regression battery (after eval-core edits)"
    echo '```bash'
    echo "scripts/upstream-case.sh references/let.txtar"
    echo "scripts/upstream-case.sh builtins/closeall.txtar"
    echo "scripts/upstream-case.sh comprehensions/issue436.txtar"
    echo "scripts/upstream-case.sh builtins/isconcrete.txtar"
    echo "scripts/upstream-case.sh comprehensions/closed.txtar"
    echo '```'
    echo
    echo "## WIP on this workspace"
    echo "- \`comprehensions/fields.txtar\` (issue560): embed \`#User\` + \`strings.Split\` in def;"
    echo "  \`_refresh_embed_defs_on_instance\` should re-eval def fields in instance env;"
    echo "  current failure: \`eq-not-found\` — \`user.tags_map\` missing \`b\` / \`{c}\`; Split still sees \`string\` kind."
    echo
    echo "## head-case log"
    echo '```'
    head -n40 "$CASE_LOG" || true
    echo '```'
} >"$BRIEF"

GIT_SHA="$git_sha" \
GIT_BRANCH="$git_branch" \
RATCHET_N="$ratchet_n" \
MANIFEST_N="$manifest_n" \
STRATEGIC_HEAD="$strategic_head" \
GO_REF="$go_ref" \
GO_REF_SHA="$go_ref_sha" \
GO_TXTAR="$go_txtar" \
CASE_VERDICT="$case_verdict" \
BRIEF="$BRIEF" \
CASE_LOG="$CASE_LOG" \
python3 - "$JSON" "$TARGET" <<'PY'
import json
import os
import pathlib
import sys

out = pathlib.Path(sys.argv[1])
target = sys.argv[2]
payload = {
    "git_sha": os.environ["GIT_SHA"],
    "git_branch": os.environ["GIT_BRANCH"],
    "ratchet_count": int(os.environ["RATCHET_N"]),
    "manifest_count": int(os.environ["MANIFEST_N"]),
    "queue_head": target,
    "strategic_head": os.environ["STRATEGIC_HEAD"],
    "go_reference": {
        "status": os.environ["GO_REF"],
        "sha": os.environ.get("GO_REF_SHA") or None,
    },
    "go_txtar": os.environ.get("GO_TXTAR") or None,
    "head_case_verdict": os.environ["CASE_VERDICT"],
    "paths": {
        "brief_md": os.environ["BRIEF"],
        "context_json": str(out),
        "head_case_log": os.environ["CASE_LOG"],
        "failures": "tests/testdata/upstream-failures.txt",
        "agents_md": "AGENTS.md",
        "go_ref_doc": "docs/go-ref.md",
    },
    "commands": {
        "single_case": f"scripts/upstream-case.sh {target}",
        "ratchet": "scripts/upstream-case.sh -f tests/testdata/upstream-failures.txt",
        "local_tests": "SKIP_UPSTREAM=1 pixi run test",
    },
}
out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
PY

echo "Wrote $BRIEF"
echo "Wrote $JSON"
echo "Queue head: $TARGET ($case_verdict)"