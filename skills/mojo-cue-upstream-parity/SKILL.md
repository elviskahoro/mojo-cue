# mojo-cue upstream parity (Go-first)

Use when driving `tests/testdata/upstream-failures.txt` to zero on **elviskahoro/mojo-cue**.

## Bootstrap (deterministic)

```bash
./scripts/agent-context.sh --out-dir .context/agent-bootstrap
# or cloud:
rwx run .rwx/agent-context.yml --wait
```

Read `brief.md` and `context.json` before editing eval code.

## Non-negotiable

1. Read `AGENTS.md` and `docs/go-ref.md`.
2. `./scripts/setup-go-reference.sh` — implement against `third_party/cue`, not Mojo dumps alone.
3. One ratchet path per fix; verify with `scripts/upstream-case.sh <path>`.
4. Remove the path from `upstream-failures.txt` only when the case **passes**.
5. Do not commit `upstream-filter.txt` hacks or `upstream-progress.txt`.

## Per-case workflow

| Step | Action |
|------|--------|
| 1 | Pop path from `upstream-failures.txt` (or `TARGET=… ./scripts/agent-context.sh`) |
| 2 | Read `tests/testdata/upstream/<path>` |
| 3 | Same txtar under `third_party/cue/cue/testdata/` |
| 4 | Read Go `internal/core/adt` (and grep issue id / error text) |
| 5 | One-sentence **Go invariant** |
| 6 | Minimal change in `cue/eval.mojo` / `cue/value.mojo` / parser / stdlib |
| 7 | `scripts/upstream-case.sh <path>` + regression battery if eval core changed |
| 8 | Ratchet, commit message cites invariant |

## Regression battery

```bash
scripts/upstream-case.sh references/let.txtar
scripts/upstream-case.sh builtins/closeall.txtar
scripts/upstream-case.sh comprehensions/issue436.txtar
scripts/upstream-case.sh builtins/isconcrete.txtar
scripts/upstream-case.sh comprehensions/closed.txtar
```

## Code map

| Concern | Mojo |
|---------|------|
| Eval, comprehensions, fixpoint | `cue/eval.mojo` |
| Unify, closed, export | `cue/value.mojo` |
| Harness | `tests/test_upstream.mojo` |

Track: [GitHub issue #3](https://github.com/elviskahoro/mojo-cue/issues/3).