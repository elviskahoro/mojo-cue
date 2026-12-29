# Agent instructions (mojo-cue)

## Mission

Drive **full upstream CUE parity**: `tests/testdata/upstream-failures.txt` must reach **zero**, with no unexpected passes/fails vs `tests/testdata/upstream/manifest.txt`. Implementation is **pure Mojo** (`cue/`); behavior is defined by **Go CUE** (`github.com/cue-lang/cue`), not by improvising until a txtar happens to pass.

## Required: Go reference checkout

Before parity work, ensure the Go tree exists:

```bash
./scripts/setup-go-reference.sh
```

- Location: **`third_party/cue/`** (gitignored; see `third_party/README.md`).
- Pin when a case’s `cue.mod` pins a language version: `CUE_GO_REF=v0.17.0 ./scripts/setup-go-reference.sh`.
- Details, package map, and commands: **`docs/go-ref.md`**.

If `third_party/cue` is missing, **stop and run the script** instead of guessing.

## How to fix a failing upstream case (mandatory workflow)

**Wrong:** edit `cue/eval.mojo` / `cue/value.mojo` in a loop, run huge shards, infer semantics from printed values.

**Right:**

1. Take **one** path from `upstream-failures.txt` (in order unless told otherwise).
2. Read `tests/testdata/upstream/<path>` and note issue links / expected `out/errors.txt`.
3. In **`third_party/cue`**, find the **same txtar** or issue (see `docs/go-ref.md`).
4. Read the **Go code** that implements that behavior (adt closedness, embed, comprehensions, disjunctions, etc.).
5. Write down the **invariant** Go enforces (one sentence).
6. Implement the **smallest** Mojo change that preserves that invariant (**port**, don’t bolt on harness-only branches — match Go adt/unify/validator behavior and `pkg/*` semantics).
7. Verify with **`scripts/upstream-case.sh`** on that file (+ a few regression txtars if eval core changed).
8. Remove the path from `upstream-failures.txt` when it passes; commit with a message that mentions the behavior, not only the filename.

Full corpus / CI shards: `SKIP_LOCAL=1 pixi run test` — use after ratchet is near zero or you changed widely shared eval paths.

## Agent bootstrap (deterministic context)

```bash
./scripts/agent-context.sh
rwx run .rwx/agent-context.yml --wait   # artifact: agent-context/brief.md
```

See **`docs/agent-context.md`** and **`skills/mojo-cue-upstream-parity/SKILL.md`**.

## Fast testing

| Task | Command |
|------|---------|
| Single case | `pixi run upstream-case -- path/to.txtar` or `scripts/upstream-case.sh path/to.txtar` |
| Several cases | `scripts/upstream-case.sh a.txtar b.txtar` |
| Ratchet list | `scripts/upstream-case.sh -f tests/testdata/upstream-failures.txt` |
| Skip rebuild | `scripts/upstream-case.sh -n …` (after one `mojo build` of `tests/test_upstream.mojo`) |

Do **not** rely on full `scripts/test.sh` for every iteration (per-file timeouts × hundreds of cases = hours).

## Hygiene

- **Do not commit:** dirty `tests/testdata/upstream-filter.txt` (harness uses it temporarily; `upstream-case.sh` restores tracked filter), `upstream-progress.txt`.
- **Ratchet:** only remove a line from `upstream-failures.txt` when that case **passes** `upstream-case.sh`.
- Regressions after eval changes: e.g. `references/let.txtar`, `builtins/closeall.txtar`, `comprehensions/issue436.txtar`, `builtins/isconcrete.txtar` (see recent commits).

## Where code lives

| Area | Mojo |
|------|------|
| Eval, comprehensions, if/for, fixpoint | `cue/eval.mojo` |
| Unify, validate, export, closed | `cue/value.mojo` |
| Parser / lexer | `cue/parser.mojo`, `cue/lexer.mojo` |
| Builtins | `cue/stdlib.mojo` |
| Upstream harness | `tests/test_upstream.mojo` |
| Corpus + ratchet | `tests/testdata/upstream/`, `upstream-failures.txt` |

Go ↔ Mojo map and grep hints: **`docs/go-ref.md`**.

## Commits / PRs

Follow user rules on git (only commit when asked unless workspace owner authorized parity pushes). PR body: what invariant was ported from Go, test plan = `upstream-case.sh` paths touched.

## Anti-patterns (explicit)

- Trial-and-error parity without opening `third_party/cue`.
- Large refactors unrelated to the txtar at hand.
- Adding harness-only hacks instead of fixing eval semantics.
- Running entire `UPSTREAM_CATS` shards while debugging a single file.
- Leaving `upstream-failures.txt` out of sync with reality (unexpected pass/fail in harness).