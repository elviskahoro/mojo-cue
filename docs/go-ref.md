# Go CUE reference (parity)

This repo implements CUE in **pure Mojo**. Correctness is defined by **upstream Go** (`github.com/cue-lang/cue`) and the vendored txtar corpus under `tests/testdata/upstream/`. The Go tree is a **spec + implementation reference**, not optional reading.

## Setup

```bash
./scripts/setup-go-reference.sh
```

- Checkout lives at **`third_party/cue/`** (gitignored).
- Pin a release/tag when a txtar pins a language version in `cue.mod/module.cue`, e.g. `CUE_GO_REF=v0.17.0 ./scripts/setup-go-reference.sh`.

Verify:

```bash
test -f third_party/cue/cue/testdata/manifest.txt && echo ok
```

## Workflow (every ratchet fix)

Do **not** iterate on Mojo-only guesses until you have read the Go side for the same behavior.

1. **Pick one ratchet file** — next line in `tests/testdata/upstream-failures.txt` (or the file you are assigned).
2. **Read the txtar** — `tests/testdata/upstream/<path>`, note `@test`, `out/errors.txt`, and issue URLs (`cuelang.org/issueNNN`).
3. **Find the same test in Go** (from repo root, with `third_party/cue` present):

   ```bash
   REL=comprehensions/closed.txtar
   rg -l "$(basename "$REL" .txtar)" third_party/cue/cue/testdata \
     || rg -l "$REL" third_party/cue
   ```

   Many paths match **exactly** under `third_party/cue/cue/testdata/`. If not, search issue number or distinctive string from `in.cue`.

4. **Find what code the test exercises** — from failures, grep Go for symbols (closedness, embed, comprehension, disjunction, etc.):

   ```bash
   rg -n "field not allowed|fieldSetKnown|ClosedInfo|yieldable" third_party/cue/internal/core
   ```

   Package names move between releases; start under **`internal/core/adt`**, **`internal/core/embed`**, and search from there.

5. **State the invariant in one sentence** (what Go does, not how Mojo is wrong today).
6. **Implement in Mojo** — smallest change in the matching layer (table below).
7. **Verify locally** (fast):

   ```bash
   scripts/upstream-case.sh path/to/case.txtar
   scripts/upstream-case.sh -f tests/testdata/upstream-failures.txt   # whole ratchet list
   scripts/upstream-case.sh -n path/to/case.txtar                      # skip harness rebuild
   ```

   Full corpus only when the ratchet list is empty or you touched shared eval paths: `SKIP_LOCAL=1 pixi run test`.

8. **Ratchet** — remove passing path from `tests/testdata/upstream-failures.txt`; never commit dirty `upstream-filter.txt` or `upstream-progress.txt`.

## Mojo ↔ Go map (starting points)

| Concern | Mojo | Go (typical; grep in `third_party/cue`) |
|--------|------|----------------------------------------|
| Evaluate structs, fixpoint, if/for | `cue/eval.mojo` | `internal/core/adt/`, eval/composite |
| Validators, `error(self)`, brace `{…\|…}` | `cue/eval.mojo` (`_eval_validator_conjunct`, `_scalar_wrap_inner`), `cue/value.mojo` (embed unwrap unify) | `BuiltinValidator.validate` in `internal/core/adt/expr.go`, `nodeContext.validateScalar` / `runChecks` in `unify.go`, spec validators (~2989+) |
| Unify, closed, patterns | `cue/value.mojo` | `internal/core/adt/unify.go`, `closed.go` |
| Lex / parse | `cue/lexer.mojo`, `cue/parser.mojo` | `cue/parser`, `internal/core/syntax` |
| Builtins (`len`, `strings.*`, …) | `cue/stdlib.mojo` | `pkg/strconv`, `internal/…` + builtin dispatch in adt |
| Txtar harness | `tests/test_upstream.mojo` | `internal/cuetxtar` / `cmd/cue` test driver |

Names are indicative. **Grep beats memorizing paths.**

## Fast test commands

| Goal | Command |
|------|---------|
| One or few txtar cases | `scripts/upstream-case.sh builtins/foo.txtar` |
| Whole ratchet list (one process) | `scripts/upstream-case.sh -f tests/testdata/upstream-failures.txt` |
| CI-style shards | `SKIP_LOCAL=1 UPSTREAM_CATS=builtins pixi run test` |
| After shared eval change | `scripts/upstream-case.sh -n references/let.txtar …` (small regression set) |

Avoid scanning the full ratchet with `scripts/test.sh` on every edit; use **`upstream-case.sh`** until the failure list is nearly gone.

## What not to do

- **Do not** fix parity by only staring at Mojo dumps and adding ad-hoc branches unless Go confirms that branch.
- **Do not** run full category shards in a loop “until something passes.”
- **Do not** commit `tests/testdata/upstream-filter.txt` hacks or `upstream-progress.txt`.
- **Do not** assume README “status” is current; **`upstream-failures.txt`** is the ratchet truth.

## cue-py

Python API tests under `tests/` mirror **cue-py** behavior where the Mojo API is exposed. Semantic ground truth for language semantics remains **Go CUE** + upstream txtar.