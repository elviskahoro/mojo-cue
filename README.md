# mojo-cue

Experimental [Mojo](https://www.modular.com/mojo) port of a **subset** of the [CUE](https://cuelang.org/) configuration language. It is inspired by [cue-lang/cue](https://github.com/cue-lang/cue) and [cue-py](https://github.com/cue-lang/cue-py), but implements evaluation in pure Mojo rather than wrapping the Go runtime.

## Layout

| Module | Role |
|--------|------|
| `cue/lexer.mojo` | Tokenize CUE source |
| `cue/parser.mojo` | Recursive-descent parser → AST |
| `cue/ast.mojo` | Expression and field trees |
| `cue/value.mojo` | Values, unification, validation, export |
| `cue/eval.mojo` | Evaluate AST to values |

## Status (v1)

- Lex/parse: fields, structs, lists, literals, `let`, embeddings, `if` (concrete condition), limited `for` stub
- Expressions: `&`, `\|`, arithmetic, comparisons, selections, indexing
- Evaluation: unification, disjunctions with defaults (`*`), struct fixpoint for forward references
- Export: `to_cue`, `to_json` for concrete values

Not yet: imports, packages, comprehensions, `=~`, builtins beyond `len`, full CUE spec compatibility.

## Parity program (staged, direct-to-main)

Goal: full parity with upstream CUE (Go) and cue-py, entirely in Mojo.
Gate: upstream txtar corpus + cue-py test suite ported to Mojo (`tests/`).

**Agents / contributors:** read **`AGENTS.md`** and **`docs/go-ref.md`**. Parity fixes must use a local clone of [cue-lang/cue](https://github.com/cue-lang/cue) (`./scripts/setup-go-reference.sh` → `third_party/cue/`); do not guess semantics from Mojo dumps alone.

Stage 1 (done):

- Lex/parse: fields (incl. `x: y: v` label chains), structs, lists, literals,
  string/bytes literals (`'...'`, `b"..."`, `b'...'`), `let`, embeddings,
  `if` (concrete condition), `for` stub, numeric bounds (`<100`, `>=1 & <10`)
- Expressions: `&`, `|`, arithmetic, comparisons, selections, indexing,
  bounds, calls (`len` on list/string/bytes/struct)
- Evaluation: unification (incl. sized kinds `int8`…`uint64`, `float32/64`),
  disjunctions with defaults (`*`); fresh-struct fixpoint — forward and
  `#Definition` references resolve (previously sticky-bottom broken)
- API: cue-py mirror — `Context.compile/top/bottom/to_value_*`,
  `Value.unify/lookup/cue_kind/incomplete_kind/to_int/to_bool/to_float/
  to_str/to_bytes/to_json/default/value_error/validate/check_schema`,
  `Kind` constants, `EvalOptions`/`BuildOptions` (`cue/kind.mojo`,
  `cue/context.mojo`, `cue/options.mojo`)
- Scaffold: `pixi.toml`/`pixi.lock`, `.rwx/sandbox.yml`, `scripts/test.sh`
- Tests: cue-py `test_context.py` (8) + `test_value.py` (15) ported,
  stage-1 regressions (10), txtar harness + seed corpus (5 cases):
  34 tests, all passing in the RWX sandbox

Not yet: imports/packages/module loading, comprehensions (`for`, pattern
constraints), `=~`, string interpolation, aliases, open/closed definition
enforcement, builtins beyond `len`, full upstream txtar corpus.

## Try it

```bash
pixi run test   # RWX sandbox: cd packages/mojo-cue && rwx sandbox exec -- pixi run test
./run.sh        # sample binary; set MOJO_BIN to your `mojo` executable
```

## Python extension (`mojo_cue_python`)

In-process drop-in for the `cue` CLI (schema sanity, vet, export) —
the linear-inbox confingy→CUE pipeline contract:

```python
import mojo_cue_python as cue

cue.check_schema("schema.cue")                  # was: cue def
cue.vet("schema.cue", data, label="rules:")     # was: cue vet -c -l rules:
ok = cue.vet_accepts("schema.cue", data)
groups = cue.export("schema.cue", "_exclusiveGroups")  # was: cue export -e
```

`data` may be a dict/list (confingy exports stay in memory), a JSON
path, or JSON text. Wheels (cp314, linux x86_64/aarch64) publish to
GitHub releases via `.rwx/python-ext.yml`; build locally with
`pixi run -e python314 build-python-ext`. Golden corpus:
`tests/testdata/linear/` (linear-inbox filter_rules schemas+fixtures).