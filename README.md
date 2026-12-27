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

## Try it

```bash
./run.sh
```

Or set `MOJO_BIN` to your `mojo` executable.