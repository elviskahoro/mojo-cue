"""mojo-cue CLI: eval / export / vet / def (subset of `cue` CLI).

    cue-mojo eval [-e expr] [files...]        evaluate, print as CUE
    cue-mojo export [-e expr] [files...]      evaluate, print as JSON
    cue-mojo vet [-c] [-l label:] schema.cue data.json
    cue-mojo def [files...]                   compile-check, print schema

Files are concatenated per package (each .cue file resets @experiment
state, mirroring per-file semantics).
"""

from std.sys import argv, exit, stderr

from cue.context import Context
from cue.value import Value, is_concrete, to_cue, value_errors


def _read(path: String) raises -> String:
    with open(path, "r") as f:
        return f.read()


def _load_instance(paths: List[String]) raises -> String:
    var src = String("")
    for p in paths:
        src += "@experiment()\n"
        src += _read(p) + "\n"
    return src^


def _die(msg: String):
    print("mojo-cue:", msg, file=stderr)
    exit(1)


def _compile_or_die(src: String) raises -> Value:
    var ctx = Context()
    var out = Value(0)
    try:
        out = ctx.compile(src.copy())
    except e:
        _die(String(e))
    return out.copy()


def main():
    try:
        _run()
    except e:
        print("mojo-cue:", String(e), file=stderr)
        exit(1)


def _run() raises:
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    if len(args) < 2:
        print("usage: cue-mojo <eval|export|vet|def> [options] [files...]")
        return
    var cmd = args[1].copy()
    var expr = String("")
    var label = String("rules")
    var concrete = False
    var files = List[String]()
    var i = 2
    while i < len(args):
        var a = args[i].copy()
        if a == "-e" and i + 1 < len(args):
            expr = args[i + 1].copy()
            i += 2
            continue
        if a == "-c":
            concrete = True
            i += 1
            continue
        if a == "-l" and i + 1 < len(args):
            label = args[i + 1].copy()
            if label.endswith(":"):
                label = String(label[byte = 0 : label.byte_length() - 1])
            i += 2
            continue
        files.append(a.copy())
        i += 1

    if cmd == "vet":
        if len(files) < 2:
            _die("vet needs schema and data files")
        var schema_files = List[String]()
        for fi in range(len(files) - 1):
            schema_files.append(files[fi].copy())
        var schema_src = _load_instance(schema_files.copy())
        var data_text = _read(files[len(files) - 1].copy())
        var ctx = Context()
        var root = ctx.compile(
            schema_src.copy() + "\n" + label + ": " + data_text + "\n"
        )
        var errs = value_errors(root.copy(), "")
        if concrete:
            if not is_concrete(root.lookup(label.copy()).copy()):
                errs.append(label + ": incomplete value (not concrete)")
        if len(errs) > 0:
            for e in errs:
                print(e, file=stderr)
            _die("validation failed")
        return

    var root = _compile_or_die(_load_instance(files.copy()))
    var target = root.copy()
    if expr.byte_length() > 0:
        target = root.lookup(expr.copy())
    if cmd == "eval" or cmd == "def":
        print(to_cue(target.copy()))
    elif cmd == "export":
        print(target.to_json())
    else:
        _die("unknown command: " + cmd.copy())
    if cmd == "eval":
        var errs = value_errors(target.copy(), "")
        if len(errs) > 0:
            for e in errs:
                print(e, file=stderr)
            _die("evaluation incomplete")
