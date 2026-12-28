"""CPython extension core for mojo_cue_python (see python/mojo_cue_python).

All functions speak plain text so the Python shim stays thin:

    _ext.check_schema(schema_text) -> "" | "SCHEMA:<msg>"
    _ext.vet(schema_text, data_json, label, concrete)
        -> "" | "SCHEMA:<msg>" | "V:<err line>\\n<err line>..."
    _ext.export(schema_text, expression) -> <json> | "ERR:<msg>"

vet splices the JSON instance under `label:` into the schema source and
compiles one instance — the same unification `cue vet -c -l <label>:`
performs, so root-level comprehensions/guards see the data.
"""

from std.os import abort
from std.python import PythonObject
from std.python.bindings import PythonModuleBuilder

from cue.context import Context
from cue.value import is_concrete, value_errors


def _join_errs(errs: List[String]) -> String:
    var out = String("")
    for i in range(len(errs)):
        if i > 0:
            out += "\n"
        out += errs[i]
    return out^


def _check(src: String) raises -> String:
    var ctx = Context()
    try:
        var root = ctx.compile(src.copy())
        var errs = value_errors(root.copy(), "")
        if len(errs) > 0:
            return String("SCHEMA:") + _join_errs(errs.copy())
    except e:
        return String("SCHEMA:") + String(e)
    return String("")


def _vet(
    schema_text: String, data_json: String, label: String, concrete: Bool
) raises -> String:
    var ctx = Context()
    var combined = schema_text + "\n" + label + ": " + data_json + "\n"
    try:
        var root = ctx.compile(combined.copy())
        var errs = value_errors(root.copy(), "")
        if concrete:
            try:
                var at_label = root.lookup(label.copy())
                if not is_concrete(at_label.copy()):
                    errs.append(label + ": incomplete value (not concrete)")
            except e:
                errs.append(label + ": " + String(e))
        if len(errs) > 0:
            return String("V:") + _join_errs(errs.copy())
    except e:
        return String("SCHEMA:") + String(e)
    return String("")


def _export(schema_text: String, expr: String) raises -> String:
    var ctx = Context()
    try:
        var root = ctx.compile(schema_text.copy())
        var v = root.lookup(expr.copy())
        if v.value_error().byte_length() > 0:
            return String("ERR:") + v.value_error()
        return v.to_json()
    except e:
        return String("ERR:") + String(e)
    return String("")


def _py_check(schema: PythonObject) raises -> PythonObject:
    return PythonObject(_check(String(py=schema)))


def _py_vet(
    schema: PythonObject,
    data: PythonObject,
    label: PythonObject,
    concrete: PythonObject,
) raises -> PythonObject:
    return PythonObject(
        _vet(
            String(py=schema),
            String(py=data),
            String(py=label),
            Bool(py=concrete),
        )
    )


def _py_export(schema: PythonObject, expr: PythonObject) raises -> PythonObject:
    return PythonObject(_export(String(py=schema), String(py=expr)))


@export
def PyInit__ext() abi("C") -> PythonObject:
    try:
        var m = PythonModuleBuilder("mojo_cue_python._ext")
        m.def_function[_py_check]("check_schema")
        m.def_function[_py_vet]("vet")
        m.def_function[_py_export]("export")
        return m.finalize()
    except e:
        abort(String("failed to create mojo_cue_python._ext: ", e))
