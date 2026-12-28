"""In-process CUE vet/export for Python (drop-in for the `cue` CLI).

    import mojo_cue_python as cue

    cue.check_schema("schema.cue")                 # raises SchemaError
    cue.vet("schema.cue", data, label="rules:")    # raises ValidationError
    ok = cue.vet_accepts("schema.cue", data)       # bool
    groups = cue.export("schema.cue", "_exclusiveGroups")

`schema` may be a Path, a path string, or CUE source text.
`data` may be a Path, a JSON-text string, or a dict/list (serialized
with json.dumps, so the confingy -> vet path never touches disk).
"""

import json
import os
from pathlib import Path

from . import _ext

__all__ = ["SchemaError", "ValidationError", "check_schema", "vet", "vet_accepts", "export"]


class SchemaError(Exception):
    """The schema itself does not compile/evaluate (cf. `cue def`)."""


class ValidationError(Exception):
    """Data does not unify with the schema (cf. `cue vet -c`)."""

    def __init__(self, errors):
        self.errors = list(errors)
        super().__init__("\n".join(self.errors))


def _schema_text(schema) -> str:
    if isinstance(schema, Path):
        return schema.read_text()
    if isinstance(schema, str):
        if os.path.exists(schema):
            return Path(schema).read_text()
        return schema
    raise TypeError(f"schema must be str or Path, got {type(schema).__name__}")


def _data_text(data) -> str:
    if isinstance(data, (dict, list)):
        return json.dumps(data)
    if isinstance(data, Path):
        return data.read_text()
    if isinstance(data, str):
        if os.path.exists(data):
            return Path(data).read_text()
        return data
    raise TypeError(f"data must be str, Path, dict or list, got {type(data).__name__}")


def check_schema(schema) -> None:
    """Raise SchemaError if the schema does not evaluate (like `cue def`)."""
    result = _ext.check_schema(_schema_text(schema))
    if result:
        raise SchemaError(result[len("SCHEMA:") :] if result.startswith("SCHEMA:") else result)


def vet(schema, data, *, label: str = "rules:", concrete: bool = True) -> None:
    """Raise ValidationError if data does not unify with schema at `label`.

    Mirrors `cue vet -c <schema> <data> -l <label>`: the JSON instance is
    unified under the label field (a single field name, e.g. "rules:"),
    and with concrete=True the unified value must be fully concrete.
    """
    name = label[:-1] if label.endswith(":") else label
    if not name or "." in name or ":" in name:
        raise ValueError(f"label must be a single field name like 'rules:', got {label!r}")
    result = _ext.vet(_schema_text(schema), _data_text(data), name, bool(concrete))
    if not result:
        return
    if result.startswith("SCHEMA:"):
        raise SchemaError(result[len("SCHEMA:") :])
    if result.startswith("V:"):
        raise ValidationError(result[len("V:") :].split("\n"))
    raise SchemaError(result)


def vet_accepts(schema, data, *, label: str = "rules:", concrete: bool = True) -> bool:
    """True iff vet() passes. SchemaError propagates (broken schema is a bug)."""
    try:
        vet(schema, data, label=label, concrete=concrete)
    except ValidationError:
        return False
    return True


def export(schema, expression: str):
    """Evaluate `expression` in the schema; return JSON-decoded Python value.

    Mirrors `cue export <schema> -e <expr>`.
    """
    result = _ext.export(_schema_text(schema), expression)
    if result.startswith("ERR:"):
        raise SchemaError(result[len("ERR:") :])
    return json.loads(result)
