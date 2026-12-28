"""Smoke test for the built mojo_cue_python wheel (clean venv, no pixi env).

Run from the repo root:  python tests/python_ext/smoke.py
"""

import json
from pathlib import Path

import mojo_cue_python as cue

root = Path("tests/testdata/linear")
schema = root / "schema.cue"
rules = json.loads((root / "rules.json").read_text())

# cue def equivalent
cue.check_schema(schema)
try:
    cue.check_schema("x: undefined_name +")
except cue.SchemaError:
    pass
else:
    raise AssertionError("broken schema not rejected")

# cue vet -c -l rules: on the shipped rules.json (in-memory dict path)
cue.vet(schema, rules)
assert cue.vet_accepts(schema, rules)

bad = json.loads((root / "testdata/invalid/duplicate-id.json").read_text())
assert not cue.vet_accepts(schema, bad)
try:
    cue.vet(schema, bad)
except cue.ValidationError as e:
    assert e.errors, "ValidationError without messages"
else:
    raise AssertionError("duplicate-id fixture not rejected")

# cue export -e _exclusiveGroups equals committed label_groups.json
groups = cue.export(schema, "_exclusiveGroups")
assert groups == json.loads((root / "label_groups.json").read_text()), groups

print("smoke ok")
