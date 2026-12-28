"""Golden tests: linear-inbox filter_rules schemas vs fixture corpus.

Ported from elviskahoro/linear-inbox inbox/filter_rules/testdata (see
manifest.txt: schema|fixture|valid|invalid), the corpus `cue vet -c
schema.cue fixture.json -l rules:` accepts/rejects in linear-inbox CI.
Vet semantics mirror that command: the JSON instance is spliced under
the `rules:` label into the schema source, compiled as one instance,
and must evaluate with no errors and a concrete `rules` value.
"""

from std.testing import TestSuite, assert_equal, assert_true

from cue.context import Context
from cue.value import is_concrete, value_errors


def _read(path: String) raises -> String:
    with open(path, "r") as f:
        return f.read()


def _vet_ok(schema_src: String, data_text: String, label: String) raises -> Bool:
    var ctx = Context()
    var root = ctx.compile(schema_src.copy() + "\n" + label + data_text + "\n")
    if len(value_errors(root.copy(), "")) > 0:
        return False
    return is_concrete(root.lookup("rules").copy())


def test_linear_fixtures() raises:
    var manifest = _read("tests/testdata/linear/manifest.txt")
    var schemas = Dict[String, String]()
    var checked = 0
    for line in manifest.split("\n"):
        if line.strip() == "":
            continue
        var parts = List[String]()
        for p in line.split("|"):
            parts.append(String(p))
        var schema_name = parts[0].copy()
        var path = parts[1].copy()
        var expect = parts[2].copy()
        if schema_name not in schemas:
            schemas[schema_name] = _read("tests/testdata/linear/" + schema_name).copy()
        var ok = _vet_ok(
            schemas[schema_name].copy(),
            _read("tests/testdata/linear/" + path),
            "rules: ",
        )
        assert_equal(
            ok,
            expect == "valid",
            String("vet mismatch: " + schema_name + " " + path),
        )
        checked += 1
    assert_true(checked >= 70, String("expected >=70 fixtures, got ") + String(checked))


def test_export_exclusive_groups() raises:
    var ctx = Context()
    var root = ctx.compile(_read("tests/testdata/linear/schema.cue"))
    var groups = root.lookup("_exclusiveGroups")
    var expected = _read("tests/testdata/linear/label_groups.json")
    var got = groups.to_json()
    # label_groups.json is pretty-printed; compare via re-parse round trip
    from cue.json import parse_json

    var want = parse_json(expected.copy())
    assert_equal(got, want.to_json())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
