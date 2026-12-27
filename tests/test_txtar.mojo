"""Txtar-style corpus harness (subset of upstream Go txtar format).

tests/testdata/cases.txtar holds `-- name.cue --` sections paired with
`-- name.json --` (expected compact JSON) or `-- name.error --` (expected
substring of the first validation error).
"""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, validate


def _read(path: String) raises -> String:
    with open(path, "r") as f:
        return f.read()


def _split_lines(text: String) -> List[String]:
    var out = List[String]()
    var cur = String("")
    for i in range(text.byte_length()):
        var ch = String(text[byte = i : i + 1])
        if ch == "\n":
            out.append(cur.copy())
            cur = String("")
        else:
            cur += ch
    out.append(cur.copy())
    return out.copy()


def _is_header(t: String) -> Bool:
    var n = t.byte_length()
    return (
        n >= 4 and String(t[byte=0:2]) == "--" and String(t[byte = n - 2 : n]) == "--"
    )


def _header_name(t: String) -> String:
    var inner = String(t[byte = 2 : t.byte_length() - 2])
    var nm = String("")
    for i in range(inner.byte_length()):
        var ch = String(inner[byte = i : i + 1])
        if ch != " " and ch != "\t":
            nm += ch
    return nm.copy()


def _sections(text: String) -> Dict[String, String]:
    var out = Dict[String, String]()
    var name = String("")
    var body = String("")
    for line in _split_lines(text):
        if _is_header(line):
            if name.byte_length() > 0:
                out[name] = body.copy()
            name = _header_name(line)
            body = String("")
        elif name.byte_length() > 0:
            body += line + "\n"
    if name.byte_length() > 0:
        out[name] = body.copy()
    return out.copy()


def _trim(s: String) -> String:
    return String(s.strip())


def test_txtar_corpus() raises:
    var text = _read("tests/testdata/cases.txtar")
    var secs = _sections(text)
    var ctx = Context()
    var checked = 0
    for name in secs:
        var n = name.byte_length()
        if n > 4 and String(name[byte = n - 4 : n]) == ".cue":
            var stem = String(name[byte = 0 : n - 4])
            var src = secs[name]
            var json_name = stem + ".json"
            var err_name = stem + ".error"
            if json_name in secs:
                var v = ctx.compile(src)
                assert_equal(_trim(v.to_json()), _trim(secs[json_name]), name)
                checked += 1
            elif err_name in secs:
                var v = ctx.compile(src)
                var errs = validate(v)
                assert_true(len(errs) > 0, name + ": expected validation error")
                assert_true(
                    _trim(secs[err_name]) in errs[0],
                    name
                    + ": error '"
                    + errs[0]
                    + "' should contain '"
                    + _trim(secs[err_name])
                    + "'",
                )
                checked += 1
    assert_true(checked >= 5, "expected at least 5 txtar cases, got " + String(checked))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
