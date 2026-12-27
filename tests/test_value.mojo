"""Ported from cue-py tests/test_value.py (Value tests)."""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, KIND_NULL, KIND_BOOL, KIND_INT, KIND_FLOAT
from cue import KIND_STRING, KIND_BYTES, KIND_STRUCT, KIND_LIST, KIND_TOP
from cue import KIND_BOTTOM, value_eq, concrete_opt, validate_with_options


def _split_pipe(s: String) -> List[String]:
    var out = List[String]()
    var cur = String("")
    for i in range(s.byte_length()):
        var ch = String(s[byte = i : i + 1])
        if ch == "|":
            out.append(cur.copy())
            cur = String("")
        else:
            cur += ch
    out.append(cur.copy())
    return out.copy()


def test_equal() raises:
    var ctx = Context()
    assert_true(value_eq(ctx.compile(""), ctx.compile("")))
    assert_true(value_eq(ctx.compile("x: 1"), ctx.compile("x: 1")))
    assert_true(
        value_eq(
            ctx.compile('a: b: { x: 42, y: "hello" }'),
            ctx.compile('a: b: { x: 42, y: "hello" }'),
        )
    )


def test_not_equal() raises:
    var ctx = Context()
    assert_true(not value_eq(ctx.compile(""), ctx.compile("true")))
    assert_true(not value_eq(ctx.compile("x: 1"), ctx.compile("x: 2")))
    assert_true(
        not value_eq(
            ctx.compile('a: b: { x: 42, y: "hello" }'),
            ctx.compile('a: b: { x: 42, y: "world" }'),
        )
    )


def test_unify() raises:
    var ctx = Context()
    assert_true(value_eq(ctx.compile("true"), ctx.top().unify(ctx.compile("true"))))
    assert_true(
        value_eq(ctx.compile("42"), ctx.compile("int").unify(ctx.compile("42")))
    )
    assert_true(value_eq(ctx.compile("5"), ctx.compile("<100").unify(ctx.compile("5"))))
    assert_true(
        value_eq(
            ctx.compile('x: y: "hello"'),
            ctx.compile("x: y: string").unify(ctx.compile('x: y: "hello"')),
        )
    )


def test_unify_error() raises:
    var ctx = Context()
    assert_true(value_eq(ctx.bottom(), ctx.compile("true").unify(ctx.compile("false"))))


def test_decode() raises:
    var ctx = Context()
    assert_equal(ctx.compile("1").to_int(), 1)
    assert_equal(ctx.compile("int32 & 42").to_int(), 42)
    assert_equal(ctx.compile("-1").to_int(), -1)
    assert_equal(ctx.compile("0xcafebabe").to_unsigned(), 3405691582)
    assert_equal(ctx.compile("true").to_bool(), True)
    assert_equal(ctx.compile("false").to_bool(), False)
    assert_equal(ctx.compile("1.2345").to_float(), 1.2345)
    assert_equal(ctx.compile('"hello"').to_str(), "hello")
    assert_equal(ctx.compile("'world'").to_bytes(), "world")
    assert_equal(
        ctx.compile("x: { a: 1, b: true }").to_json(), '{"x":{"a":1,"b":true}}'
    )


def test_decode_error() raises:
    var ctx = Context()
    var cases = List[String]()
    cases.append("bool")
    cases.append("str")
    cases.append("float")
    cases.append("unsigned")
    for which in cases:
        var raised = False
        try:
            if which == "bool":
                _ = ctx.compile("1").to_bool()
            elif which == "str":
                _ = ctx.compile("-1").to_str()
            elif which == "float":
                _ = ctx.compile("true").to_float()
            else:
                _ = ctx.compile("false").to_unsigned()
        except:
            raised = True
        assert_true(raised, "decode should raise for " + which)


def test_lookup() raises:
    var ctx = Context()
    assert_equal(ctx.compile("x: true").lookup("x").to_bool(), True)
    var val = ctx.compile('x: y: { a: 1, b: "hello"}')
    assert_equal(val.lookup("x").lookup("y").lookup("b").to_str(), "hello")
    assert_equal(val.lookup("x.y.a").to_int(), 1)


def test_default() raises:
    var ctx = Context()
    var r1 = ctx.compile("int").default()
    assert_true(not r1[0])
    var r2 = ctx.compile("1").default()
    assert_true(not r2[0])
    var r3 = ctx.compile("int | *1").default()
    assert_true(r3[0] and value_eq(r3[1], ctx.to_value_int(1)))
    var r4 = ctx.compile('string | *"hello"').default()
    assert_true(r4[0] and value_eq(r4[1], ctx.to_value_string("hello")))
    var r5 = ctx.compile("(int | *1) & 2").default()
    assert_true(not r5[0])


def test_check_schema() raises:
    var ctx = Context()
    ctx.compile("true").check_schema(ctx.compile("bool"))
    ctx.compile("42").check_schema(ctx.compile("int"))
    ctx.compile("1.2345").check_schema(ctx.compile("number"))
    ctx.compile('"hello"').check_schema(ctx.compile("string"))
    ctx.compile("x: 1").check_schema(ctx.compile("x: int8"))
    ctx.compile('{ x: false, y: { a: 1, b: "hello"} }').check_schema(
        ctx.compile("{ x: bool, y: { a: int, b!: string} }")
    )


def test_check_schema_error() raises:
    var ctx = Context()
    var pairs = List[String]()
    pairs.append("1|bool")
    pairs.append("true|int")
    pairs.append("false|number")
    pairs.append("42|string")
    for p in pairs:
        var parts = _split_pipe(p)
        var raised = False
        try:
            ctx.compile(parts[0]).check_schema(ctx.compile(parts[1]))
        except:
            raised = True
        assert_true(raised, "check_schema should raise for " + p)
    var raised2 = False
    try:
        ctx.compile("x: 78942372348").check_schema(ctx.compile("x: int8"))
    except:
        raised2 = True
    assert_true(raised2, "int8 overflow should raise")
    var raised3 = False
    try:
        ctx.compile("{ x: 1, y: { a: true, b: 1.2345} }").check_schema(
            ctx.compile("{ x: bool, y: { a: int, b!: string} }")
        )
    except:
        raised3 = True
    assert_true(raised3, "nested schema mismatch should raise")


def test_validate() raises:
    var ctx = Context()
    ctx.compile("1").validate()
    ctx.compile("{ x: 42 }").validate()
    var raised = False
    try:
        validate_with_options(ctx.compile("int"), concrete_opt(True))
    except:
        raised = True
    assert_true(raised, "concrete validate of int should raise")


def test_kind() raises:
    var ctx = Context()
    assert_equal(ctx.compile("null").cue_kind(), KIND_NULL)
    assert_equal(ctx.compile("true").cue_kind(), KIND_BOOL)
    assert_equal(ctx.compile("42").cue_kind(), KIND_INT)
    assert_equal(ctx.compile("1.2345").cue_kind(), KIND_FLOAT)
    assert_equal(ctx.compile('"hello"').cue_kind(), KIND_STRING)
    assert_equal(ctx.compile("'world'").cue_kind(), KIND_BYTES)
    assert_equal(ctx.compile("{ x: 42 }").cue_kind(), KIND_STRUCT)
    assert_equal(ctx.compile('[ 1, "two", { x: 3 } ]').cue_kind(), KIND_LIST)


def test_incomplete_kind() raises:
    var ctx = Context()
    assert_equal(ctx.bottom().incomplete_kind(), KIND_BOTTOM)
    assert_equal(ctx.compile("bool").incomplete_kind(), KIND_BOOL)
    assert_equal(ctx.compile("int").incomplete_kind(), KIND_INT)
    assert_equal(ctx.compile("float").incomplete_kind(), KIND_FLOAT)
    assert_equal(ctx.compile('"string"').incomplete_kind(), KIND_STRING)
    assert_equal(ctx.compile("bytes").incomplete_kind(), KIND_BYTES)
    assert_equal(ctx.compile("{ x: int }").incomplete_kind(), KIND_STRUCT)
    assert_equal(ctx.compile("[int, float, string]").incomplete_kind(), KIND_LIST)
    assert_equal(ctx.top().incomplete_kind(), KIND_TOP)


def test_error() raises:
    var ctx = Context()
    var ok = ctx.compile("int").unify(ctx.compile("42"))
    assert_equal(ok.value_error(), "")
    var err = ctx.compile("42").unify(ctx.compile("true")).value_error()
    assert_true(
        err.byte_length() >= 30
        and String(err[byte=0:30]) == "conflicting values 42 and true",
        "unexpected error: " + err,
    )


def test_context_identity() raises:
    var ctx = Context()
    assert_true(value_eq(ctx.compile("x: 42"), ctx.compile("x: 42")))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
