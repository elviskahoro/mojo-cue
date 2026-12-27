"""Ported from cue-py tests/test_context.py (Context tests)."""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, KIND_STRUCT, value_eq, filename_opt, import_path_opt


def test_compile_empty() raises:
    var ctx = Context()
    var val = ctx.compile("")
    assert_equal(val.cue_kind(), KIND_STRUCT)
    var val2 = ctx.compile_with_options("", filename_opt("empty.cue"))
    assert_equal(val2.cue_kind(), KIND_STRUCT)


def test_compile_empty_with_options() raises:
    var ctx = Context()
    var opts = filename_opt("empty.cue")
    opts.import_path = "example.com/foo/bar"
    assert_equal(ctx.compile_with_options("", opts).cue_kind(), KIND_STRUCT)


def test_compile() raises:
    var ctx = Context()
    _ = ctx.compile("true")
    _ = ctx.compile("42")
    _ = ctx.compile("1.2345")
    _ = ctx.compile('"hello"')
    _ = ctx.compile("'world'")
    _ = ctx.compile("int")
    _ = ctx.compile("{}")
    _ = ctx.compile("x: 42")
    _ = ctx.compile("x: y: z: true")


def test_compile_with_options() raises:
    var ctx = Context()
    _ = ctx.compile_with_options("true", filename_opt("empty.cue"))
    _ = ctx.compile_with_options("42", filename_opt("empty.cue"))
    _ = ctx.compile_with_options("'world'", filename_opt("empty.cue"))
    _ = ctx.compile_with_options("x: y: z: true", filename_opt("empty.cue"))


def test_compile_error() raises:
    var ctx = Context()
    var raised = False
    try:
        _ = ctx.compile("<")
    except:
        raised = True
    assert_true(raised, "compile('<') should raise")
    raised = False
    try:
        _ = ctx.compile("a: b: -")
    except:
        raised = True
    assert_true(raised, "compile('a: b: -') should raise")


def test_to_value() raises:
    var ctx = Context()
    assert_true(value_eq(ctx.to_value_int(1), ctx.compile("1")))
    assert_true(value_eq(ctx.to_value_int(-1), ctx.compile("-1")))
    assert_true(value_eq(ctx.to_value_int(42), ctx.compile("42")))
    assert_true(value_eq(ctx.to_value_bool(True), ctx.compile("true")))
    assert_true(value_eq(ctx.to_value_bool(False), ctx.compile("false")))
    assert_true(value_eq(ctx.to_value_float(1.2345), ctx.compile("1.2345")))
    assert_true(value_eq(ctx.to_value_string("hello"), ctx.compile('"hello"')))
    assert_true(value_eq(ctx.to_value_bytes("world"), ctx.compile("'world'")))


def test_encoding_decoding_equal() raises:
    var ctx = Context()
    assert_equal(ctx.to_value_int(1).to_int(), 1)
    assert_equal(ctx.to_value_bool(True).to_bool(), True)
    assert_equal(ctx.to_value_string("hello").to_str(), "hello")


def test_top_bottom() raises:
    var ctx = Context()
    assert_true(value_eq(ctx.top(), ctx.compile("_")))
    assert_true(value_eq(ctx.bottom(), ctx.compile("1").unify(ctx.compile("true"))))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
