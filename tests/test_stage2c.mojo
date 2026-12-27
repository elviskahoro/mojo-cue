"""Stage 2c: interpolation, triple-quoted strings, =~, builtins."""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, eval_source, validate


def test_interp_basic() raises:
    var v = eval_source('x: "hi"\na: "\\(x)!"')
    assert_equal(v.lookup("a").to_str(), "hi!")


def test_interp_expr() raises:
    var v = eval_source('n: 41\na: "n=\\(n + 1)"')
    assert_equal(v.lookup("a").to_str(), "n=42")


def test_interp_label() raises:
    var v = eval_source('k: "name"\na: {"\\(k)": 42}')
    assert_equal(v.lookup("a.name").to_int(), 42)


def test_triple_string() raises:
    var v = eval_source('a: """\n\thello\n\tworld\n\t"""')
    assert_equal(v.lookup("a").to_str(), "hello\nworld\n")


def test_triple_bytes() raises:
    var v = eval_source("a: b'''hi'''")
    assert_equal(v.lookup("a").to_bytes(), "hi")


def test_regex_binary() raises:
    var ctx = Context()
    assert_equal(ctx.compile('"abc" =~ "^a"').to_bool(), True)
    assert_equal(ctx.compile('"abc" =~ "^b"').to_bool(), False)
    assert_equal(ctx.compile('"abc" !~ "^b"').to_bool(), True)


def test_regex_validator() raises:
    var ctx = Context()
    var v = ctx.compile('a: =~"^a.*z$" & "abz"')
    assert_equal(v.lookup("a").to_str(), "abz")
    var bad = ctx.compile('a: =~"^a.*z$" & "abc"')
    assert_true(bad.value_error().byte_length() > 0, "regex validator should fail")


def test_regex_pattern_label() raises:
    var v = eval_source('a: {[=~"^x"]: int, x1: 1, x2: "no"}')
    assert_true(len(validate(v)) > 0, "regex pattern should reject x2")


def test_builtin_close() raises:
    var v = eval_source('a: close({x: 1}) & {y: 2}')
    assert_true(
        "not allowed in closed struct" in v.value_error(), v.value_error()
    )


def test_builtin_and_or_not() raises:
    var ctx = Context()
    assert_equal(ctx.compile("and([int, 42])").to_int(), 42)
    assert_equal(ctx.compile("not(true)").to_bool(), False)
    var d = ctx.compile('or(["a", *"b"])')
    assert_equal(d.to_str(), "b")
    assert_equal(ctx.compile("and([{x: 1}, {y: 2}])").to_json(), '{"x":1,"y":2}')


def test_builtin_div_mod() raises:
    var ctx = Context()
    assert_equal(ctx.compile("div(6, 3)").to_int(), 2)
    assert_equal(ctx.compile("mod(7, 3)").to_int(), 1)
    assert_equal(ctx.compile("quo(7, 2)").to_int(), 3)
    assert_equal(ctx.compile("rem(7, 3)").to_int(), 1)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
