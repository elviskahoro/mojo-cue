"""Stage 2: comprehensions, patterns, open lists, closed defs, aliases."""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, eval_source, validate, value_eq


def test_for_struct() raises:
    var ctx = Context()
    var v = ctx.compile("a: {b: 1, c: 2}\nout: {for k, v in a {(k): v + 1}}")
    assert_equal(v.lookup("out.b").to_int(), 2)
    assert_equal(v.lookup("out.c").to_int(), 3)


def test_for_list_values() raises:
    var ctx = Context()
    var v = ctx.compile("out: [for x in [1, 2, 3] {x * 2}]")
    assert_equal(v.lookup("out").to_json(), "[2,4,6]")


def test_for_list_kv_struct() raises:
    var ctx = Context()
    var v = ctx.compile("src: {a: {x: 1}, b: {x: 3}}\nout: [for k, v in src {v.x}]")
    assert_equal(v.lookup("out").to_json(), "[1,3]")


def test_for_guard() raises:
    var ctx = Context()
    var v = ctx.compile('src: {a: 1, b: 2}\nout: [for k, v in src if k == "a" {v}]')
    assert_equal(v.lookup("out").to_json(), "[1]")


def test_for_nested_list() raises:
    var ctx = Context()
    var v = ctx.compile(
        "src: {a: {x: 1, y: 2}, b: {x: 3}}\nout: [for k, v in src for x in v {x}]"
    )
    assert_equal(v.lookup("out").to_json(), "[1,2,3]")


def test_for_index() raises:
    var ctx = Context()
    var v = ctx.compile("lst: [10, 20, 30]\nout: [for i, x in lst {i * x}]")
    assert_equal(v.lookup("out").to_json(), "[0,20,60]")


def test_for_list_struct_body() raises:
    var ctx = Context()
    var v = ctx.compile("src: {a: 1, b: 3}\nout: [for k, v in src {k: v}]")
    assert_equal(v.lookup("out").to_json(), '[{"k":1},{"k":3}]')


def test_for_required_missing() raises:
    var v = eval_source("req: {a!: int, b: 2}\nout: [for k, v in req {v}]")
    assert_true(
        "missing required field in for comprehension: a" in v.value_error(),
        "got: " + v.value_error(),
    )


def test_pattern_constraint() raises:
    var v = eval_source('a: {[string]: int, x: 1, y: "hi"}')
    assert_true(validate(v)[0].byte_length() > 0, "pattern violation should error")


def test_pattern_ok_and_unify() raises:
    var ctx = Context()
    var schema = ctx.compile("a: {[string]: int}")
    var val = ctx.compile("a: {x: 1, y: 2}")
    val.check_schema(schema)


def test_open_list() raises:
    var ctx = Context()
    var v = ctx.compile("a: [1, 2, ...int] & [1, 2, 3, 4]")
    assert_equal(v.lookup("a").to_json(), "[1,2,3,4]")
    var bad = ctx.compile('a: [1, ...int] & [1, "x"]')
    assert_true(bad.value_error().byte_length() > 0, "open list tail mismatch")


def test_closed_definition() raises:
    var v = eval_source("#D: {x: 1}\na: #D & {y: 2}")
    assert_true(
        v.value_error().byte_length() > 0,
        "closed def should reject y: " + v.value_error(),
    )
    assert_true("not allowed in closed struct" in v.value_error(), v.value_error())


def test_closed_definition_ok() raises:
    var ctx = Context()
    var v = ctx.compile("#D: {x: 1}\na: #D & {x: 1}")
    assert_equal(v.lookup("a.x").to_int(), 1)


def test_alias_expr() raises:
    var ctx = Context()
    var v = ctx.compile("a: X=int & X & 3")
    assert_equal(v.lookup("a").to_int(), 3)


def test_computed_label() raises:
    var v = eval_source('k: "name"\na: {(k): 42}')
    assert_equal(v.lookup("a.name").to_int(), 42)


def test_for_in_struct_shadowing() raises:
    var ctx = Context()
    var v = ctx.compile(
        "src: {a: {x: 1, y: 2}, b: {x: 3}}\nout: [for k, v in src for k, _ in v {k}]"
    )
    assert_equal(v.lookup("out").to_json(), '["x","y","x"]')


def test_unused_ctx_still_compiles() raises:
    var ctx = Context()
    _ = ctx.compile("a: 1")
    assert_true(value_eq(ctx.top(), ctx.compile("_")))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
