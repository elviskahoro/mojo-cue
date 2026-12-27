"""Stage-1 regressions: precedence, forward refs, bytes, bounds, len."""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, eval_source, validate, KIND_TOP


def test_precedence() raises:
    var ctx = Context()
    assert_equal(ctx.compile("1 + 2 < 4").to_bool(), True)
    assert_equal(ctx.compile("1 + 2 * 3").to_int(), 7)
    assert_equal(ctx.compile("2 * 3 + 1").to_int(), 7)
    assert_equal(ctx.compile("10 - 2 - 3").to_int(), 5)


def test_forward_ref() raises:
    var ctx = Context()
    var v = ctx.compile("a: b\nb: 3")
    assert_equal(v.lookup("a").to_int(), 3)
    assert_equal(v.lookup("b").to_int(), 3)


def test_forward_ref_struct() raises:
    var ctx = Context()
    var v = eval_source("a: b.x\nb: {x: 5}")
    assert_equal(v.lookup("a").to_int(), 5)


def test_self_ref_def() raises:
    var ctx = Context()
    var v = eval_source("#D: {x: 1}\na: #D.x")
    assert_equal(v.lookup("a").to_int(), 1)


def test_bytes_literals() raises:
    var ctx = Context()
    assert_equal(ctx.compile("'world'").to_bytes(), "world")
    assert_equal(ctx.compile('b"world"').to_bytes(), "world")
    var v = eval_source("a: b'hi'")
    assert_equal(v.lookup("a").to_bytes(), "hi")


def test_bounds() raises:
    var ctx = Context()
    assert_equal(ctx.compile("<100 & 5").to_int(), 5)
    assert_equal(ctx.compile(">=1 & <=10 & 10").to_int(), 10)
    var bad = ctx.compile("<100 & 200")
    assert_true(
        bad.value_error().byte_length() > 0,
        "out-of-bound should error: " + bad.value_error(),
    )


def test_len_struct_and_list() raises:
    var ctx = Context()
    assert_equal(ctx.compile("len({x: 1, y: 2})").to_int(), 2)
    assert_equal(ctx.compile("len([1, 2, 3])").to_int(), 3)
    assert_equal(ctx.compile('len("abcd")').to_int(), 4)


def test_label_chain() raises:
    var ctx = Context()
    var v = ctx.compile("x: y: z: true")
    assert_equal(v.lookup("x.y.z").to_bool(), True)
    assert_equal(v.to_json(), '{"x":{"y":{"z":true}}}')


def test_conflict_still_errors() raises:
    var v = eval_source("a: 1 & 2")
    var errs = validate(v)
    assert_true(len(errs) == 1, "expected exactly one validation error")


def test_cycle_is_bottom_not_hang() raises:
    # Pure reference cycle resolves to top in CUE; arithmetic cycles error.
    var v = eval_source("a: b\nb: a")
    assert_equal(v.lookup("a").incomplete_kind(), KIND_TOP)
    assert_true(v.value_error().byte_length() == 0, "pure cycle should resolve")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
