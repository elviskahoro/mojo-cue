"""Stage 4a: stdlib imports, package decl, function values."""

from std.testing import TestSuite, assert_equal, assert_true

from cue import Context, eval_source


def test_import_list_sort() raises:
    var v = eval_source('import "list"\na: list.Sort([3, 1, 2])')
    assert_equal(v.lookup("a").to_json(), "[1,2,3]")


def test_import_strings() raises:
    var ctx = Context()
    var v = ctx.compile('import "strings"\na: strings.Join(["x", "y"], "-")')
    assert_equal(v.lookup("a").to_str(), "x-y")
    var v2 = ctx.compile('import "strings"\nb: strings.Split("a,b,c", ",")')
    assert_equal(v2.lookup("b").to_json(), '["a","b","c"]')


def test_import_alias_and_group() raises:
    var v = eval_source(
        'import (\n\tm "math"\n\t"list"\n)\na: m.Max(1, 9, 3)\nb: list.Reverse([1, 2])'
    )
    assert_equal(v.lookup("a").to_int(), 9)
    assert_equal(v.lookup("b").to_json(), "[2,1]")


def test_package_decl() raises:
    var v = eval_source('package foo\nimport "strings"\na: strings.ToUpper("hi")')
    assert_equal(v.lookup("a").to_str(), "HI")


def test_json_roundtrip() raises:
    var v = eval_source(
        'import "encoding/json"\n'
        + 'x: json.Unmarshal(b"{\\"a\\": [1, 2.5, true, null]}")'
    )
    assert_equal(v.lookup("x.a").to_json(), "[1,2.5,true,null]")
    var v2 = eval_source('import "encoding/json"\ny: json.Marshal({a: 1})')
    assert_equal(v2.lookup("y").to_bytes(), '{"a":1}')


def test_math_and_validators() raises:
    var ctx = Context()
    assert_equal(ctx.compile('import "math"\na: math.Abs(-3)').lookup("a").to_int(), 3)
    var v = ctx.compile('import "list"\na: list.MinItems(2) & [1]')
    assert_true(v.value_error().byte_length() > 0, "MinItems should reject short list")
    var v2 = ctx.compile('import "list"\na: list.MinItems(2) & [1, 2]')
    assert_equal(v2.lookup("a").to_json(), "[1,2]")


def test_regexp_and_codecs() raises:
    var ctx = Context()
    assert_equal(
        ctx.compile('import "regexp"\na: regexp.MatchString("^a", "abc")')
        .lookup("a")
        .to_bool(),
        True,
    )
    var v = ctx.compile('import "encoding/hex"\na: hex.Encode(b"hi")')
    assert_equal(v.lookup("a").to_str(), "6869")
    var v2 = ctx.compile('import "encoding/base64"\nb: base64.Encode(b"hi")')
    assert_equal(v2.lookup("b").to_str(), "aGk=")
    var v3 = ctx.compile('import "encoding/base64"\nc: base64.Decode("aGk=")')
    assert_equal(v3.lookup("c").to_bytes(), "hi")


def test_unknown_package_is_bottom() raises:
    var v = eval_source('import "no/such/pkg"\na: pkg.Foo(1)')
    assert_true(v.value_error().byte_length() > 0, "unknown import should error")


def test_func_value_stored() raises:
    var v = eval_source('import "strings"\nf: strings.Join\na: f(["x"], "-")')
    assert_equal(v.lookup("a").to_str(), "x")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
