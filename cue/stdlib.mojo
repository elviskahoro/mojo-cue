# Go CUE stdlib packages, reimplemented in pure Mojo.
# Package values are structs of K_FUNC builtins (dispatched via
# eval_stdlib_func below). Validators return K_BOUND values with
# "len<op>N" encoding consumed by _bound_satisfied in value.mojo.

from .value import Value, K_STRING, K_BYTES, K_INT, K_FLOAT, K_LIST, K_STRUCT
from .value import _scalar_of, _loose_eq
from .value import pattern_matches, _closed_allows
from .value import K_DISJ, K_BOOL, K_BOTTOM, K_NULL, K_KIND, K_TOP, K_BOUND
from .value import v_func, v_struct, v_int, v_float, v_string, v_bytes, v_list
from .value import (
    v_bool,
    v_null,
    v_bottom,
    v_bound,
    struct_set,
    to_json,
    describe,
    v_top,
    v_user_bottom,
)
from .value import struct_has, struct_get, to_cue, kind_name, set_tail, tail_value
from .value import is_hidden_name
from .regex import Regex
from .json import parse_json


def _pkg(names: List[String], funcs: List[String]) -> Value:
    var out = v_struct()
    for i in range(len(names)):
        struct_set(out, names[i].copy(), v_func(funcs[i].copy()))
    return out.copy()


def _list_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Sort")
    f.append("list.Sort")
    n.append("Reverse")
    f.append("list.Reverse")
    n.append("Concat")
    f.append("list.Concat")
    n.append("Flatten")
    f.append("list.Flatten")
    n.append("Repeat")
    f.append("list.Repeat")
    n.append("MinItems")
    f.append("list.MinItems")
    n.append("MaxItems")
    f.append("list.MaxItems")
    n.append("Average")
    f.append("list.Average")
    n.append("Sum")
    f.append("list.Sum")
    n.append("Min")
    f.append("list.Min")
    n.append("Max")
    f.append("list.Max")
    n.append("UniqueItems")
    f.append("list.UniqueItems")
    n.append("NonEmpty")
    f.append("list.NonEmpty")
    n.append("Range")
    f.append("list.Range")
    n.append("Contains")
    f.append("list.Contains")
    n.append("Drop")
    f.append("list.Drop")
    n.append("FlattenN")
    f.append("list.FlattenN")
    n.append("Slice")
    f.append("list.Slice")
    n.append("Avg")
    f.append("list.Avg")
    n.append("IsSorted")
    f.append("list.IsSorted")
    n.append("Ascending")
    f.append("list.Ascending")
    n.append("Descending")
    f.append("list.Descending")
    return _pkg(n.copy(), f.copy())


def _strings_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Join")
    f.append("strings.Join")
    n.append("Split")
    f.append("strings.Split")
    n.append("SplitAfter")
    f.append("strings.SplitAfter")
    n.append("Contains")
    f.append("strings.Contains")
    n.append("ContainsAny")
    f.append("strings.ContainsAny")
    n.append("HasPrefix")
    f.append("strings.HasPrefix")
    n.append("HasSuffix")
    f.append("strings.HasSuffix")
    n.append("Index")
    f.append("strings.Index")
    n.append("Count")
    f.append("strings.Count")
    n.append("Repeat")
    f.append("strings.Repeat")
    n.append("Replace")
    f.append("strings.Replace")
    n.append("ToUpper")
    f.append("strings.ToUpper")
    n.append("ToLower")
    f.append("strings.ToLower")
    n.append("TrimSpace")
    f.append("strings.TrimSpace")
    n.append("TrimPrefix")
    f.append("strings.TrimPrefix")
    n.append("TrimSuffix")
    f.append("strings.TrimSuffix")
    n.append("Fields")
    f.append("strings.Fields")
    n.append("Compare")
    f.append("strings.Compare")
    n.append("MinLength")
    f.append("strings.MinLength")
    n.append("MaxLength")
    f.append("strings.MaxLength")
    n.append("ToString")
    f.append("strings.ToString")
    n.append("SliceRunes")
    f.append("strings.SliceRunes")
    n.append("MinRunes")
    f.append("strings.MinRunes")
    n.append("MaxRunes")
    f.append("strings.MaxRunes")
    return _pkg(n.copy(), f.copy())


def _math_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Abs")
    f.append("math.Abs")
    n.append("Max")
    f.append("math.Max")
    n.append("Min")
    f.append("math.Min")
    n.append("Floor")
    f.append("math.Floor")
    n.append("Ceil")
    f.append("math.Ceil")
    n.append("Round")
    f.append("math.Round")
    n.append("Pow")
    f.append("math.Pow")
    n.append("Sqrt")
    f.append("math.Sqrt")
    n.append("Mod")
    f.append("math.Mod")
    n.append("GCD")
    f.append("math.GCD")
    n.append("LCM")
    f.append("math.LCM")
    n.append("MultipleOf")
    f.append("math.MultipleOf")
    n.append("Exp")
    f.append("math.Exp")
    n.append("Ldexp")
    f.append("math.Ldexp")
    var out = _pkg(n.copy(), f.copy())
    struct_set(out, "Pi", v_float(3.141592653589793))
    struct_set(out, "E", v_float(2.718281828459045))
    struct_set(out, "MaxInt", v_int(9223372036854775807))
    struct_set(out, "MinInt", v_int(-9223372036854775807 - 1))
    return out.copy()


def _regexp_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("MatchString")
    f.append("regexp.MatchString")
    n.append("Match")
    f.append("regexp.Match")
    n.append("QuoteMeta")
    f.append("regexp.QuoteMeta")
    n.append("FindNamedSubmatch")
    f.append("regexp.FindNamedSubmatch")
    n.append("FindStringSubmatch")
    f.append("regexp.FindStringSubmatch")
    n.append("FindString")
    f.append("regexp.FindString")
    n.append("Find")
    f.append("regexp.Find")
    n.append("FindSubmatch")
    f.append("regexp.FindSubmatch")
    n.append("FindAll")
    f.append("regexp.FindAll")
    n.append("FindAllSubmatch")
    f.append("regexp.FindAllSubmatch")
    n.append("FindAllNamedSubmatch")
    f.append("regexp.FindAllNamedSubmatch")
    n.append("ReplaceAll")
    f.append("regexp.ReplaceAll")
    n.append("ReplaceAllLiteral")
    f.append("regexp.ReplaceAllLiteral")
    n.append("Valid")
    f.append("regexp.Valid")
    return _pkg(n.copy(), f.copy())


def _json_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Marshal")
    f.append("encoding/json.Marshal")
    n.append("Unmarshal")
    f.append("encoding/json.Unmarshal")
    n.append("MarshalIndent")
    f.append("encoding/json.MarshalIndent")
    return _pkg(n.copy(), f.copy())


def _template_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Execute")
    f.append("text/template.Execute")
    n.append("HTMLEscape")
    f.append("text/template.HTMLEscape")
    n.append("JSEscape")
    f.append("text/template.JSEscape")
    return _pkg(n.copy(), f.copy())


def _template_execute(tmpl: String, data: Value) raises -> Value:
    if data.kind != K_STRUCT:
        return v_bottom(
            "error in call to text/template.Execute: cannot convert non-concrete value "
            + describe(data.copy())
        )
    var out = String("")
    var s = tmpl.copy()
    var i = 0
    while i < s.byte_length():
        var open = s.find("{{", i)
        if open is None:
            out += String(s[byte=i:s.byte_length()])
            break
        var oi = open.value()
        out += String(s[byte=i:oi])
        var close = s.find("}}", oi + 2)
        if close is None:
            return v_bottom(
                "error in call to text/template.Execute: unterminated template"
            )
        var ci = close.value()
        var inner = String(s[byte=oi + 2 : ci])
        if inner.byte_length() < 2 or String(inner[byte=0:1]) != ".":
            return v_bottom(
                "error in call to text/template.Execute: unsupported action "
                + inner.copy()
            )
        var fld_nm = String(inner[byte=1:inner.byte_length()])
        if not struct_has(data.copy(), fld_nm.copy()):
            return v_bottom(
                "error in call to text/template.Execute: missing field "
                + fld_nm.copy()
            )
        var fv = struct_get(data.copy(), fld_nm.copy())
        if fv.kind == K_KIND or fv.kind == K_TOP or fv.kind == K_BOUND:
            return v_bottom(
                "error in call to text/template.Execute: cannot convert non-concrete value "
                + describe(fv.copy())
            )
        if fv.kind != K_STRING and fv.kind != K_BYTES:
            return v_bottom(
                "error in call to text/template.Execute: cannot convert "
                + describe(fv.copy())
            )
        out += fv.s.copy()
        i = ci + 2
    return v_string(out.copy())


def _yaml_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Marshal")
    f.append("encoding/yaml.Marshal")
    n.append("Unmarshal")
    f.append("encoding/yaml.Unmarshal")
    n.append("MarshalStream")
    f.append("encoding/yaml.MarshalStream")
    return _pkg(n.copy(), f.copy())


def _hex_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Encode")
    f.append("encoding/hex.Encode")
    n.append("Decode")
    f.append("encoding/hex.Decode")
    return _pkg(n.copy(), f.copy())


def _base64_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Encode")
    f.append("encoding/base64.Encode")
    n.append("Decode")
    f.append("encoding/base64.Decode")
    return _pkg(n.copy(), f.copy())


def _strconv_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Atoi")
    f.append("strconv.Atoi")
    n.append("Itoa")
    f.append("strconv.Itoa")
    n.append("Quote")
    f.append("strconv.Quote")
    n.append("Unquote")
    f.append("strconv.Unquote")
    n.append("ParseFloat")
    f.append("strconv.ParseFloat")
    n.append("FormatFloat")
    f.append("strconv.FormatFloat")
    n.append("ParseInt")
    f.append("strconv.ParseInt")
    n.append("FormatInt")
    f.append("strconv.FormatInt")
    return _pkg(n.copy(), f.copy())


def _struct_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("MinFields")
    f.append("struct.MinFields")
    n.append("MaxFields")
    f.append("struct.MaxFields")
    n.append("Fields")
    f.append("struct.Fields")
    n.append("DeclFields")
    f.append("struct.DeclFields")
    return _pkg(n.copy(), f.copy())


def stdlib_package(path: String) raises -> Value:
    if path == "list":
        return _list_pkg()
    if path == "strings":
        return _strings_pkg()
    if path == "math":
        return _math_pkg()
    if path == "regexp":
        return _regexp_pkg()
    if path == "encoding/json":
        return _json_pkg()
    if path == "encoding/yaml":
        return _yaml_pkg()
    if path == "encoding/hex":
        return _hex_pkg()
    if path == "encoding/base64":
        return _base64_pkg()
    if path == "strconv":
        return _strconv_pkg()
    if path == "struct":
        return _struct_pkg()
    if path == "net":
        return _net_pkg()
    if path == "reflect":
        return _reflect_pkg()
    if path == "text/template":
        return _template_pkg()
    if (
        path == "time"
        or path == "path"
        or path == "encoding/csv"
        or path == "math/bits"
    ):
        return v_struct()
    return v_bottom("package not found: " + path.copy())


def _net_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("IP")
    f.append("net.IP")
    n.append("IPv4")
    f.append("net.IPv4")
    n.append("IPv6")
    f.append("net.IPv6")
    n.append("IPCIDR")
    f.append("net.IPCIDR")
    n.append("IPPrefix")
    f.append("net.IPPrefix")
    n.append("IPPort")
    f.append("net.IPPort")
    return _pkg(n.copy(), f.copy())


def _reflect_pkg() -> Value:
    var n = List[String]()
    var f = List[String]()
    n.append("Field")
    f.append("reflect.Field")
    n.append("Allows")
    f.append("reflect.Allows")
    return _pkg(n.copy(), f.copy())


def _arg(args: List[Value], i: Int, fname: String) -> Value:
    if i < 0 or i >= len(args):
        return v_bottom("wrong number of arguments to " + fname.copy())
    return _scalar_of(args[i].copy())


def _sarg(args: List[Value], i: Int, fname: String) -> String:
    var v = _arg(args.copy(), i, fname.copy())
    if v.kind == K_STRING or v.kind == K_BYTES:
        return v.s.copy()
    return String("\x01badarg")


def _bad(v: Value) -> Bool:
    return v.kind != K_STRING and v.kind != K_BYTES


def _iarg(args: List[Value], i: Int, fname: String) -> Int:
    var v = _arg(args.copy(), i, fname.copy())
    if v.kind == K_INT:
        return v.i
    return -9223372036854775807


def _farg(args: List[Value], i: Int, fname: String) -> Float64:
    var v = _arg(args.copy(), i, fname.copy())
    if v.kind == K_FLOAT:
        return v.f
    if v.kind == K_INT:
        return Float64(v.i)
    return 0.0


def _is_num(v: Value) -> Bool:
    return v.kind == K_INT or v.kind == K_FLOAT


def _num_result2(f: Float64, all_int: Bool, iv: Int) -> Value:
    if all_int:
        return v_int(iv)
    return v_float(f)


def _cue_cmp(a0: Value, b0: Value) raises -> Int:
    var a = a0.copy()
    var b = b0.copy()
    if a.kind == K_NULL and b.kind == K_NULL:
        return 0
    if a.kind == K_NULL:
        return -1
    if b.kind == K_NULL:
        return 1
    if a.kind == K_BOOL and b.kind == K_BOOL:
        if a.b == b.b:
            return 0
        return -1 if not a.b else 1
    if _is_num(a) and _is_num(b):
        var fa: Float64 = Float64(a.i) if a.kind == K_INT else a.f
        var fb: Float64 = Float64(b.i) if b.kind == K_INT else b.f
        if fa < fb:
            return -1
        if fa > fb:
            return 1
        return 0
    if (a.kind == K_STRING or a.kind == K_BYTES) and (
        b.kind == K_STRING or b.kind == K_BYTES
    ):
        if a.s < b.s:
            return -1
        if a.s > b.s:
            return 1
        return 0
    var ka = _kind_rank(a.kind)
    var kb = _kind_rank(b.kind)
    if ka != kb:
        return -1 if ka < kb else 1
    var ta = to_cue(a.copy())
    var tb = to_cue(b.copy())
    if ta < tb:
        return -1
    if ta > tb:
        return 1
    return 0


def _kind_rank(k: Int) -> Int:
    if k == K_NULL:
        return 0
    if k == K_BOOL:
        return 1
    if k == K_INT or k == K_FLOAT:
        return 2
    if k == K_STRING:
        return 3
    if k == K_BYTES:
        return 4
    if k == K_LIST:
        return 5
    if k == K_STRUCT:
        return 6
    return 7


def _find_sub(hay: String, needle: String) -> Int:
    if needle.byte_length() == 0:
        return 0
    var i = 0
    var hb = hay.as_bytes()
    var nb = needle.as_bytes()
    while i + needle.byte_length() <= hay.byte_length():
        var ok = True
        for j in range(needle.byte_length()):
            if Int(hb[i + j]) != Int(nb[j]):
                ok = False
                break
        if ok:
            return i
        i += 1
    return -1


def _split_on(s: String, sep: String, after: Bool) -> List[String]:
    var out = List[String]()
    if sep.byte_length() == 0:
        for i in range(s.byte_length()):
            out.append(String(s[byte = i : i + 1]).copy())
        return out.copy()
    var start = 0
    while True:
        var idx = _find_sub(
            String(s[byte = start : s.byte_length()]).copy(), sep.copy()
        )
        if idx < 0:
            out.append(String(s[byte = start : s.byte_length()]).copy())
            break
        var cut_end = start + idx
        var next_start = cut_end + sep.byte_length()
        if after:
            out.append(String(s[byte=start:next_start]).copy())
        else:
            out.append(String(s[byte=start:cut_end]).copy())
        start = next_start
    return out.copy()


def _b64_encode(data: String) -> String:
    var alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    var out = String("")
    var i = 0
    var src = data.as_bytes()
    while i < data.byte_length():
        var b0 = Int(src[i])
        var b1 = Int(src[i + 1]) if i + 1 < data.byte_length() else 0
        var b2 = Int(src[i + 2]) if i + 2 < data.byte_length() else 0
        var rem = data.byte_length() - i
        out += String(alpha[byte = (b0 >> 2) : (b0 >> 2) + 1])
        out += String(
            alpha[byte = ((b0 & 3) << 4 | b1 >> 4) : ((b0 & 3) << 4 | b1 >> 4) + 1]
        )
        if rem > 1:
            out += String(
                alpha[
                    byte = ((b1 & 15) << 2 | b2 >> 6) : ((b1 & 15) << 2 | b2 >> 6) + 1
                ]
            )
        else:
            out += "="
        if rem > 2:
            out += String(alpha[byte = (b2 & 63) : (b2 & 63) + 1])
        else:
            out += "="
        i += 3
    return out.copy()


def _b64_val(c: Int) -> Int:
    if 65 <= c <= 90:
        return c - 65
    if 97 <= c <= 122:
        return c - 71
    if 48 <= c <= 57:
        return c + 4
    if c == 43:
        return 62
    if c == 47:
        return 63
    return -1


def _b64_decode(text: String) raises -> String:
    var vals = List[Int]()
    for i in range(text.byte_length()):
        var c = Int(text.as_bytes()[i])
        if c == 61:
            break
        var v = _b64_val(c)
        if v < 0:
            raise Error("illegal base64 data")
        vals.append(v)
    var out_bytes = List[Int]()
    var i2 = 0
    while i2 + 1 < len(vals):
        var v0 = vals[i2]
        var v1 = vals[i2 + 1] if i2 + 1 < len(vals) else 0
        var v2 = vals[i2 + 2] if i2 + 2 < len(vals) else 0
        var v3 = vals[i2 + 3] if i2 + 3 < len(vals) else 0
        out_bytes.append((v0 << 2) | (v1 >> 4))
        if i2 + 2 < len(vals):
            out_bytes.append(((v1 & 15) << 4) | (v2 >> 2))
        if i2 + 3 < len(vals):
            out_bytes.append(((v2 & 3) << 6) | v3)
        i2 += 4
    var out = String("")
    for b in out_bytes:
        out += chr(b)
    return out.copy()


def _hex_encode(data: String) -> String:
    var hexd = "0123456789abcdef"
    var out = String("")
    for i in range(data.byte_length()):
        var b = Int(data.as_bytes()[i])
        out += String(hexd[byte = (b >> 4) : (b >> 4) + 1])
        out += String(hexd[byte = (b & 15) : (b & 15) + 1])
    return out.copy()


def _hex_val(c: Int) -> Int:
    if 48 <= c <= 57:
        return c - 48
    if 97 <= c <= 102:
        return c - 87
    if 65 <= c <= 70:
        return c - 55
    return -1


def _hex_decode(text: String) raises -> String:
    if text.byte_length() % 2 != 0:
        raise Error("odd length hex string")
    var out = String("")
    var i = 0
    while i < text.byte_length():
        var hi = _hex_val(Int(text.as_bytes()[i]))
        var lo = _hex_val(Int(text.as_bytes()[i + 1]))
        if hi < 0 or lo < 0:
            raise Error("invalid hex string")
        out += chr(hi * 16 + lo)
        i += 2
    return out.copy()


def _yaml_check_concrete(v: Value) raises:
    if v.kind == K_KIND:
        if v.s == "string":
            raise Error("incomplete value string")
        raise Error("incomplete value " + v.s.copy())
    if v.kind == K_TOP or v.kind == K_BOUND:
        raise Error("incomplete value " + describe(v.copy()))
    if v.kind == K_STRUCT:
        for nm in v.names:
            _yaml_check_concrete(v.vals[nm].copy())
    if v.kind == K_LIST:
        for it in v.items:
            _yaml_check_concrete(it.copy())


def _yaml_scalar(v: Value) raises -> String:
    if v.kind == K_STRING or v.kind == K_BYTES:
        return v.s.copy()
    if v.kind == K_INT:
        return String(v.i)
    if v.kind == K_FLOAT:
        return String(v.f)
    if v.kind == K_BOOL:
        return "true" if v.b else "false"
    if v.kind == K_NULL:
        return "null"
    return to_cue(v.copy())


def _yaml_block(v: Value, indent: String) raises -> String:
    if v.kind == K_LIST:
        if len(v.items) == 0:
            return indent + "[]\n"
        var out = String("")
        for it in v.items:
            var iv = it.copy()
            if iv.kind == K_LIST or iv.kind == K_STRUCT:
                var sub = _yaml_block(iv.copy(), indent + "  ")
                var nl = sub.find("\n")
                if nl is not None and nl.value() > 0:
                    out += (
                        indent
                        + "- "
                        + String(sub[byte = indent.byte_length() + 2 : nl.value()])
                        + "\n"
                    )
                    out += String(sub[byte = nl.value() + 1 : sub.byte_length()])
                else:
                    out += indent + "-\n" + sub.copy()
            else:
                out += indent + "- " + _yaml_scalar(iv.copy()) + "\n"
        return out.copy()
    if v.kind == K_STRUCT:
        var visible = 0
        for nm0 in v.names:
            if not is_hidden_name(nm0.copy()):
                visible += 1
        if visible == 0:
            return indent + "{}\n"
        var out2 = String("")
        for nm in v.names:
            if is_hidden_name(nm.copy()):
                continue
            var fv = v.vals[nm].copy()
            if fv.kind == K_LIST or fv.kind == K_STRUCT:
                out2 += indent + nm + ":\n" + _yaml_block(fv.copy(), indent + "  ")
            else:
                out2 += indent + nm + ": " + _yaml_scalar(fv.copy()) + "\n"
        return out2.copy()
    return indent + _yaml_scalar(v.copy()) + "\n"


def _flatten_n(v: Value, n: Int) -> List[Value]:
    var out = List[Value]()
    if n == 0:
        for it in v.items:
            out.append(it.copy())
        return out.copy()
    for it in v.items:
        if it.kind == K_LIST:
            for sub in _flatten_n(it.copy(), n - 1 if n > 0 else -1):
                out.append(sub.copy())
        else:
            out.append(it.copy())
    return out.copy()


def _elem_err(name: String, idx: Int, it: Value, want: String) -> Value:
    if it.kind == K_KIND:
        var ok_kind = want == "string" and it.s == "string"
        if want == "number" and (it.s == "int" or it.s == "float" or it.s == "number"):
            ok_kind = True
        if ok_kind:
            return v_bottom(
                "error in call to "
                + name
                + ": non-concrete value "
                + describe(it.copy())
                + " for element "
                + String(idx)
                + " of "
                + want.copy()
                + " list argument 0"
            )
        return v_bottom(
            "error in call to "
            + name
            + ": invalid list element "
            + String(idx)
            + " in argument 0 to call: cannot use value "
            + describe(it.copy())
            + " ("
            + it.s.copy()
            + ") as "
            + want.copy()
        )
    return v_bottom(
        "error in call to "
        + name
        + ": invalid list element "
        + String(idx)
        + " in argument 0 to call: cannot use value "
        + describe(it.copy())
        + " ("
        + kind_name(it.kind)
        + ") as "
        + want.copy()
    )



def eval_stdlib_func(
    name: String, args: List[Value], exps: String = ""
) raises -> Value:
    var r = _eval_stdlib_inner(name.copy(), args.copy())
    # openlists experiment: builtin results are open lists (the experiment
    # follows the file that contributed the call expression).
    var padded = " " + exps.copy() + " "
    if r.kind == K_LIST and not r.open_tail and padded.find(" openlists ") is not None:
        var opened = r.copy()
        opened.open_tail = True
        return opened.copy()
    return r.copy()


def _eval_stdlib_inner(name: String, args: List[Value]) raises -> Value:
    if name == "error":
        if len(args) == 0:
            return v_user_bottom("error")
        var av = args[0].copy()
        if av.kind == K_BOTTOM:
            return av.copy()
        if av.kind == K_STRING:
            return v_user_bottom(av.s.copy())
        return v_user_bottom(describe(av.copy()))
    # ---- list ----
    if name == "list.Sort":
        var lv = _arg(args.copy(), 0, name.copy())
        if lv.kind != K_LIST:
            return v_bottom("list.Sort expects a list")
        var items = lv.items.copy()
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                if _cue_cmp(items[j].copy(), items[i].copy()) < 0:
                    var tmp = items[i].copy()
                    items[i] = items[j].copy()
                    items[j] = tmp.copy()
        return v_list(items.copy())
    if name == "list.Reverse":
        var lv = _arg(args.copy(), 0, name.copy())
        if lv.kind != K_LIST:
            return v_bottom("list.Reverse expects a list")
        var out = List[Value]()
        for i in range(len(lv.items) - 1, -1, -1):
            out.append(lv.items[i].copy())
        return v_list(out.copy())
    if name == "reflect.Allows":
        var stA = _arg(args.copy(), 0, name.copy())
        var fnA = _arg(args.copy(), 1, name.copy())
        if stA.kind == K_BOTTOM:
            return stA.copy()
        if fnA.kind != K_STRING:
            return v_bottom(
                "error in call to reflect.Allows: field name must be a string"
            )
        if stA.kind != K_STRUCT:
            return v_bottom("error in call to reflect.Allows: not a struct")
        var nmA = fnA.s.copy()
        if nmA in stA.vals or nmA in stA.optional or nmA in stA.required:
            return v_bool(True)
        if not stA.closed:
            return v_bool(True)
        for pl in stA.pat_labels:
            if pattern_matches(pl.copy(), nmA.copy()):
                return v_bool(True)
        return v_bool(_closed_allows(stA.copy(), nmA.copy()))
    if name == "reflect.Field":
        var st0 = _arg(args.copy(), 0, name.copy())
        var fnv = _arg(args.copy(), 1, name.copy())
        if st0.kind == K_BOTTOM:
            return st0.copy()
        if fnv.kind != K_STRING:
            return v_bottom(
                "error in call to reflect.Field: field name must be a string"
            )
        var fname2 = fnv.s.copy()
        var st = st0.copy()
        if st.kind == K_DISJ:
            var picked = -1
            if st.default_idx >= 0 and st.default_idx < len(st.items):
                picked = st.default_idx
            else:
                for oi in range(len(st.items)):
                    if st.items[oi].is_default:
                        picked = oi
                        break
            if picked < 0:
                return v_bottom("error in call to reflect.Field: no default disjunct")
            st = st.items[picked].copy()
            if st.kind == K_DISJ:
                return v_bottom("error in call to reflect.Field: field not allowed")
        if st.kind != K_STRUCT:
            return v_bottom("error in call to reflect.Field: not a struct")
        for nm in st.names:
            var fv = st.vals[nm].copy()
            if fv.kind == K_BOTTOM:
                return v_bottom("error in call to reflect.Field: " + fv.err.copy())
        if fname2 in st.vals:
            return st.vals[fname2].copy()
        for onm in st.optional:
            if onm == fname2:
                return v_top()
        if st.closed:
            return v_bottom("error in call to reflect.Field: field not allowed")
        return v_top()
    if name == "list.Concat":
        var out = List[Value]()
        for a0 in args:
            var a = _scalar_of(a0.copy())
            if a.kind != K_LIST:
                return v_bottom("list.Concat expects lists")
            for it0 in a.items:
                var it = _scalar_of(it0.copy())
                if it.kind == K_BOTTOM:
                    var cmsg = String(
                        "error in call to list.Concat: " + it.err.copy()
                    )
                    if it.user_err:
                        return v_user_bottom(cmsg.copy())
                    return v_bottom(cmsg.copy())
                if it.kind == K_LIST:
                    for sub in it.items:
                        var sb = _scalar_of(sub.copy())
                        if sb.kind == K_BOTTOM:
                            var cmsg2 = String(
                                "error in call to list.Concat: " + sb.err.copy()
                            )
                            if sb.user_err:
                                return v_user_bottom(cmsg2.copy())
                            return v_bottom(cmsg2.copy())
                        out.append(sb.copy())
                else:
                    out.append(it.copy())
        return v_list(out.copy())
    if name == "list.Flatten":
        var lv = _arg(args.copy(), 0, name.copy())
        if lv.kind != K_LIST:
            return v_bottom("list.Flatten expects a list")
        var out = List[Value]()
        for it in lv.items:
            if it.kind == K_LIST:
                for sub in it.items:
                    out.append(sub.copy())
            else:
                out.append(it.copy())
        return v_list(out.copy())
    if name == "list.Contains":
        var lv2 = _arg(args.copy(), 0, name.copy())
        var needle = _arg(args.copy(), 1, name.copy())
        if lv2.kind != K_LIST:
            return v_bottom(name + " expects a list")
        for it2 in lv2.items:
            if _loose_eq(it2.copy(), needle.copy()):
                return v_bool(True)
        return v_bool(False)
    if name == "list.Drop":
        var lv3 = _arg(args.copy(), 0, name.copy())
        var nv3 = _arg(args.copy(), 1, name.copy())
        if lv3.kind != K_LIST or nv3.kind != K_INT:
            return v_bottom(name + " expects (list, int)")
        var out3 = List[Value]()
        for i3 in range(len(lv3.items)):
            if i3 >= nv3.i:
                out3.append(lv3.items[i3].copy())
        var res3 = v_list(out3.copy())
        if lv3.open_tail:
            res3.open_tail = True
            set_tail(res3, tail_value(lv3.copy()))
        return res3.copy()
    if name == "list.FlattenN":
        var lv4 = _arg(args.copy(), 0, name.copy())
        var nv4 = _arg(args.copy(), 1, name.copy())
        if lv4.kind != K_LIST or nv4.kind != K_INT:
            return v_bottom(name + " expects (list, int)")
        return v_list(_flatten_n(lv4.copy(), nv4.i))
    if name == "list.Slice":
        var lv5 = _arg(args.copy(), 0, name.copy())
        var iv5 = _arg(args.copy(), 1, name.copy())
        if lv5.kind != K_LIST or iv5.kind != K_LIST:
            return v_bottom(name + " expects (list, list of int)")
        var out5 = List[Value]()
        for ix in iv5.items:
            if ix.kind != K_INT or ix.i < 0 or ix.i >= len(lv5.items):
                return v_bottom("list.Slice index out of range")
            out5.append(lv5.items[ix.i].copy())
        return v_list(out5.copy())
    if name == "list.Range":
        var lo = _arg(args.copy(), 0, name.copy())
        var hi = _arg(args.copy(), 1, name.copy())
        var stp = _arg(args.copy(), 2, name.copy())
        if lo.kind != K_INT or hi.kind != K_INT or stp.kind != K_INT:
            return v_bottom("error in call to list.Range: expects (int, int, int)")
        if stp.i == 0:
            return v_bottom("error in call to list.Range: step must not be zero")
        var out2 = List[Value]()
        var cur = lo.i
        if stp.i > 0:
            while cur < hi.i:
                out2.append(v_int(cur))
                cur += stp.i
                if len(out2) > 1000000:
                    break
        else:
            while cur > hi.i:
                out2.append(v_int(cur))
                cur += stp.i
                if len(out2) > 1000000:
                    break
        return v_list(out2.copy())
    if name == "list.Repeat":
        var lv = _arg(args.copy(), 0, name.copy())
        var nv = _arg(args.copy(), 1, name.copy())
        if lv.kind != K_LIST or nv.kind != K_INT or nv.i < 0:
            return v_bottom("list.Repeat expects (list, non-negative int)")
        var out = List[Value]()
        for _ in range(nv.i):
            for it in lv.items:
                out.append(it.copy())
        return v_list(out.copy())
    if name == "list.MinItems" or name == "list.MaxItems":
        var nv = _arg(args.copy(), 0, name.copy())
        if nv.kind != K_INT:
            return v_bottom(name + " expects an int")
        var op = ">=" if name == "list.MinItems" else "<="
        return v_bound("len" + op, nv.copy())
    if (
        name == "list.Sum"
        or name == "list.Average"
        or name == "list.Avg"
        or name == "list.Min"
        or name == "list.Max"
    ):
        var lv = _arg(args.copy(), 0, name.copy())
        if lv.kind != K_LIST or len(lv.items) == 0:
            return v_bottom(name + " expects a non-empty list")
        var total = 0.0
        var all_int = True
        var best = lv.items[0].copy()
        for idx2 in range(len(lv.items)):
            var it = lv.items[idx2].copy()
            if not _is_num(it):
                return _elem_err(name.copy(), idx2, it.copy(), String("number"))
            if it.kind != K_INT:
                all_int = False
            total += Float64(it.i) if it.kind == K_INT else it.f
            if name == "list.Min" and _cue_cmp(it.copy(), best.copy()) < 0:
                best = it.copy()
            if name == "list.Max" and _cue_cmp(it.copy(), best.copy()) > 0:
                best = it.copy()
        if name == "list.Min" or name == "list.Max":
            return best.copy()
        if name == "list.Average" or name == "list.Avg":
            var avg = total / Float64(len(lv.items))
            if all_int and Float64(Int(avg)) == avg:
                return v_int(Int(avg))
            return v_float(avg)
        if all_int:
            return v_int(Int(total))
        return v_float(total)
    # ---- strings ----
    if name == "strings.Join":
        if len(args) < 2:
            return v_bottom(
                "error in call to strings.Join: not enough arguments in call to"
                " strings.Join (have "
                + String(len(args))
                + ", want 2)"
            )
        var lv = _arg(args.copy(), 0, name.copy())
        var sepv = _arg(args.copy(), 1, name.copy())
        if sepv.kind == K_KIND:
            return v_bottom(
                "cannot use "
                + sepv.s.copy()
                + " (type "
                + sepv.s.copy()
                + ") as string in argument 2 to strings.Join"
            )
        if sepv.kind != K_STRING and sepv.kind != K_BYTES and sepv.kind != K_BOTTOM:
            return v_bottom(
                "cannot use value "
                + describe(sepv.copy())
                + " (type "
                + kind_name(sepv.kind)
                + ") as string in argument 2 to strings.Join"
            )
        var sep = _sarg(args.copy(), 1, name.copy())
        if lv.kind != K_LIST or _bad(_arg(args.copy(), 1, name.copy())):
            return v_bottom("strings.Join expects (list, string)")
        var out = String("")
        for i in range(len(lv.items)):
            var it = _scalar_of(lv.items[i].copy())
            if i > 0:
                out += sep
            if it.kind == K_BOTTOM:
                return it.copy()
            if it.kind == K_STRING:
                out += it.s
            elif it.kind == K_BYTES:
                out += it.s
            else:
                return _elem_err(name.copy(), i, it.copy(), String("string"))
        return v_string(out.copy())
    if name == "strings.Split" or name == "strings.SplitAfter":
        var s = _sarg(args.copy(), 0, name.copy())
        var sep = _sarg(args.copy(), 1, name.copy())
        var a0k = _arg(args.copy(), 0, name.copy())
        if a0k.kind == K_KIND or a0k.kind == K_TOP or a0k.kind == K_BOUND:
            return v_bottom(
                "error in call to strings.Split: non-concrete value "
                + describe(a0k.copy())
            )
        if _bad(a0k.copy()):
            return v_bottom(
                "error in call to strings.Split: argument must be a concrete string"
            )
        var parts = _split_on(s.copy(), sep.copy(), name == "strings.SplitAfter")
        var out = List[Value]()
        for p in parts:
            out.append(v_string(p.copy()))
        return v_list(out.copy())
    if (
        name == "strings.Contains"
        or name == "strings.ContainsAny"
        or name == "strings.HasPrefix"
        or name == "strings.HasSuffix"
    ):
        # Partial application: strings.HasPrefix("pre") is a string constraint.
        if len(args) == 1:
            var sub1 = _sarg(args.copy(), 0, name.copy())
            if _bad(_arg(args.copy(), 0, name.copy())):
                return v_bottom(name + " expects strings")
            if name == "strings.Contains":
                return v_func("strings.Contains:" + sub1.copy())
            if name == "strings.ContainsAny":
                return v_func("strings.ContainsAny:" + sub1.copy())
            if name == "strings.HasPrefix":
                return v_func("strings.HasPrefix:" + sub1.copy())
            return v_func("strings.HasSuffix:" + sub1.copy())
        var s = _sarg(args.copy(), 0, name.copy())
        var sub = _sarg(args.copy(), 1, name.copy())
        if _bad(_arg(args.copy(), 0, name.copy())):
            return v_bottom(name + " expects strings")
        if name == "strings.Contains":
            return v_bool(_find_sub(s.copy(), sub.copy()) >= 0)
        if name == "strings.ContainsAny":
            for ci in range(sub.byte_length()):
                if String(sub[byte=ci : ci + 1]) in s.copy():
                    return v_bool(True)
            return v_bool(False)
        if name == "strings.HasPrefix":
            return v_bool(
                s.byte_length() >= sub.byte_length()
                and String(s[byte = 0 : sub.byte_length()]) == sub
            )
        return v_bool(
            s.byte_length() >= sub.byte_length()
            and String(s[byte = s.byte_length() - sub.byte_length() : s.byte_length()])
            == sub
        )
    if name == "strings.Index":
        var s = _sarg(args.copy(), 0, name.copy())
        var sub = _sarg(args.copy(), 1, name.copy())
        return v_int(_find_sub(s.copy(), sub.copy()))
    if name == "strings.Count":
        var s = _sarg(args.copy(), 0, name.copy())
        var sub = _sarg(args.copy(), 1, name.copy())
        if sub.byte_length() == 0:
            return v_int(s.byte_length() + 1)
        var n = 0
        var start = 0
        while True:
            var idx = _find_sub(
                String(s[byte = start : s.byte_length()]).copy(), sub.copy()
            )
            if idx < 0:
                break
            n += 1
            start += idx + sub.byte_length()
        return v_int(n)
    if name == "strings.Repeat":
        var s = _sarg(args.copy(), 0, name.copy())
        var nv = _arg(args.copy(), 1, name.copy())
        if nv.kind != K_INT or nv.i < 0:
            return v_bottom("strings.Repeat expects (string, non-negative int)")
        var out = String("")
        for _ in range(nv.i):
            out += s
        return v_string(out.copy())
    if name == "strings.Replace":
        var s = _sarg(args.copy(), 0, name.copy())
        var old = _sarg(args.copy(), 1, name.copy())
        var new = _sarg(args.copy(), 2, name.copy())
        var nv = _arg(args.copy(), 3, name.copy())
        var maxn = nv.i if nv.kind == K_INT else -1
        if old.byte_length() == 0:
            return v_string(s.copy())
        var out = String("")
        var start = 0
        var done = 0
        while True:
            if maxn >= 0 and done >= maxn:
                out += String(s[byte = start : s.byte_length()])
                break
            var idx = _find_sub(
                String(s[byte = start : s.byte_length()]).copy(), old.copy()
            )
            if idx < 0:
                out += String(s[byte = start : s.byte_length()])
                break
            out += String(s[byte = start : start + idx])
            out += new
            start += idx + old.byte_length()
            done += 1
        return v_string(out.copy())
    if name == "strings.ToUpper" or name == "strings.ToLower":
        var av0 = _arg(args.copy(), 0, name.copy())
        if av0.kind != K_STRING and av0.kind != K_BYTES:
            return v_bottom(
                "cannot use "
                + describe(av0.copy())
                + " (type "
                + kind_name(av0.kind)
                + ") as string"
            )
        var s = _sarg(args.copy(), 0, name.copy())
        var out = String("")
        for i in range(s.byte_length()):
            var c = Int(s.as_bytes()[i])
            if name == "strings.ToUpper" and 97 <= c <= 122:
                c -= 32
            elif name == "strings.ToLower" and 65 <= c <= 90:
                c += 32
            out += chr(c)
        return v_string(out.copy())
    if name == "strings.TrimSpace":
        var s = _sarg(args.copy(), 0, name.copy())
        return v_string(String(s.strip()).copy())
    if name == "strings.TrimPrefix" or name == "strings.TrimSuffix":
        var s = _sarg(args.copy(), 0, name.copy())
        var p = _sarg(args.copy(), 1, name.copy())
        if (
            name == "strings.TrimPrefix"
            and s.byte_length() >= p.byte_length()
            and String(s[byte = 0 : p.byte_length()]) == p
        ):
            return v_string(String(s[byte = p.byte_length() : s.byte_length()]).copy())
        if (
            name == "strings.TrimSuffix"
            and s.byte_length() >= p.byte_length()
            and String(s[byte = s.byte_length() - p.byte_length() : s.byte_length()])
            == p
        ):
            return v_string(
                String(s[byte = 0 : s.byte_length() - p.byte_length()]).copy()
            )
        return v_string(s.copy())
    if name == "strings.Fields":
        var s = _sarg(args.copy(), 0, name.copy())
        var out = List[Value]()
        var cur = String("")
        for i in range(s.byte_length()):
            var c = Int(s.as_bytes()[i])
            if c == 32 or c == 9 or c == 10 or c == 13:
                if cur.byte_length() > 0:
                    out.append(v_string(cur.copy()))
                    cur = String("")
            else:
                cur += String(s[byte = i : i + 1])
        if cur.byte_length() > 0:
            out.append(v_string(cur.copy()))
        return v_list(out.copy())
    if name == "strings.Compare":
        var a = _sarg(args.copy(), 0, name.copy())
        var b = _sarg(args.copy(), 1, name.copy())
        if a < b:
            return v_int(-1)
        if a > b:
            return v_int(1)
        return v_int(0)
    if name == "strings.MinRunes" or name == "strings.MaxRunes":
        var nv2 = _arg(args.copy(), 0, name.copy())
        if nv2.kind != K_INT:
            return v_bottom(name + " expects an int")
        return v_func(name.copy() + ":" + String(nv2.i))
    if name == "math.MultipleOf":
        var nv3 = _arg(args.copy(), 0, name.copy())
        if nv3.kind != K_INT and nv3.kind != K_FLOAT:
            return v_bottom(name + " expects a number")
        var ns = String(nv3.i) if nv3.kind == K_INT else String(nv3.f)
        return v_func(name.copy() + ":" + ns.copy())
    if name == "strings.MinLength" or name == "strings.MaxLength":
        var nv = _arg(args.copy(), 0, name.copy())
        if nv.kind != K_INT:
            return v_bottom(name + " expects an int")
        var op = ">=" if name == "strings.MinLength" else "<="
        return v_bound("len" + op, nv.copy())
    if name == "strings.SliceRunes":
        var s = _sarg(args.copy(), 0, name.copy())
        var lo = _iarg(args.copy(), 1, name.copy())
        var hi = _iarg(args.copy(), 2, name.copy())
        var runes = List[String]()
        var ri = 0
        while ri < s.byte_length():
            var c = Int(s.as_bytes()[ri])
            var clen = 1
            if c >= 194 and c < 224:
                clen = 2
            elif c >= 224 and c < 240:
                clen = 3
            elif c >= 240:
                clen = 4
            runes.append(String(s[byte = ri : ri + clen]).copy())
            ri += clen
        if hi < 0:
            hi = 0
        if lo < 0:
            lo = 0
        if hi > len(runes):
            hi = len(runes)
        if lo > hi:
            lo = hi
        var out = String("")
        for i in range(lo, hi):
            out += runes[i]
        return v_string(out.copy())
    if name == "strings.ToString":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind == K_STRING:
            return v.copy()
        if v.kind == K_BYTES:
            return v_string(v.s.copy())
        return v_bottom("strings.ToString expects string or bytes")
    # ---- math ----
    if name == "math.Abs":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind == K_INT:
            return v_int(v.i if v.i >= 0 else -v.i)
        if v.kind == K_FLOAT:
            return v_float(v.f if v.f >= 0 else -v.f)
        return v_bottom("math.Abs expects a number")
    if name == "math.Max" or name == "math.Min":
        var best = _arg(args.copy(), 0, name.copy())
        if not _is_num(best):
            return v_bottom(name + " expects numbers")
        for i in range(1, len(args)):
            var cur = args[i].copy()
            if not _is_num(cur):
                return v_bottom(name + " expects numbers")
            var cmp = _cue_cmp(cur.copy(), best.copy())
            if name == "math.Max" and cmp > 0:
                best = cur.copy()
            if name == "math.Min" and cmp < 0:
                best = cur.copy()
        return best.copy()
    if name == "math.Floor" or name == "math.Ceil" or name == "math.Round":
        var f = _farg(args.copy(), 0, name.copy())
        var iv = Int(f)
        var adj = f
        if name == "math.Floor" and adj < Float64(iv):
            iv -= 1
        elif name == "math.Ceil" and adj > Float64(iv):
            iv += 1
        elif name == "math.Round":
            var frac = f - Float64(iv)
            if frac >= 0.5:
                iv += 1
            elif frac <= -0.5:
                iv -= 1
            adj = Float64(iv)
            return v_float(adj)
        return v_float(Float64(iv))
    if name == "math.Exp":
        var x = _farg(args.copy(), 0, name.copy())
        if x != x:
            return v_float(x)
        if x > 709.0:
            var big = 1.0
            for _ in range(100000):
                big *= 2.0
                if big > 1e308:
                    break
            return v_float(big)
        if x < -745.0:
            return v_float(0.0)
        var kk = Int(x + 0.5) if x >= 0 else -Int(-x + 0.5)
        var r = x - Float64(kk)
        var term = 1.0
        var sum = 1.0
        for i in range(1, 25):
            term *= r / Float64(i)
            sum += term
        var ek = 1.0
        var steps = kk if kk >= 0 else -kk
        for _ in range(steps):
            ek *= 2.718281828459045
        if kk < 0:
            ek = 1.0 / ek
        return v_float(sum * ek)
    if name == "math.Ldexp":
        var x = _farg(args.copy(), 0, name.copy())
        var e = _iarg(args.copy(), 1, name.copy())
        var r = x
        var steps2 = e if e >= 0 else -e
        for _ in range(steps2):
            if e >= 0:
                r *= 2.0
            else:
                r /= 2.0
        return v_float(r)
    if name == "math.Pow":
        var x = _farg(args.copy(), 0, name.copy())
        var yv = _arg(args.copy(), 1, name.copy())
        if yv.kind == K_INT and yv.i >= 0:
            var r = 1.0
            for _ in range(yv.i):
                r *= x
            var xv = _arg(args.copy(), 0, name.copy())
            if xv.kind == K_INT:
                return v_int(Int(r))
            return v_float(r)
        return v_bottom("math.Pow expects a non-negative int exponent")
    if name == "math.Sqrt":
        var x = _farg(args.copy(), 0, name.copy())
        if x < 0:
            return v_bottom("math.Sqrt of negative")
        var g = x
        if g == 0:
            return v_float(0.0)
        for _ in range(80):
            g = (g + x / g) / 2.0
        return v_float(g)
    if name == "math.Mod":
        var x = _farg(args.copy(), 0, name.copy())
        var y = _farg(args.copy(), 1, name.copy())
        if y == 0:
            return v_bottom("division by zero")
        var q = x / y
        var iq = Int(q) if q >= 0 else -Int(-q)
        return v_float(x - Float64(iq) * y)
    if name == "math.GCD" or name == "math.LCM":
        var a = _iarg(args.copy(), 0, name.copy())
        var b = _iarg(args.copy(), 1, name.copy())
        if a < 0:
            a = -a
        if b < 0:
            b = -b
        var x = a
        var y = b
        while y != 0:
            var t = x % y
            x = y
            y = t
        if name == "math.GCD":
            return v_int(x)
        if x == 0:
            return v_int(0)
        return v_int(a // x * b)
    # ---- regexp ----
    if name == "regexp.MatchString" or name == "regexp.Match":
        var pat = _sarg(args.copy(), 0, name.copy())
        var s = _sarg(args.copy(), 1, name.copy())
        var re = Regex(pat.copy())
        if re.error.byte_length() > 0:
            return v_bottom("invalid regex: " + re.error.copy())
        return v_bool(re.search(s.copy()))
    if name == "regexp.Valid":
        var patv = _sarg(args.copy(), 0, name.copy())
        if len(args) == 1:
            var rev = Regex(patv.copy())
            return v_bool(rev.error.byte_length() == 0)
        return v_func("regexp.Valid")
    if name == "regexp.FindAll" or name == "regexp.FindAllSubmatch" or name == "regexp.FindAllNamedSubmatch":
        var pat5 = _sarg(args.copy(), 0, name.copy())
        var s5 = _sarg(args.copy(), 1, name.copy())
        var n5 = _iarg(args.copy(), 2, name.copy())
        var re5 = Regex(pat5.copy())
        if re5.error.byte_length() > 0:
            return v_bottom("invalid regex: " + re5.error.copy())
        var all5 = List[Value]()
        var pos5 = 0
        while pos5 <= s5.byte_length():
            if n5 >= 0 and len(all5) >= n5:
                break
            var sub5 = String(s5[byte=pos5 : s5.byte_length()])
            var caps5 = re5.search_caps(sub5.copy())
            if len(caps5) == 0:
                break
            var a5 = pos5 + caps5[0]
            var b5 = pos5 + caps5[1]
            if name == "regexp.FindAll":
                all5.append(v_string(String(s5[byte=a5:b5])))
            elif name == "regexp.FindAllSubmatch":
                var row5 = List[Value]()
                for gi5 in range(len(caps5) // 2):
                    var ga5 = caps5[2 * gi5]
                    var gb5 = caps5[2 * gi5 + 1]
                    if ga5 < 0 or gb5 < 0:
                        row5.append(v_string(String()))
                    else:
                        row5.append(
                            v_string(String(s5[byte = pos5 + ga5 : pos5 + gb5]))
                        )
                all5.append(v_list(row5.copy()))
            else:
                var st5 = v_struct()
                for gi6 in range(1, len(re5.group_names)):
                    var nm6 = re5.group_names[gi6].copy()
                    if nm6.byte_length() == 0:
                        continue
                    var ga6 = caps5[2 * gi6]
                    var gb6 = caps5[2 * gi6 + 1]
                    if ga6 < 0 or gb6 < 0:
                        struct_set(st5, nm6.copy(), v_string(String()))
                    else:
                        struct_set(
                            st5,
                            nm6.copy(),
                            v_string(
                                String(s5[byte = pos5 + ga6 : pos5 + gb6])
                            ),
                        )
                all5.append(st5.copy())
            if b5 > a5:
                pos5 = b5
            else:
                pos5 = b5 + 1
                while pos5 < s5.byte_length() and (
                    Int(s5.as_bytes()[pos5]) & 0xC0
                ) == 0x80:
                    pos5 += 1
        return v_list(all5.copy())
    if name == "regexp.ReplaceAll" or name == "regexp.ReplaceAllLiteral":
        var pat6 = _sarg(args.copy(), 0, name.copy())
        var s6 = _sarg(args.copy(), 1, name.copy())
        var repl6 = _sarg(args.copy(), 2, name.copy())
        var re6 = Regex(pat6.copy())
        if re6.error.byte_length() > 0:
            return v_bottom("invalid regex: " + re6.error.copy())
        var out6 = String("")
        var pos6 = 0
        while pos6 <= s6.byte_length():
            var sub6 = String(s6[byte=pos6 : s6.byte_length()])
            var caps6 = re6.search_caps(sub6.copy())
            if len(caps6) == 0:
                out6 += String(s6[byte=pos6 : s6.byte_length()])
                break
            var a6 = pos6 + caps6[0]
            var b6 = pos6 + caps6[1]
            out6 += String(s6[byte=pos6:a6])
            if name == "regexp.ReplaceAllLiteral":
                out6 += repl6.copy()
            else:
                var ri6 = 0
                while ri6 < repl6.byte_length():
                    var ch6 = String(repl6[byte=ri6 : ri6 + 1])
                    if ch6 == "$" and ri6 + 1 < repl6.byte_length():
                        var nx6 = String(repl6[byte = ri6 + 1 : ri6 + 2])
                        if nx6 == "$":
                            out6 += "$"
                            ri6 += 2
                            continue
                        var gnum6 = -1
                        var adv6 = 2
                        if nx6 == "{":
                            var close6 = ri6 + 2
                            var num6 = String("")
                            while close6 < repl6.byte_length() and String(
                                repl6[byte=close6 : close6 + 1]
                            ) != "}":
                                num6 += String(repl6[byte=close6 : close6 + 1])
                                close6 += 1
                            if close6 < repl6.byte_length():
                                gnum6 = Int(num6.copy()) if num6.byte_length() > 0 else -1
                                adv6 = close6 - ri6 + 1
                        elif nx6 >= "0" and nx6 <= "9":
                            gnum6 = Int(nx6.copy())
                        if gnum6 >= 0 and 2 * gnum6 + 1 < len(caps6):
                            var ga7 = caps6[2 * gnum6]
                            var gb7 = caps6[2 * gnum6 + 1]
                            if ga7 >= 0 and gb7 >= 0:
                                out6 += String(
                                    s6[byte = pos6 + ga7 : pos6 + gb7]
                                )
                            ri6 += adv6
                            continue
                    out6 += ch6
                    ri6 += 1
            if b6 > a6:
                pos6 = b6
            else:
                if b6 < s6.byte_length():
                    out6 += String(s6[byte=b6 : b6 + 1])
                pos6 = b6 + 1
                while pos6 < s6.byte_length() and (
                    Int(s6.as_bytes()[pos6]) & 0xC0
                ) == 0x80:
                    pos6 += 1
        return v_string(out6.copy())
    if name == "regexp.FindNamedSubmatch":
        var pat2 = _sarg(args.copy(), 0, name.copy())
        var s2 = _sarg(args.copy(), 1, name.copy())
        var re2 = Regex(pat2.copy())
        if re2.error.byte_length() > 0:
            return v_bottom("invalid regex: " + re2.error.copy())
        var caps2 = re2.search_caps(s2.copy())
        if len(caps2) == 0:
            return v_bottom("no match")
        var out2 = v_struct()
        for gi in range(1, len(re2.group_names)):
            var nm2 = re2.group_names[gi].copy()
            if nm2.byte_length() == 0:
                continue
            var a2 = caps2[2 * gi]
            var b2 = caps2[2 * gi + 1]
            if a2 < 0:
                struct_set(out2, nm2.copy(), v_string(String()))
            else:
                struct_set(out2, nm2.copy(), v_string(String(s2[byte=a2:b2])))
        return out2.copy()
    if name == "regexp.FindStringSubmatch" or name == "regexp.FindSubmatch":
        var pat3 = _sarg(args.copy(), 0, name.copy())
        var s3 = _sarg(args.copy(), 1, name.copy())
        var re3 = Regex(pat3.copy())
        if re3.error.byte_length() > 0:
            return v_bottom("invalid regex: " + re3.error.copy())
        var caps3 = re3.search_caps(s3.copy())
        if len(caps3) == 0:
            return v_bottom("no match")
        var items3 = List[Value]()
        for gi3 in range(len(caps3) // 2):
            var a3 = caps3[2 * gi3]
            var b3 = caps3[2 * gi3 + 1]
            if a3 < 0:
                items3.append(v_string(String()))
            else:
                items3.append(v_string(String(s3[byte=a3:b3])))
        return v_list(items3.copy())
    if name == "regexp.FindString" or name == "regexp.Find":
        var pat4 = _sarg(args.copy(), 0, name.copy())
        var s4 = _sarg(args.copy(), 1, name.copy())
        var re4 = Regex(pat4.copy())
        if re4.error.byte_length() > 0:
            return v_bottom("invalid regex: " + re4.error.copy())
        var caps4 = re4.search_caps(s4.copy())
        if len(caps4) == 0:
            return v_string(String())
        return v_string(String(s4[byte = caps4[0] : caps4[1]]))
    if name == "regexp.QuoteMeta":
        var s = _sarg(args.copy(), 0, name.copy())
        var out = String("")
        for i in range(s.byte_length()):
            var c = Int(s.as_bytes()[i])
            if c in (46, 43, 42, 63, 40, 41, 91, 93, 123, 125, 94, 36, 124, 92):
                out += "\\"
            out += String(s[byte = i : i + 1])
        return v_string(out.copy())
    # ---- encoding/json ----
    # Go pkg/encoding/json: Marshal/MarshalIndent Result is StringKind
    # (manual.go Marshal returns string), not bytes. Returning bytes
    # conflicts with string conjuncts (cycle/issue2627).
    if name == "encoding/json.Marshal":
        var v = _arg(args.copy(), 0, name.copy())
        try:
            return v_string(to_json(v.copy()))
        except e:
            var em = String(e)
            if "non-concrete" in em and "string" in em:
                return v_bottom(
                    "error in call to encoding/json.Marshal: cannot convert incomplete value \"string\" to JSON:"
                )
            if "non-concrete" in em:
                return v_bottom(
                    "error in call to encoding/json.Marshal: cannot convert incomplete value "
                    + describe(v.copy())
                    + " to JSON:"
                )
            return v_bottom("error in call to encoding/json.Marshal: " + em.copy())
    if name == "encoding/json.MarshalIndent":
        var v = _arg(args.copy(), 0, name.copy())
        try:
            return v_string(to_json(v.copy()))
        except e:
            return v_bottom(String(e))
    if name == "encoding/json.Unmarshal":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind != K_BYTES and v.kind != K_STRING:
            return v_bottom("encoding/json.Unmarshal expects bytes")
        try:
            return parse_json(v.s.copy())
        except e:
            return v_bottom(String(e))
    # ---- encoding/yaml (subset deferred: JSON-compatible YAML only) ----
    if name == "encoding/yaml.Marshal":
        var v = _arg(args.copy(), 0, name.copy())
        if (
            v.kind == K_KIND
            or v.kind == K_TOP
            or v.kind == K_BOUND
            or (v.kind == K_DISJ and v.default_idx < 0)
        ):
            return v_bottom(
                "error in call to encoding/yaml.Marshal: non-concrete argument 0:"
            )
        try:
            _yaml_check_concrete(v.copy())
            return v_string(_yaml_block(v.copy(), ""))
        except e:
            var em2 = String(e)
            if "incomplete value string" in em2:
                return v_bottom(
                    "error in call to encoding/yaml.Marshal: incomplete value string:"
                )
            return v_bottom("error in call to encoding/yaml.Marshal: " + em2.copy())
    if name == "encoding/yaml.MarshalStream":
        var v = _arg(args.copy(), 0, name.copy())
        if (
            v.kind == K_KIND
            or v.kind == K_TOP
            or v.kind == K_BOUND
            or (v.kind == K_DISJ and v.default_idx < 0)
        ):
            return v_bottom(
                "error in call to encoding/yaml.MarshalStream: non-concrete argument 0:"
            )
        if v.kind != K_LIST:
            return v_bottom(
                "error in call to encoding/yaml.MarshalStream: argument must be a list"
            )
        var stream_out = String("")
        for si3 in range(len(v.items)):
            var it3 = v.items[si3].copy()
            if (
                it3.kind == K_KIND
                or it3.kind == K_TOP
                or it3.kind == K_BOUND
                or (it3.kind == K_DISJ and it3.default_idx < 0)
            ):
                return v_bottom(
                    "error in call to encoding/yaml.MarshalStream: non-concrete argument 0:"
                )
            try:
                _yaml_check_concrete(it3.copy())
            except e:
                return v_bottom(
                    "error in call to encoding/yaml.MarshalStream: " + String(e)
                )
            if si3 > 0:
                stream_out += "---\n"
            stream_out += _yaml_block(it3.copy(), "")
        return v_string(stream_out.copy())
    if name == "text/template.Execute":
        if len(args) < 2:
            return v_bottom(
                "error in call to text/template.Execute: wrong number of arguments"
            )
        var t0 = _sarg(args.copy(), 0, name.copy())
        var d0 = _arg(args.copy(), 1, name.copy())
        return _template_execute(t0.copy(), d0.copy())
    if name == "text/template.HTMLEscape" or name == "text/template.JSEscape":
        var s0 = _sarg(args.copy(), 0, name.copy())
        return v_string(s0.copy())
    if name == "encoding/yaml.Unmarshal":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind != K_BYTES and v.kind != K_STRING:
            return v_bottom("encoding/yaml.Unmarshal expects bytes")
        try:
            return parse_json(v.s.copy())
        except e:
            return v_bottom(String(e))
    # ---- encoding/hex ----
    if name == "encoding/hex.Encode":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind != K_BYTES and v.kind != K_STRING:
            return v_bottom("encoding/hex.Encode expects bytes")
        return v_string(_hex_encode(v.s.copy()))
    if name == "encoding/hex.Decode":
        var s = _sarg(args.copy(), 0, name.copy())
        try:
            return v_bytes(_hex_decode(s.copy()))
        except e:
            return v_bottom(String(e))
    # ---- encoding/base64 ----
    if name == "encoding/base64.Encode":
        var v = _arg(args.copy(), len(args) - 1, name.copy())
        if v.kind != K_BYTES and v.kind != K_STRING:
            return v_bottom("encoding/base64.Encode expects bytes")
        return v_string(_b64_encode(v.s.copy()))
    if name == "encoding/base64.Decode":
        var s = _sarg(args.copy(), len(args) - 1, name.copy())
        try:
            return v_bytes(_b64_decode(s.copy()))
        except e:
            return v_bottom(String(e))
    # ---- strconv ----
    if name == "strconv.Atoi":
        var s = _sarg(args.copy(), 0, name.copy())
        var neg = False
        var i0 = 0
        if s.byte_length() > 0 and Int(s.as_bytes()[0]) == 45:
            neg = True
            i0 = 1
        var v = 0
        for i in range(i0, s.byte_length()):
            var c = Int(s.as_bytes()[i])
            if c < 48 or c > 57:
                return v_bottom("strconv.Atoi: invalid syntax")
            v = v * 10 + (c - 48)
        return v_int(-v if neg else v)
    if name == "strconv.Itoa":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind != K_INT:
            return v_bottom("strconv.Itoa expects an int")
        return v_string(String(v.i).copy())
    if name == "strconv.ParseInt":
        var s = _sarg(args.copy(), 0, name.copy())
        var neg = False
        var i0 = 0
        if s.byte_length() > 0 and Int(s.as_bytes()[0]) == 45:
            neg = True
            i0 = 1
        var v = 0
        for i in range(i0, s.byte_length()):
            var c = Int(s.as_bytes()[i])
            if c < 48 or c > 57:
                return v_bottom("strconv.ParseInt: invalid syntax")
            v = v * 10 + (c - 48)
        return v_int(-v if neg else v)
    if name == "strconv.FormatInt":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind != K_INT:
            return v_bottom("strconv.FormatInt expects an int")
        return v_string(String(v.i).copy())
    if name == "strconv.ParseFloat":
        var s = _sarg(args.copy(), 0, name.copy())
        var fv = _parse_simple_float(s.copy())
        return v_float(fv)
    if name == "strconv.FormatFloat":
        var f = _farg(args.copy(), 0, name.copy())
        return v_string(_format_simple_float(f))
    if name == "strconv.Quote":
        var s = _sarg(args.copy(), 0, name.copy())
        return v_string(to_json(v_string(s.copy())).copy())
    if name == "strconv.Unquote":
        var s = _sarg(args.copy(), 0, name.copy())
        try:
            var v = parse_json(s.copy())
            if v.kind == K_STRING:
                return v.copy()
            return v_bottom("strconv.Unquote: not a quoted string")
        except e:
            return v_bottom(String(e))
    # ---- struct ----
    if name == "struct.MinFields" or name == "struct.MaxFields":
        var nv = _arg(args.copy(), 0, name.copy())
        if nv.kind != K_INT:
            return v_bottom(name + " expects an int")
        var op = ">=" if name == "struct.MinFields" else "<="
        return v_bound("len" + op, nv.copy())
    if name == "struct.Fields" or name == "struct.DeclFields":
        var v = _arg(args.copy(), 0, name.copy())
        if v.kind != K_STRUCT:
            return v_bottom(name + " expects a struct")
        var out = List[Value]()
        for nm in v.names:
            if nm != "_":
                out.append(v_string(nm.copy()))
        return v_list(out.copy())
    # Validator constructors return func values checked at unify time.
    if (
        name == "list.UniqueItems"
        or name == "list.NonEmpty"
        or name == "net.IP"
        or name == "net.IPv4"
        or name == "net.IPv6"
        or name == "net.IPCIDR"
        or name == "net.IPPrefix"
        or name == "net.IPPort"
    ):
        return v_func(name.copy())
    if name == "list.Ascending" or name == "list.Descending":
        return v_func(name.copy())
    if name == "list.IsSorted":
        var ord = _arg(args.copy(), 0, name.copy())
        var dir = "asc"
        if ord.s == "list.Descending":
            dir = "desc"
        return v_func(name.copy() + ":" + dir.copy())
    if name == "math.MultipleOf":
        var dn = _arg(args.copy(), 0, name.copy())
        return v_func(name.copy() + ":" + describe(dn.copy()))
    if name == "strings.MinRunes" or name == "strings.MaxRunes":
        var nn = _arg(args.copy(), 0, name.copy())
        return v_func(name.copy() + ":" + describe(nn.copy()))
    return v_bottom("unsupported stdlib function " + name.copy())


def _parse_simple_float(text: String) -> Float64:
    var v = 0.0
    var frac = 0
    var seen_dot = False
    var exp = 0
    var neg = False
    var i = 0
    if text.byte_length() > 0 and Int(text.as_bytes()[0]) == 45:
        neg = True
        i = 1
    while i < text.byte_length():
        var c = Int(text.as_bytes()[i])
        if c == 46:
            seen_dot = True
        elif c == 101 or c == 69:
            i += 1
            var eneg = False
            if i < text.byte_length() and Int(text.as_bytes()[i]) == 45:
                eneg = True
                i += 1
            var e = 0
            while i < text.byte_length():
                e = e * 10 + (Int(text.as_bytes()[i]) - 48)
                i += 1
            exp = -e if eneg else e
            break
        else:
            v = v * 10.0 + Float64(c - 48)
            if seen_dot:
                frac += 1
        i += 1
    var scale = 1.0
    for _ in range(frac):
        scale *= 10.0
    v /= scale
    if exp > 0:
        for _ in range(exp):
            v *= 10.0
    elif exp < 0:
        for _ in range(-exp):
            v /= 10.0
    return -v if neg else v


def _format_simple_float(f: Float64) -> String:
    if f == Float64(Int(f)) and f < 1e15 and f > -1e15:
        return String(Int(f)).copy()
    return String(f).copy()
