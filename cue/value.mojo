# CUE values and unification.
# A Value is a tagged union. Structs keep insertion order (names) plus a
# lookup Dict. K_KIND values are type constraints (`string`, `int`, ...);
# K_TOP is `_`. Disjunctions keep their options and an optional default
# index (from the `*x | y` syntax). Bottom (K_BOTTOM) carries an error.

comptime K_NULL: Int = 0
comptime K_BOOL: Int = 1
comptime K_INT: Int = 2
comptime K_FLOAT: Int = 3
comptime K_STRING: Int = 4
comptime K_BYTES: Int = 5
comptime K_LIST: Int = 6
comptime K_STRUCT: Int = 7
comptime K_DISJ: Int = 8
comptime K_BOTTOM: Int = 9
comptime K_KIND: Int = 10
comptime K_TOP: Int = 11


struct Value(Copyable, Movable):
    var kind: Int
    var b: Bool
    var i: Int
    var f: Float64
    var s: String
    var items: List[Value]
    var names: List[String]
    var vals: Dict[String, Value]
    var closed: Bool
    var optional: List[String]
    var required: List[String]
    var err: String
    var is_default: Bool
    var default_idx: Int

    def __init__(out self, kind: Int):
        self.kind = kind
        self.b = False
        self.i = 0
        self.f = 0.0
        self.s = String("")
        self.items = List[Value]()
        self.names = List[String]()
        self.vals = Dict[String, Value]()
        self.closed = False
        self.optional = List[String]()
        self.required = List[String]()
        self.err = String("")
        self.is_default = False
        self.default_idx = -1


def v_null() -> Value:
    return Value(K_NULL)


def v_bool(x: Bool) -> Value:
    var v = Value(K_BOOL)
    v.b = x
    return v.copy()


def v_int(x: Int) -> Value:
    var v = Value(K_INT)
    v.i = x
    return v.copy()


def v_float(x: Float64) -> Value:
    var v = Value(K_FLOAT)
    v.f = x
    return v.copy()


def v_string(x: String) -> Value:
    var v = Value(K_STRING)
    v.s = x.copy()
    return v.copy()


def v_bytes(x: String) -> Value:
    var v = Value(K_BYTES)
    v.s = x.copy()
    return v.copy()


def v_list(items: List[Value]) -> Value:
    var v = Value(K_LIST)
    v.items = items.copy()
    return v.copy()


def v_struct() -> Value:
    return Value(K_STRUCT)


def v_bottom(msg: String) -> Value:
    var v = Value(K_BOTTOM)
    v.err = msg.copy()
    return v.copy()


def v_kind(name: String) -> Value:
    var v = Value(K_KIND)
    v.s = name.copy()
    return v.copy()


def v_top() -> Value:
    return Value(K_TOP)


def v_disj(opts: List[Value], default_idx: Int) -> Value:
    var v = Value(K_DISJ)
    v.items = opts.copy()
    v.default_idx = default_idx
    return v.copy()


def _name_in(names: List[String], name: String) -> Bool:
    for n in names:
        if n == name:
            return True
    return False


def struct_has(v: Value, name: String) -> Bool:
    if v.kind != K_STRUCT:
        return False
    return _name_in(v.names, name)


def struct_get(v: Value, name: String) raises -> Value:
    return v.vals[name].copy()


def struct_set(mut v: Value, name: String, val: Value):
    if not _name_in(v.names, name):
        v.names.append(name.copy())
    v.vals[name] = val.copy()


def struct_add_optional(mut v: Value, name: String):
    if not _name_in(v.optional, name) and not _name_in(v.required, name):
        v.optional.append(name.copy())


def struct_add_required(mut v: Value, name: String):
    if not _name_in(v.required, name):
        v.required.append(name.copy())
    # required wins over optional
    var kept = List[String]()
    for n in v.optional:
        if n != name:
            kept.append(n.copy())
    v.optional = kept.copy()


def is_hidden_name(name: String) -> Bool:
    if name.byte_length() == 0:
        return False
    var c0 = String(name[byte=0:1])
    return c0 == "_" or c0 == "#"


def kind_name(k: Int) -> String:
    if k == K_NULL:
        return "null"
    if k == K_BOOL:
        return "bool"
    if k == K_INT:
        return "int"
    if k == K_FLOAT:
        return "float"
    if k == K_STRING:
        return "string"
    if k == K_BYTES:
        return "bytes"
    if k == K_LIST:
        return "list"
    if k == K_STRUCT:
        return "struct"
    if k == K_DISJ:
        return "disjunction"
    if k == K_KIND:
        return "type"
    if k == K_TOP:
        return "_"
    return "bottom"


def describe(v: Value) -> String:
    if v.kind == K_INT:
        return String(v.i)
    if v.kind == K_FLOAT:
        return _format_float(v.f)
    if v.kind == K_STRING:
        return '"' + v.s + '"'
    if v.kind == K_BOOL:
        return "true" if v.b else "false"
    if v.kind == K_NULL:
        return "null"
    if v.kind == K_KIND or v.kind == K_TOP:
        return v.s if v.kind == K_KIND else "_"
    return kind_name(v.kind)


def _format_float(x: Float64) -> String:
    # Integral floats print with .0; others via String(x).
    var ix = Int(x)
    if Float64(ix) == x and ix < 1000000000000000 and ix > -1000000000000000:
        return String(ix) + ".0"
    return String(x)


def _kind_matches(want: String, v: Value) -> Bool:
    if want == "string":
        return v.kind == K_STRING
    if want == "int":
        return v.kind == K_INT
    if want == "float":
        return v.kind == K_FLOAT
    if want == "bool":
        return v.kind == K_BOOL
    if want == "bytes":
        return v.kind == K_BYTES
    if want == "number":
        return v.kind == K_INT or v.kind == K_FLOAT
    if want == "null":
        return v.kind == K_NULL
    return False


def _unify_kind(a: Value, b: Value) raises -> Value:
    # One side is a K_KIND constraint.
    var want = a.s.copy()
    var other = b.copy()
    if a.kind != K_KIND:
        want = b.s.copy()
        other = a.copy()
    if other.kind == K_KIND:
        if want == other.s:
            return other.copy()
        if want == "number" or other.s == "number":
            if want == "int" or want == "float" or other.s == "int" or other.s == "float":
                return v_kind(want if other.s == "number" else other.s)
        return v_bottom("conflicting types " + want + " and " + other.s)
    if _kind_matches(want, other):
        return other.copy()
    if other.kind == K_TOP:
        return v_kind(want)
    return v_bottom(describe(other) + " does not conform to " + want)


def _unify_structs(a: Value, b: Value) raises -> Value:
    var out = v_struct()
    out.closed = a.closed or b.closed
    for n in a.optional:
        struct_add_optional(out, n)
    for n in b.optional:
        struct_add_optional(out, n)
    for n in a.required:
        struct_add_required(out, n)
    for n in b.required:
        struct_add_required(out, n)
    for name in a.names:
        if _name_in(b.names, name):
            var u = unify(a.vals[name].copy(), b.vals[name].copy())
            if u.kind == K_BOTTOM:
                return v_bottom("field '" + name + "': " + u.err)
            struct_set(out, name, u)
        else:
            if b.closed:
                return v_bottom("field '" + name + "' not allowed in closed struct")
            struct_set(out, name, a.vals[name].copy())
    for name in b.names:
        if not _name_in(a.names, name):
            if a.closed:
                return v_bottom("field '" + name + "' not allowed in closed struct")
            struct_set(out, name, b.vals[name].copy())
    return out.copy()


def unify(a_in: Value, b_in: Value) raises -> Value:
    var a = a_in.copy()
    var b = b_in.copy()
    if a.kind == K_BOTTOM:
        return a.copy()
    if b.kind == K_BOTTOM:
        return b.copy()
    if a.kind == K_TOP:
        return b.copy()
    if b.kind == K_TOP:
        return a.copy()
    if a.kind == K_DISJ or b.kind == K_DISJ:
        var ao = List[Value]()
        var bo = List[Value]()
        if a.kind == K_DISJ:
            ao = a.items.copy()
        else:
            ao.append(a.copy())
        if b.kind == K_DISJ:
            bo = b.items.copy()
        else:
            bo.append(b.copy())
        var results = List[Value]()
        var def_idx = -1
        for i in range(len(ao)):
            for j in range(len(bo)):
                var u = unify(ao[i].copy(), bo[j].copy())
                if u.kind != K_BOTTOM:
                    if def_idx < 0 and ((a.kind == K_DISJ and a.default_idx == i) or
                                       (b.kind == K_DISJ and b.default_idx == j) or
                                       ao[i].is_default or bo[j].is_default):
                        def_idx = len(results)
                    results.append(u.copy())
        if len(results) == 0:
            return v_bottom("conflicting values " + describe(a) + " and " + describe(b))
        if len(results) == 1 and def_idx < 0:
            return results[0].copy()
        if len(results) == 1:
            var single = results.copy()
            return single[0].copy()
        return v_disj(results, def_idx)
    if a.kind == K_KIND or b.kind == K_KIND:
        return _unify_kind(a, b)
    if a.kind == K_STRUCT and b.kind == K_STRUCT:
        return _unify_structs(a, b)
    if a.kind == K_LIST and b.kind == K_LIST:
        if len(a.items) != len(b.items):
            return v_bottom("conflicting list lengths " + String(len(a.items)) +
                            " and " + String(len(b.items)))
        var out = List[Value]()
        for i in range(len(a.items)):
            var u = unify(a.items[i].copy(), b.items[i].copy())
            if u.kind == K_BOTTOM:
                return v_bottom("list element " + String(i) + ": " + u.err)
            out.append(u.copy())
        return v_list(out)
    # Numeric cross-kind equality.
    var a_num = a.kind == K_INT or a.kind == K_FLOAT
    var b_num = b.kind == K_INT or b.kind == K_FLOAT
    if a_num and b_num:
        var af = Float64(a.i) if a.kind == K_INT else a.f
        var bf = Float64(b.i) if b.kind == K_INT else b.f
        if af == bf:
            if a.kind == K_INT and b.kind == K_INT:
                return a.copy()
            return v_float(af)
        return v_bottom("conflicting values " + describe(a) + " and " + describe(b))
    if a.kind == b.kind:
        if a.kind == K_STRING or a.kind == K_BYTES:
            if a.s != b.s:
                return v_bottom("conflicting values " + describe(a) + " and " + describe(b))
            return a.copy()
        if a.kind == K_BOOL:
            if a.b != b.b:
                return v_bottom("conflicting values " + describe(a) + " and " + describe(b))
            return a.copy()
        if a.kind == K_NULL:
            return a.copy()
    return v_bottom("conflicting values " + describe(a) + " and " + describe(b))


def value_errors(v: Value, path: String) raises -> List[String]:
    var out = List[String]()
    if v.kind == K_BOTTOM:
        out.append(path + ": " + v.err)
        return out.copy()
    if v.kind == K_DISJ:
        for opt in v.items:
            if len(value_errors(opt.copy(), path)) == 0:
                return out.copy()
        out.append(path + ": no valid alternative in disjunction")
        return out.copy()
    if v.kind == K_STRUCT:
        for name in v.required:
            if not struct_has(v, name):
                out.append(path + "." + name + ": required field missing")
        for name in v.names:
            var child_path = name if path == "" else path + "." + name
            var errs = value_errors(v.vals[name].copy(), child_path)
            for e in errs:
                out.append(e.copy())
        return out.copy()
    if v.kind == K_LIST:
        for i in range(len(v.items)):
            var errs = value_errors(v.items[i].copy(), path + "[" + String(i) + "]")
            for e in errs:
                out.append(e.copy())
        return out.copy()
    return out.copy()


def validate(v: Value) raises -> List[String]:
    return value_errors(v.copy(), "")


def is_concrete(v: Value) raises -> Bool:
    if v.kind == K_INT or v.kind == K_FLOAT or v.kind == K_STRING:
        return True
    if v.kind == K_BOOL or v.kind == K_NULL or v.kind == K_BYTES:
        return True
    if v.kind == K_LIST:
        for it in v.items:
            if not is_concrete(it.copy()):
                return False
        return True
    if v.kind == K_STRUCT:
        for name in v.required:
            if not struct_has(v, name):
                return False
        for name in v.names:
            if is_hidden_name(name):
                continue
            if not is_concrete(v.vals[name].copy()):
                return False
        return True
    if v.kind == K_DISJ:
        if v.default_idx >= 0 and v.default_idx < len(v.items):
            return is_concrete(v.items[v.default_idx].copy())
        for opt in v.items:
            if is_concrete(opt.copy()):
                return True
        return False
    return False


def _pick_disj(v: Value) raises -> Value:
    if v.default_idx >= 0 and v.default_idx < len(v.items):
        return v.items[v.default_idx].copy()
    var found = -1
    for i in range(len(v.items)):
        if is_concrete(v.items[i].copy()):
            if found >= 0:
                return v.copy()
            found = i
    if found >= 0:
        return v.items[found].copy()
    return v.copy()


def _escape_json_string(s: String) -> String:
    var out = String("\"")
    for i in range(s.byte_length()):
        var b = Int(s.as_bytes()[i])
        if b == 34:
            out += "\\\""
        elif b == 92:
            out += "\\\\"
        elif b == 10:
            out += "\\n"
        elif b == 13:
            out += "\\r"
        elif b == 9:
            out += "\\t"
        elif b < 32:
            out += "\\u00" + _hex2(b)
        else:
            out += String(s[byte=i:i + 1])
    out += "\""
    return out


def _hex2(b: Int) -> String:
    var digits = String("0123456789abcdef")
    return String(digits[byte=b // 16:b // 16 + 1]) + String(digits[byte=b % 16:b % 16 + 1])


def to_json(v_in: Value) raises -> String:
    var v = v_in.copy()
    if v.kind == K_DISJ:
        v = _pick_disj(v)
    if v.kind == K_BOTTOM:
        raise Error("cannot export bottom value as JSON: " + v.err)
    if v.kind == K_KIND or v.kind == K_TOP:
        raise Error("cannot export non-concrete " + describe(v) + " as JSON")
    if v.kind == K_NULL:
        return String("null")
    if v.kind == K_BOOL:
        return String("true") if v.b else String("false")
    if v.kind == K_INT:
        return String(v.i)
    if v.kind == K_FLOAT:
        return _format_float(v.f)
    if v.kind == K_STRING or v.kind == K_BYTES:
        return _escape_json_string(v.s)
    if v.kind == K_LIST:
        var parts = List[String]()
        for it in v.items:
            parts.append(to_json(it.copy()))
        return "[" + _join(parts, ", ") + "]"
    # struct
    var parts = List[String]()
    for name in v.names:
        if is_hidden_name(name):
            continue
        parts.append(_escape_json_string(name) + ": " + to_json(v.vals[name].copy()))
    return "{" + _join(parts, ", ") + "}"


def _join(parts: List[String], sep: String) -> String:
    var out = String("")
    for i in range(len(parts)):
        if i > 0:
            out += sep
        out += parts[i]
    return out


def _quote_cue(s: String) -> String:
    return _escape_json_string(s)


def _cue_label(name: String) -> String:
    var ok = name.byte_length() > 0
    for i in range(name.byte_length()):
        var b = Int(name.as_bytes()[i])
        var good = (b >= 65 and b <= 90) or (b >= 97 and b <= 122) or (b >= 48 and b <= 57) or b == 95 or b == 45
        if not good:
            ok = False
    if ok:
        var c0 = Int(name.as_bytes()[0])
        if c0 >= 48 and c0 <= 57:
            ok = False
    return name if ok else _quote_cue(name)


def to_cue(v_in: Value) raises -> String:
    var v = v_in.copy()
    if v.kind == K_DISJ:
        var parts = List[String]()
        for i in range(len(v.items)):
            var p = to_cue(v.items[i].copy())
            if i == v.default_idx:
                var marked = String("*") + p
                p = marked
            parts.append(p)
        return _join(parts, " | ")
    if v.kind == K_BOTTOM:
        return "_|_ (" + v.err + ")"
    if v.kind == K_NULL:
        return String("null")
    if v.kind == K_BOOL:
        return String("true") if v.b else String("false")
    if v.kind == K_INT:
        return String(v.i)
    if v.kind == K_FLOAT:
        return _format_float(v.f)
    if v.kind == K_STRING:
        return _quote_cue(v.s)
    if v.kind == K_BYTES:
        return 'b"' + v.s + '"'
    if v.kind == K_KIND:
        return v.s.copy()
    if v.kind == K_TOP:
        return String("_")
    if v.kind == K_LIST:
        var parts = List[String]()
        for it in v.items:
            parts.append(to_cue(it.copy()))
        return "[" + _join(parts, ", ") + "]"
    var parts = List[String]()
    for name in v.names:
        var lbl = _cue_label(name)
        if _name_in(v.required, name):
            lbl += "!"
        elif _name_in(v.optional, name):
            lbl += "?"
        parts.append("  " + lbl + ": " + to_cue(v.vals[name].copy()))
    if len(parts) == 0:
        return String("{}")
    return "{\n" + _join(parts, "\n") + "\n}"
