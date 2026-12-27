# CUE values and unification.
# A Value is a tagged union. Structs keep insertion order (names) plus a
# lookup Dict. K_KIND values are type constraints (`string`, `int`, ...);
# K_TOP is `_`. Disjunctions keep their options and an optional default
# index (from the `*x | y` syntax). Bottom (K_BOTTOM) carries an error.

from .regex import Regex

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
comptime K_BOUND: Int = 12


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
    var pat_labels: List[Value]
    var pat_vals: List[Value]
    var pat_groups: List[Int]
    var pat_closed: List[Bool]
    var open_tail: Bool
    var tail_vals: List[Value]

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
        self.pat_labels = List[Value]()
        self.pat_vals = List[Value]()
        self.pat_groups = List[Int]()
        self.pat_closed = List[Bool]()
        self.open_tail = False
        self.tail_vals = List[Value]()  # empty means top; see tail_value()

    # --- cue-py Value API mirror ---
    def unify(self, other: Value) raises -> Value:
        return unify(self.copy(), other.copy())

    def lookup(self, path: String) raises -> Value:
        var cur = self.copy()
        var parts = _split_dot(path)
        for p in parts:
            if cur.kind == K_BOTTOM:
                return cur.copy()
            if cur.kind != K_STRUCT:
                return v_bottom(
                    "lookup '" + p + "' on non-struct " + kind_name(cur.kind)
                )
            if not struct_has(cur, p):
                return v_bottom("field '" + p + "' not found")
            cur = struct_get(cur, p)
        return cur.copy()

    def cue_kind(self) raises -> Int:
        return _concrete_kind(self.copy())

    def incomplete_kind(self) raises -> Int:
        return _incomplete_kind(self.copy())

    def to_int(self) raises -> Int:
        if self.kind == K_INT:
            return self.i
        if self.kind == K_DISJ:
            var picked = _pick_disj(self.copy())
            if picked.kind == K_INT:
                return picked.i
        raise Error("cannot decode " + describe(self.copy()) + " as int")

    def to_unsigned(self) raises -> Int:
        var v = self.to_int()
        if v < 0:
            raise Error("cannot decode negative value as unsigned")
        return v

    def to_bool(self) raises -> Bool:
        if self.kind == K_BOOL:
            return self.b
        if self.kind == K_DISJ:
            var picked = _pick_disj(self.copy())
            if picked.kind == K_BOOL:
                return picked.b
        raise Error("cannot decode " + describe(self.copy()) + " as bool")

    def to_float(self) raises -> Float64:
        if self.kind == K_FLOAT:
            return self.f
        if self.kind == K_DISJ:
            var picked = _pick_disj(self.copy())
            if picked.kind == K_FLOAT:
                return picked.f
        raise Error("cannot decode " + describe(self.copy()) + " as float")

    def to_str(self) raises -> String:
        if self.kind == K_STRING:
            return self.s.copy()
        if self.kind == K_DISJ:
            var picked = _pick_disj(self.copy())
            if picked.kind == K_STRING:
                return picked.s.copy()
        raise Error("cannot decode " + describe(self.copy()) + " as string")

    def to_bytes(self) raises -> String:
        if self.kind == K_BYTES:
            return self.s.copy()
        if self.kind == K_DISJ:
            var picked = _pick_disj(self.copy())
            if picked.kind == K_BYTES:
                return picked.s.copy()
        raise Error("cannot decode " + describe(self.copy()) + " as bytes")

    def to_json(self) raises -> String:
        return to_json(self.copy())

    def default(self) raises -> Tuple[Bool, Value]:
        if (
            self.kind == K_DISJ
            and self.default_idx >= 0
            and self.default_idx < len(self.items)
        ):
            return (True, self.items[self.default_idx].copy())
        return (False, v_top())

    def value_error(self) raises -> String:
        if self.kind == K_BOTTOM:
            return self.err.copy()
        var errs = value_errors(self.copy(), "")
        if len(errs) > 0:
            return errs[0].copy()
        return String("")

    def validate(self) raises:
        var errs = value_errors(self.copy(), "")
        if len(errs) > 0:
            raise Error(errs[0])

    def check_schema(self, schema: Value) raises:
        var u = unify(self.copy(), schema.copy())
        if u.kind == K_BOTTOM:
            raise Error(u.err)
        var errs = value_errors(u.copy(), "")
        if len(errs) > 0:
            raise Error(errs[0])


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


def v_bound(op: String, operand: Value) -> Value:
    var v = Value(K_BOUND)
    v.s = op.copy()
    v.items.append(operand.copy())
    return v.copy()


def _split_dot(path: String) raises -> List[String]:
    var out = List[String]()
    if path.byte_length() == 0:
        return out.copy()
    var cur = String("")
    for i in range(path.byte_length()):
        var ch = String(path[byte = i : i + 1])
        if ch == ".":
            out.append(cur.copy())
            cur = String("")
        else:
            cur += ch
    out.append(cur.copy())
    return out.copy()


def _kind_name_code(name: String) -> Int:
    if name == "null":
        return K_NULL
    if name == "bool":
        return K_BOOL
    if name == "int" or (name.byte_length() > 3 and String(name[byte=0:3]) == "int"):
        return K_INT
    if name == "uint" or (name.byte_length() > 4 and String(name[byte=0:4]) == "uint"):
        return K_INT
    if name == "float" or (
        name.byte_length() > 5 and String(name[byte=0:5]) == "float"
    ):
        return K_FLOAT
    if name == "string":
        return K_STRING
    if name == "bytes":
        return K_BYTES
    if name == "number":
        return 20  # KIND_NUMBER, defined in kind.mojo terms
    return K_BOTTOM


def _concrete_kind(v: Value) raises -> Int:
    if v.kind == K_DISJ:
        if v.default_idx >= 0 and v.default_idx < len(v.items):
            return _concrete_kind(v.items[v.default_idx].copy())
        var picked = _pick_disj(v.copy())
        if picked.kind != K_DISJ:
            return _concrete_kind(picked)
        return K_BOTTOM
    if v.kind == K_KIND or v.kind == K_TOP or v.kind == K_BOUND:
        return K_BOTTOM
    return v.kind


def _incomplete_kind(v: Value) raises -> Int:
    if v.kind == K_KIND:
        return _kind_name_code(v.s)
    if v.kind == K_BOUND:
        if len(v.items) > 0:
            return _incomplete_kind(v.items[0].copy())
        return 20
    if v.kind == K_DISJ:
        if v.default_idx >= 0 and v.default_idx < len(v.items):
            return _incomplete_kind(v.items[v.default_idx].copy())
        if len(v.items) > 0:
            return _incomplete_kind(v.items[0].copy())
        return K_BOTTOM
    return v.kind


def value_eq(a: Value, b: Value) raises -> Bool:
    if a.kind == K_BOTTOM and b.kind == K_BOTTOM:
        return True
    return to_cue(a.copy()) == to_cue(b.copy())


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
    if k == K_BOUND:
        return "number"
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
    if v.kind == K_BOUND:
        if len(v.items) > 0 and v.items[0].kind == K_BOUND:
            var bparts2 = List[String]()
            for p2 in v.items:
                bparts2.append(describe(p2.copy()))
            return _join(bparts2.copy(), " & ")
        if len(v.items) > 0:
            return v.s + describe(v.items[0].copy())
        return v.s + "_"
    return kind_name(v.kind)


def _format_float(x: Float64) -> String:
    # Integral floats print with .0; others via String(x).
    var ix = Int(x)
    if Float64(ix) == x and ix < 1000000000000000 and ix > -1000000000000000:
        return String(ix) + ".0"
    return String(x)


def _kind_bits(name: String, prefix_len: Int) -> Int:
    var bits = 0
    for i in range(prefix_len, name.byte_length()):
        var c = Int(name.as_bytes()[i])
        if c < 48 or c > 57:
            return 0
        bits = bits * 10 + (c - 48)
    return bits


def _int_kind_matches(want: String, v: Value) -> Bool:
    # want is intN/uintN (N bits). Bare int handled by caller.
    if v.kind != K_INT:
        return False
    var is_uint = String(want[byte=0:4]) == "uint"
    var bits = _kind_bits(want, 4 if is_uint else 3)
    if bits <= 0:
        return False
    if is_uint:
        if v.i < 0:
            return False
        if bits >= 63:
            return True
        var maxv = 1
        for _ in range(bits):
            maxv = maxv * 2
        return v.i < maxv
    if bits >= 64:
        return True
    var half = 1
    for _ in range(bits - 1):
        half = half * 2
    return v.i >= -half and v.i < half


def _is_sized_int_kind(name: String) -> Bool:
    if name.byte_length() > 4 and String(name[byte=0:4]) == "uint":
        return _kind_bits(name, 4) > 0
    if name.byte_length() > 3 and String(name[byte=0:3]) == "int":
        return _kind_bits(name, 3) > 0
    return False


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
    if _is_sized_int_kind(want):
        return _int_kind_matches(want, v)
    if want == "float32" or want == "float64":
        return v.kind == K_FLOAT
    return False


def _bound_pairs(v: Value) -> List[Value]:
    # Flatten a bound (possibly merged) into single-bound values.
    var out = List[Value]()
    if v.kind != K_BOUND:
        return out.copy()
    if len(v.items) > 0 and v.items[0].kind == K_BOUND:
        for it in v.items:
            for p in _bound_pairs(it.copy()):
                out.append(p.copy())
        return out.copy()
    out.append(v.copy())
    return out.copy()


def _bound_satisfied(bound: Value, v: Value) -> Bool:
    for b in _bound_pairs(bound.copy()):
        var operand = b.items[0].copy()
        if b.s == "=~":
            if v.kind != K_STRING and v.kind != K_BYTES:
                return False
            if operand.kind != K_STRING and operand.kind != K_BYTES:
                return False
            var re = Regex(operand.s.copy())
            if re.error.byte_length() > 0:
                return False
            if not re.search(v.s.copy()):
                return False
            continue
        var x: Float64 = Float64(v.i) if v.kind == K_INT else v.f
        var y: Float64 = Float64(operand.i) if operand.kind == K_INT else operand.f
        if b.s == "<" and not (x < y):
            return False
        if b.s == "<=" and not (x <= y):
            return False
        if b.s == ">" and not (x > y):
            return False
        if b.s == ">=" and not (x >= y):
            return False
    return True


def _unify_bound(a: Value, b: Value) raises -> Value:
    var bound = a.copy()
    var other = b.copy()
    if a.kind != K_BOUND:
        bound = b.copy()
        other = a.copy()
    if other.kind == K_BOUND:
        var merged = Value(K_BOUND)
        merged.s = String("&")
        for p in _bound_pairs(bound.copy()):
            merged.items.append(p.copy())
        for p in _bound_pairs(other.copy()):
            merged.items.append(p.copy())
        return merged.copy()
    if other.kind == K_TOP:
        return bound.copy()
    if other.kind == K_KIND:
        return bound.copy()
    if (
        other.kind == K_INT
        or other.kind == K_FLOAT
        or other.kind == K_STRING
        or other.kind == K_BYTES
    ):
        if _bound_satisfied(bound.copy(), other.copy()):
            return other.copy()
        return v_bottom(
            "invalid value "
            + describe(other.copy())
            + ": out of bound "
            + describe(bound.copy())
        )
    return v_bottom(
        "conflicting values " + describe(a.copy()) + " and " + describe(b.copy())
    )


def _base_type_name(name: String) -> String:
    var code = _kind_name_code(name)
    if code == 20:
        return "number"
    return kind_name(code)


def _type_name(v: Value) -> String:
    if v.kind == K_KIND:
        return _base_type_name(v.s)
    if v.kind == K_BOUND:
        return "number"
    return kind_name(v.kind)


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
            if (
                want == "int"
                or want == "float"
                or other.s == "int"
                or other.s == "float"
            ):
                return v_kind(want if other.s == "number" else other.s)
        if (_is_sized_int_kind(want) or want == "int") and (
            _is_sized_int_kind(other.s) or other.s == "int"
        ):
            var wb = _kind_bits(want, 4) if String(
                want[byte=0:1]
            ) == "u" else _kind_bits(want, 3)
            var ob = _kind_bits(other.s, 4) if String(
                other.s[byte=0:1]
            ) == "u" else _kind_bits(other.s, 3)
            if want == "int":
                wb = 1000
            if other.s == "int":
                ob = 1000
            return v_kind(want if wb <= ob else other.s)
        return v_bottom(
            "conflicting values "
            + want
            + " and "
            + other.s
            + " (mismatched types "
            + _base_type_name(want)
            + " and "
            + _base_type_name(other.s)
            + ")"
        )
    if _kind_matches(want, other):
        return other.copy()
    if other.kind == K_TOP:
        return v_kind(want)
    return v_bottom(
        "conflicting values "
        + describe(other.copy())
        + " and "
        + want
        + " (mismatched types "
        + kind_name(other.kind)
        + " and "
        + _base_type_name(want)
        + ")"
    )


def tail_value(v: Value) -> Value:
    if len(v.tail_vals) > 0:
        return v.tail_vals[0].copy()
    return v_top()


def set_tail(mut v: Value, t: Value):
    v.tail_vals = List[Value]()
    v.tail_vals.append(t.copy())


def pattern_matches(label: Value, name: String) -> Bool:
    if label.kind == K_KIND:
        if label.s == "string":
            return not is_hidden_name(name)
        return False
    if label.kind == K_STRING:
        return label.s == name
    if label.kind == K_TOP:
        return True
    if label.kind == K_BOUND and label.s == "=~" and len(label.items) > 0:
        var pat = label.items[0].copy()
        if pat.kind == K_STRING or pat.kind == K_BYTES:
            var re = Regex(pat.s.copy())
            if re.error.byte_length() > 0:
                return False
            return re.search(name.copy())
    return False


def apply_patterns(mut st: Value) raises -> Bool:
    # Unify each field with every matching pattern constraint.
    # Returns False (struct replaced by bottom content) on conflict:
    # caller checks kind via struct_bottom_error.
    var ok = True
    for pi in range(len(st.pat_labels)):
        var label = st.pat_labels[pi].copy()
        var pval = st.pat_vals[pi].copy()
        for name in st.names:
            if pattern_matches(label.copy(), name):
                var u = unify(st.vals[name].copy(), pval.copy())
                if u.kind == K_BOTTOM:
                    st.vals[name] = v_bottom("field '" + name + "': " + u.err)
                    ok = False
                else:
                    st.vals[name] = u.copy()
    return ok


def struct_add_pattern(mut st: Value, label: Value, val: Value):
    st.pat_labels.append(label.copy())
    st.pat_vals.append(val.copy())
    st.pat_groups.append(0)
    st.pat_closed.append(st.closed)


def _closed_allows(st: Value, name: String) -> Bool:
    if len(st.pat_labels) == 0:
        return False
    # Group patterns by origin struct (pat_groups). A field is allowed iff
    # every closed group has a matching pattern, and (if no closed groups)
    # at least one pattern matches.
    var groups = List[Int]()
    for pi in range(len(st.pat_labels)):
        var g = st.pat_groups[pi]
        var seen = False
        for gg in groups:
            if gg == g:
                seen = True
                break
        if not seen:
            groups.append(g)
    var any_closed = False
    var any_match = False
    for g in groups:
        var g_closed = False
        var g_match = False
        for pi in range(len(st.pat_labels)):
            if st.pat_groups[pi] == g:
                if st.pat_closed[pi]:
                    g_closed = True
                if pattern_matches(st.pat_labels[pi].copy(), name):
                    g_match = True
        if g_closed:
            any_closed = True
            if not g_match:
                return False
        if g_match:
            any_match = True
    if any_closed:
        return True
    return any_match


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
            if b.closed and not a.closed and not _closed_allows(b.copy(), name):
                return v_bottom(name + ": field not allowed")
            struct_set(out, name, a.vals[name].copy())
    for name in b.names:
        if not _name_in(a.names, name):
            if a.closed and not b.closed and not _closed_allows(a.copy(), name):
                return v_bottom(name + ": field not allowed")
            struct_set(out, name, b.vals[name].copy())
    var max_group = -1
    for pi in range(len(a.pat_labels)):
        struct_add_pattern(out, a.pat_labels[pi].copy(), a.pat_vals[pi].copy())
        out.pat_groups[pi] = a.pat_groups[pi]
        out.pat_closed[pi] = a.pat_closed[pi]
        if a.pat_groups[pi] > max_group:
            max_group = a.pat_groups[pi]
    for pi in range(len(b.pat_labels)):
        struct_add_pattern(out, b.pat_labels[pi].copy(), b.pat_vals[pi].copy())
        var idx2 = len(out.pat_groups) - 1
        out.pat_groups[idx2] = (
            b.pat_groups[pi] + max_group + 1 if b.closed else b.pat_groups[pi]
        )
        out.pat_closed[idx2] = b.pat_closed[pi]
    _ = apply_patterns(out)
    for name in out.names:
        if out.vals[name].kind == K_BOTTOM:
            return out.vals[name].copy()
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
        var def_a = -1
        var def_b = -1
        for i in range(len(ao)):
            for j in range(len(bo)):
                var u = unify(ao[i].copy(), bo[j].copy())
                if u.kind != K_BOTTOM:
                    if (a.kind == K_DISJ and a.default_idx == i) or ao[i].is_default:
                        if def_a < 0:
                            def_a = len(results)
                    if (b.kind == K_DISJ and b.default_idx == j) or bo[j].is_default:
                        if def_b < 0:
                            def_b = len(results)
                    results.append(u.copy())
        if def_a >= 0 and def_b >= 0 and def_a != def_b:
            def_idx = -1
        elif def_a >= 0:
            def_idx = def_a
        else:
            def_idx = def_b
        if len(results) == 0:
            return v_bottom("conflicting values " + describe(a) + " and " + describe(b))
        if len(results) == 1 and def_idx < 0:
            return results[0].copy()
        if len(results) == 1:
            var single = results.copy()
            return single[0].copy()
        return v_disj(results, def_idx)
    if a.kind == K_BOUND or b.kind == K_BOUND:
        return _unify_bound(a.copy(), b.copy())
    if a.kind == K_KIND or b.kind == K_KIND:
        return _unify_kind(a, b)
    if a.kind == K_STRUCT and b.kind == K_STRUCT:
        return _unify_structs(a, b)
    if a.kind == K_LIST and b.kind == K_LIST:
        var min_len = len(a.items) if len(a.items) < len(b.items) else len(b.items)
        var max_len = len(a.items) if len(a.items) > len(b.items) else len(b.items)
        if len(a.items) != len(b.items):
            var shorter_open = (
                a.open_tail if len(a.items) < len(b.items) else b.open_tail
            )
            if not shorter_open:
                return v_bottom(
                    "conflicting list lengths "
                    + String(len(a.items))
                    + " and "
                    + String(len(b.items))
                )
        var out_items = List[Value]()
        for i in range(min_len):
            var u = unify(a.items[i].copy(), b.items[i].copy())
            if u.kind == K_BOTTOM:
                return v_bottom("list element " + String(i) + ": " + u.err)
            out_items.append(u.copy())
        var shorter_tail = tail_value(a.copy()) if len(a.items) < len(
            b.items
        ) else tail_value(b.copy())
        var longer_items = (
            a.items.copy() if len(a.items) > len(b.items) else b.items.copy()
        )
        for i in range(min_len, max_len):
            var u2 = unify(longer_items[i].copy(), shorter_tail.copy())
            if u2.kind == K_BOTTOM:
                return v_bottom("list element " + String(i) + ": " + u2.err)
            out_items.append(u2.copy())
        var result = v_list(out_items)
        if a.open_tail and b.open_tail:
            var t = unify(tail_value(a.copy()), tail_value(b.copy()))
            if t.kind == K_BOTTOM:
                return t.copy()
            result.open_tail = True
            set_tail(result, t.copy())
        elif a.open_tail:
            result.open_tail = True
            set_tail(result, tail_value(a.copy()))
        elif b.open_tail:
            result.open_tail = True
            set_tail(result, tail_value(b.copy()))
        return result.copy()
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
                return v_bottom(
                    "conflicting values " + describe(a) + " and " + describe(b)
                )
            return a.copy()
        if a.kind == K_BOOL:
            if a.b != b.b:
                return v_bottom(
                    "conflicting values " + describe(a) + " and " + describe(b)
                )
            return a.copy()
        if a.kind == K_NULL:
            return a.copy()
    return v_bottom(
        "conflicting values "
        + describe(a)
        + " and "
        + describe(b)
        + " (mismatched types "
        + _type_name(a.copy())
        + " and "
        + _type_name(b.copy())
        + ")"
    )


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
        return True  # open list: tail need not be concrete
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
    var out = String('"')
    for i in range(s.byte_length()):
        var b = Int(s.as_bytes()[i])
        if b == 34:
            out += '\\"'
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
            out += String(s[byte = i : i + 1])
    out += '"'
    return out


def _hex2(b: Int) -> String:
    var digits = String("0123456789abcdef")
    return String(digits[byte = b // 16 : b // 16 + 1]) + String(
        digits[byte = b % 16 : b % 16 + 1]
    )


def to_json(v_in: Value) raises -> String:
    var v = v_in.copy()
    if v.kind == K_DISJ:
        v = _pick_disj(v)
    if v.kind == K_BOTTOM:
        raise Error("cannot export bottom value as JSON: " + v.err)
    if v.kind == K_KIND or v.kind == K_TOP or v.kind == K_BOUND:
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
        return "[" + _join(parts, ",") + "]"
    # struct
    var parts = List[String]()
    for name in v.names:
        if is_hidden_name(name):
            continue
        parts.append(_escape_json_string(name) + ":" + to_json(v.vals[name].copy()))
    return "{" + _join(parts, ",") + "}"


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
        var good = (
            (b >= 65 and b <= 90)
            or (b >= 97 and b <= 122)
            or (b >= 48 and b <= 57)
            or b == 95
            or b == 45
        )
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
    if v.kind == K_BOUND:
        var ps = _bound_pairs(v.copy())
        var bparts = List[String]()
        for p in ps:
            bparts.append(describe(p.copy()))
        return _join(bparts, " & ")
    if v.kind == K_LIST:
        var parts = List[String]()
        for it in v.items:
            parts.append(to_cue(it.copy()))
        if v.open_tail:
            parts.append("..." + to_cue(tail_value(v.copy())))
        return "[" + _join(parts, ", ") + "]"
    var parts = List[String]()
    for name in v.names:
        var lbl = _cue_label(name)
        if _name_in(v.required, name):
            lbl += "!"
        elif _name_in(v.optional, name):
            lbl += "?"
        parts.append("  " + lbl + ": " + to_cue(v.vals[name].copy()))
    for pi in range(len(v.pat_labels)):
        parts.append(
            "  ["
            + to_cue(v.pat_labels[pi].copy())
            + "]: "
            + to_cue(v.pat_vals[pi].copy())
        )
    if len(parts) == 0:
        return String("{}")
    return "{\n" + _join(parts, "\n") + "\n}"
