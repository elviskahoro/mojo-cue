# CUE values and unification.
# A Value is a tagged union. Structs keep insertion order (names) plus a
# lookup Dict. K_KIND values are type constraints (`string`, `int`, ...);
# K_TOP is `_`. Disjunctions keep their options and an optional default
# index (from the `*x | y` syntax). Bottom (K_BOTTOM) carries an error.

from .regex import Regex
from .ast import Expr, expr_null
from std.memory import alloc, Layout, Pointer, Allocation, ThinAllocation, dealloc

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
comptime K_FUNC: Int = 13


struct SrcExpr(Copyable, Movable):
    # Heap Expr shared by Value copies: copying a Value copies the
    # pointer only, never the tree. Allocations are process-lifetime
    # (test.sh runs per-file processes; attach volume is bounded by
    # literal evaluations per file). Placement is zero + field
    # assign: raw copy-assign would destroy garbage in reused slots.
    var p: Pointer[Expr, MutUnsafeUntrackedOrigin]

    def __init__(out self, e: Expr):
        var a = alloc[Expr](Layout[Expr](length=1))
        var ptr = a^.unsafe_leak()
        var dst = Pointer[UInt8, MutUnsafeUntrackedOrigin](
            unsafe_from_address=Int(ptr)
        )
        for b in range(176):
            dst.unsafe_offset(b)[] = 0
        ptr[].kind = e.kind
        ptr[].file_exp = e.file_exp.copy()
        ptr[].sval = e.sval.copy()
        ptr[].ival = e.ival
        ptr[].fval = e.fval
        ptr[].bval = e.bval
        ptr[].children = e.children.copy()
        ptr[].args = e.args.copy()
        ptr[].elems = e.elems.copy()
        ptr[].fields = e.fields.copy()
        self.p = ptr

    def expr(self) -> Expr:
        return self.p[].copy()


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
    var deep_closed: Bool
    var optional: List[String]
    var required: List[String]
    var err: String
    var is_default: Bool
    var user_err: Bool
    var present_fields: List[String]
    var default_idx: Int
    var pat_labels: List[Value]
    var pat_vals: List[Value]
    var pat_groups: List[Int]
    var pat_closed: List[Bool]
    var pat_exprs: List[SrcExpr]
    var pat_a1: List[String]
    var pat_a2: List[String]
    var open_tail: Bool
    var validators: List[String]
    var bounds: List[Value]  # deferred bound pairs (e.g. len>= on open lists)
    var tail_vals: List[Value]
    var embed_vals: List[Value]  # embedded scalar conjuncts (structs)
    var embed_exprs: List[SrcExpr]  # embedded scalar exprs, re-evaled per fixpoint
    var closed_names: List[String]  # fields allowed by closed embeds (origins)
    var src_exprs: List[SrcExpr]  # struct-literal exprs producing this value
    var gated_srcs: List[SrcExpr]  # both-sides sources from struct unify; gated re-eval only
    var embed_groups: List[Int]  # embed evidence group IDs (deep-close evidence)
    var shadow_def: Bool  # provenance: arm flattened from a marked nested disjunction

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
        self.deep_closed = False
        self.optional = List[String]()
        self.required = List[String]()
        self.err = String("")
        self.is_default = False
        self.user_err = False
        self.present_fields = List[String]()
        self.default_idx = -1
        self.pat_labels = List[Value]()
        self.pat_vals = List[Value]()
        self.pat_groups = List[Int]()
        self.pat_closed = List[Bool]()
        self.pat_exprs = List[SrcExpr]()
        self.pat_a1 = List[String]()
        self.pat_a2 = List[String]()
        self.open_tail = False
        self.validators = List[String]()
        self.bounds = List[Value]()
        self.tail_vals = List[Value]()  # empty means top; see tail_value()
        self.embed_vals = List[Value]()
        self.embed_exprs = List[SrcExpr]()
        self.closed_names = List[String]()
        self.src_exprs = List[SrcExpr]()
        self.gated_srcs = List[SrcExpr]()
        self.embed_groups = List[Int]()
        self.shadow_def = False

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


def v_bigint(text: String) -> Value:
    # Arbitrary-precision int: K_INT with decimal text in s (i unused).
    # Go requires >=256-bit ints; literals beyond Int64 keep exact text.
    var v = Value(K_INT)
    v.s = _bi_normalize(text.copy())
    return v.copy()


def int_text(v: Value) -> String:
    if v.kind == K_INT and v.s.byte_length() > 0:
        return v.s.copy()
    return String(v.i)


def _bi_normalize(text: String) -> String:
    var s = text.copy()
    var neg = False
    if s.byte_length() > 0 and String(s[byte=0:1]) == "-":
        neg = True
        s = String(s[byte=1:s.byte_length()])
    var i = 0
    while i + 1 < s.byte_length() and String(s[byte=i:i + 1]) == "0":
        i += 1
    if i > 0:
        s = String(s[byte=i:s.byte_length()])
    if s == "0" or s.byte_length() == 0:
        return String("0")
    return ("-" + s) if neg else s.copy()


def _bi_limbs(text: String) -> List[Int]:
    # Little-endian base 1e9 limbs of magnitude.
    var s = text.copy()
    if s.byte_length() > 0 and String(s[byte=0:1]) == "-":
        s = String(s[byte=1:s.byte_length()])
    var limbs = List[Int]()
    var hi = s.byte_length()
    while hi > 0:
        var lo = hi - 9
        if lo < 0:
            lo = 0
        var part = String(s[byte=lo:hi])
        var val = 0
        for k in range(part.byte_length()):
            var c = Int(part.as_bytes()[k])
            if c >= 48 and c <= 57:
                val = val * 10 + (c - 48)
        limbs.append(val)
        hi = lo
    while len(limbs) > 1 and limbs[len(limbs) - 1] == 0:
        limbs.pop()
    return limbs.copy()


def _bi_from_limbs(limbs: List[Int], neg: Bool) -> String:
    var n = len(limbs)
    while n > 1 and limbs[n - 1] == 0:
        n -= 1
    if n == 1 and limbs[0] == 0:
        return String("0")
    var out = String("-") if neg else String("")
    out += String(limbs[n - 1])
    for idx in range(n - 2, -1, -1):
        var part = String(limbs[idx])
        while part.byte_length() < 9:
            part = String("0") + part.copy()
        out += part.copy()
    return out.copy()


def _bi_cmp_mag(a: List[Int], b: List[Int]) -> Int:
    if len(a) != len(b):
        return -1 if len(a) < len(b) else 1
    for idx in range(len(a) - 1, -1, -1):
        if a[idx] != b[idx]:
            return -1 if a[idx] < b[idx] else 1
    return 0


def _bi_add_mag(a: List[Int], b: List[Int]) -> List[Int]:
    var out = List[Int]()
    var carry = 0
    var n = len(a) if len(a) > len(b) else len(b)
    for idx in range(n):
        var av = a[idx] if idx < len(a) else 0
        var bv = b[idx] if idx < len(b) else 0
        var tot = av + bv + carry
        out.append(tot % 1000000000)
        carry = tot // 1000000000
    if carry > 0:
        out.append(carry)
    return out.copy()


def _bi_sub_mag(a: List[Int], b: List[Int]) -> List[Int]:
    # Requires a >= b magnitude.
    var out = List[Int]()
    var borrow = 0
    for idx in range(len(a)):
        var av = a[idx] - borrow
        var bv = b[idx] if idx < len(b) else 0
        if av < bv:
            out.append(av + 1000000000 - bv)
            borrow = 1
        else:
            out.append(av - bv)
            borrow = 0
    while len(out) > 1 and out[len(out) - 1] == 0:
        out.pop()
    return out.copy()


def _bi_mul_mag(a: List[Int], b: List[Int]) -> List[Int]:
    var out = List[Int]()
    for _ in range(len(a) + len(b)):
        out.append(0)
    for i in range(len(a)):
        var carry = 0
        for j in range(len(b)):
            var tot = out[i + j] + a[i] * b[j] + carry
            out[i + j] = tot % 1000000000
            carry = tot // 1000000000
        var k = i + len(b)
        while carry > 0:
            var tot2 = out[k] + carry
            out[k] = tot2 % 1000000000
            carry = tot2 // 1000000000
            k += 1
    while len(out) > 1 and out[len(out) - 1] == 0:
        out.pop()
    return out.copy()


def _bi_op(a_text: String, b_text: String, op: String) -> String:
    # Returns normalized result text, or "" on exponent overflow.
    var a_neg = a_text.byte_length() > 0 and String(a_text[byte=0:1]) == "-"
    var b_neg = b_text.byte_length() > 0 and String(b_text[byte=0:1]) == "-"
    var am = _bi_limbs(a_text.copy())
    var bm = _bi_limbs(b_text.copy())
    var res = String("")
    if op == "*":
        var m = _bi_mul_mag(am.copy(), bm.copy())
        res = _bi_from_limbs(m.copy(), a_neg != b_neg)
    elif op == "+":
        if a_neg == b_neg:
            res = _bi_from_limbs(_bi_add_mag(am.copy(), bm.copy()), a_neg)
        elif _bi_cmp_mag(am.copy(), bm.copy()) >= 0:
            res = _bi_from_limbs(_bi_sub_mag(am.copy(), bm.copy()), a_neg)
        else:
            res = _bi_from_limbs(_bi_sub_mag(bm.copy(), am.copy()), b_neg)
    else:
        # subtraction: a - b == a + (-b)
        if a_neg != b_neg:
            res = _bi_from_limbs(_bi_add_mag(am.copy(), bm.copy()), a_neg)
        elif _bi_cmp_mag(am.copy(), bm.copy()) >= 0:
            res = _bi_from_limbs(_bi_sub_mag(am.copy(), bm.copy()), a_neg)
        else:
            res = _bi_from_limbs(_bi_sub_mag(bm.copy(), am.copy()), not a_neg)
    var digits = res.byte_length() - (1 if String(res[byte=0:1]) == "-" else 0)
    if digits > 30000:
        return String("")
    return res.copy()


def _bi_cmp(a_text: String, b_text: String) -> Int:
    var a_neg = a_text.byte_length() > 0 and String(a_text[byte=0:1]) == "-"
    var b_neg = b_text.byte_length() > 0 and String(b_text[byte=0:1]) == "-"
    if a_neg != b_neg:
        return -1 if a_neg else 1
    var c = _bi_cmp_mag(_bi_limbs(a_text.copy()), _bi_limbs(b_text.copy()))
    return -c if a_neg else c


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


def v_user_bottom(msg: String) -> Value:
    var v = Value(K_BOTTOM)
    v.err = msg.copy()
    v.user_err = True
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


def v_func(name: String) -> Value:
    var v = Value(K_FUNC)
    v.s = name.copy()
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
    if name == "rune":
        return K_INT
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
    if v.kind == K_FUNC:
        return K_BOTTOM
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
    if to_cue(a.copy()) == to_cue(b.copy()):
        return True
    if a.kind == K_STRUCT and b.kind == K_STRUCT:
        if len(a.names) != len(b.names):
            return False
        for nm in a.names:
            if nm not in b.vals:
                return False
            if not value_eq(a.vals[nm].copy(), b.vals[nm].copy()):
                return False
        return True
    if a.kind == K_LIST and b.kind == K_LIST:
        if len(a.items) != len(b.items):
            return False
        for i in range(len(a.items)):
            if not value_eq(a.items[i].copy(), b.items[i].copy()):
                return False
        return True
    # Semantic equality (Go inlinetest compares values, not renderings):
    # disjunction arm order is an artifact of distribution scheduling,
    # so compare arm multisets including effective default marks.
    if a.kind == K_DISJ and b.kind == K_DISJ and len(a.items) == len(b.items):
        var used = List[Bool]()
        for _ in range(len(b.items)):
            used.append(False)
        for i in range(len(a.items)):
            var a_def = i == a.default_idx or (
                a.default_idx < 0 and a.items[i].is_default
            )
            var found = False
            for j in range(len(b.items)):
                if used[j]:
                    continue
                var b_def = j == b.default_idx or (
                    b.default_idx < 0 and b.items[j].is_default
                )
                if a_def == b_def and value_eq(
                    a.items[i].copy(), b.items[j].copy()
                ):
                    used[j] = True
                    found = True
                    break
            if not found:
                return False
        return True
    return False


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


def encode_regular_name(name: String) -> String:
    # Regular fields declared with quoted labels ("#Foo", "_hid") live
    # in Go's regular namespace, distinct from definition/hidden fields
    # with the same text. Encode with a trailing marker byte.
    if name.byte_length() > 0:
        var c0 = String(name[byte=0:1])
        if c0 == "#" or c0 == "_":
            return name.copy() + String("\x01")
    return name.copy()


def decode_regular_name(name: String) -> String:
    var qpos = -1
    for qi in range(name.byte_length()):
        if String(name[byte=qi:qi + 1]) == "\x02":
            qpos = qi
            break
    if qpos > 0:
        var base_q = String(name[byte=0:qpos])
        var pkg_q = String(name[byte=qpos + 1:name.byte_length()])
        return base_q.copy() + "$(" + pkg_q.copy() + "@v0)"
    if name.byte_length() > 0 and String(
        name[byte = name.byte_length() - 1 : name.byte_length()]
    ) == "\x01":
        return String(name[byte=0:name.byte_length() - 1])
    return name.copy()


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
    if k == K_FUNC:
        return "func"
    return "bottom"


def _range_bounds(name: String) -> List[String]:
    # (lo, hi) literals from Go compile.builtinRange table; hi="" = none.
    if name == "rune":
        var r = List[String]()
        r.append("0")
        r.append("1114111")
        return r.copy()
    if name == "int8":
        var r = List[String]()
        r.append("-128")
        r.append("127")
        return r.copy()
    if name == "int16":
        var r = List[String]()
        r.append("-32768")
        r.append("32767")
        return r.copy()
    if name == "int32":
        var r = List[String]()
        r.append("-2147483648")
        r.append("2147483647")
        return r.copy()
    if name == "int64":
        var r = List[String]()
        r.append("-9223372036854775808")
        r.append("9223372036854775807")
        return r.copy()
    if name == "int128":
        var r = List[String]()
        r.append("-170141183460469231731687303715884105728")
        r.append("170141183460469231731687303715884105727")
        return r.copy()
    if name == "uint":
        var r = List[String]()
        r.append("0")
        r.append("")
        return r.copy()
    if name == "uint8":
        var r = List[String]()
        r.append("0")
        r.append("255")
        return r.copy()
    if name == "uint16":
        var r = List[String]()
        r.append("0")
        r.append("65535")
        return r.copy()
    if name == "uint32":
        var r = List[String]()
        r.append("0")
        r.append("4294967295")
        return r.copy()
    if name == "uint64":
        var r = List[String]()
        r.append("0")
        r.append("18446744073709551615")
        return r.copy()
    if name == "uint128":
        var r = List[String]()
        r.append("0")
        r.append("340282366920938463463374607431768211455")
        return r.copy()
    return List[String]()


def _describe_compact(v_in: Value) raises -> String:
    var v = v_in.copy()
    if v.kind == K_STRUCT:
        var parts = List[String]()
        for nm in v.names:
            if nm == "_":
                continue
            parts.append(nm.copy() + ":" + _describe_compact(v.vals[nm].copy()))
        return "{" + _join(parts, ",") + "}"
    if v.kind == K_LIST:
        var parts2 = List[String]()
        for it in v.items:
            parts2.append(_describe_compact(it.copy()))
        return "[" + _join(parts2, ",") + "]"
    if v.kind == K_DISJ:
        var parts3 = List[String]()
        for i in range(len(v.items)):
            var p3 = _describe_compact(v.items[i].copy())
            if i == v.default_idx or (v.default_idx < 0 and v.items[i].copy().is_default):
                p3 = "*" + p3
            parts3.append(p3.copy())
        return _join(parts3, "|")
    if v.kind == K_BOTTOM:
        return v.err.copy()
    return describe(v.copy())


def describe(v: Value) -> String:
    if v.kind == K_INT:
        return int_text(v.copy())
    if v.kind == K_FLOAT:
        return _format_float(v.f)
    if v.kind == K_STRING:
        return '"' + v.s + '"'
    if v.kind == K_BYTES:
        return "'" + v.s + "'"
    if v.kind == K_BOOL:
        return "true" if v.b else "false"
    if v.kind == K_NULL:
        return "null"
    if v.kind == K_KIND or v.kind == K_TOP:
        if v.kind == K_TOP:
            return "_"
        # Go predeclared ranges (compile.builtinrange): a sized int
        # kind is the conjunction of its bounds and int.
        var rng = _range_bounds(v.s)
        if len(rng) == 2:
            if rng[1].byte_length() == 0:
                return ">=" + rng[0] + " & int"
            return ">=" + rng[0] + " & <=" + rng[1] + " & int"
        return v.s
    if v.kind == K_FUNC:
        return v.s.copy()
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
    if want == "rune":
        return v.kind == K_INT and v.i >= 0 and v.i <= 1114111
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
            if it.kind == K_KIND:
                out.append(it.copy())
                continue
            for p in _bound_pairs(it.copy()):
                out.append(p.copy())
        return out.copy()
    out.append(v.copy())
    return out.copy()


def _num_of(v: Value) -> Float64:
    return Float64(v.i) if v.kind == K_INT else v.f


def _stronger_lower(
    cur: Value, cand: Value
) -> Value:
    # Strongest lower bound among >= / > pairs (max operand, strict wins ties).
    if cur.kind == K_TOP:
        return cand.copy()
    var cv = _num_of(cur.items[0].copy())
    var nv = _num_of(cand.items[0].copy())
    if nv > cv:
        return cand.copy()
    if nv == cv and cand.s == ">" and cur.s != ">":
        return cand.copy()
    return cur.copy()


def _stronger_upper(cur: Value, cand: Value) -> Value:
    if cur.kind == K_TOP:
        return cand.copy()
    var cv = _num_of(cur.items[0].copy())
    var nv = _num_of(cand.items[0].copy())
    if nv < cv:
        return cand.copy()
    if nv == cv and cand.s == "<" and cur.s != "<":
        return cand.copy()
    return cur.copy()


def _intersect_bound_pairs(pairs: List[Value]) raises -> Value:
    # Go simplify.go: conjunction of bounds keeps the strongest lower
    # and upper bound; an empty intersection is incompatible bounds.
    var lo = v_top()
    var hi = v_top()
    var slo = v_top()
    var shi = v_top()
    var rest = List[Value]()
    var has_int = False
    for p in pairs:
        if p.kind == K_KIND and p.s == "int":
            has_int = True
            continue
        if len(p.items) == 0:
            rest.append(p.copy())
            continue
        var operand = p.items[0].copy()
        if (p.s == ">=" or p.s == ">") and (
            operand.kind == K_INT or operand.kind == K_FLOAT
        ):
            lo = _stronger_lower(lo.copy(), p.copy())
        elif (p.s == "<=" or p.s == "<") and (
            operand.kind == K_INT or operand.kind == K_FLOAT
        ):
            hi = _stronger_upper(hi.copy(), p.copy())
        elif (p.s == ">=" or p.s == ">") and operand.kind == K_STRING:
            slo = _stronger_lower_str(slo.copy(), p.copy())
        elif (p.s == "<=" or p.s == "<") and operand.kind == K_STRING:
            shi = _stronger_upper_str(shi.copy(), p.copy())
        else:
            var dup_rest = False
            for rp in rest:
                if (
                    rp.s == p.s
                    and len(rp.items) > 0
                    and len(p.items) > 0
                    and describe(rp.items[0].copy()) == describe(p.items[0].copy())
                ):
                    dup_rest = True
                    break
            if not dup_rest:
                rest.append(p.copy())
    if lo.kind == K_BOUND and hi.kind == K_BOUND:
        var lv = _num_of(lo.items[0].copy())
        var hv = _num_of(hi.items[0].copy())
        var empty = hv < lv or (
            hv == lv and not (lo.s == ">=" and hi.s == "<=")
        )
        if empty:
            if has_int:
                return v_bottom(
                    "incompatible integer bounds "
                    + describe(hi.copy())
                    + " and "
                    + describe(lo.copy())
                )
            return v_bottom(
                "incompatible number bounds "
                + describe(hi.copy())
                + " and "
                + describe(lo.copy())
            )
        if has_int:
            var ilo = _int_bound_lo(lo.copy())
            var ihi = _int_bound_hi(hi.copy())
            if ilo > ihi:
                return v_bottom(
                    "incompatible integer bounds "
                    + describe(hi.copy())
                    + " and "
                    + describe(lo.copy())
                )
    if slo.kind == K_BOUND and shi.kind == K_BOUND:
        var slv = slo.items[0].s.copy()
        var shv = shi.items[0].s.copy()
        if shv < slv or (
            shv == slv and not (slo.s == ">=" and shi.s == "<=")
        ):
            return v_bottom(
                "incompatible string bounds "
                + describe(shi.copy())
                + " and "
                + describe(slo.copy())
            )
    var out = Value(K_BOUND)
    out.s = String("&")
    if lo.kind == K_BOUND:
        out.items.append(lo.copy())
    if hi.kind == K_BOUND:
        out.items.append(hi.copy())
    if slo.kind == K_BOUND:
        out.items.append(slo.copy())
    if shi.kind == K_BOUND:
        out.items.append(shi.copy())
    for p2 in rest:
        out.items.append(p2.copy())
    if has_int:
        out.items.append(v_kind("int"))
    return out.copy()


def _stronger_lower_str(cur: Value, cand: Value) -> Value:
    if cur.kind == K_TOP:
        return cand.copy()
    var cv = cur.items[0].s.copy()
    var nv = cand.items[0].s.copy()
    if nv > cv:
        return cand.copy()
    if nv == cv and cand.s == ">" and cur.s != ">":
        return cand.copy()
    return cur.copy()


def _stronger_upper_str(cur: Value, cand: Value) -> Value:
    if cur.kind == K_TOP:
        return cand.copy()
    var cv = cur.items[0].s.copy()
    var nv = cand.items[0].s.copy()
    if nv < cv:
        return cand.copy()
    if nv == cv and cand.s == "<" and cur.s != "<":
        return cand.copy()
    return cur.copy()


def _int_bound_lo(b: Value) -> Int:
    var operand = b.items[0].copy()
    if operand.kind == K_INT:
        return operand.i if b.s == ">=" else operand.i + 1
    if b.s == ">=":
        return Int(_ceil_f(operand.f))
    return Int(_floor_f(operand.f)) + 1


def _int_bound_lo_inclusive(b: Value) -> Bool:
    return Float64(_int_bound_lo(b.copy())) == _num_of(b.items[0].copy())


def _int_bound_hi(b: Value) -> Int:
    var operand = b.items[0].copy()
    if operand.kind == K_INT:
        return operand.i if b.s == "<=" else operand.i - 1
    if b.s == "<=":
        return Int(_floor_f(operand.f))
    return Int(_ceil_f(operand.f)) - 1


def _int_bound_hi_inclusive(b: Value) -> Bool:
    return Float64(_int_bound_hi(b.copy())) == _num_of(b.items[0].copy())


def _floor_f(x: Float64) -> Float64:
    var i = Int(x)
    var f = Float64(i)
    if f > x:
        return f - 1.0
    return f


def _ceil_f(x: Float64) -> Float64:
    var i = Int(x)
    var f = Float64(i)
    if f < x:
        return f + 1.0
    return f


def _bound_satisfied(bound: Value, v: Value) -> Bool:
    for b in _bound_pairs(bound.copy()):
        if b.kind != K_BOUND or len(b.items) == 0:
            continue
        var operand = b.items[0].copy()
        if b.s.byte_length() > 3 and String(b.s[byte=0:3]) == "len":
            var n: Int = -1
            if v.kind == K_LIST:
                n = len(v.items)
            elif v.kind == K_STRING or v.kind == K_BYTES:
                n = v.s.byte_length()
            elif v.kind == K_STRUCT:
                n = 0
                for nm in v.names:
                    if nm != "_":
                        n += 1
            if n < 0:
                return False
            if v.kind == K_LIST and v.open_tail:
                continue  # open tail can still grow: defer len constraint
            var op2 = String(b.s[byte = 3 : b.s.byte_length()])
            var target = operand.i
            if op2 == ">=" and not (n >= target):
                return False
            if op2 == "<=" and not (n <= target):
                return False
            if op2 == ">" and not (n > target):
                return False
            if op2 == "<" and not (n < target):
                return False
            if op2 == "==" and not (n == target):
                return False
            continue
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
        if operand.kind == K_STRING or operand.kind == K_BYTES:
            if v.kind != K_STRING and v.kind != K_BYTES:
                return False
            if b.s == "<" and not (v.s < operand.s):
                return False
            if b.s == "<=" and not (v.s <= operand.s):
                return False
            if b.s == ">" and not (v.s > operand.s):
                return False
            if b.s == ">=" and not (v.s >= operand.s):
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


def _has_abstract_bound(v: Value) raises -> Bool:
    # A bound whose operand is not a concrete scalar (`>n` with
    # n: int abstract) cannot be validated: Go's
    # Validate(..., Final) on the unified pattern is incomplete,
    # so matchN/matchIf must not count it as a match (the numeric
    # path in _bound_satisfied would read the operand as 0).
    if v.kind == K_BOUND:
        for b in _bound_pairs(v.copy()):
            if b.kind == K_BOUND and len(b.items) > 0:
                var operand = b.items[0].copy()
                if (
                    operand.kind != K_INT
                    and operand.kind != K_FLOAT
                    and operand.kind != K_STRING
                    and operand.kind != K_BYTES
                ):
                    return True
        return False
    if v.kind == K_STRUCT:
        for nm in v.names:
            if _has_abstract_bound(v.vals[nm].copy()):
                return True
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            if _has_abstract_bound(it.copy()):
                return True
    return False


def _unify_bound(a: Value, b: Value) raises -> Value:
    var bound = a.copy()
    var other = b.copy()
    if a.kind != K_BOUND:
        bound = b.copy()
        other = a.copy()
    if other.kind == K_BOUND:
        var all_pairs = _bound_pairs(bound.copy())
        for p in _bound_pairs(other.copy()):
            all_pairs.append(p.copy())
        return _intersect_bound_pairs(all_pairs.copy())
    if other.kind == K_TOP:
        return bound.copy()
    if other.kind == K_KIND:
        if other.s == "int":
            var with_int = _bound_pairs(bound.copy())
            with_int.append(other.copy())
            var checked = _intersect_bound_pairs(with_int.copy())
            if checked.kind == K_BOTTOM:
                return checked.copy()
            # Keep the int conjunct: `>=0 & <=255 & int` is the range
            # conjunction (Go builtinrange), distinct from bounds alone.
            var merged2 = bound.copy()
            if not (len(merged2.items) > 0 and merged2.items[0].kind == K_BOUND):
                var wrap = Value(K_BOUND)
                wrap.s = String("&")
                wrap.items.append(merged2.copy())
                merged2 = wrap.copy()
            merged2.items.append(other.copy())
            return merged2.copy()
        # Kind/bound category mismatch: numeric bounds conflict with
        # string/bool kinds and vice versa (Go: conflicting values).
        var bound_cat = String("")
        var first_pair = v_top()
        for p in _bound_pairs(bound.copy()):
            if p.kind == K_BOUND and len(p.items) > 0:
                var po = p.items[0].copy()
                if first_pair.kind == K_TOP:
                    first_pair = p.copy()
                if po.kind == K_INT or po.kind == K_FLOAT:
                    bound_cat = String("number")
                elif po.kind == K_STRING:
                    bound_cat = String("string")
                elif po.kind == K_BYTES:
                    bound_cat = String("bytes")
                if bound_cat.byte_length() > 0:
                    break
        var kind_cat = other.s.copy()
        if kind_cat == "float" or kind_cat == "int":
            kind_cat = String("number")
        if (
            bound_cat.byte_length() > 0
            and kind_cat.byte_length() > 0
            and bound_cat != kind_cat
            and kind_cat != "top"
        ):
            return v_bottom(
                "conflicting values "
                + describe(other.copy())
                + " and "
                + describe(first_pair.copy())
            )
        if (
            bound_cat == "number"
            and (other.s == "string" or other.s == "bool" or other.s == "bytes")
        ):
            return v_bottom(
                "conflicting values "
                + describe(other.copy())
                + " and "
                + describe(first_pair.copy())
            )
        return bound.copy()
    if (
        other.kind == K_INT
        or other.kind == K_FLOAT
        or other.kind == K_STRING
        or other.kind == K_BYTES
        or other.kind == K_LIST
        or other.kind == K_STRUCT
    ):
        if other.kind == K_FLOAT:
            for p in _bound_pairs(bound.copy()):
                if p.kind == K_KIND and p.s == "int":
                    return v_bottom(
                        "conflicting values "
                        + describe(other.copy())
                        + " and int (mismatched types float and int)"
                    )
        if _bound_satisfied(bound.copy(), other.copy()):
            var kept = other.copy()
            if other.kind == K_LIST and other.open_tail:
                for p in _bound_pairs(bound.copy()):
                    kept.bounds.append(p.copy())
            return kept.copy()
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
    if other.kind == K_INT and want == "rune":
        if other.i > 1114111:
            return v_bottom(
                "invalid value "
                + describe(other.copy())
                + " (out of bound <=1114111)"
            )
        if other.i < 0:
            return v_bottom(
                "invalid value "
                + describe(other.copy())
                + " (out of bound >=0)"
            )
    if other.kind == K_INT and (_is_sized_int_kind(want) or want == "rune"):
        # Go: sized-int kind vs out-of-range int is an out-of-bound error.
        var eff_want = "int32" if want == "rune" else want.copy()
        var is_uint2 = String(eff_want[byte=0:4]) == "uint"
        var bits2 = _kind_bits(eff_want, 4 if is_uint2 else 3)
        var lo = 0
        var hi = 0
        var pow2 = 1
        for _ in range(bits2):
            pow2 = pow2 * 2
        if is_uint2:
            lo = 0
            hi = pow2 - 1
        else:
            lo = -(pow2 // 2)
            hi = pow2 // 2 - 1
        if other.i > hi:
            return v_bottom(
                "invalid value "
                + describe(other.copy())
                + " (out of bound <="
                + String(hi)
                + ")"
            )
        if other.i < lo:
            return v_bottom(
                "invalid value "
                + describe(other.copy())
                + " (out of bound >="
                + String(lo)
                + ")"
            )
    if a.kind == K_KIND:
        return v_bottom(
            "conflicting values "
            + want
            + " and "
            + describe(other.copy())
            + " (mismatched types "
            + _base_type_name(want)
            + " and "
            + kind_name(other.kind)
            + ")"
        )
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
    if label.kind == K_DISJ:
        for alt in label.items:
            if pattern_matches(alt.copy(), name.copy()):
                return True
        return False
    if label.kind == K_KIND:
        if label.s == "string":
            return not is_hidden_name(name)
        return False
    if label.kind == K_STRING:
        return label.s == name
    if label.kind == K_TOP:
        return True
    if label.kind == K_BOUND and label.s != "=~":
        for bp in _bound_pairs(label.copy()):
            if len(bp.items) == 0:
                return False
            var opv = bp.items[0].copy()
            if opv.kind == K_STRING or opv.kind == K_BYTES:
                if bp.s == "<" and not (name < opv.s):
                    return False
                if bp.s == "<=" and not (name <= opv.s):
                    return False
                if bp.s == ">" and not (name > opv.s):
                    return False
                if bp.s == ">=" and not (name >= opv.s):
                    return False
            elif opv.kind == K_INT:
                var ok_int = name.byte_length() > 0
                var nv = 0
                for ci in range(name.byte_length()):
                    var cc = Int(name.as_bytes()[ci])
                    if cc < 48 or cc > 57:
                        ok_int = False
                        break
                    nv = nv * 10 + (cc - 48)
                if not ok_int:
                    return False
                if bp.s == "<" and not (nv < opv.i):
                    return False
                if bp.s == "<=" and not (nv <= opv.i):
                    return False
                if bp.s == ">" and not (nv > opv.i):
                    return False
                if bp.s == ">=" and not (nv >= opv.i):
                    return False
            else:
                return False
        return True
    if label.kind == K_BOUND and label.s == "=~" and len(label.items) > 0:
        var pat = label.items[0].copy()
        if pat.kind == K_STRING or pat.kind == K_BYTES:
            var re = Regex(pat.s.copy())
            if re.error.byte_length() > 0:
                return False
            return re.search(name.copy())
    return False


def _contains_bottom(v0: Value) raises -> Bool:
    var stack = List[Value]()
    stack.append(v0.copy())
    var steps = 0
    while len(stack) > 0:
        var cur = stack[len(stack) - 1].copy()
        _ = stack.pop()
        steps += 1
        if steps > 4000:
            return False
        if cur.kind == K_BOTTOM:
            return True
        if cur.kind == K_STRUCT:
            for nm in cur.names:
                stack.append(cur.vals[nm].copy())
            for pv2 in cur.pat_vals:
                stack.append(pv2.copy())
        elif cur.kind == K_LIST or cur.kind == K_DISJ:
            for it9 in cur.items:
                stack.append(it9.copy())
    return False


def _contains_hard_bottom(v0: Value) raises -> Bool:
    var stack = List[Value]()
    stack.append(v0.copy())
    var steps = 0
    while len(stack) > 0:
        var cur = stack[len(stack) - 1].copy()
        _ = stack.pop()
        steps += 1
        if steps > 4000:
            return False
        if cur.kind == K_BOTTOM and not cur.user_err:
            return True
        if cur.kind == K_STRUCT:
            for nm in cur.names:
                if nm in cur.optional:
                    continue
                stack.append(cur.vals[nm].copy())
        elif cur.kind == K_LIST or cur.kind == K_DISJ:
            for it9 in cur.items:
                stack.append(it9.copy())
    return False


def _hard_bottom_err(st: Value) raises -> String:
    for nm in st.names:
        var fv = st.vals[nm].copy()
        if fv.kind == K_BOTTOM and not _is_temporal_bottom(fv.copy()):
            return fv.err.copy()
    return String("")


def apply_patterns(mut st: Value) raises -> Bool:
    # Unify each field with every matching pattern constraint.
    # Returns False (struct replaced by bottom content) on conflict:
    # caller checks kind via struct_bottom_error.
    var ok = True
    for pi in range(len(st.pat_labels)):
        var label = st.pat_labels[pi].copy()
        var pval = st.pat_vals[pi].copy()
        # Alias patterns ([_]~(k, v): ...) are applied by the evaluator
        # with the alias bound per field; their eagerly evaluated pat_val
        # must not be unified here: free alias vars either bottom
        # (undefined) or, worse, resolve coincidentally to same-named
        # sibling fields (nested templates, fulleval/008). Throwaway
        # aliases (_, _) need no binding and keep the snapshot path.
        if pi < len(st.pat_a1) and pi < len(st.pat_a2):
            var has_alias = (
                st.pat_a1[pi].byte_length() > 0
                and st.pat_a1[pi] != "_"
            ) or (
                st.pat_a2[pi].byte_length() > 0
                and st.pat_a2[pi] != "_"
            )
            if has_alias:
                continue
        var cpval = pval.copy()
        if cpval.kind == K_STRUCT and "__patval__" not in cpval.validators:
            cpval.validators.append("__patval__")
        # Pattern values keep their own closedness: Go checks fields
        # against pattern constraints in the parent validator, and a
        # definition closes the pattern value via _close_deep, not by
        # forcing closed here.
        for name in st.names:
            if pattern_matches(label.copy(), decode_regular_name(name.copy())):
                var u = unify(st.vals[name].copy(), cpval.copy())
                if u.kind == K_BOTTOM:
                    if name == "_":
                        var nb3 = v_bottom(u.err.copy())
                        for tg3 in u.validators:
                            nb3.validators.append(tg3.copy())
                        st.vals[name] = nb3.copy()
                    else:
                        st.vals[name] = v_bottom("field '" + name + "': " + u.err)
                    ok = False
                else:
                    if u.kind == K_STRUCT and len(cpval.src_exprs) > 0:
                        u.src_exprs.append(cpval.src_exprs[0].copy())
                    st.vals[name] = u.copy()
    return ok


def struct_add_pattern(
    mut st: Value, label: Value, val: Value, expr: Expr, a1: String, a2: String
):
    st.pat_labels.append(label.copy())
    st.pat_vals.append(val.copy())
    st.pat_groups.append(0)
    st.pat_closed.append(st.closed)
    st.pat_exprs.append(SrcExpr(expr.copy()))
    st.pat_a1.append(a1.copy())
    st.pat_a2.append(a2.copy())


def _closed_allows(st: Value, name: String) -> Bool:
    if st.open_tail:
        return True
    if name.byte_length() > 0 and (
        String(name[byte=0:1]) == "#" or String(name[byte=0:1]) == "_"
    ):
        return True
    if name in st.closed_names:
        return True
    for ev in st.embed_vals:
        if ev.kind == K_DISJ:
            for alt in ev.items:
                if alt.kind == K_STRUCT and struct_has(alt, name.copy()):
                    return True
                if alt.kind == K_STRUCT and _closed_allows(alt.copy(), name.copy()):
                    return True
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



def _contains_permanent_bottom(v0: Value) raises -> Bool:
    var acc = List[String]()
    _collect_permanent_errs(v0.copy(), acc)
    return len(acc) > 0


def _collect_permanent_errs(v0: Value, mut acc: List[String]) raises:
    var stack = List[Value]()
    stack.append(v0.copy())
    var steps = 0
    while len(stack) > 0:
        var cur = stack[len(stack) - 1].copy()
        _ = stack.pop()
        steps += 1
        if steps > 4000:
            return
        if cur.kind == K_BOTTOM:
            if not cur.user_err and not _is_temporal_bottom(cur.copy()):
                if cur.err not in acc:
                    acc.append(cur.err.copy())
            continue
        if cur.kind == K_STRUCT:
            for nm in cur.names:
                if nm in cur.optional:
                    continue
                stack.append(cur.vals[nm].copy())
        elif cur.kind == K_LIST or cur.kind == K_DISJ:
            for it9 in cur.items:
                stack.append(it9.copy())



def _err_weight(err: String) -> Int:
    # Nested empty-disjunction errors flatten into the parent count
    # with their own count plus the nesting level itself. The count
    # may sit behind field-wrapping prefixes ("field 'f2': ...").
    var marker = String(" errors in empty disjunction")
    var at = err.find(marker)
    if at is None or at.value() == 0:
        # Singular nested "empty disjunction: ..." counts as its one
        # error plus the nesting level.
        if "empty disjunction" in err:
            return 2
        return 1
    var end_d = at.value()
    var start_d = end_d
    while start_d > 0:
        var c = Int(err.as_bytes()[start_d - 1])
        if c < 48 or c > 57:
            break
        start_d -= 1
    if start_d == end_d:
        return 1
    var val = 0
    for ci in range(start_d, end_d):
        var c = Int(err.as_bytes()[ci])
        val = val * 10 + (c - 48)
    return val + 1



def _arm_key(v: Value) raises -> String:
    # Structural identity for disjunct dedup, insensitive to bottom
    # error text (field-wrapping variants of the same arm dedup).
    if v.kind == K_BOTTOM:
        return String("B")
    if v.kind == K_STRUCT:
        var out = String("S{")
        for nm in v.names:
            out += nm.copy()
            if nm in v.optional:
                out += "?"
            if nm in v.required:
                out += "!"
            out += "="
            out += _arm_key(v.vals[nm].copy())
            out += ";"
        out += "}"
        return out.copy()
    if v.kind == K_LIST:
        var out = String("L[")
        for it in v.items:
            out += _arm_key(it.copy())
            out += ","
        out += "]"
        return out.copy()
    if v.kind == K_DISJ:
        var out = String("D(")
        for it in v.items:
            out += _arm_key(it.copy())
            out += ","
        out += ")"
        return out.copy()
    return describe(v.copy())


def _embed_evidence_ok(
    ag: List[Int], bg: List[Int], fg: List[Int]
) -> Bool:
    # Evidence union over embed groups at this vertex (Go: embedded
    # conjuncts add their IDs to evidence sets; a field with no mark
    # in the merged embed groups lacks evidence against deep closure).
    if len(ag) == 0 and len(bg) == 0:
        return True
    for eg in fg:
        if eg in ag or eg in bg:
            return True
    return False


def _deep_propagated(var v: Value, deep: Bool, groups: List[Int]) -> Value:
    if deep and v.kind == K_STRUCT:
        v.deep_closed = True
        # Embed evidence flows down the conjunct subtree: children
        # of an embed-closed vertex carry its groups (Go: marks are
        # sticky for conjuncts created from embedded fields).
        for eg9 in groups:
            if eg9 not in v.embed_groups:
                v.embed_groups.append(eg9)
    return v.copy()


def _unify_structs(a: Value, b: Value, partial: Bool = False) raises -> Value:
    var out = v_struct()
    if "__single_disjunct__" in a.validators or "__single_disjunct__" in b.validators:
        out.validators.append("__single_disjunct__")
    out.closed = a.closed or b.closed
    out.deep_closed = a.deep_closed or b.deep_closed
    out.open_tail = a.open_tail or b.open_tail
    var emb = v_top()
    for ev in a.embed_vals:
        var eu = unify(emb.copy(), ev.copy())
        if eu.kind == K_BOTTOM:
            return eu.copy()
        emb = eu.copy()
    for ev in b.embed_vals:
        var eu2 = unify(emb.copy(), ev.copy())
        if eu2.kind == K_BOTTOM:
            return eu2.copy()
        emb = eu2.copy()
    # Go: a scalar embed on a fieldless conjunct conflicts with
    # fields on the other conjunct (mismatched types), even for
    # hidden/definition fields; scalar+fields only coexist within
    # a single struct literal.
    if (
        len(a.embed_vals) + len(b.embed_vals) > 0
        and emb.kind != K_STRUCT
        and emb.kind != K_LIST
        and emb.kind != K_DISJ
        and emb.kind != K_TOP
        and emb.kind != K_BOTTOM
    ):
        var a_scal = len(a.names) == 0 and len(a.embed_vals) > 0
        var b_scal = len(b.names) == 0 and len(b.embed_vals) > 0
        var a_fields = len(a.names) + len(a.pat_labels) > 0
        var b_fields = len(b.names) + len(b.pat_labels) > 0
        if a_scal and b_fields:
            return v_bottom(
                "conflicting values "
                + describe(emb.copy())
                + " and "
                + describe(b.copy())
                + " (mismatched types "
                + _base_type_name(describe(emb.copy()))
                + " and struct)"
            )
        if b_scal and a_fields:
            return v_bottom(
                "conflicting values "
                + describe(a.copy())
                + " and "
                + describe(emb.copy())
                + " (mismatched types struct and "
                + _base_type_name(describe(emb.copy()))
                + ")"
            )
    if len(a.embed_vals) + len(b.embed_vals) > 0:
        out.embed_vals.append(emb.copy())
    var defer_disj_embeds = emb.kind == K_DISJ and not partial
    for ee in a.embed_exprs:
        out.embed_exprs.append(ee.copy())
    for ee in b.embed_exprs:
        out.embed_exprs.append(ee.copy())
    for cn in a.closed_names:
        if cn not in out.closed_names:
            out.closed_names.append(cn.copy())
    for cn in b.closed_names:
        if cn not in out.closed_names:
            out.closed_names.append(cn.copy())
    for eg in a.embed_groups:
        if eg not in out.embed_groups:
            out.embed_groups.append(eg)
    for eg2 in b.embed_groups:
        if eg2 not in out.embed_groups:
            out.embed_groups.append(eg2)
    for n in a.optional:
        struct_add_optional(out, n)
    for n in b.optional:
        struct_add_optional(out, n)
    for n in a.required:
        struct_add_required(out, n)
    for n in b.required:
        struct_add_required(out, n)
    for n in a.present_fields:
        if n not in out.present_fields:
            out.present_fields.append(n.copy())
    for n in b.present_fields:
        if n not in out.present_fields:
            out.present_fields.append(n.copy())
    for name in a.names:
        if _name_in(b.names, name):
            # Recursive closedness propagates to descendant vertices:
            # a deep-closed parent closes its children for evidence
            # purposes (Go: embedded definitions close the embedder
            # recursively; _closed_allows consults the child's own
            # names/patterns/open tail). Copies only when a flag must
            # be set (unify copies its operands itself).
            var u = unify(
                _deep_propagated(
                    a.vals[name].copy(), a.deep_closed, a.embed_groups
                ),
                _deep_propagated(
                    b.vals[name].copy(), b.deep_closed, b.embed_groups
                ),
            )
            if u.kind == K_BOTTOM:
                if name == "_":
                    # Vertex-attached guard errors: no pseudo-field
                    # prefix (Go attaches them to the struct vertex).
                    var nb3 = v_bottom(u.err.copy())
                    for tg3 in u.validators:
                        nb3.validators.append(tg3.copy())
                    struct_set(out, name, nb3.copy())
                else:
                    struct_set(
                        out, name, v_bottom("field '" + name + "': " + u.err)
                    )
                continue
            struct_set(out, name, u)
        else:
            if (
                (b.closed or b.deep_closed)
                and not a.closed
                and (
                    b.closed
                    or not (b.deep_closed and not b.closed)
                    or not _embed_evidence_ok(
                        a.embed_groups, b.embed_groups, a.vals[name].embed_groups
                    )
                )
                and not _closed_allows(b.copy(), name)
                and not (
                    len(a.pat_labels) == 0
                    and "__patval__" in a.validators
                    and name in a.names
                    and not (b.deep_closed and not b.closed)
                )
            ):
                if partial or (b.deep_closed and not b.closed):
                    # Deep-closed evidence denial is per-field (Go:
                    # arc value is the error), not wholesale.
                    struct_set(
                        out, name, v_bottom(name + ": field not allowed")
                    )
                    continue
                return v_bottom(name + ": field not allowed")
            struct_set(
                out,
                name,
                _deep_propagated(
                    a.vals[name].copy(), a.deep_closed, a.embed_groups
                ),
            )
    for name in b.names:
        if not _name_in(a.names, name):
            if (
                (a.closed or a.deep_closed)
                and not b.closed
                and (
                    a.closed
                    or not (a.deep_closed and not a.closed)
                    or not _embed_evidence_ok(
                        a.embed_groups, b.embed_groups, b.vals[name].embed_groups
                    )
                )
                and not _closed_allows(a.copy(), name)
                and not (
                    len(b.pat_labels) == 0
                    and "__patval__" in b.validators
                    and name in b.names
                    and not (a.deep_closed and not a.closed)
                )
            ):
                if partial or (a.deep_closed and not a.closed):
                    struct_set(
                        out, name, v_bottom(name + ": field not allowed")
                    )
                    continue
                return v_bottom(name + ": field not allowed")
            struct_set(
                out,
                name,
                _deep_propagated(
                    b.vals[name].copy(), b.deep_closed, b.embed_groups
                ),
            )
    var max_group = -1
    for pi in range(len(a.pat_labels)):
        struct_add_pattern(
            out,
            a.pat_labels[pi].copy(),
            a.pat_vals[pi].copy(),
            a.pat_exprs[pi].expr(),
            a.pat_a1[pi].copy(),
            a.pat_a2[pi].copy(),
        )
        out.pat_groups[pi] = a.pat_groups[pi]
        out.pat_closed[pi] = a.pat_closed[pi]
        if a.pat_groups[pi] > max_group:
            max_group = a.pat_groups[pi]
    for pi in range(len(b.pat_labels)):
        struct_add_pattern(
            out,
            b.pat_labels[pi].copy(),
            b.pat_vals[pi].copy(),
            b.pat_exprs[pi].expr(),
            b.pat_a1[pi].copy(),
            b.pat_a2[pi].copy(),
        )
        var idx2 = len(out.pat_groups) - 1
        out.pat_groups[idx2] = (
            b.pat_groups[pi] + max_group + 1 if b.closed else b.pat_groups[pi]
        )
        out.pat_closed[idx2] = b.pat_closed[pi]
    # A closed conjunct contributing no patterns forms its own closed
    # group with no matching pattern: fields are allowed only via
    # closed_names (Go CloseInfo groups; definitions/issue271).
    var need_sentinel = False
    if len(a.pat_labels) > 0 and len(b.pat_labels) == 0 and (b.closed or b.deep_closed):
        need_sentinel = True
    if len(b.pat_labels) > 0 and len(a.pat_labels) == 0 and (a.closed or a.deep_closed):
        need_sentinel = True
    if need_sentinel and len(out.pat_labels) > 0:
        var has_sentinel = False
        for pl0 in out.pat_labels:
            if pl0.kind == K_INT:
                has_sentinel = True
                break
        if not has_sentinel:
            out.pat_labels.append(v_int(0))
            out.pat_vals.append(v_top())
            out.pat_exprs.append(out.pat_exprs[0].copy())
            var sg = -1
            for gg0 in out.pat_groups:
                if gg0 > sg:
                    sg = gg0
            out.pat_groups.append(sg + 1)
            out.pat_closed.append(True)
            out.pat_a1.append(String(""))
            out.pat_a2.append(String(""))
    # Dedup identical patterns (same label/value/aliases): self-unifies
    # during fixpoint re-evaluation otherwise duplicate pattern lists
    # every iteration, blowing up pattern application.
    var seen_pat = List[String]()
    var keep_pat = List[Int]()
    for pi4 in range(len(out.pat_labels)):
        var key_pat = (
            to_cue(out.pat_labels[pi4].copy())
            + "="
            + to_cue(out.pat_vals[pi4].copy())
            + "="
            + out.pat_a1[pi4].copy()
            + "="
            + out.pat_a2[pi4].copy()
        )
        var dup_pat = False
        for sk in seen_pat:
            if sk == key_pat:
                dup_pat = True
                break
        if not dup_pat:
            seen_pat.append(key_pat.copy())
            keep_pat.append(pi4)
    if len(keep_pat) < len(out.pat_labels):
        var nl = List[Value]()
        var nv2 = List[Value]()
        var ne = List[SrcExpr]()
        var ng = List[Int]()
        var nc = List[Bool]()
        var na1 = List[String]()
        var na2 = List[String]()
        for ki in keep_pat:
            nl.append(out.pat_labels[ki].copy())
            nv2.append(out.pat_vals[ki].copy())
            ne.append(out.pat_exprs[ki].copy())
            ng.append(out.pat_groups[ki])
            nc.append(out.pat_closed[ki])
            na1.append(out.pat_a1[ki].copy())
            na2.append(out.pat_a2[ki].copy())
        out.pat_labels = nl.copy()
        out.pat_vals = nv2.copy()
        out.pat_exprs = ne.copy()
        out.pat_groups = ng.copy()
        out.pat_closed = nc.copy()
        out.pat_a1 = na1.copy()
        out.pat_a2 = na2.copy()
    _ = apply_patterns(out)
    if defer_disj_embeds:
        var base = out.copy()
        base.embed_vals = List[Value]()
        var dresults = List[Value]()
        var derr = String("")
        for alt in emb.items:
            if alt.kind != K_STRUCT:
                var r0 = unify(base.copy(), alt.copy())
                if r0.kind == K_BOTTOM:
                    if derr.byte_length() == 0:
                        derr = r0.err.copy()
                    continue
                dresults.append(r0.copy())
                continue
            var merged = base.copy()
            var alt_ok = True
            for nm in alt.names:
                if struct_has(merged, nm.copy()):
                    var mu = unify(merged.vals[nm].copy(), alt.vals[nm].copy())
                    if mu.kind == K_BOTTOM:
                        if derr.byte_length() == 0:
                            derr = mu.err.copy()
                        alt_ok = False
                        break
                    struct_set(merged, nm.copy(), mu.copy())
                elif merged.closed and not _closed_allows(merged.copy(), nm.copy()):
                    if derr.byte_length() == 0:
                        derr = nm.copy() + ": field not allowed"
                    alt_ok = False
                    break
                else:
                    struct_set(merged, nm.copy(), alt.vals[nm].copy())
            if not alt_ok:
                continue
            for pi3 in range(len(alt.pat_labels)):
                struct_add_pattern(
                    merged,
                    alt.pat_labels[pi3].copy(),
                    alt.pat_vals[pi3].copy(),
                    alt.pat_exprs[pi3].expr(),
                    alt.pat_a1[pi3].copy(),
                    alt.pat_a2[pi3].copy(),
                )
                var nidx = len(merged.pat_groups) - 1
                merged.pat_groups[nidx] = alt.pat_groups[pi3]
                merged.pat_closed[nidx] = alt.pat_closed[pi3]
            _ = apply_patterns(merged)
            dresults.append(merged.copy())
        if len(dresults) == 0:
            return v_bottom(derr.copy())
        if len(dresults) == 1:
            return dresults[0].copy()
        return v_disj(dresults.copy(), -1).copy()
    if out.closed:
        var kept_n = List[String]()
        var kept_v = Dict[String, Value]()
        var kept_o = List[String]()
        var kept_p = List[String]()
        for nm in out.names:
            var fv = out.vals[nm].copy()
            if nm in out.optional and fv.kind == K_BOTTOM:
                continue
            kept_n.append(nm.copy())
            kept_v[nm] = fv.copy()
        for onm in out.optional:
            if onm in kept_n:
                kept_o.append(onm.copy())
        for pnm in out.present_fields:
            if pnm in kept_n:
                kept_p.append(pnm.copy())
        out.names = kept_n.copy()
        out.vals = kept_v.copy()
        out.optional = kept_o.copy()
        out.present_fields = kept_p.copy()
    # Src propagation: one-sided sources stay in src_exprs (existing
    # ident-path behavior). When both conjuncts carry sources, keep
    # them in gated_srcs for gated re-evaluation only: putting them in
    # src_exprs breaks the ident re-eval path (issue436, closeall),
    # which blindly re-evaluates src_exprs[0].
    if len(a.src_exprs) > 0 and len(b.src_exprs) == 0:
        out.src_exprs.append(a.src_exprs[0].copy())
    elif len(b.src_exprs) > 0 and len(a.src_exprs) == 0:
        out.src_exprs.append(b.src_exprs[0].copy())
    elif len(a.src_exprs) > 0 and len(b.src_exprs) > 0:
        for se_a in a.src_exprs:
            if len(out.gated_srcs) < 4:
                out.gated_srcs.append(se_a.copy())
        for se_b in b.src_exprs:
            if len(out.gated_srcs) < 4:
                out.gated_srcs.append(se_b.copy())
    for se_g in a.gated_srcs:
        if len(out.gated_srcs) < 4:
            out.gated_srcs.append(se_g.copy())
    for se_g2 in b.gated_srcs:
        if len(out.gated_srcs) < 4:
            out.gated_srcs.append(se_g2.copy())
    return out.copy()


def _split_char(s: String, ch: String) -> List[String]:
    var out = List[String]()
    var cur = String("")
    for bi in range(s.byte_length()):
        var c = String(s[byte = bi : bi + 1])
        if c == ch:
            out.append(cur.copy())
            cur = String("")
        else:
            cur += c
    out.append(cur.copy())
    return out.copy()


def _is_digits(s: String) -> Bool:
    if s.byte_length() == 0:
        return False
    for bi in range(s.byte_length()):
        var c = Int(s.as_bytes()[bi])
        if c < 48 or c > 57:
            return False
    return True


def _is_ipv4_str(s: String) -> Bool:
    var parts = _split_char(s.copy(), ".")
    if len(parts) != 4:
        return False
    for part in parts:
        if not _is_digits(part.copy()) or part.byte_length() > 3:
            return False
        var n = 0
        for bi in range(part.byte_length()):
            n = n * 10 + (Int(part.as_bytes()[bi]) - 48)
        if n > 255:
            return False
    return True


def _is_ipv6_str(s: String) -> Bool:
    if not ("." in s or ":" in s):
        return False
    if ":" not in s:
        return False
    for bi in range(s.byte_length()):
        var c = Int(s.as_bytes()[bi])
        var ok = (
            (c >= 48 and c <= 57)
            or (c >= 65 and c <= 70)
            or (c >= 97 and c <= 102)
            or c == 58
            or c == 46
        )
        if not ok:
            return False
    return True


def _is_ip_str(s: String) -> Bool:
    return _is_ipv4_str(s.copy()) or _is_ipv6_str(s.copy())


def _loose_eq(a: Value, b: Value) raises -> Bool:
    var anum = a.kind == K_INT or a.kind == K_FLOAT
    var bnum = b.kind == K_INT or b.kind == K_FLOAT
    if anum and bnum:
        if a.kind == K_INT and b.kind == K_INT and (a.s.byte_length() > 0 or b.s.byte_length() > 0):
            return _bi_cmp(int_text(a.copy()), int_text(b.copy())) == 0
        var af = Float64(a.i) if a.kind == K_INT else a.f
        var bf = Float64(b.i) if b.kind == K_INT else b.f
        return af == bf
    if a.kind != b.kind:
        return False
    if a.kind == K_STRING or a.kind == K_BYTES:
        return a.s == b.s
    if a.kind == K_BOOL:
        return a.b == b.b
    if a.kind == K_NULL:
        return True
    return to_cue(a.copy()) == to_cue(b.copy())


def _validator_detail(fname: String, other: Value) raises -> String:
    if fname == "regexp.Valid":
        if other.kind != K_STRING:
            return "not a string"
        var rev2 = Regex(other.s.copy())
        if rev2.error.byte_length() == 0:
            return String("")
        return "invalid regex: " + rev2.error.copy()
    # Empty string: satisfied. "__nv__": not a validator name.
    if (
        other.kind == K_BOUND
        or other.kind == K_TOP
        or other.kind == K_KIND
        or other.kind == K_DISJ
    ):
        return String("")
    if fname == "list.UniqueItems":
        if other.kind != K_LIST:
            return "not a list"
        for i in range(len(other.items)):
            for j in range(i + 1, len(other.items)):
                if _loose_eq(other.items[i].copy(), other.items[j].copy()):
                    return (
                        "equal value ("
                        + describe(other.items[i].copy())
                        + ") at position "
                        + String(i)
                        + " and "
                        + String(j)
                    )
        return String("")
    if fname == "list.NonEmpty":
        if other.kind != K_LIST:
            return "not a list"
        if len(other.items) == 0 and not other.open_tail:
            return "list is empty"
        return String("")
    if fname == "net.IP":
        if other.kind != K_STRING:
            return "not a string"
        if _is_ip_str(other.s.copy()):
            return String("")
        return 'ParseAddr("' + other.s + '"): unable to parse IP'
    if fname == "net.IPv4":
        if other.kind != K_STRING:
            return "not a string"
        if _is_ipv4_str(other.s.copy()):
            return String("")
        return 'ParseAddr("' + other.s + '"): unable to parse IP'
    if fname == "net.IPv6":
        if other.kind != K_STRING:
            return "not a string"
        if _is_ipv6_str(other.s.copy()):
            return String("")
        return 'ParseAddr("' + other.s + '"): unable to parse IP'
    if fname == "net.IPCIDR" or fname == "net.IPPrefix":
        if other.kind != K_STRING:
            return "not a string"
        var parts = _split_char(other.s.copy(), "/")
        if len(parts) != 2:
            return "netip.ParsePrefix: no slash in prefix"
        if not _is_ip_str(parts[0].copy()) or not _is_digits(parts[1].copy()):
            return 'netip.ParsePrefix("' + other.s + '"): unable to parse prefix'
        var bits = 0
        for bi in range(parts[1].byte_length()):
            bits = bits * 10 + (Int(parts[1].as_bytes()[bi]) - 48)
        var maxb = 32 if ":" not in parts[0] else 128
        if bits > maxb:
            return 'netip.ParsePrefix("' + other.s + '"): prefix length out of range'
        return String("")
    if fname == "net.IPPort":
        if other.kind == K_INT:
            if other.i >= 0 and other.i <= 65535:
                return String("")
            return "port out of range"
        if other.kind != K_STRING:
            return "not a string"
        var parts = _split_char(other.s.copy(), ":")
        if len(parts) >= 2 and _is_digits(parts[len(parts) - 1].copy()):
            return String("")
        return 'ParseAddrPort("' + other.s + '"): unable to parse port'
    if fname.byte_length() > 15 and String(fname[byte=0:15]) == "math.MultipleOf":
        var parts2 = _split_char(fname.copy(), ":")
        if len(parts2) != 2:
            return String("__nv__")
        var dv = 0.0
        var ok_parse = True
        var neg = False
        var txt = parts2[1].copy()
        var fi = 0
        if txt.byte_length() > 0 and String(txt[byte=0:1]) == "-":
            neg = True
            fi = 1
        var seen_dot = False
        for ci in range(fi, txt.byte_length()):
            var cc = String(txt[byte = ci : ci + 1])
            if cc == ".":
                seen_dot = True
                continue
            if not _is_digits(cc.copy()):
                ok_parse = False
                break
        if not ok_parse or txt.byte_length() == 0:
            return String("__nv__")
        # parse float manually: integer and fraction parts
        var intpart = String("")
        var fracpart = String("")
        var in_frac = False
        for ci2 in range(fi, txt.byte_length()):
            var cc2 = String(txt[byte = ci2 : ci2 + 1])
            if cc2 == ".":
                in_frac = True
                continue
            if in_frac:
                fracpart += cc2
            else:
                intpart += cc2
        var iv2 = 0.0
        for ci3 in range(intpart.byte_length()):
            iv2 = iv2 * 10.0 + Float64(Int(intpart.as_bytes()[ci3]) - 48)
        var fv2 = 0.0
        var place = 0.1
        for ci4 in range(fracpart.byte_length()):
            fv2 += Float64(Int(fracpart.as_bytes()[ci4]) - 48) * place
            place = place / 10.0
        dv = iv2 + fv2
        if neg:
            dv = -dv
        _ = seen_dot
        if dv == 0.0:
            return "multiple of zero undefined"
        if other.kind != K_INT and other.kind != K_FLOAT:
            return "not a number"
        var x = Float64(other.i) if other.kind == K_INT else other.f
        var q = x / dv
        if q != Float64(Int(q)):
            return String(other.i) + " is not a multiple of " + parts2[1]
        return String("")
    if fname.byte_length() > 18 and String(fname[byte=0:18]) == "strings.HasPrefix:":
        var pref = String(fname[byte = 18 : fname.byte_length()])
        if other.kind != K_STRING:
            return "not a string"
        if (
            other.s.byte_length() >= pref.byte_length()
            and String(other.s[byte = 0 : pref.byte_length()]) == pref
        ):
            return String("")
        return "string does not have prefix " + pref.copy()
    if fname.byte_length() > 18 and String(fname[byte=0:18]) == "strings.HasSuffix:":
        var suff = String(fname[byte = 18 : fname.byte_length()])
        if other.kind != K_STRING:
            return "not a string"
        if (
            other.s.byte_length() >= suff.byte_length()
            and String(
                other.s[byte = other.s.byte_length() - suff.byte_length() : other.s.byte_length()]
            )
            == suff
        ):
            return String("")
        return "string does not have suffix " + suff.copy()
    if fname.byte_length() > 18 and String(fname[byte=0:18]) == "strings.Contains:":
        var needle = String(fname[byte = 18 : fname.byte_length()])
        if other.kind != K_STRING:
            return "not a string"
        if needle in other.s:
            return String("")
        return "string does not contain " + needle.copy()
    if fname.byte_length() > 20 and String(fname[byte=0:20]) == "strings.ContainsAny:":
        var chars = String(fname[byte = 20 : fname.byte_length()])
        if other.kind != K_STRING:
            return "not a string"
        for ci2 in range(chars.byte_length()):
            if String(chars[byte=ci2 : ci2 + 1]) in other.s:
                return String("")
        return "string does not contain any of " + chars.copy()
    if fname.byte_length() > 16 and String(fname[byte=0:16]) == "strings.MinRunes":
        var parts3 = _split_char(fname.copy(), ":")
        if len(parts3) != 2 or other.kind != K_STRING:
            return "not a string of at least the minimum runes"
        var cnt = 0
        for bi2 in range(other.s.byte_length()):
            if (Int(other.s.as_bytes()[bi2]) & 192) != 128:
                cnt += 1
        var need = 0
        for ci5 in range(parts3[1].byte_length()):
            need = need * 10 + (Int(parts3[1].as_bytes()[ci5]) - 48)
        if cnt >= need:
            return String("")
        return "string too short"
    if fname.byte_length() > 16 and String(fname[byte=0:16]) == "strings.MaxRunes":
        var parts4 = _split_char(fname.copy(), ":")
        if len(parts4) != 2 or other.kind != K_STRING:
            return "not a string of at most the maximum runes"
        var cnt2 = 0
        for bi3 in range(other.s.byte_length()):
            if (Int(other.s.as_bytes()[bi3]) & 192) != 128:
                cnt2 += 1
        var need2 = 0
        for ci6 in range(parts4[1].byte_length()):
            need2 = need2 * 10 + (Int(parts4[1].as_bytes()[ci6]) - 48)
        if cnt2 <= need2:
            return String("")
        return "string too long"
    if fname.byte_length() > 14 and String(fname[byte=0:14]) == "list.IsSorted:":
        if other.kind != K_LIST:
            return "not a list"
        var desc = String(fname[byte = 14 : fname.byte_length()]) == "desc"
        for si in range(len(other.items) - 1):
            var c = _val_cmp(other.items[si].copy(), other.items[si + 1].copy())
            if c == 99:  # incomparable: defer
                return String("")
            if (not desc and c > 0) or (desc and c < 0):
                return "list is not sorted"
        return String("")
    return String("__nv__")


def _val_cmp(a0: Value, b0: Value) raises -> Int:
    # 99 = incomparable (defer). Scalars only.
    var a = a0.copy()
    var b = b0.copy()
    if a.kind == K_DISJ:
        a = _pick_disj(a.copy())
    if b.kind == K_DISJ:
        b = _pick_disj(b.copy())
    var anum = a.kind == K_INT or a.kind == K_FLOAT
    var bnum = b.kind == K_INT or b.kind == K_FLOAT
    if anum and bnum:
        if a.kind == K_INT and b.kind == K_INT and (a.s.byte_length() > 0 or b.s.byte_length() > 0):
            return _bi_cmp(int_text(a.copy()), int_text(b.copy()))
        var fa: Float64 = Float64(a.i) if a.kind == K_INT else a.f
        var fb: Float64 = Float64(b.i) if b.kind == K_INT else b.f
        if fa < fb:
            return -1
        return 1 if fa > fb else 0
    if (a.kind == K_STRING or a.kind == K_BYTES) and (
        b.kind == K_STRING or b.kind == K_BYTES
    ):
        if a.s < b.s:
            return -1
        return 1 if a.s > b.s else 0
    if a.kind == K_BOOL and b.kind == K_BOOL:
        if a.b == b.b:
            return 0
        return -1 if not a.b else 1
    if a.kind == K_NULL and b.kind == K_NULL:
        return 0
    return 99


def unify(a_in: Value, b_in: Value) raises -> Value:
    var av = a_in.validators.copy()
    var bv = b_in.validators.copy()
    var r = _unify_main(a_in.copy(), b_in.copy())
    if r.kind == K_BOTTOM or r.kind == K_FUNC:
        return r.copy()
    for vname in av:
        var d1 = _validator_detail(vname.copy(), r.copy())
        if d1 != "__nv__" and d1.byte_length() > 0:
            return v_bottom(
                "invalid value "
                + describe(r.copy())
                + " (does not satisfy "
                + vname.copy()
                + "): "
                + d1.copy()
            )
    for vname2 in bv:
        var d2 = _validator_detail(vname2.copy(), r.copy())
        if d2 != "__nv__" and d2.byte_length() > 0:
            return v_bottom(
                "invalid value "
                + describe(r.copy())
                + " (does not satisfy "
                + vname2.copy()
                + "): "
                + d2.copy()
            )
    # Recheck deferred bounds carried on either operand or the result
    # (len>=`N` on an open list defers until the tail closes).
    var carried = Value(K_BOUND)
    carried.s = String("&")
    for p in a_in.bounds:
        carried.items.append(p.copy())
    for p in b_in.bounds:
        carried.items.append(p.copy())
    for p in r.bounds:
        carried.items.append(p.copy())
    if len(carried.items) > 0:
        if not _bound_satisfied(carried.copy(), r.copy()):
            return v_bottom(
                "invalid value "
                + describe(r.copy())
                + ": out of bound "
                + describe(carried.copy())
            )
        var kept2 = r.copy()
        kept2.bounds = List[Value]()
        for p in carried.items:
            kept2.bounds.append(p.copy())
        return kept2.copy()
    return r.copy()


def _is_temporal_bottom(v: Value) -> Bool:
    # Bottoms from not-yet-resolved references during fixpoint iteration.
    # Unifying with a concrete conjunct keeps the concrete side; if the
    # reference never resolves, the fixpoint leaves a temporal bottom in
    # the referencing field itself (never unified away there).
    var err_t = v.err.copy()
    while (
        err_t.byte_length() > 7 and String(err_t[byte=0:7]) == "field '"
    ):
        var colon_at = -1
        for ci_t in range(err_t.byte_length() - 1):
            if ci_t + 3 <= err_t.byte_length() and String(
                err_t[byte = ci_t : ci_t + 3]
            ) == "': ":
                colon_at = ci_t + 3
                break
        if colon_at < 0:
            break
        err_t = String(err_t[byte = colon_at : err_t.byte_length()]).copy()
    var p4 = "non-concrete value"
    if (
        err_t.byte_length() > p4.byte_length()
        and String(err_t[byte = 0 : p4.byte_length()]) == p4
    ):
        return True
    var ip = "invalid interpolation: "
    while (
        err_t.byte_length() > ip.byte_length()
        and String(err_t[byte=0:ip.byte_length()]) == ip
    ):
        err_t = String(err_t[byte=ip.byte_length():err_t.byte_length()])
    if "non-concrete argument" in err_t:
        return True
    if "empty list in call to or" in err_t:
        return True
    if "unresolved disjunction" in err_t:
        return True
    # Empty-disjunction bottoms whose component errors are all
    # temporal are themselves temporal (built from not-yet-resolved
    # operands during fixpoint iteration, e.g. cycle/051 z1 at
    # iteration 0); permanent components keep it permanent.
    var ed_opt = err_t.find("in empty disjunction: ")
    var ed_skip = 22
    if ed_opt is None:
        ed_opt = err_t.find("empty disjunction: ")
        ed_skip = 19
    if ed_opt is not None:
        var ed_at = ed_opt.value()
        var tail = String(
            err_t[byte = ed_at + ed_skip : err_t.byte_length()]
        )
        var all_temporal = True
        var saw_any = False
        var part_t = String("")
        var ti = 0
        while ti <= tail.byte_length():
            if ti == tail.byte_length() or String(
                tail[byte=ti : ti + 1]
            ) == ";":
                if part_t.byte_length() > 0:
                    saw_any = True
                    if not _is_temporal_bottom(
                        v_bottom(String(part_t.strip()))
                    ):
                        all_temporal = False
                part_t = String("")
            else:
                part_t += String(tail[byte=ti : ti + 1])
            ti += 1
        if saw_any and all_temporal:
            return True
    var pp = "pending field: "
    if (
        err_t.byte_length() > pp.byte_length()
        and String(err_t[byte = 0 : pp.byte_length()]) == pp
    ):
        return True
    var p1 = "undefined identifier: "
    var p2 = "cycle with field: "
    var p3 = "undefined field: "
    if (
        err_t.byte_length() > p1.byte_length()
        and String(err_t[byte = 0 : p1.byte_length()]) == p1
    ):
        return True
    if (
        err_t.byte_length() > p2.byte_length()
        and String(err_t[byte = 0 : p2.byte_length()]) == p2
    ):
        return True
    # Selects against not-yet-complete snapshots (sibling conjunct
    # not yet applied this iteration) report undefined field; the
    # field may resolve in a later iteration (closedness_old
    # reroot: b1: b.zx beside b1: {d: 1}).
    if (
        err_t.byte_length() > p3.byte_length()
        and String(err_t[byte = 0 : p3.byte_length()]) == p3
    ):
        return True
    return False


def _is_conflict_bottom(v: Value) -> Bool:
    if v.kind != K_BOTTOM:
        return False
    # Mismatched-type conflicts are permanent: a concrete conjunct
    # re-applied later in the fixpoint must not replace them.
    if "(mismatched types" in v.err:
        return False
    var cp = String("conflicting values ")
    return (
        v.err.byte_length() >= cp.byte_length()
        and String(v.err[byte = 0 : cp.byte_length()]) == cp
    )


def _scalar_of(v_in: Value) -> Value:
    var v = v_in.copy()
    if v.kind == K_STRUCT and len(v.embed_vals) == 1:
        return v.embed_vals[0].copy()
    return v.copy()


def collapse_scalar_embed(v_in: Value) -> Value:
    # Values that only embed a scalar conjunct (post-unify) normalize
    # to the scalar (issue3993 / validator-shaped structs).
    var v = v_in.copy()
    if v.kind != K_STRUCT or len(v.names) > 0:
        return v.copy()
    if len(v.embed_vals) == 1:
        var ev = v.embed_vals[0].copy()
        if ev.kind != K_STRUCT and ev.kind != K_LIST and ev.kind != K_DISJ:
            return ev.copy()
    return v.copy()


def collapse_hidden_scalar(v_in: Value) -> Value:
    # Operand-position collapse (Go vertex kind): a struct whose
    # only content besides one scalar embed is hidden/definition
    # fields still has the scalar's kind (issue4251: {string,
    # _must: ...} self operand is non-concrete string).
    var v = v_in.copy()
    if v.kind != K_STRUCT or len(v.embed_vals) != 1:
        return v.copy()
    var ev = v.embed_vals[0].copy()
    if ev.kind == K_STRUCT or ev.kind == K_LIST or ev.kind == K_DISJ:
        return v.copy()
    for nm in v.names:
        if nm.byte_length() == 0:
            return v.copy()
        var c0 = String(nm[byte=0:1])
        if c0 != "_" and c0 != "#":
            return v.copy()
    return ev.copy()


def _struct_disj_context(st: Value) -> Bool:
    if st.kind != K_STRUCT:
        return False
    if len(st.names) > 0 or len(st.pat_labels) > 0:
        return True
    if len(st.embed_vals) > 0 or len(st.embed_exprs) > 0:
        return True
    return False


def _filter_disj_kind_for_struct(alts: List[Value], ctx: Value) raises -> List[Value]:
    # Go: a struct with fields/embeds discriminates a disjunction when
    # exactly one alternative is a struct (disjunctions/embed.txtar).
    if not _struct_disj_context(ctx.copy()):
        return alts.copy()
    var n_struct = 0
    for alt in alts:
        if alt.kind == K_STRUCT:
            n_struct += 1
    if n_struct != 1:
        return alts.copy()
    var out = List[Value]()
    for alt in alts:
        if alt.kind == K_BOTTOM or alt.kind == K_STRUCT or alt.kind == K_TOP:
            out.append(alt.copy())
    if len(out) == 0:
        return alts.copy()
    return out.copy()


def _nodes_over(v: Value, budget: Int) raises -> Bool:
    var stack = List[Value]()
    stack.append(v.copy())
    var count = 0
    while len(stack) > 0:
        var cur = stack.pop()
        count += 1
        if count > budget:
            return True
        if cur.kind == K_STRUCT:
            for nm in cur.names:
                stack.append(cur.vals[nm].copy())
            for pv in cur.pat_vals:
                stack.append(pv.copy())
            for ev in cur.embed_vals:
                stack.append(ev.copy())
        elif cur.kind == K_LIST or cur.kind == K_DISJ:
            for it in cur.items:
                stack.append(it.copy())
    return False


def _contains_nested_disj(v: Value, depth: Int) raises -> Bool:
    if v.kind == K_DISJ and depth > 0:
        return True
    if v.kind == K_STRUCT:
        for nm in v.names:
            if _contains_nested_disj(v.vals[nm].copy(), depth + 1):
                return True
        for pv in v.pat_vals:
            if _contains_nested_disj(pv.copy(), depth + 1):
                return True
        for ev in v.embed_vals:
            if _contains_nested_disj(ev.copy(), depth + 1):
                return True
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            if _contains_nested_disj(it.copy(), depth + 1):
                return True
    return False


def _unify_main(a_in: Value, b_in: Value) raises -> Value:
    var a = a_in.copy()
    var b = b_in.copy()
    if a.kind == K_BOTTOM:
        if _is_temporal_bottom(a.copy()) and b.kind != K_TOP:
            # An unresolved disjunction conjunct stays an incomplete
            # error at its own vertex even when another conjunct
            # determines the value (cycle/051 xc3: 6 & xc1-2 with
            # xc1 = 8 | 9); dependents still see the partial value
            # via fixpoint history. Other temporal bottoms absorb.
            if "unresolved disjunction" in a.err:
                return a.copy()
            return b.copy()
        if _is_conflict_bottom(a.copy()) and is_concrete(b.copy()):
            return b.copy()
        if (
            b.kind == K_BOTTOM
            and "__guard_err__" in a.validators
            and "__guard_err__" in b.validators
        ):
            # Two comprehension-guard errors on one vertex: Go keeps
            # both (vertex error list), joined at format time.
            var nb4 = v_bottom(a.err.copy() + "\n" + b.err.copy())
            for tg4 in a.validators:
                nb4.validators.append(tg4.copy())
            for tg5 in b.validators:
                if tg5 not in nb4.validators:
                    nb4.validators.append(tg5.copy())
            return nb4.copy()
        return a.copy()
    if b.kind == K_BOTTOM:
        if _is_temporal_bottom(b.copy()) and a.kind != K_TOP:
            if "unresolved disjunction" in b.err:
                return b.copy()
            return a.copy()
        if _is_conflict_bottom(b.copy()) and is_concrete(a.copy()):
            return a.copy()
        return b.copy()
    if a.kind == K_TOP:
        return b.copy()
    if b.kind == K_TOP:
        return a.copy()
    if (
        a.kind == K_STRUCT
        and len(a.names) == 0
        and len(a.embed_vals) == 0
        and len(a.embed_exprs) == 0
        and (b.kind == K_FUNC or b.kind == K_BOUND or b.kind == K_KIND)
        and b.kind == K_BOUND
        and b.s.byte_length() > 3
        and String(b.s[byte=0:3]) == "len"
    ):
        # struct.MaxFields/MinFields validator: check field count,
        # result is the struct (Go validator(erased) conjunct).
        if _bound_satisfied(b.copy(), a.copy()):
            return a.copy()
        return v_bottom(
            "invalid value "
            + describe(a.copy())
            + ": out of bound "
            + describe(b.copy())
        )
    if (
        a.kind == K_STRUCT
        and len(a.names) == 0
        and len(a.embed_vals) == 0
        and len(a.embed_exprs) == 0
        and len(a.src_exprs) == 0
        and (b.kind == K_FUNC or b.kind == K_BOUND or b.kind == K_KIND)
    ):
        return b.copy()
    if (
        b.kind == K_STRUCT
        and len(b.names) == 0
        and len(b.embed_vals) == 0
        and len(b.embed_exprs) == 0
        and (a.kind == K_FUNC or a.kind == K_BOUND or a.kind == K_KIND)
        and a.kind == K_BOUND
        and a.s.byte_length() > 3
        and String(a.s[byte=0:3]) == "len"
    ):
        if _bound_satisfied(a.copy(), b.copy()):
            return b.copy()
        return v_bottom(
            "invalid value "
            + describe(b.copy())
            + ": out of bound "
            + describe(a.copy())
        )
    if (
        b.kind == K_STRUCT
        and len(b.names) == 0
        and len(b.embed_vals) == 0
        and len(b.embed_exprs) == 0
        and len(b.src_exprs) == 0
        and (a.kind == K_FUNC or a.kind == K_BOUND or a.kind == K_KIND)
    ):
        return a.copy()
    if (
        a.kind == K_STRUCT
        and len(a.names) == 0
        and len(a.embed_vals) == 1
        and b.kind != K_STRUCT
    ):
        var eu3 = unify(a.embed_vals[0].copy(), b.copy())
        if eu3.kind == K_BOTTOM:
            return eu3.copy()
        return eu3.copy()
    if (
        b.kind == K_STRUCT
        and len(b.names) == 0
        and len(b.embed_vals) == 1
        and a.kind != K_STRUCT
    ):
        var eu4 = unify(b.embed_vals[0].copy(), a.copy())
        if eu4.kind == K_BOTTOM:
            return eu4.copy()
        return eu4.copy()
    if a.kind == K_FUNC or b.kind == K_FUNC:
        if a.kind == K_FUNC and b.kind == K_FUNC:
            if a.s == b.s:
                return a.copy()
            # Validator conjuncts accumulate (Go: checks list):
            # `matchN(...) & existsN(...)` merges into a chain
            # applied to the eventual value conjunct, instead of
            # conflicting func and func.
            var a_is_val = (
                a.s == "matchIf"
                or a.s == "existsN"
                or a.s == "countN"
                or a.s == "__validators__"
                or a.s == "matchN"
                or (
                    a.s.byte_length() > 7
                    and String(a.s[byte=0:7]) == "matchN:"
                )
            )
            var b_is_val = (
                b.s == "matchIf"
                or b.s == "existsN"
                or b.s == "countN"
                or b.s == "__validators__"
                or b.s == "matchN"
                or (
                    b.s.byte_length() > 7
                    and String(b.s[byte=0:7]) == "matchN:"
                )
            )
            if a_is_val and b_is_val:
                var merged_v = v_func("__validators__")
                if a.s == "__validators__":
                    for mi in a.items:
                        merged_v.items.append(mi.copy())
                else:
                    merged_v.items.append(a.copy())
                if b.s == "__validators__":
                    for mi in b.items:
                        merged_v.items.append(mi.copy())
                else:
                    merged_v.items.append(b.copy())
                return merged_v.copy()
            return v_bottom(
                "conflicting values "
                + describe(a.copy())
                + " and "
                + describe(b.copy())
            )
        var fname = a.s.copy()
        var other = b.copy()
        if b.kind == K_FUNC:
            fname = b.s.copy()
            other = a.copy()
        if fname == "__validators__":
            var fvalv = a.copy() if a.kind == K_FUNC else b.copy()
            var accv = other.copy()
            for sub_v in fvalv.items:
                accv = unify(sub_v.copy(), accv.copy())
                if accv.kind == K_BOTTOM:
                    return accv.copy()
            return accv.copy()
        if fname == "existsN" or fname == "countN":
            # Self-less count validator: items[0] is the bound,
            # items[1:] the evaluated boolean results. Pass =
            # return other untouched; fail = Go-worded bottom
            # (struct child for struct values, like matchN).
            var fvalc = a.copy() if a.kind == K_FUNC else b.copy()
            if len(fvalc.items) == 0:
                return other.copy()
            var boundc = fvalc.items[0].copy()
            if boundc.kind == K_BOTTOM:
                return boundc.copy()
            var cntc = 0
            for ici in range(1, len(fvalc.items)):
                var itc = fvalc.items[ici].copy()
                if itc.kind == K_BOOL and itc.b:
                    cntc += 1
            var okc2 = False
            var expc = describe(boundc.copy())
            if boundc.kind == K_DISJ:
                # Compound bound (1 | 2): some arm must admit cnt.
                for arm_c in boundc.items:
                    if arm_c.kind == K_INT and cntc == arm_c.i:
                        okc2 = True
                        break
                    if arm_c.kind == K_BOUND and _bound_satisfied(
                        arm_c.copy(), v_int(cntc)
                    ):
                        okc2 = True
                        break
            elif boundc.kind == K_INT:
                okc2 = cntc == boundc.i
                expc = String(boundc.i)
            elif boundc.kind == K_BOUND and len(boundc.items) > 0:
                if boundc.s == "&":
                    okc2 = True
                    for sub_c in boundc.items:
                        var st_c = sub_c.items[0].copy()
                        var tv_c = (
                            st_c.i if st_c.kind == K_INT else Int(st_c.f)
                        )
                        if sub_c.s == ">=":
                            okc2 = okc2 and cntc >= tv_c
                        elif sub_c.s == "<=":
                            okc2 = okc2 and cntc <= tv_c
                        elif sub_c.s == ">":
                            okc2 = okc2 and cntc > tv_c
                        elif sub_c.s == "<":
                            okc2 = okc2 and cntc < tv_c
                        elif sub_c.s == "==":
                            okc2 = okc2 and cntc == tv_c
                else:
                    var tgtc = boundc.items[0].copy()
                    var tvc = (
                        tgtc.i if tgtc.kind == K_INT else Int(tgtc.f)
                    )
                    if boundc.s == ">=":
                        okc2 = cntc >= tvc
                    elif boundc.s == "<=":
                        okc2 = cntc <= tvc
                    elif boundc.s == ">":
                        okc2 = cntc > tvc
                    elif boundc.s == "<":
                        okc2 = cntc < tvc
                    elif boundc.s == "==":
                        okc2 = cntc == tvc
            if okc2:
                return other.copy()
            var failc = (
                fname.copy()
                + ": "
                + String(cntc)
                + " matched, expected "
                + expc.copy()
            )
            if other.kind == K_STRUCT:
                var out_c = other.copy()
                struct_set(out_c, "_", v_bottom(failc.copy()))
                return out_c.copy()
            return v_bottom(failc.copy())
        if fname == "matchIf":
            var fval2 = a.copy() if a.kind == K_FUNC else b.copy()
            if len(fval2.items) < 2:
                return other.copy()
            var cond = fval2.items[0].copy()
            var cu = unify(
                _finalize_self_defaults(other.copy()), cond.copy()
            )
            var cmatch = cu.kind != K_BOTTOM
            if cmatch and cond.kind == K_STRUCT and cu.kind == K_STRUCT:
                for rn2 in cond.required:
                    if rn2 not in cu.vals:
                        cmatch = False
                        break
                    var rv2 = cu.vals[rn2].copy()
                    if rv2.kind == K_KIND or rv2.kind == K_TOP:
                        cmatch = False
                        break
                if cmatch:
                    for cn in cond.names:
                        if cn not in cu.vals:
                            continue
                        var cschema = cond.vals[cn].copy()
                        if cschema.kind == K_BOUND:
                            if _has_abstract_bound(cschema.copy()) or not _bound_satisfied(cschema.copy(), cu.vals[cn].copy()):
                                cmatch = False
                                break
                # Go matchIf: condition holds iff Validate(Unify(self,
                # ifSchema), Final) == nil (compile/validator.go).
                if cmatch and _contains_bottom(cu.copy()):
                    cmatch = False
            var target = fval2.items[1].copy()
            if not cmatch and len(fval2.items) > 2:
                target = fval2.items[2].copy()
            var tu = unify(target.copy(), other.copy())
            if tu.kind == K_BOTTOM:
                return v_bottom(
                    "invalid value "
                    + describe(other.copy())
                    + " (does not satisfy matchIf): "
                    + tu.err.copy()
                )
            return tu.copy()
        if fname == "matchN" or (
            fname.byte_length() > 7 and String(fname[byte=0:7]) == "matchN:"
        ):
            var fval = a.copy() if a.kind == K_FUNC else b.copy()
            var matched = 0
            var self_fin = _finalize_self_defaults(other.copy())
            for sch in fval.items:
                if sch.kind == K_BOTTOM:
                    # Bottom pattern (e.g. incomplete bound over
                    # an abstract operand): unify would absorb a
                    # temporal bottom into the candidate, but a
                    # pattern that cannot validate never matches.
                    continue
                var u2 = unify(self_fin.copy(), sch.copy())
                if u2.kind == K_BOTTOM:
                    continue
                var req_ok = True
                if sch.kind == K_STRUCT and u2.kind == K_STRUCT:
                    for rn in sch.required:
                        if rn not in u2.vals:
                            req_ok = False
                            break
                        var rv = u2.vals[rn].copy()
                        if rv.kind == K_KIND or rv.kind == K_TOP or rv.kind == K_BOUND:
                            req_ok = False
                            break
                # Go: match iff Validate(Unify(pattern, candidate),
                # Final) == nil (list.MatchN): a bottom anywhere in
                # the unified value (e.g. {bar!: string} & {bar: 2})
                # means the pattern does not match.
                if req_ok and _contains_bottom(u2.copy()):
                    req_ok = False
                if req_ok and _has_abstract_bound(u2.copy()):
                    req_ok = False
                # The unified value may have consumed the bound
                # (5 & >n with abstract n reads n as 0 in
                # _bound_satisfied); the pattern itself is what
                # Go validates, so check sch too.
                if req_ok and _has_abstract_bound(sch.copy()):
                    req_ok = False
                if req_ok:
                    matched += 1
            var op = String(
                fname[byte = 7 : fname.byte_length()]
            ) if fname.byte_length() > 7 else String("==")
            var okm = False
            if op == "&":
                okm = matched > fval.i and matched <= Int(fval.f)
            elif op == ">":
                okm = matched > fval.i
            elif op == "<":
                okm = matched < fval.i
            elif op == "<=":
                okm = matched <= fval.i
            elif op == "==":
                okm = matched == fval.i
            else:
                okm = matched >= fval.i
            if okm:
                return other.copy()
            var failmsg = (
                "invalid value "
                + describe(other.copy())
                + " (does not satisfy matchN): matches "
                + String(matched)
                + " of "
                + String(fval.i)
                + " required patterns"
            )
            if other.kind == K_STRUCT:
                # Validator failure on a struct is a child error: the
                # struct keeps its fields (select.indirect #Job:
                # matchN(1, [#NormalJob]) & {opt: _} retains opt).
                var out_s = other.copy()
                struct_set(out_s, "_", v_bottom(failmsg.copy()))
                return out_s.copy()
            return v_bottom(failmsg.copy())
        var detail = _validator_detail(fname.copy(), other.copy())
        if detail == "__nv__":
            return v_bottom(
                "conflicting values "
                + describe(a.copy())
                + " and "
                + describe(b.copy())
            )
        if other.kind == K_BOTTOM:
            return other.copy()
        if detail.byte_length() == 0:
            var validated = other.copy()
            validated.validators.append(fname.copy())
            return validated.copy()
        return v_bottom(
            "invalid value "
            + describe(other.copy())
            + " (does not satisfy "
            + fname.copy()
            + "): "
            + detail.copy()
        )
    if a.kind == K_STRUCT and b.kind == K_DISJ and len(a.embed_vals) == 1:
        var evs = a.embed_vals[0].copy()
        if (
            evs.kind == K_INT
            or evs.kind == K_FLOAT
            or evs.kind == K_STRING
            or evs.kind == K_BYTES
            or evs.kind == K_KIND
        ):
            var uemb = unify(evs.copy(), b.copy())
            if uemb.kind != K_BOTTOM:
                var outs = a.copy()
                if uemb.kind == K_INT or uemb.kind == K_FLOAT or uemb.kind == K_STRING or uemb.kind == K_BYTES or uemb.kind == K_KIND:
                    outs.embed_vals = List[Value]()
                    outs.embed_vals.append(uemb.copy())
                return outs.copy()
    if b.kind == K_STRUCT and a.kind == K_DISJ and len(b.embed_vals) == 1:
        var evs2 = b.embed_vals[0].copy()
        if (
            evs2.kind == K_INT
            or evs2.kind == K_FLOAT
            or evs2.kind == K_STRING
            or evs2.kind == K_BYTES
            or evs2.kind == K_KIND
        ):
            var uemb2 = unify(a.copy(), evs2.copy())
            if uemb2.kind != K_BOTTOM:
                var outs2 = b.copy()
                if uemb2.kind == K_INT or uemb2.kind == K_FLOAT or uemb2.kind == K_STRING or uemb2.kind == K_BYTES or uemb2.kind == K_KIND:
                    outs2.embed_vals = List[Value]()
                    outs2.embed_vals.append(uemb2.copy())
                return outs2.copy()
    if a.kind == K_DISJ or b.kind == K_DISJ:
        if (_nodes_over(a.copy(), 250) and _contains_nested_disj(a.copy(), 0)) or (
            _nodes_over(b.copy(), 250) and _contains_nested_disj(b.copy(), 0)
        ):
            return v_bottom("structural cycle detected")
        if a.kind == K_DISJ and b.kind == K_DISJ and value_eq(a.copy(), b.copy()):
            # Idempotent conjunct: identical disjunctions unify to
            # themselves, not the pairwise cross product
            # (pattern re-application per iteration).
            return a.copy()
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
        if a.kind == K_DISJ and b.kind != K_DISJ:
            ao = _filter_disj_kind_for_struct(ao.copy(), b.copy())
        if b.kind == K_DISJ and a.kind != K_DISJ:
            bo = _filter_disj_kind_for_struct(bo.copy(), a.copy())
        var results = List[Value]()
        var pair_errs = List[String]()
        var user_pair_errs = List[String]()
        # Prune bottom options when non-bottom alternatives exist on the
        # same side (their errors are retained for the empty-disjunction
        # message). Keeps pair products bounded on large disjunctions.
        var ao_idx = List[Int]()
        var bo_idx = List[Int]()
        var has_nb_a = False
        var has_nb_b = False
        for oi in range(len(ao)):
            if ao[oi].kind != K_BOTTOM:
                has_nb_a = True
        for oj in range(len(bo)):
            if bo[oj].kind != K_BOTTOM:
                has_nb_b = True
        if has_nb_a or has_nb_b:
            var ao2 = List[Value]()
            for oi2 in range(len(ao)):
                if has_nb_a and ao[oi2].kind == K_BOTTOM:
                    if ao[oi2].err.byte_length() > 0:
                        var dup2 = False
                        var dest = pair_errs.copy()
                        if ao[oi2].user_err:
                            dest = user_pair_errs.copy()
                        for pe2 in dest:
                            if pe2 == ao[oi2].err:
                                dup2 = True
                                break
                        if not dup2:
                            if ao[oi2].user_err:
                                user_pair_errs.append(ao[oi2].err.copy())
                            else:
                                pair_errs.append(ao[oi2].err.copy())
                    continue
                ao_idx.append(oi2)
                ao2.append(ao[oi2].copy())
            var bo2 = List[Value]()
            for oj2 in range(len(bo)):
                if has_nb_b and bo[oj2].kind == K_BOTTOM:
                    if bo[oj2].err.byte_length() > 0:
                        var dup3 = False
                        var dest2 = pair_errs.copy()
                        if bo[oj2].user_err:
                            dest2 = user_pair_errs.copy()
                        for pe3 in dest2:
                            if pe3 == bo[oj2].err:
                                dup3 = True
                                break
                        if not dup3:
                            if bo[oj2].user_err:
                                user_pair_errs.append(bo[oj2].err.copy())
                            else:
                                pair_errs.append(bo[oj2].err.copy())
                    continue
                bo_idx.append(oj2)
                bo2.append(bo[oj2].copy())
            ao = ao2.copy()
            bo = bo2.copy()
        else:
            for oi3 in range(len(ao)):
                ao_idx.append(oi3)
            for oj3 in range(len(bo)):
                bo_idx.append(oj3)
        var def_idx = -1
        var def_a = -1
        var def_b = -1
        # Go default modes per arm (adt/disjunct.go): 0=maybe (operand
        # has no defaults), 1=is (arm is its operand's default),
        # 2=not (operand has defaults, arm unmarked). A shadow arm
        # (flattened from a marked nested disjunction) counts as is
        # only on the right operand (dn in Go's crossProduct).
        var has_def_a = False
        if a.kind == K_DISJ:
            has_def_a = a.default_idx >= 0
            if not has_def_a:
                for alt_pre in a.items:
                    if alt_pre.is_default:
                        has_def_a = True
                        break
        var has_def_b = False
        if b.kind == K_DISJ:
            has_def_b = b.default_idx >= 0
            if not has_def_b:
                for alt_pre2 in b.items:
                    if alt_pre2.is_default:
                        has_def_b = True
                        break
        var a_modes = List[Int]()
        for mi in range(len(ao)):
            if a.kind != K_DISJ:
                a_modes.append(1 if ao[mi].is_default else 0)
            elif not has_def_a:
                a_modes.append(0)
            elif a.default_idx == ao_idx[mi] or ao[mi].is_default:
                a_modes.append(1)
            else:
                a_modes.append(2)
        var b_modes = List[Int]()
        for mj in range(len(bo)):
            if b.kind != K_DISJ:
                b_modes.append(1 if bo[mj].is_default else 0)
            elif not has_def_b:
                b_modes.append(0)
            elif b.default_idx == bo_idx[mj] or bo[mj].is_default or bo[mj].shadow_def:
                b_modes.append(1)
            else:
                b_modes.append(2)
        var pair_modes_a = List[Int]()
        var pair_modes_b = List[Int]()
        var hard_flags = List[Bool]()
        var a_surv = False
        var b_surv = False
        var both_def_cues = List[String]()
        var both_def_idx = List[Int]()
        for i in range(len(ao)):
            for j in range(len(bo)):
                # Self-reference cycle (edge selfref): a field of one
                # arm is the enclosing disjunction itself while the
                # other arm has no such field: Go eliminates the pair.
                var selfref_drop = False
                if ao[i].kind == K_STRUCT and bo[j].kind == K_STRUCT:
                    if a.kind == K_DISJ:
                        for fnm_s in bo[j].names:
                            if fnm_s in ao[i].vals:
                                continue
                            var fv_s = bo[j].vals[fnm_s].copy()
                            if fv_s.kind == K_DISJ and len(fv_s.items) == len(a.items) and to_cue(
                                fv_s.copy()
                            ) == to_cue(a.copy()):
                                selfref_drop = True
                                break
                            if (
                                fv_s.kind == K_STRUCT
                                and "__single_disjunct__" in fv_s.validators
                            ):
                                var fcue = to_cue(fv_s.copy())
                                if fcue == to_cue(a.copy()):
                                    selfref_drop = True
                                    break
                                for arm_s in a.items:
                                    if to_cue(arm_s.copy()) == fcue:
                                        selfref_drop = True
                                        break
                                if selfref_drop:
                                    break
                    if not selfref_drop and b.kind == K_DISJ:
                        for fnm_s2 in ao[i].names:
                            if fnm_s2 in bo[j].vals:
                                continue
                            var fv_s2 = ao[i].vals[fnm_s2].copy()
                            if fv_s2.kind == K_DISJ and len(fv_s2.items) == len(b.items) and to_cue(
                                fv_s2.copy()
                            ) == to_cue(b.copy()):
                                selfref_drop = True
                                break
                            if (
                                fv_s2.kind == K_STRUCT
                                and "__single_disjunct__" in fv_s2.validators
                            ):
                                var fcue2 = to_cue(fv_s2.copy())
                                if fcue2 == to_cue(b.copy()):
                                    selfref_drop = True
                                    break
                                for arm_s2 in b.items:
                                    if to_cue(arm_s2.copy()) == fcue2:
                                        selfref_drop = True
                                        break
                                if selfref_drop:
                                    break
                var u = (
                    v_bottom("self-reference cycle")
                    if selfref_drop
                    else unify(ao[i].copy(), bo[j].copy())
                )
                if u.kind == K_BOTTOM and u.err.byte_length() > 0:
                    var seen = False
                    var dest3 = pair_errs.copy()
                    if u.user_err:
                        dest3 = user_pair_errs.copy()
                    for pe in dest3:
                        if pe == u.err:
                            seen = True
                            break
                    if not seen:
                        if u.user_err:
                            user_pair_errs.append(u.err.copy())
                        else:
                            pair_errs.append(u.err.copy())
                if u.kind != K_BOTTOM:
                    # A non-disjunction operand's sole alt is
                    # vacuously the default choice (D & S keeps
                    # D's default arm); a disjunction alt must be
                    # its operand's default alt.
                    var a_def_alt = (
                        a.kind != K_DISJ
                        or a.default_idx == ao_idx[i]
                        or ao[i].is_default
                    )
                    var b_def_alt = (
                        b.kind != K_DISJ
                        or b.default_idx == bo_idx[j]
                        or bo[j].is_default
                    )
                    if a_def_alt:
                        a_surv = True
                        if def_a < 0:
                            def_a = len(results)
                    if b_def_alt:
                        b_surv = True
                        if def_b < 0:
                            def_b = len(results)
                    if a_def_alt and b_def_alt:
                        var uc = to_cue(u.copy())
                        if uc not in both_def_cues:
                            both_def_cues.append(uc.copy())
                            both_def_idx.append(len(results))
                    pair_modes_a.append(a_modes[i])
                    pair_modes_b.append(b_modes[j])
                    if u.kind == K_STRUCT:
                        for se_a in ao[i].src_exprs:
                            if len(u.src_exprs) < 4:
                                u.src_exprs.append(se_a.copy())
                        for se_b in bo[j].src_exprs:
                            if len(u.src_exprs) < 4:
                                u.src_exprs.append(se_b.copy())
                    results.append(u.copy())
                    hard_flags.append(_contains_permanent_bottom(u.copy()))
        # Go combineDefault2: a side whose defaults all died in the
        # cross product drops to maybe; result mode is the max.
        var left_drops = True
        var right_drops = True
        for pi2 in range(len(results)):
            if pair_modes_a[pi2] == 1:
                left_drops = False
            if pair_modes_b[pi2] == 1:
                right_drops = False
        for pi3 in range(len(results)):
            var ma2 = 0 if left_drops else pair_modes_a[pi3]
            var mb2 = 0 if right_drops else pair_modes_b[pi3]
            results[pi3].is_default = (ma2 if ma2 > mb2 else mb2) == 1
        var any_hard = False
        var any_clean = False
        for hf in hard_flags:
            if hf:
                any_hard = True
            else:
                any_clean = True
        if any_hard and any_clean:
            var kept = List[Value]()
            var remap = List[Int]()
            var ndef_a = -1
            var ndef_b = -1
            for ri in range(len(results)):
                if hard_flags[ri]:
                    remap.append(-1)
                    continue
                remap.append(len(kept))
                if ri == def_a:
                    ndef_a = len(kept)
                if ri == def_b:
                    ndef_b = len(kept)
                kept.append(results[ri].copy())
            results = kept.copy()
            def_a = ndef_a
            def_b = ndef_b
        var a_has_def = False
        var b_has_def = False
        if a.kind == K_DISJ:
            a_has_def = a.default_idx >= 0
            if not a_has_def:
                for alt0 in a.items:
                    if alt0.is_default:
                        a_has_def = True
                        break
        elif a.is_default:
            a_has_def = True
        if b.kind == K_DISJ:
            b_has_def = b.default_idx >= 0
            if not b_has_def:
                for alt1 in b.items:
                    if alt1.is_default:
                        b_has_def = True
                        break
        elif b.is_default:
            b_has_def = True
        if a_has_def and b_has_def:
            if a_surv and b_surv:
                if len(both_def_cues) == 1:
                    def_idx = both_def_idx[0]
                else:
                    def_idx = -1
            elif b_surv:
                def_idx = def_b
            elif a_surv:
                def_idx = def_a
            else:
                def_idx = -1
        elif def_a >= 0 and (a_has_def or b_has_def):
            def_idx = def_a
        elif def_b >= 0 and (a_has_def or b_has_def):
            def_idx = def_b
        else:
            def_idx = -1
        if len(results) > 0 and any_hard and not any_clean:
            # Every surviving arm carries a permanent bottom (conflict,
            # field-not-allowed): the disjunction is empty (Go).
            var all_perm = True
            for ri9 in range(len(results)):
                if not _contains_permanent_bottom(results[ri9].copy()):
                    all_perm = False
                    break
            if all_perm:
                var perm_errs = pair_errs.copy()
                for ri9 in range(len(results)):
                    var acc9 = List[String]()
                    _collect_permanent_errs(results[ri9].copy(), acc9)
                    for e9 in acc9:
                        if e9 not in perm_errs:
                            perm_errs.append(e9.copy())
                var joined9 = String("")
                for pi9 in range(len(perm_errs)):
                    if pi9 > 0:
                        joined9 += "; "
                    joined9 += perm_errs[pi9].copy()
                var emsg9 = String("")
                var w9 = 0
                for pe9 in perm_errs:
                    w9 += _err_weight(pe9.copy())
                if w9 > 1:
                    emsg9 = String(w9) + " errors in empty disjunction"
                else:
                    emsg9 = String("empty disjunction")
                return v_bottom(emsg9 + ": " + joined9.copy())
        if len(results) == 0:
            var use_errs = pair_errs.copy()
            if len(user_pair_errs) > 0:
                use_errs = user_pair_errs.copy()
            var nerr = len(use_errs)
            if nerr == 0:
                return v_bottom(
                    "conflicting values " + describe(a) + " and " + describe(b)
                )
            if nerr == 1 and len(user_pair_errs) > 0:
                return v_user_bottom(use_errs[0].copy())
            var emsg = String("")
            var werr = 0
            for pe8 in use_errs:
                werr += _err_weight(pe8.copy())
            if werr > 1:
                emsg = String(werr) + " errors in empty disjunction"
            elif werr == 1:
                emsg = "empty disjunction"
            var joined = String("")
            for pi2 in range(len(use_errs)):
                if pi2 > 0:
                    joined += "; "
                joined += use_errs[pi2]
            var outb = v_bottom(emsg + ": " + joined.copy())
            if len(user_pair_errs) > 0:
                outb.user_err = True
            # Go vertices retain arcs when a struct conjunct empties
            # against every disjunct (foo: foo: 25|44 / foo — the
            # struct shape survives with bottomed arcs for partial
            # evaluation and @test(eq) deref).
            var struct_side = v_struct()
            var has_struct_side = False
            if a.kind == K_STRUCT:
                struct_side = a.copy()
                has_struct_side = True
            elif b.kind == K_STRUCT:
                struct_side = b.copy()
                has_struct_side = True
            if has_struct_side and len(user_pair_errs) == 0:
                var arc_out = struct_side.copy()
                for nm_arc in arc_out.names:
                    arc_out.vals[nm_arc] = outb.copy()
                return arc_out.copy()
            return outb.copy()
        # Dedup identical results (repeated pattern application and
        # disjunct pairs like (1,1) otherwise duplicate members).
        var deduped = List[Value]()
        var old_to_new = List[Int]()
        for ri in range(len(results)):
            var found_at = -1
            var rc = _arm_key(results[ri].copy())
            for di in range(len(deduped)):
                if _arm_key(deduped[di].copy()) == rc:
                    found_at = di
                    break
            if found_at < 0:
                deduped.append(results[ri].copy())
                old_to_new.append(len(deduped) - 1)
            else:
                if results[ri].is_default:
                    deduped[found_at].is_default = True
                old_to_new.append(found_at)
        if def_idx < 0:
            for di_def in range(len(results)):
                if results[di_def].is_default:
                    def_idx = di_def
                    break
        if def_idx >= 0:
            if def_idx >= len(old_to_new):
                def_idx = -1
            else:
                def_idx = old_to_new[def_idx]
        results = deduped.copy()
        if (
            len(results) > 1
            and def_idx >= 0
            and def_idx < len(results)
            and (a_has_def or b_has_def)
        ):
            var one_disj = (a.kind == K_DISJ) != (b.kind == K_DISJ)
            if one_disj:
                var all_scalar = True
                for ri_sc in range(len(results)):
                    var rk = results[ri_sc].kind
                    if (
                        rk != K_INT
                        and rk != K_FLOAT
                        and rk != K_STRING
                        and rk != K_BYTES
                        and rk != K_BOOL
                        and rk != K_NULL
                    ):
                        all_scalar = False
                        break
                # Only collapse to the default arm when the scalar
                # side is a concrete value. Against a kind/bound/top
                # (e.g. disjunction & string from a pattern value),
                # every satisfying arm survives (Go distribution).
                if all_scalar:
                    var other_sc = b.copy() if a.kind == K_DISJ else a.copy()
                    if (
                        other_sc.kind == K_INT
                        or other_sc.kind == K_FLOAT
                        or other_sc.kind == K_STRING
                        or other_sc.kind == K_BYTES
                        or other_sc.kind == K_BOOL
                        or other_sc.kind == K_NULL
                    ):
                        return results[def_idx].copy()
        if len(results) == 1 and def_idx < 0:
            var single0 = results[0].copy()
            if (a.kind == K_DISJ or b.kind == K_DISJ) and single0.kind == K_STRUCT:
                single0.validators.append("__single_disjunct__")
            return single0.copy()
        if len(results) == 1:
            var single = results.copy()
            if (a.kind == K_DISJ or b.kind == K_DISJ) and single[0].kind == K_STRUCT:
                single[0].validators.append("__single_disjunct__")
            return single[0].copy()
        var rd2 = v_disj(results, def_idx)
        for tv in a.validators:
            rd2.validators.append(tv.copy())
        for tv2 in b.validators:
            rd2.validators.append(tv2.copy())
        return rd2.copy()
    if a.kind == K_BOUND or b.kind == K_BOUND:
        return _unify_bound(a.copy(), b.copy())
    if a.kind == K_KIND or b.kind == K_KIND:
        return _unify_kind(a, b)
    if a.kind == K_STRUCT and b.kind == K_STRUCT:
        return _unify_structs(a, b)
    if (
        (a.kind == K_STRING or a.kind == K_BYTES)
        and b.kind == K_STRUCT
        and len(b.names) == 0
        and len(b.pat_labels) == 0
    ):
        if len(b.embed_vals) == 1:
            var evb = b.embed_vals[0].copy()
            if evb.kind != K_STRUCT and evb.kind != K_LIST and evb.kind != K_DISJ:
                var eu = unify(a.copy(), evb.copy())
                if eu.kind != K_BOTTOM:
                    return eu.copy()
        if (
            len(b.src_exprs) == 0
            and len(b.embed_vals) == 0
            and len(b.embed_exprs) == 0
        ):
            return a.copy()
    if (
        (b.kind == K_STRING or b.kind == K_BYTES)
        and a.kind == K_STRUCT
        and len(a.names) == 0
        and len(a.pat_labels) == 0
    ):
        if len(a.embed_vals) == 1:
            var eva = a.embed_vals[0].copy()
            if eva.kind != K_STRUCT and eva.kind != K_LIST and eva.kind != K_DISJ:
                var eu2 = unify(b.copy(), eva.copy())
                if eu2.kind != K_BOTTOM:
                    return eu2.copy()
        if (
            len(a.src_exprs) == 0
            and len(a.embed_vals) == 0
            and len(a.embed_exprs) == 0
        ):
            return b.copy()
    if a.kind == K_LIST and b.kind == K_LIST:
        var min_len = len(a.items) if len(a.items) < len(b.items) else len(b.items)
        var max_len = len(a.items) if len(a.items) > len(b.items) else len(b.items)
        if len(a.items) != len(b.items):
            var shorter_open = (
                a.open_tail if len(a.items) < len(b.items) else b.open_tail
            )
            if not shorter_open:
                return v_bottom(
                    "incompatible list lengths ("
                    + String(len(a.items))
                    + " and "
                    + String(len(b.items))
                    + ")"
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
        # one side closed: result length is fixed by the closed side
        return result.copy()
    # Numeric cross-kind equality.
    var a_num = a.kind == K_INT or a.kind == K_FLOAT
    var b_num = b.kind == K_INT or b.kind == K_FLOAT
    if a_num and b_num:
        if a.kind == K_INT and b.kind == K_INT and (a.s.byte_length() > 0 or b.s.byte_length() > 0):
            if _bi_cmp(int_text(a.copy()), int_text(b.copy())) == 0:
                return a.copy()
            return v_bottom(
                "conflicting values " + describe(b) + " and " + describe(a)
            )
        var af = Float64(a.i) if a.kind == K_INT else a.f
        var bf = Float64(b.i) if b.kind == K_INT else b.f
        if af == bf:
            if a.kind == K_INT and b.kind == K_INT:
                return a.copy()
            return v_float(af)
        return v_bottom("conflicting values " + describe(b) + " and " + describe(a))
    if a.kind == b.kind:
        if a.kind == K_STRING or a.kind == K_BYTES:
            if a.s != b.s:
                return v_bottom(
                    "conflicting values " + describe(b) + " and " + describe(a)
                )
            return a.copy()
        if a.kind == K_BOOL:
            if a.b != b.b:
                return v_bottom(
                    "conflicting values " + describe(b) + " and " + describe(a)
                )
            return a.copy()
        if a.kind == K_NULL:
            return a.copy()
    # Struct with a scalar embed conjunct unified with a scalar: the
    # scalar becomes the embed conjunct (Go vertex with both conjuncts).
    if a.kind == K_STRUCT and len(a.embed_vals) >= 1 and b.kind != K_STRUCT and b.kind != K_LIST and b.kind != K_DISJ:
        var ea = a.embed_vals[0].copy()
        if ea.kind != K_STRUCT and ea.kind != K_LIST and ea.kind != K_DISJ:
            var ue = unify(ea.copy(), b.copy())
            if ue.kind != K_BOTTOM:
                var merged_s = a.copy()
                merged_s.embed_vals[0] = ue.copy()
                return merged_s.copy()
    if b.kind == K_STRUCT and len(b.embed_vals) >= 1 and a.kind != K_STRUCT and a.kind != K_LIST and a.kind != K_DISJ:
        var eb = b.embed_vals[0].copy()
        if eb.kind != K_STRUCT and eb.kind != K_LIST and eb.kind != K_DISJ:
            var ue2 = unify(a.copy(), eb.copy())
            if ue2.kind != K_BOTTOM:
                var merged_s2 = b.copy()
                merged_s2.embed_vals[0] = ue2.copy()
                return merged_s2.copy()
    if a.kind == K_STRUCT or b.kind == K_STRUCT:
        # Go renders the struct value compactly and first.
        var first = a.copy()
        var second = b.copy()
        if b.kind == K_STRUCT and a.kind != K_STRUCT:
            first = b.copy()
            second = a.copy()
        return v_bottom(
            "conflicting values "
            + _describe_compact(first.copy())
            + " and "
            + _describe_compact(second.copy())
            + " (mismatched types "
            + _type_name(first.copy())
            + " and "
            + _type_name(second.copy())
            + ")"
        )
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


def finalize_pending_err(err: String) -> String:
    # Boundary conversion: pending-field temporals that survive to the
    # final value are genuine undefined fields (Go error text).
    var pend = String("pending field: ")
    var stripped = String("")
    var err_s = err.copy()
    while err_s.byte_length() > 7 and String(err_s[byte=0:7]) == "field '":
        var colon_at2 = -1
        for ci2 in range(err_s.byte_length() - 1):
            if ci2 + 3 <= err_s.byte_length() and String(
                err_s[byte = ci2 : ci2 + 3]
            ) == "': ":
                colon_at2 = ci2 + 3
                break
        if colon_at2 < 0:
            break
        stripped += String(err_s[byte=0:colon_at2])
        err_s = String(err_s[byte=colon_at2:err_s.byte_length()])
    if (
        err_s.byte_length() > pend.byte_length()
        and String(err_s[byte=0:pend.byte_length()]) == pend
    ):
        var rest2 = String(err_s[byte=pend.byte_length():err_s.byte_length()])
        return stripped.copy() + "undefined field: " + rest2.copy()
    return err.copy()


def value_errors(v: Value, path: String, depth: Int = 0) raises -> List[String]:
    var out = List[String]()
    if depth > 100:
        out.append(path + ": structural cycle detected")
        return out.copy()
    if v.kind == K_BOTTOM:
        # Multi-error bottoms (merged guard errors) emit one line
        # per component, all at this path.
        if v.err.byte_length() == 0:
            out.append(path + ": ")
            return out.copy()
        var rest_e = v.err.copy()
        while rest_e.byte_length() > 0:
            var nl = rest_e.find("\n")
            if nl is None:
                out.append(path + ": " + finalize_pending_err(rest_e.copy()))
                rest_e = String("")
            else:
                var nli = nl.value()
                out.append(
                    path
                    + ": "
                    + finalize_pending_err(
                        String(rest_e[byte=0:nli]).copy()
                    )
                )
                rest_e = String(rest_e[byte = nli + 1 : rest_e.byte_length()])
        return out.copy()
    if v.kind == K_DISJ:
        for opt in v.items:
            if len(value_errors(opt.copy(), path, depth + 1)) == 0:
                return out.copy()
        out.append(path + ": no valid alternative in disjunction")
        return out.copy()
    if v.kind == K_STRUCT:
        for name in v.required:
            if not struct_has(v, name):
                out.append(path + "." + name + ": required field missing")
        for name in v.names:
            var child_path = path
            if name != "_":
                child_path = name if path == "" else path + "." + name
            var child_v = v.vals[name].copy()
            var req_miss = String("")
            for tg in child_v.validators:
                if tg.startswith("__reqmissing__:"):
                    req_miss = String(tg[byte=15:tg.byte_length()])
                    break
            if req_miss != "":
                out.append(child_path + ": required field missing: " + req_miss.copy())
                continue
            if child_v.kind == K_DISJ:
                for tag in child_v.validators:
                    if tag.byte_length() >= 11 and String(tag[byte=0:11]) == "__undsel__:":
                        var alts_text = String(tag[byte = 11 : tag.byte_length()])
                        var resolved = False
                        for sib in v.names:
                            if sib == name:
                                continue
                            var sv = v.vals[sib].copy()
                            if sv.kind == K_STRUCT:
                                var sc = _describe_compact(sv.copy())
                                var rest_alts = alts_text.copy()
                                while rest_alts.byte_length() > 0:
                                    var barpos = -1
                                    for ci3 in range(rest_alts.byte_length() - 2):
                                        if String(
                                            rest_alts[byte = ci3 : ci3 + 3]
                                        ) == " | ":
                                            barpos = ci3
                                            break
                                    var one_alt = ""
                                    if barpos < 0:
                                        one_alt = rest_alts.copy()
                                        rest_alts = String("")
                                    else:
                                        one_alt = String(
                                            rest_alts[byte=0:barpos]
                                        ).copy()
                                        rest_alts = String(
                                            rest_alts[
                                                byte = barpos + 3 : rest_alts.byte_length()
                                            ]
                                        ).copy()
                                    if one_alt == sc:
                                        resolved = True
                                        break
                            if resolved:
                                break
                        if not resolved:
                            out.append(
                                child_path
                                + ": unresolved disjunction "
                                + alts_text.copy()
                                + " (type struct)"
                            )
            var errs = value_errors(v.vals[name].copy(), child_path, depth + 1)
            for e in errs:
                out.append(e.copy())
        return out.copy()
    if v.kind == K_LIST:
        for i in range(len(v.items)):
            var errs = value_errors(v.items[i].copy(), path + "[" + String(i) + "]", depth + 1)
            for e in errs:
                out.append(e.copy())
        return out.copy()
    return out.copy()


def validate(v: Value) raises -> List[String]:
    var raw = value_errors(v.copy(), "")
    if len(raw) <= 1:
        return raw.copy()
    # Go formats a vertex's error list as the first error plus
    # " (and N more errors)"; group consecutive same-path entries.
    var out = List[String]()
    var i = 0
    while i < len(raw):
        var first = raw[i].copy()
        var sep = first.find(": ")
        if sep is None:
            out.append(first.copy())
            i += 1
            continue
        var pth = String(first[byte=0:sep.value()]).copy()
        var cnt = 1
        while i + cnt < len(raw):
            var nxt = raw[i + cnt].copy()
            var nsep = nxt.find(": ")
            if nsep is None:
                break
            if String(nxt[byte=0:nsep.value()]) != pth:
                break
            cnt += 1
        if cnt > 1:
            out.append(first.copy() + " (and " + String(cnt - 1) + " more errors)")
        else:
            out.append(first.copy())
        i += cnt
    return out.copy()


def is_concrete(v: Value) raises -> Bool:
    if v.kind == K_FUNC:
        return True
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


def _finalize_self_defaults(v_in: Value) raises -> Value:
    # Go validators run against the finalized self vertex: a
    # disjunction conjunct with a default resolves to the default
    # before matching (matchIf finalizeSelf; matchN a6: {a:<=2} does
    # not match {a: *3|int}). No-default disjunctions stay whole and
    # distribute during the pattern unify (a9/a11 pass in Go).
    var v = v_in.copy()
    if v.kind == K_DISJ:
        if v.default_idx >= 0 and v.default_idx < len(v.items):
            return _finalize_self_defaults(
                v.items[v.default_idx].copy()
            )
        return v.copy()
    if v.kind == K_STRUCT:
        var nms = v.names.copy()
        for nm in nms:
            struct_set(
                v, nm.copy(), _finalize_self_defaults(v.vals[nm].copy())
            )
        for ei in range(len(v.embed_vals)):
            v.embed_vals[ei] = _finalize_self_defaults(
                v.embed_vals[ei].copy()
            )
        return v.copy()
    if v.kind == K_LIST:
        for ii in range(len(v.items)):
            v.items[ii] = _finalize_self_defaults(v.items[ii].copy())
        return v.copy()
    return v.copy()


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
    var i = 0
    while i < s.byte_length():
        var b = Int(s.as_bytes()[i])
        if b == 34:
            out += '\\"'
            i += 1
        elif b == 92:
            out += "\\\\"
            i += 1
        elif b == 10:
            out += "\\n"
            i += 1
        elif b == 13:
            out += "\\r"
            i += 1
        elif b == 9:
            out += "\\t"
            i += 1
        elif b < 32:
            out += "\\u00" + _hex2(b)
            i += 1
        elif b < 128:
            out += String(s[byte = i : i + 1])
            i += 1
        else:
            var clen = 2
            if b >= 240:
                clen = 4
            elif b >= 224:
                clen = 3
            if i + clen > s.byte_length():
                clen = s.byte_length() - i
            out += String(s[byte = i : i + clen])
            i += clen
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
        return int_text(v.copy())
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
    for ev in v.embed_vals:
        parts.append("  " + to_cue(ev.copy()))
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


def _cue_label(name_in: String) -> String:
    var name = decode_regular_name(name_in.copy())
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


def to_cue(v_in: Value, depth: Int = 0) raises -> String:
    if depth > 100:
        return "_|_ (structural cycle detected)"
    var v = v_in.copy()
    if v.kind == K_DISJ:
        var parts = List[String]()
        for i in range(len(v.items)):
            var p = to_cue(v.items[i].copy(), depth + 1)
            if i == v.default_idx or (v.default_idx < 0 and v.items[i].copy().is_default):
                var marked = String("*") + p
                p = marked
            parts.append(p)
        return _join(parts, " | ")
    if v.kind == K_BOTTOM:
        return "_|_ (" + finalize_pending_err(v.err.copy()) + ")"
    if v.kind == K_NULL:
        return String("null")
    if v.kind == K_BOOL:
        return String("true") if v.b else String("false")
    if v.kind == K_INT:
        return int_text(v.copy())
    if v.kind == K_FLOAT:
        return _format_float(v.f)
    if v.kind == K_STRING:
        return _quote_cue(v.s)
    if v.kind == K_BYTES:
        return 'b"' + v.s + '"'
    if v.kind == K_FUNC:
        return v.s.copy()
    if v.kind == K_KIND:
        return describe(v.copy())
    if v.kind == K_TOP:
        return String("_")
    if v.kind == K_BOUND:
        return describe(v.copy())
    if v.kind == K_LIST:
        var parts = List[String]()
        for it in v.items:
            parts.append(to_cue(it.copy(), depth + 1))
        if v.open_tail:
            parts.append("..." + to_cue(tail_value(v.copy()), depth + 1))
        return "[" + _join(parts, ", ") + "]"
    var parts = List[String]()
    for ev in v.embed_vals:
        parts.append("  " + to_cue(ev.copy(), depth + 1))
    for name in v.names:
        var lbl = _cue_label(name)
        if _name_in(v.required, name):
            lbl += "!"
        elif _name_in(v.optional, name):
            lbl += "?"
        parts.append("  " + lbl + ": " + to_cue(v.vals[name].copy(), depth + 1))
    for pi in range(len(v.pat_labels)):
        parts.append(
            "  ["
            + to_cue(v.pat_labels[pi].copy(), depth + 1)
            + "]: "
            + to_cue(v.pat_vals[pi].copy(), depth + 1)
        )
    if len(parts) == 0:
        return String("{}")
    return "{\n" + _join(parts, "\n") + "\n}"
