# Evaluator: AST -> Value. Errors are values (Bottom), mirroring CUE:
# evaluation does not throw; validation reports collected bottoms.
# Structs evaluate with a small fixpoint so fields may reference fields
# declared later in the same struct.

from .ast import Expr, Field, E_INT, E_FLOAT, E_STRING, E_BOOL, E_NULL
from .ast import E_IDENT, E_STRUCT, E_LIST, E_BINARY, E_UNARY, E_SELECT
from .ast import E_INDEX, E_CALL, E_DEFAULT, F_FIELD, F_EMBED, F_IF, F_FOR
from .ast import E_BYTES, E_BOUND
from .value import Value, K_NULL, K_BOOL, K_INT, K_FLOAT, K_STRING, K_BYTES
from .value import K_LIST, K_STRUCT, K_DISJ, K_BOTTOM, K_KIND, K_TOP, K_BOUND
from .value import v_null, v_bool, v_int, v_float, v_string, v_bytes, v_list
from .value import v_struct, v_bottom, v_kind, v_top, v_disj, unify, v_bound
from .value import struct_has, struct_get, struct_set, struct_add_optional
from .value import struct_add_required, describe, is_concrete, to_cue
from .parser import parse_source


comptime Env = List[Dict[String, Value]]


def _env_with(env: Env, scope: Dict[String, Value]) -> Env:
    var out = Env()
    for s in env:
        out.append(s.copy())
    out.append(scope.copy())
    return out.copy()


def lookup(name: String, env: Env) raises -> Value:
    if name == "_":
        return v_top()
    if name == "string":
        return v_kind("string")
    if name == "int":
        return v_kind("int")
    if name == "float":
        return v_kind("float")
    if name == "bool":
        return v_kind("bool")
    if name == "bytes":
        return v_kind("bytes")
    if name == "number":
        return v_kind("number")
    if _is_kind_name(name):
        return v_kind(name)
    var i = len(env) - 1
    while i >= 0:
        var scope = env[i].copy()
        if name in scope:
            return scope[name].copy()
        i -= 1
    return v_bottom("undefined identifier: " + name)


def _is_kind_name(name: String) -> Bool:
    var sized = List[String]()
    sized.append("int8")
    sized.append("int16")
    sized.append("int32")
    sized.append("int64")
    sized.append("uint8")
    sized.append("uint16")
    sized.append("uint32")
    sized.append("uint64")
    sized.append("float32")
    sized.append("float64")
    for k in sized:
        if name == k:
            return True
    return False


def eval_expr(e: Expr, env: Env) raises -> Value:
    if e.kind == E_INT:
        return v_int(e.ival)
    if e.kind == E_FLOAT:
        return v_float(e.fval)
    if e.kind == E_STRING:
        return v_string(e.sval)
    if e.kind == E_BYTES:
        return v_bytes(e.sval)
    if e.kind == E_BOUND:
        var operand = eval_expr(e.children[0].copy(), env.copy())
        if operand.kind == K_BOTTOM:
            return operand.copy()
        if operand.kind != K_INT and operand.kind != K_FLOAT:
            return v_bottom(
                "bound operand must be numeric, got " + describe(operand.copy())
            )
        return v_bound(e.sval, operand)
    if e.kind == E_BOOL:
        return v_bool(e.bval)
    if e.kind == E_NULL:
        return v_null()
    if e.kind == E_IDENT:
        return lookup(e.sval, env)
    if e.kind == E_LIST:
        var items = List[Value]()
        for el in e.elems:
            items.append(eval_expr(el.copy(), env.copy()))
        return v_list(items)
    if e.kind == E_STRUCT:
        return eval_struct(e.fields.copy(), env.copy())
    if e.kind == E_DEFAULT:
        var v = eval_expr(e.children[0].copy(), env.copy())
        v.is_default = True
        return v.copy()
    if e.kind == E_UNARY:
        return _eval_unary(e, env.copy())
    if e.kind == E_BINARY:
        return _eval_binary(e, env.copy())
    if e.kind == E_SELECT:
        var base = eval_expr(e.children[0].copy(), env.copy())
        return _select(base, e.sval)
    if e.kind == E_INDEX:
        var base = eval_expr(e.children[0].copy(), env.copy())
        var idx = eval_expr(e.children[1].copy(), env.copy())
        return _index(base, idx)
    if e.kind == E_CALL:
        return _eval_call(e, env.copy())
    return v_bottom("unsupported expression kind " + String(e.kind))


def _float_of(v: Value) -> Float64:
    if v.kind == K_INT:
        return Float64(v.i)
    return v.f


def _eval_unary(e: Expr, env: Env) raises -> Value:
    var op = e.sval
    var x = eval_expr(e.children[0].copy(), env.copy())
    if x.kind == K_BOTTOM:
        return x.copy()
    if op == "-":
        if x.kind == K_INT:
            return v_int(-x.i)
        if x.kind == K_FLOAT:
            return v_float(-x.f)
        return v_bottom("unary '-' on " + describe(x))
    if op == "+":
        if x.kind == K_INT or x.kind == K_FLOAT:
            return x.copy()
        return v_bottom("unary '+' on " + describe(x))
    if op == "!":
        if x.kind == K_BOOL:
            return v_bool(not x.b)
        return v_bottom("unary '!' on " + describe(x))
    return v_bottom("unsupported unary operator " + op)


def _disj_alternatives(v: Value) -> List[Value]:
    if v.kind == K_DISJ:
        return v.items.copy()
    var one = List[Value]()
    one.append(v.copy())
    return one.copy()


def _merge_disj(lhs: Value, rhs: Value) raises -> Value:
    var opts = List[Value]()
    for v in _disj_alternatives(lhs):
        opts.append(v.copy())
    for v in _disj_alternatives(rhs):
        opts.append(v.copy())
    var def_idx = -1
    for i in range(len(opts)):
        if opts[i].is_default:
            def_idx = i
            break
    if len(opts) == 0:
        return v_bottom("empty disjunction")
    if len(opts) == 1:
        return opts[0].copy()
    return v_disj(opts, def_idx)


def _eval_binary(e: Expr, env: Env) raises -> Value:
    var op = e.sval
    var l = eval_expr(e.children[0].copy(), env.copy())
    var r = eval_expr(e.children[1].copy(), env.copy())
    if op == "|":
        if l.kind == K_BOTTOM:
            return r.copy()
        if r.kind == K_BOTTOM:
            return l.copy()
        return _merge_disj(l, r)
    if op == "&":
        return unify(l, r)
    if l.kind == K_BOTTOM:
        return l.copy()
    if r.kind == K_BOTTOM:
        return r.copy()
    if op == "+" and l.kind == K_STRING and r.kind == K_STRING:
        return v_string(l.s + r.s)
    if op == "+" or op == "-" or op == "*" or op == "/" or op == "%":
        var ln = l.kind == K_INT or l.kind == K_FLOAT
        var rn = r.kind == K_INT or r.kind == K_FLOAT
        if not ln or not rn:
            return v_bottom(
                "arithmetic on non-numeric "
                + describe(l)
                + " "
                + op
                + " "
                + describe(r)
            )
        var lf = _float_of(l)
        var rf = _float_of(r)
        if op == "+":
            return _num_result(lf + rf, l.kind == K_INT and r.kind == K_INT)
        if op == "-":
            return _num_result(lf - rf, l.kind == K_INT and r.kind == K_INT)
        if op == "*":
            return _num_result(lf * rf, l.kind == K_INT and r.kind == K_INT)
        if op == "/":
            return _num_result(lf / rf, False)
        # %
        if r.kind == K_INT:
            if r.i == 0:
                return v_bottom("division by zero")
            return v_int(l.i % r.i)
        return v_bottom("modulo requires int operands")
    if op == "==" or op == "!=" or op == "<" or op == "<=" or op == ">" or op == ">=":
        return _eval_cmp(op, l, r)
    return v_bottom("unsupported binary operator " + op)


def _num_result(x: Float64, prefer_int: Bool) -> Value:
    if prefer_int and x == Float64(Int(x)):
        return v_int(Int(x))
    return v_float(x)


def _eval_cmp(op: String, l: Value, r: Value) -> Value:
    var ln = l.kind == K_INT or l.kind == K_FLOAT
    var rn = r.kind == K_INT or r.kind == K_FLOAT
    if ln and rn:
        var lf = _float_of(l)
        var rf = _float_of(r)
        var ok = False
        if op == "==":
            ok = lf == rf
        elif op == "!=":
            ok = lf != rf
        elif op == "<":
            ok = lf < rf
        elif op == "<=":
            ok = lf <= rf
        elif op == ">":
            ok = lf > rf
        elif op == ">=":
            ok = lf >= rf
        return v_bool(ok)
    if (l.kind == K_STRING and r.kind == K_STRING) or (
        l.kind == K_BYTES and r.kind == K_BYTES
    ):
        if op == "==":
            return v_bool(l.s == r.s)
        if op == "!=":
            return v_bool(l.s != r.s)
        return v_bottom("ordering comparison on strings")
    if l.kind == K_BOOL and r.kind == K_BOOL and (op == "==" or op == "!="):
        var ok = l.b == r.b if op == "==" else l.b != r.b
        return v_bool(ok)
    return v_bottom(
        "comparison " + op + " between " + describe(l) + " and " + describe(r)
    )


def _select(base: Value, name: String) raises -> Value:
    if base.kind == K_BOTTOM:
        return base.copy()
    if base.kind == K_STRUCT:
        if struct_has(base, name):
            return struct_get(base, name)
        return v_bottom("field '" + name + "' not found")
    return v_bottom("select from non-struct " + describe(base))


def _index(base: Value, idx: Value) raises -> Value:
    if base.kind == K_BOTTOM:
        return base.copy()
    if idx.kind == K_BOTTOM:
        return idx.copy()
    if base.kind != K_LIST:
        return v_bottom("index on non-list " + describe(base))
    if idx.kind != K_INT:
        return v_bottom("list index must be int, got " + describe(idx))
    if idx.i < 0 or idx.i >= len(base.items):
        return v_bottom("list index " + String(idx.i) + " out of range")
    return base.items[idx.i].copy()


def _eval_call(e: Expr, env: Env) raises -> Value:
    var name = e.sval
    if name == "len":
        if len(e.args) != 1:
            return v_bottom("len expects 1 argument")
        var v = eval_expr(e.args[0].copy(), env.copy())
        if v.kind == K_LIST:
            return v_int(len(v.items))
        if v.kind == K_STRING or v.kind == K_BYTES:
            return v_int(v.s.byte_length())
        if v.kind == K_STRUCT:
            var n = 0
            for nm in v.names:
                if nm != "_":
                    n += 1
            return v_int(n)
        return v_bottom("len of " + describe(v))
    return v_bottom("unsupported call " + name)


def _struct_scope(st: Value, lets: Dict[String, Value]) raises -> Dict[String, Value]:
    var scope = Dict[String, Value]()
    if st.kind == K_STRUCT:
        for name in st.names:
            scope[name] = st.vals[name].copy()
    for name in lets:
        scope[name] = lets[name].copy()
    return scope.copy()


def _copy_struct_fields(mut dest: Value, src: Value):
    if src.kind != K_STRUCT:
        return
    dest.kind = K_STRUCT
    dest.names = src.names.copy()
    dest.vals = src.vals.copy()
    dest.optional = src.optional.copy()
    dest.required = src.required.copy()
    dest.closed = src.closed


def _set_field(mut st: Value, name: String, val: Value) raises -> Bool:
    if struct_has(st, name):
        var u = unify(struct_get(st, name), val)
        if u.kind == K_BOTTOM:
            struct_set(st, name, u)
            return True
        var prev = to_cue(struct_get(st, name))
        struct_set(st, name, u)
        return to_cue(u) != prev
    struct_set(st, name, val.copy())
    return True


def _apply_field(mut st: Value, f: Field, env: Env) raises -> Bool:
    if f.kind == F_FIELD:
        if f.optional:
            struct_add_optional(st, f.name)
        if f.required:
            struct_add_required(st, f.name)
        var val = eval_expr(f.value.copy(), env.copy())
        return _set_field(st, f.name, val)
    if f.kind == F_EMBED:
        var val = eval_expr(f.value.copy(), env.copy())
        var u = unify(st.copy(), val)
        if u.kind == K_STRUCT:
            var before = to_cue(st)
            _copy_struct_fields(st, u)
            return to_cue(st) != before
        if u.kind == K_BOTTOM:
            _copy_struct_fields(st, v_struct())
            struct_set(st, "_", u)
            return True
        _copy_struct_fields(st, v_struct())
        struct_set(st, "_", v_bottom("embed non-struct " + describe(val)))
        return True
    if f.kind == F_IF:
        var c = eval_expr(f.cond.copy(), env.copy())
        if c.kind == K_BOOL:
            if not c.b:
                return False
            var body = f.value.fields.copy()
            var changed = False
            for bf in body:
                if _apply_field(st, bf.copy(), env.copy()):
                    changed = True
            return changed
        return False
    if f.kind == F_FOR:
        struct_set(st, "_", v_bottom("for comprehensions not implemented in v1"))
        return True
    return False


def eval_struct(fields: List[Field], env: Env) raises -> Value:
    # Fresh struct per iteration: a bottom produced by an early iteration
    # (e.g. a forward reference not yet in scope) must not stick via
    # unification with the value the next iteration computes.
    var st = v_struct()
    var lets = Dict[String, Value]()
    for _ in range(48):
        var scope = _struct_scope(st, lets)
        var local = _env_with(env, scope)
        var next_st = v_struct()
        var next_lets = Dict[String, Value]()
        for name in lets:
            next_lets[name] = lets[name].copy()
        for f in fields:
            if f.kind == F_FIELD and f.is_let:
                var nv = eval_expr(f.value.copy(), local.copy())
                next_lets[f.name] = nv.copy()
            else:
                _ = _apply_field(next_st, f.copy(), local.copy())
        var same_st = to_cue(next_st.copy()) == to_cue(st.copy())
        var same_lets = len(next_lets) == len(lets)
        if same_lets:
            for name in next_lets:
                if name not in lets or to_cue(next_lets[name]) != to_cue(lets[name]):
                    same_lets = False
                    break
        st = next_st.copy()
        lets = next_lets.copy()
        if same_st and same_lets:
            break
    return st.copy()


def eval_source(src: String) raises -> Value:
    var ast = parse_source(src)
    return eval_expr(ast, Env())
