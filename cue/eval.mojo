# Evaluator: AST -> Value. Errors are values (Bottom), mirroring CUE:
# evaluation does not throw; validation reports collected bottoms.
# Structs evaluate with a small fixpoint so fields may reference fields
# declared later in the same struct.

from .ast import Expr, Field, E_INT, E_FLOAT, E_STRING, E_BOOL, E_NULL
from .ast import E_IDENT, E_STRUCT, E_LIST, E_BINARY, E_UNARY, E_SELECT
from .ast import E_INDEX, E_CALL, E_DEFAULT, F_FIELD, F_EMBED, F_IF, F_FOR
from .ast import E_BYTES, E_BOUND, E_COMP, E_ELLIPSIS, E_ALIAS, E_INTERP
from .regex import Regex
from .ast import F_PATTERN
from .value import Value, K_NULL, K_BOOL, K_INT, K_FLOAT, K_STRING, K_BYTES
from .value import K_LIST, K_STRUCT, K_DISJ, K_BOTTOM, K_KIND, K_TOP, K_BOUND
from .value import v_null, v_bool, v_int, v_float, v_string, v_bytes, v_list
from .value import v_struct, v_bottom, v_kind, v_top, v_disj, unify, v_bound
from .value import struct_has, struct_get, struct_set, struct_add_optional
from .value import struct_add_required, describe, is_concrete, to_cue
from .value import struct_add_pattern, apply_patterns, set_tail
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
        if e.sval == "=~":
            if operand.kind != K_STRING and operand.kind != K_BYTES:
                return v_bottom(
                    "regex operand must be string, got " + describe(operand.copy())
                )
            return v_bound(e.sval, operand)
        if operand.kind != K_INT and operand.kind != K_FLOAT:
            return v_bottom(
                "bound operand must be numeric, got " + describe(operand.copy())
            )
        return v_bound(e.sval, operand)
    if e.kind == E_INTERP:
        var out_s = String("")
        for part in e.children:
            var pv = eval_expr(part.copy(), env.copy())
            if pv.kind == K_BOTTOM:
                return pv.copy()
            if pv.kind == K_STRING or pv.kind == K_BYTES:
                out_s += pv.s
            else:
                out_s += describe(pv.copy())
        if e.ival == 1:
            return v_bytes(out_s)
        return v_string(out_s)
    if e.kind == E_BOOL:
        return v_bool(e.bval)
    if e.kind == E_NULL:
        return v_null()
    if e.kind == E_IDENT:
        return lookup(e.sval, env)
    if e.kind == E_LIST:
        var items = List[Value]()
        var open_list = False
        var tail_val = v_top()
        for el in e.elems:
            if el.kind == E_ELLIPSIS:
                open_list = True
                tail_val = eval_expr(el.children[0].copy(), env.copy())
                break
            items.append(eval_expr(el.copy(), env.copy()))
        var lst = v_list(items)
        if open_list:
            lst.open_tail = True
            set_tail(lst, tail_val.copy())
        return lst.copy()
    if e.kind == E_COMP:
        return _eval_comp_all(e.fields.copy(), e.children[0].copy(), env.copy())
    if e.kind == E_ALIAS:
        return eval_expr(e.children[0].copy(), env.copy())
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
    if op == "&" or op == "|":
        var left = e.children[0].copy()
        var right = e.children[1].copy()
        if left.kind == E_ALIAS or right.kind == E_ALIAS:
            var alias = left.copy() if left.kind == E_ALIAS else right.copy()
            var other = right.copy() if left.kind == E_ALIAS else left.copy()
            var bound_val = eval_expr(alias.children[0].copy(), env.copy())
            var sc = Dict[String, Value]()
            sc[alias.sval] = bound_val.copy()
            var env2 = _env_with(env.copy(), sc.copy())
            var other_val = eval_expr(other.copy(), env2.copy())
            if op == "&":
                return unify(bound_val.copy(), other_val.copy())
            var merged = _merge_disj(bound_val.copy(), other_val.copy())
            return merged.copy()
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
    if (
        op == "=="
        or op == "!="
        or op == "<"
        or op == "<="
        or op == ">"
        or op == ">="
        or op == "=~"
        or op == "!~"
    ):
        return _eval_cmp(op, l, r)
    return v_bottom("unsupported binary operator " + op)


def _num_result(x: Float64, prefer_int: Bool) -> Value:
    if prefer_int and x == Float64(Int(x)):
        return v_int(Int(x))
    return v_float(x)


def _eval_cmp(op: String, l: Value, r: Value) raises -> Value:
    if op == "=~" or op == "!~":
        var lok = l.kind == K_STRING or l.kind == K_BYTES
        var rok = r.kind == K_STRING or r.kind == K_BYTES
        if lok and rok and l.kind == r.kind:
            var re = Regex(r.s.copy())
            if re.error.byte_length() > 0:
                return v_bottom("invalid regex: " + re.error.copy())
            var m = re.search(l.s.copy())
            return v_bool(m if op == "=~" else not m)
        return v_bottom("regex match on non-string operands")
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


def _close_deep(v: Value) raises -> Value:
    var out = v.copy()
    if out.kind == K_STRUCT:
        out.closed = True
        for nm in out.names:
            out.vals[nm] = _close_deep(out.vals[nm].copy())
    elif out.kind == K_LIST:
        for i in range(len(out.items)):
            out.items[i] = _close_deep(out.items[i].copy())
    return out.copy()


def _regex_search(pattern: String, text: String) -> Bool:
    var re = Regex(pattern.copy())
    if re.error.byte_length() > 0:
        return False
    return re.search(text.copy())


def _eval_call(e: Expr, env: Env) raises -> Value:
    var name = e.sval
    if name == "close":
        if len(e.args) != 1:
            return v_bottom("close expects 1 argument")
        var cv = eval_expr(e.args[0].copy(), env.copy())
        if cv.kind == K_BOTTOM:
            return cv.copy()
        return _close_deep(cv.copy())
    if name == "and":
        if len(e.args) != 1:
            return v_bottom("and expects 1 argument")
        var lv = eval_expr(e.args[0].copy(), env.copy())
        if lv.kind != K_LIST:
            return v_bottom("and expects a list")
        var acc = v_top()
        for item in lv.items:
            if item.kind == K_BOTTOM:
                return item.copy()
            acc = unify(acc.copy(), item.copy())
            if acc.kind == K_BOTTOM:
                return acc.copy()
        return acc.copy()
    if name == "or":
        if len(e.args) != 1:
            return v_bottom("or expects 1 argument")
        var lv2 = eval_expr(e.args[0].copy(), env.copy())
        if lv2.kind != K_LIST or len(lv2.items) == 0:
            return v_bottom("or expects a non-empty list")
        var acc2 = lv2.items[0].copy()
        for i in range(1, len(lv2.items)):
            acc2 = _merge_disj(acc2.copy(), lv2.items[i].copy())
        return acc2.copy()
    if name == "not":
        if len(e.args) != 1:
            return v_bottom("not expects 1 argument")
        var nv = eval_expr(e.args[0].copy(), env.copy())
        if nv.kind == K_BOOL:
            return v_bool(not nv.b)
        return v_bottom("not expects a bool, got " + describe(nv.copy()))
    if name == "div" or name == "mod" or name == "quo" or name == "rem":
        if len(e.args) != 2:
            return v_bottom(name + " expects 2 arguments")
        var a = eval_expr(e.args[0].copy(), env.copy())
        var b = eval_expr(e.args[1].copy(), env.copy())
        var anum = a.kind == K_INT or a.kind == K_FLOAT
        var bnum = b.kind == K_INT or b.kind == K_FLOAT
        if not anum or not bnum:
            return v_bottom(name + " on non-numeric operands")
        var af = _float_of(a.copy())
        var bf = _float_of(b.copy())
        if bf == 0.0:
            return v_bottom("division by zero")
        var both_int = a.kind == K_INT and b.kind == K_INT
        if name == "div":
            if both_int and a.i % b.i == 0:
                return v_int(a.i // b.i)
            return v_float(af / bf)
        if name == "quo":
            if both_int:
                return v_int(a.i // b.i)
            var q = af / bf
            var iq = Int(q) if q >= 0 else -Int(-q)
            return v_float(Float64(iq))
        # mod / rem: truncated remainder for now
        if both_int:
            return v_int(a.i % b.i)
        return v_bottom(name + " requires int operands")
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


def _comp_scopes(
    clause: Field, env: Env
) raises -> Tuple[Bool, List[Dict[String, Value]], Value]:
    var it = eval_expr(clause.cond.copy(), env.copy())
    var scopes = List[Dict[String, Value]]()
    if it.kind == K_BOTTOM:
        return (False, scopes.copy(), it.copy())
    if it.kind == K_LIST:
        for i in range(len(it.items)):
            var sc = Dict[String, Value]()
            if clause.name.byte_length() > 0:
                sc[clause.name] = v_int(i)
            sc[clause.var_name] = it.items[i].copy()
            scopes.append(sc.copy())
        return (True, scopes.copy(), v_top())
    if it.kind == K_STRUCT:
        for req in it.required:
            var present = False
            if struct_has(it, req):
                var child = it.vals[req].copy()
                present = (
                    child.kind != K_KIND
                    and child.kind != K_TOP
                    and child.kind != K_BOUND
                )
            if not present:
                return (
                    False,
                    scopes.copy(),
                    v_bottom("missing required field in for comprehension: " + req),
                )
        for name in it.names:
            if name == "_":
                continue
            var sc = Dict[String, Value]()
            if clause.name.byte_length() > 0:
                sc[clause.name] = v_string(name)
            sc[clause.var_name] = it.vals[name].copy()
            scopes.append(sc.copy())
        return (True, scopes.copy(), v_top())
    return (
        False,
        scopes.copy(),
        v_bottom("cannot range over " + describe(it.copy()) + " (want list or struct)"),
    )


def _guard_ok(clause: Field, env: Env) raises -> Bool:
    if clause.guard_expr.kind == E_NULL:
        return True
    var g = eval_expr(clause.guard_expr.copy(), env.copy())
    return g.kind == K_BOOL and g.b


def _eval_comp_all(clauses: List[Field], body: Expr, env: Env) raises -> Value:
    var out = List[Value]()
    var r = _eval_comp_rec(clauses.copy(), 0, body.copy(), env.copy(), out)
    if r.kind == K_BOTTOM:
        return r.copy()
    return v_list(out.copy())


def _eval_comp_rec(
    clauses: List[Field],
    idx: Int,
    body: Expr,
    env: Env,
    mut out: List[Value],
) raises -> Value:
    if idx >= len(clauses):
        out.append(eval_expr(body.copy(), env.copy()))
        return v_top()
    var clause = clauses[idx].copy()
    var r = _comp_scopes(clause.copy(), env.copy())
    if not r[0]:
        return r[2].copy()
    var scopes = r[1].copy()
    for sc in scopes:
        var env2 = _env_with(env.copy(), sc.copy())
        if not _guard_ok(clause.copy(), env2.copy()):
            continue
        var sub = _eval_comp_rec(clauses.copy(), idx + 1, body.copy(), env2.copy(), out)
        if sub.kind == K_BOTTOM:
            return sub.copy()
    return v_top()


def _copy_struct_fields(mut dest: Value, src: Value):
    if src.kind != K_STRUCT:
        return
    dest.kind = K_STRUCT
    dest.names = src.names.copy()
    dest.vals = src.vals.copy()
    dest.optional = src.optional.copy()
    dest.required = src.required.copy()
    dest.closed = src.closed
    dest.pat_labels = src.pat_labels.copy()
    dest.pat_vals = src.pat_vals.copy()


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
    if f.kind == F_PATTERN:
        var label = eval_expr(f.label_expr.copy(), env.copy())
        var pval = eval_expr(f.value.copy(), env.copy())
        if label.kind == K_BOTTOM:
            struct_set(st, "_", label.copy())
            return True
        struct_add_pattern(st, label.copy(), pval.copy())
        _ = apply_patterns(st)
        return True
    if f.kind == F_FIELD:
        var fname = f.name.copy()
        if f.label_expr.kind != E_NULL:
            var lv = eval_expr(f.label_expr.copy(), env.copy())
            if lv.kind == K_STRING:
                fname = lv.s.copy()
            elif lv.kind == K_BOTTOM:
                struct_set(st, "_", lv.copy())
                return True
            else:
                fname = describe(lv.copy())
        if f.optional:
            struct_add_optional(st, fname)
        if f.required:
            struct_add_required(st, fname)
        var val = eval_expr(f.value.copy(), env.copy())
        var changed = _set_field(st, fname.copy(), val.copy())
        if fname.byte_length() > 0 and String(fname[byte=0:1]) == "#":
            if struct_has(st, fname):
                var cur = struct_get(st, fname.copy())
                if cur.kind == K_STRUCT:
                    cur.closed = True
                    struct_set(st, fname.copy(), cur.copy())
        return changed
    if f.kind == F_EMBED:
        if f.value.kind == E_ELLIPSIS:
            return False  # open marker; structs are open by default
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
        var r = _comp_scopes(f.copy(), env.copy())
        if not r[0]:
            struct_set(st, "_", r[2].copy())
            return True
        var changed = False
        var body = f.value.fields.copy()
        var scopes = r[1].copy()
        for sc in scopes:
            var env2 = _env_with(env.copy(), sc.copy())
            if not _guard_ok(f.copy(), env2.copy()):
                continue
            for bf in body:
                if _apply_field(st, bf.copy(), env2.copy()):
                    changed = True
        return changed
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
    var result = st.copy()
    _ = apply_patterns(result)
    return result.copy()


def eval_source(src: String) raises -> Value:
    var ast = parse_source(src)
    return eval_expr(ast, Env())
