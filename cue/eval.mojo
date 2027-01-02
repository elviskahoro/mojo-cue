# Evaluator: AST -> Value. Errors are values (Bottom), mirroring CUE:
# evaluation does not throw; validation reports collected bottoms.
# Structs evaluate with a small fixpoint so fields may reference fields
# declared later in the same struct.
#
# Env/Value passing rule (issue #8 audit): never use `ref` parameters or
# `var ref` element aliases in this file. `ref` aliases caller storage;
# forwarding a borrowed env (or a `.copy()` temporary) into a `ref`
# parameter segfaulted with `%_REMOVED_ARG` on deep eval stacks
# (perf commits 3e08d77/37d3f19; fixes in PR #5). Read-only helpers take
# plain borrowed params (`env: Env`, `v: Value`) — no copy, no aliasing
# requirement, safe to call on vars, temporaries, and list/dict elements
# alike. Copy only where ownership actually moves: `_env_with` takes an
# owned env + scope and appends by move, so callers pass one `.copy()`
# into it or move a local in. Mutating helpers keep `mut` params.

from .ast import Expr, Field, E_INT, E_FLOAT, E_STRING, E_BOOL, E_NULL
from .ast import E_IDENT, E_STRUCT, E_LIST, E_BINARY, E_UNARY, E_SELECT
from .ast import E_INDEX, E_CALL, E_DEFAULT, F_FIELD, F_EMBED, F_IF, F_FOR
from .ast import E_BYTES, E_BOUND, E_COMP, E_ELLIPSIS, E_ALIAS, E_INTERP, E_BOTTOMLIT
from .ast import expr_null
from .ast import (
    E_BINARY,
    E_SELECT,
    E_CALL,
    E_INT,
    E_FLOAT,
    E_STRING,
    E_UNARY,
    E_LIST,
    E_STRUCT,
    E_BOOL,
    E_NULL,
)
from .regex import Regex
from .stdlib import stdlib_package, eval_stdlib_func, _cue_cmp
from .value import K_FUNC
from .value import _scalar_of
from .value import _is_temporal_bottom, _hard_bottom_err, SrcExpr
from .value import _is_conflict_bottom
from .value import v_bigint, int_text, _bi_op, _bound_pairs
from .value import encode_regular_name, decode_regular_name
from .value import _join
from .value import _contains_bottom, _contains_permanent_bottom, _arm_key
from .value import _unify_structs
from .value import _name_in
from .value import _validator_detail
from .value import collapse_scalar_embed, collapse_hidden_scalar
from .value import _closed_allows
from .ast import F_PATTERN, F_IMPORT, F_PACKAGE
from .value import Value, K_NULL, K_BOOL, K_INT, K_FLOAT, K_STRING, K_BYTES
from .value import K_LIST, K_STRUCT, K_DISJ, K_BOTTOM, K_KIND, K_TOP, K_BOUND
from .value import v_null, v_bool, v_int, v_float, v_string, v_bytes, v_list
from .value import (
    v_struct,
    v_bottom,
    v_kind,
    v_top,
    v_disj,
    unify,
    v_bound,
    v_func,
    v_user_bottom,
)
from .value import struct_has, struct_get, struct_set, struct_add_optional
from .value import struct_add_required, describe, is_concrete, to_cue, kind_name
from .value import _describe_compact
from .value import (
    struct_add_pattern,
    apply_patterns,
    set_tail,
    tail_value,
    is_hidden_name,
    pattern_matches,
)
from .parser import parse_source


comptime Env = List[Dict[String, Value]]


def _collect_expr_idents(e: Expr, mut out: List[String]) raises:
    if e.kind == E_IDENT:
        out.append(e.sval.copy())
        return
    for ch in e.children:
        _collect_expr_idents(ch.copy(), out)
    if e.kind == E_LIST or e.kind == E_STRUCT or e.kind == E_COMP:
        for el in e.elems:
            _collect_expr_idents(el.copy(), out)
    if e.kind == E_STRUCT:
        for f in e.fields:
            if f.label_expr.kind != E_NULL:
                _collect_expr_idents(f.label_expr.copy(), out)
            _collect_expr_idents(f.value.copy(), out)


def _cycle_rf(env: Env) raises -> String:
    var v = lookup("__cue_rf__", env.copy())
    if v.kind == K_STRING:
        return v.s.copy()
    return String("")


def _cycle_rp(env: Env) raises -> String:
    var v = lookup("__cue_rp__", env.copy())
    if v.kind == K_STRING:
        return v.s.copy()
    return String("")


def _mutual_ref_paired(a: String, b: String, env: Env) raises -> Bool:
    if a.byte_length() == 0 or b.byte_length() == 0:
        return False
    var k1 = String("__cue_mut__" + a + "__" + b)
    var v1 = lookup(k1.copy(), env.copy())
    if v1.kind == K_BOOL and v1.b:
        return True
    var k2 = String("__cue_mut__" + b + "__" + a)
    var v2 = lookup(k2.copy(), env.copy())
    return v2.kind == K_BOOL and v2.b


def _tag_if_mutual_cycle(b: Value, operand: Expr, env: Env) raises -> Value:
    # Operand errors on a field that (transitively, via the mutual
    # sibling graph) the operand itself references are cycle errors
    # at this vertex: Go retains them instead of absorbing against
    # concrete conjuncts (cycle/issue3118 eg2/eg3).
    if operand.kind != E_IDENT:
        return b.copy()
    var rf = _cycle_rf(env.copy())
    if rf.byte_length() == 0 or rf == operand.sval:
        return b.copy()
    if _mutual_ref_paired(rf.copy(), operand.sval.copy(), env.copy()):
        var out = b.copy()
        out.validators.append("__mutual_cycle__")
        return out.copy()
    return b.copy()


def _env_cycle_frame(env: Env, rf: String, rp: String) raises -> Env:
    var layer = Dict[String, Value]()
    layer["__cue_rf__"] = v_string(rf.copy())
    layer["__cue_rp__"] = v_string(rp.copy())
    var env_o = env.copy()
    return _env_with(env_o, layer)


def _env_with_sibling_conjuncts(fields: List[Field], mut env: Env) raises -> Env:
    var layer = Dict[String, Value]()
    layer["__cue_rf__"] = v_string("")
    layer["__cue_rp__"] = v_string("")
    var names = List[String]()
    var counts = Dict[String, Int]()
    for f in fields:
        if (
            f.kind == F_FIELD
            and f.label_expr.kind == E_NULL
            and f.name.byte_length() > 0
            and not f.is_let
        ):
            if f.name not in names:
                names.append(f.name.copy())
            var n = 0
            if f.name in counts:
                n = counts[f.name]
            layer["__cue_sib__" + f.name + "__" + String(n)] = v_string(
                _expr_src_text(f.value.copy())
            )
            counts[f.name] = n + 1
    for nm in counts:
        layer["__cue_sib_n__" + nm.copy()] = v_int(counts[nm])
    var deps = Dict[String, List[String]]()
    for f in fields:
        if (
            f.kind != F_FIELD
            or f.label_expr.kind != E_NULL
            or f.name.byte_length() == 0
            or f.is_let
        ):
            continue
        var idents = List[String]()
        _collect_expr_idents(f.value.copy(), idents)
        var sibs = List[String]()
        for idn in idents:
            for sn in names:
                if idn == sn and idn not in sibs:
                    sibs.append(idn.copy())
        deps[f.name] = sibs.copy()
    for a in names:
        if a not in deps:
            continue
        for b in deps[a]:
            if b in deps and a in deps[b]:
                layer["__cue_mut__" + a + "__" + b] = v_bool(True)
                layer["__cue_mut__" + b + "__" + a] = v_bool(True)
    var out_sib = env^
    out_sib.append(layer^)
    layer = Dict[String, Value]()
    env = Env()
    return out_sib^


def _sibling_conjunct_count(name: String, env: Env) raises -> Int:
    var ck = String("__cue_sib_n__" + name)
    var v = lookup(ck.copy(), env.copy())
    if v.kind == K_INT:
        return v.i
    return 0


def _expr_refs_ident(e: Expr, name: String) raises -> Bool:
    var idents = List[String]()
    _collect_expr_idents(e.copy(), idents)
    for idn in idents:
        if idn == name:
            return True
    return False


def _delayed_conjunct_scalar(
    target: String, consumer: String, env: Env
) raises -> Value:
    # Go evalPartial: a dependent field may use a concrete conjunct of a
    # sibling in conflict if that conjunct does not mention the consumer
    # (cycle/021 delayed constraint failure).
    var n = _sibling_conjunct_count(target.copy(), env.copy())
    if n <= 0:
        return v_top()
    var env_plain = _env_cycle_frame(env.copy(), String(""), String(""))
    var i = 0
    while i < n:
        var sk = String("__cue_sib__" + target + "__" + String(i))
        var sv = lookup(sk.copy(), env.copy())
        if sv.kind == K_STRING:
            var ex = _parse_conjunct_src(sv.s.copy())
            if not _expr_refs_ident(ex.copy(), consumer.copy()):
                var nv = eval_expr(ex.copy(), env_plain.copy())
                if nv.kind != K_BOTTOM and is_concrete(nv.copy()):
                    return nv.copy()
        i += 1
    return v_top()


def _parse_conjunct_src(src: String) raises -> Expr:
    var wrapped = parse_source(String("v: ") + src.copy())
    if len(wrapped.fields) > 0:
        return wrapped.fields[0].value.copy()
    return parse_source(src.copy())


def _defsrc_in_stack(env: Env, name: String) raises -> Bool:
    var stack = lookup("__def_src_stack__", env.copy()).s.copy()
    var rest = stack.copy()
    while rest.byte_length() > 0:
        var comma_at = -1
        for ci in range(rest.byte_length()):
            if String(rest[byte=ci : ci + 1]) == ",":
                comma_at = ci
                break
        var part = ""
        if comma_at < 0:
            part = rest.copy()
            rest = String("")
        else:
            part = String(rest[byte=0:comma_at]).copy()
            rest = String(rest[byte = comma_at + 1 : rest.byte_length()]).copy()
        if part == name:
            return True
    return False


def _defsrc_push(env: Env, name: String) raises -> Env:
    var stack = lookup("__def_src_stack__", env.copy()).s.copy()
    var layer = Dict[String, Value]()
    layer["__def_src_stack__"] = v_string(stack + "," + name.copy())
    var env_o = env.copy()
    return _env_with(env_o, layer)


def _eval_sibling_conjuncts(name: String, env: Env) raises -> Value:
    var rf = _cycle_rf(env.copy())
    if rf == name:
        return v_bottom("structural cycle detected")
    if _defsrc_in_stack(env.copy(), name.copy()):
        return v_bottom("structural cycle detected")
    var env2 = _defsrc_push(_env_cycle_frame(env.copy(), name.copy(), rf.copy()), name.copy())
    var acc = v_top()
    var n = _sibling_conjunct_count(name.copy(), env.copy())
    var i = 0
    while i < n:
        var sk = String("__cue_sib__" + name + "__" + String(i))
        var sv = lookup(sk.copy(), env.copy())
        if sv.kind == K_STRING:
            var ex = _parse_conjunct_src(sv.s.copy())
            var nv = eval_expr(ex.copy(), env2.copy())
            acc = unify(acc.copy(), nv.copy())
        i += 1
    return acc.copy()


def _error_arg_resolved(e: Expr, env: Env) raises -> Bool:
    var v = eval_expr(e.copy(), env.copy())
    return v.kind == K_STRING or v.kind == K_BYTES


def _error_arg_has_dynamic(e: Expr) -> Bool:
    if e.kind == E_IDENT:
        return True
    if e.kind == E_INTERP:
        for part in e.children:
            if part.kind == E_IDENT:
                return True
    if e.kind == E_BINARY:
        for ch in e.children:
            if _error_arg_has_dynamic(ch.copy()):
                return True
    if e.kind == E_CALL:
        for a in e.args:
            if _error_arg_has_dynamic(a.copy()):
                return True
    if e.kind == E_UNARY and len(e.children) > 0:
        return _error_arg_has_dynamic(e.children[0].copy())
    return False


def _error_arg_needs_defer(e: Expr, env: Env) raises -> Bool:
    if not _error_arg_has_dynamic(e.copy()):
        return False
    return not _error_arg_resolved(e.copy(), env.copy())


def _interp_refs_self(e: Expr) -> Bool:
    if e.kind == E_INTERP:
        for part in e.children:
            if part.kind == E_IDENT and part.sval == "self":
                return True
    if e.kind == E_CALL:
        for a in e.args:
            if a.kind == E_INTERP and _interp_refs_self(a.copy()):
                return True
    return False


def _error_scalar_concrete(env: Env) raises -> Bool:
    var esc = _error_scalar_from_env(env)
    return (
        esc.kind == K_STRING
        or esc.kind == K_BYTES
        or esc.kind == K_INT
        or esc.kind == K_FLOAT
        or esc.kind == K_BOOL
        or esc.kind == K_NULL
    )


def _defer_error_call(e: Expr) -> Value:
    var d = v_func("error")
    d.src_exprs.append(SrcExpr(e.copy()))
    return d.copy()


def _error_message_text(e: Expr, env: Env) raises -> String:
    if e.kind == E_INTERP:
        return _render_interp_lenient(e.copy(), env.copy())
    if e.kind == E_STRING:
        return e.sval.copy()
    if e.kind == E_BINARY and e.sval == "+" and len(e.children) >= 2:
        return _error_message_text(
            e.children[0].copy(), env.copy()
        ) + _error_message_text(e.children[1].copy(), env.copy())
    var av0 = eval_expr(e.copy(), env.copy())
    if av0.kind == K_BOTTOM:
        return _expr_text(e.copy())
    if av0.kind == K_STRING or av0.kind == K_BYTES:
        return av0.s.copy()
    return describe(av0.copy())


def _materialize_error_call(e: Expr, env: Env) raises -> Value:
    if len(e.args) != 1:
        return v_bottom("error expects 1 argument")
    return v_user_bottom(_error_message_text(e.args[0].copy(), env.copy()).copy())


def _disj_has_deferred_error(d: Value) -> Bool:
    if d.kind == K_DISJ:
        for alt in d.items:
            if _disj_has_deferred_error(alt.copy()):
                return True
        return False
    return d.kind == K_FUNC and d.s == "error" and len(d.src_exprs) > 0


def _rebuild_disj_errors(d: Value, env: Env) raises -> Value:
    if d.kind == K_DISJ:
        var items = List[Value]()
        for alt in d.items:
            items.append(_rebuild_disj_errors(alt.copy(), env.copy()))
        return v_disj(items.copy(), d.default_idx)
    if d.kind == K_FUNC and d.s == "error" and len(d.src_exprs) > 0:
        return _materialize_error_call(d.src_exprs[0].expr(), env.copy())
    return d.copy()


def _field_error_env(
    st: Value,
    fname: String,
    val: Value,
    prev: Value,
    env: Env,
) raises -> Env:
    var inst = st.copy()
    struct_set(inst, fname.copy(), v_bottom(""))
    var sc = _struct_scope(inst.copy(), Dict[String, Value]())
    if prev.kind != K_BOTTOM:
        sc[fname.copy()] = prev.copy()
    sc["__cue_conjunct__"] = val.copy()
    var env_o = env.copy()
    return _env_with(env_o, sc)


def _reunify_deferred_fields(
    merged: Value, a: Value, b: Value, env: Env
) raises -> Value:
    if merged.kind != K_STRUCT or a.kind != K_STRUCT or b.kind != K_STRUCT:
        return merged.copy()
    var scratch = v_struct()
    for nm in a.names:
        struct_set(scratch, nm.copy(), a.vals[nm].copy())
    for nm in b.names:
        struct_set(scratch, nm.copy(), b.vals[nm].copy())
    var fixed = merged.copy()
    for name in a.names:
        if not _name_in(b.names, name.copy()):
            continue
        var need = _disj_has_deferred_error(
            a.vals[name].copy()
        ) or _disj_has_deferred_error(b.vals[name].copy())
        if not need:
            continue
        var u = _field_unify(
            scratch.copy(),
            name.copy(),
            a.vals[name].copy(),
            b.vals[name].copy(),
            env.copy(),
        )
        struct_set(fixed, name.copy(), u.copy())
    return fixed.copy()


def _expr_direct_field_ref(e0: Expr, name: String) -> Bool:
    var stack = List[Expr]()
    stack.append(e0.copy())
    while len(stack) > 0:
        var e = stack[len(stack) - 1].copy()
        _ = stack.pop()
        if e.kind == E_STRUCT:
            for f in e.fields:
                if f.value.kind == E_IDENT and f.value.sval == name:
                    return True
                stack.append(f.value.copy())
        else:
            for c in e.children:
                stack.append(c.copy())
            for c in e.args:
                stack.append(c.copy())
            for c in e.elems:
                stack.append(c.copy())
    return False


def _field_unify(
    st: Value, name: String, prev: Value, val: Value, env: Env
) raises -> Value:
    var p = prev.copy()
    var v = val.copy()
    if p.kind == K_DISJ and _disj_has_deferred_error(p.copy()):
        p = _rebuild_disj_errors(
            p.copy(),
            _field_error_env(
                st.copy(), name.copy(), val.copy(), prev.copy(), env.copy()
            ),
        )
    if v.kind == K_DISJ and _disj_has_deferred_error(v.copy()):
        v = _rebuild_disj_errors(
            v.copy(),
            _field_error_env(
                st.copy(), name.copy(), val.copy(), prev.copy(), env.copy()
            ),
        )
    var env_f = _field_error_env(
        st.copy(), name.copy(), val.copy(), prev.copy(), env.copy()
    )
    p = _materialize_value_deferred_errors(p.copy(), env_f.copy())
    v = _materialize_value_deferred_errors(v.copy(), env_f.copy())
    p = _scalar_field_conjunct(p.copy(), env_f.copy(), v.copy(), name.copy())
    v = _scalar_field_conjunct(v.copy(), env_f.copy(), p.copy(), name.copy())
    # A field-not-allowed bottom from a closed conjunct evaluated
    # standalone (e.g. #empty & {n: 3}) lost its struct shape; when the
    # other side is a disjunction, redistribute a fabricated struct
    # carrying the bottom field so arms eliminate per Go vertex
    # distribution (eval/issue3330 eliminated case).
    if p.kind == K_DISJ and v.kind == K_BOTTOM and ": field not allowed" in v.err:
        var fab = _fabricate_bottom_field_struct(v.err.copy())
        if fab.kind == K_STRUCT:
            return unify(p.copy(), fab.copy())
    if v.kind == K_DISJ and p.kind == K_BOTTOM and ": field not allowed" in p.err:
        var fab2 = _fabricate_bottom_field_struct(p.err.copy())
        if fab2.kind == K_STRUCT:
            return unify(fab2.copy(), v.copy())
    # Disjunction x disjunction with a self-referential arm
    # (edge embedScalar: D: {a:1}|int & {a:D}|int): re-evaluate the
    # self-referencing arm's source per pair with the field bound
    # to the other disjunction, so D resolves per Go's vertex
    # distribution instead of a stale snapshot.
    if p.kind == K_DISJ and v.kind == K_DISJ and p.default_idx < 0 and v.default_idx < 0:
        var self_ref = False
        for varm0 in v.items:
            for src0 in varm0.src_exprs:
                if _expr_direct_field_ref(src0.expr(), name):
                    self_ref = True
                    break
            if self_ref:
                break
        if self_ref:
            var surv2 = List[Value]()
            var changed2 = False
            var sc_self = Dict[String, Value]()
            sc_self[name.copy()] = p.copy()
            for parm in p.items:
                for varm in v.items:
                    var cur_v = varm.copy()
                    if len(varm.src_exprs) > 0:
                        var mentions = _expr_direct_field_ref(
                            varm.src_exprs[0].expr(), name
                        )
                        if mentions:
                            var hint2 = unify(parm.copy(), varm.copy())
                            var _ev2 = env_f.copy()
                            var _sc2 = sc_self.copy()
                            var env_self = _env_with(_ev2, _sc2)
                            var fre2 = _reeval_src_with_prev(
                                varm.src_exprs[0].expr(),
                                varm.copy(),
                                env_self.copy(),
                                hint2.copy(),
                                String(""),
                            )
                            if fre2.kind != K_BOTTOM:
                                if to_cue(fre2.copy()) != to_cue(varm.copy()):
                                    changed2 = True
                                cur_v = fre2.copy()
                    var u2 = unify(parm.copy(), cur_v.copy())
                    if u2.kind != K_BOTTOM:
                        surv2.append(u2.copy())
            # Only win over the plain cross product when the
            # re-specialization actually eliminates arms (pattern
            # application already eliminates correctly via cross;
            # embedScalar's cross collapses to a garbled struct).
            if changed2 and len(surv2) > 0:
                var fu0 = unify(p.copy(), v.copy())
                if fu0.kind == K_DISJ and len(fu0.items) < len(surv2):
                    changed2 = False
                elif fu0.kind == K_DISJ and to_cue(
                    v_disj(surv2.copy(), -1)
                ) == to_cue(fu0.copy()):
                    changed2 = False
            if changed2 and len(surv2) > 0:
                if len(surv2) == 1:
                    var fsingle2 = surv2[0].copy()
                    if fsingle2.kind == K_STRUCT and "__single_disjunct__" not in fsingle2.validators:
                        fsingle2.validators.append("__single_disjunct__")
                    return fsingle2.copy()
                return v_disj(surv2.copy(), -1)
    # Per-disjunct conjunct re-specialization (edge ok1): when a
    # struct conjunct meets a disjunction at a field, Go evaluates
    # the conjunct source inside each disjunct vertex; arms whose
    # re-specialized conjunct conflicts drop out.
    var fdisj = v_top()
    var fother = v_top()
    if p.kind == K_DISJ and v.kind == K_STRUCT:
        fdisj = p.copy()
        fother = v.copy()
    elif v.kind == K_DISJ and p.kind == K_STRUCT:
        fdisj = v.copy()
        fother = p.copy()
    if (
        fdisj.kind == K_DISJ
        and fdisj.default_idx < 0
        and fother.kind == K_STRUCT
        and len(fother.src_exprs) > 0
    ):
        var f_ok = True
        for farm in fdisj.items:
            if farm.is_default or farm.kind != K_STRUCT:
                f_ok = False
                break
        if f_ok:
            var fsurv = List[Value]()
            var fchanged = False
            for farm2 in fdisj.items:
                var fhint = unify(fother.copy(), farm2.copy())
                var fhint_use = farm2.copy()
                if fhint.kind == K_STRUCT:
                    fhint_use = fhint.copy()
                var fre = _reeval_src_with_prev(
                    fother.src_exprs[0].expr(),
                    fother.copy(),
                    env_f.copy(),
                    fhint_use.copy(),
                    String(""),
                )
                # Self-reference cycle (edge selfref): a field of
                # the re-evaluated conjunct is the enclosing
                # disjunction (possibly collapsed to a tagged single
                # struct) and this arm has no such field: drop arm.
                if fre.kind == K_STRUCT and farm2.kind == K_STRUCT:
                    var drop_arm2 = False
                    var env_self2 = lookup(name.copy(), env_f.copy())
                    for fnm2 in fre.names:
                        if fnm2 in farm2.vals:
                            continue
                        var fv2 = fre.vals[fnm2].copy()
                        if fv2.kind == K_DISJ and (
                            to_cue(fv2.copy()) == to_cue(p.copy())
                            or (
                                env_self2.kind == K_DISJ
                                and to_cue(fv2.copy())
                                == to_cue(env_self2.copy())
                            )
                        ):
                            drop_arm2 = True
                            break
                        if (
                            fv2.kind == K_STRUCT
                            and "__single_disjunct__" in fv2.validators
                        ):
                            var fcue3 = to_cue(fv2.copy())
                            if fcue3 == to_cue(p.copy()):
                                drop_arm2 = True
                                break
                            if p.kind == K_DISJ:
                                for arm_s3 in p.items:
                                    if to_cue(arm_s3.copy()) == fcue3:
                                        drop_arm2 = True
                                        break
                            if drop_arm2:
                                break
                    if drop_arm2:
                        continue
                var fu2 = unify(fre.copy(), farm2.copy())
                if fu2.kind == K_BOTTOM:
                    continue
                fsurv.append(fu2.copy())
                if to_cue(fu2.copy()) != to_cue(farm2.copy()):
                    fchanged = True
            if fchanged and len(fsurv) > 0:
                if len(fsurv) == 1:
                    var fsingle = fsurv[0].copy()
                    if fsingle.kind == K_STRUCT and "__single_disjunct__" not in fsingle.validators:
                        fsingle.validators.append("__single_disjunct__")
                    return fsingle.copy()
                return v_disj(fsurv.copy(), -1)
    var fu = unify(p.copy(), v.copy())
    # Stale guard arc: the previous iteration recorded a tagged
    # guard bottom under "_" while its guard read a sibling that
    # was not yet unified; the fresh evaluation of the same
    # conjuncts no longer produces it. Unifying prev with fresh
    # would keep the arc forever (issue4535 close(x) & {k: 1}).
    if p.kind == K_STRUCT and v.kind == K_STRUCT:
        fu = _drop_stale_guard_arc(fu.copy(), v.copy())
    return fu.copy()


def _fabricate_bottom_field_struct(err: String) -> Value:
    var marker = String(": field not allowed")
    var at = err.find(marker)
    if at is None:
        return v_top()
    var fname = String(err[byte=0:at.value()])
    if fname.byte_length() == 0 or fname.byte_length() > 64:
        return v_top()
    var st = v_struct()
    struct_set(st, fname.copy(), v_bottom(fname.copy() + ": field not allowed"))
    return st.copy()


def _compact_self_in_error(st: Value) raises -> String:
    var parts6 = List[String]()
    for nm in st.names:
        var fv = st.vals[nm].copy()
        if fv.kind == K_BOTTOM or fv.kind == K_DISJ:
            parts6.append(nm.copy() + ":_|_")
        elif fv.kind == K_STRUCT and struct_has(fv, "_"):
            parts6.append(nm.copy() + ":_|_")
        else:
            parts6.append(nm.copy() + ":" + _compact(fv.copy()))
    for onm in st.optional:
        if onm not in st.vals:
            parts6.append(onm.copy() + "?: _")
    var joined7 = String("")
    for pi5 in range(len(parts6)):
        if pi5 > 0:
            joined7 += ","
        joined7 += parts6[pi5]
    return "{" + joined7.copy() + "}"


def _compact(v: Value) raises -> String:
    if v.kind == K_STRUCT:
        var parts6 = List[String]()
        for nm in v.names:
            parts6.append(nm.copy() + ":" + _compact(v.vals[nm].copy()))
        for onm in v.optional:
            if onm not in v.vals:
                parts6.append(onm.copy() + "?: _")
        var joined7 = String("")
        for pi5 in range(len(parts6)):
            if pi5 > 0:
                joined7 += ","
            joined7 += parts6[pi5]
        return "{" + joined7.copy() + "}"
    if v.kind == K_LIST:
        var parts7 = List[String]()
        for it in v.items:
            parts7.append(_compact(it.copy()))
        var joined8 = String("")
        for pi6 in range(len(parts7)):
            if pi6 > 0:
                joined8 += ","
            joined8 += parts7[pi6]
        return "[" + joined8.copy() + "]"
    if v.kind == K_BOTTOM:
        var cp = String("conflicting values ")
        var cpos = v.err.find(cp)
        if cpos is not None:
            var rest = String(
                v.err[byte = cpos.value() + cp.byte_length() : v.err.byte_length()]
            )
            var apos = rest.find(" and ")
            if apos is not None:
                var ai = apos.value()
                var tail = String(rest[byte = ai + 5 : rest.byte_length()])
                if tail.find("(mismatched types") is not None:
                    return String(rest[byte=0:ai]) + " & " + tail.copy()
                # Same-kind scalar conflicts report reversed ("b and a");
                # Go renders the conjuncts in source order ("a & b").
                return tail.copy() + " & " + String(rest[byte=0:ai])
        return "_|_"
    if v.kind == K_DISJ:
        for it2 in v.items:
            if it2.kind == K_BOTTOM:
                return "_|_"
        return describe(v.copy())
    return describe(v.copy())


def _struct_has_patterns(v: Value) -> Bool:
    return v.kind == K_STRUCT and len(v.pat_labels) > 0


def _fields_have_pattern(fields: List[Field]) -> Bool:
    for f in fields:
        if f.kind == F_PATTERN:
            return True
        if f.kind == F_FIELD and f.value.kind == E_STRUCT:
            if _fields_have_pattern(f.value.fields):
                return True
        if f.kind == F_EMBED and f.value.kind == E_STRUCT:
            if _fields_have_pattern(f.value.fields):
                return True
    return False


def _prev_seed_scope(prev_val: Value, field_name: String) raises -> Dict[String, Value]:
    var psc = Dict[String, Value]()
    psc["__cue_prev__"] = prev_val.copy()
    psc["__cue_prev_field__"] = v_string(field_name.copy())
    return psc.copy()


def _close_arg_keeps_seeds(e0: Expr) -> Bool:
    # Go re-specialization eligibility (issue4535): literal or
    # reference arguments (optionally under __closeAll, the
    # explicitopen rewrite form) stay live; nested close calls
    # and computed expressions were finalized as own vertices.
    if e0.kind == E_IDENT or e0.kind == E_STRUCT:
        return True
    if e0.kind == E_CALL and e0.sval == "__closeAll" and len(e0.args) >= 1:
        var a0 = e0.args[0].copy()
        if a0.kind == E_IDENT or a0.kind == E_STRUCT:
            return True
        if a0.kind == E_CALL and a0.sval == "close" and len(a0.args) >= 1:
            return a0.args[0].kind == E_IDENT or a0.args[0].kind == E_STRUCT
    return False


def _reeval_eligible_form(e0: Expr) -> Bool:
    if e0.kind == E_IDENT or e0.kind == E_STRUCT:
        return True
    if e0.kind == E_CALL and len(e0.args) >= 1:
        if e0.sval == "close":
            return _close_arg_keeps_seeds(e0.args[0].copy())
        if e0.sval == "__closeAll":
            var a0 = e0.args[0].copy()
            if a0.kind == E_IDENT or a0.kind == E_STRUCT:
                return True
            if a0.kind == E_CALL and a0.sval == "close" and len(a0.args) >= 1:
                return a0.args[0].kind == E_IDENT or a0.args[0].kind == E_STRUCT
    return False


def _expr_has_if_for(e0: Expr) -> Bool:
    var stack = List[Expr]()
    stack.append(e0.copy())
    while len(stack) > 0:
        var e = stack[len(stack) - 1].copy()
        _ = stack.pop()
        if e.kind == E_STRUCT:
            for f in e.fields:
                if f.kind == F_IF or f.kind == F_FOR:
                    return True
                stack.append(f.value.copy())
                stack.append(f.cond.copy())
                stack.append(f.guard_expr.copy())
                stack.append(f.label_expr.copy())
        else:
            for c in e.children:
                stack.append(c.copy())
            for c in e.args:
                stack.append(c.copy())
            for c in e.elems:
                stack.append(c.copy())
    return False


def _incomplete_bound_bottom(e0: Expr, env: Env) raises -> Value:
    # First E_BOUND subexpression whose operand is non-concrete
    # (e.g. `>n` with n: int), evaluated: its temporal bottom.
    # Unify absorbs that bottom into partner conjuncts (`int &
    # >n` reads as plain int), but Go validates matchN/matchIf
    # patterns as written: an incomplete bound pattern cannot
    # match (Validate(..., Final) is incomplete).
    var stack = List[Expr]()
    stack.append(e0.copy())
    while len(stack) > 0:
        var e = stack[len(stack) - 1].copy()
        _ = stack.pop()
        if e.kind == E_BOUND:
            var bv = eval_expr(e.copy(), env.copy())
            if bv.kind == K_BOTTOM:
                return bv.copy()
            continue
        for f in e.fields:
            stack.append(f.value.copy())
            stack.append(f.label_expr.copy())
            stack.append(f.cond.copy())
            stack.append(f.guard_expr.copy())
        for c in e.children:
            stack.append(c.copy())
        for c in e.args:
            stack.append(c.copy())
        for c in e.elems:
            stack.append(c.copy())
    return v_top()


def _reeval_src_with_prev(
    src_e: Expr, hit_ref: Value, env: Env, hint: Value, ident: String
) raises -> Value:
    var inner = src_e.copy()
    var wrappers = List[String]()
    while inner.kind == E_CALL and (
        inner.sval == "close" or inner.sval == "__closeAll"
    ):
        wrappers.append(inner.sval.copy())
        if len(inner.args) == 0:
            break
        inner = inner.args[0].copy()
    # Snapshot shortcut: a plain struct source with no guards,
    # aliases, or self reads, whose idents all resolve inside the
    # hint (or to the defining ident), re-evaluates seeded with
    # hint to the snapshot itself; the caller unifies any partner
    # conjuncts. Sources reading embedder-scope siblings beyond
    # the hint must still re-evaluate (cycle/issue4203). Skipping
    # avoids a full re-evaluation cascade per embed application.
    if inner.kind == E_STRUCT and not _expr_has_alias(src_e.copy()):
        var ids_r = List[String]()
        _collect_all_idents(inner.copy(), ids_r)
        var readable_r = True
        for idr0 in ids_r:
            if idr0 == ident:
                continue
            if idr0 == "self":
                readable_r = False
                break
            if hint.kind == K_STRUCT and idr0 in hint.names:
                continue
            readable_r = False
            break
        if readable_r and not _expr_has_if_for(inner.copy()):
            return hit_ref.copy()
    var _pss = _prev_seed_scope(hint.copy(), ident.copy())
    var _evo = env.copy()
    var env_ref = _env_with(_evo, _pss)
    if hint.kind == K_STRUCT:
        var _sc0 = _struct_scope(hint.copy(), Dict[String, Value]())
        var _er2 = env_ref.copy()
        env_ref = _env_with(_er2, _sc0)
    var l_ref = eval_expr(inner.copy(), env_ref.copy())
    if inner.kind == E_IDENT and l_ref.kind == K_STRUCT and len(l_ref.src_exprs) > 0:
        # close(x) & {...}: the ident snapshot carries x's guards
        # evaluated against x standalone; re-evaluate x's own source
        # seeded with the unified partner (Go: close keeps the
        # referenced vertex's conjuncts live).
        var depth = _env_int(env_ref, "__cue_reval_depth__", 0)
        if depth <= 8:
            var dsc = Dict[String, Value]()
            dsc["__cue_reval_depth__"] = v_int(depth + 1)
            var _er3 = env_ref.copy()
            var _dsc2 = dsc.copy()
            var re2 = eval_expr(
                l_ref.src_exprs[0].expr(),
                _env_with(_er3, _dsc2),
            )
            if re2.kind == K_STRUCT:
                l_ref = re2.copy()
    for wi in range(len(wrappers) - 1, -1, -1):
        if wrappers[wi] == "__closeAll":
            l_ref = _close_deep(l_ref.copy(), True)
        elif wrappers[wi] == "close":
            l_ref = _close_top(l_ref.copy())
    # The snapshot's closedness signature must survive re-evaluation
    # even when a close() wrapper ran: close() alone closes one
    # level, but a deep-closed definition (issue4589 #C: close(open)
    # in a definition) denies nested fields through every reference.
    if hit_ref.deep_closed and l_ref.kind == K_STRUCT:
        l_ref = _close_deep(l_ref.copy(), True)
    elif (
        len(wrappers) == 0
        and hit_ref.closed
        and l_ref.kind == K_STRUCT
        and not l_ref.closed
    ):
        l_ref = _close_top(l_ref.copy())
    return l_ref.copy()


def _ident_hit_stale(v: Value) raises -> Bool:
    if _temporal_bottom_count(v.copy()) > 0:
        return True
    if v.kind == K_STRUCT and struct_has(v.copy(), "_"):
        return struct_get(v.copy(), "_").kind == K_BOTTOM
    return False


def _temporal_bottom_count(v: Value) raises -> Int:
    var n = 0
    if v.kind == K_BOTTOM:
        return 1 if _is_temporal_bottom(v.copy()) else 0
    if v.kind == K_STRUCT:
        for nm in v.names:
            n += _temporal_bottom_count(v.vals[nm].copy())
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            n += _temporal_bottom_count(it.copy())
    return n


def _bottom_field_count(v: Value) raises -> Int:
    var n = 0
    if v.kind == K_BOTTOM:
        return 1
    if v.kind == K_STRUCT:
        for nm in v.names:
            n += _bottom_field_count(v.vals[nm].copy())
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            n += _bottom_field_count(it.copy())
    return n


def _prefer_concrete(plain: Value, reval: Value) raises -> Value:
    # Prev-seeded re-evaluation must not clobber a concrete field that
    # plain unification already produced (e.g. RHS #test.out literal
    # overriding an LHS field computed from a now-stale scalar).
    var p = plain.copy()
    var r = reval.copy()
    if r.kind == K_BOTTOM and p.kind != K_BOTTOM:
        return p.copy()
    if (
        p.kind == K_BOTTOM
        and r.kind != K_BOTTOM
        and not _is_temporal_bottom(p.copy())
        and "field not allowed" in p.err
    ):
        # Permanent closedness bottom from plain unification wins
        # over a re-evaluation that lost the closedness signature
        # (issue4589 #C: close(open) re-evaluated as the open
        # literal admits z; the snapshot correctly denies it).
        return p.copy()
    if r.kind == K_KIND and p.kind == K_DISJ:
        return p.copy()
    if p.kind == K_STRUCT and r.kind == K_STRUCT:
        var out = r.copy()
        for nm in p.names:
            if nm in out.vals:
                var merged = _prefer_concrete(p.vals[nm].copy(), out.vals[nm].copy())
                struct_set(out, nm, merged.copy())
                if nm in p.present_fields and nm not in out.present_fields:
                    out.present_fields.append(nm.copy())
            elif (
                nm == "_"
                and p.vals[nm].kind == K_BOTTOM
                and "field not allowed" not in p.vals[nm].err
            ):
                # Re-evaluation deliberately dropped this error arc
                # (existsN/countN/guard bottom from the standalone
                # snapshot); resurrecting it makes the fresh result
                # fail with the snapshot's stale count (exists
                # specExamples baz). Closedness bottoms are permanent
                # and always survive.
                continue
            else:
                struct_set(out, nm.copy(), p.vals[nm].copy())
        return out.copy()
    return r.copy()


def _self_from_env(env: Env) raises -> Value:
    var i = len(env) - 1
    while i >= 0:
        var scope = env[i].copy()
        if "self" in scope:
            return scope["self"].copy()
        i -= 1
    return v_top().copy()


def _prev_from_env(env: Env) raises -> Value:
    var i = len(env) - 1
    while i >= 0:
        var scope = env[i].copy()
        if "__cue_prev__" in scope:
            return scope["__cue_prev__"].copy()
        i -= 1
    return v_top().copy()


def _conjunct_partner(env: Env) raises -> Value:
    var i = len(env) - 1
    while i >= 0:
        if "__cue_conjunct__" in env[i]:
            return env[i]["__cue_conjunct__"].copy()
        i -= 1
    return v_top().copy()


def _def_rhs_field_check(idn: String, hit: Value, rhs: Value) raises -> Value:
    if hit.kind != K_STRUCT or rhs.kind != K_STRUCT:
        return v_top().copy()
    var check_def = idn.byte_length() > 0 and String(idn[byte=0:1]) == "#"
    if not check_def and not hit.closed and not hit.deep_closed:
        return v_top().copy()
    for ri in range(len(rhs.names)):
        var rn = rhs.names[ri].copy()
        if rn == "_":
            continue
        if struct_has(hit.copy(), rn.copy()):
            continue
        var allowed = False
        if check_def:
            # Go allowedInClosed: hidden labels are always admissible.
            if rn.byte_length() > 0 and String(rn[byte=0:1]) == "_":
                continue
            if rn in hit.closed_names:
                allowed = True
            elif _closed_allows(hit.copy(), rn.copy()):
                allowed = True
            if not allowed:
                return v_bottom(rn.copy() + ": field not allowed")
        elif not _closed_allows(hit.copy(), rn.copy()):
            return v_bottom(rn.copy() + ": field not allowed")
    return v_top().copy()


def _conjunct_patch(env: Env) raises -> Bool:
    var i = len(env) - 1
    while i >= 0:
        if "__cue_conjunct_patch__" in env[i]:
            var fv = env[i]["__cue_conjunct_patch__"].copy()
            return fv.kind == K_BOOL and fv.b
        i -= 1
    return False


def _merge_conjunct_fields(
    mut st: Value, env: Env, patch_here: Bool = True
) raises:
    var p = _conjunct_partner(env)
    if st.kind != K_STRUCT or p.kind != K_STRUCT:
        return
    for ni in range(len(st.names)):
        var nm = st.names[ni].copy()
        var pv = v_top()
        var has_pv = False
        if struct_has(p, nm.copy()):
            pv = struct_get(p, nm.copy())
            has_pv = True
        var u = unify(st.vals[nm].copy(), pv.copy())
        if u.kind != K_BOTTOM:
            struct_set(st, nm.copy(), u.copy())
            # An optional placeholder unified with a concrete
            # partner value is present (existsN/exists presence):
            # partner {a: 1} makes a? present in the merged vertex.
            if (
                has_pv
                and pv.kind != K_KIND
                and pv.kind != K_TOP
                and pv.kind != K_BOUND
                and nm in st.optional
                and nm not in st.present_fields
            ):
                st.present_fields.append(nm.copy())
    if not patch_here:
        return
    for pj in range(len(p.names)):
        var pn = p.names[pj].copy()
        if pn == "_" or struct_has(st, pn.copy()):
            continue
        var pv2 = p.vals[pn].copy()
        if pv2.kind == K_KIND or pv2.kind == K_TOP or pv2.kind == K_BOUND:
            continue
        if st.closed and not _closed_allows(st.copy(), pn.copy()):
            continue
        struct_set(st, pn.copy(), pv2.copy())
        if pn not in st.present_fields:
            st.present_fields.append(pn.copy())


def _error_scalar_from_env(env: Env) raises -> Value:
    var i = len(env) - 1
    while i >= 0:
        if "__cue_error_scalar__" in env[i]:
            return env[i]["__cue_error_scalar__"].copy()
        i -= 1
    return v_top().copy()


def _is_error_scalar(v: Value) -> Bool:
    return (
        v.kind == K_STRING
        or v.kind == K_BYTES
        or v.kind == K_INT
        or v.kind == K_FLOAT
        or v.kind == K_BOOL
        or v.kind == K_NULL
    )


def _is_validator_brace(hit: Value) -> Bool:
    if hit.kind != K_STRUCT or len(hit.names) > 0:
        return False
    if len(hit.src_exprs) > 0:
        return True
    if len(hit.embed_exprs) > 0:
        return True
    return len(hit.embed_vals) == 1


def _scalar_wrap_inner(v: Value) raises -> Value:
    # Validator brace → inner conjunct (Go validateScalar / checks).
    if v.kind != K_STRUCT or len(v.names) > 0:
        return v.copy()
    if len(v.embed_vals) == 1:
        return v.embed_vals[0].copy()
    return v.copy()


def _eval_validator_conjunct(hit: Value, scalar: Value, env: Env) raises -> Value:
    var esc = Dict[String, Value]()
    esc["__cue_error_scalar__"] = scalar.copy()
    esc["__cue_conjunct__"] = scalar.copy()
    var _evo = env.copy()
    var env_s = _env_with(_evo, esc)
    var out = v_top()
    if len(hit.src_exprs) > 0:
        out = eval_expr(hit.src_exprs[0].expr(), env_s.copy()).copy()
    elif len(hit.embed_exprs) > 0:
        out = _scalar_of_env(hit.copy(), env_s.copy()).copy()
    else:
        out = hit.copy()
    if out.kind == K_STRUCT:
        var flat = _scalar_of_env(out.copy(), env_s.copy())
        if flat.kind != K_STRUCT:
            return flat.copy()
        out = collapse_scalar_embed(out.copy())
    return _scalar_wrap_inner(out.copy())


def _render_interp_lenient(e: Expr, env: Env) raises -> String:
    var out_s2 = String("")
    for part in e.children:
        if part.kind == E_IDENT and part.sval == "self":
            var esc_top = _error_scalar_from_env(env)
            if esc_top.kind == K_STRING or esc_top.kind == K_BYTES:
                out_s2 += esc_top.s.copy()
                continue
            if esc_top.kind == K_INT:
                out_s2 += String(esc_top.i)
                continue
            var sv = _self_from_env(env.copy())
            if sv.kind == K_STRUCT and len(sv.names) > 0:
                out_s2 += _compact_self_in_error(sv.copy())
                continue
            var cp = _conjunct_partner(env)
            if cp.kind == K_STRING or cp.kind == K_BYTES:
                out_s2 += cp.s.copy()
                continue
            if cp.kind == K_INT:
                out_s2 += String(cp.i)
                continue
            if sv.kind == K_STRUCT:
                if len(sv.embed_vals) == 1:
                    var esc_ev = sv.embed_vals[0].copy()
                    if esc_ev.kind == K_STRING or esc_ev.kind == K_BYTES:
                        out_s2 += esc_ev.s.copy()
                        continue
                    if esc_ev.kind == K_INT:
                        out_s2 += String(esc_ev.i)
                        continue
                if (
                    len(sv.names) == 0
                    and len(sv.optional) == 0
                    and len(sv.required) == 0
                ):
                    var esc = _error_scalar_from_env(env)
                    if esc.kind == K_STRING or esc.kind == K_BYTES:
                        out_s2 += esc.s.copy()
                        continue
                    if esc.kind == K_INT:
                        out_s2 += String(esc.i)
                        continue
                    var pv = _prev_from_env(env.copy())
                    if pv.kind == K_STRING or pv.kind == K_BYTES:
                        out_s2 += pv.s.copy()
                        continue
                    if pv.kind == K_INT:
                        out_s2 += String(pv.i)
                        continue
                out_s2 += _compact_self_in_error(sv.copy())
            elif sv.kind == K_BOTTOM:
                out_s2 += "_|_"
            else:
                out_s2 += describe(sv.copy())
            continue
        var pv2 = eval_expr(part.copy(), env.copy())
        if pv2.kind == K_BOTTOM:
            out_s2 += _expr_text(part.copy())
        elif pv2.kind == K_STRING or pv2.kind == K_BYTES:
            out_s2 += pv2.s
        elif pv2.kind == K_STRUCT:
            out_s2 += _compact(pv2.copy())
        elif pv2.kind == K_KIND:
            out_s2 += pv2.s.copy()
        else:
            out_s2 += describe(pv2.copy())
    return out_s2.copy()


def _expr_text(e: Expr) -> String:
    if e.kind == E_IDENT:
        return e.sval.copy()
    if e.kind == E_SELECT and len(e.children) > 0:
        return _expr_text(e.children[0].copy()) + "." + e.sval.copy()
    if e.kind == E_BINARY and len(e.children) >= 2:
        return (
            "("
            + _expr_text(e.children[0].copy())
            + " "
            + e.sval.copy()
            + " "
            + _expr_text(e.children[1].copy())
            + ")"
        )
    if e.kind == E_UNARY and len(e.children) > 0:
        return e.sval.copy() + _expr_text(e.children[0].copy())
    if e.kind == E_INT:
        return String(e.ival)
    if e.kind == E_FLOAT:
        return e.sval.copy()
    if e.kind == E_STRING:
        return '"' + e.sval.copy() + '"'
    if e.kind == E_BOOL:
        return "true" if e.bval else "false"
    if e.kind == E_NULL:
        return "null"
    if e.kind == E_CALL:
        var parts5 = List[String]()
        for a in e.args:
            parts5.append(_expr_text(a.copy()))
        var joined3 = String("")
        for pi3 in range(len(parts5)):
            if pi3 > 0:
                joined3 += ", "
            joined3 += parts5[pi3]
        var cname = e.sval.copy()
        if cname.byte_length() == 0 and len(e.children) > 0:
            cname = _expr_text(e.children[0].copy())
        return cname + "(" + joined3.copy() + ")"
    if e.kind == E_LIST:
        var items2 = List[String]()
        for el in e.elems:
            items2.append(_expr_text(el.copy()))
        var joined4 = String("")
        for pi4 in range(len(items2)):
            if pi4 > 0:
                joined4 += ", "
            joined4 += items2[pi4]
        return "[" + joined4.copy() + "]"
    if e.kind == E_STRUCT:
        return "{...}"
    return "_|_"


def _env_with(mut env: Env, mut scope: Dict[String, Value]) -> Env:
    # Owned params (bind copy for vars, move for temporaries);
    # append the scope by move instead of copying env and scope again.
    var out = env^
    out.append(scope^)
    env = Env()
    scope = Dict[String, Value]()
    return out^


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
    if name == "error":
        return v_func("error")
    var i = len(env) - 1
    var kind_hit = v_top().copy()
    var saw_top = False
    while i >= 0:
        if name in env[i]:
            var hitv = env[i][name].copy()
            if hitv.kind != K_KIND and hitv.kind != K_TOP and hitv.kind != K_BOUND:
                return hitv.copy()
            if hitv.kind == K_TOP:
                saw_top = True
            if kind_hit.kind == K_TOP and hitv.kind != K_TOP:
                kind_hit = hitv.copy()
        i -= 1
    if kind_hit.kind != K_TOP:
        return kind_hit.copy()
    if saw_top:
        return v_top().copy()
    if _is_callable_builtin(name):
        return v_func(name.copy())
    return v_bottom("undefined identifier: " + name)


def _validator_call_bool(fname: String, arg: Value) raises -> Value:
    # Go: net.IPv4(x) etc. in if conditions (BuiltinValidator as predicate).
    if arg.kind == K_TOP:
        return v_top()
    if arg.kind == K_DISJ:
        var dd = _validator_detail(fname.copy(), arg.copy())
        if dd.byte_length() == 0:
            return v_bool(True)
        return v_top()
    if arg.kind == K_BOTTOM:
        if _is_temporal_bottom(arg.copy()):
            return v_top()
        return arg.copy()
    var detail = _validator_detail(fname.copy(), arg.copy())
    if detail.byte_length() == 0:
        return v_bool(True)
    return v_bool(False)


def _is_callable_builtin(name: String) -> Bool:
    var builtins = List[String]()
    builtins.append("len")
    builtins.append("close")
    builtins.append("__closeAll")
    builtins.append("and")
    builtins.append("or")
    builtins.append("not")
    builtins.append("div")
    builtins.append("mod")
    builtins.append("quo")
    builtins.append("rem")
    builtins.append("isConcrete")
    builtins.append("isValid")
    builtins.append("error")
    builtins.append("exists")
    builtins.append("existsN")
    builtins.append("countN")
    builtins.append("matchN")
    builtins.append("matchIf")
    for b in builtins:
        if name == b:
            return True
    return False


def _is_kind_name(name: String) -> Bool:
    var sized = List[String]()
    sized.append("int8")
    sized.append("int16")
    sized.append("int32")
    sized.append("int64")
    sized.append("int128")
    sized.append("uint")
    sized.append("uint8")
    sized.append("uint16")
    sized.append("uint32")
    sized.append("uint64")
    sized.append("uint128")
    sized.append("float32")
    sized.append("float64")
    sized.append("rune")
    for k in sized:
        if name == k:
            return True
    return False


def eval_expr(e: Expr, env: Env) raises -> Value:
    var depth0 = _env_int(env, "__eval_depth__", 0)
    if depth0 >= 512:
        return v_bottom("structural cycle detected")
    # One move-append for depth (perf commit regressed by copying every
    # env layer here and using ref env, which segfaults on deep stacks).
    var depth_layer = Dict[String, Value]()
    depth_layer["__eval_depth__"] = v_int(depth0 + 1)
    var env_o = env.copy()
    var env_e = _env_with(env_o, depth_layer)
    if e.kind == E_INT:
        if e.sval.byte_length() > 0:
            return v_bigint(e.sval.copy())
        return v_int(e.ival)
    if e.kind == E_FLOAT:
        return v_float(e.fval)
    if e.kind == E_STRING:
        return v_string(e.sval)
    if e.kind == E_BYTES:
        return v_bytes(e.sval)
    if e.kind == E_BOUND:
        var operand = eval_expr(e.children[0].copy(), env_e.copy())
        if operand.kind == K_BOTTOM:
            return operand.copy()
        operand = _cmp_operand(operand.copy())
        if e.sval == "=~":
            if operand.kind != K_STRING and operand.kind != K_BYTES:
                return v_bottom(
                    "regex operand must be string, got " + describe(operand.copy())
                )
            return v_bound(e.sval, operand)
        if operand.kind == K_KIND or operand.kind == K_TOP:
            return _tag_if_mutual_cycle(
                v_bottom(
                    "non-concrete value "
                    + _expr_text(e.children[0].copy())
                    + " for bound "
                    + e.sval.copy()
                ),
                e.children[0].copy(),
                env_e.copy(),
            )
        if (
            operand.kind != K_INT
            and operand.kind != K_FLOAT
            and operand.kind != K_STRING
            and operand.kind != K_BYTES
        ):
            return v_bottom(
                "bound operand must be numeric, got " + describe(operand.copy())
            )
        return v_bound(e.sval, operand)
    if e.kind == E_INTERP:
        var out_s = String("")
        for part in e.children:
            var pv = _scalar_of(eval_expr(part.copy(), env_e.copy()))
            if (
                pv.kind == K_STRUCT
                and len(pv.embed_exprs) > 0
                and len(pv.embed_vals) == 0
            ):
                var sc9 = _struct_scope(pv.copy(), Dict[String, Value]())
                var pv9 = eval_expr(
                    pv.embed_exprs[0].expr(), _env_with(env_e, sc9)
                )
                if pv9.kind != K_STRUCT:
                    pv = pv9.copy()
            if pv.kind == K_BOTTOM:
                var tpref = String("undefined identifier: ")
                var cpref = String("cycle with field: ")
                if (
                    pv.err.byte_length() >= tpref.byte_length()
                    and String(pv.err[byte = 0 : tpref.byte_length()]) == tpref
                ):
                    return pv.copy()
                if (
                    pv.err.byte_length() >= cpref.byte_length()
                    and String(pv.err[byte = 0 : cpref.byte_length()]) == cpref
                ):
                    # Cyclic interpolation operands surface as
                    # invalid interpolation in Go (issue4244).
                    if pv.err.byte_length() >= 24 and String(
                        pv.err[byte=0:24]
                    ) == "invalid interpolation: ":
                        return pv.copy()
                    return v_bottom("invalid interpolation: " + pv.err.copy())
                return v_bottom("invalid interpolation: " + pv.err.copy())
            if (
                pv.kind == K_DISJ
                and pv.default_idx >= 0
                and pv.default_idx < len(pv.items)
            ):
                pv = pv.items[pv.default_idx].copy()
            if pv.kind == K_STRING or pv.kind == K_BYTES:
                out_s += pv.s
            elif pv.kind == K_INT or pv.kind == K_FLOAT or pv.kind == K_BOOL:
                out_s += describe(pv.copy())
            elif pv.kind == K_TOP or pv.kind == K_BOUND or pv.kind == K_KIND:
                return v_bottom(
                    "invalid interpolation: non-concrete value " + describe(pv.copy())
                )
            else:
                return v_bottom(
                    "invalid interpolation: cannot use "
                    + _compact(pv.copy())
                    + " (type "
                    + kind_name(pv.kind)
                    + ") as type (bool|string|bytes|number)"
                )
        if e.ival == 1:
            return v_bytes(out_s)
        return v_string(out_s)
    if e.kind == E_BOOL:
        return v_bool(e.bval)
    if e.kind == E_NULL:
        return v_null()
    if e.kind == E_BOTTOMLIT:
        return v_bottom("explicit error (_|_ literal) in source")
    if e.kind == E_IDENT:
        var rf0 = _cycle_rf(env_e.copy())
        var hit = lookup(e.sval, env_e)
        if (
            rf0.byte_length() > 0
            and e.sval != rf0
            and _sibling_conjunct_count(e.sval.copy(), env_e.copy()) > 0
            and _mutual_ref_paired(rf0.copy(), e.sval.copy(), env_e.copy())
        ):
            if e.sval == _cycle_rp(env_e.copy()):
                return v_bottom("cycle with field: " + e.sval.copy())
            var alt0 = _delayed_conjunct_scalar(
                e.sval.copy(), rf0.copy(), env_e.copy()
            )
            if alt0.kind != K_TOP:
                return alt0.copy()
            var reeval_depth = _env_int(env_e, "__eval_depth__", 0)
            if (hit.kind == K_TOP or _is_temporal_bottom(hit.copy())) and reeval_depth < 64:
                return _def_close_if(
                    e.sval.copy(), _eval_sibling_conjuncts(e.sval.copy(), env_e.copy())
                )
        if hit.kind == K_STRUCT and len(hit.src_exprs) > 0:
            var has_prev = False
            var prev_field = String("")
            for sci0 in range(len(env_e) - 1, -1, -1):
                var sc0 = env_e[sci0].copy()
                if "__cue_prev__" in sc0:
                    has_prev = True
                    if "__cue_prev_field__" in sc0:
                        prev_field = sc0["__cue_prev_field__"].s.copy()
                    break
            if (
                has_prev
                and (
                    prev_field == e.sval
                    or (
                        prev_field.byte_length() > 0
                        and e.sval.byte_length() > 0
                        and String(e.sval[byte=0:1]) == "#"
                    )
                )
                # Seeded re-evaluation exists to resolve temporal /
                # guard-arc bottoms against the prev conjunct; a
                # snapshot with none evaluates identically (and
                # re-evaluating it cascades through nested refs).
                and _ident_hit_stale(hit.copy())
            ):
                var stack_defsrc = lookup(
                    "__def_src_stack__", env_e.copy()
                ).s.copy()
                var in_stack = False
                var rest_stack = stack_defsrc.copy()
                while rest_stack.byte_length() > 0:
                    var comma_at = -1
                    for ci_defsrc in range(rest_stack.byte_length()):
                        if String(rest_stack[byte=ci_defsrc : ci_defsrc + 1]) == ",":
                            comma_at = ci_defsrc
                            break
                    var part_defsrc = ""
                    if comma_at < 0:
                        part_defsrc = rest_stack.copy()
                        rest_stack = String("")
                    else:
                        part_defsrc = String(
                            rest_stack[byte=0:comma_at]
                        ).copy()
                        rest_stack = String(
                            rest_stack[byte = comma_at + 1 : rest_stack.byte_length()]
                        ).copy()
                    if part_defsrc == e.sval:
                        in_stack = True
                        break
                if in_stack:
                    return _def_close_if(e.sval.copy(), hit.copy())
                var dsc_defsrc = Dict[String, Value]()
                dsc_defsrc["__def_src_stack__"] = v_string(
                    stack_defsrc + "," + e.sval.copy()
                )
                var _evo = env_e.copy()
                var env_ds = _env_with(_evo, dsc_defsrc)
                return _def_close_if(
                    e.sval.copy(),
                    eval_expr(
                        hit.src_exprs[0].expr(),
                        env_ds.copy(),
                    ),
                )
        return _def_close_if(
            e.sval.copy(), _resolve_ident_lookup(hit.copy(), e.sval.copy(), env_e.copy())
        )
    if e.kind == E_LIST:
        var items = List[Value]()
        var open_list = False
        var tail_val = v_top()
        for el in e.elems:
            if el.kind == E_ELLIPSIS:
                if el.children[0].kind != E_BOTTOMLIT:
                    open_list = True
                    tail_val = eval_expr(el.children[0].copy(), env_e.copy())
                break
            if el.kind == E_COMP:
                var cv2 = _eval_comp_all(
                    el.fields.copy(), el.children[0].copy(), env_e.copy()
                )
                if cv2.kind == K_BOTTOM:
                    return cv2.copy()
                for ci2 in cv2.items:
                    items.append(ci2.copy())
                continue
            items.append(eval_expr(el.copy(), env_e.copy()))
        var lst = v_list(items)
        if open_list:
            lst.open_tail = True
            set_tail(lst, tail_val.copy())
        return lst.copy()
    if e.kind == E_COMP:
        return _eval_comp_all(e.fields.copy(), e.children[0].copy(), env_e.copy())
    if e.kind == E_ALIAS:
        return eval_expr(e.children[0].copy(), env_e.copy())
    if e.kind == E_STRUCT:
        var own_srcid = _expr_identity(e.copy())
        var srcid_stack = _srcid_stack(env_e)
        for sid in srcid_stack:
            if sid.s == own_srcid:
                return v_bottom("structural cycle detected")
        srcid_stack.append(v_string(own_srcid.copy()))
        var srcid_sc = Dict[String, Value]()
        srcid_sc["__cue_srcid__"] = v_string(own_srcid.copy())
        srcid_sc["__cue_srcid_stack__"] = v_list(srcid_stack.copy())
        var _evo = env_e.copy()
        var _ev_src = _env_with(_evo, srcid_sc)
        var sv9 = _collapse_error_struct(
            eval_struct(e.fields.copy(), _ev_src)
        )
        if sv9.kind == K_STRUCT:
            # The literal is this vertex's own source: embed unifies
            # may have seeded src_exprs[0] with an embedded literal,
            # whose re-evaluation loses this block's own conjuncts
            # (ellipsis open tail, eval/embed). Prepend only in that
            # case: attaching src everywhere makes every Value.copy
            # deep-copy literal trees (the dominant perf tax).
            var have_own = False
            var foreign_src = False
            if len(sv9.src_exprs) > 0:
                have_own = (
                    _expr_identity(sv9.src_exprs[0].expr()) == own_srcid
                )
                foreign_src = not have_own
            if foreign_src:
                var own_src = List[SrcExpr]()
                own_src.append(SrcExpr(e.copy()))
                if len(sv9.src_exprs) > 0:
                    own_src.append(sv9.src_exprs[0].copy())
                sv9.src_exprs = own_src.copy()
            elif not have_own and _expr_needs_src(e.copy()):
                sv9.src_exprs.append(SrcExpr(e.copy()))
        return sv9.copy()
    if e.kind == E_DEFAULT:
        var v = eval_expr(e.children[0].copy(), env_e.copy())
        v.is_default = True
        return v.copy()
    if e.kind == E_UNARY:
        return _eval_unary(e, env_e.copy())
    if e.kind == E_BINARY:
        return _eval_binary(e, env_e.copy())
    if e.kind == E_SELECT:
        var base = eval_expr(e.children[0].copy(), env_e.copy())
        if base.kind == K_TOP:
            return v_bottom(
                _expr_text(e.copy()) + " undefined as top is incomplete (type _)"
            )
        # No default-arm pre-pick: _select distributes over the
        # disjuncts and tags the result unresolved; finalization
        # resolves it only when the source disjunction resolves
        # (edge err3: select from outside an unresolved disjunction
        # is an incomplete error, not the default arm).
        var root_e = e.children[0].copy()
        while (root_e.kind == E_SELECT or root_e.kind == E_INDEX) and len(
            root_e.children
        ) > 0:
            root_e = root_e.children[0].copy()
        if (
            base.kind == K_STRUCT
            and root_e.kind != E_STRUCT
            and len(base.pat_labels) == 0
            and not struct_has(base.copy(), e.sval.copy())
            and e.sval not in base.optional
            and e.sval not in base.required
            and not (
                struct_has(base.copy(), "_")
                and struct_get(base.copy(), "_").kind == K_BOTTOM
            )
            and _select_base_in_struct_scope(root_e.copy(), env_e.copy())
        ):
            # Scope-snapshot struct from an earlier fixpoint iteration
            # may not have the field yet (it appears in a later pass).
            # Defer as temporal pending-field; _resolve_undefined
            # rewrites leftovers to undefined-field at eval tail.
            return v_bottom("pending field: " + e.sval.copy())
        return _select(base, e.sval, root_e.kind == E_STRUCT)
    if e.kind == E_INDEX:
        var base = eval_expr(e.children[0].copy(), env_e.copy())
        var idx = _scalar_of(eval_expr(e.children[1].copy(), env_e.copy()))
        if idx.kind == K_TOP:
            return v_bottom(
                "invalid index "
                + _expr_text(e.children[1].copy())
                + " (invalid type _)"
            )
        if base.kind == K_TOP:
            return v_bottom(
                _expr_text(e.children[0].copy())
                + "["
                + describe(idx.copy())
                + "] undefined as top is incomplete (type _)"
            )
        var ires = _index(base, idx.copy())
        if (
            ires.kind == K_BOTTOM
            and idx.kind == K_INT
            and idx.i < 0
            and e.children[1].kind == E_IDENT
        ):
            return v_bottom(
                "index "
                + e.children[1].sval.copy()
                + " out of range ["
                + String(idx.i)
                + "]"
            )
        return ires.copy()
    if e.kind == E_CALL:
        return _eval_call(e, env_e.copy())
    return v_bottom("unsupported expression kind " + String(e.kind))


def _strip_unres_local(v: Value) -> Value:
    var out = v.copy()
    var kept_t = List[String]()
    for tg_t in out.validators:
        if tg_t != "__unres_local__":
            kept_t.append(tg_t.copy())
    out.validators = kept_t.copy()
    return out.copy()


def _cycle_wrap(v: Value, env: Env, resolver: String = String("")) -> Value:
    if v.kind != K_BOTTOM:
        return v.copy()
    # Imported through a reference/operand: no longer local to the
    # vertex that produced it (cycle/051 xc2 vs xc3).
    var vv = _strip_unres_local(v.copy())
    var cprefix = "cycle with field: "
    if (
        vv.err.byte_length() >= cprefix.byte_length()
        and String(vv.err[byte = 0 : cprefix.byte_length()]) == cprefix
        and resolver.byte_length() > 0
    ):
        return v_bottom("cycle with field: " + resolver.copy())
    var prefix = "undefined identifier: "
    if (
        vv.err.byte_length() <= prefix.byte_length()
        or String(vv.err[byte = 0 : prefix.byte_length()]) != prefix
    ):
        return vv.copy()
    var nm = String(vv.err[byte = prefix.byte_length() : vv.err.byte_length()])
    for scope in env:
        if nm in scope:
            var field_nm = resolver.copy() if resolver.byte_length() > 0 else nm.copy()
            return v_bottom("cycle with field: " + field_nm)
    return vv.copy()


def _def_close_if(name: String, v: Value) raises -> Value:
    # A definition reference yields the recursively closed vertex
    # (Go adt: CloseInfo.FromDef closes deep), however it was resolved.
    if (
        name.byte_length() > 0
        and String(name[byte=0:1]) == "#"
        and (v.kind == K_STRUCT or v.kind == K_LIST or v.kind == K_DISJ)
    ):
        return _close_deep(v.copy()).copy()
    return v.copy()


def _resolve_ident_lookup(hit: Value, resolver: String, env: Env) -> Value:
    if hit.kind != K_BOTTOM:
        return hit.copy()
    return _cycle_wrap(hit.copy(), env.copy(), resolver.copy())


def _float_of(v: Value) -> Float64:
    if v.kind == K_INT:
        return Float64(v.i)
    return v.f


def _dec_parse(text0: String) -> Tuple[String, Int]:
    # Parse a decimal (optional exponent) into signed digit string and
    # scale >= 0 (value = digits * 10^-scale). ("", 0) on failure.
    var text = text0.copy()
    var neg = False
    var i = 0
    if i < text.byte_length() and String(text[byte=i : i + 1]) == "-":
        neg = True
        i += 1
    elif i < text.byte_length() and String(text[byte=i : i + 1]) == "+":
        i += 1
    var digits = String("")
    var scale = 0
    var seen_dot = False
    var seen_digit = False
    while i < text.byte_length():
        var ch = String(text[byte=i : i + 1])
        if ch == ".":
            if seen_dot:
                return (String(""), 0)
            seen_dot = True
        elif ch == "e" or ch == "E":
            break
        elif ch >= "0" and ch <= "9":
            digits += ch
            seen_digit = True
            if seen_dot:
                scale += 1
        else:
            return (String(""), 0)
        i += 1
    if not seen_digit:
        return (String(""), 0)
    var exp = 0
    if i < text.byte_length():
        i += 1
        var eneg = False
        if i < text.byte_length() and String(text[byte=i : i + 1]) == "-":
            eneg = True
            i += 1
        elif i < text.byte_length() and String(text[byte=i : i + 1]) == "+":
            i += 1
        var eval_exp = 0
        var any_exp = False
        while i < text.byte_length():
            var ch2 = String(text[byte=i : i + 1])
            if ch2 < "0" or ch2 > "9":
                return (String(""), 0)
            eval_exp = eval_exp * 10 + (Int(ch2.as_bytes()[0]) - 48)
            any_exp = True
            i += 1
        if not any_exp:
            return (String(""), 0)
        exp = -eval_exp if eneg else eval_exp
    scale -= exp
    while scale < 0:
        digits += "0"
        scale += 1
    # Strip leading zeros (keep one digit).
    var start = 0
    while start + 1 < digits.byte_length() and String(digits[byte=start : start + 1]) == "0":
        start += 1
    if start > 0:
        digits = String(digits[byte=start : digits.byte_length()]).copy()
    if neg and digits != "0":
        digits = "-" + digits.copy()
    return (digits.copy(), scale)


def _dec_arith(l: Value, r: Value, op: String) raises -> Tuple[Bool, Float64]:
    # Exact decimal +,-,* on shortest-repr operands via bigint strings.
    # Go evaluates CUE numbers as arbitrary-precision rationals; f64
    # arithmetic makes 12.1 - 10.0 != 2.1 spuriously conflict.
    var lp = _dec_parse(describe(l.copy()))
    var rp = _dec_parse(describe(r.copy()))
    if lp[0].byte_length() == 0 or rp[0].byte_length() == 0:
        return (False, 0.0)
    var ld = lp[0].copy()
    var rd = rp[0].copy()
    var ls = lp[1]
    var rs = rp[1]
    var res_scale = 0
    if op == "*":
        var prod = _bi_op(ld.copy(), rd.copy(), String("*"))
        if prod.byte_length() == 0:
            return (False, 0.0)
        ld = prod.copy()
        res_scale = ls + rs
    else:
        if ls > rs:
            for _ in range(ls - rs):
                rd += "0"
            res_scale = ls
        else:
            for _ in range(rs - ls):
                ld += "0"
            res_scale = rs
        var summed = _bi_op(ld.copy(), rd.copy(), op.copy())
        if summed.byte_length() == 0:
            return (False, 0.0)
        ld = summed.copy()
    # Rebuild decimal text and parse to nearest Float64.
    var neg2 = False
    var mag = ld.copy()
    if mag.byte_length() > 0 and String(mag[byte=0 : 1]) == "-":
        neg2 = True
        mag = String(mag[byte=1 : mag.byte_length()]).copy()
    var text2 = String("-") if neg2 else String("")
    if res_scale == 0:
        text2 += mag.copy()
    else:
        while mag.byte_length() <= res_scale:
            mag = "0" + mag.copy()
        var cut = mag.byte_length() - res_scale
        text2 += String(mag[byte=0:cut]).copy()
        text2 += "."
        text2 += String(mag[byte=cut : mag.byte_length()]).copy()
    try:
        return (True, Float64(text2.copy()))
    except:
        return (False, 0.0)


def _eval_unary(e: Expr, env: Env) raises -> Value:
    var op = e.sval
    var x = eval_expr(e.children[0].copy(), env.copy())
    if x.kind == K_BOTTOM:
        return _cycle_wrap(x.copy(), env.copy())
    if op == "-" or op == "+" or op == "!":
        if x.kind == K_BOUND or x.kind == K_KIND or x.kind == K_TOP:
            var was = String("number")
            if x.kind == K_KIND:
                was = x.s.copy()
            elif x.kind == K_TOP:
                was = String("_")
            else:
                var bnd0 = _bound_pairs(x.copy())
                if len(bnd0) > 0 and len(bnd0[0].items) > 0:
                    var bo0 = bnd0[0].items[0].copy()
                    if bo0.kind == K_STRING:
                        was = String("string")
                    elif bo0.kind == K_BYTES:
                        was = String("bytes")
                    elif bo0.kind == K_BOOL:
                        was = String("bool")
            if op == "!":
                return v_bottom(
                    "operand "
                    + _expr_text(e.children[0].copy())
                    + " of '!' not concrete (was "
                    + was.copy()
                    + ")"
                )
            return v_bottom(
                "operand "
                + _expr_text(e.children[0].copy())
                + " of '"
                + op.copy()
                + "' not concrete (was "
                + was.copy()
                + ")"
            )
    if op == "-":
        if x.kind == K_INT:
            if x.s.byte_length() > 0:
                var neg_text = int_text(x.copy())
                if neg_text.byte_length() > 0 and String(neg_text[byte=0:1]) == "-":
                    return v_bigint(String(neg_text[byte=1:neg_text.byte_length()]))
                return v_bigint(String("-") + neg_text.copy())
            return v_int(-x.i)
        if x.kind == K_FLOAT:
            return v_float(-x.f)
        return v_bottom("invalid operation " + op + describe(x.copy()))
    if op == "+":
        if x.kind == K_INT or x.kind == K_FLOAT:
            return x.copy()
        return v_bottom("invalid operation " + op + describe(x.copy()))
    if op == "!":
        if x.kind == K_BOOL:
            return v_bool(not x.b)
        return v_bottom("invalid operand " + op + describe(x.copy()))
    return v_bottom("unsupported unary operator " + op)


def _disj_alternatives(v: Value) -> List[Value]:
    if v.kind == K_DISJ:
        return v.items.copy()
    var one = List[Value]()
    one.append(v.copy())
    return one.copy()


def _is_error_disjunct(v: Value) raises -> Bool:
    if v.kind == K_BOTTOM:
        return not v.user_err
    if v.kind == K_FUNC and v.s == "error":
        # Deferred error() calls stay until field unify materializes them.
        return len(v.src_exprs) == 0
    if v.kind == K_STRUCT and "_" in v.vals:
        var fv = v.vals["_"].copy()
        return fv.kind == K_BOTTOM and not fv.user_err
    return False


def _materialize_value_deferred_errors(v: Value, env: Env) raises -> Value:
    if v.kind == K_DISJ:
        var items = List[Value]()
        for alt in v.items:
            items.append(_materialize_value_deferred_errors(alt.copy(), env.copy()))
        items = _materialize_disj_deferred_errors(items.copy(), env.copy())
        var rd3 = v_disj(items.copy(), v.default_idx)
        for tv3 in v.validators:
            rd3.validators.append(tv3.copy())
        return rd3.copy()
    if v.kind == K_FUNC and v.s == "error" and len(v.src_exprs) > 0:
        return _materialize_error_call(v.src_exprs[0].expr(), env.copy())
    return v.copy()


def _materialize_disj_deferred_errors(
    opts: List[Value], env: Env
) raises -> List[Value]:
    var out = List[Value]()
    for o in opts:
        if o.kind == K_FUNC and o.s == "error" and len(o.src_exprs) > 0:
            out.append(_materialize_error_call(o.src_exprs[0].expr(), env.copy()))
        else:
            out.append(o.copy())
    return out.copy()


def _is_nested_marked_disj(e0: Expr) -> Bool:
    # Operand is `*(<disjunction expr>)`: a syntactically nested
    # marked disjunction, whose arms keep shadow-default provenance
    # when flattened (Go: the inner disjunction distributes as dn).
    if e0.kind != E_DEFAULT or len(e0.children) == 0:
        return False
    var inner = e0.children[0].copy()
    return inner.kind == E_BINARY and inner.sval == "|"


def _merge_disj(lhs: Value, rhs: Value, env: Env, lhs_nested: Bool = False, rhs_nested: Bool = False) raises -> Value:
    var opts = List[Value]()
    for v in _disj_alternatives(lhs):
        var vc = v.copy()
        if lhs.kind == K_DISJ and lhs.is_default and lhs_nested:
            vc.shadow_def = True
        opts.append(vc.copy())
    for v in _disj_alternatives(rhs):
        var vc2 = v.copy()
        if rhs.kind == K_DISJ and rhs.is_default and rhs_nested:
            vc2.shadow_def = True
        opts.append(vc2.copy())
    # Drop plain error disjuncts when a non-error alternative remains
    # (Go eliminates them); error() user errors are kept so a later
    # unification failure can report them.
    var has_nonbottom = False
    for oi0 in range(len(opts)):
        if not _is_error_disjunct(opts[oi0].copy()):
            has_nonbottom = True
            break
    if has_nonbottom:
        var kept_opts = List[Value]()
        for oi1 in range(len(opts)):
            if _is_error_disjunct(opts[oi1].copy()):
                # Temporal bottoms (unresolved references during
                # fixpoint iteration) stay: dropping them loses the
                # disjunct before its operands resolve (cycle/051
                # z1: z2+1 | z3+5 at iteration 0).
                if (
                    opts[oi1].kind == K_BOTTOM
                    and _is_temporal_bottom(opts[oi1].copy())
                ):
                    kept_opts.append(opts[oi1].copy())
                    continue
                continue
            kept_opts.append(opts[oi1].copy())
        opts = kept_opts.copy()
    # Dedup identical non-bottom alternatives, merging default marks.
    var dedup_opts = List[Value]()
    for oi in range(len(opts)):
        var o = opts[oi].copy()
        if o.kind == K_BOTTOM:
            dedup_opts.append(o.copy())
            continue
        var oc = to_cue(o.copy())
        var found2 = -1
        for di2 in range(len(dedup_opts)):
            if (
                dedup_opts[di2].kind != K_BOTTOM
                and to_cue(dedup_opts[di2].copy()) == oc
            ):
                found2 = di2
                break
        if found2 >= 0:
            if o.is_default:
                dedup_opts[found2].is_default = True
            continue
        dedup_opts.append(o.copy())
    opts = dedup_opts.copy()
    # Top-level defaults of the two operands take precedence: if the
    # operand had an explicit default, the result default is that member
    # (or none if it was dropped/deduped away).
    var lhs_def_cue = String("")
    var rhs_def_cue = String("")
    var has_lhs_def = False
    var has_rhs_def = False
    if lhs.kind == K_DISJ and lhs.default_idx >= 0 and lhs.default_idx < len(lhs.items):
        has_lhs_def = True
        lhs_def_cue = to_cue(lhs.items[lhs.default_idx].copy())
    elif lhs.kind != K_DISJ and lhs.is_default:
        has_lhs_def = True
        lhs_def_cue = to_cue(lhs.copy())
    if rhs.kind == K_DISJ and rhs.default_idx >= 0 and rhs.default_idx < len(rhs.items):
        has_rhs_def = True
        rhs_def_cue = to_cue(rhs.items[rhs.default_idx].copy())
    elif rhs.kind != K_DISJ and rhs.is_default:
        has_rhs_def = True
        rhs_def_cue = to_cue(rhs.copy())
    var def_idx = -1
    var marked_cues = List[String]()
    for oi9 in range(len(opts)):
        if opts[oi9].kind != K_BOTTOM and opts[oi9].is_default:
            var mc = to_cue(opts[oi9].copy())
            if mc not in marked_cues:
                marked_cues.append(mc.copy())
    var depth1_cues = List[String]()
    for opv in [lhs.copy(), rhs.copy()]:
        if opv.kind == K_DISJ:
            if opv.is_default:
                if opv.default_idx >= 0 and opv.default_idx < len(opv.items):
                    var dc = to_cue(opv.items[opv.default_idx].copy())
                    if dc not in depth1_cues:
                        depth1_cues.append(dc.copy())
                else:
                    for alt in opv.items:
                        if alt.kind != K_BOTTOM:
                            var ac = to_cue(alt.copy())
                            if ac not in depth1_cues:
                                depth1_cues.append(ac.copy())
            elif opv.default_idx >= 0 and opv.default_idx < len(opv.items):
                var dc2 = to_cue(opv.items[opv.default_idx].copy())
                if dc2 not in marked_cues:
                    marked_cues.append(dc2.copy())
        elif opv.is_default:
            var sc = to_cue(opv.copy())
            if sc not in depth1_cues:
                depth1_cues.append(sc.copy())
    var final_cues = depth1_cues.copy()
    if len(final_cues) == 0:
        final_cues = marked_cues.copy()
    for oi9 in range(len(opts)):
        if opts[oi9].kind != K_BOTTOM:
            opts[oi9].is_default = to_cue(opts[oi9].copy()) in final_cues
    if len(final_cues) > 1:
        def_idx = -1
    elif len(final_cues) == 1:
        for i in range(len(opts)):
            if opts[i].kind != K_BOTTOM and to_cue(opts[i].copy()) == final_cues[0]:
                def_idx = i
                break
    elif has_lhs_def or has_rhs_def:
        var want = lhs_def_cue.copy() if has_lhs_def else rhs_def_cue.copy()
        for i in range(len(opts)):
            if opts[i].kind != K_BOTTOM and to_cue(opts[i].copy()) == want:
                def_idx = i
                break
    else:
        for i in range(len(opts)):
            if opts[i].is_default:
                def_idx = i
                break
    if len(opts) == 0:
        return v_bottom("empty disjunction")
    if len(opts) == 1:
        var o0 = opts[0].copy()
        if o0.kind == K_FUNC and o0.s == "error" and len(o0.src_exprs) > 0:
            opts = _materialize_disj_deferred_errors(opts.copy(), env.copy())
        return opts[0].copy()
    var all_bottom = True
    for o in opts:
        if o.kind != K_BOTTOM:
            all_bottom = False
            break
    if all_bottom:
        opts = _materialize_disj_deferred_errors(opts.copy(), env.copy())
        var emsgs = List[String]()
        for o in opts:
            if o.err.byte_length() > 0:
                var dup = False
                for em in emsgs:
                    if em == o.err:
                        dup = True
                        break
                if not dup:
                    emsgs.append(o.err.copy())
        var hdr = String("")
        if len(emsgs) > 1:
            hdr = String(len(emsgs)) + " errors in empty disjunction"
        elif len(emsgs) == 1:
            hdr = "empty disjunction"
        else:
            return opts[0].copy()
        var joined2 = String("")
        for ei in range(len(emsgs)):
            if ei > 0:
                joined2 += "; "
            joined2 += emsgs[ei]
        return v_bottom(hdr + ": " + joined2.copy())
    return v_disj(opts, def_idx)


def _env_int(env: Env, key: String, default: Int) raises -> Int:
    for i in range(len(env) - 1, -1, -1):
        if key in env[i]:
            return env[i][key].i
    return default


def _env_str(env: Env, key: String) raises -> String:
    for i in range(len(env) - 1, -1, -1):
        if key in env[i] and env[i][key].kind == K_STRING:
            return env[i][key].s.copy()
    return String("")


def _srcid_stack(env: Env) raises -> List[Value]:
    # Ancestor struct-literal identities (__cue_srcid_stack__ layer):
    # Go cuts a vertex re-entered while still being evaluated as a
    # structural cycle; the srcid stack is the same check for literal
    # re-evaluation (fib/fibRec alternation), which otherwise recurses
    # until the depth guard or the native stack runs out (issue #8).
    for i in range(len(env) - 1, -1, -1):
        if "__cue_srcid_stack__" in env[i]:
            return env[i]["__cue_srcid_stack__"].items.copy()
    return List[Value]()


def _is_self_src_snapshot(v: Value, env: Env) raises -> Bool:
    # True when v is a snapshot of the struct literal currently being
    # evaluated (innermost __cue_srcid__): unifying it back into its
    # own definition is a structural cycle (skippedDisjunction:
    # y: x & (*1 | 2) inside x). Go reports the cycle instead of
    # distributing the disjunction over expanding snapshots.
    if v.kind != K_STRUCT or len(v.src_exprs) == 0:
        return False
    var cur = _env_str(env, "__cue_srcid__")
    if cur.byte_length() == 0:
        return False
    return _expr_identity(v.src_exprs[0].expr()) == cur


def _scalar_of_env(v_in: Value, env: Env) raises -> Value:
    var v = v_in.copy()
    # Re-entrancy bound: a struct embedded in itself (let R = self;
    # [R + ""][0]) would otherwise recurse forever re-evaluating its own
    # embed exprs. Past the bound, fall back to snapshot embed values.
    var sdepth = _env_int(env, "__scalar_depth__", 0)
    if sdepth > 8:
        return _scalar_of(v.copy())
    if v.kind == K_STRUCT and len(v.embed_exprs) > 0:
        var lets0 = Dict[String, Value]()
        var sc = _struct_scope(v.copy(), lets0.copy())
        var dsc = Dict[String, Value]()
        dsc["__scalar_depth__"] = v_int(sdepth + 1)
        var _evo = env.copy()
        var _ew1 = _env_with(_evo, sc)
        var env2 = _env_with(_ew1, dsc)
        var acc = v_top()
        var have = False
        for ev in v.embed_vals:
            if ev.kind != K_BOTTOM:
                acc = unify(acc.copy(), ev.copy())
                have = True
        for ee in v.embed_exprs:
            var rv = eval_expr(ee.expr(), env2.copy())
            if rv.kind == K_BOTTOM:
                continue
            if rv.kind == K_STRUCT:
                var flat = collapse_scalar_embed(rv.copy())
                if flat.kind == K_STRUCT:
                    flat = _scalar_of(flat.copy())
                if flat.kind == K_STRUCT:
                    continue
                rv = flat.copy()
            acc = unify(acc.copy(), rv.copy())
            have = True
        if have and acc.kind != K_KIND and acc.kind != K_TOP and acc.kind != K_STRUCT:
            return acc.copy()
        if have:
            var acc0e = acc.copy()
            var fb0 = _scalar_seed_fallback(acc0e.copy(), env.copy())
            return fb0.copy()
    var acc0 = _scalar_of(v.copy())
    return _scalar_seed_fallback(acc0.copy(), env.copy())


def _scalar_seed_fallback(acc0: Value, env: Env) raises -> Value:
    if acc0.kind == K_KIND or acc0.kind == K_TOP or acc0.kind == K_STRUCT:
        # A snapshot struct (e.g. `let R = self` bound before the scalar
        # conjunct landed) still reads its scalar from the prev-seed or
        # conjunct value in scope (Go: self is the unified vertex).
        var seed_keys = List[String]()
        seed_keys.append("__cue_prev__")
        seed_keys.append("__cue_conjunct__")
        for seed_key in seed_keys:
            var pv9 = lookup(seed_key.copy(), env.copy())
            if pv9.kind == K_STRUCT:
                var ps9 = _scalar_of(pv9.copy())
                if (
                    ps9.kind != K_KIND
                    and ps9.kind != K_TOP
                    and ps9.kind != K_BOTTOM
                    and ps9.kind != K_STRUCT
                ):
                    return ps9.copy()
    return acc0.copy()


def _scalar_field_shell_only(st: Value) raises -> Bool:
    if st.kind != K_STRUCT or len(st.pat_labels) > 0:
        return False
    for nm in st.names:
        if nm != "_":
            return False
        var fv = st.vals[nm].copy()
        if fv.kind == K_BOTTOM and "incomplete bool" in fv.err:
            continue
        return False
    return True


def _scalar_field_conjunct(
    v_in: Value, env: Env, prev: Value, fname: String
) raises -> Value:
    # Struct shells with only scalar embeds (e.g. `x: {if P(x) {=~"…"}}`)
    # are scalar conjuncts on the field, not nested struct values.
    var v = v_in.copy()
    if v.kind != K_STRUCT:
        return v.copy()
    if _is_validator_brace(v.copy()):
        var scl = v_top()
        if (
            prev.kind == K_STRING
            or prev.kind == K_BYTES
            or prev.kind == K_INT
            or prev.kind == K_FLOAT
            or prev.kind == K_BOOL
            or prev.kind == K_NULL
        ):
            scl = prev.copy()
        var vc = _eval_validator_conjunct(v.copy(), scl.copy(), env.copy())
        if vc.kind != K_STRUCT:
            return vc.copy()
        var flatvc = _scalar_of_env(vc.copy(), env.copy())
        if flatvc.kind != K_STRUCT:
            return flatvc.copy()
        return collapse_scalar_embed(vc.copy())
    if not _scalar_field_shell_only(v.copy()):
        return v.copy()
    if len(v.embed_exprs) > 0:
        _refresh_embeds(v, env)
    if len(v.embed_exprs) == 0 and len(v.embed_vals) == 0:
        return v_top()
    if len(v.embed_exprs) > 0 or len(v.embed_vals) > 0:
        var flat = _scalar_of_env(v.copy(), env.copy())
        if flat.kind != K_STRUCT:
            return flat.copy()
    if len(v.embed_exprs) == 0:
        var collapsed = collapse_scalar_embed(v.copy())
        if collapsed.kind != K_STRUCT:
            return collapsed.copy()
    if len(v.src_exprs) > 0:
        var re = eval_expr(v.src_exprs[0].expr(), env.copy())
        return _scalar_field_conjunct(re.copy(), env.copy(), prev.copy(), fname.copy())
    return v.copy()


def _disj_text(v: Value) raises -> String:
    var parts = List[String]()
    var ty = String("")
    for alt in v.items:
        parts.append(describe(alt.copy()))
        var kn = kind_name(alt.kind)
        if ty.byte_length() == 0:
            ty = kn.copy()
        elif ty != kn:
            ty = "disjunction"
    var joined = String("")
    for pi in range(len(parts)):
        if pi > 0:
            joined += " | "
        joined += parts[pi].copy()
    return joined.copy() + " (type " + ty.copy() + ")"


def _kind_field_count(v: Value) raises -> Int:
    var n = 0
    if v.kind == K_KIND or v.kind == K_TOP or v.kind == K_BOUND:
        return 1
    if v.kind == K_STRUCT:
        for nm in v.names:
            n += _kind_field_count(v.vals[nm].copy())
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            n += _kind_field_count(it.copy())
    return n


def _gated_reval_pair(sv: Value, ov: Value, env: Env) raises -> Value:
    # Plain-unify two struct conjuncts; if bottoms remain, re-evaluate
    # sv's sources seeded with the unified partner merged with any
    # outer __cue_prev__ seed. Returns improved result or plain.
    var plain = unify(sv.copy(), ov.copy())
    if plain.kind != K_STRUCT or not _contains_bottom(plain.copy()):
        return plain.copy()
    var best = plain.copy()
    var seen_src = List[String]()
    var cand_srcs = sv.src_exprs.copy()
    for ge in sv.gated_srcs:
        cand_srcs.append(ge.copy())
    for pe in sv.pat_exprs:
        cand_srcs.append(pe.copy())
    for src_e in cand_srcs:
        var stx = _expr_text(src_e.expr())
        var dupx = False
        for ssx in seen_src:
            if ssx == stx:
                dupx = True
                break
        if dupx:
            continue
        seen_src.append(stx.copy())
        var hint = plain.copy()
        var ei = len(env) - 1
        while ei >= 0:
            if "__cue_prev__" in env[ei]:
                var opv = env[ei]["__cue_prev__"].copy()
                if opv.kind == K_STRUCT:
                    var mh = unify(plain.copy(), opv.copy())
                    if mh.kind == K_STRUCT:
                        hint = mh.copy()
                elif opv.kind == K_DISJ:
                    for altp in opv.items:
                        if altp.kind == K_STRUCT:
                            var mh2 = unify(plain.copy(), altp.copy())
                            if mh2.kind == K_STRUCT and _kind_field_count(
                                mh2.copy()
                            ) < _kind_field_count(hint.copy()):
                                hint = mh2.copy()
                break
            ei -= 1
        # Re-evaluation is seeded only with the plain result (prev
        # scope + hint fields): a source mentioning neither a hint
        # field nor `self` evaluates identically in the seeded env.
        var _ids = List[String]()
        _collect_all_idents(src_e.expr(), _ids)
        var _useful = False
        for _idn in _ids:
            if _idn == "self":
                _useful = True
                break
            if hint.kind == K_STRUCT and _idn in hint.names:
                # Seeding changes nothing when every hint field the
                # source reads already holds the plain value: the
                # seeded scope resolves those idents identically.
                if _idn not in plain.names:
                    _useful = True
                    break
                if _fingerprint(hint.vals[_idn]) != _fingerprint(
                    plain.vals[_idn]
                ):
                    _useful = True
                    break
        if not _useful:
            continue
        var reval = _reeval_src_with_prev(
            src_e.expr(), sv.copy(), env.copy(), hint.copy(), String("")
        )
        if reval.kind == K_STRUCT:
            var cand = _drop_stale_guard_arc(
                _prefer_concrete(
                    best.copy(), unify(reval.copy(), ov.copy())
                ),
                unify(reval.copy(), ov.copy()),
            )
            if _bottom_field_count(cand.copy()) < _bottom_field_count(best.copy()):
                best = cand.copy()
    return best.copy()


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
            var _evo = env.copy()
            var env2 = _env_with(_evo, sc)
            var other_val = eval_expr(other.copy(), env2.copy())
            if op == "&":
                return unify(bound_val.copy(), other_val.copy())
            var merged = _merge_disj(bound_val.copy(), other_val.copy(), env.copy())
            return merged.copy()
    if op == "&" and e.children[0].kind == E_STRUCT and e.children[1].kind == E_STRUCT:
        var r_st = eval_expr(e.children[1].copy(), env.copy())
        var esc_c = Dict[String, Value]()
        esc_c["__cue_conjunct__"] = r_st.copy()
        var _evo = env.copy()
        var _ew = _env_with(_evo, esc_c)
        var l_st = eval_expr(e.children[0].copy(), _ew)
        return unify(l_st.copy(), r_st.copy())
    if op == "&" and e.children[0].kind == E_IDENT and e.children[1].kind == E_STRUCT:
        var hit_ref = lookup(e.children[0].sval.copy(), env.copy())
        var r_ref0 = eval_expr(e.children[1].copy(), env.copy())
        if hit_ref.kind == K_STRUCT:
            var chk0 = _def_rhs_field_check(
                e.children[0].sval.copy(), hit_ref.copy(), r_ref0.copy()
            )
            if chk0.kind == K_BOTTOM:
                return chk0.copy()
        if hit_ref.kind == K_STRUCT and len(hit_ref.src_exprs) > 0:
            var r_ref = r_ref0.copy()
            var esc_id = Dict[String, Value]()
            esc_id["__cue_conjunct__"] = r_ref.copy()
            esc_id["__cue_conjunct_patch__"] = v_bool(True)
            var _evo = env.copy()
            var env_id = _env_with(_evo, esc_id)
            var l_ref = eval_expr(hit_ref.src_exprs[0].expr(), env_id.copy())
            # Re-evaluation loses the snapshot's closedness signature
            # (src may be the open literal behind close(open)):
            # restore it so nested denial survives (issue4589 #C).
            if hit_ref.deep_closed and l_ref.kind == K_STRUCT:
                l_ref = _close_deep(l_ref.copy(), True)
            elif hit_ref.closed and l_ref.kind == K_STRUCT and not l_ref.closed:
                l_ref = _close_top(l_ref.copy())
            var r_scalar = _scalar_of(r_ref.copy())
            if (
                r_scalar.kind != K_STRUCT
                and r_scalar.kind != K_LIST
                and r_scalar.kind != K_DISJ
                and r_scalar.kind != K_KIND
                and r_scalar.kind != K_TOP
                and r_scalar.kind != K_BOTTOM
            ):
                var hint_id = unify(hit_ref.copy(), r_ref.copy())
                if hint_id.kind == K_STRUCT:
                    l_ref = _reeval_src_with_prev(
                        hit_ref.src_exprs[0].expr(),
                        hit_ref.copy(),
                        env_id.copy(),
                        hint_id.copy(),
                        e.children[0].sval.copy(),
                    )
            var chk = _def_rhs_field_check(
                e.children[0].sval.copy(), hit_ref.copy(), r_ref.copy()
            )
            if chk.kind == K_BOTTOM:
                return chk.copy()
            var dbg_plain = unify(hit_ref.copy(), r_ref.copy())
            var dbg_re = unify(l_ref.copy(), r_ref.copy())
            var dbg_merged = _prefer_concrete(
                dbg_plain.copy(),
                dbg_re.copy(),
            )
            return dbg_merged.copy()
    if op == "&" and e.children[0].kind == E_IDENT:
        var rs0 = eval_expr(e.children[1].copy(), env.copy())
        if _is_error_scalar(rs0.copy()):
            var hit_s = lookup(e.children[0].sval.copy(), env.copy())
            var ls0 = v_top()
            if hit_s.kind == K_DISJ and _disj_has_deferred_error(hit_s.copy()):
                ls0 = _rebuild_disj_errors(hit_s.copy(), env.copy())
                ls0 = _materialize_value_deferred_errors(ls0.copy(), env.copy())
                return unify(ls0.copy(), rs0.copy())
            if _is_validator_brace(hit_s.copy()):
                var esc_d = Dict[String, Value]()
                esc_d["__cue_error_scalar__"] = rs0.copy()
                esc_d["__cue_conjunct__"] = rs0.copy()
                var _evo = env.copy()
                var env_u = _env_with(_evo, esc_d)
                ls0 = _eval_validator_conjunct(hit_s.copy(), rs0.copy(), env.copy())
                ls0 = _materialize_value_deferred_errors(ls0.copy(), env_u.copy())
                return unify(ls0.copy(), rs0.copy())
    if op == "&" and e.children[1].kind == E_IDENT:
        var ls1 = eval_expr(e.children[0].copy(), env.copy())
        if _is_error_scalar(ls1.copy()):
            var hit_s2 = lookup(e.children[1].sval.copy(), env.copy())
            var rs1 = v_top()
            if hit_s2.kind == K_DISJ and _disj_has_deferred_error(hit_s2.copy()):
                rs1 = _rebuild_disj_errors(hit_s2.copy(), env.copy())
                rs1 = _materialize_value_deferred_errors(rs1.copy(), env.copy())
                return unify(ls1.copy(), rs1.copy())
            if _is_validator_brace(hit_s2.copy()):
                var esc_d2 = Dict[String, Value]()
                esc_d2["__cue_error_scalar__"] = ls1.copy()
                esc_d2["__cue_conjunct__"] = ls1.copy()
                var _evo2 = env.copy()
                var env_u2 = _env_with(_evo2, esc_d2)
                rs1 = _eval_validator_conjunct(hit_s2.copy(), ls1.copy(), env.copy())
                rs1 = _materialize_value_deferred_errors(rs1.copy(), env_u2.copy())
                return unify(ls1.copy(), rs1.copy())
    if op == "&":
        var r0 = eval_expr(e.children[1].copy(), env.copy())
        var env_l = env.copy()
        if _is_error_scalar(r0.copy()):
            var esc = Dict[String, Value]()
            esc["__cue_error_scalar__"] = r0.copy()
            var _evo = env.copy()
            env_l = _env_with(_evo, esc)
        var l0 = eval_expr(e.children[0].copy(), env_l.copy())
        if _is_self_src_snapshot(l0.copy(), env.copy()):
            return v_bottom("structural cycle detected")
        if _is_self_src_snapshot(r0.copy(), env.copy()):
            return v_bottom("structural cycle detected")
        # A non-concrete-operand error is a vertex error, not a
        # temporal gap: it sticks through `&` (issue4251:
        # true & (x != "c") with abstract x stays an error).
        if l0.kind == K_BOTTOM and l0.err.startswith("non-concrete value"):
            return l0.copy()
        if r0.kind == K_BOTTOM and r0.err.startswith("non-concrete value"):
            return r0.copy()
        if _is_error_scalar(l0.copy()) and not _is_error_scalar(r0.copy()):
            var esc2 = Dict[String, Value]()
            esc2["__cue_error_scalar__"] = l0.copy()
            var _evo = env.copy()
            var env_r = _env_with(_evo, esc2)
            r0 = eval_expr(e.children[1].copy(), env_r.copy())
        if e.children[0].kind == E_IDENT and r0.kind == K_STRUCT:
            var hitg = lookup(e.children[0].sval.copy(), env.copy())
            var chk2 = _def_rhs_field_check(
                e.children[0].sval.copy(), hitg.copy(), r0.copy()
            )
            if chk2.kind == K_BOTTOM:
                return chk2.copy()
        if _is_error_scalar(r0.copy()) and l0.kind == K_STRUCT:
            l0 = _scalar_wrap_inner(l0.copy())
        if _is_error_scalar(l0.copy()) and r0.kind == K_STRUCT:
            r0 = _scalar_wrap_inner(r0.copy())
        if op == "&":
            # Struct with a scalar embed conjunct unified with a scalar:
            # re-evaluate the struct source with self seeded by the
            # unified scalar (Go: self is the unified vertex).
            var sides = List[Value]()
            sides.append(l0.copy())
            sides.append(r0.copy())
            for si9 in range(2):
                var sv9 = sides[si9].copy()
                var ov9 = sides[1 - si9].copy()
                if (
                    sv9.kind == K_STRUCT
                    and len(sv9.src_exprs) > 0
                    and len(sv9.embed_vals) >= 1
                    and ov9.kind != K_STRUCT
                    and ov9.kind != K_LIST
                    and ov9.kind != K_DISJ
                    and ov9.kind != K_BOTTOM
                ):
                    var hint9 = sv9.copy()
                    var emb9 = unify(sv9.embed_vals[0].copy(), ov9.copy())
                    if emb9.kind != K_BOTTOM:
                        hint9.embed_vals[0] = emb9.copy()
                        var reval9 = _reeval_src_with_prev(
                            sv9.src_exprs[0].expr(),
                            sv9.copy(),
                            env.copy(),
                            hint9.copy(),
                            String(""),
                        )
                        return _prefer_concrete(
                            unify(sv9.copy(), ov9.copy()),
                            unify(reval9.copy(), ov9.copy()),
                        )
                var ov_scalar = _scalar_of(ov9.copy()) if ov9.kind == K_STRUCT else v_top()
                if (
                    sv9.kind == K_STRUCT
                    and len(sv9.src_exprs) > 0
                    and ov9.kind == K_STRUCT
                    and ov_scalar.kind != K_STRUCT
                    and ov_scalar.kind != K_KIND
                    and ov_scalar.kind != K_TOP
                    and ov_scalar.kind != K_BOTTOM
                ):
                    var hint10 = unify(sv9.copy(), ov9.copy())
                    if hint10.kind == K_STRUCT:
                        var reval10 = _reeval_src_with_prev(
                            sv9.src_exprs[0].expr(),
                            sv9.copy(),
                            env.copy(),
                            hint10.copy(),
                            String(""),
                        )
                        return _prefer_concrete(
                            unify(sv9.copy(), ov9.copy()),
                            unify(reval10.copy(), ov9.copy()),
                        )
        # Disjunction unified with a struct: re-evaluate each arm's
        # source with the conjunct seeded, so fields computed from
        # the arm's own incomplete values (interpolations over a
        # not-yet-unified content field) resolve like Go's vertex
        # evaluation; incompatible arms then drop out in unify.
        var disj_side = v_top()
        var other_side = v_top()
        var disj_is_lhs = True
        if l0.kind == K_DISJ and r0.kind == K_STRUCT:
            disj_side = l0.copy()
            other_side = r0.copy()
        elif r0.kind == K_DISJ and l0.kind == K_STRUCT:
            disj_side = r0.copy()
            other_side = l0.copy()
            disj_is_lhs = False
        if disj_side.kind == K_DISJ:
            var arms2 = List[Value]()
            var esc_dj = Dict[String, Value]()
            esc_dj["__cue_conjunct__"] = other_side.copy()
            esc_dj["__cue_conjunct_patch__"] = v_bool(True)
            var _evo = env.copy()
            var env_dj = _env_with(_evo, esc_dj)
            var any_reval = False
            for arm9 in disj_side.items:
                if arm9.kind == K_STRUCT and (len(arm9.src_exprs) > 0 or len(arm9.gated_srcs) > 0):
                    var best_arm = arm9.copy()
                    var best_arm_srcs = arm9.src_exprs.copy()
                    for ge9 in arm9.gated_srcs:
                        best_arm_srcs.append(ge9.copy())
                    for pe9 in arm9.pat_exprs:
                        best_arm_srcs.append(pe9.copy())
                    var seen9 = List[String]()
                    for src9 in best_arm_srcs:
                        var tx9 = _expr_text(src9.expr())
                        var dup9 = False
                        for ss9 in seen9:
                            if ss9 == tx9:
                                dup9 = True
                                break
                        if dup9:
                            continue
                        seen9.append(tx9.copy())
                        var re_arm = eval_expr(src9.expr(), env_dj.copy())
                        if re_arm.kind == K_STRUCT:
                            var u9 = unify(re_arm.copy(), other_side.copy())
                            if u9.kind == K_BOTTOM:
                                break
                            var cand9 = _prefer_concrete(
                                arm9.copy(),
                                u9.copy(),
                            )
                            if _bottom_field_count(
                                cand9.copy()
                            ) < _bottom_field_count(best_arm.copy()):
                                best_arm = cand9.copy()
                    if to_cue(best_arm.copy()) != to_cue(arm9.copy()):
                        arms2.append(best_arm.copy())
                        any_reval = True
                        continue
                arms2.append(arm9.copy())
            if any_reval:
                var rebuilt = v_disj(arms2.copy(), disj_side.default_idx)
                if disj_is_lhs:
                    return unify(rebuilt.copy(), r0.copy())
                return unify(l0.copy(), rebuilt.copy())
        # Conjunct re-specialization per disjunct: the struct
        # conjunct's source may reference fields the arm provides
        # (edge ok1: {d: e} & ({d:1,e:2}|{d:2,e:2})); Go evaluates
        # the conjunct inside each disjunct vertex, eliminating
        # conflicting arms.
        if (
            disj_side.kind == K_DISJ
            and disj_side.default_idx < 0
            and other_side.kind == K_STRUCT
            and len(other_side.src_exprs) > 0
        ):
            var no_def_arm = True
            var all_struct_arm = True
            for aarm in disj_side.items:
                if aarm.is_default:
                    no_def_arm = False
                if aarm.kind != K_STRUCT:
                    all_struct_arm = False
            if no_def_arm and all_struct_arm:
                var surv = List[Value]()
                var changed_arm = False
                for aarm2 in disj_side.items:
                    var hint_a = unify(other_side.copy(), aarm2.copy())
                    var hint_use = aarm2.copy()
                    if hint_a.kind == K_STRUCT:
                        hint_use = hint_a.copy()
                    var re_o = _reeval_src_with_prev(
                        other_side.src_exprs[0].expr(),
                        other_side.copy(),
                        env.copy(),
                        hint_use.copy(),
                        String(""),
                    )
                    var u_o = unify(re_o.copy(), aarm2.copy())
                    if u_o.kind == K_BOTTOM:
                        continue
                    surv.append(u_o.copy())
                    if to_cue(u_o.copy()) != to_cue(aarm2.copy()):
                        changed_arm = True
                if changed_arm and len(surv) > 0:
                    if len(surv) == 1:
                        return surv[0].copy()
                    return v_disj(surv.copy(), -1)
        # Struct conjuncts whose plain unification leaves bottoms from
        # stale sibling values (res: tpl & {d: y} with s: "a"+d): re-
        # evaluate the struct source seeded with the unified partner.
        var pair_sides = List[Value]()
        pair_sides.append(l0.copy())
        pair_sides.append(r0.copy())
        for si11 in range(2):
            var sv11 = pair_sides[si11].copy()
            var ov11 = pair_sides[1 - si11].copy()
            # Go: re-specialization requires the source form to be
            # a literal or reference (optionally under one close);
            # nested close / computed expressions keep their
            # snapshot guard arcs (issue4535 nested/expression).
            var side_e11 = e.children[si11].copy()
            var eligible11 = _reeval_eligible_form(side_e11.copy())
            if (
                eligible11
                and sv11.kind == K_STRUCT
                and (
                    len(sv11.src_exprs) > 0
                    or len(sv11.gated_srcs) > 0
                    or len(sv11.pat_exprs) > 0
                )
                and ov11.kind == K_STRUCT
            ):
                var plain11 = unify(sv11.copy(), ov11.copy())
                var best11 = _gated_reval_pair(sv11.copy(), ov11.copy(), env.copy())
                if to_cue(best11.copy()) != to_cue(plain11.copy()):
                    return best11.copy()
        # Disjunction x disjunction: per-pair gated re-evaluation so
        # arms depending on outer conjuncts (crossproduct ok1: q.z
        # with k from the outer conjunct) resolve during distribution.
        if l0.kind == K_DISJ and r0.kind == K_DISJ and l0.default_idx < 0 and r0.default_idx < 0:
            var has_def = False
            for alt_d in l0.items:
                if alt_d.is_default:
                    has_def = True
            for alt_d in r0.items:
                if alt_d.is_default:
                    has_def = True
            if not has_def:
                var man_results = List[Value]()
                var man_perm = List[Bool]()
                var improved_any = False
                for pa in l0.items:
                    for pb in r0.items:
                        var plain_ab = unify(pa.copy(), pb.copy())
                        var best_ab = plain_ab.copy()
                        if pa.kind == K_STRUCT and pb.kind == K_STRUCT:
                            var ga = _gated_reval_pair(pa.copy(), pb.copy(), env.copy())
                            if _bottom_field_count(ga.copy()) < _bottom_field_count(best_ab.copy()):
                                best_ab = ga.copy()
                                improved_any = True
                            var gb = _gated_reval_pair(pb.copy(), pa.copy(), env.copy())
                            var gba = _prefer_concrete(best_ab.copy(), gb.copy())
                            if _bottom_field_count(gba.copy()) < _bottom_field_count(best_ab.copy()):
                                best_ab = gba.copy()
                                improved_any = True
                        if best_ab.kind == K_BOTTOM:
                            man_perm.append(not _is_temporal_bottom(best_ab.copy()))
                        elif best_ab.kind == K_STRUCT:
                            man_results.append(best_ab.copy())
                            man_perm.append(_contains_permanent_bottom(best_ab.copy()))
                        else:
                            man_results.append(best_ab.copy())
                            man_perm.append(False)
                if improved_any and len(man_results) > 0:
                    var any_clean_m = False
                    for pp2 in man_perm:
                        if not pp2:
                            any_clean_m = True
                            break
                    var kept_m = List[Value]()
                    var kept_keys = List[String]()
                    for mi in range(len(man_results)):
                        if any_clean_m and man_perm[mi]:
                            continue
                        var mk = _arm_key(man_results[mi].copy())
                        var dup_m = False
                        for kk2 in kept_keys:
                            if kk2 == mk:
                                dup_m = True
                                break
                        if not dup_m:
                            kept_keys.append(mk.copy())
                            kept_m.append(man_results[mi].copy())
                    if len(kept_m) > 0:
                        if len(kept_m) == 1:
                            return kept_m[0].copy()
                        return v_disj(kept_m.copy(), -1)
        return unify(l0.copy(), r0.copy())
    var l = eval_expr(e.children[0].copy(), env.copy())
    var r = eval_expr(e.children[1].copy(), env.copy())
    if op == "|":
        var ln = _is_nested_marked_disj(e.children[0].copy())
        var rn = _is_nested_marked_disj(e.children[1].copy())
        return _merge_disj(l, r, env.copy(), ln, rn)
    l = collapse_hidden_scalar(collapse_scalar_embed(_scalar_of_env(l.copy(), env.copy())))
    r = collapse_hidden_scalar(collapse_scalar_embed(_scalar_of_env(r.copy(), env.copy())))
    if l.kind == K_DISJ and l.default_idx < 0:
        var ub1 = v_bottom("unresolved disjunction " + _disj_text(l.copy()))
        ub1.validators.append("__unres_local__")
        return ub1.copy()
    if r.kind == K_DISJ and r.default_idx < 0:
        var ub2 = v_bottom("unresolved disjunction " + _disj_text(r.copy()))
        ub2.validators.append("__unres_local__")
        return ub2.copy()
    if op == "+" or op == "-" or op == "*" or op == "/" or op == "%":
        l = _cmp_operand(l.copy())
        r = _cmp_operand(r.copy())
    if op == "==" or op == "!=":
        var lb = l.kind == K_BOTTOM
        var rb = r.kind == K_BOTTOM
        if lb and rb:
            # Temporal bottom (unresolved ref) compared to _|_ is
            # incomplete, not true: propagate so guards defer.
            if e.children[1].kind == E_BOTTOMLIT and _is_temporal_bottom(l.copy()):
                return l.copy()
            if e.children[0].kind == E_BOTTOMLIT and _is_temporal_bottom(r.copy()):
                return r.copy()
            return v_bool(op == "==")
        var llit = e.children[0].kind == E_BOTTOMLIT
        var rlit = e.children[1].kind == E_BOTTOMLIT
        if llit and not rb:
            return v_bool(op == "!=")
        if rlit and not lb:
            return v_bool(op == "!=")
        if lb:
            return l.copy()
        if rb:
            return r.copy()
    if (
        op == "=="
        or op == "!="
        or op == "<"
        or op == ">"
        or op == "<="
        or op == ">="
        or op == "&&"
        or op == "||"
    ) and ((l.kind == K_KIND) != (r.kind == K_KIND)):
        var kv = l.copy() if l.kind == K_KIND else r.copy()
        return v_bottom(
            "non-concrete value " + describe(kv.copy()) + " in operand to " + op
        )
    elif l.kind == K_BOTTOM:
        var lres = String("")
        if e.children[0].kind == E_IDENT:
            lres = e.children[0].sval.copy()
        return _cycle_wrap(l.copy(), env.copy(), lres.copy())
    elif r.kind == K_BOTTOM:
        var rres = String("")
        if e.children[1].kind == E_IDENT:
            rres = e.children[1].sval.copy()
        return _cycle_wrap(r.copy(), env.copy(), rres.copy())
    if op == "+" and l.kind == K_STRING and r.kind == K_STRING:
        return v_string(l.s + r.s)
    if op == "+" and l.kind == K_BYTES and r.kind == K_BYTES:
        return v_bytes(l.s + r.s)
    if op == "*":
        var rep_str = String("")
        var rep_n = 0
        var is_rep = False
        if (l.kind == K_STRING or l.kind == K_BYTES) and r.kind == K_INT:
            rep_str = l.s.copy()
            rep_n = r.i
            is_rep = True
        elif l.kind == K_INT and (r.kind == K_STRING or r.kind == K_BYTES):
            rep_str = r.s.copy()
            rep_n = l.i
            is_rep = True
        if is_rep:
            if rep_n < 0:
                return v_bottom("invalid string repetition count")
            if rep_n > 1000000:
                var what = "bytes" if (
                    l.kind == K_BYTES or r.kind == K_BYTES
                ) else "string"
                return v_bottom(
                    what
                    + " multiplication count "
                    + String(rep_n)
                    + " exceeds limit of 1000000"
                )
            var acc = String("")
            for _ in range(rep_n):
                acc += rep_str
            if l.kind == K_BYTES or r.kind == K_BYTES:
                return v_bytes(acc.copy())
            return v_string(acc.copy())
    if op == "+" or op == "-" or op == "*" or op == "/" or op == "%":
        if l.kind == K_KIND and r.kind == K_KIND and l.s == r.s:
            return v_kind(l.s.copy())
        var ln = l.kind == K_INT or l.kind == K_FLOAT
        var rn = r.kind == K_INT or r.kind == K_FLOAT
        if not ln or not rn:
            if l.kind == K_BOUND:
                return _tag_if_mutual_cycle(
                    v_bottom(
                        "non-concrete value " + describe(l.copy()) + " in operand to " + op
                    ),
                    e.children[0].copy(),
                    env.copy(),
                )
            if r.kind == K_BOUND:
                return _tag_if_mutual_cycle(
                    v_bottom(
                        "non-concrete value " + describe(r.copy()) + " in operand to " + op
                    ),
                    e.children[1].copy(),
                    env.copy(),
                )
            if l.kind == K_TOP or l.kind == K_KIND:
                return _tag_if_mutual_cycle(
                    v_bottom(
                        "non-concrete value " + describe(l.copy()) + " in operand to " + op
                    ),
                    e.children[0].copy(),
                    env.copy(),
                )
            if r.kind == K_TOP or r.kind == K_KIND:
                return _tag_if_mutual_cycle(
                    v_bottom(
                        "non-concrete value " + describe(r.copy()) + " in operand to " + op
                    ),
                    e.children[1].copy(),
                    env.copy(),
                )
            return v_bottom(
                "invalid operands "
                + describe(l)
                + " and "
                + describe(r)
                + " to '"
                + op
                + "' (type "
                + kind_name(l.kind)
                + " and "
                + kind_name(r.kind)
                + ")"
            )
        if (
            (op == "+" or op == "-" or op == "*")
            and l.kind == K_INT
            and r.kind == K_INT
            and (l.s.byte_length() > 0 or r.s.byte_length() > 0)
        ):
            var res_text = _bi_op(int_text(l.copy()), int_text(r.copy()), op.copy())
            if res_text.byte_length() == 0:
                return v_bottom("failed arithmetic: exponent out of range")
            return v_bigint(res_text.copy())
        if (
            (op == "+" or op == "-" or op == "*")
            and (l.kind == K_FLOAT or r.kind == K_FLOAT)
        ):
            var dec_res = _dec_arith(l.copy(), r.copy(), op.copy())
            if dec_res[0]:
                return _num_result(dec_res[1], False)
        var lf = _float_of(l)
        var rf = _float_of(r)
        if (
            lf != lf
            or rf != rf
            or (op == "/" and lf == rf and (lf > 1e308 or lf < -1e308))
        ):
            return v_bottom("failed arithmetic: invalid operation")
        if op == "+":
            return _num_result(lf + rf, l.kind == K_INT and r.kind == K_INT)
        if op == "-":
            return _num_result(lf - rf, l.kind == K_INT and r.kind == K_INT)
        if op == "*":
            return _num_result(lf * rf, l.kind == K_INT and r.kind == K_INT)
        if op == "/":
            if rf == 0.0:
                if lf == 0.0:
                    return v_bottom("failed arithmetic: division undefined")
                return v_bottom("failed arithmetic: division by zero")
            return _num_result(lf / rf, l.kind == K_INT and r.kind == K_INT)
        # %
        if r.kind == K_INT:
            if r.i == 0:
                return v_bottom("failed arithmetic: division by zero")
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


def _incomplete_reason(v: Value) raises -> String:
    # "" if concrete-enough for ==; else Go-ish reason ("incomplete value X",
    # "field is required but not present"), or the bottom error text prefixed
    # with "bottom:" when a nested bottom exists.
    if v.kind == K_BOTTOM:
        return "bottom:" + v.err
    if v.kind == K_KIND or v.kind == K_TOP or v.kind == K_BOUND:
        return "incomplete value " + describe(v.copy())
    if v.kind == K_DISJ:
        if v.default_idx >= 0 and v.default_idx < len(v.items):
            return _incomplete_reason(v.items[v.default_idx].copy())
        return "incomplete value " + describe(v.copy())
    if v.kind == K_STRUCT:
        for req in v.required:
            var present = False
            if struct_has(v, req):
                var child = v.vals[req].copy()
                present = (
                    child.kind != K_KIND
                    and child.kind != K_TOP
                    and child.kind != K_BOUND
                    and child.kind != K_BOTTOM
                )
            if not present:
                return "field is required but not present"
        for nm in v.names:
            var r = _incomplete_reason(v.vals[nm].copy())
            if r.byte_length() > 0:
                return r.copy()
        return String("")
    if v.kind == K_LIST:
        for it in v.items:
            var r2 = _incomplete_reason(it.copy())
            if r2.byte_length() > 0:
                return r2.copy()
        return String("")
    return String("")


def _values_equal(a0: Value, b0: Value) raises -> Bool:
    var a = a0.copy()
    var b = b0.copy()
    if a.kind == K_BOTTOM or b.kind == K_BOTTOM:
        return a.kind == K_BOTTOM and b.kind == K_BOTTOM
    var anum = a.kind == K_INT or a.kind == K_FLOAT
    var bnum = b.kind == K_INT or b.kind == K_FLOAT
    if anum and bnum:
        return _float_of(a.copy()) == _float_of(b.copy())
    if a.kind != b.kind:
        return False
    if a.kind == K_STRING or a.kind == K_BYTES:
        return a.s == b.s
    if a.kind == K_BOOL:
        return a.b == b.b
    if a.kind == K_NULL:
        return True
    if a.kind == K_KIND:
        return a.s == b.s
    if a.kind == K_FUNC:
        return a.s == b.s
    if a.kind == K_TOP:
        return True
    if a.kind == K_BOUND:
        if a.s != b.s or len(a.items) != len(b.items):
            return False
        for i in range(len(a.items)):
            if not _values_equal(a.items[i].copy(), b.items[i].copy()):
                return False
        return True
    if a.kind == K_DISJ:
        if len(a.items) != len(b.items):
            return False
        for bo in b.items:
            var found = False
            for ao in a.items:
                if _values_equal(ao.copy(), bo.copy()):
                    found = True
                    break
            if not found:
                return False
        if b.default_idx >= 0:
            if a.default_idx < 0 or a.default_idx >= len(a.items):
                return False
            return _values_equal(
                a.items[a.default_idx].copy(), b.items[b.default_idx].copy()
            )
        return a.default_idx < 0
    if a.kind == K_LIST:
        var min_len = len(a.items) if len(a.items) < len(b.items) else len(b.items)
        for i in range(min_len):
            if not _values_equal(a.items[i].copy(), b.items[i].copy()):
                return False
        if len(a.items) == len(b.items):
            return True
        var shorter_open = a.open_tail if len(a.items) < len(b.items) else b.open_tail
        if not shorter_open:
            return False
        var longer = a.copy() if len(a.items) > len(b.items) else b.copy()
        var tail = tail_value(a.copy()) if len(a.items) < len(b.items) else tail_value(
            b.copy()
        )
        for i in range(min_len, len(longer.items)):
            var u = unify(longer.items[i].copy(), tail.copy())
            if u.kind == K_BOTTOM:
                return False
        return True
    if a.kind == K_STRUCT:
        if len(a.required) != len(b.required) or len(a.optional) != len(b.optional):
            return False
        var na = 0
        var nb = 0
        for nm in a.names:
            if not is_hidden_name(nm):
                na += 1
        for nm in b.names:
            if not is_hidden_name(nm):
                nb += 1
        if na != nb:
            return False
        for nm in b.names:
            if is_hidden_name(nm):
                continue
            if not struct_has(a, nm):
                return False
            if not _values_equal(a.vals[nm].copy(), b.vals[nm].copy()):
                return False
        return True
    return False


def _cmp_operand(v: Value) -> Value:
    if v.kind == K_DISJ and v.default_idx >= 0 and v.default_idx < len(v.items):
        return v.items[v.default_idx].copy()
    return v.copy()


def _eval_cmp(op: String, l0: Value, r0: Value) raises -> Value:
    var l = _cmp_operand(l0.copy())
    var r = _cmp_operand(r0.copy())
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
    if op == "==" or op == "!=":
        var lr = _incomplete_reason(l.copy())
        if lr.byte_length() > 0:
            if String(lr[byte=0:7]) == "bottom:":
                return v_bottom(
                    "invalid left-hand value to '"
                    + op
                    + "' (type "
                    + kind_name(l.kind)
                    + "): "
                    + String(lr[byte = 7 : lr.byte_length()])
                )
            return v_bottom(
                "invalid left-hand value to '"
                + op
                + "' (type "
                + kind_name(l.kind)
                + "): "
                + lr.copy()
            )
        var rr = _incomplete_reason(r.copy())
        if rr.byte_length() > 0:
            if String(rr[byte=0:7]) == "bottom:":
                return v_bottom(
                    "invalid right-hand value to '"
                    + op
                    + "' (type "
                    + kind_name(r.kind)
                    + "): "
                    + String(rr[byte = 7 : rr.byte_length()])
                )
            return v_bottom(
                "invalid right-hand value to '"
                + op
                + "' (type "
                + kind_name(r.kind)
                + "): "
                + rr.copy()
            )
        if l.kind == K_STRUCT and r.kind == K_STRUCT:
            var req_diff = len(l.required) != len(r.required) or len(l.optional) != len(
                r.optional
            )
            if req_diff:
                return v_bottom("field is required but not present")
        var eq = _values_equal(l.copy(), r.copy())
        return v_bool(eq if op == "==" else not eq)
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
        var sc = _cue_cmp(l.copy(), r.copy())
        var ok_s = False
        if op == "<":
            ok_s = sc < 0
        elif op == "<=":
            ok_s = sc <= 0
        elif op == ">":
            ok_s = sc > 0
        elif op == ">=":
            ok_s = sc >= 0
        else:
            return v_bottom("ordering comparison on strings")
        return v_bool(ok_s)
    if l.kind == K_BOOL and r.kind == K_BOOL and (op == "==" or op == "!="):
        var ok = l.b == r.b if op == "==" else l.b != r.b
        return v_bool(ok)
    return v_bottom(
        "comparison " + op + " between " + describe(l) + " and " + describe(r)
    )


def _is_placeholder(v: Value) raises -> Bool:
    # A required arc whose vertex only carries further required
    # declarations (values still top) has no materialized value yet:
    # Go reports ArcRequired at that arc, not deeper.
    if v.kind == K_TOP:
        return True
    if v.kind == K_STRUCT and len(v.names) > 0:
        for nm in v.names:
            if not _is_placeholder(v.vals[nm].copy()):
                return False
        return True
    return False


def _select(base: Value, name: String, via_literal: Bool = False) raises -> Value:
    if base.kind == K_BOTTOM:
        return base.copy()  # cycle wrap applied by caller via _eval_binary paths
    if base.kind == K_DISJ:
        # Distribute over disjuncts (Go: reference dereferences to the
        # disjunct under evaluation); unification elsewhere prunes.
        # Tag the result unresolved: if the source disjunction never
        # resolves, this selection is an incomplete error (Go adt
        # "unresolved disjunction"), unlike a declared disjunction.
        var sels = List[Value]()
        var alt_texts = List[String]()
        for alt in base.items:
            sels.append(_select(alt.copy(), name.copy(), via_literal))
            alt_texts.append(_describe_compact(alt.copy()))
        # Every disjunct selects the same value: decided regardless
        # of which arm survives (edge err1/maybe1: c.e is 2 in both
        # arms, so x: c.e is concrete and disambiguates c).
        var all_same = len(sels) > 0
        for si9 in range(1, len(sels)):
            if to_cue(sels[si9].copy()) != to_cue(sels[0].copy()):
                all_same = False
                break
        if all_same:
            return sels[0].copy()
        var rd = v_disj(sels.copy(), -1)
        rd.validators.append("__undsel__:" + _join(alt_texts.copy(), " | "))
        return rd.copy()
    if base.kind == K_STRUCT:
        if struct_has(base, "_"):
            var ev0 = struct_get(base, "_")
            if ev0.kind == K_BOTTOM:
                return ev0.copy()
        if name in base.optional and not _is_present_field(base.copy(), name.copy()):
            if via_literal:
                return v_bottom("optional field: " + name)
            return v_bottom("cannot reference optional field: " + name)
        if (
            name in base.required
            and struct_has(base, name)
            and not _is_present_field(base.copy(), name.copy())
        ):
            var rv = struct_get(base, name.copy())
            if not _is_placeholder(rv.copy()):
                return v_bottom("required field missing: " + name)
            if _is_placeholder(rv.copy()):
                # First traversal of a required placeholder arc tags the
                # value; selecting through it errors at the deeper arc
                # (Go ArcRequired surfaces at the first forced arc).
                var base_marked = False
                for tg in base.validators:
                    if tg.startswith("__reqmissing__:"):
                        base_marked = True
                        break
                if base_marked:
                    return v_bottom("required field missing: " + name)
                var tagged = rv.copy()
                tagged.validators.append("__reqmissing__:" + name.copy())
                return tagged.copy()
        if struct_has(base, name):
            return struct_get(base, name)
        return v_bottom("undefined field: " + name)
    return v_bottom("undefined field: " + name)


def _index(mut base: Value, idx: Value) raises -> Value:
    if base.kind == K_BOTTOM:
        return base.copy()
    if idx.kind == K_BOTTOM:
        return idx.copy()
    if idx.kind == K_KIND and (idx.s == "string" or idx.s == "int"):
        return v_bottom(
            "invalid non-ground value " + idx.s.copy() + " (must be concrete " + idx.s + ")"
        )
    if base.kind == K_STRUCT and idx.kind == K_INT and len(base.embed_vals) == 1:
        var eb = base.embed_vals[0].copy()
        return _index(eb, idx.copy())
    if base.kind == K_DISJ:
        var di = base.default_idx
        if di < 0 and len(base.items) > 0:
            di = 0
        if di >= 0 and di < len(base.items):
            var chosen = base.items[di].copy()
            return _index(chosen, idx.copy())
        return v_bottom("index on disjunction " + describe(base.copy()))
    if base.kind == K_STRUCT and idx.kind == K_STRING:
        if struct_has(base.copy(), "_"):
            var ev_i = struct_get(base.copy(), "_")
            if ev_i.kind == K_BOTTOM:
                return ev_i.copy()
        # Index access sees regular fields only; definitions and
        # hidden fields are undefined via index (select still works).
        # Quoted regular labels ("#Foo") are encoded distinctly.
        var enc_name = encode_regular_name(idx.s.copy())
        if enc_name != idx.s and struct_has(base, enc_name.copy()):
            if enc_name in base.optional and enc_name not in base.present_fields:
                return v_bottom("cannot reference optional field: " + idx.s)
            return struct_get(base, enc_name.copy())
        if is_hidden_name(idx.s.copy()):
            return v_bottom('undefined field: "' + idx.s + '"')
        if struct_has(base, idx.s):
            if idx.s in base.optional and idx.s not in base.present_fields:
                return v_bottom("cannot reference optional field: " + idx.s)
            return struct_get(base, idx.s.copy())
        return v_bottom("undefined field: " + idx.s)
    if base.kind == K_LIST and idx.kind == K_STRING:
        return v_bottom('undefined field: "' + idx.s + '"')
    if base.kind != K_LIST:
        if idx.kind == K_INT:
            if base.kind == K_STRUCT:
                return v_bottom(
                    "invalid index " + String(idx.i) + " (found struct, want list)"
                )
            return v_bottom(
                "invalid operand "
                + describe(base.copy())
                + " (found "
                + kind_name(base.kind)
                + ", want list or struct)"
            )
        return v_bottom("index on non-list " + describe(base.copy()))
    if idx.kind != K_INT:
        return v_bottom(
            "invalid index "
            + describe(idx.copy())
            + " (invalid type "
            + kind_name(idx.kind)
            + ")"
        )
    if idx.i < 0:
        return v_bottom(
            "invalid index " + String(idx.i) + " (index must be non-negative)"
        )
    if idx.i >= len(base.items):
        if base.open_tail:
            return tail_value(base.copy())
        return v_bottom(
            "index out of range ["
            + String(idx.i)
            + "] with length "
            + String(len(base.items))
        )
    return base.items[idx.i].copy()


def _close_top(v: Value) raises -> Value:
    # close(): closes one level only (structs and lists); nested
    # structs keep their own closedness. Definitions and __closeAll
    # close deep via _close_deep.
    var out = v.copy()
    if out.kind == K_STRUCT:
        if not out.closed:
            for pi in range(len(out.pat_closed)):
                out.pat_closed[pi] = True
        out.closed = True
        out.deep_closed = False
        return out.copy()
    if out.kind == K_LIST:
        out.open_tail = False
        return out.copy()
    return _close_deep(out.copy())


def _close_deep(v: Value, force: Bool = False, depth: Int = 0) raises -> Value:
    if depth > 100:
        return v_bottom("structural cycle detected")
    if depth == 0 and _node_count_over(v.copy(), 2000):
        return v_bottom("structural cycle detected")
    var out = v.copy()
    if out.kind == K_STRUCT and (force or not out.open_tail):
        if not out.closed:
            for pi in range(len(out.pat_closed)):
                out.pat_closed[pi] = True
        out.closed = True
        out.deep_closed = True
        if force:
            out.open_tail = False
        for nm in out.names:
            out.vals[nm] = _close_deep(out.vals[nm].copy(), force, depth + 1)
        var kept_names = List[String]()
        var kept_vals = Dict[String, Value]()
        var kept_opt = List[String]()
        var kept_present = List[String]()
        for nm in out.names:
            var fv = out.vals[nm].copy()
            if nm in out.optional and fv.kind == K_BOTTOM:
                continue
            kept_names.append(nm.copy())
            kept_vals[nm] = fv.copy()
        for onm in out.optional:
            if onm in kept_names:
                kept_opt.append(onm.copy())
        for pnm in out.present_fields:
            if pnm in kept_names:
                kept_present.append(pnm.copy())
        out.names = kept_names.copy()
        out.vals = kept_vals.copy()
        out.optional = kept_opt.copy()
        out.present_fields = kept_present.copy()
    elif out.kind == K_LIST:
        for i in range(len(out.items)):
            out.items[i] = _close_deep(out.items[i].copy(), force, depth + 1)
    elif out.kind == K_DISJ:
        for i in range(len(out.items)):
            out.items[i] = _close_deep(out.items[i].copy(), force, depth + 1)
    return out.copy()


def _open_deep(v: Value, depth: Int = 0) raises -> Value:
    if depth > 100:
        return v_bottom("structural cycle detected")
    var out = v.copy()
    if out.kind == K_STRUCT:
        out.closed = False
        out.deep_closed = False
        for pi in range(len(out.pat_closed)):
            out.pat_closed[pi] = False
        for nm in out.names:
            out.vals[nm] = _open_deep(out.vals[nm].copy(), depth + 1)
    elif out.kind == K_LIST:
        for i in range(len(out.items)):
            out.items[i] = _open_deep(out.items[i].copy(), depth + 1)
    elif out.kind == K_DISJ:
        for i in range(len(out.items)):
            out.items[i] = _open_deep(out.items[i].copy(), depth + 1)
    return out.copy()


def _regex_search(pattern: String, text: String) -> Bool:
    var re = Regex(pattern.copy())
    if re.error.byte_length() > 0:
        return False
    return re.search(text.copy())


def _collect_errs(v: Value, mut out: List[Value]) raises:
    out.append(v.copy())
    if v.kind == K_STRUCT:
        for nm in v.names:
            _collect_errs(v.vals[nm].copy(), out)
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            _collect_errs(it.copy(), out)


def _barg(e: Expr, idx: Int, env: Env) raises -> Value:
    var v = eval_expr(e.args[idx].copy(), env.copy())
    if v.kind == K_DISJ and v.default_idx >= 0 and v.default_idx < len(v.items):
        return _barg_from(v.items[v.default_idx].copy())
    return v.copy()


def _barg_from(v: Value) -> Value:
    if v.kind == K_DISJ and v.default_idx >= 0 and v.default_idx < len(v.items):
        return _barg_from(v.items[v.default_idx].copy())
    return v.copy()


def _is_present_field(st: Value, name: String) -> Bool:
    return name in st.present_fields


def _eval_exists(
    e0: Expr, env: Env, name: String = "exists"
) raises -> Value:
    var err_arg = (
        name.copy()
        + ": argument must be a field reference, selector, or index expression"
    )
    var step_names = List[String]()
    var step_is_idx = List[Bool]()
    var step_ints = List[Int]()
    var cur_e = e0.copy()
    while cur_e.kind == E_SELECT or cur_e.kind == E_INDEX:
        if cur_e.kind == E_SELECT:
            step_names.insert(0, cur_e.sval.copy())
            step_is_idx.insert(0, False)
            step_ints.insert(0, -1)
            cur_e = cur_e.children[0].copy()
        else:
            var idxv = eval_expr(cur_e.children[1].copy(), env)
            if idxv.kind == K_INT:
                step_names.insert(0, String(""))
                step_is_idx.insert(0, True)
                step_ints.insert(0, idxv.i)
            elif idxv.kind == K_STRING:
                step_names.insert(0, idxv.s.copy())
                step_is_idx.insert(0, False)
                step_ints.insert(0, -1)
            else:
                return v_bottom(err_arg)
            cur_e = cur_e.children[0].copy()
    var cur = v_top()
    var self_ctx = False
    if cur_e.kind == E_IDENT:
        var nm0 = cur_e.sval.copy()
        var found_scope = -1
        var i2 = len(env) - 1
        while i2 >= 0:
            if nm0 in env[i2]:
                found_scope = i2
                break
            i2 -= 1
        if found_scope < 0:
            return v_bottom("undefined identifier: " + nm0.copy())
        if "self" in env[found_scope] and env[found_scope]["self"].kind == K_STRUCT:
            var selfv = env[found_scope]["self"].copy()
            if nm0 in selfv.names or nm0 in selfv.optional or nm0 in selfv.required:
                step_names.insert(0, nm0.copy())
                step_is_idx.insert(0, False)
                step_ints.insert(0, -1)
                cur = selfv.copy()
                self_ctx = True
        if not self_ctx:
            cur = env[found_scope][nm0].copy()
            if len(step_names) == 0:
                # Bare value variable (let/comprehension clause):
                # not a field reference (Go checkExists).
                return v_bottom(err_arg)
    else:
        # Non-ident subject (close({...}), s & t, ...): evaluate
        # it and navigate the steps over the value; with no
        # steps the argument is not a field reference.
        cur = eval_expr(cur_e.copy(), env)
        if cur.kind == K_BOTTOM:
            return cur.copy()
        if len(step_names) == 0:
            return v_bottom(err_arg)
    if cur.kind == K_DISJ:
        if cur.default_idx < 0:
            # Undefaulted disjunction: the field set is
            # undetermined (Go checkExists: incomplete error).
            return v_bottom(name.copy() + ": unresolved disjunction")
        cur = _barg_from(cur.copy())
    for si in range(len(step_names)):
        var final = si == len(step_names) - 1
        var sname = step_names[si].copy()
        var is_idx = step_is_idx[si]
        var ival = step_ints[si]
        if cur.kind == K_DISJ:
            if cur.default_idx < 0:
                return v_bottom(name.copy() + ": unresolved disjunction")
            cur = _barg_from(cur.copy())
        if cur.kind == K_BOTTOM:
            # Unresolved intermediate (fixpoint temporal or real error):
            # propagate so guards defer/fail like the operand itself.
            return cur.copy()
        if is_idx:
            if cur.kind == K_LIST:
                if ival >= 0 and ival < len(cur.items):
                    cur = cur.items[ival].copy()
                    continue
                if cur.open_tail:
                    return v_bool(False)
                return v_bottom(
                    name.copy() + ": index " + String(ival) + " out of range"
                )
            if cur.kind == K_STRUCT:
                return v_bottom(
                    name.copy()
                    + ": invalid index "
                    + String(ival)
                    + " (found struct, want list)"
                )
            return v_bottom(name.copy() + ": cannot index non-struct/list value")
        # field step
        if cur.kind == K_TOP:
            return v_bool(False)
        if cur.kind == K_KIND and cur.s == "struct":
            return v_bool(False)
        if cur.kind == K_LIST:
            # Hidden/definition labels are members of a list;
            # a regular label on a list is an invalid field (Go
            # ResolveExists kind taxonomy).
            if _is_present_field(cur.copy(), sname):
                cur = cur.vals[sname].copy()
                continue
            if (
                sname.byte_length() > 0
                and (
                    String(sname[byte=0:1]) == "_"
                    or String(sname[byte=0:1]) == "#"
                )
            ):
                if final:
                    return v_bool(False)
                return v_bottom("undefined field: " + sname.copy())
            return v_bottom(
                name.copy()
                + ": invalid field "
                + sname.copy()
                + " (found list, want struct)"
            )
        if cur.kind != K_STRUCT:
            return v_bottom(
                name.copy()
                + ": value of type "
                + kind_name(cur.kind)
                + " can never have members"
            )
        if _is_present_field(cur.copy(), sname):
            cur = cur.vals[sname].copy()
            continue
        var in_opt = sname in cur.optional
        var in_req = sname in cur.required
        if in_opt and sname not in cur.present_fields:
            if final:
                return v_bool(False)
            return v_bottom("cannot reference optional field: " + sname.copy())
        if in_req and sname not in cur.present_fields:
            if final:
                return v_bool(False)
            return v_bottom("undefined field: " + sname.copy())
        if sname in cur.vals and not in_opt and not in_req:
            # declared field not tracked in present_fields (e.g. from
            # comprehensions over older paths): treat as present
            cur = cur.vals[sname].copy()
            continue
        var admitted = False
        for pl in cur.pat_labels:
            if pattern_matches(pl.copy(), sname):
                admitted = True
                break
        if admitted or cur.open_tail:
            if final:
                return v_bool(False)
            cur = v_top()
            continue
        if cur.closed:
            return v_bottom(
                name.copy()
                + ": field "
                + sname.copy()
                + " not allowed by closed struct"
            )
        if final:
            return v_bool(False)
        return v_bottom("undefined field: " + sname.copy())
    return v_bool(True)


def _reclose_apply(v: Value, strength: Int) raises -> Value:
    if strength == 0:
        return v.copy()
    if v.kind == K_STRUCT:
        if strength == 2:
            return _close_deep(v.copy())
        var out = v.copy()
        if not out.closed:
            for pi in range(len(out.pat_closed)):
                out.pat_closed[pi] = True
        out.closed = True
        return out.copy()
    if v.kind == K_LIST:
        var lout = v.copy()
        for i in range(len(lout.items)):
            lout.items[i] = _reclose_apply(lout.items[i].copy(), strength)
        return lout.copy()
    return v.copy()


def _exp_on(e: Expr, name: String) -> Bool:
    var padded = " " + e.file_exp.copy() + " "
    return padded.find(" " + name + " ") is not None


def _divmod_int(name: String, a: Value, b: Value) -> Value:
    if a.kind != K_INT:
        return v_bottom(
            "cannot use "
            + describe(a.copy())
            + " (type "
            + kind_name(a.kind)
            + ") as int in argument 1 to "
            + name
        )
    if b.kind != K_INT:
        return v_bottom(
            "cannot use "
            + describe(b.copy())
            + " (type "
            + kind_name(b.kind)
            + ") as int in argument 2 to "
            + name
        )
    if b.i == 0:
        return v_bottom("division by zero")
    var qt = a.i // b.i
    if a.i % b.i != 0 and ((a.i < 0) != (b.i < 0)):
        qt += 1
    if name == "quo":
        return v_int(qt)
    if name == "rem":
        return v_int(a.i - qt * b.i)
    var qe = qt
    var re_ = a.i - qe * b.i
    if re_ < 0:
        qe = qe - 1 if b.i > 0 else qe + 1
    if name == "div":
        return v_int(qe)
    return v_int(a.i - qe * b.i)


def _find_less_expr(st_expr: Expr) -> Expr:
    var out = expr_null()
    if st_expr.kind == E_STRUCT:
        for f in st_expr.fields:
            if f.kind == F_FIELD and f.name == "less":
                return f.value.copy()
    return out.copy()


def _eval_list_sort(e: Expr, env: Env) raises -> Value:
    # list.Sort(list, cmp): cmp is a struct {x, y, less} evaluated per
    # pair with x/y bound to the elements (Go pkg/list semantics).
    if len(e.args) != 2:
        return v_bottom("error in call to list.Sort: expects 2 arguments")
    var lv = eval_expr(e.args[0].copy(), env.copy())
    if lv.kind == K_BOTTOM:
        return _cycle_wrap(lv.copy(), env.copy())
    if lv.kind == K_DISJ:
        lv = _barg_from(lv.copy())
    if lv.kind != K_LIST:
        return v_bottom("error in call to list.Sort: first argument must be a list")
    var cmp_expr = e.args[1].copy()
    var less_e = _find_less_expr(cmp_expr.copy())
    var cmp_val = v_top()
    if less_e.kind == E_NULL:
        cmp_val = eval_expr(cmp_expr.copy(), env.copy())
        if cmp_val.kind == K_BOTTOM:
            return _cycle_wrap(cmp_val.copy(), env.copy())
        if cmp_val.kind == K_STRUCT and len(cmp_val.src_exprs) > 0:
            less_e = _find_less_expr(cmp_val.src_exprs[0].expr())
    if less_e.kind == E_NULL:
        return v_bottom("error in call to list.Sort: comparator has no less field")
    var items = lv.items.copy()
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            var sc = Dict[String, Value]()
            sc["x"] = items[j].copy()
            sc["y"] = items[i].copy()
            var _sch = sc.copy()
            var _evo = env.copy()
            var env2 = _env_with(_evo, sc)
            if cmp_val.kind == K_STRUCT:
                var _sc0 = _struct_scope(cmp_val.copy(), Dict[String, Value]())
                var _evo2 = env.copy()
                env2 = _env_with(_evo2, _sc0)
                env2 = _env_with(env2, _sch)
            var r = eval_expr(less_e.copy(), env2.copy())
            if r.kind == K_BOTTOM:
                return v_bottom("error in call to list.Sort: " + r.err.copy())
            if r.kind == K_DISJ:
                r = _barg_from(r.copy())
            if r.kind == K_BOOL and r.b:
                var tmp = items[i].copy()
                items[i] = items[j].copy()
                items[j] = tmp.copy()
            elif r.kind != K_BOOL:
                return v_bottom(
                    "error in call to list.Sort: less must return bool"
                )
    var out = v_list(items.copy())
    out.open_tail = lv.open_tail
    return out.copy()



def _select_base_in_struct_scope(root_e: Expr, env: Env) raises -> Bool:
    # Pending-field deferral applies only to bases resolved in a
    # struct scope (fixpoint snapshots); stable import-scope values
    # (e.g. list.max on the stdlib package) error permanently.
    if root_e.kind != E_IDENT:
        return False
    var i = len(env) - 1
    while i >= 0:
        if root_e.sval in env[i]:
            return "self" in env[i]
        i -= 1
    return False


def _count_check(boundv: Value, cnt: Int, fname: String) -> Value:
    # Shared countN/existsN bound check: v_bool(True) when cnt
    # satisfies the bound, else the Go-worded bottom.
    if boundv.kind == K_BOTTOM:
        return boundv.copy()
    var okc = False
    var exp = describe(boundv.copy())
    if boundv.kind == K_INT:
        okc = cnt == boundv.i
        exp = String(boundv.i)
    elif boundv.kind == K_BOUND and len(boundv.items) > 0:
        if boundv.s == "&":
            okc = True
            for sub_b in boundv.items:
                var st_b = sub_b.items[0].copy()
                var tv_b = st_b.i if st_b.kind == K_INT else Int(st_b.f)
                if sub_b.s == ">=":
                    okc = okc and cnt >= tv_b
                elif sub_b.s == "<=":
                    okc = okc and cnt <= tv_b
                elif sub_b.s == ">":
                    okc = okc and cnt > tv_b
                elif sub_b.s == "<":
                    okc = okc and cnt < tv_b
                elif sub_b.s == "==":
                    okc = okc and cnt == tv_b
        else:
            var tgt = boundv.items[0].copy()
            var tv = tgt.i if tgt.kind == K_INT else Int(tgt.f)
            if boundv.s == ">=":
                okc = cnt >= tv
            elif boundv.s == "<=":
                okc = cnt <= tv
            elif boundv.s == ">":
                okc = cnt > tv
            elif boundv.s == "<":
                okc = cnt < tv
            elif boundv.s == "==":
                okc = cnt == tv
    elif boundv.kind == K_DISJ:
        # Compound bound (1 | 2): satisfied iff some arm is.
        for arm_b in boundv.items:
            if _count_check(arm_b.copy(), cnt, fname.copy()).kind != K_BOTTOM:
                okc = True
                break
    else:
        return v_bottom(
            "cannot use "
            + describe(boundv.copy())
            + " (type "
            + kind_name(boundv.kind)
            + ") as int in argument 1 to "
            + fname.copy()
        )
    if okc:
        return v_bool(True)
    return v_bottom(
        fname.copy() + ": " + String(cnt) + " matched, expected " + exp.copy()
    )


def _eval_call(e: Expr, env: Env) raises -> Value:
    var name = e.sval
    if name.byte_length() > 0:
        var lv0 = lookup(name.copy(), env.copy())
        if lv0.kind == K_FUNC and lv0.s != name:
            var fargs0 = List[Value]()
            for aexpr0 in e.args:
                var av0 = eval_expr(aexpr0.copy(), env.copy())
                if av0.kind == K_BOTTOM:
                    return _cycle_wrap(av0.copy(), env.copy())
                if av0.kind == K_TOP:
                    var anm0 = "_"
                    if aexpr0.kind == E_IDENT:
                        anm0 = aexpr0.sval.copy()
                    return v_bottom("undefined identifier: " + anm0.copy())
                fargs0.append(_barg_from(av0.copy()))
            var fake = e.copy()
            fake.sval = lv0.s.copy()
            if lv0.s == "len":
                var lvres = _eval_call(fake.copy(), env.copy())
                return lvres.copy()
            return eval_stdlib_func(lv0.s.copy(), fargs0.copy(), e.file_exp.copy())
    if name.byte_length() == 0:
        var callee = eval_expr(e.children[0].copy(), env.copy())
        if callee.kind == K_BOTTOM:
            return _cycle_wrap(callee.copy(), env.copy())
        if callee.kind != K_FUNC:
            return v_bottom(
                "cannot call non-function "
                + describe(callee.copy())
                + " (type "
                + kind_name(callee.kind)
                + ")"
            )
        if callee.s == "list.Sort":
            return _eval_list_sort(e.copy(), env.copy())
        if callee.s == "error" and len(e.args) == 1:
            if _error_arg_needs_defer(e.args[0].copy(), env.copy()):
                return _defer_error_call(e.copy())
            return _materialize_error_call(e.copy(), env.copy())
        var fargs = List[Value]()
        for aexpr in e.args:
            var av = eval_expr(aexpr.copy(), env.copy())
            if av.kind == K_BOTTOM:
                return _cycle_wrap(av.copy(), env.copy())
            if av.kind == K_TOP:
                var anm = "_"
                if aexpr.kind == E_IDENT:
                    anm = aexpr.sval.copy()
                return v_bottom("undefined identifier: " + anm.copy())
            fargs.append(_barg_from(av.copy()))
        if (
            callee.s == "net.IPv4" or callee.s == "net.IPv6" or callee.s == "net.IP"
        ) and len(fargs) == 1:
            return _validator_call_bool(callee.s.copy(), fargs[0].copy())
        if _is_callable_builtin(callee.s.copy()):
            var fake2 = e.copy()
            fake2.sval = callee.s.copy()
            return _eval_call(fake2.copy(), env.copy()).copy()
        return eval_stdlib_func(callee.s.copy(), fargs.copy(), e.file_exp.copy())
    if name == "error":
        if len(e.args) != 1:
            return v_bottom("error expects 1 argument")
        var aexpr0 = e.args[0].copy()
        if _error_arg_needs_defer(aexpr0.copy(), env.copy()):
            return _defer_error_call(e.copy())
        return _materialize_error_call(e.copy(), env.copy())
    if name == "__test_experiment":
        if not _exp_on(e.copy(), "testing"):
            return v_bottom(
                "error in call to testExperiment: testing experiment disabled"
            )
        if len(e.args) != 1:
            return v_bottom(
                "error in call to testExperiment: wrong number of arguments"
            )
        return eval_expr(e.args[0].copy(), env.copy())
    if name == "__reclose":
        if not _exp_on(e.copy(), "explicitopen"):
            return v_bottom(
                "error in call to __reclose: __reclose may only be used when"
                " explicitopen is enabled"
            )
        if len(e.args) != 1:
            return v_bottom("error in call to __reclose: wrong number of arguments")
        var aexpr = e.args[0].copy()
        var lit_fields = List[Field]()
        var lit_ok = True
        if aexpr.kind == E_STRUCT:
            lit_fields = aexpr.fields.copy()
        elif (
            aexpr.kind == E_CALL
            and aexpr.sval == "close"
            and len(aexpr.args) == 1
            and aexpr.args[0].kind == E_STRUCT
        ):
            lit_fields = aexpr.args[0].fields.copy()
        else:
            lit_ok = False
        if not lit_ok:
            return v_bottom(
                "error in call to __reclose: argument must be a struct literal"
            )
        var strength = 0
        var stack = List[Field]()
        for lf in lit_fields:
            stack.append(lf.copy())
        while len(stack) > 0:
            var curf = stack.pop()
            if (
                curf.kind == F_EMBED
                and curf.value.kind == E_ELLIPSIS
                and len(curf.value.children) > 0
            ):
                var sv = eval_expr(curf.value.children[0].copy(), env.copy())
                if sv.kind == K_STRUCT and sv.deep_closed:
                    strength = 2
                elif sv.kind == K_STRUCT and sv.closed and strength < 1:
                    strength = 1
            elif curf.kind == F_IF:
                for bf in curf.value.fields:
                    stack.append(bf.copy())
            elif curf.kind == F_FIELD and curf.value.kind == E_STRUCT:
                for bf2 in curf.value.fields:
                    stack.append(bf2.copy())
        var rv = eval_expr(aexpr.copy(), env.copy())
        if rv.kind == K_DISJ:
            var opts9 = List[Value]()
            for o9 in rv.items:
                opts9.append(_reclose_apply(o9.copy(), strength))
            return v_disj(opts9.copy(), rv.default_idx).copy()
        return _reclose_apply(rv.copy(), strength).copy()
    if name == "__closeAll":
        if not _exp_on(e.copy(), "explicitopen"):
            return v_bottom(
                "error in call to __closeAll: __closeAll may only be used when"
                " explicitopen is enabled"
            )
        if len(e.args) != 1:
            return v_bottom("error in call to __closeAll: wrong number of arguments")
        if e.args[0].kind != E_STRUCT and e.args[0].kind != E_LIST:
            return v_bottom(
                "error in call to __closeAll: argument must be a struct or list literal"
            )
        var av2 = eval_expr(e.args[0].copy(), env.copy())
        if av2.kind == K_BOTTOM:
            return av2.copy()
        if av2.kind == K_DISJ:
            var opts2 = List[Value]()
            for o2 in av2.items:
                opts2.append(_close_deep(o2.copy(), True))
            return v_disj(opts2.copy(), av2.default_idx)
        var ca_out = _close_deep(av2.copy(), True)
        if ca_out.kind == K_STRUCT and len(ca_out.src_exprs) == 0:
            ca_out.src_exprs.append(SrcExpr(e.copy()))
        return ca_out.copy()
    if name == "close":
        if len(e.args) != 1:
            return v_bottom("close expects 1 argument")
        # Go: a nested close or computed argument was finalized as
        # its own vertex; outer prev seeds must not re-open its
        # guards (issue4535 nested/expression). Literal/reference
        # arguments keep seeds and re-specialize.
        var close_env = env.copy()
        if not _close_arg_keeps_seeds(e.args[0].copy()):
            var stripped = Env()
            for layer_c in close_env:
                var nl = Dict[String, Value]()
                for kk2 in layer_c.keys():
                    if kk2 != "__cue_prev__" and kk2 != "__cue_prev_field__":
                        nl[kk2] = layer_c[kk2].copy()
                stripped.append(nl.copy())
            close_env = stripped.copy()
        var cv_raw = eval_expr(e.args[0].copy(), close_env.copy())
        if cv_raw.kind == K_BOTTOM:
            return cv_raw.copy()
        if cv_raw.kind == K_DISJ:
            var opts = List[Value]()
            for o in cv_raw.items:
                opts.append(_close_top(o.copy()))
            return v_disj(opts.copy(), cv_raw.default_idx)
        var ct_out = _close_top(cv_raw.copy())
        if ct_out.kind == K_STRUCT and len(ct_out.src_exprs) == 0:
            ct_out.src_exprs.append(SrcExpr(e.copy()))
        return ct_out.copy()
    if name == "and":
        if len(e.args) != 1:
            return v_bottom("and expects 1 argument")
        var lv = _barg(e.copy(), 0, env.copy())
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
        var lv2 = _barg(e.copy(), 0, env.copy())
        if lv2.kind != K_LIST or len(lv2.items) == 0:
            return v_bottom("error in call to or: empty list in call to or")
        var uniq = List[Value]()
        for item in lv2.items:
            var dup = False
            for u in uniq:
                if to_cue(u.copy()) == to_cue(item.copy()):
                    dup = True
                    break
            if not dup:
                uniq.append(item.copy())
        var acc2 = uniq[0].copy()
        for i in range(1, len(uniq)):
            acc2 = _merge_disj(acc2.copy(), uniq[i].copy(), env.copy())
        return acc2.copy()
    if name == "not":
        if len(e.args) != 1:
            return v_bottom("not expects 1 argument")
        var nv = _barg(e.copy(), 0, env.copy())
        if nv.kind == K_BOOL:
            return v_bool(not nv.b)
        return v_bottom("not expects a bool, got " + describe(nv.copy()))
    if name == "div" or name == "mod" or name == "quo" or name == "rem":
        if len(e.args) != 2:
            return v_bottom(name + " expects 2 arguments")
        var a = _barg(e.copy(), 0, env.copy())
        var b = _barg(e.copy(), 1, env.copy())
        if a.kind == K_BOTTOM:
            return a.copy()
        if b.kind == K_BOTTOM:
            return b.copy()
        if a.kind == K_DISJ or b.kind == K_DISJ:
            var a_items = List[Value]()
            if a.kind == K_DISJ:
                for ai3 in a.items:
                    a_items.append(ai3.copy())
            else:
                a_items.append(a.copy())
            var b_items = List[Value]()
            if b.kind == K_DISJ:
                for bi3 in b.items:
                    b_items.append(bi3.copy())
            else:
                b_items.append(b.copy())
            var dres = List[Value]()
            for ai4 in a_items:
                for bi4 in b_items:
                    dres.append(_divmod_int(name.copy(), ai4.copy(), bi4.copy()))
            return v_disj(dres.copy(), -1).copy()
        if True:
            if a.kind != K_INT:
                return v_bottom(
                    "cannot use "
                    + describe(a.copy())
                    + " (type "
                    + kind_name(a.kind)
                    + ") as int in argument 1 to "
                    + name
                )
            if b.kind != K_INT:
                return v_bottom(
                    "cannot use "
                    + describe(b.copy())
                    + " (type "
                    + kind_name(b.kind)
                    + ") as int in argument 2 to "
                    + name
                )
            if b.i == 0:
                return v_bottom("division by zero")
            var qt = a.i // b.i
            if a.i % b.i != 0 and ((a.i < 0) != (b.i < 0)):
                qt += 1
            if name == "quo":
                return v_int(qt)
            if name == "rem":
                return v_int(a.i - qt * b.i)
            var qe = qt
            var re_ = a.i - qe * b.i
            if re_ < 0:
                qe = qe - 1 if b.i > 0 else qe + 1
            if name == "div":
                return v_int(qe)
            return v_int(a.i - qe * b.i)
        var anum = a.kind == K_INT or a.kind == K_FLOAT
        var bnum = b.kind == K_INT or b.kind == K_FLOAT
        if not anum or not bnum:
            return v_bottom(name + " on non-numeric operands")
        var bf = _float_of(b.copy())
        if bf == 0.0:
            return v_bottom("division by zero")
        var af2 = _float_of(a.copy())
        var qq = af2 / bf
        var iq = Int(qq) if qq >= 0 else -Int(-qq)
        if a.kind == K_INT and b.kind == K_INT:
            var qi = a.i // b.i
            if a.i % b.i != 0 and ((a.i < 0) != (b.i < 0)):
                qi += 1
            if name == "quo":
                return v_int(qi)
            return v_int(a.i - qi * b.i)
        if name == "quo":
            return v_float(Float64(iq))
        return v_float(af2 - Float64(iq) * bf)
    if name == "exists":
        if len(e.args) != 1:
            return v_bottom("exists expects 1 argument")
        return _eval_exists(e.args[0].copy(), env)
    if name == "countN":
        if len(e.args) != 2:
            return v_bottom("countN expects 2 arguments")
        var boundv = eval_expr(e.args[0].copy(), env.copy())
        var listv = eval_expr(e.args[1].copy(), env.copy())
        if listv.kind == K_BOTTOM:
            return listv.copy()
        if listv.kind == K_DISJ:
            # Defaulted list disjunction reads as its default;
            # undefaulted is an unformed (incomplete) list (Go
            # countN: ConcreteDefault).
            if listv.default_idx < 0:
                return v_bottom(
                    "countN: second argument is not a resolved list"
                )
            listv = _barg_from(listv.copy())
        if listv.kind != K_LIST:
            return v_bottom(
                "countN: second argument must be a list, found "
                + kind_name(listv.kind)
            )
        var cnt = 0
        var elem_bools = List[Value]()
        for ei in range(len(listv.items)):
            var itv = _barg_from(listv.items[ei].copy())
            if itv.kind == K_BOTTOM:
                return itv.copy()
            if itv.kind == K_BOOL:
                elem_bools.append(itv.copy())
                if itv.b:
                    cnt += 1
                continue
            if itv.kind == K_KIND and itv.s == "bool":
                return v_bottom(
                    "countN: element "
                    + String(ei)
                    + " is not a concrete boolean"
                )
            return v_bottom(
                "countN: element must be a boolean, found "
                + kind_name(itv.kind)
            )
        # Self-less validator (Go compile/reflect countN): the
        # satisfied form is a validator conjunct, not boolean
        # true, so `countN(...) & 5` validates 5 instead of
        # conflicting true and 5. Bound-type errors stay eager.
        if boundv.kind == K_BOTTOM:
            return boundv.copy()
        if boundv.kind == K_DISJ:
            var disj_ok = True
            for arm_d in boundv.items:
                if arm_d.kind != K_INT and arm_d.kind != K_BOUND:
                    disj_ok = False
                    break
            if not disj_ok:
                return _count_check(boundv.copy(), cnt, "countN")
        elif boundv.kind != K_INT and boundv.kind != K_BOUND:
            return _count_check(boundv.copy(), cnt, "countN")
        var cnf = v_func("countN")
        cnf.items.append(boundv.copy())
        for eb in elem_bools:
            cnf.items.append(eb.copy())
        return cnf.copy()
    if name == "existsN":
        if len(e.args) < 1:
            return v_bottom("existsN expects at least 1 argument")
        var boundv3 = eval_expr(e.args[0].copy(), env)
        var ref_bools = List[Value]()
        for ri3 in range(1, len(e.args)):
            var rv3 = _eval_exists(e.args[ri3].copy(), env, "existsN")
            if rv3.kind == K_BOTTOM:
                return rv3.copy()
            ref_bools.append(
                v_bool(rv3.kind == K_BOOL and rv3.b)
            )
        # Self-less validator (Go compile/reflect existsN), like
        # countN above: satisfied form validates its conjunct
        # partner instead of conflicting `true & 5`.
        if boundv3.kind == K_BOTTOM:
            return boundv3.copy()
        if boundv3.kind == K_DISJ:
            var disj_ok3 = True
            for arm_d3 in boundv3.items:
                if arm_d3.kind != K_INT and arm_d3.kind != K_BOUND:
                    disj_ok3 = False
                    break
            if not disj_ok3:
                return _count_check(boundv3.copy(), 0, "existsN")
        elif boundv3.kind != K_INT and boundv3.kind != K_BOUND:
            return _count_check(boundv3.copy(), 0, "existsN")
        var enf = v_func("existsN")
        enf.items.append(boundv3.copy())
        for rb in ref_bools:
            enf.items.append(rb.copy())
        return enf.copy()
    if name == "matchIf":
        if len(e.args) < 2:
            return v_bottom("matchIf expects at least 2 arguments")
        var mif = v_func("matchIf")
        for ai in range(len(e.args)):
            var av5 = eval_expr(e.args[ai].copy(), env.copy())
            if av5.kind == K_BOTTOM:
                return av5.copy()
            # Incomplete-bound patterns keep their bottom (see
            # matchN construction above).
            var ibb5 = _incomplete_bound_bottom(
                e.args[ai].copy(), env.copy()
            )
            if ibb5.kind == K_BOTTOM:
                av5 = ibb5.copy()
            mif.items.append(av5.copy())
        return mif.copy()
    if name == "matchN":
        if len(e.args) != 2:
            return v_bottom("matchN expects 2 arguments")
        var nv4 = eval_expr(e.args[0].copy(), env.copy())
        var schemas = eval_expr(e.args[1].copy(), env.copy())
        if nv4.kind == K_BOTTOM:
            return nv4.copy()
        if schemas.kind == K_BOTTOM:
            return schemas.copy()
        if schemas.kind != K_LIST:
            return v_bottom(
                "invalid argument (does not satisfy matchN): matchN expects (int, list)"
            )
        # Patterns containing bounds over non-concrete operands
        # keep their temporal bottom (see _incomplete_bound_bottom).
        if e.args[1].kind == E_LIST and len(e.args[1].elems) == len(
            schemas.items
        ):
            for si4 in range(len(schemas.items)):
                var ibb = _incomplete_bound_bottom(
                    e.args[1].elems[si4].copy(), env.copy()
                )
                if ibb.kind == K_BOTTOM:
                    schemas.items[si4] = ibb.copy()
        var mf = v_func("matchN")
        if nv4.kind == K_INT:
            mf.i = nv4.i
        elif nv4.kind == K_BOUND and len(nv4.items) > 0:
            if nv4.s == "&":
                var lo4 = 0
                var hi4 = 0
                for sub4 in nv4.items:
                    var st4 = sub4.items[0].copy()
                    var tv4 = st4.i if st4.kind == K_INT else Int(st4.f)
                    # Encode inclusive bounds as strict comparisons
                    # against adjusted limits (checker uses > and <=).
                    if sub4.s == ">":
                        lo4 = tv4
                    elif sub4.s == ">=":
                        lo4 = tv4 - 1
                    elif sub4.s == "<=":
                        hi4 = tv4
                    elif sub4.s == "<":
                        hi4 = tv4 - 1
                mf = v_func("matchN:&")
                mf.i = lo4
                mf.f = Float64(hi4)
                for sch3 in schemas.items:
                    mf.items.append(sch3.copy())
                return mf.copy()
            var tgt4 = nv4.items[0].copy()
            mf.i = tgt4.i if tgt4.kind == K_INT else Int(tgt4.f)
            mf = v_func("matchN:" + nv4.s.copy())
            mf.i = tgt4.i if tgt4.kind == K_INT else Int(tgt4.f)
            for sch3 in schemas.items:
                mf.items.append(sch3.copy())
            return mf.copy()
        else:
            return v_bottom(
                "invalid argument (does not satisfy matchN): matchN expects (int, list)"
            )
        for sch2 in schemas.items:
            mf.items.append(sch2.copy())
        return mf.copy()
    if name == "isValid":
        if len(e.args) != 1:
            return v_bool(False)
        var vv = eval_expr(e.args[0].copy(), env.copy())
        # Validator adapter: a satisfied countN/existsN is now a
        # validator func, not boolean true; run its count check
        # (against top: self-less validators ignore the value).
        if vv.kind == K_FUNC and (
            vv.s == "existsN" or vv.s == "countN"
        ):
            if len(vv.items) == 0:
                return v_bool(True)
            var cntv = 0
            for ivi in range(1, len(vv.items)):
                var itv2 = vv.items[ivi].copy()
                if itv2.kind == K_BOOL and itv2.b:
                    cntv += 1
            var chkv = _count_check(
                vv.items[0].copy(), cntv, vv.s.copy()
            )
            return v_bool(chkv.kind != K_BOTTOM)
        if vv.kind == K_FUNC and vv.s == "__validators__":
            for subv in vv.items:
                var sv2 = subv.copy()
                if sv2.kind == K_FUNC and (
                    sv2.s == "existsN" or sv2.s == "countN"
                ):
                    if len(sv2.items) == 0:
                        continue
                    var cntv2 = 0
                    for ivi2 in range(1, len(sv2.items)):
                        var itv3 = sv2.items[ivi2].copy()
                        if itv3.kind == K_BOOL and itv3.b:
                            cntv2 += 1
                    var chkv2 = _count_check(
                        sv2.items[0].copy(), cntv2, sv2.s.copy()
                    )
                    if chkv2.kind == K_BOTTOM:
                        return v_bool(False)
                elif unify(sv2.copy(), v_top()).kind == K_BOTTOM:
                    return v_bool(False)
            return v_bool(True)
        return v_bool(vv.kind != K_BOTTOM)
    if name == "isConcrete":
        if len(e.args) != 1:
            return v_bottom("isConcrete expects 1 argument")
        var iv = eval_expr(e.args[0].copy(), env.copy())
        if iv.kind == K_BOTTOM:
            if "optional field" in iv.err:
                return v_bool(False)
            return iv.copy()
        var sub = List[Value]()
        _collect_errs(iv.copy(), sub)
        for sv in sub:
            if sv.kind == K_BOTTOM:
                if "optional field" in sv.err:
                    return v_bool(False)
                return sv.copy()
        return v_bool(is_concrete(iv.copy()))
    if name == "len":
        if len(e.args) != 1:
            return v_bottom("len expects 1 argument")
        var v = _barg(e.copy(), 0, env.copy())
        if v.kind == K_BOTTOM:
            return v.copy()
        if v.kind == K_DISJ:
            return v_bottom("unresolved disjunction " + _disj_text(v.copy()))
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


def _nc_rec(v: Value, mut holder: List[Int]) raises:
    if holder[0] > holder[1]:
        return
    holder[0] += 1
    if holder[0] > holder[1]:
        return
    if v.kind == K_STRUCT:
        for nm in v.names:
            _nc_rec(v.vals[nm], holder)
            if holder[0] > holder[1]:
                return
        for pv in v.pat_vals:
            _nc_rec(pv, holder)
            if holder[0] > holder[1]:
                return
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            _nc_rec(it, holder)
            if holder[0] > holder[1]:
                return
        if v.kind == K_LIST and v.open_tail:
            var tv = tail_value(v.copy())
            _nc_rec(tv, holder)


def _node_count(v: Value, cap: Int) raises -> Int:
    # Node count, stopping at cap+1 (values above cap report cap+1).
    var holder = List[Int]()
    holder.append(0)
    holder.append(cap)
    _nc_rec(v, holder)
    return holder[0]


def _node_count_over(v: Value, budget: Int) raises -> Bool:
    # True if the value tree has more than `budget` nodes (bounded walk).
    # Structural cycles (a: a) double the snapshot size every fixpoint
    # iteration; callers replace such values with a bottom.
    var holder = List[Int]()
    holder.append(0)
    holder.append(budget)
    _nc_rec(v, holder)
    return holder[0] > budget


def _collapse_error_struct(v: Value) raises -> Value:
    # Struct literals whose only content is a failed guard embed the
    # error on `_`; upstream treats the whole value as bottom (issue609).
    if v.kind != K_STRUCT or not struct_has(v, "_"):
        return v.copy()
    var err = struct_get(v, "_")
    if err.kind != K_BOTTOM:
        return v.copy()
    var has_other = len(v.embed_vals) > 0
    if not has_other:
        for nm in v.names:
            if nm != "_":
                has_other = True
                break
    if not has_other:
        return err.copy()
    return v.copy()


def _struct_scope(st: Value, lets: Dict[String, Value]) raises -> Dict[String, Value]:
    var scope = Dict[String, Value]()
    if st.kind == K_STRUCT:
        if _node_count_over(st.copy(), 1000):
            scope["self"] = v_bottom("structural cycle detected")
        else:
            scope["self"] = st.copy()
        for name in st.names:
            var fv = st.vals[name].copy()
            if _node_count_over(fv.copy(), 1000):
                scope[name] = v_bottom("structural cycle detected")
            elif name in st.optional and name not in st.present_fields:
                scope[name] = v_bottom(
                    "cannot reference optional field: " + name.copy()
                )
            else:
                scope[name] = fv.copy()
    for name in lets:
        scope[name] = lets[name].copy()
    return scope.copy()


def _expr_src_text(e: Expr) raises -> String:
    if e.kind == E_IDENT:
        return e.sval.copy()
    if e.kind == E_INT:
        return String(e.ival)
    if e.kind == E_FLOAT:
        return describe(v_float(e.fval))
    if e.kind == E_STRING:
        return '"' + e.sval + '"'
    if e.kind == E_BYTES:
        return "'" + e.sval + "'"
    if e.kind == E_BOOL:
        return "true" if e.bval else "false"
    if e.kind == E_NULL:
        return String("null")
    if e.kind == E_BOTTOMLIT:
        return String("_|_")
    if e.kind == E_BINARY:
        var lt = _expr_src_text(e.children[0].copy())
        var rt = _expr_src_text(e.children[1].copy())
        if e.children[0].kind == E_BINARY:
            lt = "(" + lt + ")"
        if e.children[1].kind == E_BINARY:
            rt = "(" + rt + ")"
        return lt + " " + e.sval + " " + rt
    if e.kind == E_UNARY:
        return e.sval.copy() + _expr_src_text(e.children[0].copy())
    if e.kind == E_SELECT:
        return _expr_src_text(e.children[0].copy()) + "." + e.sval
    if e.kind == E_INDEX:
        return (
            _expr_src_text(e.children[0].copy())
            + "["
            + _expr_src_text(e.children[1].copy())
            + "]"
        )
    if e.kind == E_CALL:
        var parts = List[String]()
        for a in e.args:
            parts.append(_expr_src_text(a.copy()))
        var callee = String(e.sval.copy())
        if len(e.children) > 0:
            callee = _expr_src_text(e.children[0].copy())
        return callee + "(" + _join(parts, ", ") + ")"
    if e.kind == E_LIST:
        var parts2 = List[String]()
        for el in e.elems:
            parts2.append(_expr_src_text(el.copy()))
        return "[" + _join(parts2, ", ") + "]"
    if e.kind == E_BOUND:
        return (
            e.sval.copy() + describe(v_float(e.fval)) if e.fval
            == Float64(Int(e.fval)) else e.sval.copy()
        )
    return String("...")


def _comp_scopes(
    clause: Field, env: Env
) raises -> Tuple[Bool, List[Dict[String, Value]], Value]:
    var it = eval_expr(clause.cond.copy(), env.copy())
    var scopes = List[Dict[String, Value]]()
    if it.kind == K_BOTTOM:
        if _is_temporal_bottom(it.copy()):
            return (True, scopes.copy(), v_top())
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
        var order = List[String]()
        for pi in range(len(it.present_fields)):
            var pfn = it.present_fields[pi].copy()
            if pfn != "_" and struct_has(it, pfn.copy()):
                var dup = False
                for oi in range(len(order)):
                    if order[oi] == pfn:
                        dup = True
                        break
                if not dup:
                    order.append(pfn.copy())
        for name in it.names:
            if name == "_":
                continue
            var dup2 = False
            for oi2 in range(len(order)):
                if order[oi2] == name:
                    dup2 = True
                    break
            if not dup2:
                order.append(name.copy())
        for oi3 in range(len(order)):
            var name = order[oi3].copy()
            var iv = it.vals[name].copy()
            var is_constraint_only = (
                iv.kind == K_KIND or iv.kind == K_TOP or iv.kind == K_BOUND
            )
            var in_opt = False
            for on2 in it.optional:
                if on2 == name:
                    in_opt = True
                    break
            var in_present = False
            for pf2 in it.present_fields:
                if pf2 == name:
                    in_present = True
                    break
            if in_opt and not in_present:
                continue
            if in_opt and is_constraint_only:
                continue
            var sc = Dict[String, Value]()
            if clause.name.byte_length() > 0:
                sc[clause.name] = v_string(decode_regular_name(name.copy()))
            sc[clause.var_name] = it.vals[name].copy()
            scopes.append(sc.copy())
        return (True, scopes.copy(), v_top())
    if it.kind == K_TOP or it.kind == K_KIND or it.kind == K_BOUND:
        return (
            False,
            scopes.copy(),
            v_bottom(
                "cannot range over "
                + _expr_src_text(clause.cond.copy())
                + " (incomplete type "
                + describe(it.copy())
                + ")"
            ),
        )
    return (
        False,
        scopes.copy(),
        v_bottom(
            "cannot range over "
            + _expr_src_text(clause.cond.copy())
            + " (found "
            + kind_name(it.kind)
            + ", want list or struct)"
        ),
    )


def _guard_default_bool(v: Value) -> Value:
    # A guard over a defaulted disjunction reads the default disjunct
    # (Go: default is picked when concreteness is required).
    if v.kind != K_DISJ:
        return v.copy()
    if v.default_idx >= 0 and v.default_idx < len(v.items):
        return v.items[v.default_idx].copy()
    for it in v.items:
        if it.is_default:
            return it.copy()
    return v.copy()


def _guard_ok(clause: Field, env: Env) raises -> Bool:
    if clause.guard_expr.kind == E_NULL:
        return True
    var g = _guard_default_bool(eval_expr(clause.guard_expr.copy(), env.copy()))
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
    if clause.kind == F_IF:
        var cv = _guard_default_bool(eval_expr(clause.cond.copy(), env.copy()))
        if cv.kind == K_BOTTOM:
            if _is_temporal_bottom(cv.copy()):
                return v_top()
            return cv.copy()
        if cv.kind == K_BOOL and cv.b:
            return _eval_comp_rec(
                clauses.copy(), idx + 1, body.copy(), env.copy(), out
            ).copy()
        if cv.kind == K_BOOL:
            return v_top()
        return v_bottom("incomplete bool: " + describe(cv.copy()))
    var r = _comp_scopes(clause.copy(), env.copy())
    if not r[0]:
        return r[2].copy()
    var scopes = r[1].copy()
    for sc in scopes:
        var _evo = env.copy()
        var _sch = sc.copy()
        var env2 = _env_with(_evo, _sch)
        if not _guard_ok(clause.copy(), env2.copy()):
            continue
        var sub = _eval_comp_rec(clauses.copy(), idx + 1, body.copy(), env2.copy(), out)
        if sub.kind == K_BOTTOM:
            return sub.copy()
    return v_top()


def _has_patterns(v: Value, depth: Int = 0) raises -> Bool:
    if depth > 8:
        return False
    if v.kind == K_STRUCT:
        if len(v.pat_labels) > 0:
            return True
        for nm in v.names:
            if _has_patterns(v.vals[nm].copy(), depth + 1):
                return True
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            if _has_patterns(it.copy(), depth + 1):
                return True
    return False


def _apply_alias_deep(
    mut v: Value, env: Env, depth: Int = 0, shallow: Bool = False, include_plain: Bool = False
) raises:
    if depth > 8:
        return
    if v.kind == K_STRUCT:
        if len(v.pat_labels) > 0 and not _node_count_over(v.copy(), 48):
            _apply_patterns_eval(v, env, shallow, include_plain)
        for nm in v.names:
            var child = v.vals[nm].copy()
            # Thread alias bindings: nested patterns inside this
            # field's value reference outer alias vars (A in
            # [string]~(A,_): b: [string]~(B,_): {name: A}) — fulleval/008.
            var env_nm = env.copy()
            for pi3 in range(len(v.pat_labels)):
                if pattern_matches(v.pat_labels[pi3].copy(), nm):
                    var sc3 = Dict[String, Value]()
                    var pa1 = v.pat_a1[pi3].copy()
                    var pa2 = v.pat_a2[pi3].copy()
                    if pa1.byte_length() > 0 and pa1 != "_":
                        sc3[pa1] = v_string(nm.copy())
                    if pa2.byte_length() > 0 and pa2 != "_":
                        sc3[pa2] = child.copy()
                    if len(sc3) > 0:
                        var _enm = env_nm.copy()
                        env_nm = _env_with(_enm, sc3)
            _apply_alias_deep(child, env_nm, depth + 1, shallow, include_plain)
            v.vals[nm] = child.copy()
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for i in range(len(v.items)):
            var child2 = v.items[i].copy()
            _apply_alias_deep(child2, env, depth + 1, shallow, include_plain)
            v.items[i] = child2.copy()


def _pv_has_pat2(v: Value) raises -> Bool:
    if v.kind != K_STRUCT:
        return False
    if len(v.pat_labels) > 0:
        return True
    for nm in v.names:
        var cv = v.vals[nm].copy()
        if cv.kind == K_STRUCT and len(cv.pat_labels) > 0:
            return True
    return False


def _has_undefined_field(v: Value, depth: Int) raises -> Bool:
    if depth > 12:
        return False
    if v.kind == K_BOTTOM:
        return "undefined field:" in v.err
    if v.kind == K_STRUCT:
        for nm9 in v.names:
            if _has_undefined_field(v.vals[nm9].copy(), depth + 1):
                return True
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for it9 in v.items:
            if _has_undefined_field(it9.copy(), depth + 1):
                return True
    return False


def _apply_patterns_eval(
    mut st: Value, env: Env, skip_nested: Bool = False, include_plain: Bool = False
) raises:
    for pi in range(len(st.pat_labels)):
        var a1 = st.pat_a1[pi].copy()
        var a2 = st.pat_a2[pi].copy()
        if a1.byte_length() == 0 and a2.byte_length() == 0 and not include_plain:
            continue
        var label = st.pat_labels[pi].copy()
        var pexpr = st.pat_exprs[pi].expr()
        # Snapshot matching fields: fields added by this pattern must
        # not be re-matched by the same pattern (fulleval/008 nested
        # templates would otherwise recurse into their own output).
        var match_names = List[String]()
        for nm0 in st.names:
            if pattern_matches(label.copy(), nm0):
                match_names.append(nm0.copy())
        var _sc0 = _struct_scope(st.copy(), Dict[String, Value]())
        for nm in match_names:
            var sc = Dict[String, Value]()
            if a1.byte_length() > 0 and a1 != "_":
                sc[a1] = v_string(nm.copy())
            if a2.byte_length() > 0 and a2 != "_":
                sc[a2] = st.vals[nm].copy()
            var _evo = env.copy()
            var env2 = _env_with(_evo, _sc0)
            env2 = _env_with(env2, sc)
            # Seed with the target field's current value: pattern fields
            # referencing sibling fields (a: c + b.str) must see the
            # concrete target value, not the pattern's own constraints.
            var _pss = _prev_seed_scope(st.vals[nm].copy(), nm.copy())
            var _e2 = env2.copy()
            env2 = _env_with(_e2, _pss)
            var pv = eval_expr(pexpr.copy(), env2.copy())
            if skip_nested and pv.kind == K_STRUCT and _pv_has_pat2(pv.copy()):
                continue
            if pv.kind == K_STRUCT and "__patval__" not in pv.validators:
                pv.validators.append("__patval__")
            var u = unify(st.vals[nm].copy(), pv.copy())
            if u.kind == K_STRUCT and len(pv.src_exprs) > 0:
                u.src_exprs.append(pv.src_exprs[0].copy())
            # Pattern conjuncts are evaluated inside the target
            # vertex: self-references through the pattern's own
            # fields (conf.one under a root [string] pattern) must
            # see the unified target value, not the pattern's fresh
            # literal scope (issue3857 t2). Re-evaluate the pattern
            # source seeded with the unified result when it still
            # carries bottoms.
            if (
                u.kind == K_STRUCT
                and _bottom_field_count(u.copy()) > 0
                and _has_undefined_field(u.copy(), 0)
            ):
                var ufp = _fingerprint(u)
                var patre_done = "__patre:" + ufp
                if patre_done not in st.vals[nm].validators:
                    var pv2 = _reeval_src_with_prev(
                        pexpr.copy(), pv.copy(), env2.copy(), u.copy(), String("")
                    )
                    if pv2.kind == K_STRUCT:
                        var u2 = unify(u.copy(), pv2.copy())
                        if (
                            u2.kind == K_STRUCT
                            and _bottom_field_count(u2.copy())
                            < _bottom_field_count(u.copy())
                        ):
                            u = u2.copy()
                            if len(pv.src_exprs) > 0:
                                u.src_exprs = List[SrcExpr]()
                                u.src_exprs.append(pv.src_exprs[0].copy())
                    if patre_done not in u.validators:
                        u.validators.append(patre_done.copy())
            st.vals[nm] = u.copy()


def _copy_struct_fields(mut dest: Value, src: Value):
    if src.kind != K_STRUCT:
        return
    dest.kind = K_STRUCT
    dest.names = src.names.copy()
    dest.vals = src.vals.copy()
    dest.optional = src.optional.copy()
    dest.required = src.required.copy()
    dest.closed = src.closed
    dest.deep_closed = src.deep_closed
    dest.open_tail = src.open_tail
    dest.embed_vals = src.embed_vals.copy()
    dest.embed_exprs = src.embed_exprs.copy()
    dest.closed_names = src.closed_names.copy()
    dest.present_fields = src.present_fields.copy()
    dest.pat_labels = src.pat_labels.copy()
    dest.pat_vals = src.pat_vals.copy()
    dest.pat_groups = src.pat_groups.copy()
    dest.pat_closed = src.pat_closed.copy()
    dest.pat_exprs = src.pat_exprs.copy()
    dest.pat_a1 = src.pat_a1.copy()
    dest.pat_a2 = src.pat_a2.copy()
    if len(src.src_exprs) > 0:
        dest.src_exprs.append(src.src_exprs[0].copy())
    dest.gated_srcs = src.gated_srcs.copy()
    dest.embed_groups = src.embed_groups.copy()


def _set_field(mut st: Value, name: String, val: Value, env: Env) raises -> Bool:
    if struct_has(st, name):
        var prev_v = struct_get(st, name)
        var u = _field_unify(
            st.copy(), name.copy(), prev_v.copy(), val.copy(), env.copy()
        )
        if u.kind == K_BOTTOM:
            if (
                ": field not allowed" in u.err
                and prev_v.kind == K_STRUCT
                and val.kind == K_STRUCT
            ):
                var pu = _unify_structs(prev_v.copy(), val.copy(), True)
                if pu.kind == K_STRUCT:
                    struct_set(st, name, pu.copy())
                    return True
            struct_set(st, name, u)
            return True
        if prev_v.kind == K_STRUCT and val.kind == K_STRUCT:
            u = _reunify_deferred_fields(
                u.copy(), prev_v.copy(), val.copy(), env.copy()
            )
        if _node_count_over(prev_v.copy(), 4000) or _node_count_over(u.copy(), 4000):
            struct_set(st, name, collapse_scalar_embed(u.copy()))
            return True
        var prev = to_cue(struct_get(st, name))
        struct_set(st, name, collapse_scalar_embed(u.copy()))
        return to_cue(u) != prev
    struct_set(st, name, collapse_scalar_embed(val.copy()))
    return True


def _apply_body_fields(mut st: Value, body: List[Field], env: Env) raises -> Bool:
    var changed = False
    var env_cur = env.copy()
    var lets = Dict[String, Value]()
    for bf in body:
        if bf.kind == F_FIELD and bf.is_let:
            var nv = eval_expr(bf.value.copy(), env_cur.copy())
            lets[bf.name] = nv.copy()
            var _ecu = env_cur.copy()
            var _lets2 = lets.copy()
            env_cur = _env_with(_ecu, _lets2)
            continue
        if _apply_field(st, bf.copy(), env_cur):
            changed = True
    return changed


def _apply_field(mut st: Value, f: Field, env: Env) raises -> Bool:
    if f.kind == F_IMPORT or f.kind == F_PACKAGE:
        return False
    if f.kind == F_FIELD and f.is_let:
        return False
    if f.kind == F_PATTERN:
        var label = eval_expr(f.label_expr.copy(), env.copy())
        var pval = eval_expr(f.value.copy(), env.copy())
        if _node_count_over(pval.copy(), 60):
            pval = v_bottom("structural cycle detected")
        if label.kind == K_BOTTOM:
            struct_set(st, "_", label.copy())
            return True
        struct_add_pattern(
            st,
            label.copy(),
            pval.copy(),
            f.value.copy(),
            f.name.copy(),
            f.var_name.copy(),
        )
        _ = apply_patterns(st)
        _apply_patterns_eval(st, env)
        return True
    if f.kind == F_FIELD:
        var fname = f.name.copy()
        if f.label_expr.kind != E_NULL:
            var lv = eval_expr(f.label_expr.copy(), env.copy())
            if lv.kind == K_STRING:
                fname = encode_regular_name(lv.s.copy())
            elif lv.kind == K_BOTTOM:
                struct_set(st, "_", lv.copy())
                return True
            elif lv.kind == K_DISJ:
                var picked2 = _barg_from(lv.copy())
                if picked2.kind == K_STRING:
                    fname = picked2.s.copy()
                elif picked2.kind == K_BOTTOM:
                    struct_set(st, "_", picked2.copy())
                    return True
                else:
                    struct_set(
                        st,
                        "_",
                        v_bottom(
                            "key value of dynamic field must be concrete, found "
                            + describe(lv.copy())
                        ),
                    )
                    return True
            elif lv.kind == K_INT:
                struct_set(st, "_", v_bottom("integer fields not supported"))
                return True
            else:
                struct_set(
                    st,
                    "_",
                    v_bottom(
                        "key value of dynamic field must be concrete, found "
                        + describe(lv.copy())
                    ),
                )
                return True
        if f.optional:
            struct_add_optional(st, fname)
        if f.required:
            struct_add_required(st, fname)
        # Seed scope for a struct-literal value with this field's value
        # from earlier conjuncts (already in st), so comprehensions and
        # references inside see sibling-conjunct fields (fulleval/006).
        # Scope-only seeding: the result is still built fresh below.
        var env3 = env.copy()
        if fname not in st.vals:
            # Prev-iteration value visible in scope (merged prev scope):
            # seed it as __cue_prev__ so pattern-conjunct fields from the
            # parent vertex resolve inside this field (fulleval/030).
            var pv_seed = v_top()
            var si_seed = len(env) - 1
            while si_seed >= 0:
                if fname in env[si_seed]:
                    if "self" in env[si_seed]:
                        pv_seed = env[si_seed][fname].copy()
                    break
                si_seed -= 1
            if pv_seed.kind == K_STRUCT:
                var _pss = _prev_seed_scope(pv_seed.copy(), fname.copy())
                env3.append(_pss^)
        if fname in st.vals:
            var sc_prev = Dict[String, Value]()
            sc_prev[fname.copy()] = st.vals[fname].copy()
            env3.append(sc_prev^)
            if st.vals[fname].kind == K_STRUCT:
                var _pss2 = _prev_seed_scope(st.vals[fname].copy(), fname.copy())
                env3.append(_pss2^)
        if fname.byte_length() > 0:
            var frame_layer = Dict[String, Value]()
            frame_layer["__cue_rf__"] = v_string(fname.copy())
            frame_layer["__cue_rp__"] = v_string(_cycle_rf(env3))
            env3.append(frame_layer^)
        var val = eval_expr(f.value.copy(), env3)
        if (
            fname.byte_length() > 0
            and String(fname[byte=0:1]) == "#"
            and (val.kind == K_STRUCT or val.kind == K_LIST or val.kind == K_DISJ)
        ):
            val = _close_deep(val.copy())
        if len(st.embed_groups) > 0 and val.kind == K_STRUCT:
            # Fields declared in an embed-closed literal carry the
            # literal's embed evidence groups (Go: conjuncts of the
            # embedding scope are marked with its embed IDs).
            for egf in st.embed_groups:
                if egf not in val.embed_groups:
                    val.embed_groups.append(egf)
        if fname.byte_length() > 0:
            _ = env3.pop()
        var changed = _set_field(st, fname.copy(), val.copy(), env3)
        if not f.optional and not f.required and fname not in st.present_fields:
            st.present_fields.append(fname.copy())
        if fname.byte_length() > 0 and String(fname[byte=0:1]) == "#":
            if struct_has(st, fname):
                var cur = struct_get(st, fname.copy())
                if cur.kind == K_STRUCT or cur.kind == K_LIST or cur.kind == K_DISJ:
                    struct_set(st, fname.copy(), _close_deep(cur.copy()))
        return changed
    if f.kind == F_EMBED:
        if f.value.kind == E_ELLIPSIS:
            if (
                len(f.value.children) > 0
                and f.value.children[0].kind == E_IDENT
                and f.value.children[0].sval == "_"
            ):
                if st.kind == K_STRUCT and not st.open_tail:
                    st.open_tail = True
                    return True
                return False
            var sval2 = eval_expr(f.value.children[0].copy(), env.copy())
            if sval2.kind == K_DISJ:
                # Mark spread disjunction embeds for tail
                # distribution (Go: (S & (D1|D2))... spreads each
                # disjunct as its own conjunct set).
                sval2.validators.append("__spread_disj__")
                st.embed_vals.append(sval2.copy())
                return True
            if sval2.kind == K_STRUCT and sval2.closed:
                sval2 = _open_deep(sval2.copy())
            if sval2.kind == K_STRUCT:
                var u2 = unify(st.copy(), sval2.copy())
                if u2.kind == K_STRUCT:
                    var before2 = to_cue(st)
                    _copy_struct_fields(st, u2)
                    return to_cue(st) != before2
            if sval2.kind == K_BOTTOM:
                struct_set(st, "_", sval2.copy())
                return True
            # Scalar spread: a scalar conjunct embedded in the struct
            # (Go: struct vertex with a scalar conjunct).
            st.embed_vals.append(sval2.copy())
            return True
        var val = eval_expr(f.value.copy(), env.copy())
        if val.kind == K_BOTTOM:
            struct_set(st, "_", val.copy())
            return True
        if val.kind == K_BOOL:
            if val.b:
                return False
            struct_set(st, "_", v_bottom("embedded predicate is false"))
            return True
        if val.kind == K_DISJ and st.kind == K_STRUCT:
            # Go: an embedded disjunction from a visible field
            # promotes its struct disjuncts' fields (consumed at
            # the eval tail); from a hidden/definition ref or a
            # literal it distributes over the enclosing struct
            # (disjunctions/embed). Tag by source head visibility.
            var root_e = f.value.copy()
            while (
                (root_e.kind == E_SELECT or root_e.kind == E_INDEX)
                and len(root_e.children) > 0
            ):
                root_e = root_e.children[0].copy()
            if root_e.kind == E_IDENT:
                var hn = root_e.sval.copy()
                var hn_visible = (
                    hn.byte_length() > 0
                    and String(hn[byte=0:1]) != "#"
                    and String(hn[byte=0:1]) != "_"
                )
                if hn_visible:
                    for layer_e in env:
                        if hn in layer_e:
                            val.validators.append("__embed_promote__")
                            break
            # Skip-carry of a sibling embed may have already placed
            # this conjunct in embed_vals (forceStruct {} skip);
            # re-appending every iteration multiplies it.
            var dup_emb = False
            var val_key = to_cue(val.copy())
            for ex_ev in st.embed_vals:
                if to_cue(ex_ev.copy()) == val_key:
                    dup_emb = True
                    break
            if not dup_emb:
                st.embed_vals.append(val.copy())
            return True
        if val.kind == K_FUNC and st.kind == K_STRUCT:
            # Validator embed conjunct (builtins/matchn bare:
            # `a: {matchN(1, [>10])}`): Go adds the embedded vertex's
            # conjuncts to the embedder; a validator-only value stays
            # a validator conjunct (collapse_scalar_embed then yields
            # the FUNC itself for field-only structs, and
            # _unify_structs unifies it via embed_vals).
            # Self-less validators (existsN/countN) over a struct
            # with real fields never reach a collapse, so validate
            # against the current struct now (re-applied every
            # fixpoint iteration, so the final iteration sees the
            # final presence counts); failure lands at "_" like an
            # eager embed bottom.
            var is_selfless_val = (
                val.s == "existsN"
                or val.s == "countN"
                or val.s == "__validators__"
                or val.s == "matchIf"
                or val.s == "matchN"
                or (
                    val.s.byte_length() > 7
                    and String(val.s[byte=0:7]) == "matchN:"
                )
            )
            if is_selfless_val:
                # Self-less count validators ignore the value, so
                # the count check is the whole validation; run it
                # directly (unify against a still-empty struct
                # would short-circuit to the func itself).
                var subs_e = List[Value]()
                if val.s == "__validators__":
                    for sv_e in val.items:
                        subs_e.append(sv_e.copy())
                else:
                    subs_e.append(val.copy())
                var fail_e = v_top()
                for sv_e in subs_e:
                    if sv_e.s == "existsN" or sv_e.s == "countN":
                        if len(sv_e.items) == 0:
                            continue
                        var cnt_e = 0
                        for ivi_e in range(1, len(sv_e.items)):
                            var it_e = sv_e.items[ivi_e].copy()
                            if it_e.kind == K_BOOL and it_e.b:
                                cnt_e += 1
                        var chk_e = _count_check(
                            sv_e.items[0].copy(), cnt_e, sv_e.s.copy()
                        )
                        if chk_e.kind == K_BOTTOM:
                            fail_e = chk_e.copy()
                            break
                    elif len(st.names) > 0:
                        var vu_e = unify(sv_e.copy(), st.copy())
                        if vu_e.kind == K_BOTTOM:
                            fail_e = vu_e.copy()
                            break
                        if _contains_bottom(vu_e.copy()) and struct_has(
                            vu_e.copy(), "_"
                        ):
                            fail_e = struct_get(vu_e.copy(), "_")
                            break
                if fail_e.kind == K_BOTTOM:
                    struct_set(st, "_", fail_e.copy())
                    return True
            st.embed_vals.append(val.copy())
            return True
        if st.kind == K_STRUCT and val.kind == K_LIST:
            # List embed conjunct (e.g. `l & ["c", "d"]` resolving to a
            # list): scalar conjunct, not a struct to merge. Scalars
            # (int/string/bool) keep the struct-unify path below, whose
            # conflict errors Go's embed distribution produces
            # (scalars/yield, disjunctions/issue4447).
            st.embed_vals.append(val.copy())
            return True
        var conj_expr = f.value.kind == E_BINARY and (
            f.value.sval == "&" or f.value.sval == "|"
        )
        var scalar_kind = val.kind != K_STRUCT and val.kind != K_FUNC and not conj_expr
        if scalar_kind:
            st.embed_exprs.append(SrcExpr(f.value.copy()))
            return True
        var was_closed = val.kind == K_STRUCT and val.closed
        var embed_val = val.copy()
        if was_closed:
            embed_val = _open_deep(val.copy())
        # Re-specialize embedded struct snapshots against the
        # embedder's current value (prev iteration self): an embed
        # conjunct is a real conjunct of this vertex, so fields like
        # _dk: {_kj & {_objs: _deps}}._out must see the sibling _deps
        # declared beside the embed (cycle/issue4203). The ident&
        # struct form already does this via ident re-eval.
        if embed_val.kind == K_STRUCT and len(val.src_exprs) > 0:
            var self_hint = _self_from_env(env.copy())
            if self_hint.kind == K_STRUCT and len(self_hint.names) > 0:
                var hint_e = unify(val.copy(), self_hint.copy())
                if hint_e.kind != K_STRUCT:
                    hint_e = self_hint.copy()
                var re_embed = _reeval_src_with_prev(
                    val.src_exprs[0].expr(),
                    val.copy(),
                    env.copy(),
                    hint_e.copy(),
                    String(""),
                )
                if re_embed.kind == K_STRUCT:
                    embed_val = re_embed.copy()
                    if was_closed:
                        embed_val = _open_deep(embed_val.copy())
        if was_closed:
            for en in embed_val.names:
                if en not in st.closed_names:
                    st.closed_names.append(en.copy())
        if was_closed:
            # The embedded definition's own fields are the evidence:
            # stamp its whole subtree with the embed group.
            _stamp_embed_group(embed_val, 1, 0)
        var u = unify(st.copy(), embed_val)
        if u.kind == K_STRUCT:
            var before = to_cue(st)
            _copy_struct_fields(st, u)
            if was_closed:
                st.closed = True
                # Embedding a definition closes the embedder
                # recursively (Go v0.17: embed conjuncts close the
                # enclosing vertex and its descendants).
                st.deep_closed = True
                # Go embed IDs are additive evidence: every embedding
                # conjunct's evidence merges into the vertex's set.
                var egid = 1
                if egid not in st.embed_groups:
                    st.embed_groups.append(egid)
                for enm in st.names:
                    var evv = st.vals[enm].copy()
                    if egid not in evv.embed_groups:
                        evv.embed_groups.append(egid)
                        st.vals[enm] = evv.copy()
            # An embedded closed struct (or closed embed conjunct)
            # closes the embedder and contributes its closed names
            # and pattern constraints (v0.17 embed semantics).
            var closed_embeds = List[Value]()
            if was_closed:
                closed_embeds.append(val.copy())
            elif embed_val.kind == K_STRUCT and embed_val.closed:
                closed_embeds.append(embed_val.copy())
            for ev9 in embed_val.embed_vals:
                if ev9.kind == K_STRUCT and ev9.closed:
                    closed_embeds.append(ev9.copy())
            for cev in closed_embeds:
                st.closed = True
                if cev.deep_closed:
                    st.deep_closed = True
                for cn9 in cev.closed_names:
                    if cn9 not in st.closed_names:
                        st.closed_names.append(cn9.copy())
                for cn8 in cev.names:
                    if cn8 not in st.closed_names and cn8 not in st.optional:
                        st.closed_names.append(cn8.copy())
                var max_g9 = -1
                for g9 in st.pat_groups:
                    if g9 > max_g9:
                        max_g9 = g9
                for pi9 in range(len(cev.pat_labels)):
                    st.pat_labels.append(cev.pat_labels[pi9].copy())
                    st.pat_vals.append(cev.pat_vals[pi9].copy())
                    st.pat_exprs.append(cev.pat_exprs[pi9].copy())
                    var grp9 = cev.pat_groups[pi9] if pi9 < len(cev.pat_groups) else 0
                    st.pat_groups.append(max_g9 + 1 + grp9)
                    st.pat_closed.append(True)
                    st.pat_a1.append(cev.pat_a1[pi9].copy())
                    st.pat_a2.append(cev.pat_a2[pi9].copy())
            return to_cue(st) != before
        if u.kind == K_BOTTOM:
            if conj_expr and st.kind == K_STRUCT:
                var lhs = eval_expr(f.value.children[0].copy(), env.copy())
                var rhs = eval_expr(f.value.children[1].copy(), env.copy())
                if lhs.kind == K_STRUCT and rhs.kind == K_STRUCT:
                    var before4 = to_cue(st)
                    var pm2 = _unify_structs(st.copy(), lhs.copy(), True)
                    var pm3 = _unify_structs(pm2.copy(), rhs.copy(), True)
                    _copy_struct_fields(st, pm3)
                    return to_cue(st) != before4
            if st.kind == K_STRUCT and embed_val.kind == K_STRUCT:
                var before3 = to_cue(st)
                var pm = _unify_structs(st.copy(), embed_val.copy(), True)
                _copy_struct_fields(st, pm)
                return to_cue(st) != before3
            _copy_struct_fields(st, v_struct())
            struct_set(st, "_", u)
            return True
        _copy_struct_fields(st, v_struct())
        struct_set(st, "_", v_bottom("embed non-struct " + describe(val)))
        return True
    if f.kind == F_IF:
        var c = _guard_default_bool(eval_expr(f.cond.copy(), env.copy()))
        if c.kind == K_BOTTOM:
            # An undefined identifier in the guard is not yet known
            # during iterations (the reader may be declared later):
            # defer like a temporal bottom instead of embedding a
            # permanent cycle error (feedsOwnGuard: if p {top} with
            # p reading this struct's env). The tail materializes it
            # if it is still undefined at the fixpoint.
            if _is_temporal_bottom(c.copy()):
                return False
            if (
                c.err.byte_length() > 22
                and String(c.err[byte = 0:22]) == "undefined identifier: "
            ):
                return False
            struct_set(st, "_", _tag_guard_bottom(_cycle_wrap(c.copy(), env.copy())))
            return True
        if c.kind == K_BOOL:
            if c.b:
                return _apply_body_fields(st, f.value.fields.copy(), env.copy())
            if f.guard_expr.kind == E_STRUCT and len(f.guard_expr.fields) > 0:
                return _apply_body_fields(st, f.guard_expr.fields.copy(), env.copy())
            return False
        if c.kind == K_TOP:
            # Reader not computed yet (snapshot top): defer rather
            # than embedding incomplete-bool permanently; the tail
            # materializes a still-top guard (`if _`).
            return False
        struct_set(st, "_", _tag_guard_bottom(v_bottom("incomplete bool: " + describe(c.copy()))))
        return True
    if f.kind == F_FOR:
        var r = _comp_scopes(f.copy(), env.copy())
        if not r[0]:
            struct_set(st, "_", _tag_guard_bottom(r[2].copy()))
            return True
        var changed = False
        var body = f.value.fields.copy()
        var scopes = r[1].copy()
        for sc in scopes:
            var _evo = env.copy()
            var _sch = sc.copy()
            var env2 = _env_with(_evo, _sch)
            if not _guard_ok(f.copy(), env2.copy()):
                continue
            if _apply_body_fields(st, body.copy(), env2.copy()):
                changed = True
        if (
            not changed
            and len(scopes) == 0
            and f.guard_expr.kind == E_STRUCT
            and len(f.guard_expr.fields) > 0
        ):
            return _apply_body_fields(st, f.guard_expr.fields.copy(), env.copy())
        return changed
    return False


def _stamp_embed_group(mut v: Value, gid: Int, depth: Int) raises:
    if depth > 100:
        return
    if gid not in v.embed_groups:
        v.embed_groups.append(gid)
    if v.kind == K_STRUCT:
        for nm9 in v.names:
            var cv9 = v.vals[nm9].copy()
            _stamp_embed_group(cv9, gid, depth + 1)
            v.vals[nm9] = cv9.copy()
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for i9 in range(len(v.items)):
            var iv9 = v.items[i9].copy()
            _stamp_embed_group(iv9, gid, depth + 1)
            v.items[i9] = iv9.copy()


def _expr_needs_src_rec(e: Expr) -> Bool:
    if e.kind == E_IDENT:
        return e.sval != "_" and not _is_kind_name(e.sval.copy())
    if e.kind == E_SELECT or e.kind == E_INDEX or e.kind == E_CALL:
        return True
    if e.kind == E_COMP or e.kind == E_ALIAS:
        return True
    if e.kind == E_STRUCT:
        for f in e.fields:
            if f.kind == F_IF or f.kind == F_FOR:
                return True
            if _expr_needs_src_rec(f.label_expr):
                return True
            if _expr_needs_src_rec(f.value):
                return True
            if _expr_needs_src_rec(f.cond):
                return True
        return False
    for c in e.children:
        if _expr_needs_src_rec(c):
            return True
    for c in e.args:
        if _expr_needs_src_rec(c):
            return True
    for c in e.elems:
        if _expr_needs_src_rec(c):
            return True
    return False


def _expr_needs_src(e0: Expr) -> Bool:
    # True when re-evaluating this literal in a different scope can
    # produce a different value (references, guards, comprehensions,
    # dynamic labels). Plain data literals are scope-invariant:
    # carrying their source makes every Value.copy deep-copy the
    # tree (the dominant perf tax in fixpoint iteration).
    return _expr_needs_src_rec(e0.copy())


def _expr_identity_rec(e: Expr, mut out_s: String):
    out_s += "#" + String(e.kind) + ":" + e.sval.copy()
    out_s += "@" + String(e.ival) + ";" + String(e.bval)
    if e.kind == E_STRUCT:
        out_s += "["
        for f in e.fields:
            out_s += "<" + String(f.kind) + ":" + f.name.copy()
            if f.optional:
                out_s += "?"
            if f.required:
                out_s += "!"
            if f.is_let:
                out_s += "L"
            out_s += ">"
        # Stack order in the previous iterative walk: per field
        # cond, value, label pushed in that order, fields reversed.
        var fi = len(e.fields) - 1
        while fi >= 0:
            _expr_identity_rec(e.fields[fi].cond, out_s)
            _expr_identity_rec(e.fields[fi].value, out_s)
            _expr_identity_rec(e.fields[fi].label_expr, out_s)
            fi -= 1
        out_s += "]"
    else:
        var ci = len(e.elems) - 1
        while ci >= 0:
            _expr_identity_rec(e.elems[ci], out_s)
            ci -= 1
        var ai = len(e.args) - 1
        while ai >= 0:
            _expr_identity_rec(e.args[ai], out_s)
            ai -= 1
        var chi = len(e.children) - 1
        while chi >= 0:
            _expr_identity_rec(e.children[chi], out_s)
            chi -= 1


def _expr_identity(e0: Expr) -> String:
    # Structural serialization of an expression tree, used as a
    # source-identity key: two snapshots of the same struct literal
    # (e.g. an ancestor reference inside its own definition) carry
    # equal identities even after their values were resolved apart.
    # Borrowed traversal: the previous stack walk deep-copied every
    # subtree on each literal evaluation.
    var out_s = String("")
    _expr_identity_rec(e0.copy(), out_s)
    return out_s.copy()


def _fp_prefix(v: Value, depth: Int) raises -> String:
    if v.kind == K_STRUCT:
        if depth <= 0:
            return "{...}"
        var parts = List[String]()
        for nm in v.names:
            parts.append(nm.copy() + ":" + _fp_prefix(v.vals[nm].copy(), depth - 1))
        # Pattern values included: recursive pattern defs expand
        # through pat_vals (y: [string]: b: c: y), invisible to the
        # prefix otherwise (cycle/constraints balloon).
        for pv in v.pat_vals:
            parts.append("@p:" + _fp_prefix(pv.copy(), depth - 1))
        var joined = String("")
        for pi in range(len(parts)):
            if pi > 0:
                joined += ","
            joined += parts[pi]
        return "{" + joined.copy() + "}"
    if v.kind == K_DISJ:
        if depth <= 0:
            return "(...)"
        var parts2 = List[String]()
        for it in v.items:
            parts2.append(_fp_prefix(it.copy(), depth - 1))
        var joined2 = String("")
        for pi2 in range(len(parts2)):
            if pi2 > 0:
                joined2 += "|"
            joined2 += parts2[pi2]
        return "(" + joined2.copy() + ")"
    if v.kind == K_LIST:
        if depth <= 0:
            return "[...]"
        var parts3 = List[String]()
        for it3 in v.items:
            parts3.append(_fp_prefix(it3.copy(), depth - 1))
        var joined3 = String("")
        for pi3 in range(len(parts3)):
            if pi3 > 0:
                joined3 += ","
            joined3 += parts3[pi3]
        return "[" + joined3.copy() + "]"
    if v.kind == K_INT:
        return "i" + String(v.i)
    if v.kind == K_STRING:
        return "s" + v.s.copy()
    if v.kind == K_BOTTOM:
        return "_|_"
    return "k" + String(v.kind) + ":" + v.s.copy()


def _resolve_undefined(v: Value, known: List[String]) raises -> Value:
    var ancs = List[String]()
    return _resolve_inner(v.copy(), known.copy(), ancs.copy())


def _contains_fp_at_depth(v: Value, target: String, depth: Int) raises -> Bool:
    if depth > 4:
        return False
    if _fp_prefix(v.copy(), 2) == target:
        return True
    if v.kind == K_STRUCT:
        for nm in v.names:
            if _contains_fp_at_depth(v.vals[nm].copy(), target.copy(), depth + 1):
                return True
        return False
    if v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            if _contains_fp_at_depth(it.copy(), target.copy(), depth + 1):
                return True
        return False
    return False


def _contains_structural_cycle(v: Value) raises -> Bool:
    if v.kind == K_BOTTOM:
        return v.err == "structural cycle detected"
    if v.kind == K_STRUCT:
        for nm in v.names:
            if _contains_structural_cycle(v.vals[nm].copy()):
                return True
        for pv in v.pat_vals:
            if _contains_structural_cycle(pv.copy()):
                return True
        for ev in v.embed_vals:
            if _contains_structural_cycle(ev.copy()):
                return True
        return False
    if v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            if _contains_structural_cycle(it.copy()):
                return True
        return False
    return False


def _resolve_inner(
    v0: Value, known: List[String], ancestors: List[String]
) raises -> Value:
    # Pure reference cycles (a: b, b: a) converge to bottoms naming known
    # identifiers; CUE resolves them to top. Genuinely undefined names stay.
    # Disjuncts that structurally cycle back to an ancestor struct are
    # dropped (the ancestor reference is a structural cycle in CUE).
    var out = v0.copy()
    if out.kind == K_BOTTOM:
        var prefix = "undefined identifier: "
        if (
            out.err.byte_length() > prefix.byte_length()
            and String(out.err[byte = 0 : prefix.byte_length()]) == prefix
        ):
            var nm = String(
                out.err[byte = prefix.byte_length() : out.err.byte_length()]
            )
            for k in known:
                if k == nm:
                    return v_top()
        return out.copy()
    if out.kind == K_STRUCT:
        var my_prefix5 = _fp_prefix(out.copy(), 5)
        var my_prefix = _fp_prefix(out.copy(), 3)
        var my_ancestors = ancestors.copy()
        my_ancestors.append(my_prefix.copy())
        for nm in out.names:
            if (
                out.vals[nm].kind == K_STRUCT
                and _fp_prefix(out.vals[nm].copy(), 5) == my_prefix5
            ):
                out.vals[nm] = v_bottom("structural cycle detected")
                continue
            if out.vals[nm].kind == K_DISJ:
                # Duplicate arms collapse (div over a select that
                # distributes to the same value in every arm).
                var dup_only = len(out.vals[nm].items) > 1
                for di9 in range(1, len(out.vals[nm].items)):
                    if to_cue(
                        out.vals[nm].items[di9].copy()
                    ) != to_cue(out.vals[nm].items[0].copy()):
                        dup_only = False
                        break
                if dup_only:
                    var dup_first = out.vals[nm].items[0].copy()
                    out.vals[nm] = dup_first.copy()
                    continue
                var undsel_alts = String("")
                for tag5 in out.vals[nm].validators:
                    if tag5.byte_length() >= 11 and String(tag5[byte=0:11]) == "__undsel__:":
                        undsel_alts = String(tag5[byte = 11 : tag5.byte_length()])
                        break
                if undsel_alts.byte_length() > 0:
                    var sib_resolved = False
                    for sib5 in out.names:
                        if sib5 == nm:
                            continue
                        var sv5 = out.vals[sib5].copy()
                        if sv5.kind == K_STRUCT:
                            var sc5 = _describe_compact(sv5.copy())
                            var rest5 = undsel_alts.copy()
                            while rest5.byte_length() > 0:
                                var bp5 = -1
                                for ci5 in range(rest5.byte_length() - 2):
                                    if String(rest5[byte = ci5 : ci5 + 3]) == " | ":
                                        bp5 = ci5
                                        break
                                var one5 = ""
                                if bp5 < 0:
                                    one5 = rest5.copy()
                                    rest5 = String("")
                                else:
                                    one5 = String(rest5[byte=0:bp5]).copy()
                                    rest5 = String(
                                        rest5[byte = bp5 + 3 : rest5.byte_length()]
                                    ).copy()
                                if one5 == sc5:
                                    sib_resolved = True
                                    break
                        if sib_resolved:
                            break
                    if not sib_resolved:
                        out.vals[nm] = v_bottom(
                            "unresolved disjunction "
                            + undsel_alts.copy()
                            + " (type struct)"
                        )
                        continue
            var drop_mask = List[Bool]()
            if out.vals[nm].kind == K_DISJ:
                var raw_fp3 = _fp_prefix(out.vals[nm].copy(), 2)
                for mi0 in range(len(out.vals[nm].items)):
                    var memb0 = out.vals[nm].items[mi0].copy()
                    var drop0 = False
                    if memb0.kind == K_STRUCT:
                        # Raw-shape ancestor match: a disjunct whose
                        # depth-3 skeleton equals an ancestor struct's
                        # is the ancestor reference itself (s1a: x: s1a
                        # | int), even after inner snapshots were
                        # partially resolved bottom-up.
                        var mp0 = _fp_prefix(memb0.copy(), 3)
                        for ap0 in my_ancestors:
                            if ap0 == mp0:
                                drop0 = True
                                break
                        # Source identity: the member is a snapshot of
                        # this very struct literal (ancestor reference
                        # re-entering its own definition), regardless
                        # of how far its value was resolved apart.
                        if (
                            len(memb0.src_exprs) > 0
                            and len(out.src_exprs) > 0
                            and _expr_identity(memb0.src_exprs[0].expr())
                            == _expr_identity(out.src_exprs[0].expr())
                        ):
                            drop0 = True
                    if memb0.kind == K_STRUCT:
                        for cn0 in memb0.names:
                            if _contains_fp_at_depth(
                                memb0.vals[cn0].copy(), raw_fp3.copy(), 0
                            ):
                                drop0 = True
                                break
                    elif memb0.kind == K_LIST or memb0.kind == K_DISJ:
                        for it0 in memb0.items:
                            if _contains_fp_at_depth(
                                it0.copy(), raw_fp3.copy(), 0
                            ):
                                drop0 = True
                                break
                    drop_mask.append(drop0)
            var resolved = _resolve_inner(
                out.vals[nm].copy(), known.copy(), my_ancestors.copy()
            )
            if resolved.kind == K_DISJ and len(resolved.items) > 1:
                var kept = List[Value]()
                var new_def = -1
                var disj_fp3 = _fp_prefix(resolved.copy(), 3)
                for mi in range(len(resolved.items)):
                    var member = resolved.items[mi].copy()
                    var mp = _fp_prefix(member.copy(), 3)
                    var is_ancestor = False
                    for ap in my_ancestors:
                        if ap == mp:
                            is_ancestor = True
                            break
                    if is_ancestor:
                        continue
                    if _contains_structural_cycle(member.copy()):
                        continue
                    if mi < len(drop_mask) and drop_mask[mi]:
                        continue
                    if mi == resolved.default_idx:
                        new_def = len(kept)
                    kept.append(member.copy())
                if len(kept) == 0:
                    resolved = v_bottom("structural cycle detected")
                elif len(kept) == 1:
                    resolved = kept[0].copy()
                else:
                    var rd4 = v_disj(kept.copy(), new_def)
                    for tv4 in resolved.validators:
                        rd4.validators.append(tv4.copy())
                    for tb4 in resolved.bounds:
                        rd4.bounds.append(tb4.copy())
                    resolved = rd4.copy()
            out.vals[nm] = resolved.copy()
        return out.copy()
    if out.kind == K_LIST:
        for i in range(len(out.items)):
            out.items[i] = _resolve_inner(
                out.items[i].copy(), known.copy(), ancestors.copy()
            )
        return out.copy()
    if out.kind == K_DISJ:
        var kept_d = List[Value]()
        var new_def_d = -1
        var dropped_d = False
        for i in range(len(out.items)):
            var it_d = out.items[i].copy()
            if it_d.kind == K_BOTTOM:
                var pfx_d = "undefined identifier: "
                if (
                    it_d.err.byte_length() > pfx_d.byte_length()
                    and String(it_d.err[byte = 0 : pfx_d.byte_length()]) == pfx_d
                ):
                    var nm_d = String(
                        it_d.err[byte = pfx_d.byte_length() : it_d.err.byte_length()]
                    )
                    var is_known_d = False
                    for k_d in known:
                        if k_d == nm_d:
                            is_known_d = True
                            break
                    if is_known_d:
                        # Unresolved sibling reference in a disjunct at
                        # resolve time is a structural cycle through
                        # the disjunction: Go eliminates the disjunct
                        # (notify/issue3437 d.a.a), it is not top.
                        dropped_d = True
                        continue
            var res_d = _resolve_inner(
                it_d.copy(), known.copy(), ancestors.copy()
            )
            if i == out.default_idx:
                new_def_d = len(kept_d)
            kept_d.append(res_d.copy())
        if dropped_d and len(kept_d) == 1:
            return kept_d[0].copy()
        if dropped_d and len(kept_d) == 0:
            return v_bottom("structural cycle detected")
        if dropped_d:
            var rd_d = v_disj(kept_d.copy(), new_def_d)
            for tv_d in out.validators:
                rd_d.validators.append(tv_d.copy())
            for tb_d in out.bounds:
                rd_d.bounds.append(tb_d.copy())
            return rd_d.copy()
        out.items = kept_d.copy()
        return out.copy()
    return out.copy()


def _fingerprint(v: Value) raises -> String:
    var budget = List[Int]()
    budget.append(4096)
    return _fingerprint_rec(v, budget)


def _fingerprint_rec(v: Value, mut budget: List[Int]) raises -> String:
    if len(budget) == 0 or budget[0] <= 0:
        return "~"
    budget[0] -= 1
    # Structural serialization for fixpoint convergence. Pattern snapshot
    # lists are excluded: recursive pattern defs (#nesting) grow their
    # stored snapshot by one level per iteration without changing the
    # field structure, which would otherwise never converge.
    if v.kind == K_STRUCT:
        var parts = List[String]()
        for ev in v.embed_vals:
            parts.append("@=" + _fingerprint_rec(ev, budget))
        for nm in v.names:
            parts.append(nm.copy() + "=" + _fingerprint_rec(v.vals[nm], budget))
        var joined = String("")
        for pi in range(len(parts)):
            if pi > 0:
                joined += ","
            joined += parts[pi]
        var extra = String("")
        if v.closed:
            extra += "C"
        for onm in v.optional:
            extra += "?" + onm.copy()
        for rnm in v.required:
            extra += "!" + rnm.copy()
        return "{" + extra.copy() + joined.copy() + "}"
    if v.kind == K_LIST:
        var parts2 = List[String]()
        for it in v.items:
            parts2.append(_fingerprint_rec(it, budget))
        var joined2 = String("")
        for pi2 in range(len(parts2)):
            if pi2 > 0:
                joined2 += ","
            joined2 += parts2[pi2]
        var tail_s = _fingerprint_rec(
            tail_value(v.copy()), budget
        ) if v.open_tail else String("")
        return "[" + joined2.copy() + ";..." + tail_s.copy() + "]"
    if v.kind == K_DISJ:
        var parts3 = List[String]()
        for it3 in v.items:
            parts3.append(_fingerprint_rec(it3, budget))
        var joined3 = String("")
        for pi3 in range(len(parts3)):
            if pi3 > 0:
                joined3 += "|"
            joined3 += parts3[pi3]
        return "(" + joined3.copy() + "#" + String(v.default_idx) + ")"
    if v.kind == K_BOTTOM:
        return "_|_"
    if v.kind == K_BOUND:
        var parts4 = List[String]()
        for it4 in v.items:
            parts4.append(_fingerprint_rec(it4, budget))
        var joined4 = String("")
        for pi4 in range(len(parts4)):
            if pi4 > 0:
                joined4 += "&"
            joined4 += parts4[pi4]
        return v.s.copy() + "<" + joined4.copy() + ">"
    if v.kind == K_INT:
        return "i" + String(v.i)
    if v.kind == K_FLOAT:
        return "f" + String(v.f)
    if v.kind == K_STRING:
        return "s" + v.s.copy()
    if v.kind == K_BYTES:
        return "b" + v.s.copy()
    if v.kind == K_BOOL:
        return "t" if v.b else "F"
    if v.kind == K_NULL:
        return "n"
    return "k" + v.s.copy() + ":" + String(v.kind)


def _has_embed_exprs(v: Value) raises -> Bool:
    if v.kind == K_STRUCT:
        if len(v.embed_exprs) > 0:
            return True
        for nm in v.names:
            if _has_embed_exprs(v.vals[nm]):
                return True
        return False
    if v.kind == K_LIST or v.kind == K_DISJ:
        for it in v.items:
            if _has_embed_exprs(it):
                return True
    return False


def _refresh_embeds(mut v: Value, env: Env) raises:
    var anc_srcs = List[String]()
    _refresh_embeds_rec(v, env, anc_srcs)


def _refresh_embeds_rec(
    mut v: Value, env: Env, mut anc_srcs: List[String]
) raises:
    # Ancestor src-identity guard (Go: a reference to a vertex
    # currently being evaluated is a structural-cycle arc, not a
    # new expansion): a descendant snapshot carrying the same
    # source identity as an ancestor struct is a re-expansion of
    # that ancestor; refreshing its embed exprs re-evaluates the
    # source cascade per level. Skip the subtree; the cycle cuts
    # in _resolve_inner/_cut_fp_cycles bottom the arc.
    var my_src = String("")
    if v.kind == K_STRUCT and len(v.src_exprs) > 0:
        my_src = _expr_identity(v.src_exprs[0].expr())
        if my_src.byte_length() > 0 and my_src in anc_srcs:
            return
    if not _has_embed_exprs(v):
        return
    if _node_count_over(v, 500):
        return
    var child_anc = anc_srcs.copy()
    if my_src.byte_length() > 0:
        child_anc.append(my_src.copy())
    if v.kind == K_STRUCT:
        if len(v.embed_exprs) > 0 and len(v.names) + len(v.embed_vals) < 64:
            var lets0 = Dict[String, Value]()
            var sc = _struct_scope(v.copy(), lets0.copy())
            var _evo = env.copy()
            var env2 = _env_with(_evo, sc)
            var acc = v_top()
            var have = False
            for ev in v.embed_vals:
                acc = unify(acc.copy(), ev.copy())
                have = True
            for ee in v.embed_exprs:
                var rv = collapse_scalar_embed(
                    _scalar_of_env(eval_expr(ee.expr(), env2.copy()), env2.copy())
                )
                if rv.kind == K_BOTTOM or rv.kind == K_STRUCT:
                    continue
                acc = unify(rv.copy(), acc.copy())
                have = True
            v.embed_vals = List[Value]()
            if have:
                v.embed_vals.append(acc.copy())
        for nm in v.names:
            var ch = v.vals[nm].copy()
            _refresh_embeds_rec(ch, env, child_anc)
            v.vals[nm] = ch.copy()
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for i in range(len(v.items)):
            var ch2 = v.items[i].copy()
            _refresh_embeds_rec(ch2, env, child_anc)
            v.items[i] = ch2.copy()


def _refresh_duplicate_field_defs(mut st: Value, fields: List[Field], env: Env) raises:
    if st.kind != K_STRUCT:
        return
    var indices = Dict[String, List[Int]]()
    for i in range(len(fields)):
        var f = fields[i].copy()
        if f.kind != F_FIELD or f.label_expr.kind != E_NULL:
            continue
        if f.name.byte_length() == 0:
            continue
        if f.name not in indices:
            indices[f.name] = List[Int]()
        indices[f.name].append(i)
    for name in indices:
        if len(indices[name]) < 2:
            continue
        if name not in st.vals:
            continue
        # No temporal bottoms and no declaration reads the
        # sibling scope: seeded re-evaluation can only reproduce
        # acc (the fixpoint already unified every declaration).
        # Declarations reading a sibling (or self/the field
        # itself) must still refresh: their fixpoint reads used
        # iteration snapshots, and _prefer_prev_concrete may have
        # discarded the conflict bottom their seeded re-eval
        # produces (cycle/049); seeded re-eval also completes
        # values unified from partner conjuncts (issue599).
        # Go unifies every conjunct of a vertex; a seeded
        # re-eval that disagrees with acc is a real conflict,
        # not a stale snapshot. Structs with embeds/patterns
        # stay conservative (refresh).
        var acc0 = st.vals[name].copy()
        if _temporal_bottom_count(acc0.copy()) == 0:
            var refs_scope = False
            for fi_d in range(len(fields)):
                var fd_av = fields[fi_d].copy()
                if fd_av.kind != F_FIELD:
                    refs_scope = True
                    break
            if not refs_scope:
                for idx_d in indices[name]:
                    var ids_d = List[String]()
                    _collect_all_idents(
                        fields[idx_d].value.copy(), ids_d
                    )
                    for idd in ids_d:
                        if idd == "self" or idd == name:
                            refs_scope = True
                            break
                        if acc0.kind == K_STRUCT and idd in acc0.names:
                            # Nested decls read acc's own fields
                            # through the seeded scope (duplicate
                            # `a` at root; x/y inside it: 049).
                            refs_scope = True
                            break
                        for fi_s in range(len(fields)):
                            var fs_av = fields[fi_s].copy()
                            if (
                                fs_av.kind == F_FIELD
                                and fs_av.name == idd
                            ):
                                refs_scope = True
                                break
                        if refs_scope:
                            break
                    if refs_scope:
                        break
            if not refs_scope:
                continue
        var scope = _struct_scope(st.copy(), Dict[String, Value]())
        var _evo = env.copy()
        var env0 = _env_with(_evo, scope)
        var acc = st.vals[name].copy()
        for idx in indices[name]:
            var f2 = fields[idx].copy()
            var _pss = _prev_seed_scope(acc.copy(), name.copy())
            var _ev0 = env0.copy()
            var env_p = _env_with(_ev0, _pss)
            if acc.kind == K_STRUCT:
                var _sc0 = _struct_scope(acc.copy(), Dict[String, Value]())
                var _evp = env_p.copy()
                env_p = _env_with(_evp, _sc0)
                # Self-reference: ident `name` is this vertex (acc
                # whole), not acc's inner field of the same name
                # (foo: foo: 25|44 / foo: foo — issue3570).
                var self_sc = Dict[String, Value]()
                self_sc[name.copy()] = acc.copy()
                var _evp2 = env_p.copy()
                env_p = _env_with(_evp2, self_sc)
            # Seed the def-src stack: nested references to this same
            # field must take the snapshot, not re-evaluate its source
            # again (each finish pass would otherwise restart the
            # re-evaluation cascade with a fresh stack).
            var _stk = lookup("__def_src_stack__", env_p).s.copy()
            var _dsc = Dict[String, Value]()
            _dsc["__def_src_stack__"] = v_string(_stk + "," + name.copy())
            var _evp3 = env_p.copy()
            env_p = _env_with(_evp3, _dsc)
            var nv = eval_expr(f2.value.copy(), env_p.copy())
            var acc_u = _field_unify(
                st.copy(), name.copy(), acc.copy(), nv.copy(), env_p.copy()
            )
            # Re-unifying a completed disjunction with its own
            # conjuncts cross-multiplies arms (edge selfref: arms
            # eliminated by pattern conflicts resurrect merged).
            # Keep acc when it has no temporal bottoms to resolve
            # and the refresh would only grow the arm count.
            if (
                acc.kind == K_DISJ
                and acc_u.kind == K_DISJ
                and len(acc_u.items) > len(acc.items)
                and _temporal_bottom_count(acc.copy()) == 0
            ):
                pass
            elif (
                acc_u.kind == K_BOTTOM
                and acc.kind != K_BOTTOM
                and acc.kind == K_STRUCT
                and _temporal_bottom_count(acc.copy()) == 0
            ):
                # Seeded re-eval bottomed a clean struct (seed binds
                # the field name to acc itself, not the disjunction
                # it came from): keep the evaluated value.
                pass
            else:
                acc = acc_u.copy()
        st.vals[name] = acc.copy()


def _refresh_template_from_embed_hit(
    mut st: Value, hit: Value, env0: Env, prim: Dict[String, Value]
) raises:
    if hit.kind != K_STRUCT or len(hit.src_exprs) == 0:
        return
    var src = hit.src_exprs[0].expr()
    if src.kind != E_STRUCT:
        return
    for fi in range(len(src.fields)):
        var df = src.fields[fi].copy()
        if df.kind != F_FIELD or df.label_expr.kind != E_NULL:
            continue
        if df.name.byte_length() == 0 or df.name not in st.vals:
            continue
        if df.name in prim:
            continue
        var cur = st.vals[df.name].copy()
        var stale = (
            cur.kind == K_BOTTOM
            or cur.kind == K_TOP
            or cur.kind == K_KIND
            or cur.kind == K_BOUND
            or (cur.kind == K_STRUCT and struct_has(cur, "_"))
        )
        if not stale:
            continue
        var nv = _collapse_error_struct(
            eval_expr(df.value.copy(), env0.copy()).copy()
        ).copy()
        if nv.kind == K_BOTTOM:
            struct_set(st, df.name.copy(), nv.copy())
            continue
        struct_set(st, df.name.copy(), nv.copy())


def _refresh_embed_defs_on_instance(
    mut st: Value, fields: List[Field], env: Env
) raises:
    if st.kind != K_STRUCT:
        return
    var scope = _struct_scope(st.copy(), Dict[String, Value]())
    var _evo = env.copy()
    var env0 = _env_with(_evo, scope)
    var prim = Dict[String, Value]()
    for ni in range(len(st.names)):
        var nm = st.names[ni].copy()
        var fv = st.vals[nm].copy()
        if (
            fv.kind == K_STRING
            or fv.kind == K_BYTES
            or fv.kind == K_INT
            or fv.kind == K_FLOAT
            or fv.kind == K_BOOL
        ):
            prim[nm] = fv.copy()
    if len(prim) > 0:
        var _e0 = env0.copy()
        env0 = _env_with(_e0, prim)
    for f in fields:
        if f.kind != F_EMBED:
            continue
        var idn = String("")
        if f.value.kind == E_IDENT:
            idn = f.value.sval.copy()
        elif (
            f.value.kind == E_BINARY
            and f.value.sval == "&"
            and f.value.children[0].kind == E_IDENT
        ):
            idn = f.value.children[0].sval.copy()
        else:
            continue
        if idn.byte_length() == 0:
            continue
        var hit = lookup(idn.copy(), env0.copy())
        _refresh_template_from_embed_hit(st, hit.copy(), env0.copy(), prim.copy())


def _refresh_embed_defs_tree(mut st: Value, fields: List[Field], env: Env) raises:
    _refresh_embed_defs_on_instance(st, fields, env.copy())
    for f in fields:
        if f.kind != F_FIELD or f.label_expr.kind != E_NULL:
            continue
        if f.name.byte_length() == 0 or f.name not in st.vals:
            continue
        if f.value.kind != E_STRUCT:
            continue
        var ch = st.vals[f.name].copy()
        if ch.kind == K_STRUCT:
            var _sc0 = _struct_scope(st.copy(), Dict[String, Value]())
            var _evo = env.copy()
            var child_env = _env_with(_evo, _sc0)
            _refresh_embed_defs_tree(
                st.vals[f.name], f.value.fields.copy(), child_env
            )


def _refresh_ident_conjunct_fields(mut st: Value, fields: List[Field], env: Env) raises:
    if st.kind != K_STRUCT:
        return
    for f in fields:
        if f.kind != F_FIELD or f.label_expr.kind != E_NULL:
            continue
        if f.value.kind != E_BINARY or f.value.sval != "&":
            continue
        if f.value.children[0].kind != E_IDENT or f.value.children[1].kind != E_STRUCT:
            continue
        # Only single-field right conjuncts (e.g. s & {k: 1}); skip
        # distribution-style structs (S & {A: ..., B: ...}, resolve/043).
        if len(f.value.children[1].fields) != 1:
            continue
        var idn = f.value.children[0].sval.copy()
        if idn.byte_length() > 0:
            var c0 = String(idn[byte=0:1])
            if c0 != String(c0.lower()) and c0 != "_":
                continue
        if f.name not in st.vals:
            continue
        var scope = _struct_scope(st.copy(), Dict[String, Value]())
        var _evo = env.copy()
        var env2 = _env_with(_evo, scope)
        var hit_ref = lookup(f.value.children[0].sval.copy(), env2.copy())
        if hit_ref.kind != K_STRUCT:
            continue
        var src_e = expr_null()
        if len(hit_ref.src_exprs) > 0:
            src_e = hit_ref.src_exprs[0].expr()
        else:
            for f2 in fields:
                if (
                    f2.kind == F_FIELD
                    and f2.label_expr.kind == E_NULL
                    and f2.name == idn
                ):
                    src_e = f2.value.copy()
                    break
            if src_e.kind == E_NULL:
                continue
        var r_ref = eval_expr(f.value.children[1].copy(), env2.copy())
        var hint = unify(hit_ref.copy(), r_ref.copy())
        var l_ref = _reeval_src_with_prev(
            src_e.copy(),
            hit_ref.copy(),
            env2.copy(),
            hint.copy(),
            f.value.children[0].sval.copy(),
        )
        var u = unify(l_ref.copy(), r_ref.copy())
        # Refresh is a re-specialization heuristic: never overwrite a
        # value with one carrying more temporal bottoms (fulleval/021:
        # main evaluation already produced s="ac" via gated re-eval;
        # the refresh re-eval seeded from the outer hint loses it to a
        # temporal bottom). Permanent bottoms (field not allowed from
        # closedness) must still replace (definitions/selectclosed).
        if _temporal_bottom_count(u.copy()) <= _temporal_bottom_count(
            st.vals[f.name].copy()
        ):
            st.vals[f.name] = u.copy()



def _conflict_core(err0: String) -> String:
    var err_t = err0.copy()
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
    return err_t.copy()


def _quoted_values(err0: String) -> List[String]:
    var out = List[String]()
    var i = 0
    while i < err0.byte_length():
        if String(err0[byte=i : i + 1]) == String("\""):
            var j = i + 1
            var buf = String("")
            while j < err0.byte_length() and String(err0[byte=j : j + 1]) != String("\""):
                if String(err0[byte=j : j + 1]) == "\\" and j + 1 < err0.byte_length():
                    j += 1
                buf += String(err0[byte=j : j + 1])
                j += 1
            out.append(buf.copy())
            i = j + 1
        else:
            i += 1
    return out.copy()


def _prefer_prev_concrete(prev: Value, next_v: Value) raises -> Value:
    # Fixpoint monotonicity guard: a fresh rebuild must not regress a
    # concrete scalar field to a bare kind from a later re-evaluation
    # (oscillation between conjunct orders). Keep prev where next is
    # only a kind and prev is concrete; recurse into structs.
    var p = prev.copy()
    var n = next_v.copy()
    if (
        p.kind == K_STRING
        and n.kind == K_STRING
        and p.s != String("")
        and n.s == String("")
    ):
        return p.copy()
    if (
        p.kind == K_LIST
        and n.kind == K_LIST
        and len(p.items) > 0
        and len(n.items) == 0
    ):
        return p.copy()
    if (
        n.kind == K_BOTTOM
        and p.kind != K_BOTTOM
        and _is_temporal_bottom(n.copy())
        # A non-concrete-operand bottom must stick: the prev concrete
        # may come from an earlier iteration whose snapshot operand
        # was not yet typed (issue4251: x=self before the string
        # embed conjunct landed) and would wrongly win forever.
        and not n.err.startswith("non-concrete value")
        and "__unres_local__" not in n.validators
        # Tagged guard arcs are materialized permanent errors
        # (references/incomplete: `if a.b` pending-field bottom
        # must stick, not yield to the prev clean struct).
        and "__guard_err__" not in n.validators
    ):
        return p.copy()
    # Cyclic string equations oscillate bottom<->concrete with growing
    # strings (x: y+"?", y: x+"!" plus a concrete conjunct for x). The
    # prefix guard below never sees two consecutive concrete values.
    # Go's partial evaluation keeps the first concrete value and the
    # first conflict; a later bottom whose conflict quotes the prev
    # concrete, or a later concrete quoted in the prev conflict, is
    # that same oscillation one step grown. Prefer prev in both cases.
    if p.kind == K_STRING and p.s != String("") and n.kind == K_BOTTOM:
        var nc = _conflict_core(n.err.copy())
        if nc.startswith("conflicting values"):
            for q in _quoted_values(nc.copy()):
                if q != p.s and q.startswith(p.s):
                    return p.copy()
    if p.kind == K_BOTTOM and n.kind == K_STRING and n.s != String(""):
        var pc = _conflict_core(p.err.copy())
        if pc.startswith("conflicting values"):
            for q in _quoted_values(pc.copy()):
                if q != n.s and n.s.startswith(q):
                    return p.copy()
    if p.kind == K_BOTTOM and n.kind == K_BOTTOM:
        var pc2 = _conflict_core(p.err.copy())
        var nc2 = _conflict_core(n.err.copy())
        if (
            pc2.startswith("conflicting values")
            and nc2.startswith("conflicting values")
            and nc2.byte_length() > pc2.byte_length()
        ):
            for qn in _quoted_values(nc2.copy()):
                for qp in _quoted_values(pc2.copy()):
                    if qn != qp and qn.startswith(qp):
                        return p.copy()
    if (
        p.kind == K_STRING
        and n.kind == K_STRING
        and p.s != String("")
        and n.s != String("")
        and p.s != n.s
        and (n.s.startswith(p.s) or p.s.startswith(n.s))
    ):
        # Cyclic string equations (x: y+"?", y: x+"!") grow by prefix
        # extensions each simultaneous-update iteration; Go's partial
        # evaluation keeps the first concrete value and conflicts the
        # grown one. Prefer prev on prefix-related change.
        return p.copy()
    if (
        (p.kind == K_INT or p.kind == K_FLOAT)
        and n.kind == K_BOTTOM
    ):
        # Imported conflict (cycle/051 xe2: xe3+2 where xe3 conflicts):
        # Go's partial evaluation computes dependents from the
        # referenced vertex's value before the conflicting conjunct
        # lands, so the dependent keeps its concrete value; only a
        # conflict quoting the field's own prev value is local.
        var nc3 = _conflict_core(n.err.copy())
        if nc3.startswith("conflicting values "):
            var rest3 = String(
                nc3[byte = 19 : nc3.byte_length()]
            )
            var ptxt = describe(p.copy())
            var quoted = False
            var tok3 = String("")
            var parts3 = List[String]()
            var ri3 = 0
            while ri3 <= rest3.byte_length():
                if ri3 == rest3.byte_length() or String(
                    rest3[byte=ri3 : ri3 + 1]
                ) == " ":
                    if tok3.byte_length() > 0:
                        parts3.append(tok3.copy())
                        tok3 = String("")
                else:
                    tok3 += String(rest3[byte=ri3 : ri3 + 1])
                ri3 += 1
            for t3 in parts3:
                if t3 == ptxt:
                    quoted = True
                    break
            if not quoted:
                return p.copy()
    if n.kind == K_KIND and (
        p.kind == K_STRING
        or p.kind == K_BYTES
        or p.kind == K_INT
        or p.kind == K_FLOAT
        or p.kind == K_BOOL
        or p.kind == K_NULL
    ):
        return p.copy()
    if p.kind == K_STRUCT and n.kind == K_STRUCT:
        for nm in p.names:
            if nm in n.vals:
                var pv5 = p.vals[nm].copy()
                var nv5 = n.vals[nm].copy()
                # Guard-arc oscillation (issue4535 embedded): prev
                # materialized guard fields cleanly, next carries a
                # stale snapshot guard arc and lost those fields.
                # Prefer prev wholesale; permanent arcs (countN)
                # are not temporal-counted and unaffected.
                var prefer_prev5 = False
                if (
                    pv5.kind == K_STRUCT
                    and nv5.kind == K_STRUCT
                    and _temporal_bottom_count(pv5.copy()) == 0
                    and _temporal_bottom_count(nv5.copy()) > 0
                ):
                    for pn5 in pv5.names:
                        if pn5 != "_" and pn5 not in nv5.vals:
                            prefer_prev5 = True
                            break
                if prefer_prev5:
                    struct_set(n, nm, pv5.copy())
                    if nm in p.present_fields and nm not in n.present_fields:
                        n.present_fields.append(nm.copy())
                    continue
                var merged = _prefer_prev_concrete(
                    p.vals[nm].copy(), n.vals[nm].copy()
                )
                struct_set(n, nm, merged.copy())
                # Presence is monotone (Go arcs only gain members):
                # a field present in prev stays present in next even
                # when this iteration's guard stopped applying its
                # body (exists post-check reads presence at tail).
                if nm in p.present_fields and nm not in n.present_fields:
                    n.present_fields.append(nm.copy())
    if p.kind == K_DISJ and n.kind == K_DISJ and len(p.items) == len(n.items):
        for ai in range(len(n.items)):
            n.items[ai] = _prefer_prev_concrete(
                p.items[ai].copy(), n.items[ai].copy()
            )
    return n.copy()


def _propagate_req_tag(dst: Value, src: Value) -> Value:
    var out = dst.copy()
    for tg in src.validators:
        if tg.startswith("__reqmissing__:") and tg not in out.validators:
            out.validators.append(tg.copy())
    return out.copy()


def _struct_depth_go(v: Value, cur: Int, cap: Int) raises -> Int:
    if cur > cap:
        return cur
    if v.kind == K_STRUCT:
        var mx = cur
        for nm in v.names:
            var d = _struct_depth_go(v.vals[nm], cur + 1, cap)
            if d > mx:
                mx = d
            if mx > cap:
                return mx
        for pv in v.pat_vals:
            var dp = _struct_depth_go(pv.copy(), cur + 1, cap)
            if dp > mx:
                mx = dp
            if mx > cap:
                return mx
        return mx
    if v.kind == K_LIST or v.kind == K_DISJ:
        var mx2 = cur
        for it in v.items:
            var d2 = _struct_depth_go(it, cur + 1, cap)
            if d2 > mx2:
                mx2 = d2
            if mx2 > cap:
                return mx2
        if v.kind == K_LIST and v.open_tail:
            var d3 = _struct_depth_go(tail_value(v.copy()), cur + 1, cap)
            if d3 > mx2:
                mx2 = d3
        return mx2
    return cur


def _cut_fp_cycles(v: Value, depth: Int) raises -> Value:
    # Loop-internal form of the repeated-prefix cut in _resolve_inner:
    # a child struct whose depth-5 fingerprint prefix equals its
    # parent's is a re-expansion of the parent snapshot (structural
    # cycle). Bottoming it inside the fixpoint makes the snapshot
    # stabilize instead of growing one level per iteration (Go:
    # a reference to a vertex currently being evaluated is a
    # structural cycle at that arc, not a new expansion).
    return _cut_fp_cycles_a(v.copy(), depth, List[String]())


def _cut_fp_cycles_a(
    v: Value, depth: Int, anc: List[String]
) raises -> Value:
    if depth > 12:
        return v.copy()
    if v.kind == K_STRUCT:
        var my_pre = _fp_prefix(v.copy(), 5)
        if my_pre in anc:
            # Pattern-only repeats stay symbolic-empty (the pattern
            # instance vertex is shared in Go, not a cycle error);
            # named-struct repeats are structural cycles.
            if len(v.names) == 0 and len(v.pat_vals) > 0:
                return v_struct()
            return v_bottom("structural cycle detected")
        var out = v.copy()
        var child_anc = anc.copy()
        child_anc.append(my_pre.copy())
        for nm in out.names:
            var child = out.vals[nm].copy()
            if child.kind == K_STRUCT and _fp_prefix(child.copy(), 5) == my_pre:
                if len(child.names) == 0 and len(child.pat_vals) > 0:
                    out.vals[nm] = v_struct()
                else:
                    out.vals[nm] = v_bottom("structural cycle detected")
            else:
                out.vals[nm] = _cut_fp_cycles_a(
                    child.copy(), depth + 1, child_anc.copy()
                )
        for pi_p in range(len(out.pat_vals)):
            out.pat_vals[pi_p] = _cut_fp_cycles_a(
                out.pat_vals[pi_p].copy(), depth + 1, child_anc.copy()
            )
        return out.copy()
    if v.kind == K_LIST or v.kind == K_DISJ:
        var out2 = v.copy()
        for ii in range(len(v.items)):
            out2.items[ii] = _cut_fp_cycles_a(
                v.items[ii].copy(), depth + 1, anc.copy()
            )
        if v.kind == K_LIST and v.open_tail and len(v.tail_vals) > 0:
            # Tail re-expansion ([...#AnyA] tails): a tail struct whose
            # prefix repeats an ancestor struct's is the same vertex
            # unfolding through the list tail (issue599). The in-loop
            # result keeps the tail symbolic (top) rather than a
            # bottom: Go leaves the tail vertex shared, unexpanded.
            var tv = tail_value(v.copy())
            if tv.kind == K_STRUCT and _fp_prefix(tv.copy(), 5) in anc:
                set_tail(out2, v_top())
            else:
                set_tail(
                    out2,
                    _cut_fp_cycles_a(tv.copy(), depth + 1, anc.copy()),
                )
        return out2.copy()
    return v.copy()


def _cut_snapshot_repeats(cur: Value, prev: Value) raises -> Value:
    # A child whose fingerprint equals the parent's previous-iteration
    # fingerprint is a snapshot re-expansion of the parent itself
    # (structural cycle through a sibling reference, e.g.
    # _schema: close({foo?: _schema}) embedded under {{_schema}}):
    # each Jacobi iteration copies the parent snapshot one level
    # deeper instead of bottoming at the arc. Go detectCycle: a
    # reference to a vertex still being evaluated is a structural
    # cycle at that arc, not a new expansion.
    if cur.kind == K_STRUCT and prev.kind == K_STRUCT:
        var out = cur.copy()
        var prev_fp = _fingerprint(prev)
        for nm in out.names:
            var child = out.vals[nm].copy()
            if child.kind == K_STRUCT and _fingerprint(child) == prev_fp:
                out.vals[nm] = v_bottom("structural cycle detected")
            elif nm in prev.vals:
                out.vals[nm] = _cut_snapshot_repeats(
                    child.copy(), prev.vals[nm].copy()
                )
        return out.copy()
    if cur.kind == K_LIST or cur.kind == K_DISJ:
        if prev.kind == cur.kind and len(prev.items) == len(cur.items):
            var out2 = cur.copy()
            for ii in range(len(cur.items)):
                out2.items[ii] = _cut_snapshot_repeats(
                    cur.items[ii].copy(), prev.items[ii].copy()
                )
            if (
                cur.kind == K_LIST
                and cur.open_tail
                and prev.open_tail
                and len(cur.tail_vals) > 0
                and len(prev.tail_vals) > 0
            ):
                set_tail(
                    out2,
                    _cut_snapshot_repeats(
                        tail_value(cur.copy()), tail_value(prev.copy())
                    ),
                )
            return out2.copy()
    return cur.copy()


def _break_repeated_paths(
    v: Value, names: List[String], fps: List[String]
) raises -> Value:
    # Structural cycles (settings.controller = ancestor #Controller):
    # the same field name reappears along a path with the same
    # fingerprint prefix. Go reports a structural cycle error at the
    # repeated vertex instead of expanding it forever.
    if v.kind == K_STRUCT:
        var out = v.copy()
        for nm in v.names:
            var child = v.vals[nm].copy()
            var fp = _fingerprint(child)
            var pre = fp.copy()
            if pre.byte_length() > 12:
                pre = String(pre[byte=0:12]).copy()
            var repeated = False
            for pi2 in range(len(names)):
                if names[pi2] == nm and fps[pi2] == pre:
                    repeated = True
                    break
            if repeated:
                out.vals[nm] = v_bottom("structural cycle detected")
                continue
            var nn = names.copy()
            nn.append(nm.copy())
            var nf = fps.copy()
            nf.append(pre.copy())
            out.vals[nm] = _break_repeated_paths(child.copy(), nn.copy(), nf.copy())
        return out.copy()
    if v.kind == K_LIST or v.kind == K_DISJ:
        var out2 = v.copy()
        for ii in range(len(v.items)):
            out2.items[ii] = _break_repeated_paths(
                v.items[ii].copy(), names.copy(), fps.copy()
            )
        return out2.copy()
    return v.copy()


def _collect_all_idents(e: Expr, mut out: List[String]):
    if e.kind == E_IDENT:
        out.append(e.sval.copy())
        return
    for c in e.children:
        _collect_all_idents(c.copy(), out)
    for a in e.args:
        _collect_all_idents(a.copy(), out)
    for el in e.elems:
        _collect_all_idents(el.copy(), out)
    for f in e.fields:
        _collect_all_idents(f.value.copy(), out)
        _collect_all_idents(f.label_expr.copy(), out)
        _collect_all_idents(f.cond.copy(), out)
        _collect_all_idents(f.guard_expr.copy(), out)


def _skip_clean_expr(e0: Expr) -> Bool:
    # True when a subtree contains no dynamic labels and no
    # comprehensions. Plain fields (including lets) and embeds
    # are allowed: their values contribute idents to field_deps,
    # and the subtree fixpoint (including embed
    # respecialization against its own self snapshot and let
    # recomputation) resolves them deterministically from the
    # same env_in plus the tracked sibling scopes. Comprehension
    # subtrees stay ineligible: their guards can commit answers
    # that only the finish-pass stale-conditional scan may judge
    # against the finalized configuration. Such subtrees are
    # eligible for dep-based dirty-skip in eval_struct.
    var stack = List[Expr]()
    stack.append(e0.copy())
    while len(stack) > 0:
        var e = stack[len(stack) - 1].copy()
        _ = stack.pop()
        if e.kind == E_STRUCT:
            for f in e.fields:
                if f.kind == F_IF or f.kind == F_FOR:
                    return False
                elif (
                    f.kind != F_FIELD
                    and f.kind != F_EMBED
                    or f.label_expr.kind != E_NULL
                ):
                    return False
                else:
                    stack.append(f.value.copy())
        else:
            for c in e.children:
                stack.append(c.copy())
            for c in e.args:
                stack.append(c.copy())
            for c in e.elems:
                stack.append(c.copy())
    return True


def _expr_has_alias(e0: Expr) -> Bool:
    var stack = List[Expr]()
    stack.append(e0.copy())
    while len(stack) > 0:
        var e = stack[len(stack) - 1].copy()
        _ = stack.pop()
        if e.kind == E_ALIAS:
            return True
        for f in e.fields:
            stack.append(f.value.copy())
            stack.append(f.label_expr.copy())
            stack.append(f.cond.copy())
            stack.append(f.guard_expr.copy())
        for c in e.children:
            stack.append(c.copy())
        for c in e.args:
            stack.append(c.copy())
        for c in e.elems:
            stack.append(c.copy())
    return False


def _struct_fast_ok(fields: List[Field], env: Env) raises -> Bool:
    # Single-pass safe: static unique field names, no lets/embeds/
    # comprehensions at this level, no field value mentions a sibling
    # name or `self`, no aliases (which bind names across fields), and
    # no prev/patch conjunct machinery in env. Iteration snapshots
    # then cannot change any field's evaluation.
    if len(fields) == 0:
        return False
    for layer in env:
        if "__cue_prev__" in layer or "__cue_conjunct_patch__" in layer:
            return False
    var names = List[String]()
    for f in fields:
        if (
            f.kind != F_FIELD
            or f.is_let
            or f.label_expr.kind != E_NULL
            or f.name.byte_length() == 0
        ):
            return False
        if f.name in names:
            return False
        names.append(f.name.copy())
    for f in fields:
        if _expr_has_alias(f.value.copy()):
            return False
        var ids = List[String]()
        _collect_all_idents(f.value.copy(), ids)
        for idn in ids:
            if idn == "self" or idn in names:
                return False
            # Iteration-sensitive: an ident currently resolving to a
            # bottom (absent, or an optional-field synthetic) may
            # resolve differently in later fixpoint iterations, and
            # consumers observe the snapshot either way.
            if lookup(idn.copy(), env).kind == K_BOTTOM:
                return False
    return True


def _eval_struct_fast(fields: List[Field], mut env: Env) raises -> Value:
    # Mirrors fixpoint iteration 0 exactly (empty snapshot scope,
    # per-field conjunct merge, end-of-iteration passes) minus the
    # machinery iterations >= 1 would repeat unchanged.
    var env_in = _env_with_sibling_conjuncts(fields.copy(), env)
    var st = v_struct()
    var lets = Dict[String, Value]()
    var _sc0 = _struct_scope(st.copy(), lets.copy())
    var _evi = env_in.copy()
    var local = _env_with(_evi, _sc0)
    for f in fields:
        var fc = f.copy()
        _ = _apply_field(st, fc, local)
        _merge_conjunct_fields(st, env_in, False)
    _refresh_embeds(st, local)
    if not _node_count_over(st, 2000):
        st = _prefer_prev_concrete(v_struct(), st.copy())
        if _struct_depth_go(st, 0, 6) > 5:
            st = _cut_fp_cycles(st.copy(), 0)
    return _eval_struct_finish(
        st.copy(), fields.copy(), env_in.copy(), lets.copy(), False,
        v_struct(), String(""),
    )


def eval_struct(fields: List[Field], mut env: Env) raises -> Value:
    if _struct_fast_ok(fields, env):
        return _eval_struct_fast(fields, env)
    # Fresh struct per iteration: a bottom produced by an early iteration
    # (e.g. a forward reference not yet in scope) must not stick via
    # unification with the value the next iteration computes.
    var st = v_struct()
    var lets = Dict[String, Value]()
    var prev_nodes = 0
    var prev_depth = 0
    var growth_streak = 0
    # Consume a "__cue_prev__" scope entry (seeded by _apply_field with
    # this struct's value from earlier conjuncts): merged UNDER the
    # fresh scope each iteration (scope-only; result built fresh).
    var have_prev = False
    var prev_st = v_struct()
    var prev_field_name = String("")
    var env_in = _env_with_sibling_conjuncts(fields.copy(), env)
    for i in range(len(env_in) - 1, -1, -1):
        if "__cue_prev__" in env_in[i]:
            var pv0 = env_in[i]["__cue_prev__"].copy()
            if pv0.kind == K_STRUCT:
                have_prev = True
                prev_st = pv0.copy()
                if "__cue_prev_field__" in env_in[i]:
                    prev_field_name = env_in[i]["__cue_prev_field__"].s.copy()
            var env2 = Env()
            for j in range(len(env_in)):
                if j != i:
                    env2.append(env_in[j].copy())
            env_in = env2.copy()
            break
    var seen_fps = List[String]()
    var prev_fp = _fingerprint(st)
    var patch_here = _conjunct_patch(env_in)
    if patch_here:
        var env_stripped = Env()
        for li in range(len(env_in)):
            var lay = env_in[li].copy()
            if "__cue_conjunct_patch__" in lay:
                lay["__cue_conjunct_patch__"] = v_bool(False)
            env_stripped.append(lay.copy())
        env_in = env_stripped.copy()
    # Dirty tracking: a field declaration only needs re-evaluation
    # when a sibling it references changed since it last ran.
    # Ancestor iterations otherwise re-evaluate unchanged subtrees
    # from scratch every pass (bulk issue3638).
    var yielded_names = List[String]()
    _yieldable_names(fields.copy(), yielded_names)
    var struct_has_embed = False
    var struct_has_if = False
    for f0 in fields:
        if f0.kind == F_EMBED:
            struct_has_embed = True
        if f0.kind == F_IF:
            struct_has_if = True
    var sibling_names = List[String]()
    var let_names = List[String]()
    for f0 in fields:
        if f0.kind == F_FIELD and f0.name not in sibling_names:
            sibling_names.append(f0.name.copy())
        if f0.kind == F_FIELD and f0.is_let and f0.name not in let_names:
            let_names.append(f0.name.copy())
    var field_deps = List[List[String]]()
    var field_eligible = List[Bool]()
    var field_eligible_struct = List[Bool]()
    var first_decl_idx = Dict[String, Int]()
    var decl_counts = Dict[String, Int]()
    for f0c in fields:
        if f0c.kind == F_FIELD and not f0c.is_let:
            if f0c.name in decl_counts:
                decl_counts[f0c.name.copy()] = decl_counts[f0c.name.copy()] + 1
            else:
                decl_counts[f0c.name.copy()] = 1
    for fi0 in range(len(fields)):
        var f0 = fields[fi0].copy()
        var deps0 = List[String]()
        var ids0 = List[String]()
        if (
            (f0.kind == F_FIELD and not f0.is_let)
            or (f0.kind == F_EMBED and f0.value.kind != E_ELLIPSIS)
        ):
            _collect_all_idents(f0.value.copy(), ids0)
            for id0 in ids0:
                if id0 in sibling_names and id0 not in deps0:
                    deps0.append(id0.copy())
            if "self" in ids0 and "self" not in deps0:
                deps0.append("self")
            if struct_has_embed and f0.kind == F_FIELD and not f0.is_let:
                # An embed may contribute fields that unify into this
                # field's value; track every sibling (and self) so the
                # skip fires only once the whole struct is stable.
                for sn2 in sibling_names:
                    if sn2 not in deps0:
                        deps0.append(sn2.copy())
                if "self" not in deps0:
                    deps0.append("self")
        field_deps.append(deps0.copy())
        var elig0 = (
            (
                f0.kind == F_FIELD
                and not f0.is_let
                and f0.label_expr.kind == E_NULL
                and not struct_has_embed
                and f0.name not in yielded_names
            ) or (
                f0.kind == F_EMBED and f0.value.kind != E_ELLIPSIS
            )
        ) and len(ids0) == 0
        field_eligible.append(elig0)
        # Fields with tracked sibling/self deps may also dirty-skip
        # (not only struct literals): the result is a deterministic
        # function of the referenced scope fingerprints in
        # field_deps, provided the previous value is bottom-free
        # (checked per iteration in name_clean) and snapshot
        # seedings cannot reach it (single declaration, no
        # self-name reference, no lets/aliases/patterns/embeds in
        # the subtree, no reference to a same-struct let, whose
        # value is not fingerprint-tracked).
        var refs_let0 = False
        for idl0 in ids0:
            if idl0 in let_names:
                refs_let0 = True
                break
        var elig_s0 = (
            f0.kind == F_FIELD
            and not f0.is_let
            and f0.label_expr.kind == E_NULL
            and f0.name not in yielded_names
            and decl_counts[f0.name.copy()] == 1
            and f0.name not in ids0
            and not refs_let0
            and not _expr_has_alias(f0.value.copy())
            and _skip_clean_expr(f0.value.copy())
        )
        field_eligible_struct.append(elig_s0)
        if f0.kind == F_FIELD and not f0.is_let and f0.name not in first_decl_idx:
            first_decl_idx[f0.name.copy()] = fi0
    var dep_fps_at_eval = List[String]()
    for fi0 in range(len(fields)):
        dep_fps_at_eval.append("\x03never")
    var carried_pending = v_top()
    for iter_no in range(20):
        var scope = _struct_scope(st, lets)
        if have_prev:
            var psc2 = _struct_scope(prev_st.copy(), lets)
            for kk in scope:
                if (
                    kk in psc2
                    and psc2[kk].kind == K_STRUCT
                    and scope[kk].kind == K_STRUCT
                ):
                    if (
                        not scope[kk].closed
                        and not scope[kk].deep_closed
                        and len(scope[kk].names) == 0
                        and (psc2[kk].closed or psc2[kk].deep_closed)
                    ):
                        # Fresh open value wins over closed prev for
                        # reference scope: prev closedness (from a
                        # deep-closed definition copy) must not make
                        # sibling operands reject fields (issue3330
                        # simplified: {n:3} & g with g: {}).
                        psc2[kk] = scope[kk].copy()
                    else:
                        var u0 = unify(psc2[kk].copy(), scope[kk].copy())
                        psc2[kk] = _propagate_req_tag(
                            u0.copy() if u0.kind != K_BOTTOM else scope[kk].copy(),
                            scope[kk].copy(),
                        )
                elif kk in psc2:
                    if kk.byte_length() > 0 and String(kk[byte=0:1]) == "[":
                        psc2[kk] = scope[kk].copy()
                    elif (
                        scope[kk].kind == K_BOTTOM
                        and "cannot reference optional field: " in scope[kk].err
                        and psc2[kk].kind != K_BOTTOM
                        and prev_field_name.byte_length() == 0
                    ):
                        # _struct_scope's synthetic optional bottom
                        # must not poison a concrete prev value: the
                        # prev conjunct declared the field present
                        # (issue4535 optional guard re-evaluation).
                        psc2[kk] = _propagate_req_tag(
                            psc2[kk].copy(), scope[kk].copy()
                        )
                    elif (
                        psc2[kk].kind == K_DISJ
                        and scope[kk].kind == K_DISJ
                        and _fingerprint(psc2[kk])
                        == _fingerprint(scope[kk])
                    ):
                        # Identical disjunction snapshots: pairwise
                        # unify cross-multiplies arms spuriously
                        # (inDisjunctions #Def 2 arms -> 4).
                        psc2[kk] = _propagate_req_tag(
                            psc2[kk].copy(), scope[kk].copy()
                        )
                    else:
                        var u1 = unify(psc2[kk].copy(), scope[kk].copy())
                        psc2[kk] = _propagate_req_tag(
                            u1.copy() if u1.kind != K_BOTTOM else scope[kk].copy(),
                            scope[kk].copy(),
                        )
                else:
                    psc2[kk] = scope[kk].copy()
            scope = psc2.copy()
        var cur_dep_fp = Dict[String, String]()
        if not patch_here:
            for sn in sibling_names:
                if sn in scope:
                    cur_dep_fp[sn.copy()] = _fingerprint(scope[sn])
                else:
                    cur_dep_fp[sn.copy()] = "\x01missing"
            if "self" in scope:
                cur_dep_fp["self"] = _fingerprint(scope["self"])
            else:
                cur_dep_fp["self"] = "\x01missing"
        var name_clean = Dict[String, Bool]()
        if not patch_here:
            for sn in sibling_names:
                name_clean[sn.copy()] = True
            for fi2 in range(len(fields)):
                var f2 = fields[fi2].copy()
                if f2.kind != F_FIELD or f2.is_let:
                    continue
                if f2.name not in name_clean:
                    continue
                if not field_eligible[fi2] and not field_eligible_struct[fi2]:
                    name_clean[f2.name.copy()] = False
                    continue
                if field_eligible_struct[fi2] and not field_eligible[fi2]:
                    if f2.name not in st.vals or _contains_bottom(
                        st.vals[f2.name.copy()]
                    ):
                        name_clean[f2.name.copy()] = False
                        continue
                if f2.name in st.vals and _temporal_bottom_count(
                    st.vals[f2.name.copy()]
                ) > 0:
                    # A temporal bottom (e.g. a guard that read an
                    # ununified sibling) may vanish on re-evaluation
                    # once conjuncts land; never dirty-skip it.
                    name_clean[f2.name.copy()] = False
                    continue
                if dep_fps_at_eval[fi2] == "\x03never":
                    name_clean[f2.name.copy()] = False
                    continue
                var joined2 = String("")
                for d2 in field_deps[fi2]:
                    if d2 in cur_dep_fp:
                        joined2 += cur_dep_fp[d2].copy()
                    else:
                        joined2 += "\x01missing"
                    joined2 += "\x02"
                if joined2 != dep_fps_at_eval[fi2]:
                    name_clean[f2.name.copy()] = False
        var local = _env_with(env_in, scope)
        var next_st = v_struct()
        var pending_disj = v_top()
        var next_lets = Dict[String, Value]()
        for name in lets:
            next_lets[name] = lets[name].copy()
        var blown = False
        for fi in range(len(fields)):
            var f = fields[fi].copy()
            if f.kind == F_FIELD and f.is_let:
                var nv = eval_expr(f.value.copy(), local.copy())
                next_lets[f.name] = nv.copy()
                # Gauss-Seidel: later fields this iteration read the
                # fresh let value from the scope layer, not the
                # previous iteration snapshot.
                var ref _top_let = local[len(local) - 1]
                _top_let[f.name.copy()] = nv.copy()
            elif f.kind == F_EMBED and f.value.kind != E_ELLIPSIS:
                var emb_deps = field_deps[fi].copy()
                var emb_joined_r = String("")
                for d_e in emb_deps:
                    if d_e in cur_dep_fp:
                        emb_joined_r += cur_dep_fp[d_e].copy()
                    else:
                        emb_joined_r += "\x01missing"
                    emb_joined_r += "\x02"
                var ev = v_top()
                var skip_embed = (
                    not patch_here
                    and field_eligible[fi]
                    and dep_fps_at_eval[fi] != "\x03never"
                    and emb_joined_r == dep_fps_at_eval[fi]
                )
                if skip_embed:
                    if len(fields) == 1 and st.kind == K_FUNC:
                        # Single validator embed: the struct collapsed
                        # to the FUNC itself (see K_FUNC branch below);
                        # carry the func, not the empty struct shell.
                        next_st.kind = K_FUNC
                        next_st.s = st.s.copy()
                        next_st.i = st.i
                        next_st.f = st.f
                        next_st.items = st.items.copy()
                    # Re-specialize carried struct embeds against the
                    # current self (mirrors _apply_field): a snapshot
                    # embed's guards may resolve once conjuncts land
                    # (issue4535 embedded: close({x}) & {k: 1}).
                    var carried_embeds = List[Value]()
                    var respecialized = False
                    var respec_has_err_arc = False
                    for evv in st.embed_vals:
                        var carried_ev = evv.copy()
                        if (
                            carried_ev.kind == K_STRUCT
                            and len(carried_ev.src_exprs) > 0
                        ):
                            var self_hint2 = _self_from_env(local.copy())
                            if (
                                self_hint2.kind == K_STRUCT
                                and len(self_hint2.names) > 0
                            ):
                                var hint_e2 = unify(
                                    carried_ev.copy(), self_hint2.copy()
                                )
                                if hint_e2.kind != K_STRUCT:
                                    hint_e2 = self_hint2.copy()
                                var re_c = _reeval_src_with_prev(
                                    carried_ev.src_exprs[0].expr(),
                                    carried_ev.copy(),
                                    local.copy(),
                                    hint_e2.copy(),
                                    String(""),
                                )
                                if re_c.kind == K_STRUCT:
                                    carried_ev = re_c.copy()
                                    respecialized = True
                                    if struct_has(carried_ev.copy(), "_"):
                                        respec_has_err_arc = True
                        carried_embeds.append(carried_ev.copy())
                        next_st.embed_vals.append(carried_ev.copy())
                    # Carry the `_` error member a bottomed embed
                    # recorded last iteration (it lives in vals, not
                    # embed_vals): dropping it would silently erase
                    # countN/existsN/guard errors for pure embeds.
                    # A clean re-specialization supersedes it.
                    if (
                        not struct_has_if
                        and "_" in st.vals
                        and "_" not in next_st.vals
                        and not (respecialized and not respec_has_err_arc)
                    ):
                        struct_set(next_st, "_", st.vals["_"].copy())
                    for eee in st.embed_exprs:
                        next_st.embed_exprs.append(eee.copy())
                    var emb_names = List[String]()
                    for evv2 in carried_embeds:
                        if evv2.kind == K_STRUCT:
                            for nm2 in evv2.names:
                                if nm2 not in emb_names:
                                    emb_names.append(nm2.copy())
                    for nm_e in emb_names:
                        if nm_e in next_st.vals:
                            continue
                        var src_val = v_top()
                        var found_val = False
                        if respecialized:
                            for cev in carried_embeds:
                                if cev.kind == K_STRUCT and struct_has(
                                    cev.copy(), nm_e.copy()
                                ):
                                    src_val = struct_get(cev.copy(), nm_e.copy())
                                    found_val = True
                                    break
                        if not found_val:
                            if nm_e not in st.vals:
                                continue
                            src_val = st.vals[nm_e].copy()
                        struct_set(next_st, nm_e.copy(), src_val.copy())
                        var in_opt_e = nm_e in st.optional
                        var in_req_e = nm_e in st.required
                        var in_pres_e = nm_e in st.present_fields
                        if respecialized:
                            for cev2 in carried_embeds:
                                if cev2.kind == K_STRUCT:
                                    if nm_e in cev2.optional:
                                        in_opt_e = True
                                    if nm_e in cev2.required:
                                        in_req_e = True
                                    if nm_e in cev2.present_fields:
                                        in_pres_e = True
                        if in_opt_e:
                            struct_add_optional(next_st, nm_e.copy())
                        if in_req_e:
                            struct_add_required(next_st, nm_e.copy())
                        if in_pres_e and nm_e not in next_st.present_fields:
                            next_st.present_fields.append(nm_e.copy())
                    pending_disj = unify(pending_disj.copy(), carried_pending.copy())
                else:
                    dep_fps_at_eval[fi] = emb_joined_r.copy()
                    ev = eval_expr(f.value.copy(), local.copy())
                # Struct-distribution (pending_disj) is correct for
                # struct/scalar alts; list alts are scalar embeds
                # (fulleval/012) and must not distribute the struct.
                var disj_all_struct = ev.kind == K_DISJ
                if disj_all_struct:
                    for oi2 in ev.items:
                        if oi2.kind != K_STRUCT:
                            disj_all_struct = False
                            break
                if disj_all_struct:
                    var opened = List[Value]()
                    for oi in ev.items:
                        if oi.kind == K_STRUCT and oi.closed:
                            opened.append(_open_deep(oi.copy()))
                        else:
                            opened.append(oi.copy())
                    var evod = v_disj(opened.copy(), ev.default_idx)
                    pending_disj = unify(pending_disj.copy(), evod.copy())
                elif ev.kind == K_FUNC and len(fields) == 1:
                    next_st.kind = K_FUNC
                    next_st.s = ev.s.copy()
                    next_st.i = ev.i
                    next_st.f = ev.f
                    next_st.items = ev.items.copy()
                elif skip_embed:
                    pass
                else:
                    _ = _apply_field(next_st, f.copy(), local)
            else:
                var skip_field = (
                    not patch_here
                    and f.kind == F_FIELD
                    and not f.is_let
                    and (field_eligible[fi] or field_eligible_struct[fi])
                    and f.name in name_clean
                    and name_clean[f.name]
                )
                if skip_field:
                    if first_decl_idx[f.name] == fi and f.name in st.vals:
                        struct_set(next_st, f.name.copy(), st.vals[f.name].copy())
                        if f.name in st.optional:
                            struct_add_optional(next_st, f.name.copy())
                        if f.name in st.required:
                            struct_add_required(next_st, f.name.copy())
                        if (
                            f.name in st.present_fields
                            and f.name not in next_st.present_fields
                        ):
                            next_st.present_fields.append(f.name.copy())
                else:
                    var env4_pushes = 0
                    if (
                        f.kind == F_FIELD
                        and f.value.kind == E_BINARY
                        and f.value.sval == "&"
                        and f.value.children[0].kind == E_IDENT
                    ):
                        var sibn = f.value.children[0].sval.copy()
                        if sibn in next_st.vals:
                            var sc_sib = Dict[String, Value]()
                            sc_sib[sibn] = next_st.vals[sibn].copy()
                            local.append(sc_sib^)
                            env4_pushes += 1
                    if (
                        f.kind == F_FIELD
                        and f.label_expr.kind == E_NULL
                        and (
                            f.value.kind != E_STRUCT
                            or not _fields_have_pattern(f.value.fields)
                        )
                        and f.name in st.vals
                        and st.vals[f.name].kind == K_STRUCT
                        and not _struct_has_patterns(st.vals[f.name].copy())
                    ):
                        var _pss = _prev_seed_scope(st.vals[f.name].copy(), f.name.copy())
                        while env4_pushes > 0:
                            _ = local.pop()
                            env4_pushes -= 1
                        local.append(_pss^)
                        env4_pushes += 1
                    if (
                        f.kind == F_FIELD
                        and f.label_expr.kind == E_NULL
                        and f.name.byte_length() > 0
                        and struct_has(next_st, f.name.copy())
                    ):
                        var sc_conj = Dict[String, Value]()
                        sc_conj[f.name.copy()] = struct_get(next_st, f.name.copy()).copy()
                        local.append(sc_conj^)
                        env4_pushes += 1
                    _ = _apply_field(next_st, f.copy(), local)
                    while env4_pushes > 0:
                        _ = local.pop()
                        env4_pushes -= 1
                    if field_eligible[fi] or field_eligible_struct[fi]:
                        var joined_r = String("")
                        for d_r in field_deps[fi]:
                            if d_r in cur_dep_fp:
                                joined_r += cur_dep_fp[d_r].copy()
                            else:
                                joined_r += "\x01missing"
                            joined_r += "\x02"
                        dep_fps_at_eval[fi] = joined_r.copy()
                    var _scp = local.pop()
                    env_in = local^
                    _merge_conjunct_fields(next_st, env_in, patch_here)
                    local = _env_with(env_in, _scp)
                    if (
                        f.kind == F_FIELD
                        and f.label_expr.kind != E_NULL
                        and f.name.byte_length() > 0
                        and f.name != "_"
                    ):
                        var lv2 = eval_expr(f.label_expr.copy(), local.copy())
                        var picked3 = _barg_from(lv2.copy())
                        if picked3.kind == K_STRING and picked3.s in next_st.vals:
                            next_lets[f.name.copy()] = next_st.vals[picked3.s].copy()
            # Early budget cut: recursive-embed snapshots (e.g.
            # #A: string | {#A}) can otherwise grow exponentially across
            # nested fixpoints before the post-loop node check fires.
            # Growth-aware: only cut when still expanding past both the
            # absolute budget and the previous iteration's size, so big
            # but converging structs (large JSON instances) are exempt.
            if (
                prev_nodes > 0
                and _node_count_over(next_st, 20000)
                and _node_count_over(next_st, prev_nodes * 2)
            ):
                blown = True
                break
            # Structural-cycle growth: depth increasing every iteration
            # (settings.controller admits one more #Controller level
            # per pass). Cut early; final result is bottomed at the
            # repeated path by _break_repeated_paths.
            if iter_no == 1:
                # Seed the growth baseline: checking only from iter 2
                # against an initial 0 misfires on any struct whose
                # (constant) depth exceeds the cap.
                prev_depth = _struct_depth_go(next_st, 0, 8)
            elif iter_no >= 2:
                var depth_now = _struct_depth_go(next_st, 0, 8)
                if depth_now > 8 and depth_now > prev_depth:
                    # Lagged snapshot fill grows depth once then
                    # stabilizes (convergence); structural cycles
                    # grow every iteration. Require two consecutive
                    # growth checks beyond the cap.
                    growth_streak += 1
                    if growth_streak >= 2:
                        blown = True
                        break
                else:
                    growth_streak = 0
                prev_depth = depth_now
        if blown:
            st = next_st.copy()
            lets = next_lets.copy()
            _ = local.pop()
            env_in = local^
            break
        carried_pending = pending_disj.copy()
        if pending_disj.kind != K_TOP:
            if next_st.kind == K_STRUCT and next_st.closed:
                next_st.closed = False
            next_st = unify(next_st.copy(), pending_disj.copy())
        _refresh_embeds(next_st, local)
        if _node_count_over(next_st, 2000):
            st = next_st.copy()
            lets = next_lets.copy()
            _ = local.pop()
            env_in = local^
            break
        next_st = _prefer_prev_concrete(st.copy(), next_st.copy())
        if _struct_depth_go(next_st, 0, 6) > 3:
            next_st = _cut_fp_cycles(next_st.copy(), 0)
        if iter_no >= 1:
            next_st = _cut_snapshot_repeats(next_st.copy(), st.copy())
        # Patterns from sibling conjuncts (a: b: [string]~... merged with
        # a: b: c: ...) must be visible in scope snapshots during the
        # fixpoint, not only at the final result (fulleval/020).
        if iter_no >= 1 and iter_no <= 3 and _has_patterns(next_st.copy()):
            _apply_alias_deep(next_st, local, 0, True)
        _ = local.pop()
        env_in = local^
        prev_nodes = _node_count(next_st, 1000000)
        var next_fp = _fingerprint(next_st)
        var same_st = next_fp == prev_fp
        prev_fp = next_fp.copy()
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
        # Oscillation: structural-cycle snapshots can cycle between
        # cut and expanded forms with period > 1, never repeating
        # consecutively. A fingerprint repeating any earlier
        # iteration's means the loop will only replay that cycle;
        # stop and let the final normalization passes settle it.
        # The full state must repeat, though: lets lag one iteration
        # behind st (Jacobi-style), so st can repeat while lets are
        # still advancing toward the values that resolve later fields
        # (let R = self; charts: {global: R.global}).
        var oscillated = False
        for sfp in seen_fps:
            if sfp == next_fp:
                oscillated = True
                break
        seen_fps.append(next_fp.copy())
        if oscillated and same_lets:
            break
    return _eval_struct_finish(
        st.copy(), fields.copy(), env_in.copy(), lets.copy(), have_prev,
        prev_st.copy(), prev_field_name.copy(),
    )


def _eval_struct_finish(
    st: Value, fields: List[Field], env_in: Env, lets: Dict[String, Value],
    have_prev: Bool, prev_st: Value, prev_field_name: String,
) raises -> Value:
    var result = st.copy()
    var known = List[String]()
    for f in fields:
        if (
            f.kind == F_FIELD
            and f.label_expr.kind == E_NULL
            and f.name.byte_length() > 0
        ):
            known.append(f.name.copy())
    for scope in env_in:
        for nm in scope:
            known.append(nm.copy())
    for nm in lets:
        known.append(nm.copy())
    result = _resolve_undefined(result.copy(), known.copy())
    var _sc0 = _struct_scope(result.copy(), lets.copy())
    var _evi = env_in.copy()
    var final_env = _env_with(_evi, _sc0)
    _refresh_duplicate_field_defs(result, fields, final_env)
    _refresh_ident_conjunct_fields(result, fields, final_env)
    _refresh_embed_defs_tree(result, fields, final_env)
    _ = apply_patterns(result)
    _apply_patterns_eval(result, final_env, False, True)
    if _has_patterns(result.copy()):
        _apply_alias_deep(result, final_env, 0, False, True)
    result = _resolve_undefined(result.copy(), known.copy())
    if result.kind == K_STRUCT:
        # Closedness boundary must include fields an if-comprehension
        # would contribute when its guard resolves (fulleval/042):
        # they are absent from the snapshot while the guard is
        # incomplete, but legitimately unifyable from outside.
        var ynames = List[String]()
        _yieldable_names(fields.copy(), ynames)
        for yn in ynames:
            if yn not in result.closed_names:
                result.closed_names.append(yn.copy())
        _apply_mutual_cycle_errors(result, fields, env_in.copy(), lets.copy())
        _check_stale_conditionals(result, fields, env_in.copy(), lets.copy())
        if have_prev:
            # Optional fields the prev conjunct declared present with
            # a concrete value are present in this vertex too: merge
            # the prev value in before guard materialization reads
            # presence (issue4535 optional: close({a?: string,
            # if a == "x" {...}}) & {a: "x"} re-evaluated with the
            # unified partner as prev).
            for pnm in prev_st.present_fields:
                if pnm in result.optional and struct_has(result.copy(), pnm.copy()):
                    if struct_has(prev_st.copy(), pnm.copy()):
                        var pvv = struct_get(prev_st.copy(), pnm.copy())
                        if (
                            pvv.kind != K_KIND
                            and pvv.kind != K_TOP
                            and pvv.kind != K_BOUND
                            and pvv.kind != K_BOTTOM
                        ):
                            var cur_v = struct_get(result.copy(), pnm.copy())
                            var mrg = unify(cur_v.copy(), pvv.copy())
                            if mrg.kind != K_BOTTOM:
                                struct_set(result, pnm.copy(), mrg.copy())
                                if pnm not in result.present_fields:
                                    result.present_fields.append(pnm.copy())
        _materialize_guard_errors(result, fields, env_in.copy(), lets.copy())
        result = _resolve_undefined(result.copy(), known.copy())
        _collapse_def_errors(result)
    if _struct_depth_go(result, 0, 6) > 6:
        result = _break_repeated_paths(
            result.copy(), List[String](), List[String]()
        )
    var has_struct_embed = False
    for f_se in fields:
        if f_se.kind == F_EMBED and f_se.value.kind == E_STRUCT:
            has_struct_embed = True
            break
    # Go: a scalar embed conjunct into a struct with visible
    # fields conflicts (mismatched types struct/scalar); a
    # hidden-only struct collapses to the scalar instead
    # (references/incomplete conflictDefAndHidden).
    if result.kind == K_STRUCT:
        var has_visible_c = False
        for nm_c in result.names:
            if not is_hidden_name(nm_c.copy()):
                has_visible_c = True
                break
        if has_visible_c:
            for ei_c in range(len(result.embed_vals)):
                var ev_c = result.embed_vals[ei_c].copy()
                if ev_c.kind in [K_INT, K_FLOAT, K_STRING, K_BYTES, K_BOOL, K_NULL]:
                    var base_c = result.copy()
                    var nb_c = List[Value]()
                    for ej_c in range(len(base_c.embed_vals)):
                        if ej_c != ei_c:
                            nb_c.append(base_c.embed_vals[ej_c].copy())
                    base_c.embed_vals = nb_c.copy()
                    result = unify(base_c.copy(), ev_c.copy())
                    break
    # Stability post-check (Go envCheck in adt/unify.go): a
    # reflection guard (exists/countN) that committed "absent"
    # early, then had its body applied, is a cycle when the
    # tested member exists at finalization.
    if result.kind == K_STRUCT:
        # Fresh scope: refresh passes above may have mutated
        # presence after final_env's self snapshot was taken.
        var _sc0 = _struct_scope(result.copy(), lets.copy())
        var _evi = env_in.copy()
        var pc_env = _env_with(_evi, _sc0)
        _postcheck_exists_guards(result, fields.copy(), pc_env.copy())
    result = _distribute_spread_embed_disjuncts(
        result.copy(), has_struct_embed
    )
    result = _promote_embed_disjunct_fields(result.copy())
    return _collapse_error_struct(result.copy()).copy()


def _drop_stale_guard_arc(u_in: Value, clean: Value) raises -> Value:
    # Drop a tagged guard bottom under "_" from u when the clean
    # re-evaluation of the same conjuncts does not produce it: the
    # arc was recorded while the guard read a sibling that was not
    # yet unified (issue4535). _prefer_concrete/unify otherwise
    # carry it into every later result.
    var u = u_in.copy()
    if u.kind != K_STRUCT or clean.kind != K_STRUCT:
        return u.copy()
    if not struct_has(u.copy(), "_") or struct_has(clean.copy(), "_"):
        return u.copy()
    var garc = struct_get(u.copy(), "_")
    if garc.kind != K_BOTTOM:
        return u.copy()
    var tagged = False
    for vt in garc.validators:
        if vt == "__guard_err__":
            tagged = True
            break
    if not tagged:
        return u.copy()
    var nnames2 = List[String]()
    var nvals2 = Dict[String, Value]()
    for nm2 in u.names:
        if nm2 != "_":
            nnames2.append(nm2.copy())
            nvals2[nm2] = u.vals[nm2].copy()
    u.names = nnames2.copy()
    u.vals = nvals2.copy()
    return u.copy()


def _tag_guard_bottom(b: Value) -> Value:
    var out = b.copy()
    out.validators.append("__guard_err__")
    return out.copy()


def _err_is_undefined_ident(err0: String) -> Bool:
    var err_t = err0.copy()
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
    return (
        err_t.byte_length() > 22
        and String(err_t[byte = 0:22]) == "undefined identifier: "
    )


def _body_fields_present(st: Value, body: List[Field]) -> Bool:
    var saw = False
    for bf in body:
        if bf.kind == F_FIELD and bf.label_expr.kind == E_NULL:
            saw = True
            if bf.name not in st.vals:
                return False
    return saw


def _collect_exists_args(
    e: Expr, mut out: List[Expr], mut out_conc: List[Bool]
):
    if e.kind == E_CALL and e.sval == "exists" and len(e.args) >= 1:
        out.append(e.args[0].copy())
        out_conc.append(False)
        return
    if e.kind == E_CALL and e.sval == "isConcrete" and len(e.args) >= 1:
        out.append(e.args[0].copy())
        out_conc.append(True)
        # fall through: nested reflection calls inside the arg
        # still register their own post-checks in Go.
    for a2 in e.args:
        _collect_exists_args(a2.copy(), out, out_conc)
    for c2 in e.children:
        _collect_exists_args(c2.copy(), out, out_conc)
    for el2 in e.elems:
        _collect_exists_args(el2.copy(), out, out_conc)


def _exists_arg_final_declared(
    fields: List[Field], arg: Expr
) -> Bool:
    # Whether the final step of an exists() selector path is
    # declared in the literal field declarations (b?: int in
    # s: {b?: int} for exists(s.b)). Go registers a stability
    # post-check for declared fields ("changed after
    # evaluation"); an undeclared-but-possible field added by
    # the guard body cycles at lookup instead ("cyclic
    # reference to field c", guardedDisjunct.noDisjunction).
    var steps = List[String]()
    var cur_e = arg.copy()
    var ok_path = True
    while cur_e.kind == E_SELECT or cur_e.kind == E_INDEX:
        if cur_e.kind == E_SELECT:
            steps.insert(0, cur_e.sval.copy())
        else:
            var idx_e = cur_e.children[1].copy()
            if idx_e.kind == E_STRING:
                steps.insert(0, idx_e.sval.copy())
            else:
                return True
        cur_e = cur_e.children[0].copy()
    if cur_e.kind != E_IDENT or len(steps) == 0:
        return True
    var cur_fields = fields.copy()
    var all_steps = List[String]()
    all_steps.append(cur_e.sval.copy())
    for stp in steps:
        all_steps.append(stp.copy())
    for si_d in range(len(all_steps)):
        var want = all_steps[si_d].copy()
        var found_decl = False
        var decl_is_final = si_d == len(all_steps) - 1
        for f_d in cur_fields:
            if f_d.kind == F_FIELD and f_d.name == want:
                found_decl = True
                if decl_is_final:
                    return True
                if f_d.value.kind == E_STRUCT:
                    cur_fields = f_d.value.fields.copy()
                else:
                    return True
                break
        if not found_decl:
            return False if decl_is_final else True
    return True


def _postcheck_exists_guards(
    mut st: Value, fields: List[Field], env: Env
) raises:
    if st.kind != K_STRUCT:
        return
    for f in fields:
        if f.kind != F_IF:
            continue
        var args_pc = List[Expr]()
        var conc_pc = List[Bool]()
        _collect_exists_args(f.cond.copy(), args_pc, conc_pc)
        if len(args_pc) == 0:
            continue
        var gnow = _guard_default_bool(eval_expr(f.cond.copy(), env.copy()))
        if gnow.kind != K_BOOL or gnow.b:
            continue
        if not _body_fields_present(st.copy(), f.value.fields.copy()):
            continue
        for ai_pc in range(len(args_pc)):
            var arg_pc = args_pc[ai_pc].copy()
            var changed_pc = False
            if conc_pc[ai_pc]:
                var iv_pc = eval_expr(arg_pc.copy(), env.copy())
                if iv_pc.kind == K_BOTTOM:
                    changed_pc = False
                else:
                    var sub_pc = List[Value]()
                    _collect_errs(iv_pc.copy(), sub_pc)
                    var has_err_pc = False
                    for sv_pc in sub_pc:
                        if sv_pc.kind == K_BOTTOM:
                            has_err_pc = True
                            break
                    changed_pc = (not has_err_pc) and is_concrete(iv_pc.copy())
            else:
                var nowv = _eval_exists(arg_pc.copy(), env.copy())
                changed_pc = nowv.kind == K_BOOL and nowv.b
            if changed_pc:
                var msg = String("")
                if _exists_arg_final_declared(fields.copy(), arg_pc.copy()):
                    msg = (
                        "circular dependency in evaluation of conditionals: "
                        + _expr_text(arg_pc.copy())
                        + " changed after evaluation"
                    )
                else:
                    var fin_pc = String("")
                    var walk_pc = arg_pc.copy()
                    if walk_pc.kind == E_SELECT:
                        fin_pc = walk_pc.sval.copy()
                    elif walk_pc.kind == E_INDEX:
                        var idx_pc = walk_pc.children[1].copy()
                        if idx_pc.kind == E_STRING:
                            fin_pc = idx_pc.sval.copy()
                    msg = "cyclic reference to field " + fin_pc.copy()
                if struct_has(st.copy(), "_"):
                    var oldb = struct_get(st.copy(), "_")
                    if oldb.kind == K_BOTTOM:
                        struct_set(
                            st, "_", v_bottom(msg + ": " + oldb.err.copy())
                        )
                        return
                struct_set(st, "_", v_bottom(msg.copy()))
                return


def _materialize_guard_errors(
    mut st: Value, fields: List[Field], env: Env, lets: Dict[String, Value]
) raises:
    # Guards still bottoming at the fixpoint tail were deferred as
    # temporal during iterations and never recorded. Attach the
    # error as a child (`_`) member, as Go attaches the comprehension
    # task error to the vertex (issue1956: `if kind == "KindA"` on an
    # unresolved disjunction leaves #Thing bottom, not clean).
    # Guards eval over the conjunct partner's scope too, so instances
    # unified with concrete fields (x: #Thing & {kind: "KindA"}) do
    # not gain the standalone error.
    if st.kind != K_STRUCT:
        return
    var _sc0 = _struct_scope(st.copy(), lets.copy())
    var _evo = env.copy()
    var env2 = _env_with(_evo, _sc0)
    var partner = _conjunct_partner(env)
    if partner.kind == K_STRUCT:
        var empty_lets = Dict[String, Value]()
        var _sc0 = _struct_scope(partner.copy(), empty_lets.copy())
        var _e2 = env2.copy()
        env2 = _env_with(_e2, _sc0)
    for f in fields:
        if f.kind == F_FOR:
            var itv = eval_expr(f.cond.copy(), env2.copy())
            if itv.kind == K_BOTTOM and not _err_is_undefined_ident(itv.err.copy()):
                if _is_temporal_bottom(itv.copy()) and _body_fields_present(
                    st.copy(), f.value.fields.copy()
                ):
                    # Guard passed during iterations via prev-seeded
                    # scope; the tail env alone reads it incomplete.
                    continue
                if struct_has(st, "_") and struct_get(st, "_").kind == K_BOTTOM:
                    continue
                struct_set(st, "_", _tag_guard_bottom(itv.copy()))
            continue
        if f.kind != F_IF:
            continue
        var c = _guard_default_bool(eval_expr(f.cond.copy(), env2.copy()))
        if c.kind == K_TOP:
            # Materialize only a literal `_` guard; a computed top is
            # a not-yet-evaluated reader, and this tail also runs for
            # intermediate ancestor iterations whose snapshots feed
            # back into sibling evaluations.
            if not (f.cond.kind == E_IDENT and f.cond.sval == "_"):
                continue
            if struct_has(st, "_") and struct_get(st, "_").kind == K_BOTTOM:
                continue
            struct_set(
                st,
                "_",
                _tag_guard_bottom(
                    v_bottom("incomplete bool: " + describe(c.copy()))
                ),
            )
            continue
        if c.kind != K_BOTTOM:
            continue
        if _err_is_undefined_ident(c.err.copy()):
            continue
        if _is_temporal_bottom(c.copy()) and _body_fields_present(
            st.copy(), f.value.fields.copy()
        ):
            # Guard passed during iterations via prev-seeded scope
            # (re-evaluation with a concrete partner); the tail env
            # alone reads the sibling as its placeholder type.
            continue
        if struct_has(st, "_") and struct_get(st, "_").kind == K_BOTTOM:
            continue
        struct_set(st, "_", _tag_guard_bottom(c.copy()))


def _struct_has_visible(st: Value) -> Bool:
    if st.kind != K_STRUCT:
        return False
    for nm_v in st.names:
        if not is_hidden_name(nm_v.copy()):
            return True
    return False


def _distribute_spread_embed_disjuncts(
    v0: Value, top_struct_embed: Bool = False
) raises -> Value:
    # Embedded disjunctions distribute over the enclosing struct
    # (Go vertex semantics: S & (D1|D2) == (S&D1) | (S&D2) for an
    # embed conjunct). Spread embeds additionally open deep: see
    # marker check inline. top_struct_embed (an explicit struct
    # literal embed beside the disjunct embed, forceStruct) makes
    # scalar arms conflict instead of embedding fieldlessly.
    if v0.kind == K_DISJ:
        var outs0 = List[Value]()
        for it0 in v0.items:
            outs0.append(_distribute_spread_embed_disjuncts(it0.copy()))
        var r0 = v0.copy()
        r0.items = outs0.copy()
        return r0.copy()
    if v0.kind != K_STRUCT:
        return v0.copy()
    var out = v0.copy()
    for ei in range(len(out.embed_vals)):
        var ev = out.embed_vals[ei].copy()
        if ev.kind != K_DISJ or "__embed_promote__" in ev.validators:
            continue
        var is_spread = "__spread_disj__" in ev.validators
        var base = out.copy()
        var nb = List[Value]()
        for ej in range(len(base.embed_vals)):
            if ej != ei:
                nb.append(base.embed_vals[ej].copy())
        base.embed_vals = nb.copy()
        var survivors = List[Value]()
        var def_idx = -1
        var first_err = String("")
        for di in range(len(ev.items)):
            var dj = ev.items[di].copy()
            if is_spread and dj.kind == K_STRUCT and dj.closed:
                # Spread inserts the disjunct's fields into the
                # embedder; the source's closedness does not deny
                # the embedder's own fields (mirror struct spread).
                dj = _open_deep(dj.copy())
            var u = base.copy()
            if dj.kind == K_STRUCT:
                u = unify(base.copy(), dj.copy())
                if u.kind == K_BOTTOM:
                    if first_err.byte_length() == 0:
                        first_err = u.err.copy()
                    continue
                # Survivor provenance is the enclosing struct, not
                # the arm literal: arm src_exprs would make
                # _resolve_inner mistake the arm for an ancestor
                # snapshot of the survivor (disjunctions/embed).
                u.src_exprs = List[SrcExpr]()
                if len(base.src_exprs) > 0:
                    u.src_exprs.append(base.src_exprs[0].copy())
                u.gated_srcs = base.gated_srcs.copy()
            elif top_struct_embed or _struct_has_visible(base.copy()):
                # Explicit struct embed beside it (forceStruct)
                # or visible fields in the base: scalar arm
                # conflicts with the struct vertex.
                u = unify(base.copy(), dj.copy())
                if u.kind == K_BOTTOM:
                    if first_err.byte_length() == 0:
                        first_err = u.err.copy()
                    continue
                u.src_exprs = List[SrcExpr]()
                if len(base.src_exprs) > 0:
                    u.src_exprs.append(base.src_exprs[0].copy())
                u.gated_srcs = base.gated_srcs.copy()
            else:
                # Go: a scalar disjunct embeds as a fieldless
                # conjunct of the arm vertex ({1, #y: ...}), it
                # does not unify (and bottom) against the struct.
                u.embed_vals.append(dj.copy())
            if ev.default_idx == di:
                def_idx = len(survivors)
            survivors.append(u.copy())
        if len(survivors) == 0:
            return v_bottom(
                first_err.copy()
                if first_err.byte_length() > 0
                else String("empty disjunction")
            )
        if len(survivors) == 1:
            return survivors[0].copy()
        return v_disj(survivors.copy(), def_idx)
    return out.copy()


def _promote_embed_disjunct_fields(v0: Value) raises -> Value:
    # Embedding a disjunction whose source is a visible field
    # promotes the struct disjuncts' fields into the enclosing
    # struct and consumes the embed (Go: {y: 1|{a: 2}, y} ==
    # {a: 2, y: 1|{a: 2}}; disjunctions/embed
    # default/unambiguous/forceStruct). Embeds from hidden/
    # definition refs, literals and spreads distribute instead
    # (see _distribute_spread_embed_disjuncts).
    if v0.kind == K_DISJ:
        var outs0 = List[Value]()
        for it0 in v0.items:
            outs0.append(_promote_embed_disjunct_fields(it0.copy()))
        var r0 = v0.copy()
        r0.items = outs0.copy()
        return r0.copy()
    if v0.kind != K_STRUCT:
        return v0.copy()
    var out = v0.copy()
    var kept = List[Value]()
    for ei in range(len(out.embed_vals)):
        var ev = out.embed_vals[ei].copy()
        if ev.kind != K_DISJ or "__embed_promote__" not in ev.validators:
            kept.append(ev.copy())
            continue
        for d in ev.items:
            if d.kind != K_STRUCT:
                continue
            for nm2 in d.names:
                if not struct_has(out.copy(), nm2.copy()):
                    struct_set(out, nm2.copy(), d.vals[nm2].copy())
    out.embed_vals = kept.copy()
    return out.copy()


def _collapse_def_errors(mut st: Value) raises:
    # A definition (or its field) whose only error is an embedded
    # comprehension-guard bottom collapses to that bottom (issue1956:
    # guard `kind == "KindA"` on an unresolved disjunction). The
    # typeError-class "incomplete bool" bottom instead stays a child
    # error: the struct keeps its declared fields (issue1732:
    # `if enabled` with enabled: bool).
    if st.kind != K_STRUCT:
        return
    for ni in range(len(st.names)):
        var nm = st.names[ni].copy()
        if nm.byte_length() == 0 or String(nm[byte=0:1]) != "#":
            continue
        if not struct_has(st, nm.copy()):
            continue
        var dv = st.vals[nm].copy()
        if dv.kind != K_STRUCT:
            continue
        if struct_has(dv, "_"):
            var eb = struct_get(dv, "_")
            if (
                eb.kind == K_BOTTOM
                and "__guard_err__" in eb.validators
                and "incomplete bool" not in eb.err
            ):
                struct_set(st, nm.copy(), eb.copy())
                continue
        for fi in range(len(dv.names)):
            var field_nm = dv.names[fi].copy()
            if field_nm == "_":
                continue
            if field_nm not in dv.vals:
                continue
            var fv = dv.vals[field_nm].copy()
            if fv.kind == K_STRUCT and struct_has(fv, "_"):
                var fe = struct_get(fv, "_")
                if (
                    fe.kind == K_BOTTOM
                    and "__guard_err__" in fe.validators
                    and "incomplete bool" not in fe.err
                ):
                    struct_set(dv, field_nm.copy(), fe.copy())
        struct_set(st, nm.copy(), dv.copy())


def _expr_has_bound_or_arith(e: Expr) -> Bool:
    if e.kind == E_BOUND:
        return True
    if e.kind == E_BINARY and e.sval in ["+", "-", "*", "/", "%"]:
        return True
    for c in e.children:
        if _expr_has_bound_or_arith(c.copy()):
            return True
    for a in e.args:
        if _expr_has_bound_or_arith(a.copy()):
            return True
    for el in e.elems:
        if _expr_has_bound_or_arith(el.copy()):
            return True
    for f in e.fields:
        if _expr_has_bound_or_arith(f.value.copy()):
            return True
        if _expr_has_bound_or_arith(f.label_expr.copy()):
            return True
        if _expr_has_bound_or_arith(f.cond.copy()):
            return True
        if _expr_has_bound_or_arith(f.guard_expr.copy()):
            return True
    return False


def _apply_mutual_cycle_errors(
    mut st: Value, fields: List[Field], env_in: Env, lets: Dict[String, Value]
) raises:
    # Operand/bound errors on fields in a mutual reference cycle
    # stick at their vertex when they persist at convergence
    # (cycle/issue3118): re-evaluate bound/arithmetic conjuncts
    # against the final scope and keep tagged errors. Pattern
    # template declarations arrive via src_exprs on the unified
    # instance value, so decls are collected from there too and
    # the pass recurses into struct field values.
    if st.kind != K_STRUCT:
        return
    var decls = List[Field]()
    for f in fields:
        decls.append(f.copy())
    if len(st.src_exprs) > 0 and st.src_exprs[0].expr().kind == E_STRUCT:
        var st_src0 = st.src_exprs[0].expr()
        for f in st_src0.fields:
            decls.append(f.copy())
    var decl_names = List[String]()
    for f in decls:
        if f.kind == F_FIELD and f.name not in decl_names:
            decl_names.append(f.name.copy())
    var scope_pre = _struct_scope(st.copy(), lets.copy())
    var _evi = env_in.copy()
    var env_pre = _env_with(_evi, scope_pre)
    var pat_decls = List[Field]()
    if len(st.pat_exprs) > 0:
        for pe in st.pat_exprs:
            var pvdecl = eval_expr(pe.expr(), env_pre.copy())
            if pvdecl.kind == K_STRUCT and len(pvdecl.src_exprs) > 0:
                if pvdecl.src_exprs[0].expr().kind == E_STRUCT:
                    var pv_src0 = pvdecl.src_exprs[0].expr()
                    for f in pv_src0.fields:
                        pat_decls.append(f.copy())
    var has_uncovered = False
    for nm_u in st.names:
        if nm_u not in decl_names:
            has_uncovered = True
            break
    if has_uncovered:
        for f in pat_decls:
            decls.append(f.copy())
    # Direct mutual pairs from declaration idents.
    var dep_map = Dict[String, List[String]]()
    for f in decls:
        if f.kind != F_FIELD:
            continue
        var ids = List[String]()
        _collect_all_idents(f.value.copy(), ids)
        var cur = dep_map.get(f.name.copy(), List[String]()).copy()
        for id0 in ids:
            if id0 not in cur:
                cur.append(id0.copy())
        dep_map[f.name.copy()] = cur.copy()
    var mut_layer = Dict[String, Value]()
    var mutual_names = List[String]()
    for a_name in dep_map:
        for b_name in dep_map[a_name]:
            if b_name in dep_map:
                var back = dep_map[b_name].copy()
                if a_name in back:
                    mut_layer["__cue_mut__" + a_name + "__" + b_name] = v_bool(True)
                    if a_name not in mutual_names:
                        mutual_names.append(a_name.copy())
                    if b_name not in mutual_names:
                        mutual_names.append(b_name.copy())
    var scope = _struct_scope(st.copy(), lets.copy())
    var _evi2 = env_in.copy()
    var env2 = _env_with(_evi2, scope)
    if len(mut_layer) > 0:
        var _ml = mut_layer.copy()
        env2 = _env_with(env2, _ml)
    var done_names = List[String]()
    for f in decls:
        if f.kind != F_FIELD or f.is_let:
            continue
        if f.name in done_names:
            continue
        if f.name.byte_length() == 0 or f.label_expr.kind != E_NULL:
            continue
        if not _expr_has_bound_or_arith(f.value.copy()):
            continue
        var env_f = _env_cycle_frame(env2.copy(), f.name.copy(), String(""))
        var val = eval_expr(f.value.copy(), env_f.copy())
        if (
            val.kind == K_BOTTOM
            and (
                "__mutual_cycle__" in val.validators
                or (
                    f.name in mutual_names
                    and _conflict_core(val.err.copy()).startswith(
                        "non-concrete value"
                    )
                )
            )
        ):
            struct_set(st, f.name.copy(), val.copy())
            if f.name not in st.present_fields:
                st.present_fields.append(f.name.copy())
            done_names.append(f.name.copy())
    for nm in st.names:
        var child = st.vals[nm].copy()
        if child.kind == K_STRUCT:
            _apply_mutual_cycle_errors(
                child, pat_decls.copy(), env2.copy(), Dict[String, Value]()
            )
            st.vals[nm] = child.copy()


def _check_stale_conditionals(
    mut st: Value, fields: List[Field], env: Env, lets: Dict[String, Value]
) raises:
    if st.kind != K_STRUCT:
        return
    var has_if = False
    for fchk in fields:
        if fchk.kind == F_IF:
            has_if = True
            break
    if not has_if:
        return
    var scope = _struct_scope(st.copy(), lets.copy())
    var _evo = env.copy()
    var env2 = _env_with(_evo, scope)
    for fi in range(len(fields)):
        if fields[fi].kind != F_IF:
            continue
        for j in range(fi):
            var fj = fields[j].copy()
            if fj.kind != F_FIELD or fj.label_expr.kind != E_NULL:
                continue
            if fj.name not in st.vals:
                continue
            var now = eval_expr(fj.value.copy(), env2.copy())
            var was = st.vals[fj.name].copy()
            if was.kind == K_BOOL and now.kind == K_BOOL and was.b != now.b:
                struct_set(
                    st,
                    "_",
                    v_bottom(
                        "circular dependency in evaluation of conditionals:"
                        " v.e changed after evaluation"
                    ),
                )
                return


def _yieldable_names(fields: List[Field], mut acc: List[String]):
    for f in fields:
        if f.kind == F_IF:
            if f.cond.kind == E_BOOL and not f.cond.bval:
                continue
            _yieldable_names_if(f.value.fields.copy(), acc)


def _yieldable_names_if(fields: List[Field], mut acc: List[String]):
    for f in fields:
        if f.kind == F_IF:
            if f.cond.kind == E_BOOL and not f.cond.bval:
                continue
            _yieldable_names_if(f.value.fields.copy(), acc)
        elif f.kind == F_FIELD and f.label_expr.kind == E_NULL:
            if f.name.byte_length() > 0 and f.name not in acc:
                acc.append(f.name.copy())


def import_env(ast: Expr) raises -> Env:
    return import_env_pkg(ast.copy(), Dict[String, String](), 0)


def import_env_pkg(ast: Expr, modules: Dict[String, String], depth: Int) raises -> Env:
    var scope = Dict[String, Value]()
    for f in ast.fields:
        if f.kind == F_IMPORT:
            var path = f.value.sval.copy()
            if path in modules:
                if depth > 16:
                    scope[f.name] = v_bottom("import cycle detected: " + path.copy())
                else:
                    scope[f.name] = _eval_package_source(
                        modules[path].copy(), modules.copy(), depth + 1, path.copy()
                    )
            else:
                scope[f.name] = stdlib_package(path.copy())
    var env = Env()
    env.append(scope.copy())
    return env.copy()


def _qualify_hidden(v_in: Value, pkg: String, depth: Int = 0) raises -> Value:
    var v = v_in.copy()
    # Hidden fields are package-scoped in Go: _val in pkg differs from
    # _val in the importing package. Tag imported hidden labels with
    # "\x02<path>" so unification keeps them distinct (displayed back
    # as _val$(<path>@v0)).
    if depth > 12:
        return v.copy()
    if v.kind == K_STRUCT:
        var new_names = List[String]()
        for nm in v.names:
            var nn = nm.copy()
            if (
                nm.byte_length() > 1
                and String(nm[byte=0:1]) == "_"
                and String(nm[byte=nm.byte_length() - 1:nm.byte_length()]) != "\x01"
            ):
                nn = nm.copy() + String("\x02") + pkg.copy()
            new_names.append(nn.copy())
        var new_vals = Dict[String, Value]()
        for ni in range(len(v.names)):
            new_vals[new_names[ni].copy()] = _qualify_hidden(
                v.vals[v.names[ni]].copy(), pkg.copy(), depth + 1
            )
        v.names = new_names.copy()
        v.vals = new_vals.copy()
        var qlist = List[String]()
        for nm in v.optional:
            if (
                nm.byte_length() > 1
                and String(nm[byte=0:1]) == "_"
                and String(nm[byte=nm.byte_length() - 1:nm.byte_length()]) != "\x01"
            ):
                qlist.append(nm.copy() + String("\x02") + pkg.copy())
            else:
                qlist.append(nm.copy())
        v.optional = qlist.copy()
        var rlist = List[String]()
        for nm in v.required:
            if (
                nm.byte_length() > 1
                and String(nm[byte=0:1]) == "_"
                and String(nm[byte=nm.byte_length() - 1:nm.byte_length()]) != "\x01"
            ):
                rlist.append(nm.copy() + String("\x02") + pkg.copy())
            else:
                rlist.append(nm.copy())
        v.required = rlist.copy()
        var plist = List[String]()
        for nm in v.present_fields:
            if (
                nm.byte_length() > 1
                and String(nm[byte=0:1]) == "_"
                and String(nm[byte=nm.byte_length() - 1:nm.byte_length()]) != "\x01"
            ):
                plist.append(nm.copy() + String("\x02") + pkg.copy())
            else:
                plist.append(nm.copy())
        v.present_fields = plist.copy()
    elif v.kind == K_LIST or v.kind == K_DISJ:
        for ii in range(len(v.items)):
            v.items[ii] = _qualify_hidden(v.items[ii].copy(), pkg.copy(), depth + 1)
    return v.copy()


def _eval_package_source(
    src: String, modules: Dict[String, String], depth: Int, pkg_path: String = ""
) raises -> Value:
    var ast = parse_source(src.copy())
    var env = import_env_pkg(ast.copy(), modules.copy(), depth)
    var non_import = List[Int]()
    for i in range(len(ast.fields)):
        if ast.fields[i].kind != F_IMPORT:
            non_import.append(i)
    var out_pkg: Value
    if len(non_import) == 1 and ast.fields[non_import[0]].kind == F_EMBED:
        out_pkg = eval_expr(ast.fields[non_import[0]].value.copy(), env.copy())
    else:
        out_pkg = eval_expr(ast.copy(), env.copy())
    if pkg_path.byte_length() > 0:
        return _qualify_hidden(out_pkg.copy(), pkg_path.copy())
    return out_pkg.copy()


def eval_source(src: String) raises -> Value:
    var ast = parse_source(src)
    return eval_expr(ast.copy(), import_env(ast.copy()))
