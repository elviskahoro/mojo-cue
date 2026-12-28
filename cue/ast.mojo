# AST for CUE source. Tagged-union Expr; children held in lists to avoid
# direct recursive struct fields.

comptime E_INT: Int = 1
comptime E_FLOAT: Int = 2
comptime E_STRING: Int = 3
comptime E_BOOL: Int = 4
comptime E_NULL: Int = 5
comptime E_IDENT: Int = 6
comptime E_STRUCT: Int = 7
comptime E_LIST: Int = 8
comptime E_BINARY: Int = 9
comptime E_UNARY: Int = 10
comptime E_SELECT: Int = 11
comptime E_INDEX: Int = 12
comptime E_CALL: Int = 13
comptime E_DEFAULT: Int = 14
comptime E_BYTES: Int = 15
comptime E_BOUND: Int = 16
comptime E_COMP: Int = 17
comptime E_ELLIPSIS: Int = 18
comptime E_ALIAS: Int = 19
comptime E_INTERP: Int = 20
comptime E_BOTTOMLIT: Int = 21

comptime F_FIELD: Int = 0
comptime F_EMBED: Int = 1
comptime F_IF: Int = 2
comptime F_FOR: Int = 3
comptime F_PATTERN: Int = 4
comptime F_IMPORT: Int = 5
comptime F_PACKAGE: Int = 6


struct Field(Copyable, Movable):
    var kind: Int
    var name: String
    var optional: Bool
    var required: Bool
    var is_let: Bool
    var value: Expr
    var cond: Expr
    var var_name: String
    var label_expr: Expr
    var guard_expr: Expr

    def __init__(
        out self,
        kind: Int,
        name: String,
        optional: Bool,
        required: Bool,
        is_let: Bool,
        value: Expr,
        cond: Expr,
        var_name: String,
    ):
        self.kind = kind
        self.name = name.copy()
        self.optional = optional
        self.required = required
        self.is_let = is_let
        self.value = value.copy()
        self.cond = cond.copy()
        self.var_name = var_name.copy()
        self.label_expr = expr_null()
        self.guard_expr = expr_null()


struct Expr(Copyable, Movable):
    var kind: Int
    var file_exp: String  # space-joined @experiment names active at parse point
    var sval: String
    var ival: Int
    var fval: Float64
    var bval: Bool
    var children: List[Expr]
    var args: List[Expr]
    var elems: List[Expr]
    var fields: List[Field]

    def __init__(
        out self,
        kind: Int,
        sval: String,
        ival: Int,
        fval: Float64,
        bval: Bool,
        children: List[Expr],
        args: List[Expr],
        elems: List[Expr],
        fields: List[Field],
    ):
        self.kind = kind
        self.file_exp = String("")
        self.sval = sval.copy()
        self.ival = ival
        self.fval = fval
        self.bval = bval
        self.children = children.copy()
        self.args = args.copy()
        self.elems = elems.copy()
        self.fields = fields.copy()


def _blank(kind: Int) -> Expr:
    return Expr(
        kind, "", 0, 0.0, False, List[Expr](), List[Expr](), List[Expr](), List[Field]()
    )


def expr_int(v: Int) -> Expr:
    var e = _blank(E_INT)
    e.ival = v
    return e.copy()


def expr_float(v: Float64) -> Expr:
    var e = _blank(E_FLOAT)
    e.fval = v
    return e.copy()


def expr_string(v: String) -> Expr:
    var e = _blank(E_STRING)
    e.sval = v.copy()
    return e.copy()


def expr_bool(v: Bool) -> Expr:
    var e = _blank(E_BOOL)
    e.bval = v
    return e.copy()


def expr_null() -> Expr:
    return _blank(E_NULL)


def expr_ident(name: String) -> Expr:
    var e = _blank(E_IDENT)
    e.sval = name.copy()
    return e.copy()


def expr_struct(fields: List[Field]) -> Expr:
    var e = _blank(E_STRUCT)
    e.fields = fields.copy()
    return e.copy()


def expr_list(elems: List[Expr]) -> Expr:
    var e = _blank(E_LIST)
    e.elems = elems.copy()
    return e.copy()


def expr_binary(op: String, l: Expr, r: Expr) -> Expr:
    var e = _blank(E_BINARY)
    e.sval = op.copy()
    e.children = List[Expr]()
    e.children.append(l.copy())
    e.children.append(r.copy())
    return e.copy()


def expr_unary(op: String, x: Expr) -> Expr:
    var e = _blank(E_UNARY)
    e.sval = op.copy()
    e.children = List[Expr]()
    e.children.append(x.copy())
    return e.copy()


def expr_wrap(kind: Int, x: Expr) -> Expr:
    var e = _blank(kind)
    e.children = List[Expr]()
    e.children.append(x.copy())
    return e.copy()


def expr_binary2(kind: Int, a: Expr, b: Expr) -> Expr:
    var e = _blank(kind)
    e.children = List[Expr]()
    e.children.append(a.copy())
    e.children.append(b.copy())
    return e.copy()


def expr_select(base: Expr, name: String) -> Expr:
    var e = _blank(E_SELECT)
    e.sval = name.copy()
    e.children = List[Expr]()
    e.children.append(base.copy())
    return e.copy()


def expr_call(name: String, args: List[Expr]) -> Expr:
    var e = _blank(E_CALL)
    e.sval = name.copy()
    e.args = args.copy()
    return e.copy()


def expr_call_value(callee: Expr, args: List[Expr]) -> Expr:
    var e = _blank(E_CALL)
    e.sval = String("")
    e.children = List[Expr]()
    e.children.append(callee.copy())
    e.args = args.copy()
    return e.copy()


def expr_bytes(s: String) -> Expr:
    var e = _blank(E_BYTES)
    e.sval = s.copy()
    return e.copy()


def expr_bound(op: String, x: Expr) -> Expr:
    var e = _blank(E_BOUND)
    e.sval = op.copy()
    e.children = List[Expr]()
    e.children.append(x.copy())
    return e.copy()


def field_named(
    name: String, optional: Bool, required: Bool, is_let: Bool, value: Expr
) -> Field:
    return Field(
        F_FIELD, name, optional, required, is_let, value.copy(), expr_null(), ""
    )


def field_embed(value: Expr) -> Field:
    return Field(F_EMBED, "", False, False, False, value.copy(), expr_null(), "")


def field_if(cond: Expr, body: List[Field]) -> Field:
    return Field(F_IF, "", False, False, False, expr_struct(body), cond.copy(), "")


def field_for(var_name: String, iterable: Expr, body: List[Field]) -> Field:
    var f = Field(
        F_FOR, "", False, False, False, expr_struct(body), iterable.copy(), var_name
    )
    return f.copy()


def field_for2(
    key_name: String, var_name: String, iterable: Expr, guard_e: Expr, body: Expr
) -> Field:
    var f = Field(
        F_FOR, key_name, False, False, False, body.copy(), iterable.copy(), var_name
    )
    f.guard_expr = guard_e.copy()
    return f.copy()


def field_import(alias: String, path: String) -> Field:
    return Field(
        F_IMPORT,
        alias.copy(),
        False,
        False,
        False,
        expr_string(path.copy()),
        expr_null(),
        "",
    )


def field_package(name: String) -> Field:
    return Field(
        F_PACKAGE, name.copy(), False, False, False, expr_null(), expr_null(), ""
    )


def field_pattern(label: Expr, value: Expr) -> Field:
    var f = Field(F_PATTERN, "", False, False, False, value.copy(), expr_null(), "")
    f.label_expr = label.copy()
    return f.copy()


def field_computed_label(label: Expr, value: Expr) -> Field:
    var f = Field(F_FIELD, "", False, False, False, value.copy(), expr_null(), "")
    f.label_expr = label.copy()
    return f.copy()


def expr_comp(clauses: List[Field], body: Expr) -> Expr:
    var e = _blank(E_COMP)
    e.fields = clauses.copy()
    e.children = List[Expr]()
    e.children.append(body.copy())
    return e.copy()


def expr_ellipsis(tail: Expr) -> Expr:
    var e = _blank(E_ELLIPSIS)
    e.children = List[Expr]()
    e.children.append(tail.copy())
    return e.copy()


def expr_alias(name: String, x: Expr) -> Expr:
    var e = _blank(E_ALIAS)
    e.sval = name.copy()
    e.children = List[Expr]()
    e.children.append(x.copy())
    return e.copy()


def expr_bottomlit() -> Expr:
    return _blank(E_BOTTOMLIT)


def expr_interp(parts: List[Expr]) -> Expr:
    var e = _blank(E_INTERP)
    e.children = parts.copy()
    return e.copy()
