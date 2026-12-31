# Recursive-descent parser for CUE source -> AST (cue/ast.mojo).
# Grammar (v1, growing toward the CUE spec):
#   file    := decls
#   decl    := letDecl | ifDecl | forDecl | field | embedding
#   field   := label ("?" | "!")? (":" | "=") expr
#   expr    := disj ("|" disj)*          -- disjunction (lowest)
#   disj    := unify ("&" unify)*        -- unification binds tighter than |
#   unify   := add (("&" | "=~") add)*   -- =~ parsed, rejected at eval in v1
#   add     := mul (("+"|"-") mul)*
#   mul     := unary (("*"|"/"|"%") unary)*
#   unary   := ("-"|"!"|"+"|"*") unary | postfix
#   postfix := primary ("." ident | "[" expr "]")*
#   primary := literal | ident | ident "(" args ")" | "(" expr ")"
#            | "{" decls "}" | "[" elems "]"

from .lexer import (
    Token,
    tokenize,
    T_EOF,
    T_IDENT,
    T_STRING,
    T_INT,
    T_FLOAT,
    T_BYTES,
    T_AT,
)
from .lexer import T_LBRACE, T_RBRACE, T_LBRACK, T_RBRACK, T_LPAREN, T_RPAREN
from .lexer import T_COMMA, T_COLON, T_SEMI, T_AMP, T_PIPE, T_PLUS, T_MINUS
from .lexer import T_STAR, T_SLASH, T_PERCENT, T_BANG, T_QUEST, T_ASSIGN
from .lexer import T_EQ, T_NEQ, T_LT, T_LE, T_GT, T_GE, T_DOT, T_ELLIPSIS, T_TILDE
from .lexer import T_MATCH, T_NMATCH
from .ast import Expr, Field, expr_int, expr_float, expr_string, expr_bool
from .ast import expr_null, expr_ident, expr_struct, expr_list, expr_binary
from .ast import expr_unary, expr_wrap, expr_binary2, expr_select, expr_call
from .ast import expr_bytes, expr_bound
from .ast import field_named, field_embed, field_if, field_for
from .ast import field_for2, field_pattern, field_computed_label
from .ast import expr_comp, expr_ellipsis, expr_alias, expr_interp
from .ast import expr_bottomlit, field_import, field_package, expr_call_value
from .ast import E_STRUCT, E_BINARY


def _stamp_expr(e_in: Expr, exps: String) -> Expr:
    var e = e_in.copy()
    e.file_exp = exps.copy()
    for i in range(len(e.children)):
        e.children[i] = _stamp_expr(e.children[i].copy(), exps.copy())
    for i in range(len(e.args)):
        e.args[i] = _stamp_expr(e.args[i].copy(), exps.copy())
    for i in range(len(e.elems)):
        e.elems[i] = _stamp_expr(e.elems[i].copy(), exps.copy())
    for i in range(len(e.fields)):
        e.fields[i] = _stamp_field(e.fields[i].copy(), exps.copy())
    return e.copy()


def _stamp_field(f_in: Field, exps: String) -> Field:
    var f = f_in.copy()
    f.value = _stamp_expr(f.value.copy(), exps.copy())
    f.cond = _stamp_expr(f.cond.copy(), exps.copy())
    f.label_expr = _stamp_expr(f.label_expr.copy(), exps.copy())
    f.guard_expr = _stamp_expr(f.guard_expr.copy(), exps.copy())
    return f.copy()


def _is_builtin_name(name: String) -> Bool:
    var builtins = List[String]()
    builtins.append("len")
    builtins.append("close")
    builtins.append("__closeAll")
    builtins.append("__reclose")
    builtins.append("__test_experiment")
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


def _default_import_name(path: String) -> String:
    var last = path.copy()
    var i = path.byte_length() - 1
    while i >= 0:
        var c = Int(path.as_bytes()[i])
        if c == 47:  # /
            last = String(path[byte = i + 1 : path.byte_length()])
            break
        i -= 1
    var colon = -1
    for j in range(last.byte_length()):
        if Int(last.as_bytes()[j]) == 58:
            colon = j
    if colon >= 0:
        return String(last[byte = colon + 1 : last.byte_length()]).copy()
    return last.copy()


def _strip_pkg_qual(name: String) -> String:
    # Hidden labels may carry a $pkg qualifier in inline-test
    # formatting (_outputs$config); our single namespace stores
    # the base hidden name (Go: package-scoped hidden feature).
    if name.byte_length() == 0:
        return name.copy()
    var c0 = String(name[byte=0:1])
    if c0 != "#" and c0 != "_":
        return name.copy()
    var dollar = name.find("$")
    if dollar is None:
        return name.copy()
    return String(name[byte = 0 : dollar.value()]).copy()


struct Parser(Copyable, Movable):
    var toks: List[Token]
    var pos: Int
    var depth: Int
    var pending: List[Field]
    var experiments: List[String]

    def __init__(out self, toks: List[Token]):
        self.toks = toks.copy()
        self.pos = 0
        self.depth = 0
        self.pending = List[Field]()
        self.experiments = List[String]()
        self.experiments.append("explicitopen")

    def cur(self) -> Token:
        return self.toks[self.pos].copy()

    def advance(mut self) -> Token:
        var t = self.toks[self.pos].copy()
        if self.pos < len(self.toks) - 1:
            self.pos += 1
        return t.copy()

    def at(self, kind: Int) -> Bool:
        return self.toks[self.pos].kind == kind

    def at_ident(self, text: String) -> Bool:
        var t = self.toks[self.pos].copy()
        return t.kind == T_IDENT and t.text == text

    def expect(mut self, kind: Int, what: String) raises:
        if not self.at(kind):
            var t = self.cur()
            raise Error(
                "expected "
                + what
                + " but found '"
                + t.text
                + "' at line "
                + String(t.line)
            )
        _ = self.advance()

    def skip_seps(mut self):
        while self.at(T_COMMA) or self.at(T_SEMI):
            _ = self.advance()

    def _parse_import_decl(mut self) raises -> Field:
        _ = self.advance()  # import
        if self.at(T_LPAREN):
            _ = self.advance()
            var first = True
            var result = field_import("", "")
            self.skip_seps()
            while not self.at(T_RPAREN):
                var f = self._parse_import_spec()
                if first:
                    result = f.copy()
                    first = False
                else:
                    self.pending.append(f.copy())
                self.skip_seps()
            self.expect(T_RPAREN, "')' after import group")
            return result.copy()
        return self._parse_import_spec()

    def _parse_import_spec(mut self) raises -> Field:
        var alias = String("")
        var t0 = self.toks[self.pos].copy()
        if t0.kind == T_IDENT:
            alias = t0.text.copy()
            _ = self.advance()
        var ptok = self.advance()
        if ptok.kind != T_STRING:
            raise Error("expected import path string at line " + String(ptok.line))
        if alias.byte_length() == 0:
            alias = _default_import_name(ptok.text.copy())
        return field_import(alias.copy(), ptok.text.copy())

    def _skip_attrs(mut self):
        while self.at(T_AT):
            _ = self.advance()
            var attr_name = String("")
            if self.cur().kind == T_IDENT:
                attr_name = self.cur().text.copy()
                _ = self.advance()
            if self.at(T_LPAREN):
                var depth = 0
                var exp_names = List[String]()
                while True:
                    var tk = self.advance()
                    if tk.kind == T_LPAREN:
                        depth += 1
                    elif tk.kind == T_RPAREN:
                        depth -= 1
                        if depth == 0:
                            break
                    elif tk.kind == T_EOF:
                        break
                    elif depth == 1 and tk.kind == T_IDENT:
                        exp_names.append(tk.text.copy())
                if attr_name == "experiment":
                    if len(exp_names) == 0:
                        self.experiments = List[String]()
                    else:
                        for en in exp_names:
                            self.experiments.append(en.copy())

    def _exp_string(self) -> String:
        var out = String("")
        for i in range(len(self.experiments)):
            if i > 0:
                out += " "
            out += self.experiments[i]
        return out.copy()

    def _try_on(self) -> Bool:
        for e in self.experiments:
            if e == "try":
                return True
        return False

    def parse_decls_until(mut self, end_kind: Int) raises -> List[Field]:
        var out = List[Field]()
        while True:
            self.skip_seps()
            self._skip_attrs()
            self.skip_seps()
            if self.at(end_kind) or self.at(T_EOF):
                break
            var exps = self._exp_string()
            out.append(_stamp_field(self.parse_decl(), exps.copy()))
            for pf in self.pending:
                out.append(_stamp_field(pf.copy(), exps.copy()))
            self.pending = List[Field]()
        return out.copy()

    def parse_decl(mut self) raises -> Field:
        if self.at_ident("package"):
            _ = self.advance()
            var ptok = self.advance()
            if ptok.kind != T_IDENT:
                raise Error("expected package name at line " + String(ptok.line))
            return field_package(ptok.text.copy())
        if self.at_ident("import"):
            return self._parse_import_decl()
        if self.at_ident("let"):
            _ = self.advance()
            var name = self.advance()
            if name.kind != T_IDENT:
                raise Error("expected name after let at line " + String(name.line))
            self.expect(T_ASSIGN, "'=' after let name")
            var v = self.parse_expr()
            return field_named(name.text, False, False, True, v)
        if self.at_ident("if"):
            _ = self.advance()
            var cond = self.parse_expr()
            self.expect(T_LBRACE, "'{' after if condition")
            var body = self.parse_decls_until(T_RBRACE)
            self.expect(T_RBRACE, "'}' to close if body")
            var iff = field_if(cond, body)
            if self._try_on() and self.at_ident("else"):
                _ = self.advance()
                self.expect(T_LBRACE, "'{' after else")
                var else_body = self.parse_decls_until(T_RBRACE)
                self.expect(T_RBRACE, "'}' to close else body")
                iff.guard_expr = expr_struct(else_body.copy())
            return iff.copy()
        if self.at_ident("for"):
            return self._parse_for_decl()
        if self.at(T_ELLIPSIS):
            _ = self.advance()
            return field_embed(expr_ellipsis(expr_ident("_")))
        if self.at(T_LBRACK):
            var pat = self._try_pattern_decl()
            if pat[0]:
                return pat[1].copy()
        if self.at(T_LPAREN):
            var comp = self._try_computed_label_decl()
            if comp[0]:
                return comp[1].copy()
        # Try field: label ("?"|"!")? (":" | "=")
        var save = self.pos
        var t = self.cur()
        if t.kind == T_IDENT or t.kind == T_STRING:
            _ = self.advance()
            var fname_text = t.text.copy()
            if t.kind == T_IDENT:
                fname_text = _strip_pkg_qual(fname_text.copy())
            if t.kind == T_STRING and fname_text.byte_length() > 0:
                var fc0 = String(fname_text[byte=0:1])
                if fc0 == "#" or fc0 == "_":
                    fname_text = fname_text.copy() + String("\x01")
            var optional = False
            var required = False
            if self.at(T_QUEST):
                optional = True
                _ = self.advance()
            elif self.at(T_BANG):
                required = True
                _ = self.advance()
            if self.at(T_COLON) or self.at(T_ASSIGN):
                _ = self.advance()
                if t.kind == T_STRING:
                    var has_marker = False
                    for bi in range(t.text.byte_length()):
                        if Int(t.text.as_bytes()[bi]) == 1:
                            has_marker = True
                            break
                    if has_marker:
                        var lv = self.parse_expr()
                        var cf = field_computed_label(
                            self._mk_string_expr(t.text), lv.copy()
                        )
                        cf.optional = optional
                        cf.required = required
                        return cf.copy()
                if self.at(T_LBRACK):
                    var pat2 = self._try_pattern_decl()
                    if pat2[0]:
                        var pfields = List[Field]()
                        pfields.append(pat2[1].copy())
                        return field_named(
                            fname_text,
                            optional,
                            required,
                            False,
                            expr_struct(pfields.copy()),
                        )
                if self._at_label_chain():
                    var rest = self.parse_decl()
                    var one = List[Field]()
                    one.append(rest.copy())
                    return field_named(
                        fname_text, optional, required, False, expr_struct(one.copy())
                    )
                var v = self.parse_expr()
                return field_named(fname_text, optional, required, False, v)
            self.pos = save
        var e = self.parse_expr()
        if self.at(T_ELLIPSIS) and self.pos > 0:
            var prev_line = self.toks[self.pos - 1].line
            var ell_line = self.toks[self.pos].line
            if prev_line == ell_line:
                _ = self.advance()
                return field_embed(expr_ellipsis(e.copy()))
        return field_embed(e)

    def _parse_for_clause_header(mut self) raises -> Field:
        _ = self.advance()  # 'for'
        var v1 = self.advance()
        if v1.kind != T_IDENT:
            raise Error("expected variable after for at line " + String(v1.line))
        var key_name = String("")
        var var_name = v1.text.copy()
        if self.at(T_COMMA):
            _ = self.advance()
            var v2 = self.advance()
            if v2.kind != T_IDENT:
                raise Error(
                    "expected variable after ',' in for at line " + String(v2.line)
                )
            key_name = v1.text.copy()
            var_name = v2.text.copy()
        if not self.at_ident("in"):
            raise Error("expected 'in' in for declaration at line " + String(v1.line))
        _ = self.advance()
        var it = self.parse_expr()
        var guard_e = expr_null()
        if self.at_ident("if"):
            _ = self.advance()
            guard_e = self.parse_expr()
        var empty_body = List[Field]()
        return field_for2(
            key_name,
            var_name,
            it.copy(),
            guard_e.copy(),
            expr_struct(empty_body.copy()),
        )

    def _parse_for_decl(mut self) raises -> Field:
        var clause = self._parse_for_clause_header()
        var body = List[Field]()
        if self.at_ident("for"):
            body.append(self._parse_for_decl())
        else:
            self.expect(T_LBRACE, "'{' after for iterable")
            body = self.parse_decls_until(T_RBRACE)
            self.expect(T_RBRACE, "'}' to close for body")
        clause.value = expr_struct(body.copy())
        if self._try_on() and self.at_ident("fallback"):
            _ = self.advance()
            self.expect(T_LBRACE, "'{' after fallback")
            var fb_body = self.parse_decls_until(T_RBRACE)
            self.expect(T_RBRACE, "'}' to close fallback body")
            clause.guard_expr = expr_struct(fb_body.copy())
        return clause.copy()

    def _looks_like_decl(self) -> Bool:
        if self.pos + 1 >= len(self.toks):
            return False
        var t0 = self.toks[self.pos].copy()
        if t0.kind != T_IDENT and t0.kind != T_STRING:
            return False
        var i = self.pos + 1
        if self.toks[i].kind == T_QUEST or self.toks[i].kind == T_BANG:
            i += 1
        if i >= len(self.toks):
            return False
        var k = self.toks[i].kind
        return k == T_COLON or k == T_ASSIGN

    def _parse_comp_expr(mut self) raises -> Expr:
        var clauses = List[Field]()
        while self.at_ident("for") or self.at_ident("if"):
            if self.at_ident("if"):
                _ = self.advance()
                var cond2 = self.parse_expr()
                var no_fields = List[Field]()
                clauses.append(field_if(cond2.copy(), no_fields.copy()))
            else:
                clauses.append(self._parse_for_clause_header())
        self.expect(T_LBRACE, "'{' after for clause")
        var body = expr_null()
        if self._looks_like_decl():
            body = expr_struct(self.parse_decls_until(T_RBRACE))
        else:
            body = self.parse_expr()
        self.expect(T_RBRACE, "'}' after comprehension body")
        return expr_comp(clauses.copy(), body.copy())

    def _parse_tilde_aliases(mut self) raises -> Tuple[String, String]:
        var a1 = String("")
        var a2 = String("")
        if not self.at(T_TILDE):
            return (a1.copy(), a2.copy())
        _ = self.advance()
        self.expect(T_LPAREN, "'(' after '~' in label alias")
        var t1 = self.advance()
        if t1.kind == T_IDENT:
            a1 = t1.text.copy()
        if self.at(T_COMMA):
            _ = self.advance()
            var t2 = self.advance()
            if t2.kind == T_IDENT:
                a2 = t2.text.copy()
        self.expect(T_RPAREN, "')' after label aliases")
        return (a1.copy(), a2.copy())

    def _parse_decl_or_expr(mut self) raises -> Expr:
        if self._looks_like_decl():
            var d = self.parse_decl()
            var one = List[Field]()
            one.append(d.copy())
            return expr_struct(one.copy())
        return self.parse_expr()

    def _try_pattern_decl(mut self) raises -> Tuple[Bool, Field]:
        var save = self.pos
        try:
            _ = self.advance()  # '['
            var label = expr_null()
            if self.at_ident("for"):
                label = self._parse_comp_expr()
            else:
                label = self.parse_expr()
            self.expect(T_RBRACK, "']' after pattern label")
            var aliases = self._parse_tilde_aliases()
            if not (self.at(T_COLON) or self.at(T_ASSIGN)):
                self.pos = save
                return (False, field_embed(expr_null()))
            _ = self.advance()
            var v = self._parse_decl_or_expr()
            var pf = field_pattern(label.copy(), v.copy())
            pf.name = aliases[0].copy()
            pf.var_name = aliases[1].copy()
            return (True, pf.copy())
        except:
            self.pos = save
            return (False, field_embed(expr_null()))

    def _try_computed_label_decl(mut self) raises -> Tuple[Bool, Field]:
        var save = self.pos
        try:
            _ = self.advance()  # '('
            var label = self.parse_expr()
            self.expect(T_RPAREN, "')' after computed label")
            var aliases2 = self._parse_tilde_aliases()
            if not (self.at(T_COLON) or self.at(T_ASSIGN)):
                self.pos = save
                return (False, field_embed(expr_null()))
            _ = self.advance()
            var v = self._parse_decl_or_expr()
            var cf2 = field_computed_label(label.copy(), v.copy())
            cf2.name = aliases2[0].copy()
            cf2.var_name = aliases2[1].copy()
            return (True, cf2.copy())
        except:
            self.pos = save
            return (False, field_embed(expr_null()))

    def _at_label_chain(self) -> Bool:
        # True if the upcoming tokens are: label ("?"|"!")? (":"|"="),
        # i.e. a nested field shorthand like `x: y: 1`.
        if self.pos + 1 >= len(self.toks):
            return False
        var t0 = self.toks[self.pos].copy()
        if t0.kind != T_IDENT and t0.kind != T_STRING:
            return False
        var i = self.pos + 1
        if self.toks[i].kind == T_QUEST or self.toks[i].kind == T_BANG:
            i += 1
        if i >= len(self.toks):
            return False
        # Inner label must use ':' — `X=expr` after a label is an alias.
        return self.toks[i].kind == T_COLON

    def _op_same_line(self) -> Bool:
        if self.depth > 0:
            return True
        return self.pos > 0 and self.toks[self.pos].line == self.toks[self.pos - 1].line

    def parse_expr(mut self) raises -> Expr:
        return self.parse_or()

    def parse_or(mut self) raises -> Expr:
        var lhs = self.parse_unify()
        while self.at(T_PIPE) and self._op_same_line():
            _ = self.advance()
            var rhs = self.parse_unify()
            lhs = expr_binary("|", lhs, rhs)
        return lhs.copy()

    def parse_unify(mut self) raises -> Expr:
        var lhs = self.parse_cmp()
        while self.at(T_AMP) and self._op_same_line():
            _ = self.advance()
            var rhs = self.parse_cmp()
            lhs = expr_binary("&", lhs, rhs)
        return lhs.copy()

    def parse_cmp(mut self) raises -> Expr:
        var lhs = self.parse_add()
        while self._op_same_line() and (
            self.at(T_EQ)
            or self.at(T_NEQ)
            or self.at(T_LT)
            or self.at(T_LE)
            or self.at(T_GT)
            or self.at(T_GE)
            or self.at(T_MATCH)
            or self.at(T_NMATCH)
        ):
            var op = self.advance()
            var rhs = self.parse_add()
            lhs = expr_binary(op.text, lhs, rhs)
        return lhs.copy()

    def parse_add(mut self) raises -> Expr:
        var lhs = self.parse_mul()
        while (self.at(T_PLUS) or self.at(T_MINUS)) and self._op_same_line():
            var op = self.advance()
            var rhs = self.parse_mul()
            lhs = expr_binary(op.text, lhs, rhs)
        return lhs.copy()

    def parse_unary(mut self) raises -> Expr:
        if self.at(T_MATCH):
            _ = self.advance()
            return expr_bound("=~", self.parse_unary())
        if self.at(T_LT) or self.at(T_LE) or self.at(T_GT) or self.at(T_GE):
            var op = self.advance()
            return expr_bound(op.text, self.parse_unary())
        if self.at(T_MINUS):
            _ = self.advance()
            return expr_unary("-", self.parse_unary())
        if self.at(T_PLUS):
            _ = self.advance()
            return expr_unary("+", self.parse_unary())
        if self.at(T_BANG):
            _ = self.advance()
            return expr_unary("!", self.parse_unary())
        if self.at(T_STAR):
            _ = self.advance()
            return expr_wrap(14, self.parse_unary())
        return self.parse_postfix()

    def parse_postfix(mut self) raises -> Expr:
        var e = self.parse_primary()
        while True:
            # Postfix ./[ must be on the same line as the preceding token:
            # a '[' starting a new line begins a new declaration (pattern).
            var same_line = (
                self.pos > 0
                and self.toks[self.pos].line == self.toks[self.pos - 1].line
            )
            if same_line and self.at(T_DOT):
                _ = self.advance()
                var name = self.advance()
                if name.kind != T_IDENT and name.kind != T_STRING:
                    raise Error(
                        "expected field name after '.' at line " + String(name.line)
                    )
                e = expr_select(e, _strip_pkg_qual(name.text.copy()))
            elif same_line and self.at(T_LPAREN):
                _ = self.advance()
                var call_args = List[Expr]()
                self.skip_seps()
                if not self.at(T_RPAREN):
                    while True:
                        call_args.append(self.parse_expr())
                        self.skip_seps()
                        if self.at(T_RPAREN):
                            break
                self.expect(T_RPAREN, "')' after call arguments")
                e = expr_call_value(e.copy(), call_args.copy())
            elif same_line and self.at(T_LBRACK):
                _ = self.advance()
                var idx = self.parse_expr()
                self.expect(T_RBRACK, "']' after index")
                e = expr_binary2(12, e, idx)
            else:
                break
        return e.copy()

    def _mk_string_expr(mut self, text: String) raises -> Expr:
        # Lexer encodes interpolation as chr(1) inner-source chr(2).
        var has_marker = False
        for i in range(text.byte_length()):
            if Int(text.as_bytes()[i]) == 1:
                has_marker = True
                break
        if not has_marker:
            return expr_string(text.copy())
        var parts = List[Expr]()
        var cur = String("")
        var in_interp = False
        for i in range(text.byte_length()):
            var b = Int(text.as_bytes()[i])
            if b == 1:
                if cur.byte_length() > 0:
                    parts.append(expr_string(cur.copy()))
                    cur = String("")
                in_interp = True
            elif b == 2:
                var inner = Parser(tokenize(cur.copy()))
                var e = inner.parse_expr()
                if not inner.at(T_EOF):
                    raise Error("trailing tokens in interpolation: " + cur.copy())
                parts.append(e.copy())
                cur = String("")
                in_interp = False
            else:
                cur += String(text[byte = i : i + 1])
        if in_interp:
            raise Error("unterminated interpolation in string")
        if cur.byte_length() > 0:
            parts.append(expr_string(cur.copy()))
        return expr_interp(parts.copy())

    def parse_primary(mut self) raises -> Expr:
        var t = self.cur()
        if t.kind == T_INT:
            _ = self.advance()
            if _int_literal_overflows(t.text.copy()):
                var raw = _strip_underscores(t.text.copy())
                var sp2 = _split_suffix(raw.copy())
                var digits_only = sp2[1] == 1.0
                if digits_only:
                    for ci2 in range(raw.byte_length()):
                        var cc2 = Int(raw.as_bytes()[ci2])
                        if cc2 < 48 or cc2 > 57:
                            digits_only = False
                            break
                if digits_only and raw.byte_length() > 0:
                    var be = expr_int(0)
                    be.sval = raw.copy()
                    return be.copy()
                return expr_float(_parse_float(t.text.copy()))
            return expr_int(_parse_int(t.text))
        if t.kind == T_FLOAT:
            _ = self.advance()
            var fv = _parse_float(t.text)
            var spf2 = _split_suffix(_strip_underscores(t.text.copy()))
            if (
                spf2[1] != 1.0
                and fv == Float64(Int(fv))
                and fv < 9.0e15
                and fv > -9.0e15
            ):
                return expr_int(Int(fv))
            return expr_float(fv)
        if t.kind == T_STRING:
            _ = self.advance()
            return self._mk_string_expr(t.text)
        if t.kind == T_BYTES:
            _ = self.advance()
            var se = self._mk_string_expr(t.text)
            if se.kind == 20:  # E_INTERP: mark bytes via ival
                se.ival = 1
                return se.copy()
            return expr_bytes(t.text)
        if t.kind == T_IDENT:
            if t.text == "_|_":
                _ = self.advance()
                return expr_bottomlit()
            if t.text == "true":
                _ = self.advance()
                return expr_bool(True)
            if t.text == "false":
                _ = self.advance()
                return expr_bool(False)
            if t.text == "null":
                _ = self.advance()
                return expr_null()
            _ = self.advance()
            if self.at(T_LPAREN) and _is_builtin_name(t.text.copy()):
                _ = self.advance()
                var args = List[Expr]()
                self.skip_seps()
                while not self.at(T_RPAREN):
                    args.append(self.parse_expr())
                    self.skip_seps()
                self.expect(T_RPAREN, "')' after call arguments")
                return expr_call(t.text, args)
            if self.at(T_ASSIGN):
                _ = self.advance()
                return expr_alias(t.text, self.parse_unary())
            return expr_ident(_strip_pkg_qual(t.text.copy()))
        if t.kind == T_LPAREN:
            _ = self.advance()
            self.depth += 1
            var e = self.parse_expr()
            self.depth -= 1
            self.expect(T_RPAREN, "')'")
            return e.copy()
        if t.kind == T_LBRACE:
            _ = self.advance()
            var fields = self.parse_decls_until(T_RBRACE)
            self.expect(T_RBRACE, "'}'")
            return expr_struct(fields)
        if t.kind == T_LBRACK:
            _ = self.advance()
            if self.at_ident("for") or self.at_ident("if"):
                var comp = self._parse_comp_expr()
                self.expect(T_RBRACK, "']' after comprehension")
                return comp.copy()
            var elems = List[Expr]()
            self.skip_seps()
            while not self.at(T_RBRACK):
                if self.at(T_ELLIPSIS):
                    _ = self.advance()
                    var tail = expr_ident("_")
                    if not self.at(T_RBRACK):
                        tail = self.parse_expr()
                    elems.append(expr_ellipsis(tail.copy()))
                elif self.at_ident("if") or self.at_ident("for"):
                    elems.append(self._parse_comp_expr())
                else:
                    elems.append(self.parse_expr())
                self.skip_seps()
            self.expect(T_RBRACK, "']' after list elements")
            return expr_list(elems)
        raise Error("unexpected token '" + t.text + "' at line " + String(t.line))

    def parse_mul(mut self) raises -> Expr:
        var lhs = self.parse_unary()
        while (
            self.at(T_STAR) or self.at(T_SLASH) or self.at(T_PERCENT)
        ) and self._op_same_line():
            var op = self.advance()
            var rhs = self.parse_unary()
            lhs = expr_binary(op.text, lhs, rhs)
        return lhs.copy()


def parse_source(src: String) raises -> Expr:
    """Parse a whole CUE file into an implicit top-level struct Expr."""
    var p = Parser(tokenize(src))
    var fields = p.parse_decls_until(T_EOF)
    if not p.at(T_EOF):
        var t = p.cur()
        raise Error(
            "unexpected trailing token '" + t.text + "' at line " + String(t.line)
        )
    return expr_struct(fields)


def _strip_underscores(s: String) -> String:
    var out = String("")
    for i in range(s.byte_length()):
        var ch = String(s[byte = i : i + 1])
        if ch != "_":
            out += ch
    return out


def _split_suffix(text: String) -> Tuple[String, Float64]:
    # Split trailing SI suffix (K/M/G/T/P/E, Ki/Mi/Gi/Ti/Pi/Ei). Hex excluded
    # by caller. Returns (digits, multiplier); multiplier 1.0 if none/unknown.
    var end = text.byte_length()
    var start = end
    while start > 0:
        var c = Int(text.as_bytes()[start - 1])
        if (c >= 65 and c <= 90) or (c >= 97 and c <= 122):
            start -= 1
        else:
            break
    if start == end or start == 0:
        return (text.copy(), 1.0)
    var suffix = String(text[byte=start:end])
    var mult = 1.0
    if suffix == "K":
        mult = 1e3
    elif suffix == "M":
        mult = 1e6
    elif suffix == "G":
        mult = 1e9
    elif suffix == "T":
        mult = 1e12
    elif suffix == "P":
        mult = 1e15
    elif suffix == "E":
        mult = 1e18
    elif suffix == "Ki":
        mult = 1024.0
    elif suffix == "Mi":
        mult = 1024.0 * 1024.0
    elif suffix == "Gi":
        mult = 1024.0 * 1024.0 * 1024.0
    elif suffix == "Ti":
        mult = 1024.0 * 1024.0 * 1024.0 * 1024.0
    elif suffix == "Pi":
        mult = 1024.0 * 1024.0 * 1024.0 * 1024.0 * 1024.0
    elif suffix == "Ei":
        mult = 1024.0 * 1024.0 * 1024.0 * 1024.0 * 1024.0 * 1024.0
    else:
        return (text.copy(), 1.0)
    return (String(text[byte=0:start]).copy(), mult)


def _int_literal_overflows(text: String) raises -> Bool:
    var s = _strip_underscores(text)
    var sp = _split_suffix(s.copy())
    if sp[1] != 1.0:
        s = sp[0].copy()
    if s.byte_length() > 2 and String(s[byte=0:2]) == "0x":
        return s.byte_length() - 2 > 16
    var i0 = 0
    if s.byte_length() > 0 and String(s[byte=0:1]) == "-":
        i0 = 1
    var digits = String(s[byte=i0:])
    # Strip leading zeros for magnitude comparison.
    var z = 0
    while z + 1 < digits.byte_length() and String(digits[byte = z : z + 1]) == "0":
        z += 1
    digits = String(digits[byte=z:])
    if digits.byte_length() > 19:
        return True
    if digits.byte_length() == 19 and digits > "9223372036854775807":
        return True
    return False


def _parse_int(text: String) raises -> Int:
    var s = _strip_underscores(text)
    if s.byte_length() > 2 and String(s[byte=0:2]) == "0x":
        var v = 0
        for i in range(2, s.byte_length()):
            var c = Int(s.as_bytes()[i])
            var d = 0
            if c >= 48 and c <= 57:
                d = c - 48
            elif c >= 97 and c <= 102:
                d = c - 87
            elif c >= 65 and c <= 70:
                d = c - 55
            v = v * 16 + d
        return v
    var v = 0
    var neg = False
    var i0 = 0
    if s.byte_length() > 0 and String(s[byte=0:1]) == "-":
        neg = True
        i0 = 1
    var digit_end = s.byte_length()
    var mult = 1.0
    var sp = _split_suffix(s.copy())
    if sp[1] != 1.0:
        digit_end = sp[0].byte_length()
        mult = sp[1]
    for i in range(i0, digit_end):
        var c = Int(s.as_bytes()[i])
        if c < 48 or c > 57:
            raise Error("invalid integer literal: " + s)
        v = v * 10 + (c - 48)
    if mult != 1.0:
        v = Int(Float64(v) * mult)
    return -v if neg else v


def _parse_float(text: String) raises -> Float64:
    var s = _strip_underscores(text)
    var spf = _split_suffix(s.copy())
    var mult = spf[1]
    if mult != 1.0:
        s = spf[0].copy()
    var v = 0.0
    var frac_digits = 0
    var seen_dot = False
    var exp = 0
    var i = 0
    var neg = False
    if s.byte_length() > 0 and String(s[byte=0:1]) == "-":
        neg = True
        i = 1
    while i < s.byte_length():
        var ch = String(s[byte = i : i + 1])
        if ch == ".":
            seen_dot = True
        elif ch == "e" or ch == "E":
            i += 1
            var eneg = False
            if i < s.byte_length() and String(s[byte = i : i + 1]) == "-":
                eneg = True
                i += 1
            elif i < s.byte_length() and String(s[byte = i : i + 1]) == "+":
                i += 1
            var e = 0
            while i < s.byte_length():
                var c = Int(s.as_bytes()[i])
                if c < 48 or c > 57:
                    break
                e = e * 10 + (c - 48)
                i += 1
            exp = -e if eneg else e
            break
        else:
            var c = Int(s.as_bytes()[i])
            if c < 48 or c > 57:
                raise Error("invalid float literal: " + s)
            v = v * 10.0 + Float64(c - 48)
            if seen_dot:
                frac_digits += 1
        i += 1
    var scale = 1.0
    for _ in range(frac_digits):
        scale = scale * 10.0
    v = v / scale
    var esign: Int = exp
    if esign > 0:
        for _ in range(esign):
            v = v * 10.0
    elif esign < 0:
        for _ in range(-esign):
            v = v / 10.0
    v = v * mult
    return -v if neg else v
