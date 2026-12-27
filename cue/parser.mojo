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

from .lexer import Token, tokenize, T_EOF, T_IDENT, T_STRING, T_INT, T_FLOAT, T_BYTES
from .lexer import T_LBRACE, T_RBRACE, T_LBRACK, T_RBRACK, T_LPAREN, T_RPAREN
from .lexer import T_COMMA, T_COLON, T_SEMI, T_AMP, T_PIPE, T_PLUS, T_MINUS
from .lexer import T_STAR, T_SLASH, T_PERCENT, T_BANG, T_QUEST, T_ASSIGN
from .lexer import T_EQ, T_NEQ, T_LT, T_LE, T_GT, T_GE, T_DOT
from .ast import Expr, Field, expr_int, expr_float, expr_string, expr_bool
from .ast import expr_null, expr_ident, expr_struct, expr_list, expr_binary
from .ast import expr_unary, expr_wrap, expr_binary2, expr_select, expr_call
from .ast import expr_bytes, expr_bound
from .ast import field_named, field_embed, field_if, field_for
from .ast import E_STRUCT, E_BINARY


struct Parser(Copyable, Movable):
    var toks: List[Token]
    var pos: Int

    def __init__(out self, toks: List[Token]):
        self.toks = toks.copy()
        self.pos = 0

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

    def parse_decls_until(mut self, end_kind: Int) raises -> List[Field]:
        var out = List[Field]()
        while True:
            self.skip_seps()
            if self.at(end_kind) or self.at(T_EOF):
                break
            out.append(self.parse_decl())
        return out.copy()

    def parse_decl(mut self) raises -> Field:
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
            return field_if(cond, body)
        if self.at_ident("for"):
            _ = self.advance()
            var vtok = self.advance()
            if vtok.kind != T_IDENT:
                raise Error("expected variable after for at line " + String(vtok.line))
            if not self.at_ident("in"):
                raise Error(
                    "expected 'in' in for declaration at line " + String(vtok.line)
                )
            _ = self.advance()
            var it = self.parse_expr()
            self.expect(T_LBRACE, "'{' after for iterable")
            var body = self.parse_decls_until(T_RBRACE)
            self.expect(T_RBRACE, "'}' to close for body")
            return field_for(vtok.text, it, body)
        # Try field: label ("?"|"!")? (":" | "=")
        var save = self.pos
        var t = self.cur()
        if t.kind == T_IDENT or t.kind == T_STRING:
            _ = self.advance()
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
                if self._at_label_chain():
                    var rest = self.parse_decl()
                    var one = List[Field]()
                    one.append(rest.copy())
                    return field_named(
                        t.text, optional, required, False, expr_struct(one.copy())
                    )
                var v = self.parse_expr()
                return field_named(t.text, optional, required, False, v)
            self.pos = save
        var e = self.parse_expr()
        return field_embed(e)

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
        return self.toks[i].kind == T_COLON or self.toks[i].kind == T_ASSIGN

    def parse_expr(mut self) raises -> Expr:
        return self.parse_or()

    def parse_or(mut self) raises -> Expr:
        var lhs = self.parse_unify()
        while self.at(T_PIPE):
            _ = self.advance()
            var rhs = self.parse_unify()
            lhs = expr_binary("|", lhs, rhs)
        return lhs.copy()

    def parse_unify(mut self) raises -> Expr:
        var lhs = self.parse_cmp()
        while self.at(T_AMP):
            _ = self.advance()
            var rhs = self.parse_cmp()
            lhs = expr_binary("&", lhs, rhs)
        return lhs.copy()

    def parse_cmp(mut self) raises -> Expr:
        var lhs = self.parse_add()
        while (
            self.at(T_EQ)
            or self.at(T_NEQ)
            or self.at(T_LT)
            or self.at(T_LE)
            or self.at(T_GT)
            or self.at(T_GE)
        ):
            var op = self.advance()
            var rhs = self.parse_add()
            lhs = expr_binary(op.text, lhs, rhs)
        return lhs.copy()

    def parse_add(mut self) raises -> Expr:
        var lhs = self.parse_mul()
        while self.at(T_PLUS) or self.at(T_MINUS):
            var op = self.advance()
            var rhs = self.parse_mul()
            lhs = expr_binary(op.text, lhs, rhs)
        return lhs.copy()

    def parse_unary(mut self) raises -> Expr:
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
            if self.at(T_DOT):
                _ = self.advance()
                var name = self.advance()
                if name.kind != T_IDENT and name.kind != T_STRING:
                    raise Error(
                        "expected field name after '.' at line " + String(name.line)
                    )
                e = expr_select(e, name.text)
            elif self.at(T_LBRACK):
                _ = self.advance()
                var idx = self.parse_expr()
                self.expect(T_RBRACK, "']' after index")
                e = expr_binary2(12, e, idx)
            else:
                break
        return e.copy()

    def parse_primary(mut self) raises -> Expr:
        var t = self.cur()
        if t.kind == T_INT:
            _ = self.advance()
            return expr_int(_parse_int(t.text))
        if t.kind == T_FLOAT:
            _ = self.advance()
            return expr_float(_parse_float(t.text))
        if t.kind == T_STRING:
            _ = self.advance()
            return expr_string(t.text)
        if t.kind == T_BYTES:
            _ = self.advance()
            return expr_bytes(t.text)
        if t.kind == T_IDENT:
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
            if self.at(T_LPAREN):
                _ = self.advance()
                var args = List[Expr]()
                self.skip_seps()
                while not self.at(T_RPAREN):
                    args.append(self.parse_expr())
                    self.skip_seps()
                self.expect(T_RPAREN, "')' after call arguments")
                return expr_call(t.text, args)
            return expr_ident(t.text)
        if t.kind == T_LPAREN:
            _ = self.advance()
            var e = self.parse_expr()
            self.expect(T_RPAREN, "')'")
            return e.copy()
        if t.kind == T_LBRACE:
            _ = self.advance()
            var fields = self.parse_decls_until(T_RBRACE)
            self.expect(T_RBRACE, "'}'")
            return expr_struct(fields)
        if t.kind == T_LBRACK:
            _ = self.advance()
            var elems = List[Expr]()
            self.skip_seps()
            while not self.at(T_RBRACK):
                elems.append(self.parse_expr())
                self.skip_seps()
            self.expect(T_RBRACK, "']' after list elements")
            return expr_list(elems)
        raise Error("unexpected token '" + t.text + "' at line " + String(t.line))

    def parse_mul(mut self) raises -> Expr:
        var lhs = self.parse_unary()
        while self.at(T_STAR) or self.at(T_SLASH) or self.at(T_PERCENT):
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
    for i in range(i0, s.byte_length()):
        var c = Int(s.as_bytes()[i])
        if c < 48 or c > 57:
            raise Error("invalid integer literal: " + s)
        v = v * 10 + (c - 48)
    return -v if neg else v


def _parse_float(text: String) raises -> Float64:
    var s = _strip_underscores(text)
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
    return -v if neg else v
