# Lexer for the CUE language, Mojo port (mojo-cue).
# ASCII-oriented: syntax characters are ASCII; string/identifier bytes are
# copied through as UTF-8 bytes.

comptime T_EOF: Int = 0
comptime T_IDENT: Int = 1
comptime T_STRING: Int = 2
comptime T_INT: Int = 3
comptime T_FLOAT: Int = 4
comptime T_LBRACE: Int = 5
comptime T_RBRACE: Int = 6
comptime T_LBRACK: Int = 7
comptime T_RBRACK: Int = 8
comptime T_LPAREN: Int = 9
comptime T_RPAREN: Int = 10
comptime T_COMMA: Int = 11
comptime T_COLON: Int = 12
comptime T_SEMI: Int = 13
comptime T_AMP: Int = 14
comptime T_PIPE: Int = 15
comptime T_PLUS: Int = 16
comptime T_MINUS: Int = 17
comptime T_STAR: Int = 18
comptime T_SLASH: Int = 19
comptime T_PERCENT: Int = 20
comptime T_BANG: Int = 21
comptime T_QUEST: Int = 22
comptime T_ASSIGN: Int = 23
comptime T_EQ: Int = 24
comptime T_NEQ: Int = 25
comptime T_LT: Int = 26
comptime T_LE: Int = 27
comptime T_GT: Int = 28
comptime T_GE: Int = 29
comptime T_DOT: Int = 30
comptime T_ELLIPSIS: Int = 31
comptime T_DOLLAR: Int = 32
comptime T_BYTES: Int = 33


struct Token(Copyable, Movable):
    var kind: Int
    var text: String
    var line: Int

    def __init__(out self, kind: Int, text: String, line: Int):
        self.kind = kind
        self.text = text.copy()
        self.line = line


struct Lexer(Copyable, Movable):
    var src: String
    var bytes: List[UInt8]
    var pos: Int
    var line: Int

    def __init__(out self, src: String):
        self.src = src.copy()
        var bs = List[UInt8]()
        for b in src.as_bytes():
            bs.append(UInt8(b))
        self.bytes = bs.copy()
        self.pos = 0
        self.line = 1

    def at_end(self) -> Bool:
        return self.pos >= len(self.bytes)

    def peek(self) -> Int:
        if self.at_end():
            return -1
        return Int(self.bytes[self.pos])

    def peek_at(self, off: Int) -> Int:
        if self.pos + off >= len(self.bytes):
            return -1
        return Int(self.bytes[self.pos + off])

    def bump(mut self) -> Int:
        var c = self.peek()
        if c == 10:
            self.line += 1
        self.pos += 1
        return c

    def slice_string(self, start: Int, end: Int) -> String:
        if end <= start:
            return String("")
        return String(self.src[byte=start:end])

    def skip_ws(mut self) raises:
        while not self.at_end():
            var c = self.peek()
            if c == 32 or c == 9 or c == 10 or c == 13:
                _ = self.bump()
            elif c == 47 and self.peek_at(1) == 47:  # // line comment
                while not self.at_end() and self.peek() != 10:
                    _ = self.bump()
            elif c == 47 and self.peek_at(1) == 42:  # /* block comment
                _ = self.bump()
                _ = self.bump()
                var closed = False
                while not self.at_end():
                    if self.peek() == 42 and self.peek_at(1) == 47:
                        _ = self.bump()
                        _ = self.bump()
                        closed = True
                        break
                    _ = self.bump()
                if not closed:
                    raise Error(
                        "unterminated block comment at line " + String(self.line)
                    )
            else:
                return

    def lex_string(mut self) raises -> String:
        return self.lex_quoted(34)

    def lex_bytes(mut self) raises -> String:
        # Single-quoted bytes literal: self.pos at opening quote.
        return self.lex_quoted(39)

    def lex_quoted(mut self, quote: Int) raises -> String:
        # self.pos is at the opening quote.
        _ = self.bump()
        var out = String("")
        while True:
            if self.at_end():
                raise Error("unterminated string at line " + String(self.line))
            var c = self.bump()
            if c == quote:  # closing quote
                break
            if c == 92:  # backslash escape
                var e = self.peek()
                if e == 40:  # \( interpolation: not yet supported
                    raise Error(
                        "string interpolation not yet supported (line "
                        + String(self.line)
                        + ")"
                    )
                _ = self.bump()
                if e == 110:
                    out += chr(10)
                elif e == 116:
                    out += chr(9)
                elif e == 114:
                    out += chr(13)
                elif e == 34 or e == 92 or e == 47:
                    out += chr(e)
                elif e == 98:
                    out += chr(8)
                elif e == 102:
                    out += chr(12)
                elif e == 117:  # \uXXXX (BMP only in v1)
                    var cp = 0
                    for _ in range(4):
                        var h = self.bump()
                        cp = cp * 16 + _hex_val(h)
                    out += chr(cp)
                else:
                    raise Error("invalid escape in string at line " + String(self.line))
            else:
                out += String(self.src[byte = self.pos - 1 : self.pos])
        return out

    def lex_number(mut self) raises -> Token:
        var start = self.pos
        var is_float = False
        if self.peek() == 48 and (self.peek_at(1) == 120 or self.peek_at(1) == 88):
            _ = self.bump()
            _ = self.bump()
            while not self.at_end() and (
                _is_digit(self.peek())
                or self.peek() in (97, 98, 99, 100, 101, 102, 65, 66, 67, 68, 69, 70)
                or self.peek() == 95
            ):
                _ = self.bump()
            return Token(T_INT, self.slice_string(start, self.pos), self.line)
        while not self.at_end() and (_is_digit(self.peek()) or self.peek() == 95):
            _ = self.bump()
        if self.peek() == 46 and _is_digit(self.peek_at(1)):
            is_float = True
            _ = self.bump()
            while not self.at_end() and (_is_digit(self.peek()) or self.peek() == 95):
                _ = self.bump()
        if self.peek() == 101 or self.peek() == 69:
            is_float = True
            _ = self.bump()
            if self.peek() == 43 or self.peek() == 45:
                _ = self.bump()
            while not self.at_end() and _is_digit(self.peek()):
                _ = self.bump()
        var kind = T_FLOAT if is_float else T_INT
        return Token(kind, self.slice_string(start, self.pos), self.line)

    def next_token(mut self) raises -> Token:
        self.skip_ws()
        var line = self.line
        if self.at_end():
            return Token(T_EOF, "", line)
        var c = self.peek()
        if c == 34:
            return Token(T_STRING, self.lex_string(), line)
        if c == 39:  # single-quoted bytes literal
            return Token(T_BYTES, self.lex_bytes(), line)
        if _is_digit(c):
            return self.lex_number()
        if _is_ident_start(c):
            var start = self.pos
            while not self.at_end() and _is_ident_char(self.peek()):
                _ = self.bump()
            var text = self.slice_string(start, self.pos)
            if text == "b" and self.peek() == 34:  # b"..." bytes literal
                return Token(T_BYTES, self.lex_string(), line)
            if text == "b" and self.peek() == 39:  # b'...' bytes literal
                return Token(T_BYTES, self.lex_bytes(), line)
            return Token(T_IDENT, text, line)
        _ = self.bump()
        if c == 123:
            return Token(T_LBRACE, "{", line)
        if c == 125:
            return Token(T_RBRACE, "}", line)
        if c == 91:
            return Token(T_LBRACK, "[", line)
        if c == 93:
            return Token(T_RBRACK, "]", line)
        if c == 40:
            return Token(T_LPAREN, "(", line)
        if c == 41:
            return Token(T_RPAREN, ")", line)
        if c == 44:
            return Token(T_COMMA, ",", line)
        if c == 58:
            return Token(T_COLON, ":", line)
        if c == 59:
            return Token(T_SEMI, ";", line)
        if c == 38:
            return Token(T_AMP, "&", line)
        if c == 124:
            return Token(T_PIPE, "|", line)
        if c == 43:
            return Token(T_PLUS, "+", line)
        if c == 42:
            return Token(T_STAR, "*", line)
        if c == 47:
            return Token(T_SLASH, "/", line)
        if c == 37:
            return Token(T_PERCENT, "%", line)
        if c == 63:
            return Token(T_QUEST, "?", line)
        if c == 36:
            return Token(T_DOLLAR, "$", line)
        if c == 45:
            if self.peek() == 62:  # ->
                _ = self.bump()
                return Token(T_DOLLAR, "->", line)
            return Token(T_MINUS, "-", line)
        if c == 33:  # ! or !=
            if self.peek() == 61:
                _ = self.bump()
                return Token(T_NEQ, "!=", line)
            return Token(T_BANG, "!", line)
        if c == 61:  # = or ==
            if self.peek() == 61:
                _ = self.bump()
                return Token(T_EQ, "==", line)
            return Token(T_ASSIGN, "=", line)
        if c == 60:  # < or <=
            if self.peek() == 61:
                _ = self.bump()
                return Token(T_LE, "<=", line)
            return Token(T_LT, "<", line)
        if c == 62:  # > or >=
            if self.peek() == 61:
                _ = self.bump()
                return Token(T_GE, ">=", line)
            return Token(T_GT, ">", line)
        if c == 46:  # . or ...
            if self.peek() == 46 and self.peek_at(1) == 46:
                _ = self.bump()
                _ = self.bump()
                return Token(T_ELLIPSIS, "...", line)
            return Token(T_DOT, ".", line)
        raise Error("unexpected character '" + String(c) + "' at line " + String(line))


def _is_digit(c: Int) -> Bool:
    return c >= 48 and c <= 57


def _is_ident_start(c: Int) -> Bool:
    return (c >= 65 and c <= 90) or (c >= 97 and c <= 122) or c == 95 or c == 35


def _is_ident_char(c: Int) -> Bool:
    return _is_ident_start(c) or _is_digit(c) or c == 45


def _hex_val(c: Int) -> Int:
    if c >= 48 and c <= 57:
        return c - 48
    if c >= 97 and c <= 102:
        return c - 87
    if c >= 65 and c <= 70:
        return c - 55
    return 0


def tokenize(src: String) raises -> List[Token]:
    var lx = Lexer(src)
    var out = List[Token]()
    while True:
        var t = lx.next_token()
        out.append(t.copy())
        if t.kind == T_EOF:
            break
    return out.copy()
