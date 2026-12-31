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
comptime T_MATCH: Int = 34
comptime T_NMATCH: Int = 35
comptime T_AT: Int = 36
comptime T_TILDE: Int = 36


struct Token(Copyable, Movable):
    var kind: Int
    var text: String
    var line: Int

    def __init__(out self, kind: Int, text: String, line: Int):
        self.kind = kind
        self.text = text.copy()
        self.line = line


def _raw_triple_post(raw0: String, nhash: Int) raises -> String:
    var raw = raw0.copy()
    if raw.byte_length() > 0 and String(raw[byte=0:1]) == "\n":
        raw = String(raw[byte = 1 : raw.byte_length()])
    var last_nl = -1
    for i in range(raw.byte_length()):
        if String(raw[byte = i : i + 1]) == "\n":
            last_nl = i
    var indent = String("")
    var closing_own_line = False
    if last_nl >= 0:
        var suffix = String(raw[byte = last_nl + 1 : raw.byte_length()])
        var all_ws = True
        for i2 in range(suffix.byte_length()):
            var ch = String(suffix[byte = i2 : i2 + 1])
            if ch != " " and ch != "\t":
                all_ws = False
        if all_ws:
            indent = suffix.copy()
            closing_own_line = True
    var text = raw.copy()
    if indent.byte_length() > 0:
        var out2 = String("")
        var at_line_start = True
        var i3 = 0
        while i3 < text.byte_length():
            if at_line_start and String(text[byte = i3 : i3 + 1]) == indent[byte=0:1]:
                var matched = True
                for j in range(indent.byte_length()):
                    if i3 + j >= text.byte_length() or String(
                        text[byte = i3 + j : i3 + j + 1]
                    ) != String(indent[byte = j : j + 1]):
                        matched = False
                        break
                if matched:
                    i3 += indent.byte_length()
                    at_line_start = False
                    continue
            var ch2 = String(text[byte = i3 : i3 + 1])
            out2 += ch2
            at_line_start = ch2 == "\n"
            i3 += 1
        text = out2.copy()
    if (
        closing_own_line
        and text.byte_length() > 0
        and String(text[byte = text.byte_length() - 1 : text.byte_length()]) == "\n"
    ):
        text = String(text[byte = 0 : text.byte_length() - 1])
    # Raw processing: \<hashes>( interpolation and \<hashes> EOL joins.
    var out3 = String("")
    var i4 = 0
    while i4 < text.byte_length():
        var ch4 = String(text[byte = i4 : i4 + 1])
        if ch4 == "\\":
            var nh = 0
            while (
                i4 + 1 + nh < text.byte_length()
                and String(text[byte = i4 + 1 + nh : i4 + 2 + nh]) == "#"
            ):
                nh += 1
            if nh == nhash and i4 + 1 + nh < text.byte_length():
                var after = String(text[byte = i4 + 1 + nh : i4 + 2 + nh])
                if after == "(":
                    var depth2 = 1
                    var j4 = i4 + 2 + nh
                    while j4 < text.byte_length() and depth2 > 0:
                        var cj = String(text[byte = j4 : j4 + 1])
                        if cj == "(":
                            depth2 += 1
                        elif cj == ")":
                            depth2 -= 1
                            if depth2 == 0:
                                break
                        j4 += 1
                    out3 += chr(1)
                    out3 += String(text[byte = i4 + 2 + nh : j4])
                    out3 += chr(2)
                    i4 = j4 + 1
                    continue
                var k4 = i4 + 1 + nh
                while k4 < text.byte_length() and String(text[byte = k4 : k4 + 1]) in (
                    " ",
                    "\t",
                ):
                    k4 += 1
                if k4 < text.byte_length() and String(text[byte = k4 : k4 + 1]) == "\n":
                    i4 = k4 + 1
                    continue
        out3 += ch4
        i4 += 1
    return out3.copy()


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
                if e == 40:  # \( interpolation: capture inner source between markers
                    _ = self.bump()
                    var istart = self.pos
                    var depth = 1
                    while not self.at_end() and depth > 0:
                        var d = self.bump()
                        if d == 40:
                            depth += 1
                        elif d == 41:
                            depth -= 1
                            if depth == 0:
                                break
                        elif d == 34 or d == 39:
                            var q = d
                            while not self.at_end():
                                var qc = self.bump()
                                if qc == 92:
                                    _ = self.bump()
                                elif qc == q:
                                    break
                    if depth > 0:
                        raise Error(
                            "unterminated interpolation at line " + String(self.line)
                        )
                    out += chr(1)
                    out += self.slice_string(istart, self.pos - 1)
                    out += chr(2)
                    continue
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
                var clen = 1
                if c >= 194 and c < 224:
                    clen = 2
                elif c >= 224 and c < 240:
                    clen = 3
                elif c >= 240:
                    clen = 4
                out += String(self.src[byte = self.pos - 1 : self.pos - 1 + clen])
                for _ in range(clen - 1):
                    _ = self.bump()
        return out

    def lex_triple(mut self, quote: Int) raises -> String:
        # self.pos at first of three quotes. Content is raw until closing
        # triple quote; common indentation (from the closing line) stripped.
        _ = self.bump()
        _ = self.bump()
        _ = self.bump()
        var start = self.pos
        var end = -1
        while not self.at_end():
            if (
                self.peek() == quote
                and self.peek_at(1) == quote
                and self.peek_at(2) == quote
            ):
                end = self.pos
                _ = self.bump()
                _ = self.bump()
                _ = self.bump()
                break
            _ = self.bump()
        if end < 0:
            raise Error(
                "unterminated triple-quoted string at line " + String(self.line)
            )
        var raw = self.slice_string(start, end)
        if raw.byte_length() > 0 and String(raw[byte=0:1]) == "\n":
            raw = String(raw[byte = 1 : raw.byte_length()])
        # Dedent by the closing line's indentation.
        var last_nl = -1
        for i in range(raw.byte_length()):
            if String(raw[byte = i : i + 1]) == "\n":
                last_nl = i
        var indent = String("")
        var closing_own_line = False
        if last_nl >= 0:
            var suffix = String(raw[byte = last_nl + 1 : raw.byte_length()])
            var all_ws = True
            for i in range(suffix.byte_length()):
                var ch = String(suffix[byte = i : i + 1])
                if ch != " " and ch != "\t":
                    all_ws = False
            if all_ws:
                indent = suffix.copy()
                closing_own_line = True
        var text = raw.copy()
        if indent.byte_length() > 0:
            var out2 = String("")
            var at_line_start = True
            var i2 = 0
            while i2 < text.byte_length():
                if (
                    at_line_start
                    and String(text[byte = i2 : i2 + 1]) == indent[byte=0:1]
                ):
                    var matched = True
                    for j in range(indent.byte_length()):
                        if i2 + j >= text.byte_length() or String(
                            text[byte = i2 + j : i2 + j + 1]
                        ) != String(indent[byte = j : j + 1]):
                            matched = False
                            break
                    if matched:
                        i2 += indent.byte_length()
                        at_line_start = False
                        continue
                var ch2 = String(text[byte = i2 : i2 + 1])
                out2 += ch2
                at_line_start = ch2 == "\n"
                i2 += 1
            text = out2.copy()
        if (
            closing_own_line
            and text.byte_length() > 0
            and String(text[byte = text.byte_length() - 1 : text.byte_length()]) == "\n"
        ):
            text = (
                String(
                    text[byte = 0 : text.byte_length() - 1 - indent.byte_length()]
                ) if indent.byte_length()
                > 0
                and text.byte_length() > indent.byte_length()
                and String(
                    text[
                        byte = text.byte_length()
                        - indent.byte_length() : text.byte_length()
                    ]
                )
                == indent else String(text[byte = 0 : text.byte_length() - 1])
            )
        # Process escapes.
        var out3 = String("")
        var i3 = 0
        while i3 < text.byte_length():
            var ch3 = String(text[byte = i3 : i3 + 1])
            if ch3 == "\\" and i3 + 1 < text.byte_length():
                var e = String(text[byte = i3 + 1 : i3 + 2])
                if e == "(":
                    var depth2 = 1
                    var j3 = i3 + 2
                    while j3 < text.byte_length() and depth2 > 0:
                        var cj = String(text[byte = j3 : j3 + 1])
                        if cj == "(":
                            depth2 += 1
                        elif cj == ")":
                            depth2 -= 1
                            if depth2 == 0:
                                break
                        j3 += 1
                    out3 += chr(1)
                    out3 += String(text[byte = i3 + 2 : j3])
                    out3 += chr(2)
                    i3 = j3 + 1
                elif e == " " or e == "\t":
                    var k3 = i3 + 1
                    while k3 < text.byte_length() and String(
                        text[byte = k3 : k3 + 1]
                    ) in (" ", "\t"):
                        k3 += 1
                    if (
                        k3 < text.byte_length()
                        and String(text[byte = k3 : k3 + 1]) == "\n"
                    ):
                        i3 = k3 + 1
                    else:
                        out3 += e
                        i3 += 2
                elif e == "\n":
                    i3 += 2
                elif e == "n":
                    out3 += chr(10)
                    i3 += 2
                elif e == "t":
                    out3 += chr(9)
                    i3 += 2
                elif e == "r":
                    out3 += chr(13)
                    i3 += 2
                elif e == "u":
                    var cp = 0
                    for k in range(4):
                        if i3 + 2 + k < text.byte_length():
                            cp = cp * 16 + _hex_val(Int(text.as_bytes()[i3 + 2 + k]))
                    out3 += chr(cp)
                    i3 += 6
                else:
                    out3 += e
                    i3 += 2
            else:
                out3 += ch3
                i3 += 1
        return out3.copy()

    def lex_raw(mut self, nhash: Int, quote: Int) raises -> String:
        # self.pos at first '#'; content raw until quote + nhash '#'.
        var content_start = self.pos + nhash + 1
        var b0 = self.src.as_bytes()
        var is_triple = (
            content_start + 1 < len(b0)
            and Int(b0[content_start]) == quote
            and Int(b0[content_start + 1]) == quote
        )
        if is_triple:
            var tstart = content_start + 2
            var ti = tstart
            while ti + 2 < len(b0):
                if (
                    Int(b0[ti]) == quote
                    and Int(b0[ti + 1]) == quote
                    and Int(b0[ti + 2]) == quote
                ):
                    var ok2 = True
                    for k2 in range(nhash):
                        if ti + 3 + k2 >= len(b0) or Int(b0[ti + 3 + k2]) != 35:
                            ok2 = False
                            break
                    if ok2:
                        var tcontent = self.slice_string(tstart, ti)
                        self.pos = ti + 3 + nhash
                        # Advance line counter past consumed newlines.
                        for nch in tcontent.as_bytes():
                            if Int(nch) == 10:
                                self.line += 1
                        return _raw_triple_post(tcontent.copy(), nhash)
                ti += 1
            raise Error("unterminated raw string")
        var i = content_start
        var b = self.src.as_bytes()
        while i < len(b):
            if Int(b[i]) == quote:
                var ok = True
                for k in range(nhash):
                    if i + 1 + k >= len(b) or Int(b[i + 1 + k]) != 35:
                        ok = False
                        break
                if ok:
                    var content = self.slice_string(content_start, i)
                    self.pos = i + 1 + nhash
                    return content.copy()
            i += 1
        raise Error("unterminated raw string")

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
        # Consume SI suffix letters (K, M, Mi, T, ...) into the token.
        while not self.at_end() and (
            (self.peek() >= 65 and self.peek() <= 90)
            or (self.peek() >= 97 and self.peek() <= 122)
        ):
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
            if self.peek_at(1) == 34 and self.peek_at(2) == 34:
                return Token(T_STRING, self.lex_triple(34), line)
            return Token(T_STRING, self.lex_string(), line)
        if c == 35 and (self.peek_at(1) == 34 or self.peek_at(1) == 39):
            # Raw string: #*"..."#* (quote introduces nhash hashes).
            var nh = 0
            while self.peek_at(nh) == 35:
                nh += 1
            var q = self.peek_at(nh)
            if q == 34 or q == 39:
                var content = self.lex_raw(nh, q)
                return Token(T_STRING if q == 34 else T_BYTES, content, line)
        if c == 39:  # single-quoted bytes literal
            if self.peek_at(1) == 39 and self.peek_at(2) == 39:
                return Token(T_BYTES, self.lex_triple(39), line)
            return Token(T_BYTES, self.lex_bytes(), line)
        if _is_digit(c):
            return self.lex_number()
        if _is_ident_start(c):
            if c == 95 and self.peek_at(1) == 124 and self.peek_at(2) == 95:
                _ = self.bump()
                _ = self.bump()
                _ = self.bump()
                return Token(T_IDENT, "_|_", line)
            var start = self.pos
            while not self.at_end() and _is_ident_char(self.peek()):
                _ = self.bump()
            var text = self.slice_string(start, self.pos)
            if text == "b" and self.peek() == 34:  # b"..." bytes literal
                if self.peek_at(1) == 34 and self.peek_at(2) == 34:
                    return Token(T_BYTES, self.lex_triple(34), line)
                return Token(T_BYTES, self.lex_string(), line)
            if text == "b" and self.peek() == 39:  # b'...' bytes literal
                if self.peek_at(1) == 39 and self.peek_at(2) == 39:
                    return Token(T_BYTES, self.lex_triple(39), line)
                return Token(T_BYTES, self.lex_bytes(), line)
            return Token(T_IDENT, text, line)
        _ = self.bump()
        if c == 64:
            return Token(T_AT, "@", line)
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
        if c == 126:
            return Token(T_TILDE, "~", line)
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
        if c == 33:  # !, != or !~
            if self.peek() == 126:
                _ = self.bump()
                return Token(T_NMATCH, "!~", line)
            if self.peek() == 61:
                _ = self.bump()
                return Token(T_NEQ, "!=", line)
            return Token(T_BANG, "!", line)
        if c == 61:  # =, == or =~
            if self.peek() == 126:
                _ = self.bump()
                return Token(T_MATCH, "=~", line)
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
    # Go scanner (cue/scanner): identifier chars are letter/digit/_/$;
    # '-' is always the SUB token, so `xe1-2` is subtraction, not an
    # identifier (cycle/051). '$' continues an identifier (hidden
    # pkg-qualified labels like _outputs$config) but does not start
    # one here: leading '$' remains T_DOLLAR for alias syntax ($p).
    return _is_ident_start(c) or _is_digit(c) or c == 36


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
