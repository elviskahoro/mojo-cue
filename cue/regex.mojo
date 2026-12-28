"""Vendored from mojo-kson (src/regex.mojo), same author/repo family.

A small backtracking regex engine (ECMAScript-ish subset) for JSON Schema
`pattern` / `patternProperties`: literals, `.`, classes, `\\d\\w\\s\\b`, anchors,
groups (non-capturing semantics), alternation, `* + ? {n,m}` and lazy forms.
Not supported: backreferences, lookaround.
Capture groups incl. named (?P<n>...) / (?<n>...) supported via
search_caps / group_names; unmatched groups report -1 slots."""


comptime _CHAR = 0
comptime _ANY = 1
comptime _CLASS = 2
comptime _SPLIT = 3  # try pc+a first, then pc+b
comptime _JMP = 4
comptime _BOL = 5
comptime _EOL = 6
comptime _MATCH = 7
comptime _WORDB = 8
comptime _NWORDB = 9
comptime _SAVE = 10

# AST node kinds
comptime _N_CHAR = 0
comptime _N_ANY = 1
comptime _N_CLASS = 2
comptime _N_BOL = 3
comptime _N_EOL = 4
comptime _N_CAT = 5
comptime _N_ALT = 6
comptime _N_REP = 7
comptime _N_WORDB = 8
comptime _N_NWORDB = 9
comptime _N_EMPTY = 10
comptime _N_GROUP = 11


struct Regex(Movable):
    var op: List[Int]
    var a: List[Int]
    var b: List[Int]
    var cls_ranges: List[List[Int]]
    var cls_negate: List[Bool]
    var pattern: String
    var error: String  # non-empty when the pattern failed to compile
    var ngroups: Int
    var group_names: List[String]  # index 0 = whole match (""), then per group

    def __init__(out self, pattern: String):
        self.pattern = pattern
        self.op = List[Int]()
        self.a = List[Int]()
        self.b = List[Int]()
        self.cls_ranges = List[List[Int]]()
        self.cls_negate = List[Bool]()
        self.error = String()
        self.ngroups = 0
        self.group_names = List[String]()
        var p = _RParser(pattern)
        var root = p.parse_alt()
        if p.error.byte_length() == 0 and p.i < len(p.s):
            p.error = "Unmatched ')'"
        if p.error.byte_length() > 0:
            self.error = p.error.copy()
            return
        self.cls_ranges = p.cls_ranges.copy()
        self.cls_negate = p.cls_negate.copy()
        self.ngroups = p.ngroups
        self.group_names = p.group_names.copy()
        _ = self._emit(_SAVE, 0, 0)
        self._compile(p, root)
        _ = self._emit(_SAVE, 1, 0)
        _ = self._emit(_MATCH, 0, 0)

    def _emit(mut self, op: Int, a: Int, b: Int) -> Int:
        self.op.append(op)
        self.a.append(a)
        self.b.append(b)
        return len(self.op) - 1

    def _compile(mut self, p: _RParser, n: Int):
        var k = p.kind[n]
        if k == _N_CHAR:
            _ = self._emit(_CHAR, p.x[n], 0)
        elif k == _N_ANY:
            _ = self._emit(_ANY, 0, 0)
        elif k == _N_CLASS:
            _ = self._emit(_CLASS, p.x[n], 0)
        elif k == _N_BOL:
            _ = self._emit(_BOL, 0, 0)
        elif k == _N_EOL:
            _ = self._emit(_EOL, 0, 0)
        elif k == _N_WORDB:
            _ = self._emit(_WORDB, 0, 0)
        elif k == _N_NWORDB:
            _ = self._emit(_NWORDB, 0, 0)
        elif k == _N_EMPTY:
            pass
        elif k == _N_GROUP:
            _ = self._emit(_SAVE, 2 * p.x[n], 0)
            for c in p.kids[n]:
                self._compile(p, c)
            _ = self._emit(_SAVE, 2 * p.x[n] + 1, 0)
        elif k == _N_CAT:
            for c in p.kids[n]:
                self._compile(p, c)
        elif k == _N_ALT:
            var kids = p.kids[n].copy()
            var jumps = List[Int]()
            for i in range(len(kids)):
                if i < len(kids) - 1:
                    var sp = self._emit(_SPLIT, 1, 0)
                    self._compile(p, kids[i])
                    jumps.append(self._emit(_JMP, 0, 0))
                    self.b[sp] = len(self.op) - sp
                else:
                    self._compile(p, kids[i])
            for j in jumps:
                self.a[j] = len(self.op) - j
        else:  # repeat
            var child = p.kids[n][0]
            var lo = p.x[n]
            var hi = p.y[n]
            var greedy = p.z[n] == 1
            for _ in range(lo):
                self._compile(p, child)
            if hi < 0:
                var sp = self._emit(_SPLIT, 0, 0)
                self._compile(p, child)
                var j = self._emit(_JMP, sp - len(self.op), 0)
                _ = j
                self._set_split(sp, 1, len(self.op) - sp, greedy)
            else:
                var splits = List[Int]()
                for _ in range(hi - lo):
                    splits.append(self._emit(_SPLIT, 0, 0))
                    self._compile(p, child)
                for s in splits:
                    self._set_split(s, 1, len(self.op) - s, greedy)

    def _set_split(mut self, sp: Int, body: Int, exit: Int, greedy: Bool):
        if greedy:
            self.a[sp] = body
            self.b[sp] = exit
        else:
            self.a[sp] = exit
            self.b[sp] = body

    def _class_has(self, ci: Int, cp: Int) -> Bool:
        var found = False
        var r = self.cls_ranges[ci].copy()
        var i = 0
        while i + 1 < len(r):
            if cp >= r[i] and cp <= r[i + 1]:
                found = True
                break
            i += 2
        return found != self.cls_negate[ci]

    def _match_at(self, s: Span[Byte, _], start: Int) -> Bool:
        # explicit backtracking stack of (pc, pos)
        var stack = List[Int]()
        stack.append(0)
        stack.append(start)
        var steps = 0
        while len(stack) > 0:
            var pos = stack.pop()
            var pc = stack.pop()
            while True:
                steps += 1
                if steps > 2000000:
                    return False
                var o = self.op[pc]
                if o == _MATCH:
                    return True
                elif o == _SAVE:
                    pc += 1
                elif o == _CHAR:
                    if pos < len(s) and Int(s[pos]) == self.a[pc]:
                        pos += 1
                        pc += 1
                    else:
                        break
                elif o == _ANY or o == _CLASS:
                    if pos >= len(s):
                        break
                    var cp = Int(s[pos])
                    var w = 1
                    if cp >= 0xF0 and pos + 3 < len(s):
                        cp = (
                            ((cp & 7) << 18)
                            | ((Int(s[pos + 1]) & 63) << 12)
                            | ((Int(s[pos + 2]) & 63) << 6)
                            | (Int(s[pos + 3]) & 63)
                        )
                        w = 4
                    elif cp >= 0xE0 and pos + 2 < len(s):
                        cp = (
                            ((cp & 15) << 12)
                            | ((Int(s[pos + 1]) & 63) << 6)
                            | (Int(s[pos + 2]) & 63)
                        )
                        w = 3
                    elif cp >= 0xC0 and pos + 1 < len(s):
                        cp = ((cp & 31) << 6) | (Int(s[pos + 1]) & 63)
                        w = 2
                    if o == _ANY:
                        if cp == 10 or cp == 13:
                            break
                    elif not self._class_has(self.a[pc], cp):
                        break
                    pos += w
                    pc += 1
                elif o == _SPLIT:
                    stack.append(pc + self.b[pc])
                    stack.append(pos)
                    pc += self.a[pc]
                elif o == _JMP:
                    pc += self.a[pc]
                elif o == _BOL:
                    if pos == 0:
                        pc += 1
                    else:
                        break
                elif o == _EOL:
                    if pos == len(s):
                        pc += 1
                    else:
                        break
                else:
                    var before = pos > 0 and _is_word(Int(s[pos - 1]))
                    var after = pos < len(s) and _is_word(Int(s[pos]))
                    if (before != after) == (o == _WORDB):
                        pc += 1
                    else:
                        break
        return False

    def _match_caps_at(self, s: Span[Byte, _], start: Int, ncaps: Int) -> List[Int]:
        # Stack entries: [pc, pos, cap0, cap1, ...]; fork copies caps.
        var stack = List[List[Int]]()
        var init = List[Int]()
        init.append(0)
        init.append(start)
        for _ in range(ncaps):
            init.append(-1)
        stack.append(init.copy())
        var steps = 0
        while len(stack) > 0:
            var st = stack.pop()
            var pc = st[0]
            var pos = st[1]
            var caps = List[Int]()
            for q in range(2, len(st)):
                caps.append(st[q])
            while True:
                steps += 1
                if steps > 2000000:
                    return List[Int]()
                var o = self.op[pc]
                if o == _MATCH:
                    return caps.copy()
                elif o == _SAVE:
                    caps[self.a[pc]] = pos
                    pc += 1
                elif o == _CHAR:
                    if pos < len(s) and Int(s[pos]) == self.a[pc]:
                        pos += 1
                        pc += 1
                    else:
                        break
                elif o == _ANY or o == _CLASS:
                    if pos >= len(s):
                        break
                    var cp = Int(s[pos])
                    var w = 1
                    if cp >= 0xF0 and pos + 3 < len(s):
                        cp = (
                            ((cp & 7) << 18)
                            | ((Int(s[pos + 1]) & 63) << 12)
                            | ((Int(s[pos + 2]) & 63) << 6)
                            | (Int(s[pos + 3]) & 63)
                        )
                        w = 4
                    elif cp >= 0xE0 and pos + 2 < len(s):
                        cp = (
                            ((cp & 15) << 12)
                            | ((Int(s[pos + 1]) & 63) << 6)
                            | (Int(s[pos + 2]) & 63)
                        )
                        w = 3
                    elif cp >= 0xC0 and pos + 1 < len(s):
                        cp = ((cp & 31) << 6) | (Int(s[pos + 1]) & 63)
                        w = 2
                    if o == _ANY:
                        if cp == 10 or cp == 13:
                            break
                    elif not self._class_has(self.a[pc], cp):
                        break
                    pos += w
                    pc += 1
                elif o == _SPLIT:
                    var fork = List[Int]()
                    fork.append(pc + self.b[pc])
                    fork.append(pos)
                    for q in range(len(caps)):
                        fork.append(caps[q])
                    stack.append(fork.copy())
                    pc += self.a[pc]
                elif o == _JMP:
                    pc += self.a[pc]
                elif o == _BOL:
                    if pos == 0:
                        pc += 1
                    else:
                        break
                elif o == _EOL:
                    if pos == len(s):
                        pc += 1
                    else:
                        break
                else:
                    var before = pos > 0 and _is_word(Int(s[pos - 1]))
                    var after = pos < len(s) and _is_word(Int(s[pos]))
                    if (before != after) == (o == _WORDB):
                        pc += 1
                    else:
                        break
        return List[Int]()

    def search_caps(self, text: String) -> List[Int]:
        """Capture slots [start0,end0,start1,end1,...] of first match.

        Empty list when no match; -1 for groups that did not participate.
        """
        var s = text.as_bytes()
        var ncaps = 2 * (self.ngroups + 1)
        for start in range(len(s) + 1):
            if start < len(s) and (s[start] & 0xC0) == 0x80:
                continue
            var caps = self._match_caps_at(s, start, ncaps)
            if len(caps) > 0:
                return caps.copy()
        return List[Int]()

    def search(self, text: String) -> Bool:
        """True if the pattern matches anywhere in `text`."""
        var s = text.as_bytes()
        for start in range(len(s) + 1):
            if start < len(s) and (s[start] & 0xC0) == 0x80:
                continue
            if self._match_at(s, start):
                return True
        return False


def _is_word(c: Int) -> Bool:
    return (
        (c >= 48 and c <= 57)
        or (c >= 65 and c <= 90)
        or (c >= 97 and c <= 122)
        or c == 95
    )


def _posix_ranges(name: String) -> List[Int]:
    var out = List[Int]()
    if name == "alnum":
        out = [48, 57, 65, 90, 97, 122]
    elif name == "alpha":
        out = [65, 90, 97, 122]
    elif name == "digit":
        out = [48, 57]
    elif name == "lower":
        out = [97, 122]
    elif name == "upper":
        out = [65, 90]
    elif name == "space":
        out = [9, 13, 32, 32]
    elif name == "word":
        out = [48, 57, 65, 90, 95, 95, 97, 122]
    elif name == "xdigit":
        out = [48, 57, 65, 70, 97, 102]
    elif name == "punct":
        out = [33, 47, 58, 64, 91, 96, 123, 126]
    elif name == "cntrl":
        out = [0, 31, 127, 127]
    elif name == "graph":
        out = [33, 126]
    elif name == "print":
        out = [32, 126]
    elif name == "blank":
        out = [9, 9, 32, 32]
    return out.copy()


def _bytes_to_string(bs: List[UInt8], a: Int, b: Int) -> String:
    var out = String()
    for i in range(a, b):
        out += chr(Int(bs[i]))
    return out.copy()


struct _RParser:
    var s: List[UInt8]
    var i: Int
    var error: String
    var kind: List[Int]
    var x: List[Int]
    var y: List[Int]
    var z: List[Int]
    var kids: List[List[Int]]
    var cls_ranges: List[List[Int]]
    var cls_negate: List[Bool]
    var ngroups: Int
    var group_names: List[String]

    def __init__(out self, pattern: String):
        self.s = List[UInt8](pattern.as_bytes())
        self.i = 0
        self.ngroups = 0
        self.group_names = List[String]()
        self.group_names.append(String())
        self.error = String()
        self.kind = List[Int]()
        self.x = List[Int]()
        self.y = List[Int]()
        self.z = List[Int]()
        self.kids = List[List[Int]]()
        self.cls_ranges = List[List[Int]]()
        self.cls_negate = List[Bool]()

    def node(mut self, kind: Int, x: Int = 0, y: Int = 0, z: Int = 0) -> Int:
        self.kind.append(kind)
        self.x.append(x)
        self.y.append(y)
        self.z.append(z)
        self.kids.append(List[Int]())
        return len(self.kind) - 1

    def peek(self) -> Int:
        return Int(self.s[self.i]) if self.i < len(self.s) else -1

    def parse_alt(mut self) -> Int:
        var alts = List[Int]()
        alts.append(self.parse_cat())
        while self.peek() == 124:
            self.i += 1
            alts.append(self.parse_cat())
        if len(alts) == 1:
            return alts[0]
        var n = self.node(_N_ALT)
        self.kids[n] = alts^
        return n

    def parse_cat(mut self) -> Int:
        var items = List[Int]()
        while self.i < len(self.s) and self.peek() != 124 and self.peek() != 41:
            if self.error.byte_length() > 0:
                break
            var a = self.parse_atom()
            if a < 0:
                break
            items.append(self.parse_quant(a))
        if len(items) == 0:
            return self.node(_N_EMPTY)
        if len(items) == 1:
            return items[0]
        var n = self.node(_N_CAT)
        self.kids[n] = items^
        return n

    def parse_int(mut self) -> Int:
        var v = -1
        while self.peek() >= 48 and self.peek() <= 57:
            v = (0 if v < 0 else v) * 10 + (self.peek() - 48)
            self.i += 1
        return v

    def parse_quant(mut self, atom: Int) -> Int:
        var c = self.peek()
        var lo = 0
        var hi = -1
        if c == 42:
            self.i += 1
        elif c == 43:
            lo = 1
            self.i += 1
        elif c == 63:
            hi = 1
            self.i += 1
        elif c == 123:
            var save = self.i
            self.i += 1
            var a = self.parse_int()
            if a < 0:
                self.i = save
                return atom
            lo = a
            hi = a
            if self.peek() == 44:
                self.i += 1
                var b = self.parse_int()
                hi = b
            if self.peek() != 125:
                self.i = save
                return atom
            self.i += 1
            if hi >= 0 and hi < lo:
                self.error = "numbers out of order in {} quantifier"
                return atom
        else:
            return atom
        var greedy = 1
        if self.peek() == 63:
            self.i += 1
            greedy = 0
        var n = self.node(_N_REP, lo, hi, greedy)
        self.kids[n].append(atom)
        return n

    def parse_atom(mut self) -> Int:
        var c = self.peek()
        self.i += 1
        if c == 40:  # (
            var capture = True
            var gname = String()
            if self.peek() == 63:
                var n1 = self.s[self.i + 1] if self.i + 1 < len(self.s) else 0
                if n1 == 58:  # (?: non-capturing
                    self.i += 2
                    capture = False
                elif n1 == 80 and self.i + 2 < len(self.s) and self.s[self.i + 2] == 60:
                    # (?P<name>...)
                    self.i += 3
                    var st = self.i
                    while self.i < len(self.s) and self.s[self.i] != 62:
                        self.i += 1
                    if self.i >= len(self.s):
                        self.error = "Unterminated group name"
                        return -1
                    gname = _bytes_to_string(self.s, st, self.i)
                    self.i += 1
                elif n1 == 60:  # (?<name>...)
                    self.i += 2
                    var st2 = self.i
                    while self.i < len(self.s) and self.s[self.i] != 62:
                        self.i += 1
                    if self.i >= len(self.s):
                        self.error = "Unterminated group name"
                        return -1
                    gname = _bytes_to_string(self.s, st2, self.i)
                    self.i += 1
                else:
                    self.error = "Unsupported group syntax"
                    return -1
            var gidx = 0
            if capture:
                self.ngroups += 1
                gidx = self.ngroups
                self.group_names.append(gname.copy())
            var n = self.parse_alt()
            if self.peek() != 41:
                self.error = "Unterminated group"
                return -1
            self.i += 1
            if not capture:
                return n
            var gn = self.node(_N_GROUP, gidx)
            self.kids[gn].append(n)
            return gn
        if c == 91:
            return self.parse_class()
        if c == 46:
            return self.node(_N_ANY)
        if c == 94:
            return self.node(_N_BOL)
        if c == 36:
            return self.node(_N_EOL)
        if c == 92:
            return self.parse_escape()
        if c == 42 or c == 43 or c == 63:
            self.error = "Nothing to repeat"
            return -1
        return self.node(_N_CHAR, c)

    def class_of(mut self, ranges: List[Int], negate: Bool) -> Int:
        self.cls_ranges.append(ranges.copy())
        self.cls_negate.append(negate)
        return self.node(_N_CLASS, len(self.cls_ranges) - 1)

    def escape_ranges(self, c: Int) -> List[Int]:
        """Ranges for \\d \\w \\s (lower) or their complements (upper)."""
        var base = List[Int]()
        var lower = c | 32
        if lower == 100:
            base = [48, 57]
        elif lower == 119:
            base = [48, 57, 65, 90, 95, 95, 97, 122]
        else:
            base = [9, 13, 32, 32, 160, 160]
        if c >= 65 and c <= 90:  # complement
            var out = List[Int]()
            var prev = 0
            var k = 0
            while k < len(base):
                if base[k] > prev:
                    out.append(prev)
                    out.append(base[k] - 1)
                prev = base[k + 1] + 1
                k += 2
            out.append(prev)
            out.append(0x10FFFF)
            return out^
        return base^

    def _hex_val(self, c: Int) -> Int:
        if c >= 48 and c <= 57:
            return c - 48
        if c >= 65 and c <= 70:
            return c - 55
        if c >= 97 and c <= 102:
            return c - 87
        return -1

    def _read_hex_cp(mut self, kind_c: Int) -> Int:
        # self.i is just past the x/u/U letter.
        if self.peek() == 123:  # {
            self.i += 1
            var v = 0
            var any = False
            while self.i < len(self.s) and self.peek() != 125:
                var h = self._hex_val(self.peek())
                if h < 0:
                    self.error = "invalid character in \\x{..} escape"
                    return -1
                v = v * 16 + h
                any = True
                self.i += 1
            if self.peek() != 125 or not any:
                self.error = "unterminated \\x{..} escape"
                return -1
            self.i += 1
            return v
        var ndigits = 2 if kind_c == 120 else (4 if kind_c == 117 else 8)
        var v2 = 0
        for _ in range(ndigits):
            var h2 = self._hex_val(self.peek())
            if h2 < 0:
                self.error = "invalid hex escape"
                return -1
            v2 = v2 * 16 + h2
            self.i += 1
        return v2

    def _read_unicode_name(mut self) -> String:
        # self.i is just past the p/P letter.
        if self.peek() == 123:  # {
            self.i += 1
            var start = self.i
            while self.i < len(self.s) and self.peek() != 125:
                self.i += 1
            if self.peek() != 125:
                self.error = "unterminated \\p{..}"
                return String()
            var nm = _bytes_to_string(self.s, start, self.i)
            self.i += 1
            return nm^
        if self.i >= len(self.s):
            self.error = "missing Unicode category after \\p"
            return String()
        var nm2 = _bytes_to_string(self.s, self.i, self.i + 1)
        self.i += 1
        return nm2^

    def _unicode_ranges(mut self, name: String) -> List[Int]:
        if name == "Z":
            var rz = List[Int]()
            rz = [
                32,
                32,
                160,
                160,
                5760,
                5760,
                8192,
                8202,
                8232,
                8233,
                8239,
                8239,
                8287,
                8287,
                12288,
                12288,
            ]
            return rz.copy()
        if name == "Zs":
            var rzs = List[Int]()
            rzs = [
                32,
                32,
                160,
                160,
                5760,
                5760,
                8192,
                8202,
                8239,
                8239,
                8287,
                8287,
                12288,
                12288,
            ]
            return rzs.copy()
        if name == "Zl":
            var rzl = List[Int]()
            rzl = [8232, 8232]
            return rzl.copy()
        if name == "Zp":
            var rzp = List[Int]()
            rzp = [8233, 8233]
            return rzp.copy()
        if name == "Cc":
            var rcc = List[Int]()
            rcc = [0, 31, 127, 159]
            return rcc.copy()
        if name == "Nd" or name == "N":
            var rnd = List[Int]()
            rnd = [
                48,
                57,
                0x660,
                0x669,
                0x6F0,
                0x6F9,
                0x7C0,
                0x7C9,
                0x966,
                0x96F,
                0x9E6,
                0x9EF,
                0xA66,
                0xA6F,
                0xAE6,
                0xAEF,
                0xB66,
                0xB6F,
                0xBE6,
                0xBEF,
                0xC66,
                0xC6F,
                0xCE6,
                0xCEF,
                0xD66,
                0xD6F,
                0xDE6,
                0xDEF,
                0xE50,
                0xE59,
                0xED0,
                0xED9,
                0xF20,
                0xF29,
            ]
            return rnd.copy()
        if name == "Lu":
            var rlu = List[Int]()
            rlu = [
                65,
                90,
                192,
                214,
                216,
                222,
                0x391,
                0x3A1,
                0x3A3,
                0x3AB,
                0x410,
                0x42F,
                0x531,
                0x556,
            ]
            return rlu.copy()
        if name == "Ll":
            var rll = List[Int]()
            rll = [
                97,
                122,
                223,
                246,
                248,
                255,
                0x3B1,
                0x3CB,
                0x430,
                0x44F,
                0x561,
                0x586,
            ]
            return rll.copy()
        if name == "L":
            var rl = List[Int]()
            rl = [
                65,
                90,
                97,
                122,
                170,
                170,
                181,
                181,
                186,
                186,
                192,
                214,
                216,
                255,
                0x391,
                0x3CB,
                0x410,
                0x44F,
                0x531,
                0x586,
            ]
            return rl.copy()
        self.error = "Unsupported Unicode category: " + name.copy()
        return List[Int]()

    def _complement_ranges(self, ranges: List[Int]) -> List[Int]:
        var out = List[Int]()
        var prev = 0
        var k = 0
        while k < len(ranges):
            if ranges[k] > prev:
                out.append(prev)
                out.append(ranges[k] - 1)
            prev = ranges[k + 1] + 1
            k += 2
        if prev <= 0x10FFFF:
            out.append(prev)
            out.append(0x10FFFF)
        return out^

    def parse_escape(mut self) -> Int:
        var c = self.peek()
        if c < 0:
            self.error = "\\\\ at end of pattern"
            return -1
        self.i += 1
        if c == 100 or c == 119 or c == 115 or c == 68 or c == 87 or c == 83:
            return self.class_of(self.escape_ranges(c), False)
        if c == 120 or c == 117 or c == 85:  # \x \u \U
            var cp = self._read_hex_cp(c)
            if cp < 0:
                return -1
            if cp < 128:
                return self.node(_N_CHAR, cp)
            var cpr = List[Int]()
            cpr.append(cp)
            cpr.append(cp)
            return self.class_of(cpr.copy(), False)
        if c == 112 or c == 80:  # \p \P
            var nm = self._read_unicode_name()
            if self.error.byte_length() > 0:
                return -1
            var ur = self._unicode_ranges(nm.copy())
            if self.error.byte_length() > 0:
                return -1
            return self.class_of(ur.copy(), c == 80)
        if c == 98:
            return self.node(_N_WORDB)
        if c == 66:
            return self.node(_N_NWORDB)
        if c == 110:
            return self.node(_N_CHAR, 10)
        if c == 116:
            return self.node(_N_CHAR, 9)
        if c == 114:
            return self.node(_N_CHAR, 13)
        return self.node(_N_CHAR, c)

    def parse_class(mut self) -> Int:
        var negate = False
        if self.peek() == 94:
            negate = True
            self.i += 1
        var ranges = List[Int]()
        var first = True
        while self.i < len(self.s) and (self.peek() != 93 or first):
            first = False
            var lo = self.peek()
            self.i += 1
            if lo == 91 and self.peek() == 58:
                # POSIX class [:name:] inside [...]
                self.i += 1
                var nm_start = self.i
                while self.i + 1 < len(self.s) and not (
                    self.s[self.i] == 58 and self.s[self.i + 1] == 93
                ):
                    self.i += 1
                if self.i + 1 >= len(self.s):
                    self.error = "Unterminated POSIX class"
                    return -1
                var nm = _bytes_to_string(self.s, nm_start, self.i)
                self.i += 2
                var pr = _posix_ranges(nm.copy())
                if len(pr) == 0:
                    self.error = "Unsupported POSIX class: " + nm.copy()
                    return -1
                for r in pr:
                    ranges.append(r)
                continue
            if lo == 92:
                var e = self.peek()
                self.i += 1
                if e == 100 or e == 119 or e == 115 or e == 68 or e == 87 or e == 83:
                    for r in self.escape_ranges(e):
                        ranges.append(r)
                    continue
                if e == 120 or e == 117 or e == 85:
                    var cp2 = self._read_hex_cp(e)
                    if cp2 < 0:
                        return -1
                    lo = cp2
                elif e == 112 or e == 80:
                    var nm3 = self._read_unicode_name()
                    if self.error.byte_length() > 0:
                        return -1
                    var ur3 = self._unicode_ranges(nm3.copy())
                    if self.error.byte_length() > 0:
                        return -1
                    if e == 80:
                        ur3 = self._complement_ranges(ur3.copy())
                    for r3 in ur3:
                        ranges.append(r3)
                    continue
                else:
                    lo = 10 if e == 110 else (
                        9 if e == 116 else (13 if e == 114 else e)
                    )
            var hi = lo
            if (
                self.peek() == 45
                and self.i + 1 < len(self.s)
                and self.s[self.i + 1] != 93
            ):
                self.i += 1
                hi = self.peek()
                self.i += 1
                if hi == 92:
                    var he = self.peek()
                    self.i += 1
                    if he == 120 or he == 117 or he == 85:
                        var hcp = self._read_hex_cp(he)
                        if hcp < 0:
                            return -1
                        hi = hcp
                    else:
                        hi = 10 if he == 110 else (
                            9 if he == 116 else (13 if he == 114 else he)
                        )
            ranges.append(lo)
            ranges.append(hi)
        if self.peek() != 93:
            self.error = "Unterminated character class"
            return -1
        self.i += 1
        return self.class_of(ranges, negate)
