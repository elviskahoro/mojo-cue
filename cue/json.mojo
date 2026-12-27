# Minimal JSON parser producing cue Values (for encoding/json.Unmarshal).
# Strings are copied by byte ranges aligned at ASCII delimiters.

from .value import Value, v_null, v_bool, v_int, v_float, v_string, v_list, v_struct
from .value import struct_set


struct _JsonParser:
    var src: String
    var pos: Int

    def __init__(out self, src: String):
        self.src = src.copy()
        self.pos = 0

    def _peek(self) -> Int:
        if self.pos >= self.src.byte_length():
            return -1
        return Int(self.src.as_bytes()[self.pos])

    def _skip_ws(mut self):
        while self.pos < self.src.byte_length():
            var c = Int(self.src.as_bytes()[self.pos])
            if c == 32 or c == 9 or c == 10 or c == 13:
                self.pos += 1
            else:
                break

    def _expect(mut self, ch: Int) raises:
        self._skip_ws()
        if self._peek() != ch:
            raise Error("invalid JSON at offset " + String(self.pos))
        self.pos += 1

    def parse_value(mut self) raises -> Value:
        self._skip_ws()
        var c = self._peek()
        if c == 123:
            return self.parse_object()
        if c == 91:
            return self.parse_array()
        if c == 34:
            return v_string(self.parse_string())
        if c == 116:  # true
            self._literal("true")
            return v_bool(True)
        if c == 102:  # false
            self._literal("false")
            return v_bool(False)
        if c == 110:  # null
            self._literal("null")
            return v_null()
        return self.parse_number()

    def _literal(mut self, lit: String) raises:
        for i in range(lit.byte_length()):
            if self._peek() != Int(lit.as_bytes()[i]):
                raise Error("invalid JSON literal")
            self.pos += 1

    def parse_object(mut self) raises -> Value:
        self._expect(123)
        var out = v_struct()
        self._skip_ws()
        if self._peek() == 125:
            self.pos += 1
            return out.copy()
        while True:
            self._skip_ws()
            var key = self.parse_string()
            self._expect(58)
            var val = self.parse_value()
            struct_set(out, key.copy(), val.copy())
            self._skip_ws()
            var c = self._peek()
            if c == 44:
                self.pos += 1
                continue
            if c == 125:
                self.pos += 1
                break
            raise Error("invalid JSON object at offset " + String(self.pos))
        return out.copy()

    def parse_array(mut self) raises -> Value:
        self._expect(91)
        var items = List[Value]()
        self._skip_ws()
        if self._peek() == 93:
            self.pos += 1
            return v_list(items.copy())
        while True:
            items.append(self.parse_value())
            self._skip_ws()
            var c = self._peek()
            if c == 44:
                self.pos += 1
                continue
            if c == 93:
                self.pos += 1
                break
            raise Error("invalid JSON array at offset " + String(self.pos))
        return v_list(items.copy())

    def parse_string(mut self) raises -> String:
        self._expect(34)
        var out = String("")
        while self.pos < self.src.byte_length():
            var c = Int(self.src.as_bytes()[self.pos])
            if c == 34:
                self.pos += 1
                return out.copy()
            if c == 92:
                self.pos += 1
                var e = self._peek()
                self.pos += 1
                if e == 110:
                    out += chr(10)
                elif e == 116:
                    out += chr(9)
                elif e == 114:
                    out += chr(13)
                elif e == 98:
                    out += chr(8)
                elif e == 102:
                    out += chr(12)
                elif e == 47:
                    out += chr(47)
                elif e == 92:
                    out += chr(92)
                elif e == 34:
                    out += chr(34)
                elif e == 117:  # \uXXXX (BMP only)
                    var cp = 0
                    for _ in range(4):
                        var h = Int(self.src.as_bytes()[self.pos])
                        self.pos += 1
                        var d = 0
                        if 48 <= h <= 57:
                            d = h - 48
                        elif 97 <= h <= 102:
                            d = h - 87
                        elif 65 <= h <= 70:
                            d = h - 55
                        cp = cp * 16 + d
                    out += chr(cp)
                else:
                    raise Error("invalid JSON escape")
                continue
            # copy one codepoint
            var clen = 1
            if c >= 194 and c < 224:
                clen = 2
            elif c >= 224 and c < 240:
                clen = 3
            elif c >= 240:
                clen = 4
            out += String(self.src[byte = self.pos : self.pos + clen])
            self.pos += clen
        raise Error("unterminated JSON string")

    def parse_number(mut self) raises -> Value:
        var start = self.pos
        var is_float = False
        if self._peek() == 45:
            self.pos += 1
        while self.pos < self.src.byte_length():
            var c = Int(self.src.as_bytes()[self.pos])
            if 48 <= c <= 57:
                self.pos += 1
            elif c == 46:
                is_float = True
                self.pos += 1
            elif c == 101 or c == 69:
                is_float = True
                self.pos += 1
                if self._peek() == 43 or self._peek() == 45:
                    self.pos += 1
            else:
                break
        var text = String(self.src[byte = start : self.pos])
        if text.byte_length() == 0:
            raise Error("invalid JSON value at offset " + String(start))
        if is_float:
            return v_float(_parse_json_float(text.copy()))
        var iv = 0
        var neg = False
        var i0 = 0
        if String(text[byte=0:1]) == "-":
            neg = True
            i0 = 1
        for i in range(i0, text.byte_length()):
            iv = iv * 10 + (Int(text.as_bytes()[i]) - 48)
        return v_int(-iv if neg else iv)


def _parse_json_float(text: String) raises -> Float64:
    # Reuse digit accumulation.
    var v = 0.0
    var frac_digits = 0
    var seen_dot = False
    var exp = 0
    var neg = False
    var i = 0
    if String(text[byte=0:1]) == "-":
        neg = True
        i = 1
    while i < text.byte_length():
        var c = Int(text.as_bytes()[i])
        if c == 46:
            seen_dot = True
        elif c == 101 or c == 69:
            i += 1
            var eneg = False
            if i < text.byte_length() and Int(text.as_bytes()[i]) == 45:
                eneg = True
                i += 1
            elif i < text.byte_length() and Int(text.as_bytes()[i]) == 43:
                i += 1
            var e = 0
            while i < text.byte_length():
                e = e * 10 + (Int(text.as_bytes()[i]) - 48)
                i += 1
            exp = -e if eneg else e
            break
        else:
            v = v * 10.0 + Float64(c - 48)
            if seen_dot:
                frac_digits += 1
        i += 1
    var scale = 1.0
    for _ in range(frac_digits):
        scale *= 10.0
    v /= scale
    if exp > 0:
        for _ in range(exp):
            v *= 10.0
    elif exp < 0:
        for _ in range(-exp):
            v /= 10.0
    return -v if neg else v


def parse_json(src: String) raises -> Value:
    var p = _JsonParser(src.copy())
    var v = p.parse_value()
    p._skip_ws()
    if p.pos != src.byte_length():
        raise Error("trailing data after JSON value")
    return v.copy()
