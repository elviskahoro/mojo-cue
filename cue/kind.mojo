# Kind constants, mirroring cue-py cue/kind.py (which mirrors Go cue.Kind).
# Values alias the internal K_* codes in value.mojo, plus KIND_NUMBER.

from .value import K_BOTTOM, K_NULL, K_BOOL, K_INT, K_FLOAT, K_STRING
from .value import K_BYTES, K_LIST, K_STRUCT, K_TOP

comptime KIND_BOTTOM: Int = K_BOTTOM
comptime KIND_NULL: Int = K_NULL
comptime KIND_BOOL: Int = K_BOOL
comptime KIND_INT: Int = K_INT
comptime KIND_FLOAT: Int = K_FLOAT
comptime KIND_STRING: Int = K_STRING
comptime KIND_BYTES: Int = K_BYTES
comptime KIND_LIST: Int = K_LIST
comptime KIND_STRUCT: Int = K_STRUCT
comptime KIND_NUMBER: Int = 20
comptime KIND_TOP: Int = K_TOP


def kind_code_name(code: Int) -> String:
    if code == KIND_BOTTOM:
        return "BOTTOM"
    if code == KIND_NULL:
        return "NULL"
    if code == KIND_BOOL:
        return "BOOL"
    if code == KIND_INT:
        return "INT"
    if code == KIND_FLOAT:
        return "FLOAT"
    if code == KIND_STRING:
        return "STRING"
    if code == KIND_BYTES:
        return "BYTES"
    if code == KIND_LIST:
        return "LIST"
    if code == KIND_STRUCT:
        return "STRUCT"
    if code == KIND_NUMBER:
        return "NUMBER"
    if code == KIND_TOP:
        return "TOP"
    return "BOTTOM"
