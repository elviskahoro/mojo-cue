# Context, mirroring cue-py cue/context.py. compile() accepts a whole file
# (declarations) or a single bare expression ("42", "int", "<100"), matching
# cue-py/Go Context.Compile semantics.

from .ast import F_EMBED
from .eval import eval_expr, Env, import_env_pkg
from .parser import parse_source
from .value import Value, v_top, v_bottom, v_int, v_bool, v_float
from .value import v_string, v_bytes
from .options import BuildOptions


def compile_source(
    src: String, modules: Dict[String, String] = Dict[String, String]()
) raises -> Value:
    var ast = parse_source(src)
    var env = import_env_pkg(ast.copy(), modules.copy(), 0)
    var non_import = List[Int]()
    for i in range(len(ast.fields)):
        if ast.fields[i].kind != 5:  # F_IMPORT
            non_import.append(i)
    if len(non_import) == 1 and ast.fields[non_import[0]].kind == F_EMBED:
        return eval_expr(ast.fields[non_import[0]].value.copy(), env.copy())
    return eval_expr(ast.copy(), env.copy())


struct Context(Copyable, Movable):
    var _dummy: Int
    var modules: Dict[String, String]

    def __init__(out self):
        self._dummy = 0
        self.modules = Dict[String, String]()

    def add_module(mut self, path: String, source: String):
        self.modules[path] = source.copy()

    def compile(self, src: String) raises -> Value:
        return compile_source(src, self.modules.copy())

    def compile_with_options(self, src: String, opts: BuildOptions) raises -> Value:
        _ = opts
        return compile_source(src, self.modules.copy())

    def top(self) -> Value:
        return v_top()

    def bottom(self) -> Value:
        return v_bottom("bottom")

    def to_value_int(self, x: Int) -> Value:
        return v_int(x)

    def to_value_bool(self, x: Bool) -> Value:
        return v_bool(x)

    def to_value_float(self, x: Float64) -> Value:
        return v_float(x)

    def to_value_string(self, x: String) -> Value:
        return v_string(x)

    def to_value_bytes(self, x: String) -> Value:
        return v_bytes(x)
