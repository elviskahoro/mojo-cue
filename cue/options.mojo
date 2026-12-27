# Evaluation and build options, mirroring cue-py cue/eval.py EvalOption
# dataclasses and cue/build.py BuildOption classes. In Mojo these collapse
# into two structs of booleans/strings consumed by validate_with_options
# and Context.compile_with_options.

from .value import Value, value_errors, is_concrete


struct EvalOptions(Copyable, Movable):
    var concrete: Bool
    var final: Bool
    var hidden: Bool
    var definitions: Bool
    var optionals: Bool
    var all: Bool
    var attributes: Bool
    var docs: Bool
    var disallow_cycles: Bool
    var errors_as_values: Bool

    def __init__(out self):
        self.concrete = False
        self.final = False
        self.hidden = True
        self.definitions = True
        self.optionals = True
        self.all = False
        self.attributes = False
        self.docs = False
        self.disallow_cycles = False
        self.errors_as_values = False


def concrete_opt(c: Bool) -> EvalOptions:
    var o = EvalOptions()
    o.concrete = c
    return o.copy()


def final_opt(c: Bool) -> EvalOptions:
    var o = EvalOptions()
    o.final = c
    return o.copy()


struct BuildOptions(Copyable, Movable):
    var filename: String
    var import_path: String
    var infer_builtins: Bool

    def __init__(out self):
        self.filename = String("")
        self.import_path = String("")
        self.infer_builtins = False


def filename_opt(name: String) -> BuildOptions:
    var o = BuildOptions()
    o.filename = name.copy()
    return o.copy()


def import_path_opt(path: String) -> BuildOptions:
    var o = BuildOptions()
    o.import_path = path.copy()
    return o.copy()


def validate_with_options(v: Value, opts: EvalOptions) raises:
    var errs = value_errors(v.copy(), "")
    if len(errs) > 0:
        raise Error(errs[0])
    if (opts.concrete or opts.final) and not is_concrete(v.copy()):
        raise Error("non-concrete value cannot be finalized")
