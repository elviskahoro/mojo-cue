#!/usr/bin/env python3
"""Depot perf attribution: disable one finish-pass re-eval site in
cue/eval.mojo (variant name as argv[1]), to be built and timed by the
calling CI job. Variants are timing probes only; do not commit the
patched tree."""
import sys

VARIANT = sys.argv[1] if len(sys.argv) > 1 else "base"
PATH = "cue/eval.mojo"
src = open(PATH).read()

PATCHES = {
    "norefident": (
        "def _refresh_ident_conjunct_fields(mut st: Value, fields: List[Field], ref env: Env) raises:\n    if st.kind != K_STRUCT:",
        "def _refresh_ident_conjunct_fields(mut st: Value, fields: List[Field], ref env: Env) raises:\n    if True:\n        return\n    if st.kind != K_STRUCT:",
    ),
    "nodup": (
        "def _refresh_duplicate_field_defs(mut st: Value, fields: List[Field], ref env: Env) raises:\n    if st.kind != K_STRUCT:",
        "def _refresh_duplicate_field_defs(mut st: Value, fields: List[Field], ref env: Env) raises:\n    if True:\n        return\n    if st.kind != K_STRUCT:",
    ),
    "nopateval": (
        "def _apply_patterns_eval(\n    mut st: Value, ref env: Env, skip_nested: Bool = False, include_plain: Bool = False\n) raises:\n    for pi in range(len(st.pat_labels)):",
        "def _apply_patterns_eval(\n    mut st: Value, ref env: Env, skip_nested: Bool = False, include_plain: Bool = False\n) raises:\n    if True:\n        return\n    for pi in range(len(st.pat_labels)):",
    ),
    "nomutual": (
        "def _apply_mutual_cycle_errors(\n    mut st: Value, fields: List[Field], env_in: Env, lets: Dict[String, Value]\n) raises:",
        "def _apply_mutual_cycle_errors(\n    mut st: Value, fields: List[Field], env_in: Env, lets: Dict[String, Value]\n) raises:\n    if True:\n        return",
    ),
    "norefembtree": (
        "def _refresh_embed_defs_tree(mut st: Value, fields: List[Field], ref env: Env) raises:\n    _refresh_embed_defs_on_instance(st, fields, env.copy())",
        "def _refresh_embed_defs_tree(mut st: Value, fields: List[Field], ref env: Env) raises:\n    if True:\n        return\n    _refresh_embed_defs_on_instance(st, fields, env.copy())",
    ),
    "noreeval": (
        "def _reeval_src_with_prev(\n    src_e: Expr, hit_ref: Value, env: Env, hint: Value, ident: String\n) raises -> Value:",
        "def _reeval_src_with_prev(\n    src_e: Expr, hit_ref: Value, env: Env, hint: Value, ident: String\n) raises -> Value:\n    return hit_ref.copy()",
    ),
}

if VARIANT == "base":
    print("variant=base (no patch)")
elif VARIANT in PATCHES:
    old, new = PATCHES[VARIANT]
    assert src.count(old) == 1, f"patch anchor not found for {VARIANT}: {src.count(old)}"
    open(PATH, "w").write(src.replace(old, new))
    print(f"variant={VARIANT} patched")
else:
    raise SystemExit(f"unknown variant {VARIANT}")
