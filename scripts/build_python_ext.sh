#!/usr/bin/env bash
# Build the CPython extension (mojo_cue_python._ext) and bundle its runtime
# libraries, following the mojo-otel packaging pattern.
#
#   pixi run -e python314 build-python-ext [OUT_DIR] [LIB_DIR]
#
# OUT_DIR (default build/python_ext)      receives mojo_cue_python/
#                                         (__init__.py shim + _ext.so)
# LIB_DIR (default OUT_DIR/libs)          receives the shared libraries the
#                                         .so needs from the pixi env; the .so
#                                         gets an $ORIGIN-relative RUNPATH.
# MOJO_CUE_TARGET_CPU   CPU baseline for codegen (default: x86-64-v2 on
#                       x86_64, generic on aarch64 Linux). Set to "host" to
#                       opt back in to host-specific tuning.
# Must run inside the python314 pixi environment (CONDA_PREFIX set).
set -euo pipefail
cd "$(dirname "$0")/.."

out="${1:-build/python_ext}"
libs="${2:-$out/libs}"
: "${CONDA_PREFIX:?run via: pixi run -e python314 build-python-ext}"

mkdir -p build "$out/mojo_cue_python" "$libs"
ln -sfn ../cue build/cue
cpu_args=()
default_cpu=""
case "$(uname -s)-$(uname -m)" in
Linux-x86_64) default_cpu=x86-64-v2 ;;
Linux-aarch64 | Linux-arm64) default_cpu=generic ;;
esac
target_cpu="${MOJO_CUE_TARGET_CPU:-$default_cpu}"
if [ -n "$target_cpu" ] && [ "$target_cpu" != host ]; then
  cpu_args=(--target-cpu "$target_cpu")
fi
mojo build "${cpu_args[@]}" -I build -I . src/mojo_cue_python.mojo --emit shared-lib \
  -o "$out/mojo_cue_python/_ext.so"
cp python/mojo_cue_python/__init__.py "$out/mojo_cue_python/__init__.py"

so="$out/mojo_cue_python/_ext.so"
case "$(uname -s)" in
Linux)
  # Keep only libraries that resolve inside the pixi env (not system libc etc.).
  ldd "$so" | awk '/=>/ {print $3}' | grep -F "$CONDA_PREFIX/" | while read -r lib; do
    cp -L "$lib" "$libs/"
  done || true
  rel="$(python3 -c 'import os,sys;print(os.path.relpath(sys.argv[1],sys.argv[2]))' \
    "$libs" "$out/mojo_cue_python")"
  if [ "$rel" = "." ]; then origin='$ORIGIN'; else origin="\$ORIGIN/$rel"; fi
  patchelf --set-rpath "$origin" "$so"
  ;;
Darwin)
  otool -L "$so" | awk 'NR>1 {print $1}' | grep -F "$CONDA_PREFIX/" | while read -r lib; do
    cp -L "$lib" "$libs/"
    install_name_tool -change "$lib" "@loader_path/../$(basename "$lib")" "$so"
  done || true
  ;;
esac

# Import check in a clean interpreter, with no LD_LIBRARY_PATH.
env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH PYTHONPATH="$out" \
  python -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import mojo_cue_python as m; assert m.vet and m.export; print("import ok")' "$out"
