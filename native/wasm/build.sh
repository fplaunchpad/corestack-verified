#!/bin/bash
# Compiles the proved stages to WebAssembly: build.sh OUTDIR, one file a stage
# WORK is the folder for the steps between, build/wasm if it is not given.
# Vox checks the proofs and gives its low-level code, cmm2c.py turns that into C,
# clang and lld turn the C into WebAssembly. Lean's toolchain has a clang with
# this target and Rust's has the linker; CLANG and LLD choose others.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); native=$here/..; out=$1
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
CLANG=${CLANG:-$(ls -d ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/clang)}
LLD=${LLD:-$(ls ~/.rustup/toolchains/*/lib/rustlib/*/bin/rust-lld | tail -1)}
work=${WORK:-$native/build/wasm}; rm -rf "$work"; mkdir -p "$work"
stage() { # stage NAME EXPORTS -- FILES, in the folder NAME or given as FOLDER/FILE
  local folder=$1; shift; local exports=()
  while [[ $1 != -- ]]; do exports+=("$1"); shift; done; shift
  mkdir -p "$work/$folder"; cp "$native/areas/voxc" "$work/$folder/"
  ( cd "$work/$folder"
    local cmm=() path f
    for path in "$@"; do
      [[ $path == */* ]] || path=$folder/$path
      f=${path##*/}; cp "$native/$path" .
      if [[ $f == *.mli ]]; then ./voxc -c "$f"; continue; fi
      ./voxc -O3 -dno-locations -dcmm -c "$f" 2> "${f%.ml}.cmm" || { cat "${f%.ml}.cmm" >&2; exit 1; }
      cmm+=("${f%.ml}.cmm")
    done
    python3 "$here/cmm2c.py" stage.c "${exports[@]}" -- "${cmm[@]}" )
  "$CLANG" --target=wasm32-unknown-unknown -ffreestanding -nostdlib -fwrapv -O2 -Wall -Wno-unused \
    -Wno-parentheses-equality -c "$work/$folder/stage.c" -o "$work/$folder/stage.o"
  # The stack comes first in the memory, so that a stack that grows too far is a trap
  # and does not write over the data.
  "$LLD" -flavor wasm --no-entry --stack-first -z stack-size=1048576 "$work/$folder/stage.o" -o "$out/$folder.wasm"
}
mkdir -p "$out"
source "$here/stages.sh"
ls -l "$out"/*.wasm
