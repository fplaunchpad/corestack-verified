#!/bin/bash
# Checks the proofs in Vox, links the runner and the timer to build/water_use, or to the folder given, and runs the examples.
# lean/check.py checks those in Lean. The first four files are the array library of Vox: warning 228
# names each of its primitives that is trusted.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=$here/..; out=${1:-$native/build/water_use}; mkdir -p "$out"
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
arrays=(vox_sequence vox_int_sequence vox_iarray borrow_iarray); library=(values rounding means fill spelled)
own=($(cat "$here/order.txt")); voxc=$native/areas/voxc
python=$native/../.tools/venv/bin/python; [ -x "$python" ] || python=python3
"$here/text_check.sh" $(printf "$here/%s.ml " "${own[@]}" run speed)
for m in "${arrays[@]}"; do cp "$native/../.tools/vox/verification/library/$m".{ml,mli} "$out"/; done
for m in "${library[@]}"; do cp "$native/library/$m.ml" "$out"/; done
for m in "${own[@]}" run speed; do cp "$here/$m.ml" "$out"/; done
cp "$voxc" "$out"/; cd "$out"
for m in "${arrays[@]}"; do ./voxc -O3 -w -228 -c $m.mli $m.ml; done
for m in "${library[@]}"; do ./voxc -O3 -c $m.ml; done
# Warning 228 is an `external` whose type is trusted. In our own files it is an error.
for m in "${own[@]}" run speed; do ./voxc -O3 -w +228 -warn-error +228 -I +unix -c $m.ml; done
all=("${arrays[@]/%/.cmx}" "${library[@]/%/.cmx}" "${own[@]/%/.cmx}")
./voxc -O3 "${all[@]}" run.cmx -o run
./voxc -O3 -I +unix unix.cmxa "${all[@]}" speed.cmx -o speed
# The worked examples through the binary: they are all that holds run.ml and what is not total in program.ml.
WATER_USE_RUN=$PWD/run PYTHONDONTWRITEBYTECODE=1 "$python" "$here/examples.py"
