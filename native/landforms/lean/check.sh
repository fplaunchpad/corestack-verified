#!/bin/bash
# Checks Landforms.lean. It needs the trigonometry and the logarithm of Mathlib, which .tools/mathlib-local does not have built.
# The first run copies that folder to build/landforms/lean and builds them there, with two threads, in about 15 minutes. Nothing
# is downloaded.
set -e; here=$(cd "$(dirname "$0")" && pwd); root=$here/../../..; to=$root/native/build/landforms/lean
export LEAN_NUM_THREADS=2; lake=${LAKE:-$HOME/.elan/bin/lake}
if [ ! -d "$to/local" ]; then
  mkdir -p "$to"; cp -cR "$root/.tools/mathlib-local" "$to/local"
  python3 -c "import sys; p = sys.argv[1]; s = open(p).read(); open(p, 'w').write(s[:s.index('[[lean_lib]]\nname = \"Envspec\"')])" "$to/local/lakefile.toml"
fi
python3 "$here/same.py"        # the numbers in Vox are those of the theorems
cd "$to/local"; "$lake" build Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.SpecialFunctions.Log.Base > "$to/build.log" 2>&1
"$lake" env lean "$here/Landforms.lean"
