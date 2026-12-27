#!/bin/sh
# Usage: build.sh DIR [MODULE FILE.ml...]
# DIR has MODULE.lean, Contracts.lean, VoxContract.lean and the Vox files, in the order
# in which they are compiled. Without the names: Runoff main.ml.
# Checks the proofs, writes the contracts from them, and compiles all to one program.
set -e
cd "$1"; shift
[ $# -gt 0 ] || set -- Runoff main.ml
lean=$1; shift
# _lean has the compiled code of Lean's library.
rm -rf contract.ml contract.mli statements.txt export.txt trial ol _lean *.cm* *.o; mkdir ol
quiet() { "$@" > log.txt 2>&1 < /dev/null || { cat log.txt; exit 1; }; }
quiet lean -o ol/VoxContract.olean VoxContract.lean
quiet lean -o "ol/$lean.olean" "$lean.lean"
export LEAN_PATH=ol
quiet lean -o ol/Contracts.olean Contracts.lean
# Contracts.lean writes contract.ml and prints nothing.
[ ! -s log.txt ] || { echo "error: output from Contracts.lean"; cat log.txt; exit 1; }
# A second process checks the proofs again, from the axioms up.
leanexport Contracts -- $(cat statements.txt) > export.txt
quiet leanchecker --from-export export.txt
vox="-extension refinement_types -extension small_numbers -warn-error +228 -O3"
quiet "$OCAMLOPT" $vox "$lean.lean" contract.mli contract.ml "$@" -o trial
fail() { rm -f trial; echo "error: $1"; exit 1; }
# The compiler reads the Lean file again. It has to be the module that was checked.
cmp "ol/$lean.olean" "_lean/$lean.olean" || fail "$lean.lean gave another module the second time"
# Only the libraries, the Lean code and the contracts may have parts that Vox does not check.
trusted="Contract|$lean|Lean_(types|value|program)|(Init|Std)__[A-Za-z0-9_]+"
for f in "$@"; do
  quiet "$OCAMLOPT" $vox -I +lean_runtime -I _lean -vox-audit -c "$f"
  grep -q "^Vox audit of $f " log.txt || fail "no audit of $f"
  if grep '^  ' log.txt | grep -vE "^  ([A-Za-z0-9_]+ \(library\): |($trusted)([.: ]|\$))"; then
    fail "unchecked parts in Vox code"
  fi
done
./trial < /dev/null
