#!/bin/bash
# Checks certain.ml with its laws, and compares it with every filling of the gaps in made-up seasons: build/source_certain/test.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; out=${1:-$native/build/source_certain}; mkdir -p "$out"
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; VOXLIB=${VOXLIB:-$native/../.tools/vox/verification/library}; vox="$native/areas/voxc"
lib=(vox_sequence vox_int_sequence vox_iarray); for m in "${lib[@]}"; do cp "$VOXLIB/$m.ml" "$VOXLIB/$m.mli" "$out/"; done
cp "$native"/drought/drought_{spec,laws}.ml "$here"/certain.ml "$here"/certain_test.ml "$out/"; cd "$out"
for m in "${lib[@]}"; do "$vox" -w -228 -O3 -c $m.mli $m.ml; done; for m in drought_spec drought_laws certain; do "$vox" -O3 -c $m.ml; done
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > certain_contract.ml <<'END'
module Certain_says = struct
open Drought_spec
open Certain
let (window_same @ total) (x : {x : season | whole x}) (w : {w : window_number | window_certain x w}) (y : {y : season | fills x y w}) :
    {u : unit | window y w = window x w} =
  Certain.window_same x w y
let (week_same @ total) (x : {x : season | whole x}) (w : {w : week_number | week_certain x w}) (y : {y : season | fills_week x y w}) :
    {u : unit | label y 25 w = label x 25 w} =
  Certain.week_same x w y
let (window_other @ total) (x : {x : season | whole x}) (w : {w : window_number | not (window_certain x w)}) :
    {y : season | fills x y w && not (window y w = window x w)} =
  Certain.window_other x w
let (week_other @ total) (x : {x : season | whole x}) (w : {w : week_number | not (week_certain x w)}) :
    {y : season | fills_week x y w && not (label y 25 w = label x 25 w)} =
  Certain.week_other x w
end
END
"$vox" -w -228 -O3 -c certain_contract.ml
"$vox" -O3 vox_sequence.cmx vox_int_sequence.cmx vox_iarray.cmx drought_spec.cmx drought_laws.cmx certain.cmx certain_test.ml -o test; ./test
