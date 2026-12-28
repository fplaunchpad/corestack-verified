#!/bin/bash
# Checks the proofs of the entries and links the examples and the runner to build/completions, or to the folder given.
# Only the files that they call are built. The pipelines have files with the same names, so each part is packed into a
# module of its own: Areas, Plant, Forest, Relief. Needs the Vox compiler in .tools/vox and z3.
#   build.sh [folder [part ...]]   parts: base land sown curve plant forest relief link
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=${1:-build/completions}; shift || true
parts=${*:-base land sown curve plant forest relief link}
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; voxc=$native/areas/voxc
[[ " $parts " == *" base "* ]] && rm -rf "$out"; mkdir -p "$out"; out=$(cd "$out" && pwd)
vox=../.tools/vox/verification/library
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_real"
library="library/values library/rounding library/fill library/by_key library/levels library/shares completions/helpers"
water="runoff/arith runoff/day runoff/spec runoff/laws runoff/kernel runoff/table balance/balance_spec join/join_spec join/join_laws join/join_kernel"

# Warning 228 names each step that Vox takes without a proof. It is an error in all files but those of the library of
# Vox. The next line searches the text of the files here for what could go round it: a primitive, an [assume], a way to
# another type, and every attribute but [@def], [@def transparent] and [@@decreases ...], as others can turn a warning off.
if grep -nE 'external|assume|Obj|[Mm]agic|Marshal|unsafe|\[%|\{%|\[@' completions/*.ml* | sed -E 's/\[@def( transparent)?\]//g; s/\[@@decreases //g' | grep -E 'external|assume|Obj|[Mm]agic|Marshal|unsafe|\[%|\{%|\[@'; then echo "not allowed in completions" >&2; exit 1; fi
checked="-w +228 -warn-error +228"

# single FILE ...: checks files in the main folder. packed NAME FILE ...: checks files as parts of the module NAME.
single() { for m in "$@"; do cp $m.ml "$out/"; (cd "$out" && $voxc $checked -O3 -c $(basename $m).ml); done; }
packed() {
  local name=$1 dir; dir=$out/$(echo $1 | tr A-Z a-z)_part; shift; rm -rf "$dir"; mkdir -p "$dir"; local cmx=()
  for m in "$@"; do
    cp $m.ml "$dir/"; [ -f $m.mli ] && { cp $m.mli "$dir/"; (cd "$dir" && $voxc $checked -I .. -O3 -for-pack $name -c $(basename $m).mli); }
    (cd "$dir" && $voxc $checked -I .. -O3 -for-pack $name -c $(basename $m).ml); cmx+=($(basename $m).cmx)
  done
  (cd "$dir" && $voxc -I .. -O3 -pack -o ../$(echo $name | tr A-Z a-z).cmx "${cmx[@]}")
}
for part in $parts; do case $part in
  base) # Warning 228 names each primitive of the Vox library that is trusted.
    for m in $trusted; do cp $vox/$m.ml $vox/$m.mli "$out/"; (cd "$out" && $voxc -O3 -w -228 -c $m.mli $m.ml); done
    single $library; packed Areas areas/zone areas/laws areas/kernel ;;
  land) single completions/two_codes completions/trees completions/single ;;
  sown) single drought/drought_spec drought/drought_kernel completions/sown_percent ;;
  curve) single $water completions/curve_number ;;
  plant) packed Plant suitability/spec suitability/products suitability/near_laws suitability/near \
    completions/distances completions/to_target completions/to_feature ;;
  forest) packed Forest deforestation/{risk_spec,spreading,lines,threshold,classes,tables,stage,risk,laws,meaning,plain,says} completions/density ;;
  relief) packed Relief landforms/{filled,landforms_spec,ring,measure,limits,landforms} completions/position_index ;;
  link) cp completions/{told,job,edges,run}.ml "$out/"; cd "$out"
    all="$(for m in $trusted $library; do echo $(basename $m).cmx; done) areas.cmx two_codes.cmx trees.cmx single.cmx
      drought_spec.cmx drought_kernel.cmx sown_percent.cmx $(for m in $water; do echo $(basename $m).cmx; done) curve_number.cmx plant.cmx forest.cmx relief.cmx"; echo $all > link.txt
    $voxc $checked -O3 -c told.ml
    $voxc $checked -O3 $all job.ml edges.ml -o edges; $voxc $checked -O3 $all job.ml run.ml -o run; ./edges; cd "$native" ;;
esac; done
