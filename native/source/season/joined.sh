#!/bin/bash
# Checks joined.ml on top of native/source/whole as it is, and links its runner to build/source_joined/run.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; out=$native/build/source_joined
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
bash "$here/../whole/build.sh" "$out"; whole=($(cat "$out/names"))
old=(library/values library/rounding $(tr ' ' '\n' < "$native/indices/order.txt" | grep '^\(indices\|gamma\)/')); new=($(cat "$here/order.txt") read joined through)
for m in "${old[@]}"; do cp "$native/$m.ml" "$out/"; done; for m in "${new[@]}"; do cp "$here/$m.ml" "$out/"; done
grep -q Source_kernel.run "$here/../whole/run.ml"; sed 's/Source_kernel\.run/Through.run/' "$here/../whole/run.ml" > "$out/run.ml"
cd "$out"; I="-I vendor -I +unix"; for m in "${old[@]##*/}"; do "$vox" -w -228 -O3 -c $m.ml; done; for m in "${new[@]##*/}"; do "$vox" -O3 -c $m.ml; done
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > joined_contract.ml <<'END'
module Joined_says = struct
open Weather_spec
open Weather_laws
open Joined
let (season_says @ total) (i : input) (l : lists) (x : Season_spec.weather) (r : {r : Source_spec.answer | is_answer i (Answer (l, x, r))}) (k : {k :
  int | 0 <= k && k < count i.sky.seasons}) :
    {u : unit | Source_spec.same_name i.files.name i.sky.name && (match r with Figures { dry = Some d; _ } -> nth_exact (sky_of i) l d.drought 0 k | _
      -> true)} =
  Joined.season_says i l x r k
end
END
"$vox" -w -228 -O3 -c joined_contract.ml
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson); all=(areas "${vendor[@]/#/vendor/}" "${whole[@]}" "${old[@]##*/}" "${new[@]##*/}" bounds geo raster export shape wcs)
echo $I unix.cmxa inflate.o -cclib -lz "${all[@]/%/.cmx}" run.ml -o run > link      # for breaks.py
"$vox" -O3 $(cat link)
