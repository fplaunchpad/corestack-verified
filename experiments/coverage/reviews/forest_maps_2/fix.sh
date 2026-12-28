#!/bin/bash
# A tested fix of build.sh and of the list of last theorems, on the copies S1, S2b, S3 and S4 and on an unchanged one.
O=$(cd "$(dirname "$0")" && pwd); export VOX=REPOSITORY/.tools/vox/_install/bin/ocamlopt
rm -rf $O/s/S0; mkdir -p $O/s/S0; cp -cR $O/work/native $O/work/.tools $O/s/S0/; rm -rf $O/s/S0/native/build/forest_maps_lean
for k in S0 S1 S1b S2b S3 S4; do d=$O/s/$k; F=$d/native/forest_maps
cat > $F/last.ml <<'P'
(* The last statements word for word, so that one that is gone, stands in a comment or says less is seen. Here one of them, as a sample. *)
open Maps_spec
open Maps_laws
let (no_gain @ total) (b : Bytes_spec.bytes) (m : {m : made | made_from b m && Bytes_laws.Says.first b 7 = 0Z}) (y : {y : int | 1 <= y && y <= 3}) (z : {z : int | y <= z && z <= 3}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | gain (change (counts b m y r c) (counts b m z r c)) <> 1} = Maps_laws.no_gain b m y z r c
P
python3 - $F/build.sh <<'P'
import sys; p=sys.argv[1]; t=open(p).read()
def r(a,b):
    global t; assert a in t or b in t, a; t=t.replace(a,b) if b not in t else t
r('unset OCAMLPARAM VOX_VERIFY_CACHE\n','unset OCAMLPARAM VOX_VERIFY_CACHE OCAMLLIB CAMLLIB\n')
r('\\( -name "*.cm*" -o','\\( -name "*.ml" -o -name "*.mli" -o -name "*.cm*" -o')
r(' slope_page"\n# The last',' slope_page last"\n# The last')
open(p,'w').write(t)
P
env OCAMLLIB=$d/lib ONLY=proof $F/build.sh > $d/log2 2>&1; echo "$k with the fix: exit $? | $(tail -1 $d/log2 | cut -c1-160)"; done
