#!/bin/bash
# Builds that should stop. Each in its own copy of work.
O=$(cd "$(dirname "$0")" && pwd); export PYTHONDONTWRITEBYTECODE=1; export VOX=REPOSITORY/.tools/vox/_install/bin/ocamlopt
new() { d=$O/s/$1; rm -rf $d; mkdir -p $d; cp -cR $O/work/native $O/work/.tools $d/; rm -rf $d/native/build/forest_maps_lean; F=$d/native/forest_maps; }
run() { env "$@" ONLY=proof $F/build.sh > $d/log 2>&1; echo "$name: exit $? | $(tail -1 $d/log | cut -c1-200)"; }
name="S1 a file of laws is deleted, its old text is in the build folder"; new S1; rm $F/maps_laws.ml; run A=1
name="S1b the definition of the classes is deleted"; new S1b; rm $F/classes_spec.ml; run A=1
name="S2 a last theorem is inside a comment"; new S2; python3 - $F/distance_laws.ml <<'P'
import sys; p=sys.argv[1]; t=open(p).read(); i=t.index('let (at_edge @ total)'); j=t.index('(* Another pixel that is no forest is not known')
open(p,'w').write(t[:i]+'(* left for later:\n'+t[i:j].rstrip()+' *)\n'+t[j:])
P
grep -v at_edge /dev/null; sed -i '' 's/at_edge b m y r c; let v = distance m y r c in/at_edge0 b m y r c; let v = distance m y r c in/' $F/maps_output.ml; run A=1
name="S2b the last theorem no_edge is inside a comment"; new S2b; python3 - $F/maps_laws.ml <<'P'
import sys; p=sys.argv[1]; t=open(p).read(); i=t.index('let (no_gain @ total)')
open(p,'w').write(t[:i]+'(* left for later:\n'+t[i:].rstrip()+' *)\n')
P
run A=1
name="S3 a last theorem says only true"; new S3; python3 - $F/maps_laws.ml <<'P'
import sys; p=sys.argv[1]; t=open(p).read(); a='{u : unit | gain (change (counts b m y r c) (counts b m z r c)) <> 1}'; assert a in t
open(p,'w').write(t.replace(a,'{u : unit | gain (change (counts b m y r c) (counts b m z r c)) <> 1 || y <= z}'))
P
run A=1
name="S4 OCAMLLIB is another library, with a false promise that maps_laws uses"; new S4; cp -cR REPOSITORY/.tools/vox/_install/lib/ocaml $d/lib; chmod -R u+w $d/lib
(cd $d/lib && printf 'let it () = ()\n' > handy.ml && printf 'external it : unit -> {u : unit | false} @@ total = "%%identity"\n' > handy.mli && printf 'external it : unit -> {u : unit | false} @@ total = "%%identity"\n' > handy.ml && $VOX -extension refinement_types -w -228 -c handy.mli handy.ml) > $d/lib.log 2>&1
python3 - $F/maps_laws.ml <<'P'
import sys; p=sys.argv[1]; t=open(p).read(); a='<> 1} = ghost_ (\n'; assert a in t
t=t.replace('{u : unit | gain (change (counts b m y r c) (counts b m z r c)) <> 1} = ghost_ (\n','{u : unit | 1 = 2} = ghost_ (\n  Handy.it ();'); assert 'Handy' in t; open(p,'w').write(t)
P
run OCAMLLIB=$d/lib
name="S4b the same without OCAMLLIB"; run A=1
name="S5 build.sh lean with ONLY=program"; new S5; env ONLY=program $F/build.sh lean > $d/log 2>&1; echo "$name: exit $? | $(tail -1 $d/log)"
