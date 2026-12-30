#!/bin/bash
# base.sh OUT : compiles the program slopes with contract, words, letters, premises, and links it
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=${1:-$native/build/r87/base}; mkdir -p $out; voxc=$native/areas/voxc; vox=$native/../.tools/vox; export VOX=${VOX:-$vox/_install/bin/ocamlopt}
strict="-O3 -w +228-222-226 -warn-error +228"
python3 - $native $out <<'P'
import sys,re
t=open(sys.argv[1]+'/image_chains_2/build.sh').read()
for n in ('contract','words','letters','premises'):
    a=t.index("cat > $out/slopes/%s.ml <<'END'\n"%n); a=t.index('\n',a)+1; open(sys.argv[2]+'/'+n+'.ml','w').write(t[a:t.index('\nEND\n',a)+1])
P
cd $out
for m in $(cat $native/image_chains_2/slopes/order.txt); do b=${m##*/}; s=$(date +%s)
 case $m in vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli .; $voxc -O3 -w -228 -c $b.mli $b.ml;;
  zones/*) cp $native/$m.ml .; $voxc -O3 -w -222-228 -c $b.ml;;
  */*) cp $native/$m.ml .; $voxc $strict -c $b.ml;;
  *) cp $native/image_chains_2/slopes/$m.ml .; $voxc $strict -c $b.ml;; esac; echo "$b $(($(date +%s)-s))s"; done
for b in contract words letters premises; do s=$(date +%s); $voxc $strict -c $b.ml; echo "$b $(($(date +%s)-s))s"; done
cp $native/image_chains_2/slopes/run.ml .; cmx=$(for m in $(cat $native/image_chains_2/slopes/order.txt); do [ $m = watershed_texts/text_laws ] && break; echo ${m##*/}.cmx; done)
$voxc $strict $cmx run.ml -o prog
