#!/bin/bash
set -e; cd "$(dirname "$0")/.."; native=$PWD; b=native/build/r87; rm -rf build/r87/wide; cp -r build/r87/base build/r87/wide; cd build/r87/wide; export VOX=$native/../.tools/vox/_install/bin/ocamlopt; V="$native/areas/voxc -O3 -w +228-222-226"
sed -i 's/^\(let\[@def\] margin (u : unit) : t = 100_000_000_000_000_000_000\)Z$/\1_000_000_000_000_000_000_000_000_000_000_000_000_000Z/' cosine_spec.ml; o=$(cat $native/image_chains_2/slopes/order.txt | sed 's/.*\///' | sed '/^text_laws$/,$d'); s=; for m in $o; do [ $m != cosine_spec ] || s=1; [ -z "$s" ] || $V -c $m.ml; done
$V $(for m in $o; do echo $m.cmx; done) run.ml -o prog; for s in 1 2; do python3 -I -B $native/rev87/wide.py $PWD/prog 10000 $s; done
