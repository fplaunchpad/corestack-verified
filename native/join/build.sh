#!/bin/bash
# Checks the stages and their joins, and links the runner to build/join/run.
set -e; cd "$(dirname "$0")/.."; out=${1:-build/join}; rm -rf $out; mkdir -p $out
files=(); for m in $(cat join/order.txt); do cp $m.ml $out/; files+=($(basename $m).ml); done
cp join/run.ml areas/voxc $out/; cd $out
VOX=${VOX:-$OLDPWD/../.tools/vox/_install/bin/ocamlopt} ./voxc -O3 -I +unix unix.cmxa "${files[@]}" run.ml -o run
