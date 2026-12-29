#!/bin/bash
# Checks the program, its laws and its examples, and links the runner to build/wells/run. The first four
# files are the array library of Vox. The files of the library are copied unchanged. The order is that of
# order.txt. Warning 228 names what is trusted and not proved: it is off for the array library, an error
# for the files that are proved, and it lists the four promises of run.ml. trusted.py searches the text for
# promises, casts and attributes such as one that turns a warning off, and allows only these four. It reads
# all folders, and only what it finds here and in the library ends this build. runner_test.py asks the
# runner for what no proof says of it.
set -e; cd "$(dirname "$0")/.."; out=build/wells; rm -rf $out; mkdir -p $out
found=$(python3 trusted.py || true); [[ $found == *' not allowed' ]] || { echo "trusted.py did not finish: $found"; exit 1; }
if grep -E '^native/(wells|library)/' <<< "$found"; then echo 'not allowed in a file that is proved'; exit 1; fi
trusted=(); files=(); cmx=()
for m in $(cat wells/order.txt); do
  cp $m.ml $out/; cmx+=($(basename $m).cmx)
  case $m in
    ../.tools/*) cp $m.mli $out/; trusted+=($(basename $m).mli $(basename $m).ml) ;;
    *) files+=($(basename $m).ml) ;;
  esac
done
cp wells/run.ml $out/; voxc=$PWD/areas/voxc
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -w @228 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
python3 ../../wells/runner_test.py
