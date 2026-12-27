#!/bin/bash
# Puts the onset in front of native/source/season, whose files are used unchanged, and links build/onset/joined/joined. Needs build.sh.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=$here/..; out=$native/build/onset/joined
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
bash "$native/source/season/build.sh" "$out"
cd "$out"; cp "$native/landforms/filled.ml" "$here"/{onset_spec,onset_laws,onset_kernel,handover,joined}.ml .
for m in filled onset_spec onset_laws onset_kernel handover; do "$native/areas/voxc" -O3 -c $m.ml; done
old=($(ls -tr *.cmx | grep -vx -e areas.cmx -e run.cmx -e edges.cmx -e read.cmx -e joined.cmx)); "$native/areas/voxc" -O3 areas.cmx "${old[@]}" read.cmx joined.ml -o joined
