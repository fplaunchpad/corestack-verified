#!/bin/bash
# Builds the three unchanged programs that plant.py copies. Then: python plant.py [N...]; python runtests.py N...
cd "$(dirname "$0")"; export VOX=/Users/kc/corestack-verified/.tools/vox/_install/bin/ocamlopt; mkdir -p work
bash base/native/whole/build.sh $PWD/b_whole; bash base/native/source/season/build.sh $PWD/b_season; bash base/native/source/whole/build.sh $PWD/b_source
