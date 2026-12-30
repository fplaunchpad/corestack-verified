#!/bin/bash
# prefix.sh: tries to get another text through the names with a prefix. Works on its own clone of COPY. Each try: change, ONLY=proof build, first line that says why.
O=$(cd "$(dirname "$0")"; pwd); W=$O/pre; export VOX=/Users/kc/corestack-verified/.tools/vox/_install/bin/ocamlopt PYTHONDONTWRITEBYTECODE=1 ONLY=proof TMPDIR=/tmp
fresh() { [ -L $W/.tools ] && rm $W/.tools; rm -rf $W; mkdir -p $W/reference; cp -RP $O/copy/native $W/native; cp -RP $O/copy/reference/shape_chains $W/reference/; ln -s /Users/kc/corestack-verified/.tools $W/.tools; cd $W/native; }
try() { while [ $(sysctl -n vm.loadavg | cut -d' ' -f2 | cut -d. -f1) -ge 11 ]; do sleep 15; done; local s=$SECONDS; perl -e 'alarm 300; exec @ARGV' ./shape_chains/build.sh > $O/pre.log 2>&1; local rc=$?; echo "$1 -> exit $rc, $((SECONDS-s)) s: $(grep -v -E '^/|^[0-9]+ (words|values)' $O/pre.log | tail -2 | cut -c1-220 | tr '\n' ' ')"; }
fresh; echo "(* *)" >> places/site_spec.ml; try "a comment more in places/site_spec.ml"
fresh; rm places/shapes_plain.ml; try "places/shapes_plain.ml is gone"
fresh; mv places/shape_spec.ml x; cp shapes/shape_spec.ml places/shape_spec.ml; try "shape_spec of shapes in the place of that of places"
fresh; mv shapes/shape_spec.ml $W/s; ln -s $W/s shapes/shape_spec.ml; try "a link with the same text"
fresh; mv shapes/shape_spec.ml x; mv x shapes/Shape_spec.ml; try "a file with a capital"
fresh; echo 'module Shape_spec = In_shapes__Shape_spec' > shape_chains/in_places.ml; try "in_places.ml in the folder"
fresh; echo 'module Shape_spec = In_shapes__Shape_spec' > shape_chains/in_places__Shape_spec.ml; try "in_places__Shape_spec.ml in the folder"
fresh; sed -i '' 's/In_places:places\/shape_spec/In_places:shapes\/shape_spec/' shape_chains/order.txt; try "another folder in order.txt alone"
fresh; sed -i '' 's/In_places:places\/shape_spec/In_places:shapes\/shape_spec/' shape_chains/order.txt; sed -i '' '47s/In_places:places\/shape_spec/In_places:shapes\/shape_spec/' shape_chains/build.sh; try "the same in order.txt and build.sh"
fresh; sed -i '' '/In_places:places\/shape_laws/d' shape_chains/order.txt; sed -i '' '47s/In_places:places\/shape_laws //' shape_chains/build.sh; try "one file fewer in both lists"
fresh; sed -i '' 's/In_shapes:shapes\/cell_spec/shapes\/cell_spec/' shape_chains/order.txt; sed -i '' '47s/In_shapes:shapes\/cell_spec/shapes\/cell_spec/' shape_chains/build.sh; try "two cell_spec without a prefix, both lists"
fresh; echo 'let bad = 1' > places/in_places.ml; echo 'let x = 1' > places/in_places__Site_spec.ml; try "strange files in places/, not listed"
fresh; mkdir -p build/shape_chains; cp $O/build_good/* build/shape_chains/ 2>/dev/null; echo 'let bad = 1' > build/shape_chains/in_places__Extra.ml; try "a full folder of an older build"
fresh; mkdir -p build; ln -s $O/build_good build/shape_chains; try "the build folder is a link"
fresh; sed -i '' '/ places\/shape_laws.ml$/d' shape_chains/build.sh; perl -0pi -e 's/\Z/\n(* another *)\n/' places/shape_laws.ml; try "a checksum line taken out of build.sh and the file changed"
rm $W/.tools; rm -rf $W
