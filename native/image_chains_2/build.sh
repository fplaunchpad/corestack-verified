#!/bin/bash -p
# Checks everything, links the runners to native/build/image_chains_2/image_chains_2_month and _slopes, and tests them. The order.txt of a program has its files in their order: vox/ is
# the array library of Vox, a name with another folder in front is that file of native/, and the others are in the folder of the program. The theorems on
# the cosine are checked by slopes/lean/check.py, a step of its own.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no word. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings. Called as "bash build.sh" it has read both when it comes
# here. In posix mode [unset] is that of bash all the same, and it takes away the functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command export [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep; unset CDPATH
path=/opt/homebrew/bin:/usr/bin:/bin; [ "$PATH" = $path ] && same=1 || same=; export PATH=$path
[ $# = 0 ] || { echo "build.sh takes no word"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ -z "$same" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH=$path VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0" "$@"
fi
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/image_chains_2; vox=$native/../.tools/vox; programs="month slopes"
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
# A path with a blank at its end could name another file than the one whose checksum is taken.
for file in "$VOX" "$PYTHON" "$native" "$(command -v z3)"; do case "$file" in *[!A-Za-z0-9_./+@-]*) echo "a path with other signs than letters, digits and _ . / + @ -: '$file'"; exit 1 ;; esac; done
while IFS= read -r line; do known=${line%% *}; file=${line#* }
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
# The standard library and the runtime that the compiler reads and links: one sum for the names and bytes of the compiled files.
where=$("$VOX" -where || true); sum=$(LC_ALL=C; cd "$where" 2>/dev/null && shasum -a 256 *.cmi *.cmx *.cmxa *.a *.o | shasum -a 256 | cut -d ' ' -f 1 || true); echo "$where $sum"
[ "$sum" = c38632be59af847452c7c7cedf23eb3e6e29a91e0ffbed0e797a81aa543699bd ] || other="$other $where $sum"
# The compiler takes settings from this file beside its library, a preprocessor among them. trusted.py looks for it below the .tools of this folder only.
[ ! -e "$where/ocaml_compiler_internal_params" ] && [ ! -L "$where/ocaml_compiler_internal_params" ] || { echo "a file with settings of the compiler: $where/ocaml_compiler_internal_params"; exit 1; }
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() {
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files() { case $1 in
  month) echo "vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec stored_forest/asked_spec stored_forest/stored_spec stored_forest/sheet_spec stored_forest/range_spec stored_forest/root_spec stored_forest/forest_spec chain_spec scene_spec means_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain watershed_texts/place_laws images/common_plain images/window_plain images/common_laws images/window_laws stored_forest/plain_range stored_forest/plain_forest plain_scene plain_month rule_plain stored_forest/reading_laws stored_forest/named_laws stored_forest/range_laws stored_forest/weather_laws stored_forest/feature_laws stored_forest/lead_laws stored_forest/side_laws stored_forest/walk_laws stored_forest/forest_laws format_laws corner_laws scene_laws means_laws rule_laws seat_laws chain_laws expect_laws order_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws stored_forest/plain_stored stored_forest/word_laws stored_forest/stored_laws stored_forest/count_laws" ;;
  slopes) echo "vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec images/figure_spec images/class_spec images/value_spec image_labels/row_spec image_labels/vote_spec image_labels/step_spec image_labels/tree_spec image_labels/image_spec cosine_spec slope_spec question_spec watershed_texts/text_spec watershed_texts/plain watershed_texts/place_laws index watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/text_laws images/common_plain images/window_plain images/class_plain images/common_laws images/window_laws images/class_laws image_labels/row_plain image_labels/vote_plain image_labels/step_plain image_labels/tree_plain image_labels/image_plain plain_slope rule_plain image_labels/row_laws image_labels/vote_laws image_labels/step_laws image_labels/tree_laws image_labels/image_laws slope_laws rule_laws cell_laws watershed_texts/whole_laws watershed_texts/same_laws" ;;
  esac; }
for p in $programs; do [ "$(tr '\n' ' ' < image_chains_2/$p/order.txt)" = "$(files $p) " ] || { echo "$p/order.txt has other files than build.sh"; exit 1; }; done
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run
# here, and is held in the same way. The questions of the windows, the features and the texts of trees come from
# the model.py of two other folders. made_up.py is the second program, by another author. What Lean proves speaks of the text of cosine_spec.ml: slopes/lean/check.py translates
# it, and its statements have the checksum of the text that was read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
07fa7f781d28ac96e4f5dde2a6242b3b3c386833f2d8ea039d0d01c6458af2ed image_chains/model.py
d410e3b77bcd8f62f8c992ba899a15ea9860521ee8c836cb0bf7bd1e5675d695 stored_forest/model.py
f0728af26bc0e068a05ae816ff701204099d47807f3f9b7b8a86af21c041f54f image_chains_2/marks.py
5b27852d9fcc080b198b246455795d1ce1bf31567d62b879da18f7515c661760 image_chains_2/model.py
cb2c358e3f4fd22f7119abaa726b6f6f720c8414d8a80d020a050882803604e8 image_chains_2/examples.py
d938eea31ea0b98effd4247b0ab0682539af2a71f806e67248a9c3edd93d4b7c image_chains_2/effects.py
f5a7d6d145d157af4f38d6f1c85f6c14bff0d62c7f8bc93ab3121a1cbadc9f3c image_chains_2/runner_test.py
b81122c1194b86d2f32b1a4cd1556d8f75ead4ffb6af7c451b4509fdc651dc6f image_chains_2/long_lines.py
11c626c6dfa54e1539142ceca32f764a3dc57a7e1252ff8aa4bd299dee409f8a image_chains_2/breaks.py
a73c6e396f91b38dca2a87320a389e3b7f39468f7a458b76a7990fc66f97bb3a image_chains_2/against_reference.py
412b6c72c682b77f778f9c9313cb823ebc5be79208285cd9efdfac0fb3dc2934 ../reference/image_chains_2/made_up.py
f636f6e563a3a550234c37cff278da92e9c3144005507b0531c2fada6c1060dd image_chains_2/month/mistakes.py
8c269bbbff8773fedf70649a4b1b92c1d6052e8ffcec00c98c289fa351cfcf64 image_chains_2/slopes/model.py
74c718c86d609d391da9d3561d7d9b8d3fc926616079228a64659c17876c1687 image_chains_2/slopes/examples.py
9778b016cee1f6cb019d4cc084a10979214cbec00193bf2e35a6b519cbc51fe2 image_chains_2/slopes/effects.py
ee67a194d1cc3ab5889807f77df1585885e31afb51a0bc8d536bb2d4266fd4c0 image_chains_2/slopes/mistakes.py
ef52ac85cb485a54300c5cd19ff820593795d92b4b72903f240355765b4afe4c image_chains_2/slopes/cosine_spec.ml
31314087b927ab755d4616d3cbf0926640b60ee58bf1ebee957924cfc3c8acf1 image_chains_2/slopes/lean/Asked.lean
94b45fb53f0cf807930e0547d418d711c829b80c6d726a2dc64d9ea0c1614dd3 image_chains_2/slopes/lean/Cosine.lean
7c3f8c3609cef8c36fba1fcaa10e57769954cd67d05bb1ee2590e024ad34ecf3 image_chains_2/slopes/lean/Results.lean
c707afb7a19026431b51868f0a0d6550967cf46f996d9922bdf0b55bbe8331a4 image_chains_2/slopes/lean/check.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in these folders or in a shared file named in an order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/image_chains_2/'; for p in $programs; do files $p; done | tr ' ' '\n' | grep / | grep -v '^vox/' | sort -u | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: a file that is not in this list could stand for another one, as a compiled file does for the source of a test.
strange() { local s; s=$(ls -A image_chains_2/$1 | grep -v -x -F -e "$2" || true); [ -z "$s" ] || { echo "a file that build.sh does not know: $1 $s"; exit 1; }; }
strange . "$(for m in $programs build.sh README.md __pycache__; do echo $m; done; for m in against_reference breaks effects examples long_lines marks model runner_test; do echo $m.py; done)"
for p in $programs; do strange $p "$(for m in $(files $p) run; do case $m in (*/*) ;; (*) echo $m.ml ;; esac; done; echo order.txt; echo mistakes.py; [ $p = month ] || { echo README.md; for m in model examples effects; do echo $m.py; done; echo lean; echo __pycache__; })"; done
strange slopes/lean "$(for m in Asked.lean Cosine.lean Results.lean check.py __pycache__; do echo $m; done)"
for f in image_chains_2 areas trusted.py $(for p in $programs; do echo image_chains_2/$p image_chains_2/$p/order.txt; for m in $(files $p) run; do case $m in (vox/*) ;; (*/*) echo ${m%/*} $m.ml ;; (*) echo image_chains_2/$p/$m.ml ;; esac; done; done | tr ' ' '\n' | sort -u) image_chains_2/{marks,model,examples,effects,runner_test,long_lines,against_reference,breaks}.py image_chains_2/{month,slopes}/mistakes.py image_chains_2/slopes/{model,examples,effects}.py image_chains_2/slopes/lean image_chains_2/slopes/lean/{Asked.lean,Cosine.lean,Results.lean,check.py} ../reference/image_chains_2/made_up.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of these folders each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the short
# name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
library=$("$VOX" -where)
for p in $programs; do
  twice=$(files $p | tr ' ' '\n' | sed 's#.*/##' | sort | uniq -d); [ -z "$twice" ] || { echo "two files of $p have one name: $twice"; exit 1; }
  for m in $(files $p) run contract words letters premises; do
    b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
  for m in $(files $p) run; do case $m in */*) continue ;; esac; f=image_chains_2/$p/$m.ml
    if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
    if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
    if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
done
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. The files of other folders are used as they are
# there. These are the checksums of the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file has changed: $file $sum"; exit 1; }; done <<END
a966c49817f82aeae23810fb1ecff436cff5ca1aa893ca6560c3f2e811d6e4b9 zones/real_spec.ml
29bfe082709f293a0bf68a594a0436fc806f3699bd708444103c2be6e08efbc8 zones/walk_spec.ml
779628b06e36ce5b7384d639de84020a57902c7dea745957d22fd17e4456aa93 zones/maps_spec.ml
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f476100bd23818af1f997dbdc71b82d8f32e9d4999cb4b2f15b0974006ec07bc images/window_spec.ml
c013beea0327dbf15d33a6add557a57f619f292428f211b82f88017b5ee0a24e stored_forest/asked_spec.ml
80fc402c45343f1fab6b42e7cc30e4326f8b14d219d27037ff9edba59b0bc0df stored_forest/stored_spec.ml
c96a60b240d3f9a03665da3cfff76f3509107cdb2631fa5a67488b606d002036 stored_forest/sheet_spec.ml
81be15a34787c0de7a45103e3411c4798ee59cd7dbe22673012ff26a7c91e9d6 stored_forest/range_spec.ml
a4649a81267dbc6c5bb27d262230f690e9e076fe858788b17cc2aff4e2b12720 stored_forest/root_spec.ml
8e166008145ca50a7e4bfcd945e5df31df0c28cc4684d65c69e5116e89c0e6b6 stored_forest/forest_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
862d9b8dc7af800484441f0337f4e042ca999c701ea348c11d0b411b6dc87f31 images/common_plain.ml
2096b581f55cde31cbc61440ff355deb86d7aa7f62abad3da17ed5546a02e1e0 images/window_plain.ml
94ea5018aad26b8cf58bc1a610eb3ee8daa4163f5f14872a81828cb7047a9f06 images/common_laws.ml
e5ad7418e0f2392504dc771d8a9245236f55c5d7b98418d574ff2664a080cc51 images/window_laws.ml
f0071c81400e78d347792378082bfd6a98cf703e2effb7ce52e97e865cd9d411 stored_forest/plain_range.ml
231abaf8815370ffecdd4285153f20036bde3f83c0d13ccc01500d18e7171015 stored_forest/plain_forest.ml
654a6953207e6046d6044b6d6949a148c29646a9a24048ee541e2e06b096b61e stored_forest/reading_laws.ml
70e664ab6b257c6b44642ee11e39c5786af2996947af73c556fea23a8e2f2835 stored_forest/named_laws.ml
339534960d898516bcbf5edd6dbe216a72efd3733b158327962440d7b9b83a66 stored_forest/range_laws.ml
c9e77476e9e7e65ea99cf32123ecef048d49bdedde1e586babfb3b3f0c23ddb6 stored_forest/weather_laws.ml
722c6e5236db9ce7bbe071f8b646a75b7e52aa7b5edaeef1d551ced84c672b5f stored_forest/feature_laws.ml
8738cbb3b1a84dcb3b31d9693ffc23ceecf6afec681fd62d70d673e696f189c0 stored_forest/lead_laws.ml
2bf94bb85938f8bfc498f34db15878377cb73cacb74ce896dbe6533a6dc5c4d0 stored_forest/side_laws.ml
dccceed2a5d4f95b2ca8274d5924ecdcca89410e3f23d81f9d137c3e19191ba0 stored_forest/walk_laws.ml
4aef0ffb5de906962d618a7712d462db6ca6185d4060f4468fe9196d39ad1318 stored_forest/forest_laws.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
971c3ac997ab9c5d86229d3ee7c46ff27d5a93e1cea0e289779f48a98d5edb60 stored_forest/plain_stored.ml
16f72d2e3f29daddbb17ad44f197c14f4e9c56e2f8ca65c8562b611b81c4cca9 stored_forest/word_laws.ml
69dcd1f40c3063aff80f1fffe06b45df1e0bc6c0c66812d5181f1ff65653ed80 stored_forest/stored_laws.ml
0a4d4a7d7e6f4fe69a02fbac0c0e40f3c076d33a4d9a53bfd452ec9ddeee4a1f stored_forest/count_laws.ml
a6434e92c9a82651651dc2c3c59665fc9c7e13fedfa01a868ebcc198df2c3457 images/figure_spec.ml
3e69feced45eb99b542c5bb08fb20489d8bda2d1dd00111d8898ada52270afd8 images/class_spec.ml
6d759319c9a042fb0f1f6983e35e83ae7d277824836404c4ca61372674b338b5 images/value_spec.ml
9bf99c30fe7e273e8a6d72ed9d7da4eb4e987fc52bb2e23f8ea65bd7931dd650 image_labels/row_spec.ml
20d2d0c6e9d5d416f0f2e44704f5b5160f41ec5e379a658a57c122aab71c0438 image_labels/vote_spec.ml
5614ae6c45f0a8d2c388d8cd3f40bc1349cdc8dc0211f06c75c31edf58fa9835 image_labels/step_spec.ml
47a82212b11d0f1c3841178e9f044ce7af106a102caaf73b105f9ea966dd8cbf image_labels/tree_spec.ml
9128b86be15b44e38730a084fa2aa0cabc064dd1589370ed462328555fd6451b image_labels/image_spec.ml
d58aea1e2ba9a305971b5500b35d9ec24dc516cf99c41423b9ec0f54bd5810c3 images/class_plain.ml
95c9e497dc6b217e4c1733e49df9a1bf16e76c72d988c05d9deac718a0975b52 images/class_laws.ml
14e420f74b10312037daa71155180e68484715dcde40251972fd7fe370206cf4 image_labels/row_plain.ml
99da5e7950af6f0b21762c1ef7c0adeb3e97eb7ae83f4e77b5aa65afe4e08e1b image_labels/vote_plain.ml
c969416aa06eb12903a16ece04f90c275fdddb39df3e93cecc061b241d473091 image_labels/step_plain.ml
e8e32a8cee9a5c536eace70ff7269eb714835074243498945ff0cc6262c6387d image_labels/tree_plain.ml
eb59dda6a93353a23217a4a03f1f959ead07a3bada8d14b73107f2806524e42d image_labels/image_plain.ml
d151d61285cc6f1a74f307b69059b2c5c555e65b5dbc385a38b62acdbcee99be image_labels/row_laws.ml
5fa57e4acd9195339bf39f226f1bb8828692e5a7901e609d879010c50f4e2488 image_labels/vote_laws.ml
8166afcf5e3676d9d68ddd2562942e97daf3bee4d85ad38b717f2b4dbe4f803e image_labels/step_laws.ml
bb4da52c995346b2ce02bcf5d27bd7ff04176516a7139a60214491b6a55e81ec image_labels/tree_laws.ml
7c47617957376b38b29b161061377a00d580eeb57b8e3e60e480b70e2e2129a3 image_labels/image_laws.ml
7c8ce6e6e01a62664238d64dceaf7c66f1bc4bdc04495c169d325d66054644a6 image_chains_2/month/run.ml
4a39e271b672622e6ee6aea61b867e3c7526750ce2d11f298e432ea8ce1ad1d2 image_chains_2/slopes/run.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files.
for p in $programs; do
  arrays=$(for m in $(files $p); do case $m in (vox/*) cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml ;; esac; done | shasum -a 256)
  [ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }; done
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"; for p in $programs; do mkdir "$out/$p"; done
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input in its place, from the
# numbers of the question to its figures; no other lines are; and an input can be cut into lines, and a line into words, in this way only.
cat > $out/month/contract.ml <<'END'
(* The types of the statements below. Each value of them is one of these, and each can be made of any parts: a text is a list of whole numbers of the machine, an
   input is a string of the machine, a word is a number, the mark or neither, and a place is a number. *)
let (text_of @ total) (l : int list) : Text_spec.text = l
let (parts_of_text @ total) (t : Text_spec.text) : int list = t
let (characters_of @ total) (b : char iarray) : Text_spec.characters = b
let (word_of @ total) (v : Bigint.t option option) : {w : Word_spec.word | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd
let (parts_of_word @ total) (w : Word_spec.word) : {v : Bigint.t option option | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match w with Word_spec.Word v -> Some v | Word_spec.Odd -> None
let (place_of @ total) (i : int) : Program.place @ unique = { Program.from = i }
let (sort_is @ total) (s : Text_laws.sort) : bool = match s with Text_laws.Between | Text_laws.Feed | Text_laws.Minus | Text_laws.Digit _ | Text_laws.Other -> true

(* The lines that the program gives, one after the other from a place on until there is none. *)
let rec (given @ total) (s : string) (p : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique) :
    {r : Text_spec.text list | r === Text_spec.answers (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
(* For every input: they are those of the definition, the input can be cut into the lines [l], and one line is given for each of them, which is right by the
   second statement. *)
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) e; Text_spec.output_def b); r
(* No other lines are right, an input can be cut into lines in one way only, and a line into words. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
(* The same without any text: the values of the answer are right for the words of a line, and no others are. *)
let (right_values @ total) (l : Word_spec.word list) : {u : unit | Rule_plain.right l (Question_spec.reply l)} = Rule_laws.reply_is_right l
let (no_other_values @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a}) (b : {b : Bigint.t option list | Rule_plain.right l b}) : {u : unit | a === b} = Rule_laws.one_answer l a b

open Bigint
(* The types of a question. Each value of them is made of any parts. *)
let (scale_of @ total) (a : Bigint.t) (b : Bigint.t) : Asked_spec.scale = { Asked_spec.a; b }
let (four_of @ total) (lower_left : Bigint.t option) (lower_right : Bigint.t option) (upper_left : Bigint.t option) (upper_right : Bigint.t option) : Asked_spec.four = { Asked_spec.lower_left; lower_right; upper_left; upper_right }
let (split_of @ total) (feature : Bigint.t) (limit : Bigint.t) (at_most : Bigint.t) (beyond : Bigint.t) : Asked_spec.split = { Asked_spec.feature; limit; at_most; beyond }
let (leaf_of @ total) (v : Bigint.t) : Asked_spec.node = Asked_spec.Leaf v
let (node_of @ total) (s : Asked_spec.split) : Asked_spec.node = Asked_spec.Split s
let (node_is @ total) (v : Asked_spec.node) : bool = match v with Asked_spec.Leaf _ | Asked_spec.Split _ -> true
let (tree_of @ total) (nodes : Asked_spec.node list) : Asked_spec.tree = { Asked_spec.nodes }
let (listed_of @ total) (v : Asked_spec.tree) : Sheet_spec.given = Sheet_spec.Listed v
let (stored_of @ total) (w : int list) : Sheet_spec.given = Sheet_spec.Stored w
let (given_is @ total) (g : Sheet_spec.given) : bool = match g with Sheet_spec.Listed _ | Sheet_spec.Stored _ -> true
let (scene_of @ total) (at : Bigint.t) (n1 : Bigint.t option) (n2 : Bigint.t option) (n3 : Bigint.t option) (n4 : Bigint.t option) (n5 : Bigint.t option) (n6 : Bigint.t option) (n7 : Bigint.t option) (n8 : Bigint.t option) : Chain_spec.scene =
  { Chain_spec.at; n1; n2; n3; n4; n5; n6; n7; n8 }
let (weather_of @ total) (given_at : Bigint.t) (layers : Asked_spec.four list list) : Chain_spec.weather = { Chain_spec.given_at; layers }
let (chain_of @ total) (way : Bigint.t) (w2 : Bigint.t) (w3 : Bigint.t) (w4 : Bigint.t) (w5 : Bigint.t) (how : Bigint.t) (to_right : Bigint.t) (upward : Bigint.t) (leave : bool) (scale : Asked_spec.scale) (side : Bigint.t) (scenes : Chain_spec.scene list) (weathers : Chain_spec.weather list) (stored : Sheet_spec.given list) : Chain_spec.chain =
  { Chain_spec.way; w2; w3; w4; w5; how; to_right; upward; leave; scale; side; scenes; weathers; stored }
let (part_of @ total) (heavy : Bigint.t) (adds : Bigint.t) (known : Bigint.t) : Plain_forest.part = { Plain_forest.heavy; adds; known }
(* The format: the line of a question is read as this question, when each weather image has side x side layers of 17 quantities and each text has characters, and a
   line in which a question is read is the line of it, and has these. *)
let (written_is_read @ total) (c : {c : Chain_spec.chain | Chain_spec.has_room c}) : {u : unit | Chain_spec.chain_in (Chain_spec.chain_words c) === Some c} = Format_laws.chain_is_read c
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Chain_spec.chain_in l with Some c -> l === Chain_spec.chain_words c && Chain_spec.has_room c | None -> true} = Format_laws.line_is_written l
(* Where each number stands in the line. Scene [i] begins at word 13 + 9 i with its time, and B1 to B7 and T follow. The weather images begin at word 14 + 9 x scenes, and each is
   1 + 68 side side words long: its time, and then number [j] of the corner for quantity [k] at 1 + 68 j + 4 k and the place of the corner, 0 to 3. Behind them stand
   the trees. All are counted from 0. *)
let (scene_place @ total) (c : Chain_spec.chain) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) (s : {s : Chain_spec.scene | Seat_laws.scene_at i c.Chain_spec.scenes === Some s}) :
    {u : unit | let l = Chain_spec.chain_words c in let o = 13Z + 9Z * i in Plain.word_at l o === Word_spec.Word (Some s.Chain_spec.at) && Plain.word_at l (o + 1Z) === Word_spec.Word s.Chain_spec.n1
      && Plain.word_at l (o + 2Z) === Word_spec.Word s.Chain_spec.n2 && Plain.word_at l (o + 3Z) === Word_spec.Word s.Chain_spec.n3 && Plain.word_at l (o + 4Z) === Word_spec.Word s.Chain_spec.n4 && Plain.word_at l (o + 5Z) === Word_spec.Word s.Chain_spec.n5
      && Plain.word_at l (o + 6Z) === Word_spec.Word s.Chain_spec.n6 && Plain.word_at l (o + 7Z) === Word_spec.Word s.Chain_spec.n7 && Plain.word_at l (o + 8Z) === Word_spec.Word s.Chain_spec.n8} = Seat_laws.scene_told c i s
let (weather_place @ total) (c : {c : Chain_spec.chain | Chain_spec.has_room c}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) (w : {w : Chain_spec.weather | Seat_laws.weather_at i c.Chain_spec.weathers === Some w})
    (j : {j : Bigint.t | 0Z <= j && j < c.Chain_spec.side * c.Chain_spec.side}) (k : {k : Bigint.t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let l = Chain_spec.chain_words c in let o = Seat_laws.weathers_from c + Seat_laws.image_long c * i in Plain.word_at l o === Word_spec.Word (Some w.Chain_spec.given_at)
      && Plain.word_at l (o + (1Z + 68Z * j + 4Z * k + Seat_laws.cell_place is_right is_upper)) === Word_spec.Word (Plain_scene.number_said j k is_right is_upper w)} = Seat_laws.weather_told c i w j k is_right is_upper
let (trees_place @ total) (c : {c : Chain_spec.chain | Chain_spec.has_room c}) : {u : unit | Common_plain.words_from (Chain_spec.chain_words c) (Seat_laws.trees_from c) === Chain_spec.put_trees c} = Seat_laws.weathers_part c
(* What is given for a question is right for it, from its own numbers to its figures, and nothing else is. *)
let (right_for_it @ total) (c : {c : Chain_spec.chain | Chain_spec.has_room c}) : {u : unit | Question_spec.reply (Chain_spec.chain_words c) === Question_spec.answer c && Rule_plain.right_for c (Question_spec.answer c)} =
  Format_laws.chain_is_read c; Question_spec.reply_def (Chain_spec.chain_words c); Rule_laws.answer_right c
let (no_other_for_it @ total) (c : {c : Chain_spec.chain | Chain_spec.has_room c}) (a : {a : Bigint.t option list | Rule_plain.right_for c a}) : {u : unit | a === Question_spec.answer c} = Rule_laws.answer_right c; Rule_laws.answer_one c a (Question_spec.answer c)
(* The days of the windows are the answer of native/images to its own question, right by the second statement there, and no other answer to it is. *)
let (its_windows @ total) (c : Chain_spec.chain) (a : {a : Bigint.t option list | Window_plain.windows_right (Rule_plain.asked_windows c) a}) : {u : unit | a === Rule_plain.windows_told c && Rule_plain.windows_told c === Window_spec.windows_reply (Question_spec.window_line c)} =
  Rule_laws.windows_are c; Rule_plain.windows_told_def c; Window_laws.windows_one (Rule_plain.asked_windows c) a (Rule_plain.windows_told c)
(* With one number in each corner the value of a scene is that of a pixel in native/stored_forest: its program gives for the scene, asked alone with these trees, the
   nearest whole number to value x a / (trees x b), and a reason where the scene has no value. *)
let (scene_alone @ total) (c : {c : Chain_spec.chain | Scene_laws.is_well c && c.Chain_spec.side === 1Z}) (trees : Asked_spec.tree list) (s : Chain_spec.scene) :
    {u : unit | match Forest_spec.figures (Chain_laws.alone c trees s) with
      | [ n; Some why; zone ] -> zone === Some 1Z && (match Scene_spec.value_of c trees s with
          | Some v -> why = 0Z && n === Some (Cell_spec.nearest (v * c.Chain_spec.scale.Asked_spec.a) (Asked_spec.many trees * c.Chain_spec.scale.Asked_spec.b)) | None -> (why = 3Z || why = 4Z || why = 5Z) && n === None)
      | _ -> false} = Chain_laws.scene_alone c trees s
(* A question with a text that says no tree is refused. *)
let (unread_refused @ total) (c : {c : Chain_spec.chain | Chain_laws.some_unread c.Chain_spec.stored}) : {u : unit | not (Means_spec.refusal c (Sheet_spec.trees_of c.Chain_spec.stored) === 0Z)} = Chain_laws.unread_refused c
(* {1 What a reader expects}  A weather image that is on the day of no scene can be put in anywhere, and the answer is the same, when neither question is refused. *)
let (far_weather @ total) (c : Chain_spec.chain) (i : Bigint.t) (w : {w : Chain_spec.weather | Expect_laws.far w c.Chain_spec.scenes}) :
    {u : unit | let d = Expect_laws.with_weather c (Expect_laws.put_in i w c.Chain_spec.weathers) in let trees = Sheet_spec.trees_of c.Chain_spec.stored in
      not (Means_spec.refusal c trees === 0Z) || not (Means_spec.refusal d trees === 0Z) || Question_spec.answer d === Question_spec.answer c} = Expect_laws.far_weather c i w
(* Where [none] gives a scene a value, [leave] gives the same. *)
let (leave_same @ total) (c : {c : Chain_spec.chain | not c.Chain_spec.leave}) (trees : Asked_spec.tree list) (s : Chain_spec.scene) :
    {u : unit | match Scene_spec.value_of c trees s with None -> true | Some v -> Scene_spec.value_of (Expect_laws.leaving c) trees s === Some v} = Expect_laws.leave_same c trees s
(* The first number of each window is its figure. It lies between the lowest and the highest leaf, each scaled and rounded like it. *)
let (within_leaves @ total) (c : Chain_spec.chain) (trees : {trees : Asked_spec.tree list | Means_laws.is_good c trees}) (from : Bigint.t) (behind : Bigint.t) (later : Bigint.t option list) (low : Bigint.t) (high : {h : Bigint.t | Expect_laws.trees_within low h trees})
    (least : {r : Bigint.t | Plain.is_nearest (low * c.Chain_spec.scale.Asked_spec.a) c.Chain_spec.scale.Asked_spec.b r}) (most : {r : Bigint.t | Plain.is_nearest (high * c.Chain_spec.scale.Asked_spec.a) c.Chain_spec.scale.Asked_spec.b r}) :
    {u : unit | match Means_spec.figures c (Asked_spec.many trees) (Means_spec.all_valued c trees c.Chain_spec.scenes) (Some from :: Some behind :: later) with Some n :: _ -> least <= n && n <= most | None :: _ -> true | [] -> false} =
  Expect_laws.within_leaves c trees from behind later low high least most
(* With one number in each corner and one scene with a value in the window, the figure is what native/stored_forest gives for this scene alone. *)
let (one_scene @ total) (c : {c : Chain_spec.chain | Scene_laws.is_well c && c.Chain_spec.side = 1Z}) (trees : Asked_spec.tree list) (from : Bigint.t) (behind : Bigint.t) (later : Bigint.t option list) (i : Bigint.t)
    (s : {s : Chain_spec.scene | Expect_laws.scene_at i c.Chain_spec.scenes === Some s && Window_spec.is_in 0Z { Window_spec.from; behind } s.Chain_spec.at && not (Scene_spec.value_of c trees s === None)
      && (Means_spec.found_in { Window_spec.from; behind } (Means_spec.all_valued c trees c.Chain_spec.scenes)).Means_spec.with_value = 1Z}) :
    {u : unit | match Means_spec.figures c (Asked_spec.many trees) (Means_spec.all_valued c trees c.Chain_spec.scenes) (Some from :: Some behind :: later), Forest_spec.figures (Chain_laws.alone c trees s) with n :: _, m :: _ -> n === m | _ -> false} =
  Expect_laws.one_scene c trees from behind later i s
(* When each number of a corner is there in all images of the day or in none, the mean over the corner first and then over the images is the same fraction. *)
let (both_orders @ total) (c : Chain_spec.chain) (time : Bigint.t) (k : Bigint.t) (is_right : bool) (is_upper : {u : bool | Order_laws.steady c time k is_right u 0Z (c.Chain_spec.side * c.Chain_spec.side) c.Chain_spec.weathers}) :
    {u : unit | let a = Plain_scene.corner c time k is_right is_upper in let b = Order_laws.other_corner c time k is_right is_upper in
      a.Plain_forest.adds * b.Plain_forest.known = b.Plain_forest.adds * a.Plain_forest.known && a.Plain_forest.heavy = b.Plain_forest.heavy && (a.Plain_forest.known = 0Z) === (b.Plain_forest.known = 0Z)} = Order_laws.both_orders c time k is_right is_upper
(* {1 The trees as text}  A picture is a tree with all words of its text: [text_of] writes it, and [list_of] makes its list of nodes. *)

(* A picture is made of any parts: a leaf, or a split with two pictures behind it, each with the words that are not used. *)
let (unused_of @ total) (size : Stored_spec.signs) (error : Stored_spec.signs) : Plain_stored.unused = { Plain_stored.size; error }
let (end_of @ total) (end_unused : Plain_stored.unused) (leaf : Stored_spec.signs) : Plain_stored.drawn = Plain_stored.End { Plain_stored.end_unused; leaf }
let (fork_of @ total) (unused : Plain_stored.unused) (mean : Stored_spec.signs) (asks : Stored_spec.signs) (at_limit : Stored_spec.signs) (low : Plain_stored.drawn) (high : Plain_stored.drawn) : Plain_stored.drawn =
  Plain_stored.Fork ({ Plain_stored.unused; mean; asks; at_limit }, low, high)
let (drawn_is @ total) (d : Plain_stored.drawn) : bool = match d with Plain_stored.End _ | Plain_stored.Fork (_, _, _) -> true
let (picture_of @ total) (image : Stored_spec.signs) (tree : Plain_stored.drawn) : Plain_stored.picture = { Plain_stored.image; tree }
(* A text that is written for a picture is read as the list of its nodes. *)
let (picture_is_read @ total) (p : {p : Plain_stored.picture | Plain_stored.is_picture p}) : {u : unit | Stored_spec.nodes_said (Plain_stored.text_of p) === Some (Plain_stored.list_of 0Z p.Plain_stored.tree [])} = Stored_laws.text_there p
(* A text in which nodes are read is the text of this picture, sign by sign, and the nodes are those of its tree. *)
let (read_is_a_picture @ total) (w : Stored_spec.signs) :
    {p : Plain_stored.picture | match Stored_spec.nodes_said w with Some nodes -> Plain_stored.is_picture p && w === Plain_stored.text_of p && nodes === Plain_stored.list_of 0Z p.Plain_stored.tree [] | None -> true} = Stored_laws.text_back w
(* The numbers in a text count by the places of their digits, a number that is not used has digits and at most one point, and a name leads to a place
   exactly when it stands there in the list: each of the 26 is found, and nothing else. *)
let (numbers_count @ total) (p : {p : Bigint.t | Bigint.( <= ) 0Z p}) (w : Stored_spec.signs) : {u : unit | Stored_spec.decimal p w === Plain_stored.plain_decimal p w} = Count_laws.decimal_is p w
let (unused_are @ total) (w : Stored_spec.signs) : {u : unit | Stored_spec.is_loose w === Plain_stored.plain_loose w} = Count_laws.loose_is w
let (names_are @ total) (n : Bigint.t) (w : Stored_spec.signs) : {u : unit | (Stored_spec.feature_of w === Some n) === (Plain_stored.name_at n (Stored_spec.names ()) === Some w)} = Count_laws.all_found n w
END
cat > $out/month/words.ml <<'END'
open Bigint
let (plain_amount @ total) (l : Word_spec.word list) : {ok : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (plain_word_at @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.word_at l i === (match l with [] -> Word_spec.Odd | w :: rest -> if i <= 0Z then w else Plain.word_at rest (i - 1Z))} = Plain.word_at_def l i
let (plain_is_number @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_number l i === (match Plain.word_at l i with Word_spec.Word (Some _) -> true | _ -> false)} = Plain.is_number_def l i
let (plain_is_mark @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_mark l i === (match Plain.word_at l i with Word_spec.Word None -> true | _ -> false)} = Plain.is_mark_def l i
let (plain_number_at @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.number_at l i === (match Plain.word_at l i with Word_spec.Word (Some v) -> v | _ -> 0Z)} = Plain.number_at_def l i
let (plain_outside @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain.outside low v high === (v < low || high < v)} = Plain.outside_def low v high
let (plain_bad_argument @ total) (l : Word_spec.word list) (i : t) (low : t) (high : t) : {ok : unit | Plain.bad_argument l i low high === (not (Plain.is_number l i) || Plain.outside low (Plain.number_at l i) high)} = Plain.bad_argument_def l i low high
let (plain_size @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (plain_out @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (plain_gives @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (plain_is_none @ total) (a : t option list) (o : t) : {ok : unit | Plain.is_none a o === (match Plain.out a o with Some _ -> false | None -> true)} = Plain.is_none_def a o
let (plain_is_figure @ total) (a : t option list) (o : t) (reason : t) (v : t) : {ok : unit | Plain.is_figure a o reason v === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then Plain.gives a o v else Plain.is_none a o))} = Plain.is_figure_def a o reason v
let (plain_is_nearest @ total) (p : t) (q : t) (r : t) : {ok : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (plain_is_quotient @ total) (a : t option list) (o : t) (reason : t) (p : t) (q : t) : {ok : unit | Plain.is_quotient a o reason p q === (Plain.gives a (o + 1Z) reason && (match Plain.out a o with None -> reason <> 0Z | Some r -> reason = 0Z && Plain.is_nearest p q r))} = Plain.is_quotient_def a o reason p q
let (plain_why @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Plain.why l p === (Plain.number_at l (p + 1Z))} = Plain.why_def l p
let (plain_bad_cell @ total) (l : Word_spec.word list) (p : t) (low : t) (high : t) : {ok : unit | Plain.bad_cell l p low high === (Plain.bad_argument l (p + 1Z) 0Z 5Z || (if Plain.is_mark l p then Plain.why l p = 0Z else Plain.why l p <> 0Z || Plain.bad_argument l p low high))} = Plain.bad_cell_def l p low high
let (plain_some_bad @ total) (l : Word_spec.word list) (p : t) (stop : t) (low : t) (high : t) : {ok : unit | Plain.some_bad l p stop low high === (p < stop && (Plain.bad_cell l p low high || Plain.some_bad l (p + 2Z) stop low high))} = Plain.some_bad_def l p stop low high
let (plain_first_why @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.first_why l p stop === (if stop <= p then 0Z else if Plain.why l p <> 0Z then Plain.why l p else Plain.first_why l (p + 2Z) stop)} = Plain.first_why_def l p stop
let (plain_known_count @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_count l p stop === (if stop <= p then 0Z else Plain.known_count l (p + 2Z) stop + (if Plain.why l p = 0Z then 1Z else 0Z))} = Plain.known_count_def l p stop
let (plain_known_total @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_total l p stop === (if stop <= p then 0Z else Plain.known_total l (p + 2Z) stop + (if Plain.why l p = 0Z then Plain.number_at l p else 0Z))} = Plain.known_total_def l p stop
let (plain_or_else @ total) (r : t) (s : t) : {ok : unit | Plain.or_else r s === (if r = 0Z then s else r)} = Plain.or_else_def r s
let (plain_no_answer_if @ total) (b : bool) : {ok : unit | Plain.no_answer_if b === (if b then 5Z else 0Z)} = Plain.no_answer_if_def b
let (plain_why_list @ total) (l : Word_spec.word list) (gaps : t) (p : t) (stop : t) : {ok : unit | Plain.why_list l gaps p stop === (if stop <= p then 5Z else if gaps = 1Z && 1Z <= Plain.known_count l p stop then 0Z else Plain.first_why l p stop)} = Plain.why_list_def l gaps p stop
let (plain_satisfies @ total) (op : t) (x : t) (y : t) : {ok : unit | Plain.satisfies op x y === (if x < y then op = 2Z || op = 4Z || op = 6Z else if y < x then op = 2Z || op = 3Z || op = 5Z else op = 1Z || op = 5Z || op = 6Z)} = Plain.satisfies_def op x y
let (plain_flag @ total) (b : bool) : {ok : unit | Plain.flag b === (if b then 1Z else 0Z)} = Plain.flag_def b
let (plain_alone @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (plain_settled @ total) (is_question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t option list) : {ok : unit | Plain.settled is_question argument length range says a === (if not is_question then Plain.alone a 2Z else if argument then Plain.alone a 11Z else if length then Plain.alone a 12Z else if range then Plain.alone a 13Z else Plain.gives a 0Z 0Z && says)} = Plain.settled_def is_question argument length range says a
let (plain_value @ total) (a : t option list) (o : t) : {ok : unit | Plain.value a o === (match Plain.out a o with Some v -> v | None -> 0Z)} = Plain.value_def a o
let (plain_is_figure_that @ total) (a : t option list) (o : t) (reason : t) (says : bool) : {ok : unit | Plain.is_figure_that a o reason says === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then not (Plain.is_none a o) && says else Plain.is_none a o))} = Plain.is_figure_that_def a o reason says
let (common_plain_first_reason @ total) (l : Common_plain.check list) : {ok : unit | Common_plain.first_reason l === (match l with [] -> 0Z | c :: rest -> if c.Common_plain.holds_ then c.Common_plain.code else Common_plain.first_reason rest)} = Common_plain.first_reason_def l
let (common_plain_ends_right @ total) (question : bool) (reasons : Common_plain.check list) (says : bool) (a : t option list) : {ok : unit | Common_plain.ends_right question reasons says a === (if not question then Plain.alone a 2Z else if Common_plain.first_reason reasons <> 0Z then Plain.alone a (Common_plain.first_reason reasons) else Plain.gives a 0Z 0Z && says)} = Common_plain.ends_right_def question reasons says a
let (common_plain_words_from @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Common_plain.words_from l i === (if i <= 0Z then l else match l with [] -> [] | _ :: rest -> Common_plain.words_from rest (i - 1Z))} = Common_plain.words_from_def l i
let (common_plain_all_numbers @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Common_plain.all_numbers l i n === (n <= 0Z || (Plain.is_number l i && Common_plain.all_numbers l (i + 1Z) (n - 1Z)))} = Common_plain.all_numbers_def l i n
let (common_plain_month_long @ total) (k : t) : {ok : unit | Common_plain.month_long k === (let m = k mod 12Z in
      if m = 1Z then (let y = k / 12Z in if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z = 0Z then 29Z else 28Z)
      else if m = 3Z || m = 5Z || m = 8Z || m = 10Z then 30Z else 31Z)} = Common_plain.month_long_def k
let (common_plain_month_first @ total) (k : t) : {ok : unit | Common_plain.month_first k === (if k <= 23_640Z then 0Z else Common_plain.month_first (k - 1Z) + Common_plain.month_long (k - 1Z))} = Common_plain.month_first_def k
let (common_plain_local_day @ total) (zone : t) (time : t) : {ok : unit | Common_plain.local_day zone time === ((time + zone * 60_000Z) / 86_400_000Z)} = Common_plain.local_day_def zone time
let (common_plain_falls_in @ total) (from : t) (behind : t) (zone : t) (time : t) : {ok : unit | Common_plain.falls_in from behind zone time === (not (Plain.outside from (Common_plain.local_day zone time) (behind - 1Z)))} = Common_plain.falls_in_def from behind zone time
let (common_plain_no_window @ total) (from : t) (behind : t) : {ok : unit | Common_plain.no_window from behind === (Plain.outside 0Z from 84_005Z || Plain.outside 0Z behind 84_005Z || behind < from)} = Common_plain.no_window_def from behind
let (common_plain_no_zone @ total) (zone : t) : {ok : unit | Common_plain.no_zone zone === (zone <= -721Z || 841Z <= zone)} = Common_plain.no_zone_def zone
let (window_plain_windows_question @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_question l === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in Plain.amount l = 8Z && Common_plain.all_numbers l 1Z 7Z && not (Plain.outside 0Z way 3Z) && (way = 3Z || (v 5Z = 0Z && v 6Z = 0Z)) && (way = 1Z || way = 3Z || v 4Z = 0Z) && (way <> 2Z || v 3Z = 0Z) && not (Plain.outside 0Z (v 6Z) 2Z))} = Window_plain.windows_question_def l
let (window_plain_some_late @ total) (at : t) (last : t) (step : t) (length : t) : {ok : unit | Window_plain.some_late at last step length === (at <= last && 1Z <= step && (84_005Z < at + length || Window_plain.some_late (at + step) last step length))} = Window_plain.some_late_def at last step length
let (window_plain_windows_window @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_window l === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in if way = 0Z then Common_plain.no_window (v 2Z) (v 3Z) else if way = 1Z then Plain.outside 1_970Z (v 2Z) 2_199Z || Plain.outside 1Z (v 3Z) 12Z || (1Z <= v 4Z && 26_399Z <= 12Z * v 2Z + v 3Z + v 4Z - 2Z) else if way = 2Z then Plain.outside 1_970Z (v 2Z) 2_198Z else Common_plain.no_window (v 2Z) (v 3Z) || Plain.outside 1Z (v 4Z) 366Z || Plain.outside 1Z (v 5Z) 366Z || (v 6Z = 1Z && Window_plain.some_late (v 2Z) (v 3Z) (v 4Z) (v 5Z)))} = Window_plain.windows_window_def l
let (window_plain_windows_size @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_size l === (let way = Plain.number_at l 1Z in (way = 1Z && Plain.outside 1Z (Plain.number_at l 4Z) 1_000Z) || (way = 3Z && Plain.number_at l 2Z + 1_000Z * Plain.number_at l 4Z <= Plain.number_at l 3Z))} = Window_plain.windows_size_def l
let (window_plain_months_say @ total) (k : t) (n : t) (a : t option list) (o : t) : {ok : unit | Window_plain.months_say k n a o === (n <= 0Z || (Plain.gives a o (Common_plain.month_first k) && Plain.gives a (o + 1Z) (Common_plain.month_first k + Common_plain.month_long k) && Window_plain.months_say (k + 1Z) (n - 1Z) a (o + 2Z)))} = Window_plain.months_say_def k n a o
let (window_plain_steps_say @ total) (l : Word_spec.word list) (i : t) (n : t) (a : t option list) : {ok : unit | Window_plain.steps_say l i n a === (let from = Plain.number_at l 2Z + i * Plain.number_at l 4Z in let stop = from + Plain.number_at l 5Z in n <= i || (Plain.gives a (2Z + 2Z * i) from && (Plain.gives a (3Z + 2Z * i) (if Plain.number_at l 6Z = 0Z && Plain.number_at l 3Z < stop then Plain.number_at l 3Z else stop) && Window_plain.steps_say l (i + 1Z) n a)))} = Window_plain.steps_say_def l i n a
let (window_plain_windows_say @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.windows_say l a === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in let n = Plain.value a 1Z in Plain.gives a 1Z n && Plain.size a = 2Z + 2Z * n && (if way = 0Z then n = 1Z && Plain.gives a 2Z (v 2Z) && Plain.gives a 3Z (v 3Z) else if way = 1Z then n = v 4Z && Window_plain.months_say (12Z * v 2Z + v 3Z - 1Z) n a 2Z else if way = 2Z then n = 1Z && Plain.gives a 2Z (Common_plain.month_first (12Z * v 2Z + 6Z)) && Plain.gives a 3Z (Common_plain.month_first (12Z * v 2Z + 6Z) + (if Common_plain.month_long (12Z * v 2Z + 13Z) = 29Z then 366Z else 365Z)) else let room = v 3Z - v 2Z - (if v 6Z = 2Z then v 5Z else 0Z) in 0Z <= n && room < n * v 4Z && (n = 0Z || (n - 1Z) * v 4Z <= room) && Window_plain.steps_say l 0Z n a))} = Window_plain.windows_say_def l a
let (window_plain_windows_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.windows_right l a === (Common_plain.ends_right (Window_plain.windows_question l) [ { Common_plain.code = 11Z; Common_plain.holds_ = Window_plain.windows_window l }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 7Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = Window_plain.windows_size l } ] (Window_plain.windows_say l a) a)} = Window_plain.windows_right_def l a
let (window_plain_are_pairs @ total) (w : Word_spec.word list) : {ok : unit | Window_plain.are_pairs w === (match w with [] -> true | time :: rest -> (match time, rest with Word_spec.Word (Some _), Word_spec.Word _ :: more -> Window_plain.are_pairs more | _ -> false))} = Window_plain.are_pairs_def w
let (window_plain_odd_time @ total) (w : Word_spec.word list) : {ok : unit | Window_plain.odd_time w === (match w with Word_spec.Word (Some time) :: _ :: rest -> Plain.outside 0Z time 10_000_000_000_000Z || Window_plain.odd_time rest | _ -> false)} = Window_plain.odd_time_def w
let (window_plain_number_in_window @ total) (from : t) (behind : t) (zone : t) (w : Word_spec.word list) : {ok : unit | Window_plain.number_in_window from behind zone w === (match w with Word_spec.Word (Some time) :: _ :: rest -> Window_plain.number_in_window from behind zone rest + Plain.flag (Common_plain.falls_in from behind zone time) | _ -> 0Z)} = Window_plain.number_in_window_def from behind zone w
let (window_plain_same_value @ total) (v : t option) (w : t option) : {ok : unit | Window_plain.same_value v w === (match v, w with None, None -> true | Some v, Some w -> v = w | _ -> false)} = Window_plain.same_value_def v w
let (window_plain_stand_in @ total) (from : t) (behind : t) (zone : t) (w : Word_spec.word list) (r : t option list) : {ok : unit | Window_plain.stand_in from behind zone w r === (match w with | Word_spec.Word (Some time) :: Word_spec.Word v :: rest -> if Common_plain.falls_in from behind zone time then (match r with Some t :: x :: more -> t = time && Window_plain.same_value x v && Window_plain.stand_in from behind zone rest more | _ -> false) else Window_plain.stand_in from behind zone rest r | _ -> (match r with [] -> true | _ -> false))} = Window_plain.stand_in_def from behind zone w r
let (window_plain_images_question @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.images_question l === (Common_plain.all_numbers l 1Z 4Z && Plain.amount l = 5Z + 2Z * Plain.number_at l 4Z && Window_plain.are_pairs (Common_plain.words_from l 5Z))} = Window_plain.images_question_def l
let (window_plain_images_say @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.images_say l a === (let from = Plain.number_at l 1Z in let behind = Plain.number_at l 2Z in let zone = Plain.number_at l 3Z in let w = Common_plain.words_from l 5Z in match a with _ :: n :: r -> Window_plain.same_value n (Some (Window_plain.number_in_window from behind zone w)) && Window_plain.stand_in from behind zone w r | _ -> false)} = Window_plain.images_say_def l a
let (window_plain_images_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.images_right l a === (Common_plain.ends_right (Window_plain.images_question l) [ { Common_plain.code = 11Z; Common_plain.holds_ = Common_plain.no_window (Plain.number_at l 1Z) (Plain.number_at l 2Z) }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 3Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= Plain.number_at l 4Z }; { Common_plain.code = 14Z; Common_plain.holds_ = Window_plain.odd_time (Common_plain.words_from l 5Z) } ] (Window_plain.images_say l a) a)} = Window_plain.images_right_def l a
let (plain_range_off @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain_range.off low v high === (v < low || high < v)} = Plain_range.off_def low v high
let (plain_range_off_known @ total) (low : t) (v : t option) (high : t) : {ok : unit | Plain_range.off_known low v high === (match v with Some v -> Plain_range.off low v high | None -> false)} = Plain_range.off_known_def low v high
let (plain_range_amount_of @ total) (l : ('a : immutable_data) list) : {ok : unit | Plain_range.amount_of l === (match l with [] -> 0Z | _ :: r -> Plain_range.amount_of r + 1Z)} = Plain_range.amount_of_def l
let (plain_range_bad_stored @ total) (v : t option) : {ok : unit | Plain_range.bad_stored v === (Plain_range.off_known 0Z v 65_535Z)} = Plain_range.bad_stored_def v
let (plain_range_bad_scene @ total) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.bad_scene l === (match l with [] -> false | p :: r -> Plain_range.bad_scene r || Plain_range.bad_stored p.Asked_spec.heat || Plain_range.bad_stored p.Asked_spec.b7 || Plain_range.bad_stored p.Asked_spec.b6 || Plain_range.bad_stored p.Asked_spec.b5 || Plain_range.bad_stored p.Asked_spec.b4 || Plain_range.bad_stored p.Asked_spec.b3 || Plain_range.bad_stored p.Asked_spec.b2 || Plain_range.bad_stored p.Asked_spec.b1)} = Plain_range.bad_scene_def l
let (plain_range_bad_moment @ total) (v : t) : {ok : unit | Plain_range.bad_moment v === (Plain_range.off (-100_000_000_000_000Z) v 100_000_000_000_000Z)} = Plain_range.bad_moment_def v
let (plain_range_bad_times @ total) (l : Asked_spec.image list) : {ok : unit | Plain_range.bad_times l === (match l with [] -> false | i :: r -> Plain_range.bad_times r || Plain_range.bad_moment i.Asked_spec.taken || (match r with [] -> false | n :: _ -> n.Asked_spec.taken <= i.Asked_spec.taken))} = Plain_range.bad_times_def l
let (plain_range_bad_measure @ total) (v : t option) : {ok : unit | Plain_range.bad_measure v === (Plain_range.off_known (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z)} = Plain_range.bad_measure_def v
let (plain_range_bad_fours @ total) (l : Asked_spec.four list) : {ok : unit | Plain_range.bad_fours l === (match l with [] -> false | v :: r -> Plain_range.bad_fours r || Plain_range.bad_measure v.Asked_spec.upper_right || Plain_range.bad_measure v.Asked_spec.upper_left || Plain_range.bad_measure v.Asked_spec.lower_right || Plain_range.bad_measure v.Asked_spec.lower_left)} = Plain_range.bad_fours_def l
let (plain_range_bad_weather @ total) (l : Asked_spec.image list) : {ok : unit | Plain_range.bad_weather l === (match l with [] -> false | i :: r -> Plain_range.bad_weather r || Plain_range.bad_fours i.Asked_spec.quantities)} = Plain_range.bad_weather_def l
let (plain_range_bad_far @ total) (v : t) : {ok : unit | Plain_range.bad_far v === (Plain_range.off (-1_000_000_000_000Z) v 1_000_000_000_000Z)} = Plain_range.bad_far_def v
let (plain_range_bad_place @ total) (p : Asked_spec.place) : {ok : unit | Plain_range.bad_place p === (Plain_range.bad_far p.Asked_spec.left || Plain_range.bad_far p.Asked_spec.right || Plain_range.bad_far p.Asked_spec.below || Plain_range.bad_far p.Asked_spec.above || p.Asked_spec.right <= p.Asked_spec.left || p.Asked_spec.above <= p.Asked_spec.below)} = Plain_range.bad_place_def p
let (plain_range_some_outside @ total) (p : Asked_spec.place) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.some_outside p l === (match l with [] -> false | v :: r -> Plain_range.some_outside p r || v.Asked_spec.x < p.Asked_spec.left || p.Asked_spec.right < v.Asked_spec.x || v.Asked_spec.y < p.Asked_spec.below || p.Asked_spec.above < v.Asked_spec.y)} = Plain_range.some_outside_def p l
let (plain_range_times_there @ total) (z : t) (l : t list) : {ok : unit | Plain_range.times_there z l === (match l with [] -> 0Z | w :: r -> Plain_range.times_there z r + (if w = z then 1Z else 0Z))} = Plain_range.times_there_def z l
let (plain_range_bad_zones @ total) (l : t list) : {ok : unit | Plain_range.bad_zones l === (match l with [] -> false | z :: r -> Plain_range.bad_zones r || Plain_range.off 1Z z 100Z || 1Z <= Plain_range.times_there z r)} = Plain_range.bad_zones_def l
let (plain_range_zones_with @ total) (l : Asked_spec.forest list) : {ok : unit | Plain_range.zones_with l === (match l with [] -> [] | f :: r -> f.Asked_spec.zone :: Plain_range.zones_with r)} = Plain_range.zones_with_def l
let (plain_range_bad_way @ total) (n : t) (i : t) (k : t) : {ok : unit | Plain_range.bad_way n i k === (k <= i || n <= k)} = Plain_range.bad_way_def n i k
let (plain_range_bad_node @ total) (n : t) (i : t) (v : Asked_spec.node) : {ok : unit | Plain_range.bad_node n i v === (match v with
      | Asked_spec.Leaf v -> Plain_range.off (-1_000_000_000Z) v 1_000_000_000Z
      | Asked_spec.Split s -> Plain_range.off 0Z s.Asked_spec.feature 25Z || Plain_range.off (-1_000_000_000_000_000_000Z) s.Asked_spec.limit 1_000_000_000_000_000_000Z || Plain_range.bad_way n i s.Asked_spec.at_most || Plain_range.bad_way n i s.Asked_spec.beyond)} = Plain_range.bad_node_def n i v
let (plain_range_bad_nodes @ total) (n : t) (i : t) (l : Asked_spec.node list) : {ok : unit | Plain_range.bad_nodes n i l === (match l with [] -> false | v :: r -> Plain_range.bad_nodes n (i + 1Z) r || Plain_range.bad_node n i v)} = Plain_range.bad_nodes_def n i l
let (plain_range_times_named @ total) (k : t) (l : Asked_spec.node list) : {ok : unit | Plain_range.times_named k l === (match l with [] -> 0Z | v :: r -> Plain_range.times_named k r + (match v with Asked_spec.Leaf _ -> 0Z | Asked_spec.Split s -> (if s.Asked_spec.at_most = k then 1Z else 0Z) + (if s.Asked_spec.beyond = k then 1Z else 0Z)))} = Plain_range.times_named_def k l
let (plain_range_some_misnamed @ total) (n : t) (l : Asked_spec.node list) : {ok : unit | Plain_range.some_misnamed n l === (0Z < n && (Plain_range.times_named n l <> 1Z || Plain_range.some_misnamed (n - 1Z) l))} = Plain_range.some_misnamed_def n l
let (plain_range_bad_tree @ total) (v : Asked_spec.tree) : {ok : unit | Plain_range.bad_tree v === (Plain_range.off 1Z (Plain_range.amount_of v.Asked_spec.nodes) 100_000Z || Plain_range.bad_nodes (Plain_range.amount_of v.Asked_spec.nodes) 0Z v.Asked_spec.nodes || Plain_range.some_misnamed (Plain_range.amount_of v.Asked_spec.nodes - 1Z) v.Asked_spec.nodes)} = Plain_range.bad_tree_def v
let (plain_range_bad_trees @ total) (l : Asked_spec.tree list) : {ok : unit | Plain_range.bad_trees l === (match l with [] -> false | v :: r -> Plain_range.bad_trees r || Plain_range.bad_tree v)} = Plain_range.bad_trees_def l
let (plain_range_bad_forests @ total) (l : Asked_spec.forest list) : {ok : unit | Plain_range.bad_forests l === (match l with [] -> false | f :: r -> Plain_range.bad_forests r || Plain_range.off 1Z (Plain_range.amount_of f.Asked_spec.trees) 1_000Z || Plain_range.bad_trees f.Asked_spec.trees)} = Plain_range.bad_forests_def l
let (plain_range_bad_scale @ total) (s : Asked_spec.scale) : {ok : unit | Plain_range.bad_scale s === (Plain_range.off 1Z s.Asked_spec.a 1_000_000_000Z || Plain_range.off 1Z s.Asked_spec.b 1_000_000_000Z)} = Plain_range.bad_scale_def s
let (plain_range_checks_of @ total) (q : Asked_spec.question) : {ok : unit | Plain_range.checks_of q === ([ { Common_plain.code = 11Z; Common_plain.holds_ = 101Z <= Plain_range.amount_of q.Asked_spec.images || 21Z <= Plain_range.amount_of q.Asked_spec.zones || 21Z <= Plain_range.amount_of q.Asked_spec.forests }; { Common_plain.code = 12Z; Common_plain.holds_ = Plain_range.bad_scene q.Asked_spec.pixels }; { Common_plain.code = 13Z; Common_plain.holds_ = Plain_range.bad_moment q.Asked_spec.time || Plain_range.bad_times q.Asked_spec.images };
      { Common_plain.code = 14Z; Common_plain.holds_ = Plain_range.bad_weather q.Asked_spec.images }; { Common_plain.code = 15Z; Common_plain.holds_ = Plain_range.bad_place q.Asked_spec.place || Plain_range.some_outside q.Asked_spec.place q.Asked_spec.pixels }; { Common_plain.code = 16Z; Common_plain.holds_ = Plain_range.bad_zones q.Asked_spec.zones || Plain_range.bad_zones (Plain_range.zones_with q.Asked_spec.forests) };
      { Common_plain.code = 17Z; Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests }; { Common_plain.code = 18Z; Common_plain.holds_ = Plain_range.bad_scale q.Asked_spec.scale } ])} = Plain_range.checks_of_def q
let (plain_forest_cell_of_four @ total) (is_right : bool) (is_upper : bool) (v : Asked_spec.four) : {ok : unit | Plain_forest.cell_of_four is_right is_upper v === (if is_upper then (if is_right then v.Asked_spec.upper_right else v.Asked_spec.upper_left) else if is_right then v.Asked_spec.lower_right else v.Asked_spec.lower_left)} = Plain_forest.cell_of_four_def is_right is_upper v
let (plain_forest_quantity @ total) (k : t) (l : Asked_spec.four list) : {ok : unit | Plain_forest.quantity k l === (match l with [] -> { Asked_spec.lower_left = None; Asked_spec.lower_right = None; Asked_spec.upper_left = None; Asked_spec.upper_right = None } | v :: r -> if k <= 0Z then v else Plain_forest.quantity (k - 1Z) r)} = Plain_forest.quantity_def k l
let (plain_forest_in_day @ total) (time : t) (taken : t) : {ok : unit | Plain_forest.in_day time taken === (not (Plain_range.off (-43_200_000Z) (taken - time) 43_199_999Z))} = Plain_forest.in_day_def time taken
let (plain_forest_images_in_day @ total) (time : t) (l : Asked_spec.image list) : {ok : unit | Plain_forest.images_in_day time l === (match l with [] -> 0Z | i :: r -> Plain_forest.images_in_day time r + (if Plain_forest.in_day time i.Asked_spec.taken then 1Z else 0Z))} = Plain_forest.images_in_day_def time l
let (plain_forest_known_in @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : Asked_spec.image list) : {ok : unit | Plain_forest.known_in time k is_right is_upper l === (match l with [] -> 0Z | i :: r -> Plain_forest.known_in time k is_right is_upper r + (if Plain_forest.in_day time i.Asked_spec.taken then (match Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k i.Asked_spec.quantities) with Some _ -> 1Z | None -> 0Z) else 0Z))} = Plain_forest.known_in_def time k is_right is_upper l
let (plain_forest_total_in @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : Asked_spec.image list) : {ok : unit | Plain_forest.total_in time k is_right is_upper l === (match l with [] -> 0Z | i :: r -> Plain_forest.total_in time k is_right is_upper r + (if Plain_forest.in_day time i.Asked_spec.taken then (match Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k i.Asked_spec.quantities) with Some v -> v | None -> 0Z) else 0Z))} = Plain_forest.total_in_def time k is_right is_upper l
let (plain_forest_weight_in @ total) (q : Asked_spec.place) (p : Asked_spec.pixel) (is_right : bool) (is_upper : bool) : {ok : unit | Plain_forest.weight_in q p is_right is_upper === ((if is_upper then p.Asked_spec.y - q.Asked_spec.below else q.Asked_spec.above - p.Asked_spec.y) * (if is_right then p.Asked_spec.x - q.Asked_spec.left else q.Asked_spec.right - p.Asked_spec.x))} = Plain_forest.weight_in_def q p is_right is_upper
let (plain_forest_part_in @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (k : t) (is_right : bool) (is_upper : bool) : {ok : unit | Plain_forest.part_in q p k is_right is_upper === ({ Plain_forest.heavy = Plain_forest.weight_in q.Asked_spec.place p is_right is_upper; Plain_forest.adds = Plain_forest.total_in q.Asked_spec.time k is_right is_upper q.Asked_spec.images; Plain_forest.known = Plain_forest.known_in q.Asked_spec.time k is_right is_upper q.Asked_spec.images })} = Plain_forest.part_in_def q p k is_right is_upper
let (plain_forest_parts_of @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (k : t) : {ok : unit | Plain_forest.parts_of q p k === ([ Plain_forest.part_in q p k false false; Plain_forest.part_in q p k true false; Plain_forest.part_in q p k false true; Plain_forest.part_in q p k true true ])} = Plain_forest.parts_of_def q p k
let (plain_forest_some_empty @ total) (l : Plain_forest.part list) : {ok : unit | Plain_forest.some_empty l === (match l with [] -> false | c :: r -> Plain_forest.some_empty r || (c.Plain_forest.heavy <> 0Z && c.Plain_forest.known = 0Z))} = Plain_forest.some_empty_def l
let (plain_forest_all_empty @ total) (l : Plain_forest.part list) : {ok : unit | Plain_forest.all_empty l === (match l with [] -> true | c :: r -> Plain_forest.all_empty r && (c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z))} = Plain_forest.all_empty_def l
let (plain_forest_is_missing @ total) (leave : bool) (l : Plain_forest.part list) : {ok : unit | Plain_forest.is_missing leave l === (if leave then Plain_forest.all_empty l else Plain_forest.some_empty l)} = Plain_forest.is_missing_def leave l
let (plain_forest_unders @ total) (l : Plain_forest.part list) : {ok : unit | Plain_forest.unders l === (match l with [] -> 1Z | c :: r -> if c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z then Plain_forest.unders r else c.Plain_forest.known * Plain_forest.unders r)} = Plain_forest.unders_def l
let (plain_forest_excess @ total) (limit : t) (l : Plain_forest.part list) : {ok : unit | Plain_forest.excess limit l === (match l with [] -> 0Z | c :: r -> if c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z then Plain_forest.excess limit r else c.Plain_forest.known * Plain_forest.excess limit r + c.Plain_forest.heavy * (c.Plain_forest.adds - limit * c.Plain_forest.known) * Plain_forest.unders r)} = Plain_forest.excess_def limit l
let (plain_forest_one_missing @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (n : t) : {ok : unit | Plain_forest.one_missing q p n === (0Z < n && (Plain_forest.is_missing q.Asked_spec.leave (Plain_forest.parts_of q p (n - 1Z)) || Plain_forest.one_missing q p (n - 1Z)))} = Plain_forest.one_missing_def q p n
let (plain_forest_band @ total) (v : t option) : {ok : unit | Plain_forest.band v === (match v with Some v -> v | None -> 0Z)} = Plain_forest.band_def v
let (plain_forest_apart_above @ total) (u : t) (v : t) (limit : t) : {ok : unit | Plain_forest.apart_above u v limit === (if u = 0Z && v = 0Z then limit < 0Z else limit * u + limit * v < 1_000_000_000Z * u - 1_000_000_000Z * v)} = Plain_forest.apart_above_def u v limit
let (plain_forest_root_above @ total) (red : t) (near : t) (limit : t) : {ok : unit | Plain_forest.root_above red near limit === (2Z * limit < 1_000_000_000Z * (2Z * near + 1Z) && 0Z < limit * limit - 1_000_000_000Z * (2Z * near + 1Z) * limit + 2_000_000_000_000_000_000Z * (near - red))} = Plain_forest.root_above_def red near limit
let (plain_forest_is_above @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (n : t) (limit : t) : {ok : unit | Plain_forest.is_above q p n limit === (if n = 0Z then Plain_forest.root_above (Plain_forest.band p.Asked_spec.b4) (Plain_forest.band p.Asked_spec.b5) limit
      else if n = 1Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5) (Plain_forest.band p.Asked_spec.b6) limit
      else if n = 2Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5) (Plain_forest.band p.Asked_spec.b4) limit
      else if n = 3Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b3) (Plain_forest.band p.Asked_spec.b5) limit
      else if n = 4Z then limit * (2Z * Plain_forest.band p.Asked_spec.b5 + 2Z * Plain_forest.band p.Asked_spec.b4 + 1Z) < 3_000_000_000Z * Plain_forest.band p.Asked_spec.b5 - 3_000_000_000Z * Plain_forest.band p.Asked_spec.b4
      else if n = 5Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b6) (Plain_forest.band p.Asked_spec.b5) limit
      else if n = 6Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5) (Plain_forest.band p.Asked_spec.b7) limit
      else if n = 7Z then 1_016Z * limit < 1_000Z * (356_000_000Z * Plain_forest.band p.Asked_spec.b1 + 130_000_000Z * Plain_forest.band p.Asked_spec.b2 + 373_000_000Z * Plain_forest.band p.Asked_spec.b3 + 85_000_000Z * Plain_forest.band p.Asked_spec.b4 + 72_000_000Z * Plain_forest.band p.Asked_spec.b5 - 18_000_000Z)
      else if n = 8Z then limit < 3_418_020Z * Plain_forest.band p.Asked_spec.heat + 149_000_000_000Z
      else 0Z < Plain_forest.excess limit (Plain_forest.parts_of q p (n - 9Z)))} = Plain_forest.is_above_def q p n limit
let (plain_forest_node_at @ total) (l : Asked_spec.node list) (k : t) : {ok : unit | Plain_forest.node_at l k === (match l with [] -> None | v :: r -> if k <= 0Z then Some v else Plain_forest.node_at r (k - 1Z))} = Plain_forest.node_at_def l k
let (plain_forest_is_behind @ total) (l : Asked_spec.node list) (k : t) (i : t) : {ok : unit | Plain_forest.is_behind l k i === (k = i || (k < i && (match Plain_forest.node_at l k with Some (Asked_spec.Split s) -> (k < s.Asked_spec.at_most && Plain_forest.is_behind l s.Asked_spec.at_most i) || (k < s.Asked_spec.beyond && Plain_forest.is_behind l s.Asked_spec.beyond i) | Some (Asked_spec.Leaf _) | None -> false)))} = Plain_forest.is_behind_def l k i
let (plain_forest_not_wrong @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (k : t) (i : t) : {ok : unit | Plain_forest.not_wrong q p l k i === (match Plain_forest.node_at l k with Some (Asked_spec.Split s) -> not (Plain_forest.is_behind l (if Plain_forest.is_above q p s.Asked_spec.feature s.Asked_spec.limit then s.Asked_spec.at_most else s.Asked_spec.beyond) i) | Some (Asked_spec.Leaf _) | None -> true)} = Plain_forest.not_wrong_def q p l k i
let (plain_forest_never_wrong @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (n : t) (i : t) : {ok : unit | Plain_forest.never_wrong q p l n i === (n <= 0Z || (Plain_forest.not_wrong q p l (n - 1Z) i && Plain_forest.never_wrong q p l (n - 1Z) i))} = Plain_forest.never_wrong_def q p l n i
let (plain_forest_is_leaf_of @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (i : t) : {ok : unit | Plain_forest.is_leaf_of q p l i === (match Plain_forest.node_at l i with Some (Asked_spec.Leaf _) -> Plain_forest.never_wrong q p l (Plain_range.amount_of l) i | Some (Asked_spec.Split _) | None -> false)} = Plain_forest.is_leaf_of_def q p l i
let (plain_forest_leaves_among @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (n : t) : {ok : unit | Plain_forest.leaves_among q p l n === (if n <= 0Z then 0Z else Plain_forest.leaves_among q p l (n - 1Z) + (if Plain_forest.is_leaf_of q p l (n - 1Z) then 1Z else 0Z))} = Plain_forest.leaves_among_def q p l n
let (plain_forest_number_of @ total) (v : Asked_spec.node option) : {ok : unit | Plain_forest.number_of v === (match v with Some (Asked_spec.Leaf v) -> v | Some (Asked_spec.Split _) | None -> 0Z)} = Plain_forest.number_of_def v
let (plain_forest_leaf_sum @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (n : t) : {ok : unit | Plain_forest.leaf_sum q p l n === (if n <= 0Z then 0Z else Plain_forest.leaf_sum q p l (n - 1Z) + (if Plain_forest.is_leaf_of q p l (n - 1Z) then Plain_forest.number_of (Plain_forest.node_at l (n - 1Z)) else 0Z))} = Plain_forest.leaf_sum_def q p l n
let (plain_forest_trees_sum @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.tree list) : {ok : unit | Plain_forest.trees_sum q p l === (match l with [] -> 0Z | v :: r -> Plain_forest.trees_sum q p r + Plain_forest.leaf_sum q p v.Asked_spec.nodes (Plain_range.amount_of v.Asked_spec.nodes))} = Plain_forest.trees_sum_def q p l
let (plain_forest_trees_with @ total) (zone : t) (l : Asked_spec.forest list) : {ok : unit | Plain_forest.trees_with zone l === (match l with [] -> 0Z | f :: r -> Plain_forest.trees_with zone r + (if f.Asked_spec.zone = zone then Plain_range.amount_of f.Asked_spec.trees else 0Z))} = Plain_forest.trees_with_def zone l
let (plain_forest_zone_sum @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (zone : t) (l : Asked_spec.forest list) : {ok : unit | Plain_forest.zone_sum q p zone l === (match l with [] -> 0Z | f :: r -> Plain_forest.zone_sum q p zone r + (if f.Asked_spec.zone = zone then Plain_forest.trees_sum q p f.Asked_spec.trees else 0Z))} = Plain_forest.zone_sum_def q p zone l
let (plain_forest_first_zone @ total) (q : Asked_spec.question) : {ok : unit | Plain_forest.first_zone q === (match q.Asked_spec.zones with [] -> None | z :: _ -> Some z)} = Plain_forest.first_zone_def q
let (plain_forest_is_unknown @ total) (v : t option) : {ok : unit | Plain_forest.is_unknown v === (match v with None -> true | Some _ -> false)} = Plain_forest.is_unknown_def v
let (plain_forest_some_unknown @ total) (p : Asked_spec.pixel) : {ok : unit | Plain_forest.some_unknown p === (Plain_forest.is_unknown p.Asked_spec.heat || Plain_forest.is_unknown p.Asked_spec.b1 || Plain_forest.is_unknown p.Asked_spec.b2 || Plain_forest.is_unknown p.Asked_spec.b3 || Plain_forest.is_unknown p.Asked_spec.b4 || Plain_forest.is_unknown p.Asked_spec.b5 || Plain_forest.is_unknown p.Asked_spec.b6 || Plain_forest.is_unknown p.Asked_spec.b7)} = Plain_forest.some_unknown_def p
let (plain_forest_reason @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) : {ok : unit | Plain_forest.reason q p === (match Plain_forest.first_zone q with
      | None -> 1Z
      | Some z -> if Plain_range.times_there z (Plain_range.zones_with q.Asked_spec.forests) = 0Z then 2Z else if Plain_forest.some_unknown p then 3Z else if Plain_forest.images_in_day q.Asked_spec.time q.Asked_spec.images = 0Z then 4Z else if Plain_forest.one_missing q p 17Z then 5Z else 0Z)} = Plain_forest.reason_def q p
let (plain_forest_is_same @ total) (v : t option) (w : t option) : {ok : unit | Plain_forest.is_same v w === (match v, w with Some v, Some w -> v = w | None, None -> true | _ -> false)} = Plain_forest.is_same_def v w
let (plain_forest_says_pixel @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (n : t option) (why : t option) (zone : t option) : {ok : unit | Plain_forest.says_pixel q p n why zone === (Plain_forest.is_same zone (Plain_forest.first_zone q) && Plain_forest.is_same why (Some (Plain_forest.reason q p))
      && (match n, zone with
      | Some n, Some z -> Plain_forest.reason q p = 0Z && Plain.is_nearest (Plain_forest.zone_sum q p z q.Asked_spec.forests * q.Asked_spec.scale.Asked_spec.a) (Plain_forest.trees_with z q.Asked_spec.forests * q.Asked_spec.scale.Asked_spec.b) n
      | None, _ -> Plain_forest.reason q p <> 0Z
      | Some _, None -> false))} = Plain_forest.says_pixel_def q p n why zone
let (plain_forest_says_pixels @ total) (q : Asked_spec.question) (l : Asked_spec.pixel list) (a : t option list) : {ok : unit | Plain_forest.says_pixels q l a === (match l, a with [], [] -> true | p :: r, n :: why :: zone :: rest -> Plain_forest.says_pixel q p n why zone && Plain_forest.says_pixels q r rest | _ -> false)} = Plain_forest.says_pixels_def q l a
let (plain_forest_says_question @ total) (q : Asked_spec.question) (a : t option list) : {ok : unit | Plain_forest.says_question q a === (match a with _ :: r -> Plain_forest.says_pixels q q.Asked_spec.pixels r | [] -> false)} = Plain_forest.says_question_def q a
let (asked_spec_many_from @ total) (k : t) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many_from k l === (match l with [] -> k | _ :: r -> Asked_spec.many_from (k + 1Z) r)} = Asked_spec.many_from_def k l
let (asked_spec_many @ total) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many l === (Asked_spec.many_from 0Z l)} = Asked_spec.many_def l
let (asked_spec_onto @ total) (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.onto front l === (match front with [] -> l | v :: r -> Asked_spec.onto r (v :: l))} = Asked_spec.onto_def front l
let (asked_spec_flag_word @ total) (b : bool) : {ok : unit | Asked_spec.flag_word b === (Word_spec.Word (Some (if b then 1Z else 0Z)))} = Asked_spec.flag_word_def b
let (asked_spec_put_numbers @ total) (n : t list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_numbers n l === (match n with [] -> l | v :: r -> Word_spec.Word (Some v) :: Asked_spec.put_numbers r l)} = Asked_spec.put_numbers_def n l
let (asked_spec_put_fours @ total) (n : Asked_spec.four list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_fours n l === (match n with [] -> l | v :: r -> Word_spec.Word v.Asked_spec.lower_left :: Word_spec.Word v.Asked_spec.lower_right :: Word_spec.Word v.Asked_spec.upper_left :: Word_spec.Word v.Asked_spec.upper_right :: Asked_spec.put_fours r l)} = Asked_spec.put_fours_def n l
let (asked_spec_put_images @ total) (n : Asked_spec.image list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_images n l === (match n with [] -> l | i :: r -> Word_spec.Word (Some i.Asked_spec.taken) :: Asked_spec.put_fours i.Asked_spec.quantities (Asked_spec.put_images r l))} = Asked_spec.put_images_def n l
let (asked_spec_put_node @ total) (n : Asked_spec.node) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_node n l === (match n with Asked_spec.Leaf v -> Word_spec.Word (Some 0Z) :: Word_spec.Word (Some v) :: l | Asked_spec.Split s -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some s.Asked_spec.feature) :: Word_spec.Word (Some s.Asked_spec.limit) :: Word_spec.Word (Some s.Asked_spec.at_most) :: Word_spec.Word (Some s.Asked_spec.beyond) :: l)} = Asked_spec.put_node_def n l
let (asked_spec_put_nodes @ total) (n : Asked_spec.node list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_nodes n l === (match n with [] -> l | v :: r -> Asked_spec.put_node v (Asked_spec.put_nodes r l))} = Asked_spec.put_nodes_def n l
let (asked_spec_put_pixels @ total) (n : Asked_spec.pixel list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_pixels n l === (match n with
      | [] -> l
      | p :: r -> Word_spec.Word (Some p.Asked_spec.x) :: Word_spec.Word (Some p.Asked_spec.y) :: Word_spec.Word p.Asked_spec.b1 :: Word_spec.Word p.Asked_spec.b2 :: Word_spec.Word p.Asked_spec.b3 :: Word_spec.Word p.Asked_spec.b4 :: Word_spec.Word p.Asked_spec.b5 :: Word_spec.Word p.Asked_spec.b6 :: Word_spec.Word p.Asked_spec.b7 :: Word_spec.Word p.Asked_spec.heat :: Asked_spec.put_pixels r l)} = Asked_spec.put_pixels_def n l
let (asked_spec_images_even @ total) (l : Asked_spec.image list) : {ok : unit | Asked_spec.images_even l === (match l with [] -> true | i :: r -> Asked_spec.many i.Asked_spec.quantities = 17Z && Asked_spec.images_even r)} = Asked_spec.images_even_def l
let (asked_spec_is_even @ total) (q : Asked_spec.question) : {ok : unit | Asked_spec.is_even q === (Asked_spec.images_even q.Asked_spec.images)} = Asked_spec.is_even_def q
let (asked_spec_flag_in @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.flag_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None)} = Asked_spec.flag_in_def w
let (asked_spec_take_numbers @ total) (front : t list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_numbers front n l === (if n = 0Z then Some { Asked_spec.numbers_ = Asked_spec.onto front []; Asked_spec.behind_numbers = l } else match l with Word_spec.Word (Some v) :: r -> Asked_spec.take_numbers (v :: front) (n - 1Z) r | _ -> None)} = Asked_spec.take_numbers_def front n l
let (asked_spec_take_fours @ total) (front : Asked_spec.four list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_fours front n l === (if n = 0Z then Some { Asked_spec.fours_ = Asked_spec.onto front []; Asked_spec.behind_fours = l }
      else match l with
      | Word_spec.Word lower_left :: Word_spec.Word lower_right :: Word_spec.Word upper_left :: Word_spec.Word upper_right :: r -> Asked_spec.take_fours ({ Asked_spec.lower_left; Asked_spec.lower_right; Asked_spec.upper_left; Asked_spec.upper_right } :: front) (n - 1Z) r
      | _ -> None)} = Asked_spec.take_fours_def front n l
let (asked_spec_take_images @ total) (front : Asked_spec.image list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_images front n l === (if n <= 0Z then (if n = 0Z then Some { Asked_spec.images_ = Asked_spec.onto front []; Asked_spec.behind_images = l } else None)
      else match l with
      | Word_spec.Word (Some taken) :: r -> (match Asked_spec.take_fours [] 17Z r with Some g -> Asked_spec.take_images ({ Asked_spec.taken; Asked_spec.quantities = g.Asked_spec.fours_ } :: front) (n - 1Z) g.Asked_spec.behind_fours | None -> None)
      | _ -> None)} = Asked_spec.take_images_def front n l
let (asked_spec_take_nodes @ total) (front : Asked_spec.node list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_nodes front n l === (if n = 0Z then Some { Asked_spec.nodes_ = Asked_spec.onto front []; Asked_spec.behind_nodes = l }
      else match l with
      | Word_spec.Word (Some k) :: Word_spec.Word (Some v) :: r ->
      if k = 0Z then Asked_spec.take_nodes (Asked_spec.Leaf v :: front) (n - 1Z) r
      else if k = 1Z then (match r with Word_spec.Word (Some limit) :: Word_spec.Word (Some at_most) :: Word_spec.Word (Some beyond) :: r -> Asked_spec.take_nodes (Asked_spec.Split { Asked_spec.feature = v; Asked_spec.limit; Asked_spec.at_most; Asked_spec.beyond } :: front) (n - 1Z) r | _ -> None)
      else None
      | _ -> None)} = Asked_spec.take_nodes_def front n l
let (asked_spec_take_pixels @ total) (front : Asked_spec.pixel list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_pixels front n l === (if n = 0Z then Some { Asked_spec.pixels_ = Asked_spec.onto front []; Asked_spec.behind_pixels = l }
      else match l with
      | Word_spec.Word (Some x) :: Word_spec.Word (Some y) :: Word_spec.Word b1 :: Word_spec.Word b2 :: Word_spec.Word b3 :: Word_spec.Word b4 :: Word_spec.Word b5 :: Word_spec.Word b6 :: Word_spec.Word b7 :: Word_spec.Word heat :: r -> Asked_spec.take_pixels ({ Asked_spec.x; Asked_spec.y; Asked_spec.b1; Asked_spec.b2; Asked_spec.b3; Asked_spec.b4; Asked_spec.b5; Asked_spec.b6; Asked_spec.b7; Asked_spec.heat } :: front) (n - 1Z) r
      | _ -> None)} = Asked_spec.take_pixels_def front n l
let (asked_spec_counted_numbers @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.counted_numbers l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_numbers [] n r | _ -> None)} = Asked_spec.counted_numbers_def l
let (asked_spec_counted_images @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.counted_images l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_images [] n r | _ -> None)} = Asked_spec.counted_images_def l
let (asked_spec_counted_pixels @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.counted_pixels l === (match l with Word_spec.Word (Some n) :: r -> (match Asked_spec.take_pixels [] n r with Some g -> (match g.Asked_spec.behind_pixels with [] -> Some g.Asked_spec.pixels_ | _ :: _ -> None) | None -> None) | _ -> None)} = Asked_spec.counted_pixels_def l
let (stored_spec_tens @ total) (p : t) : {ok : unit | Stored_spec.tens p === (if p <= 0Z then 1Z else 10Z * Stored_spec.tens (p - 1Z))} = Stored_spec.tens_def p
let (stored_spec_behind_point @ total) (p : t) (v : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.behind_point p v w === (match w with [] -> Some (v * Stored_spec.tens p) | c :: r -> if Stored_spec.is_numeral c && 0Z < p then Stored_spec.behind_point (p - 1Z) (10Z * v + Stored_spec.numeral c) r else None)} = Stored_spec.behind_point_def p v w
let (stored_spec_before_point @ total) (p : t) (v : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.before_point p v w === (match w with
      | [] -> Some (v * Stored_spec.tens p)
      | c :: r -> if Stored_spec.is_numeral c then Stored_spec.before_point p (10Z * v + Stored_spec.numeral c) r else if Stored_spec.is c 46 then (match r with [] -> None | _ :: _ -> Stored_spec.behind_point p v r) else None)} = Stored_spec.before_point_def p v w
let (stored_spec_starts_with_digit @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.starts_with_digit w === (match w with [] -> false | c :: _ -> Stored_spec.is_numeral c)} = Stored_spec.starts_with_digit_def w
let (stored_spec_unsigned @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.unsigned p w === (if Stored_spec.starts_with_digit w then Stored_spec.before_point p 0Z w else None)} = Stored_spec.unsigned_def p w
let (stored_spec_decimal @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.decimal p w === (match w with [] -> None | c :: r -> if Stored_spec.is c 45 then (match Stored_spec.unsigned p r with Some v -> Some (0Z - v) | None -> None) else Stored_spec.unsigned p w)} = Stored_spec.decimal_def p w
let (stored_spec_loose_from @ total) (seen : bool) (point : bool) (w : Stored_spec.signs) : {ok : unit | Stored_spec.loose_from seen point w === (match w with [] -> seen | c :: r -> if Stored_spec.is_numeral c then Stored_spec.loose_from true point r else Stored_spec.is c 46 && not point && Stored_spec.loose_from seen true r)} = Stored_spec.loose_from_def seen point w
let (stored_spec_is_loose @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_loose w === (Stored_spec.loose_from false false w)} = Stored_spec.is_loose_def w
let (stored_spec_is_loose_signed @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_loose_signed w === (match w with [] -> false | c :: r -> if Stored_spec.is c 45 then Stored_spec.is_loose r else Stored_spec.is_loose w)} = Stored_spec.is_loose_signed_def w
let (stored_spec_is_bracketed @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_bracketed w === (match w with [] -> false | c :: r -> Stored_spec.is c 40 && (match Asked_spec.onto r [] with [] -> false | d :: m -> Stored_spec.is d 41 && Stored_spec.is_loose m))} = Stored_spec.is_bracketed_def w
let (stored_spec_number_from @ total) (v : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.number_from v w === (match w with [] -> None | c :: r -> if Stored_spec.is_numeral c then Stored_spec.number_from (10Z * v + Stored_spec.numeral c) r else if Stored_spec.is c 41 then (match r with [] -> Some v | _ :: _ -> None) else None)} = Stored_spec.number_from_def v w
let (stored_spec_number_of @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.number_of w === (match w with [] -> None | c :: r -> if Stored_spec.is_numeral c && not (Stored_spec.is c 48) then Stored_spec.number_from (Stored_spec.numeral c) r else None)} = Stored_spec.number_of_def w
let (stored_spec_names @ total) (u : unit) : {ok : unit | Stored_spec.names () === ([ [ 77; 83; 65; 86; 73 ];
      [ 78; 68; 77; 73 ];
      [ 78; 68; 86; 73 ];
      [ 78; 68; 87; 73 ];
      [ 83; 65; 86; 73 ];
      [ 78; 68; 66; 73 ];
      [ 78; 68; 73; 73; 66; 55 ];
      [ 65; 108; 98; 101; 100; 111 ];
      [ 76; 83; 84 ];
      [ 82; 97; 105; 110; 102; 95; 116; 97; 118; 103 ];
      [ 82; 111; 111; 116; 77; 111; 105; 115; 116; 95; 105; 110; 115; 116 ];
      [ 83; 111; 105; 108; 77; 111; 105; 48; 95; 49; 48; 99; 109; 95; 105; 110; 115; 116 ];
      [ 67; 97; 110; 111; 112; 73; 110; 116; 95; 105; 110; 115; 116 ];
      [ 65; 118; 103; 83; 117; 114; 102; 84; 95; 105; 110; 115; 116 ];
      [ 81; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ];
      [ 87; 105; 110; 100; 95; 102; 95; 105; 110; 115; 116 ];
      [ 80; 115; 117; 114; 102; 95; 102; 95; 105; 110; 115; 116 ];
      [ 83; 111; 105; 108; 84; 77; 80; 48; 95; 49; 48; 99; 109; 95; 105; 110; 115; 116 ];
      [ 81; 115; 98; 95; 97; 99; 99 ];
      [ 83; 119; 110; 101; 116; 95; 116; 97; 118; 103 ];
      [ 76; 119; 110; 101; 116; 95; 116; 97; 118; 103 ];
      [ 81; 103; 95; 116; 97; 118; 103 ];
      [ 81; 104; 95; 116; 97; 118; 103 ];
      [ 81; 108; 101; 95; 116; 97; 118; 103 ];
      [ 83; 87; 100; 111; 119; 110; 95; 102; 95; 116; 97; 118; 103 ];
      [ 84; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ] ])} = Stored_spec.names_def ()
let (stored_spec_place_among @ total) (k : t) (l : Stored_spec.signs list) (w : Stored_spec.signs) : {ok : unit | Stored_spec.place_among k l w === (match l with [] -> None | v :: r -> if Stored_spec.same_text v w then Some k else Stored_spec.place_among (k + 1Z) r w)} = Stored_spec.place_among_def k l w
let (stored_spec_is_word @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_word w === (match w with [] -> true | c :: r -> not (Stored_spec.is c 32) && not (Stored_spec.is c 10) && Stored_spec.is_word r)} = Stored_spec.is_word_def w
let (stored_spec_feature_of @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.feature_of w === (if Stored_spec.is_word w then Stored_spec.place_among 0Z (Stored_spec.names ()) w else None)} = Stored_spec.feature_of_def w
let (stored_spec_empty_from @ total) (k : t) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.empty_from k l === (match l with [] -> Some k | w :: r -> (match w with [] -> Stored_spec.empty_from (k + 1Z) r | _ :: _ -> None))} = Stored_spec.empty_from_def k l
let (stored_spec_is_asked @ total) (a : Stored_spec.asked) : {ok : unit | Stored_spec.is_asked a === ((match Stored_spec.feature_of a.Stored_spec.name with Some _ -> true | None -> false) && (match Stored_spec.decimal 9Z a.Stored_spec.bound with Some _ -> true | None -> false))} = Stored_spec.is_asked_def a
let (stored_spec_is_value @ total) (star : bool) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_value star w === (if star then (match Stored_spec.decimal 6Z w with Some _ -> true | None -> false) else Stored_spec.is_loose_signed w)} = Stored_spec.is_value_def star w
let (stored_spec_row_with @ total) (star : bool) (side : Stored_spec.side) (value : Stored_spec.signs) (spread : Stored_spec.signs) (count : Stored_spec.signs) (k : Stored_spec.signs) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.row_with star side value spread count k l === (if Stored_spec.is_value star value && Stored_spec.is_loose spread && Stored_spec.is_loose count then
      (match Stored_spec.number_of k, Stored_spec.empty_from 0Z l with Some number, Some gap -> Some { Stored_spec.gap; Stored_spec.number; Stored_spec.side; Stored_spec.count; Stored_spec.spread; Stored_spec.value; Stored_spec.star } | _ -> None)
      else None)} = Stored_spec.row_with_def star side value spread count k l
let (stored_spec_row_before @ total) (star : bool) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.row_before star l === (match l with
      | i :: value :: spread :: count :: r when Stored_spec.is_bracketed i -> (match r with [ 114; 111; 111; 116 ] :: k :: l -> Stored_spec.row_with star (Stored_spec.Root i) value spread count k l | _ -> None)
      | value :: spread :: count :: bound :: sign :: name :: k :: l ->
      if Stored_spec.is_asked { Stored_spec.name; Stored_spec.bound } then
      (match sign with [ 60; 61 ] -> Stored_spec.row_with star (Stored_spec.Upto { Stored_spec.name; Stored_spec.bound }) value spread count k l | [ 62 ] -> Stored_spec.row_with star (Stored_spec.Above { Stored_spec.name; Stored_spec.bound }) value spread count k l | _ -> None)
      else None
      | _ -> None)} = Stored_spec.row_before_def star l
let (stored_spec_row_in @ total) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.row_in l === (match l with [ 42 ] :: r -> Stored_spec.row_before true r | _ -> Stored_spec.row_before false l)} = Stored_spec.row_in_def l
let (stored_spec_split_of @ total) (r : Stored_spec.row) (a : Stored_spec.stub) (b : Stored_spec.stub) : {ok : unit | Stored_spec.split_of r a b === (let u = a.Stored_spec.row in let v = b.Stored_spec.row in
      if u.Stored_spec.number = 2Z * r.Stored_spec.number && v.Stored_spec.number = 2Z * r.Stored_spec.number + 1Z && u.Stored_spec.gap = r.Stored_spec.gap + 2Z && v.Stored_spec.gap = r.Stored_spec.gap + 2Z then
      (match u.Stored_spec.side, v.Stored_spec.side with
      | Stored_spec.Upto x, Stored_spec.Above y ->
      if Stored_spec.same_text x.Stored_spec.name y.Stored_spec.name && Stored_spec.same_text x.Stored_spec.bound y.Stored_spec.bound then
      (match Stored_spec.feature_of x.Stored_spec.name, Stored_spec.decimal 9Z x.Stored_spec.bound with Some feature, Some limit -> Some (Asked_spec.Split { Asked_spec.feature; Asked_spec.limit; Asked_spec.at_most = a.Stored_spec.place; Asked_spec.beyond = b.Stored_spec.place }) | _ -> None)
      else None
      | _ -> None)
      else None)} = Stored_spec.split_of_def r a b
let (stored_spec_is_top @ total) (r : Stored_spec.row) : {ok : unit | Stored_spec.is_top r === (r.Stored_spec.number = 1Z && r.Stored_spec.gap = 0Z && (match r.Stored_spec.side with Stored_spec.Root _ -> true | Stored_spec.Upto _ | Stored_spec.Above _ -> false))} = Stored_spec.is_top_def r
let (stored_spec_nodes_from @ total) (i : t) (open_ : Stored_spec.stub list) (nodes : Asked_spec.node list) (lines : Stored_spec.signs list) : {ok : unit | Stored_spec.nodes_from i open_ nodes lines === (match lines with
      | [] -> (match open_ with [ s ] -> if Stored_spec.is_top s.Stored_spec.row then Some nodes else None | _ -> None)
      | w :: later ->
      (match Stored_spec.row_in (Stored_spec.cut_on 32 [] [] w) with
      | None -> None
      | Some r ->
      if r.Stored_spec.star then (match Stored_spec.decimal 6Z r.Stored_spec.value with Some v -> Stored_spec.nodes_from (i - 1Z) ({ Stored_spec.place = i; Stored_spec.row = r } :: open_) (Asked_spec.Leaf v :: nodes) later | None -> None)
      else
      (match open_ with
      | a :: b :: rest -> (match Stored_spec.split_of r a b with Some n -> Stored_spec.nodes_from (i - 1Z) ({ Stored_spec.place = i; Stored_spec.row = r } :: rest) (n :: nodes) later | None -> None)
      | _ -> None)))} = Stored_spec.nodes_from_def i open_ nodes lines
let (stored_spec_nodes_said @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.nodes_said w === (match Stored_spec.cut_on 10 [] [] w with [] :: lines -> Stored_spec.nodes_from (Asked_spec.many lines - 1Z) [] [] lines | _ -> None)} = Stored_spec.nodes_said_def w
let (sheet_spec_tree_of @ total) (g : Sheet_spec.given) : {ok : unit | Sheet_spec.tree_of g === (match g with Sheet_spec.Listed v -> v | Sheet_spec.Stored w -> (match Stored_spec.nodes_said w with Some nodes -> { Asked_spec.nodes } | None -> { Asked_spec.nodes = [] }))} = Sheet_spec.tree_of_def g
let (sheet_spec_trees_of @ total) (l : Sheet_spec.given list) : {ok : unit | Sheet_spec.trees_of l === (match l with [] -> [] | g :: r -> let v = Sheet_spec.tree_of g in v :: Sheet_spec.trees_of r)} = Sheet_spec.trees_of_def l
let (sheet_spec_forests_of @ total) (l : Sheet_spec.given_forest list) : {ok : unit | Sheet_spec.forests_of l === (match l with [] -> [] | g :: r -> { Asked_spec.zone = g.Sheet_spec.of_zone; Asked_spec.trees = Sheet_spec.trees_of g.Sheet_spec.given } :: Sheet_spec.forests_of r)} = Sheet_spec.forests_of_def l
let (sheet_spec_question_of @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.question_of s === ({ Asked_spec.leave = s.Sheet_spec.short; Asked_spec.scale = s.Sheet_spec.sizes; Asked_spec.time = s.Sheet_spec.at; Asked_spec.place = s.Sheet_spec.field; Asked_spec.zones = s.Sheet_spec.near; Asked_spec.images = s.Sheet_spec.days; Asked_spec.forests = Sheet_spec.forests_of s.Sheet_spec.stock; Asked_spec.pixels = s.Sheet_spec.seen })} = Sheet_spec.question_of_def s
let (sheet_spec_put_text @ total) (n : Stored_spec.signs) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_text n l === (match n with [] -> l | c :: r -> Word_spec.Word (Some (of_int c)) :: Sheet_spec.put_text r l)} = Sheet_spec.put_text_def n l
let (sheet_spec_put_given @ total) (g : Sheet_spec.given) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_given g l === (match g with Sheet_spec.Listed v -> Word_spec.Word (Some (Asked_spec.many v.Asked_spec.nodes)) :: Asked_spec.put_nodes v.Asked_spec.nodes l | Sheet_spec.Stored w -> Word_spec.Word (Some (-1Z)) :: Word_spec.Word (Some (Asked_spec.many w)) :: Sheet_spec.put_text w l)} = Sheet_spec.put_given_def g l
let (sheet_spec_put_trees @ total) (n : Sheet_spec.given list) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_trees n l === (match n with [] -> l | v :: r -> Sheet_spec.put_given v (Sheet_spec.put_trees r l))} = Sheet_spec.put_trees_def n l
let (sheet_spec_put_forests @ total) (n : Sheet_spec.given_forest list) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_forests n l === (match n with [] -> l | v :: r -> Word_spec.Word (Some v.Sheet_spec.of_zone) :: Word_spec.Word (Some (Asked_spec.many v.Sheet_spec.given)) :: Sheet_spec.put_trees v.Sheet_spec.given (Sheet_spec.put_forests r l))} = Sheet_spec.put_forests_def n l
let (sheet_spec_put_lists @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.put_lists s === (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.near)) :: Asked_spec.put_numbers s.Sheet_spec.near (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.days)) :: Asked_spec.put_images s.Sheet_spec.days (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.stock)) :: Sheet_spec.put_forests s.Sheet_spec.stock (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.seen)) :: Asked_spec.put_pixels s.Sheet_spec.seen []))))} = Sheet_spec.put_lists_def s
let (sheet_spec_written @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.written s === (Asked_spec.flag_word s.Sheet_spec.short :: Word_spec.Word (Some s.Sheet_spec.sizes.Asked_spec.a) :: Word_spec.Word (Some s.Sheet_spec.sizes.Asked_spec.b) :: Word_spec.Word (Some s.Sheet_spec.at) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.left) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.right) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.below) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.above) :: Sheet_spec.put_lists s)} = Sheet_spec.written_def s
let (sheet_spec_is_character @ total) (v : t) : {ok : unit | Sheet_spec.is_character v === (0Z <= v && v <= 255Z)} = Sheet_spec.is_character_def v
let (sheet_spec_all_characters @ total) (w : Stored_spec.signs) : {ok : unit | Sheet_spec.all_characters w === (match w with [] -> true | c :: r -> Sheet_spec.is_character (of_int c) && Sheet_spec.all_characters r)} = Sheet_spec.all_characters_def w
let (sheet_spec_is_given @ total) (g : Sheet_spec.given) : {ok : unit | Sheet_spec.is_given g === (match g with Sheet_spec.Listed _ -> true | Sheet_spec.Stored w -> Sheet_spec.all_characters w)} = Sheet_spec.is_given_def g
let (sheet_spec_all_given @ total) (l : Sheet_spec.given list) : {ok : unit | Sheet_spec.all_given l === (match l with [] -> true | g :: r -> Sheet_spec.is_given g && Sheet_spec.all_given r)} = Sheet_spec.all_given_def l
let (sheet_spec_stock_given @ total) (l : Sheet_spec.given_forest list) : {ok : unit | Sheet_spec.stock_given l === (match l with [] -> true | g :: r -> Sheet_spec.all_given g.Sheet_spec.given && Sheet_spec.stock_given r)} = Sheet_spec.stock_given_def l
let (sheet_spec_is_whole @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.is_whole s === (Asked_spec.images_even s.Sheet_spec.days && Sheet_spec.stock_given s.Sheet_spec.stock)} = Sheet_spec.is_whole_def s
let (sheet_spec_take_text @ total) (front : Stored_spec.signs) (n : t) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_text front n l === (if n = 0Z then Some { Sheet_spec.text_ = Asked_spec.onto front []; Sheet_spec.behind_text = l }
      else match l with Word_spec.Word (Some v) :: r -> if Sheet_spec.is_character v then (match to_int_opt v with Some c -> Sheet_spec.take_text (c :: front) (n - 1Z) r | None -> None) else None | _ -> None)} = Sheet_spec.take_text_def front n l
let (sheet_spec_take_given @ total) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_given l === (match l with
      | Word_spec.Word (Some k) :: r ->
      if k = -1Z then
      (match r with Word_spec.Word (Some n) :: r -> (match Sheet_spec.take_text [] n r with Some g -> Some { Sheet_spec.given_ = Sheet_spec.Stored g.Sheet_spec.text_; Sheet_spec.behind_given = g.Sheet_spec.behind_text } | None -> None) | _ -> None)
      else (match Asked_spec.take_nodes [] k r with Some g -> Some { Sheet_spec.given_ = Sheet_spec.Listed { Asked_spec.nodes = g.Asked_spec.nodes_ }; Sheet_spec.behind_given = g.Asked_spec.behind_nodes } | None -> None)
      | _ -> None)} = Sheet_spec.take_given_def l
let (sheet_spec_take_trees @ total) (front : Sheet_spec.given list) (n : t) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_trees front n l === (if n <= 0Z then (if n = 0Z then Some { Sheet_spec.trees_ = Asked_spec.onto front []; Sheet_spec.behind_trees = l } else None)
      else match Sheet_spec.take_given l with Some g -> Sheet_spec.take_trees (g.Sheet_spec.given_ :: front) (n - 1Z) g.Sheet_spec.behind_given | None -> None)} = Sheet_spec.take_trees_def front n l
let (sheet_spec_take_forests @ total) (front : Sheet_spec.given_forest list) (n : t) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_forests front n l === (if n <= 0Z then (if n = 0Z then Some { Sheet_spec.forests_ = Asked_spec.onto front []; Sheet_spec.behind_forests = l } else None)
      else match l with
      | Word_spec.Word (Some of_zone) :: Word_spec.Word (Some k) :: r -> (match Sheet_spec.take_trees [] k r with Some g -> Sheet_spec.take_forests ({ Sheet_spec.of_zone; Sheet_spec.given = g.Sheet_spec.trees_ } :: front) (n - 1Z) g.Sheet_spec.behind_trees | None -> None)
      | _ -> None)} = Sheet_spec.take_forests_def front n l
let (sheet_spec_counted_forests @ total) (l : Word_spec.word list) : {ok : unit | Sheet_spec.counted_forests l === (match l with Word_spec.Word (Some n) :: r -> Sheet_spec.take_forests [] n r | _ -> None)} = Sheet_spec.counted_forests_def l
let (sheet_spec_lists_in @ total) (s : Sheet_spec.sheet) (l : Word_spec.word list) : {ok : unit | Sheet_spec.lists_in s l === (match Asked_spec.counted_numbers l with
      | Some z ->
      (match Asked_spec.counted_images z.Asked_spec.behind_numbers with
      | Some i ->
      (match Sheet_spec.counted_forests i.Asked_spec.behind_images with
      | Some f -> (match Asked_spec.counted_pixels f.Sheet_spec.behind_forests with Some seen -> Some { s with Sheet_spec.near = z.Asked_spec.numbers_; Sheet_spec.days = i.Asked_spec.images_; Sheet_spec.stock = f.Sheet_spec.forests_; Sheet_spec.seen } | None -> None)
      | None -> None)
      | None -> None)
      | None -> None)} = Sheet_spec.lists_in_def s l
let (sheet_spec_reading @ total) (l : Word_spec.word list) : {ok : unit | Sheet_spec.reading l === (match l with
      | s :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some at) :: Word_spec.Word (Some left) :: Word_spec.Word (Some right) :: Word_spec.Word (Some below) :: Word_spec.Word (Some above) :: r ->
      (match Asked_spec.flag_in s with Some short -> Sheet_spec.lists_in { Sheet_spec.short; Sheet_spec.sizes = { Asked_spec.a; Asked_spec.b }; Sheet_spec.at; Sheet_spec.field = { Asked_spec.left; Asked_spec.right; Asked_spec.below; Asked_spec.above }; Sheet_spec.near = []; Sheet_spec.days = []; Sheet_spec.stock = []; Sheet_spec.seen = [] } r | None -> None)
      | _ -> None)} = Sheet_spec.reading_def l
let (plain_stored_with_between @ total) (c : int) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.with_between c l === (match l with [] -> [] | w :: r -> (match r with [] -> w | _ :: _ -> Text_laws.append w (c :: Plain_stored.with_between c r)))} = Plain_stored.with_between_def c l
let (plain_stored_with_newlines @ total) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.with_newlines l === (match l with [] -> [] | w :: r -> Text_laws.append w (10 :: Plain_stored.with_newlines r))} = Plain_stored.with_newlines_def l
let (plain_stored_size_of @ total) (d : Plain_stored.drawn) : {ok : unit | Plain_stored.size_of d === (match d with Plain_stored.End _ -> 1Z | Plain_stored.Fork (f, low, high) -> 1Z + Plain_stored.size_of low + Plain_stored.size_of high)} = Plain_stored.size_of_def d
let (plain_stored_list_of @ total) (i : t) (d : Plain_stored.drawn) (later : Asked_spec.node list) : {ok : unit | Plain_stored.list_of i d later === (match d with
      | Plain_stored.End e -> (match Stored_spec.decimal 6Z e.Plain_stored.leaf with Some v -> Asked_spec.Leaf v :: later | None -> later)
      | Plain_stored.Fork (f, low, high) ->
      (match Stored_spec.feature_of f.Plain_stored.asks, Stored_spec.decimal 9Z f.Plain_stored.at_limit with
      | Some feature, Some limit ->
      let second = i + 1Z + Plain_stored.size_of low in
      Asked_spec.Split { Asked_spec.feature; limit; at_most = i + 1Z; beyond = second } :: Plain_stored.list_of (i + 1Z) low (Plain_stored.list_of second high later)
      | _ -> later))} = Plain_stored.list_of_def i d later
let (plain_stored_gaps @ total) (n : t) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.gaps n l === (if n <= 0Z then l else [] :: Plain_stored.gaps (n - 1Z) l)} = Plain_stored.gaps_def n l
let (plain_stored_star_word @ total) (star : bool) : {ok : unit | Plain_stored.star_word star === (if star then [ [ 42 ] ] else [])} = Plain_stored.star_word_def star
let (plain_stored_words_from @ total) (side : Stored_spec.side) (u : Plain_stored.unused) (value : Stored_spec.signs) (star : bool) : {ok : unit | Plain_stored.words_from side u value star === (match side with
      | Stored_spec.Root image -> [ 114; 111; 111; 116 ] :: u.Plain_stored.size :: u.Plain_stored.error :: value :: image :: Plain_stored.star_word star
      | Stored_spec.Upto a -> a.Stored_spec.name :: [ 60; 61 ] :: a.Stored_spec.bound :: u.Plain_stored.size :: u.Plain_stored.error :: value :: Plain_stored.star_word star
      | Stored_spec.Above a -> a.Stored_spec.name :: [ 62 ] :: a.Stored_spec.bound :: u.Plain_stored.size :: u.Plain_stored.error :: value :: Plain_stored.star_word star)} = Plain_stored.words_from_def side u value star
let (plain_stored_line_of @ total) (k : t) (n : t) (side : Stored_spec.side) (u : Plain_stored.unused) (value : Stored_spec.signs) (star : bool) : {ok : unit | Plain_stored.line_of k n side u value star === (Plain_stored.with_between 32 (Plain_stored.gaps n (Text_spec.digits k [ 41 ] :: Plain_stored.words_from side u value star)))} = Plain_stored.line_of_def k n side u value star
let (plain_stored_lines_of @ total) (k : t) (n : t) (side : Stored_spec.side) (d : Plain_stored.drawn) (later : Stored_spec.signs list) : {ok : unit | Plain_stored.lines_of k n side d later === (match d with
      | Plain_stored.End e -> Plain_stored.line_of k n side e.Plain_stored.end_unused e.Plain_stored.leaf true :: later
      | Plain_stored.Fork (f, low, high) ->
      Plain_stored.line_of k n side f.Plain_stored.unused f.Plain_stored.mean false
      :: Plain_stored.lines_of (2Z * k) (n + 2Z) (Stored_spec.Upto { Stored_spec.name = f.Plain_stored.asks; Stored_spec.bound = f.Plain_stored.at_limit }) low (Plain_stored.lines_of (2Z * k + 1Z) (n + 2Z) (Stored_spec.Above { Stored_spec.name = f.Plain_stored.asks; Stored_spec.bound = f.Plain_stored.at_limit }) high later))} = Plain_stored.lines_of_def k n side d later
let (plain_stored_text_of @ total) (p : Plain_stored.picture) : {ok : unit | Plain_stored.text_of p === (Plain_stored.with_newlines (Plain_stored.lines_of 1Z 0Z (Stored_spec.Root p.Plain_stored.image) p.Plain_stored.tree []))} = Plain_stored.text_of_def p
let (plain_stored_is_unused @ total) (u : Plain_stored.unused) : {ok : unit | Plain_stored.is_unused u === (Stored_spec.is_loose u.Plain_stored.size && Stored_spec.is_loose u.Plain_stored.error)} = Plain_stored.is_unused_def u
let (plain_stored_is_drawn @ total) (d : Plain_stored.drawn) : {ok : unit | Plain_stored.is_drawn d === (match d with
      | Plain_stored.End e -> Plain_stored.is_unused e.Plain_stored.end_unused && (match Stored_spec.decimal 6Z e.Plain_stored.leaf with Some _ -> true | None -> false)
      | Plain_stored.Fork (f, low, high) ->
      Plain_stored.is_unused f.Plain_stored.unused && Stored_spec.is_loose_signed f.Plain_stored.mean && (match Stored_spec.feature_of f.Plain_stored.asks with Some _ -> true | None -> false)
      && (match Stored_spec.decimal 9Z f.Plain_stored.at_limit with Some _ -> true | None -> false)
      && Plain_stored.is_drawn low && Plain_stored.is_drawn high)} = Plain_stored.is_drawn_def d
let (plain_stored_is_picture @ total) (p : Plain_stored.picture) : {ok : unit | Plain_stored.is_picture p === (Stored_spec.is_bracketed p.Plain_stored.image && Plain_stored.is_drawn p.Plain_stored.tree)} = Plain_stored.is_picture_def p
let (plain_stored_until @ total) (c : int) (w : Stored_spec.signs) : {ok : unit | Plain_stored.until c w === (match w with [] -> [] | d :: r -> if Stored_spec.is d c then [] else d :: Plain_stored.until c r)} = Plain_stored.until_def c w
let (plain_stored_beyond @ total) (c : int) (w : Stored_spec.signs) : {ok : unit | Plain_stored.beyond c w === (match w with [] -> None | d :: r -> if Stored_spec.is d c then Some r else Plain_stored.beyond c r)} = Plain_stored.beyond_def c w
let (plain_stored_has_some @ total) (w : Stored_spec.signs) : {ok : unit | Plain_stored.has_some w === (match w with [] -> false | _ :: _ -> true)} = Plain_stored.has_some_def w
let (plain_stored_times_tens @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Plain_stored.times_tens p w === (match Text_laws.value w with Some v -> Some (v * Stored_spec.tens p) | None -> None)} = Plain_stored.times_tens_def p w
let (plain_stored_plain_unsigned @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Plain_stored.plain_unsigned p w === (let whole = Plain_stored.until 46 w in
      match Plain_stored.beyond 46 w with
      | None -> if Plain_stored.has_some whole then Plain_stored.times_tens p whole else None
      | Some part ->
      let n = Asked_spec.many part in
      if Plain_stored.has_some whole && Plain_stored.has_some part && n <= p then Plain_stored.times_tens (p - n) (Text_laws.append whole part) else None)} = Plain_stored.plain_unsigned_def p w
let (plain_stored_plain_decimal @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Plain_stored.plain_decimal p w === (match w with [] -> None | c :: r -> if Stored_spec.is c 45 then (match Plain_stored.plain_unsigned p r with Some v -> Some (0Z - v) | None -> None) else Plain_stored.plain_unsigned p w)} = Plain_stored.plain_decimal_def p w
let (plain_stored_how_many @ total) (c : int) (w : Stored_spec.signs) : {ok : unit | Plain_stored.how_many c w === (match w with [] -> 0Z | d :: r -> (if Stored_spec.is d c then 1Z else 0Z) + Plain_stored.how_many c r)} = Plain_stored.how_many_def c w
let (plain_stored_digits_and_points @ total) (w : Stored_spec.signs) : {ok : unit | Plain_stored.digits_and_points w === (match w with [] -> true | c :: r -> (Stored_spec.is_numeral c || Stored_spec.is c 46) && Plain_stored.digits_and_points r)} = Plain_stored.digits_and_points_def w
let (plain_stored_plain_loose @ total) (w : Stored_spec.signs) : {ok : unit | Plain_stored.plain_loose w === (Plain_stored.digits_and_points w && Plain_stored.how_many 46 w <= 1Z && Plain_stored.how_many 46 w < Asked_spec.many w)} = Plain_stored.plain_loose_def w
let (plain_stored_name_at @ total) (k : t) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.name_at k l === (match l with [] -> None | w :: r -> if k = 0Z then Some w else Plain_stored.name_at (k - 1Z) r)} = Plain_stored.name_at_def k l
let (plain_scene_layer_said @ total) (j : t) (l : Asked_spec.four list list) : {ok : unit | Plain_scene.layer_said j l === (match l with [] -> [] | v :: r -> if j = 0Z then v else Plain_scene.layer_said (j - 1Z) r)} = Plain_scene.layer_said_def j l
let (plain_scene_number_said @ total) (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : Chain_spec.weather) : {ok : unit | Plain_scene.number_said j k is_right is_upper w === (Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k (Plain_scene.layer_said j w.Chain_spec.layers)))} = Plain_scene.number_said_def j k is_right is_upper w
let (plain_scene_known_days @ total) (time : t) (j : t) (k : t) (is_right : bool) (is_upper : bool) (l : Chain_spec.weather list) : {ok : unit | Plain_scene.known_days time j k is_right is_upper l === (match l with [] -> 0Z | w :: r -> Plain_scene.known_days time j k is_right is_upper r + (if Plain_forest.in_day time w.Chain_spec.given_at then (match Plain_scene.number_said j k is_right is_upper w with Some _ -> 1Z | None -> 0Z) else 0Z))} = Plain_scene.known_days_def time j k is_right is_upper l
let (plain_scene_total_days @ total) (time : t) (j : t) (k : t) (is_right : bool) (is_upper : bool) (l : Chain_spec.weather list) : {ok : unit | Plain_scene.total_days time j k is_right is_upper l === (match l with [] -> 0Z | w :: r -> Plain_scene.total_days time j k is_right is_upper r + (if Plain_forest.in_day time w.Chain_spec.given_at then (match Plain_scene.number_said j k is_right is_upper w with Some v -> v | None -> 0Z) else 0Z))} = Plain_scene.total_days_def time j k is_right is_upper l
let (plain_scene_members @ total) (c : Chain_spec.chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) : {ok : unit | Plain_scene.members c time k is_right is_upper j n === (if n <= j then [] else { Plain_forest.heavy = 1Z; adds = Plain_scene.total_days time j k is_right is_upper c.Chain_spec.weathers; known = Plain_scene.known_days time j k is_right is_upper c.Chain_spec.weathers } :: Plain_scene.members c time k is_right is_upper (j + 1Z) n)} = Plain_scene.members_def c time k is_right is_upper j n
let (plain_scene_members_known @ total) (l : Plain_forest.part list) : {ok : unit | Plain_scene.members_known l === (match l with [] -> 0Z | m :: r -> Plain_scene.members_known r + (if m.Plain_forest.known = 0Z then 0Z else 1Z))} = Plain_scene.members_known_def l
let (plain_scene_corner @ total) (c : Chain_spec.chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) : {ok : unit | Plain_scene.corner c time k is_right is_upper === (let l = Plain_scene.members c time k is_right is_upper 0Z (c.Chain_spec.side * c.Chain_spec.side) in { Plain_forest.heavy = (if is_upper then c.Chain_spec.upward else 1_000_000_000Z - c.Chain_spec.upward) * (if is_right then c.Chain_spec.to_right else 1_000_000_000Z - c.Chain_spec.to_right); adds = Plain_forest.excess 0Z l; known = Plain_scene.members_known l * Plain_forest.unders l })} = Plain_scene.corner_def c time k is_right is_upper
let (plain_scene_four_corners @ total) (c : Chain_spec.chain) (time : t) (k : t) : {ok : unit | Plain_scene.four_corners c time k === ([ Plain_scene.corner c time k false false; Plain_scene.corner c time k true false; Plain_scene.corner c time k false true; Plain_scene.corner c time k true true ])} = Plain_scene.four_corners_def c time k
let (plain_scene_some_missing @ total) (c : Chain_spec.chain) (time : t) (n : t) : {ok : unit | Plain_scene.some_missing c time n === (0Z < n && (Plain_forest.is_missing c.Chain_spec.leave (Plain_scene.four_corners c time (n - 1Z)) || Plain_scene.some_missing c time (n - 1Z)))} = Plain_scene.some_missing_def c time n
let (plain_scene_no_weather @ total) (time : t) (l : Chain_spec.weather list) : {ok : unit | Plain_scene.no_weather time l === (match l with [] -> true | w :: r -> not (Plain_forest.in_day time w.Chain_spec.given_at) && Plain_scene.no_weather time r)} = Plain_scene.no_weather_def time l
let (plain_scene_seen_at @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) : {ok : unit | Plain_scene.seen_at c s === ({ Asked_spec.x = c.Chain_spec.to_right; y = c.Chain_spec.upward; b1 = s.Chain_spec.n1; b2 = s.Chain_spec.n2; b3 = s.Chain_spec.n3; b4 = s.Chain_spec.n4; b5 = s.Chain_spec.n5; b6 = s.Chain_spec.n6; b7 = s.Chain_spec.n7; heat = s.Chain_spec.n8 })} = Plain_scene.seen_at_def c s
let (plain_scene_no_images @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) : {ok : unit | Plain_scene.no_images c s === ({ Asked_spec.leave = c.Chain_spec.leave; scale = c.Chain_spec.scale; time = s.Chain_spec.at; place = { Asked_spec.left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z }; zones = []; images = []; forests = []; pixels = [] })} = Plain_scene.no_images_def c s
let (plain_scene_above @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) (n : t) (limit : t) : {ok : unit | Plain_scene.above c s n limit === (if 9Z <= n then 0Z < Plain_forest.excess limit (Plain_scene.four_corners c s.Chain_spec.at (n - 9Z)) else Plain_forest.is_above (Plain_scene.no_images c s) (Plain_scene.seen_at c s) n limit)} = Plain_scene.above_def c s n limit
let (plain_scene_fits_split @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) (l : Asked_spec.node list) (k : t) (i : t) : {ok : unit | Plain_scene.fits_split c s l k i === (match Plain_forest.node_at l k with Some (Asked_spec.Split v) -> not (Plain_forest.is_behind l (if Plain_scene.above c s v.Asked_spec.feature v.Asked_spec.limit then v.Asked_spec.at_most else v.Asked_spec.beyond) i) | Some (Asked_spec.Leaf _) | None -> true)} = Plain_scene.fits_split_def c s l k i
let (plain_scene_fits_all @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) (l : Asked_spec.node list) (n : t) (i : t) : {ok : unit | Plain_scene.fits_all c s l n i === (n <= 0Z || (Plain_scene.fits_split c s l (n - 1Z) i && Plain_scene.fits_all c s l (n - 1Z) i))} = Plain_scene.fits_all_def c s l n i
let (plain_scene_leaf_adds @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) (l : Asked_spec.node list) (n : t) : {ok : unit | Plain_scene.leaf_adds c s l n === (if n <= 0Z then 0Z else Plain_scene.leaf_adds c s l (n - 1Z) + (match Plain_forest.node_at l (n - 1Z) with Some (Asked_spec.Leaf v) -> if Plain_scene.fits_all c s l (Plain_range.amount_of l) (n - 1Z) then v else 0Z | Some (Asked_spec.Split _) | None -> 0Z))} = Plain_scene.leaf_adds_def c s l n
let (plain_scene_trees_add @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) (l : Asked_spec.tree list) : {ok : unit | Plain_scene.trees_add c s l === (match l with [] -> 0Z | v :: r -> Plain_scene.trees_add c s r + Plain_scene.leaf_adds c s v.Asked_spec.nodes (Plain_range.amount_of v.Asked_spec.nodes))} = Plain_scene.trees_add_def c s l
let (plain_scene_has_value @ total) (c : Chain_spec.chain) (s : Chain_spec.scene) : {ok : unit | Plain_scene.has_value c s === (not (Plain_forest.some_unknown (Plain_scene.seen_at c s)) && not (Plain_scene.no_weather s.Chain_spec.at c.Chain_spec.weathers) && not (Plain_scene.some_missing c s.Chain_spec.at 17Z))} = Plain_scene.has_value_def c s
let (plain_month_scenes_there @ total) (from : t) (behind : t) (l : Chain_spec.scene list) : {ok : unit | Plain_month.scenes_there from behind l === (match l with [] -> 0Z | s :: r -> Plain_month.scenes_there from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at then 1Z else 0Z))} = Plain_month.scenes_there_def from behind l
let (plain_month_valued_there @ total) (c : Chain_spec.chain) (from : t) (behind : t) (l : Chain_spec.scene list) : {ok : unit | Plain_month.valued_there c from behind l === (match l with [] -> 0Z | s :: r -> Plain_month.valued_there c from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at && Plain_scene.has_value c s then 1Z else 0Z))} = Plain_month.valued_there_def c from behind l
let (plain_month_sum_there @ total) (c : Chain_spec.chain) (trees : Asked_spec.tree list) (from : t) (behind : t) (l : Chain_spec.scene list) : {ok : unit | Plain_month.sum_there c trees from behind l === (match l with [] -> 0Z | s :: r -> Plain_month.sum_there c trees from behind r + (if Common_plain.falls_in from behind 0Z s.Chain_spec.at && Plain_scene.has_value c s then Plain_scene.trees_add c s trees else 0Z))} = Plain_month.sum_there_def c trees from behind l
let (plain_month_is @ total) (v : t option) (w : t) : {ok : unit | Plain_month.is v w === (match v with None -> false | Some v -> v = w)} = Plain_month.is_def v w
let (plain_month_window_right @ total) (c : Chain_spec.chain) (trees : Asked_spec.tree list) (from : t) (behind : t) (figure : t option) (why : t option) (number : t option) (with_value : t option) : {ok : unit | Plain_month.window_right c trees from behind figure why number with_value === (let n = Plain_month.scenes_there from behind c.Chain_spec.scenes in let m = Plain_month.valued_there c from behind c.Chain_spec.scenes in Plain_month.is number n && Plain_month.is with_value m && Plain_month.is why (if n = 0Z then 1Z else if m = 0Z then 2Z else 0Z) && (match figure with None -> m = 0Z | Some r -> 1Z <= m && Plain.is_nearest (c.Chain_spec.scale.Asked_spec.a * Plain_month.sum_there c trees from behind c.Chain_spec.scenes) (c.Chain_spec.scale.Asked_spec.b * (Plain_range.amount_of trees * m)) r))} = Plain_month.window_right_def c trees from behind figure why number with_value
let (plain_month_each_right @ total) (c : Chain_spec.chain) (trees : Asked_spec.tree list) (days : t option list) (r : t option list) : {ok : unit | Plain_month.each_right c trees days r === (match days with | Some from :: Some behind :: more -> (match r with figure :: why :: number :: known :: later -> Plain_month.window_right c trees from behind figure why number known && Plain_month.each_right c trees more later | _ -> false) | _ -> (match r with [] -> true | _ :: _ -> false))} = Plain_month.each_right_def c trees days r
let (plain_month_odd_moment @ total) (v : t) : {ok : unit | Plain_month.odd_moment v === (Plain.outside 0Z v 10_000_000_000_000Z)} = Plain_month.odd_moment_def v
let (plain_month_odd_scene @ total) (l : Chain_spec.scene list) : {ok : unit | Plain_month.odd_scene l === (match l with [] -> false | s :: r -> Plain_month.odd_scene r || Plain_month.odd_moment s.Chain_spec.at)} = Plain_month.odd_scene_def l
let (plain_month_odd_weather @ total) (l : Chain_spec.weather list) : {ok : unit | Plain_month.odd_weather l === (match l with [] -> false | w :: r -> Plain_month.odd_weather r || Plain_month.odd_moment w.Chain_spec.given_at || (match r with [] -> false | n :: _ -> n.Chain_spec.given_at <= w.Chain_spec.given_at))} = Plain_month.odd_weather_def l
let (plain_month_odd_layers @ total) (l : Asked_spec.four list list) : {ok : unit | Plain_month.odd_layers l === (match l with [] -> false | v :: r -> Plain_month.odd_layers r || Plain_range.bad_fours v)} = Plain_month.odd_layers_def l
let (plain_month_odd_numbers @ total) (l : Chain_spec.weather list) : {ok : unit | Plain_month.odd_numbers l === (match l with [] -> false | w :: r -> Plain_month.odd_numbers r || Plain_month.odd_layers w.Chain_spec.layers)} = Plain_month.odd_numbers_def l
let (plain_month_all_seen_at @ total) (c : Chain_spec.chain) (l : Chain_spec.scene list) : {ok : unit | Plain_month.all_seen_at c l === (match l with [] -> [] | s :: r -> Plain_scene.seen_at c s :: Plain_month.all_seen_at c r)} = Plain_month.all_seen_at_def c l
let (plain_month_odd_trees @ total) (l : Asked_spec.tree list) : {ok : unit | Plain_month.odd_trees l === (Plain.outside 1Z (Plain_range.amount_of l) 1_000Z || Plain_range.bad_trees l)} = Plain_month.odd_trees_def l
let (plain_month_month_checks @ total) (c : Chain_spec.chain) (trees : Asked_spec.tree list) : {ok : unit | Plain_month.month_checks c trees === ([ { Common_plain.code = 13Z; holds_ = 401Z <= Plain_range.amount_of c.Chain_spec.scenes || 5_001Z <= Plain_range.amount_of c.Chain_spec.weathers || Plain.outside 1Z c.Chain_spec.side 4Z }; { Common_plain.code = 14Z; holds_ = Plain_range.bad_scene (Plain_month.all_seen_at c c.Chain_spec.scenes) }; { Common_plain.code = 15Z; holds_ = Plain_month.odd_scene c.Chain_spec.scenes || Plain_month.odd_weather c.Chain_spec.weathers }; { Common_plain.code = 16Z; holds_ = Plain_month.odd_numbers c.Chain_spec.weathers }; { Common_plain.code = 17Z; holds_ = Plain.outside 0Z c.Chain_spec.to_right 1_000_000_000Z || Plain.outside 0Z c.Chain_spec.upward 1_000_000_000Z }; { Common_plain.code = 18Z; holds_ = Plain_month.odd_trees trees }; { Common_plain.code = 19Z; holds_ = Plain_range.bad_scale c.Chain_spec.scale } ])} = Plain_month.month_checks_def c trees
let (rule_plain_asked_windows @ total) (c : Chain_spec.chain) : {ok : unit | Rule_plain.asked_windows c === (let w (v : t) = Word_spec.Word (Some v) in [ w 1Z; w c.Chain_spec.way; w c.Chain_spec.w2; w c.Chain_spec.w3; w c.Chain_spec.w4; w c.Chain_spec.w5; w c.Chain_spec.how; w 0Z ])} = Rule_plain.asked_windows_def c
let (rule_plain_windows_told @ total) (c : Chain_spec.chain) : {ok : unit | Rule_plain.windows_told c === (Window_spec.windows_reply (Rule_plain.asked_windows c))} = Rule_plain.windows_told_def c
let (rule_plain_days_of @ total) (c : Chain_spec.chain) : {ok : unit | Rule_plain.days_of c === (match Rule_plain.windows_told c with _ :: _ :: days -> days | _ -> [])} = Rule_plain.days_of_def c
let (rule_plain_checks_of @ total) (c : Chain_spec.chain) : {ok : unit | Rule_plain.checks_of c === (let l = Rule_plain.asked_windows c in { Common_plain.code = 11Z; holds_ = Window_plain.windows_window l } :: { Common_plain.code = 13Z; holds_ = Window_plain.windows_size l } :: Plain_month.month_checks c (Sheet_spec.trees_of c.Chain_spec.stored))} = Rule_plain.checks_of_def c
let (rule_plain_says @ total) (c : Chain_spec.chain) (a : t option list) : {ok : unit | Rule_plain.says c a === (Window_plain.windows_right (Rule_plain.asked_windows c) (Rule_plain.windows_told c) && (match a with _ :: r -> Plain_month.each_right c (Sheet_spec.trees_of c.Chain_spec.stored) (Rule_plain.days_of c) r | [] -> false))} = Rule_plain.says_def c a
let (rule_plain_right_for @ total) (c : Chain_spec.chain) (a : t option list) : {ok : unit | Rule_plain.right_for c a === (Common_plain.ends_right (Window_plain.windows_question (Rule_plain.asked_windows c)) (Rule_plain.checks_of c) (Rule_plain.says c a) a)} = Rule_plain.right_for_def c a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Chain_spec.chain_in l with None -> Plain.alone a 2Z | Some c -> Rule_plain.right_for c a)} = Rule_plain.right_def l a
let (chain_spec_put_scene @ total) (s : Chain_spec.scene) (l : Word_spec.word list) : {ok : unit | Chain_spec.put_scene s l === (Word_spec.Word (Some s.Chain_spec.at) :: Word_spec.Word s.Chain_spec.n1 :: Word_spec.Word s.Chain_spec.n2 :: Word_spec.Word s.Chain_spec.n3 :: Word_spec.Word s.Chain_spec.n4 :: Word_spec.Word s.Chain_spec.n5 :: Word_spec.Word s.Chain_spec.n6 :: Word_spec.Word s.Chain_spec.n7 :: Word_spec.Word s.Chain_spec.n8 :: l)} = Chain_spec.put_scene_def s l
let (chain_spec_put_scenes @ total) (n : Chain_spec.scene list) (l : Word_spec.word list) : {ok : unit | Chain_spec.put_scenes n l === (match n with [] -> l | s :: r -> Chain_spec.put_scene s (Chain_spec.put_scenes r l))} = Chain_spec.put_scenes_def n l
let (chain_spec_put_layers @ total) (n : Asked_spec.four list list) (l : Word_spec.word list) : {ok : unit | Chain_spec.put_layers n l === (match n with [] -> l | v :: r -> Asked_spec.put_fours v (Chain_spec.put_layers r l))} = Chain_spec.put_layers_def n l
let (chain_spec_put_weathers @ total) (n : Chain_spec.weather list) (l : Word_spec.word list) : {ok : unit | Chain_spec.put_weathers n l === (match n with [] -> l | w :: r -> Word_spec.Word (Some w.Chain_spec.given_at) :: Chain_spec.put_layers w.Chain_spec.layers (Chain_spec.put_weathers r l))} = Chain_spec.put_weathers_def n l
let (chain_spec_put_trees @ total) (c : Chain_spec.chain) : {ok : unit | Chain_spec.put_trees c === (Word_spec.Word (Some (Asked_spec.many c.Chain_spec.stored)) :: Sheet_spec.put_trees c.Chain_spec.stored [])} = Chain_spec.put_trees_def c
let (chain_spec_put_lists @ total) (c : Chain_spec.chain) : {ok : unit | Chain_spec.put_lists c === (Word_spec.Word (Some (Asked_spec.many c.Chain_spec.scenes)) :: Chain_spec.put_scenes c.Chain_spec.scenes (Word_spec.Word (Some (Asked_spec.many c.Chain_spec.weathers)) :: Chain_spec.put_weathers c.Chain_spec.weathers (Chain_spec.put_trees c)))} = Chain_spec.put_lists_def c
let (chain_spec_chain_words @ total) (c : Chain_spec.chain) : {ok : unit | Chain_spec.chain_words c === (Word_spec.Word (Some c.Chain_spec.way) :: Word_spec.Word (Some c.Chain_spec.w2) :: Word_spec.Word (Some c.Chain_spec.w3) :: Word_spec.Word (Some c.Chain_spec.w4) :: Word_spec.Word (Some c.Chain_spec.w5) :: Word_spec.Word (Some c.Chain_spec.how) :: Word_spec.Word (Some c.Chain_spec.to_right) :: Word_spec.Word (Some c.Chain_spec.upward) :: Asked_spec.flag_word c.Chain_spec.leave :: Word_spec.Word (Some c.Chain_spec.scale.Asked_spec.a) :: Word_spec.Word (Some c.Chain_spec.scale.Asked_spec.b) :: Word_spec.Word (Some c.Chain_spec.side) :: Chain_spec.put_lists c)} = Chain_spec.chain_words_def c
let (chain_spec_layers_even @ total) (l : Asked_spec.four list list) : {ok : unit | Chain_spec.layers_even l === (match l with [] -> true | v :: r -> Asked_spec.many v = 17Z && Chain_spec.layers_even r)} = Chain_spec.layers_even_def l
let (chain_spec_weathers_even @ total) (n : t) (l : Chain_spec.weather list) : {ok : unit | Chain_spec.weathers_even n l === (match l with [] -> true | w :: r -> Asked_spec.many w.Chain_spec.layers = n && Chain_spec.layers_even w.Chain_spec.layers && Chain_spec.weathers_even n r)} = Chain_spec.weathers_even_def n l
let (chain_spec_has_room @ total) (c : Chain_spec.chain) : {ok : unit | Chain_spec.has_room c === (Chain_spec.weathers_even (c.Chain_spec.side * c.Chain_spec.side) c.Chain_spec.weathers && Sheet_spec.all_given c.Chain_spec.stored)} = Chain_spec.has_room_def c
let (chain_spec_take_scenes @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Chain_spec.take_scenes n l === (if n = 0Z then Some { Chain_spec.scenes_ = []; behind_scenes = l } else match l with | Word_spec.Word (Some at) :: Word_spec.Word n1 :: Word_spec.Word n2 :: Word_spec.Word n3 :: Word_spec.Word n4 :: Word_spec.Word n5 :: Word_spec.Word n6 :: Word_spec.Word n7 :: Word_spec.Word n8 :: r -> (match Chain_spec.take_scenes (n - 1Z) r with Some g -> Some { Chain_spec.scenes_ = { Chain_spec.at; n1; n2; n3; n4; n5; n6; n7; n8 } :: g.Chain_spec.scenes_; behind_scenes = g.Chain_spec.behind_scenes } | None -> None) | _ -> None)} = Chain_spec.take_scenes_def n l
let (chain_spec_take_layers @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Chain_spec.take_layers n l === (if n <= 0Z then (if n = 0Z then Some { Chain_spec.layers_ = []; behind_layers = l } else None) else match Asked_spec.take_fours [] 17Z l with | Some f -> (match Chain_spec.take_layers (n - 1Z) f.Asked_spec.behind_fours with Some g -> Some { Chain_spec.layers_ = f.Asked_spec.fours_ :: g.Chain_spec.layers_; behind_layers = g.Chain_spec.behind_layers } | None -> None) | None -> None)} = Chain_spec.take_layers_def n l
let (chain_spec_take_weathers @ total) (m : t) (n : t) (l : Word_spec.word list) : {ok : unit | Chain_spec.take_weathers m n l === (if n <= 0Z then (if n = 0Z then Some { Chain_spec.weathers_ = []; behind_weathers = l } else None) else match l with | Word_spec.Word (Some given_at) :: r -> (match Chain_spec.take_layers m r with | Some f -> (match Chain_spec.take_weathers m (n - 1Z) f.Chain_spec.behind_layers with Some g -> Some { Chain_spec.weathers_ = { Chain_spec.given_at; layers = f.Chain_spec.layers_ } :: g.Chain_spec.weathers_; behind_weathers = g.Chain_spec.behind_weathers } | None -> None) | None -> None) | _ -> None)} = Chain_spec.take_weathers_def m n l
let (chain_spec_trees_in @ total) (l : Word_spec.word list) : {ok : unit | Chain_spec.trees_in l === (match l with Word_spec.Word (Some n) :: r -> (match Sheet_spec.take_trees [] n r with Some g -> (match g.Sheet_spec.behind_trees with [] -> Some g.Sheet_spec.trees_ | _ :: _ -> None) | None -> None) | _ -> None)} = Chain_spec.trees_in_def l
let (chain_spec_lists_in @ total) (c : Chain_spec.chain) (l : Word_spec.word list) : {ok : unit | Chain_spec.lists_in c l === (match l with | Word_spec.Word (Some n) :: r -> (match Chain_spec.take_scenes n r with | Some s -> (match s.Chain_spec.behind_scenes with | Word_spec.Word (Some n) :: r -> (match Chain_spec.take_weathers (c.Chain_spec.side * c.Chain_spec.side) n r with | Some w -> (match Chain_spec.trees_in w.Chain_spec.behind_weathers with Some stored -> Some { c with Chain_spec.scenes = s.Chain_spec.scenes_; weathers = w.Chain_spec.weathers_; stored } | None -> None) | None -> None) | _ -> None) | None -> None) | _ -> None)} = Chain_spec.lists_in_def c l
let (chain_spec_chain_in @ total) (l : Word_spec.word list) : {ok : unit | Chain_spec.chain_in l === (match l with | Word_spec.Word (Some way) :: Word_spec.Word (Some w2) :: Word_spec.Word (Some w3) :: Word_spec.Word (Some w4) :: Word_spec.Word (Some w5) :: Word_spec.Word (Some how) :: Word_spec.Word (Some to_right) :: Word_spec.Word (Some upward) :: e :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some side) :: r -> (match Asked_spec.flag_in e with Some leave -> Chain_spec.lists_in { Chain_spec.way; w2; w3; w4; w5; how; to_right; upward; leave; scale = { Asked_spec.a; b }; side; scenes = []; weathers = []; stored = [] } r | None -> None) | _ -> None)} = Chain_spec.chain_in_def l
let (seat_laws_scene_at @ total) (i : t) (l : Chain_spec.scene list) : {ok : unit | Seat_laws.scene_at i l === (match l with [] -> None | s :: r -> if i = 0Z then Some s else Seat_laws.scene_at (i - 1Z) r)} = Seat_laws.scene_at_def i l
let (seat_laws_weather_at @ total) (i : t) (l : Chain_spec.weather list) : {ok : unit | Seat_laws.weather_at i l === (match l with [] -> None | w :: r -> if i = 0Z then Some w else Seat_laws.weather_at (i - 1Z) r)} = Seat_laws.weather_at_def i l
let (seat_laws_cell_place @ total) (is_right : bool) (is_upper : bool) : {ok : unit | Seat_laws.cell_place is_right is_upper === ((if is_upper then 2Z else 0Z) + (if is_right then 1Z else 0Z))} = Seat_laws.cell_place_def is_right is_upper
let (seat_laws_weathers_from @ total) (c : Chain_spec.chain) : {ok : unit | Seat_laws.weathers_from c === (14Z + 9Z * Asked_spec.many c.Chain_spec.scenes)} = Seat_laws.weathers_from_def c
let (seat_laws_image_long @ total) (c : Chain_spec.chain) : {ok : unit | Seat_laws.image_long c === (1Z + 68Z * (c.Chain_spec.side * c.Chain_spec.side))} = Seat_laws.image_long_def c
let (seat_laws_trees_from @ total) (c : Chain_spec.chain) : {ok : unit | Seat_laws.trees_from c === (Seat_laws.weathers_from c + Seat_laws.image_long c * Asked_spec.many c.Chain_spec.weathers)} = Seat_laws.trees_from_def c
let (chain_laws_first_layers @ total) (l : Chain_spec.weather list) : {ok : unit | Chain_laws.first_layers l === (match l with [] -> [] | w :: r -> { Asked_spec.taken = w.Chain_spec.given_at; quantities = Plain_scene.layer_said 0Z w.Chain_spec.layers } :: Chain_laws.first_layers r)} = Chain_laws.first_layers_def l
let (chain_laws_alone @ total) (c : Chain_spec.chain) (trees : Asked_spec.tree list) (s : Chain_spec.scene) : {ok : unit | Chain_laws.alone c trees s === ({ Asked_spec.leave = c.Chain_spec.leave; scale = c.Chain_spec.scale; time = s.Chain_spec.at; place = { Asked_spec.left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z }; zones = [ 1Z ]; images = Chain_laws.first_layers c.Chain_spec.weathers; forests = [ { Asked_spec.zone = 1Z; trees } ]; pixels = [ Plain_scene.seen_at c s ] })} = Chain_laws.alone_def c trees s
let (chain_laws_alike @ total) (a : Forest_spec.held) (b : Forest_spec.held) : {ok : unit | Chain_laws.alike a b === (a.Forest_spec.count = b.Forest_spec.count && (a.Forest_spec.count = 0Z || a.Forest_spec.total = b.Forest_spec.total))} = Chain_laws.alike_def a b
let (chain_laws_is_unread @ total) (g : Sheet_spec.given) : {ok : unit | Chain_laws.is_unread g === (match g with Sheet_spec.Listed _ -> false | Sheet_spec.Stored w -> (match Stored_spec.nodes_said w with Some _ -> false | None -> true))} = Chain_laws.is_unread_def g
let (chain_laws_some_unread @ total) (l : Sheet_spec.given list) : {ok : unit | Chain_laws.some_unread l === (match l with [] -> false | g :: r -> Chain_laws.is_unread g || Chain_laws.some_unread r)} = Chain_laws.some_unread_def l
let (expect_laws_far @ total) (w : Chain_spec.weather) (l : Chain_spec.scene list) : {ok : unit | Expect_laws.far w l === (match l with [] -> true | s :: r -> not (Plain_forest.in_day s.Chain_spec.at w.Chain_spec.given_at) && Expect_laws.far w r)} = Expect_laws.far_def w l
let (expect_laws_put_in @ total) (i : t) (w : Chain_spec.weather) (l : Chain_spec.weather list) : {ok : unit | Expect_laws.put_in i w l === (match l with [] -> [ w ] | v :: r -> if i <= 0Z then w :: l else v :: Expect_laws.put_in (i - 1Z) w r)} = Expect_laws.put_in_def i w l
let (expect_laws_with_weather @ total) (c : Chain_spec.chain) (l : Chain_spec.weather list) : {ok : unit | Expect_laws.with_weather c l === ({ c with Chain_spec.weathers = l })} = Expect_laws.with_weather_def c l
let (expect_laws_leaving @ total) (c : Chain_spec.chain) : {ok : unit | Expect_laws.leaving c === ({ c with Chain_spec.leave = true })} = Expect_laws.leaving_def c
let (expect_laws_leaves_within @ total) (low : t) (high : t) (l : Asked_spec.node list) : {ok : unit | Expect_laws.leaves_within low high l === (match l with [] -> true | v :: r -> Expect_laws.leaves_within low high r && (match v with Asked_spec.Leaf n -> low <= n && n <= high | Asked_spec.Split _ -> true))} = Expect_laws.leaves_within_def low high l
let (expect_laws_trees_within @ total) (low : t) (high : t) (l : Asked_spec.tree list) : {ok : unit | Expect_laws.trees_within low high l === (match l with [] -> true | v :: r -> Expect_laws.trees_within low high r && Expect_laws.leaves_within low high v.Asked_spec.nodes)} = Expect_laws.trees_within_def low high l
let (expect_laws_scene_at @ total) (i : t) (l : Chain_spec.scene list) : {ok : unit | Expect_laws.scene_at i l === (match l with [] -> None | s :: r -> if i <= 0Z then Some s else Expect_laws.scene_at (i - 1Z) r)} = Expect_laws.scene_at_def i l
let (order_laws_one_there @ total) (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : Chain_spec.weather) : {ok : unit | Order_laws.one_there j k is_right is_upper w === (match Plain_scene.number_said j k is_right is_upper w with Some _ -> 1Z | None -> 0Z)} = Order_laws.one_there_def j k is_right is_upper w
let (order_laws_one_adds @ total) (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : Chain_spec.weather) : {ok : unit | Order_laws.one_adds j k is_right is_upper w === (match Plain_scene.number_said j k is_right is_upper w with Some v -> v | None -> 0Z)} = Order_laws.one_adds_def j k is_right is_upper w
let (order_laws_image_known @ total) (k : t) (is_right : bool) (is_upper : bool) (w : Chain_spec.weather) (j : t) (n : t) : {ok : unit | Order_laws.image_known k is_right is_upper w j n === (if n <= j then 0Z else Order_laws.one_there j k is_right is_upper w + Order_laws.image_known k is_right is_upper w (j + 1Z) n)} = Order_laws.image_known_def k is_right is_upper w j n
let (order_laws_image_adds @ total) (k : t) (is_right : bool) (is_upper : bool) (w : Chain_spec.weather) (j : t) (n : t) : {ok : unit | Order_laws.image_adds k is_right is_upper w j n === (if n <= j then 0Z else Order_laws.one_adds j k is_right is_upper w + Order_laws.image_adds k is_right is_upper w (j + 1Z) n)} = Order_laws.image_adds_def k is_right is_upper w j n
let (order_laws_images_told @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (l : Chain_spec.weather list) : {ok : unit | Order_laws.images_told time k is_right is_upper n l === (match l with | [] -> [] | w :: r -> let m = Order_laws.images_told time k is_right is_upper n r in if Plain_forest.in_day time w.Chain_spec.given_at then { Plain_forest.heavy = 1Z; adds = Order_laws.image_adds k is_right is_upper w 0Z n; known = Order_laws.image_known k is_right is_upper w 0Z n } :: m else m)} = Order_laws.images_told_def time k is_right is_upper n l
let (order_laws_other_corner @ total) (c : Chain_spec.chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) : {ok : unit | Order_laws.other_corner c time k is_right is_upper === (let l = Order_laws.images_told time k is_right is_upper (c.Chain_spec.side * c.Chain_spec.side) c.Chain_spec.weathers in { Plain_forest.heavy = (Plain_scene.corner c time k is_right is_upper).Plain_forest.heavy; adds = Plain_forest.excess 0Z l; known = Plain_scene.members_known l * Plain_forest.unders l })} = Order_laws.other_corner_def c time k is_right is_upper
let (order_laws_days_in @ total) (time : t) (l : Chain_spec.weather list) : {ok : unit | Order_laws.days_in time l === (match l with [] -> 0Z | w :: r -> Order_laws.days_in time r + (if Plain_forest.in_day time w.Chain_spec.given_at then 1Z else 0Z))} = Order_laws.days_in_def time l
let (order_laws_steady @ total) (c : Chain_spec.chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) (r : Chain_spec.weather list) : {ok : unit | Order_laws.steady c time k is_right is_upper j n r === (n <= j || (Plain_scene.known_days time j k is_right is_upper r = (if Plain_scene.known_days time j k is_right is_upper c.Chain_spec.weathers = 0Z then 0Z else Order_laws.days_in time r) && Order_laws.steady c time k is_right is_upper (j + 1Z) n r))} = Order_laws.steady_def c time k is_right is_upper j n r
let (order_laws_all_of @ total) (m : t) (l : Plain_forest.part list) : {ok : unit | Order_laws.all_of m l === (match l with [] -> true | p :: r -> p.Plain_forest.heavy = 1Z && (p.Plain_forest.known = m || p.Plain_forest.known = 0Z) && (p.Plain_forest.known <> 0Z || p.Plain_forest.adds = 0Z) && Order_laws.all_of m r)} = Order_laws.all_of_def m l
let (order_laws_added @ total) (l : Plain_forest.part list) : {ok : unit | Order_laws.added l === (match l with [] -> 0Z | p :: r -> p.Plain_forest.adds + Order_laws.added r)} = Order_laws.added_def l
let (order_laws_totals @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : Chain_spec.weather list) (j : t) (n : t) : {ok : unit | Order_laws.totals time k is_right is_upper l j n === (if n <= j then 0Z else Plain_scene.total_days time j k is_right is_upper l + Order_laws.totals time k is_right is_upper l (j + 1Z) n)} = Order_laws.totals_def time k is_right is_upper l j n
END
cat > $out/month/letters.ml <<'END'
let (at_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (line_end_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.line_end b i === (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_spec.chars b i stop === (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (lines_from_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.lines_from b i === (if 0 <= i && i < Iarray.length b then begin
      let e : int = Text_spec.line_end b i in
      Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then Text_spec.lines_from b (e + 1) else [])
      end else [])} = Text_spec.lines_from_def b i
let (blank_is @ total) (c : int) : {ok : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (cut_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (is_digit_is @ total) (c : int) : {ok : unit | Text_spec.is_digit c === (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_is @ total) (c : int) : {ok : unit | Text_spec.digit c === (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (digits_from_is @ total) (v : Bigint.t) (w : Text_spec.text) : {ok : unit | Text_spec.digits_from v w === (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else None)} = Text_spec.digits_from_def v w
let (number_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.number_in w === (match w with
      | [] -> None
      | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_in_def w
let (word_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.word_in w === (match w with [ 77 ] -> Word_spec.Word None | _ -> (match Text_spec.number_in w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd))} = Text_spec.word_in_def w
let (words_of_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.words_of l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_spec.words_of later | _ -> Text_spec.word_in w :: Text_spec.words_of later))} = Text_spec.words_of_def l
let (last_digit_is @ total) (v : Bigint.t) : {ok : unit | Text_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (digits_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.digits v rest === (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} = Text_spec.digits_def v rest
let (written_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (value_text_is @ total) (v : Bigint.t option) (rest : Text_spec.text) : {ok : unit | Text_spec.value_text v rest === (match v with None -> 77 :: rest | Some v -> Text_spec.written v rest)} = Text_spec.value_text_def v rest
let (line_text_is @ total) (l : Bigint.t option list) : {ok : unit | Text_spec.line_text l === (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.value_text v [ 10 ] | _ -> Text_spec.value_text v (32 :: Text_spec.line_text later)))} = Text_spec.line_text_def l
let (answer_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.answer_line t === (Text_spec.line_text (Question_spec.reply (Text_spec.words_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (answers_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.answers l === (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (output_is @ total) (b : Text_spec.characters) : {ok : unit | Text_spec.output b === (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (sort_of_is @ total) (c : int) : {ok : unit | Text_laws.sort_of c === (match c with
      | 32 | 9 | 13 -> Text_laws.Between | 10 -> Feed | 45 -> Text_laws.Minus
      | 48 -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z
      | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {ok : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (glued_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_is @ total) (b : Text_spec.characters) : {ok : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {ok : unit | Text_laws.cut_into b l === ((Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
let (solid_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_is @ total) (t : Text_spec.text) (w : Text_spec.text) : {ok : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_is @ total) (t : Text_spec.text) (l : Text_spec.text list) : {ok : unit | Text_laws.is_cut t l === (match l with
      | [] -> false
      | w :: more ->
      Text_laws.solid w
      && (match Text_laws.after t w with
      | None -> false
      | Some [] -> (match more with [] -> true | _ -> false)
      | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (value_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.value w === (match w with
      | [] -> Some 0Z
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.stands_for w === (match w with
      | [] -> None
      | [ _ ] -> Text_laws.value w
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (is_letter_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.is_letter w === (match w with c :: later -> c = 77 && (match later with [] -> true | _ -> false) | [] -> false)} = Text_laws.is_letter_def w
let (meaning_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.meaning w === (if Text_laws.is_letter w then Word_spec.Word None else match Text_laws.stands_for w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd)} = Text_laws.meaning_def w
let (said_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.said l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.said later | _ -> Text_laws.meaning w :: Text_laws.said later))} = Text_laws.said_def l
let (spoken_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.spoken l === (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.value_text v [] | _ -> Text_spec.value_text v (32 :: Text_laws.spoken later)))} = Text_laws.spoken_def l
let (whole_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.whole l === (match l with [] -> [] | v :: later -> Word_spec.Word v :: Text_laws.whole later)} = Text_laws.whole_def l
let (neat_is @ total) (place : int) (t : Text_spec.text) : {ok : unit | Text_laws.neat place t === (match t with
      | [ 10 ] -> 2 <= place
      | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest
      | 45 :: rest -> place = 0 && Text_laws.neat 1 rest
      | 77 :: rest -> place = 0 && Text_laws.neat 4 rest
      | 48 :: rest -> place <> 1 && place <> 3 && place <> 4 && Text_laws.neat (if place = 0 then 3 else 2) rest
      | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && place <> 4 && Text_laws.neat 2 rest
      | _ -> false)} = Text_laws.neat_def place t
let (bare_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (is_line_of_is @ total) (l : Bigint.t option list) (out : Text_spec.text) : {ok : unit | Text_laws.is_line_of l out === ((Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
let (kept_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Word_spec.Word v -> v :: Whole_laws.kept later | Word_spec.Odd -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_there_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Word_spec.Word _ -> Whole_laws.all_there later | Word_spec.Odd -> false))} = Whole_laws.all_there_def l
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {ok : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Text_laws.said (Text_spec.cut (Text_laws.bare out)) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there a && Rule_plain.right l (Whole_laws.kept a)))} = Whole_laws.line_right_def t out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
let (stored_spec_cut_on @ total) (c : int) (word : Stored_spec.signs) (front : Stored_spec.signs list) (w : Stored_spec.signs) : {ok : unit | Stored_spec.cut_on c word front w === (match w with [] -> Asked_spec.onto word [] :: front | d :: r -> if d = c then Stored_spec.cut_on c [] (Asked_spec.onto word [] :: front) r else Stored_spec.cut_on c (d :: word) front r)} = Stored_spec.cut_on_def c word front w
let (stored_spec_numeral @ total) (c : int) : {ok : unit | Stored_spec.numeral c === (Bigint.of_int (c - 48))} = Stored_spec.numeral_def c
let (stored_spec_is @ total) (c : int) (d : int) : {ok : unit | Stored_spec.is c d === (c = d)} = Stored_spec.is_def c d
let (stored_spec_is_numeral @ total) (c : int) : {ok : unit | Stored_spec.is_numeral c === (48 <= c && c <= 57)} = Stored_spec.is_numeral_def c
let (stored_spec_same_text @ total) (v : Stored_spec.signs) (w : Stored_spec.signs) : {ok : unit | Stored_spec.same_text v w === (match v, w with [], [] -> true | c :: v, d :: w -> c = d && Stored_spec.same_text v w | _ -> false)} = Stored_spec.same_text_def v w
END
cat > $out/month/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
(* A question with [n] scenes, [m] weather images, a corner of side x side numbers and [k] trees that is not refused, for each of these that the rule allows, any
   scale, and any tree that is not refused. *)
open Bigint
open Asked_spec
open Chain_spec
open Plain_range

let[@def] rec copies (n : t) (v : ('a : immutable_data)) : 'a list = if n <= 0Z then [] else v :: copies (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let rec (copied @ total) (n : {n : t | 0Z <= n}) (v : ('a : immutable_data)) : {u : unit | amount_of (copies n v) = n && Asked_spec.many (copies n v) = n} =
  copies_def n v; amount_of_def (copies n v); Range_laws.amount_is (copies n v); if n = 0Z then () else copied (n - 1Z) v
[@@decreases n]
let[@def] some_four (v : t option) : four = { lower_left = v; lower_right = v; upper_left = v; upper_right = v }
let[@def] some_scene (v : t option) : scene = { at = 0Z; n1 = v; n2 = v; n3 = v; n4 = v; n5 = v; n6 = v; n7 = v; n8 = v }
let[@def] fits (v : t option) (low : t) (high : t) : bool = match v with None -> true | Some v -> low <= v && v <= high
let rec (fours_fit @ total) (n : t) (v : {v : t option | fits v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z}) : {u : unit | not (bad_fours (copies n (some_four v)))} =
  let f = some_four v in let l = copies n f in copies_def n f; some_four_def v; bad_fours_def l; fits_def v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z; bad_measure_def v; off_known_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z;
  (match v with Some v -> off_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z | None -> ()); if n <= 0Z then () else fours_fit (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let rec (layers_fit @ total) (n : t) (v : {v : t option | fits v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z}) : {u : unit | let l = copies n (copies 17Z (some_four v)) in layers_even l && not (Plain_month.odd_layers l)} =
  let f = copies 17Z (some_four v) in let l = copies n f in copies_def n f; layers_even_def l; Plain_month.odd_layers_def l; copied 17Z (some_four v); fours_fit 17Z v; if n <= 0Z then () else layers_fit (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
(* Weather images one after the other from time [at] on. *)
let[@def] rec images_from (at : t) (m : t) (layers : four list list) : weather list = if m <= 0Z then [] else { given_at = at; layers } :: images_from (at + 1Z) (m - 1Z) layers
[@@decreases if m <= 0Z then 0Z else m]
let rec (images_fit @ total) (at : {at : t | 0Z <= at}) (m : {m : t | 0Z <= m && at + m <= 1_000_000Z}) (n : {n : t | 0Z <= n}) (v : {v : t option | fits v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z}) :
    {u : unit | let l = images_from at m (copies n (copies 17Z (some_four v))) in weathers_even n l && not (Plain_month.odd_numbers l) && not (Plain_month.odd_weather l) && amount_of l = m && (match l with w :: _ -> w.given_at = at | [] -> true)} =
  let f = copies n (copies 17Z (some_four v)) in let l = images_from at m f in images_from_def at m f; weathers_even_def n l; Plain_month.odd_numbers_def l; Plain_month.odd_weather_def l; amount_of_def l; Plain_month.odd_moment_def at; Plain.outside_def 0Z at 10_000_000_000_000Z;
  copied n (copies 17Z (some_four v)); layers_fit n v; if m <= 0Z then () else images_fit (at + 1Z) (m - 1Z) n v
[@@decreases m]
let rec (scenes_fit @ total) (c : chain) (n : t) (v : {v : t option | fits v 0Z 65_535Z}) : {u : unit | let l = copies n (some_scene v) in not (bad_scene (Plain_month.all_seen_at c l)) && not (Plain_month.odd_scene l)} =
  let s = some_scene v in let l = copies n s in copies_def n s; some_scene_def v; let p = Plain_month.all_seen_at c l in Plain_month.all_seen_at_def c l; bad_scene_def p; Plain_month.odd_scene_def l; Plain_scene.seen_at_def c s; Plain_month.odd_moment_def 0Z; Plain.outside_def 0Z 0Z 10_000_000_000_000Z;
  fits_def v 0Z 65_535Z; bad_stored_def v; off_known_def 0Z v 65_535Z; (match v with Some v -> off_def 0Z v 65_535Z | None -> ()); if n <= 0Z then () else scenes_fit c (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let rec (trees_fit @ total) (k : t) (v : {v : tree | not (bad_tree v)}) : {u : unit | let l = copies k (Sheet_spec.Listed v) in Sheet_spec.all_given l && Sheet_spec.trees_of l === copies k v && not (bad_trees (copies k v))} =
  let g = Sheet_spec.Listed v in let l = copies k g in copies_def k g; copies_def k v; Sheet_spec.all_given_def l; Sheet_spec.is_given_def g; Sheet_spec.trees_of_def l; Sheet_spec.tree_of_def g; bad_trees_def (copies k v); if k <= 0Z then () else trees_fit (k - 1Z) v
[@@decreases if k <= 0Z then 0Z else k]
let[@def] sample (leave : bool) (scale : scale) (side : t) (n : t) (m : t) (k : t) (v : tree) (b : t option) (x : t option) : chain =
  { way = 0Z; w2 = 0Z; w3 = 31Z; w4 = 0Z; w5 = 0Z; how = 0Z; to_right = 0Z; upward = 1_000_000_000Z; leave; scale; side; scenes = copies n (some_scene b); weathers = images_from 0Z m (copies (side * side) (copies 17Z (some_four x))); stored = copies k (Sheet_spec.Listed v) }
let (met_asked @ total) (leave : bool) (scale : {s : scale | not (bad_scale s)}) (side : {s : t | 1Z <= s && s <= 4Z}) (n : {n : t | 0Z <= n && n <= 400Z}) (m : {m : t | 0Z <= m && m <= 5_000Z}) (k : {k : t | 1Z <= k && k <= 1_000Z}) (v : {v : tree | not (bad_tree v)})
    (b : {b : t option | fits b 0Z 65_535Z}) (x : {x : t option | fits x (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z}) : {u : unit | let c = sample leave scale side n m k v b x in has_room c && Scene_laws.is_well c && Means_spec.refusal c (Sheet_spec.trees_of c.stored) = 0Z} =
  let c = sample leave scale side n m k v b x in sample_def leave scale side n m k v b x; let _ : {u : unit | 0Z <= side * side} = () in has_room_def c; Scene_laws.is_well_def c; images_fit 0Z m (side * side) x; scenes_fit c n b; trees_fit k v; copied n (some_scene b); copied k v;
  let trees = Sheet_spec.trees_of c.stored in Means_laws.refusal_is c trees; let l = Plain_month.month_checks c trees in Plain_month.month_checks_def c trees; Plain_month.odd_trees_def trees; Plain.outside_def 1Z k 1_000Z; Plain.outside_def 1Z side 4Z; Plain.outside_def 0Z 0Z 1_000_000_000Z;
  Plain.outside_def 0Z 1_000_000_000Z 1_000_000_000Z; let open Common_plain in first_reason_def l;
  (match l with _ :: l -> first_reason_def l; (match l with _ :: l -> first_reason_def l; (match l with _ :: l -> first_reason_def l; (match l with _ :: l -> first_reason_def l; (match l with _ :: l -> first_reason_def l; (match l with _ :: l -> first_reason_def l; (match l with _ :: l -> first_reason_def l
    | [] -> ()) | [] -> ()) | [] -> ()) | [] -> ()) | [] -> ()) | [] -> ()) | [] -> ())
(* A scene, a weather image and a text that says no tree, for the laws that ask for one. *)
let (met_seats @ total) (s : scene) (w : weather) : {u : unit | Seat_laws.scene_at 0Z [ s ] === Some s && Seat_laws.weather_at 0Z [ w ] === Some w} = Seat_laws.scene_at_def 0Z [ s ]; Seat_laws.weather_at_def 0Z [ w ]
let rec (one_steady @ total) (c : {c : chain | match c.weathers with [ _ ] -> true | _ -> false}) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) : {u : unit | Order_laws.steady c time k is_right is_upper j n c.weathers} =
  Order_laws.steady_def c time k is_right is_upper j n c.weathers; Plain_scene.known_days_def time j k is_right is_upper c.weathers; Plain_scene.known_days_def time j k is_right is_upper []; Order_laws.days_in_def time c.weathers; Order_laws.days_in_def time [];
  if n <= j then () else one_steady c time k is_right is_upper (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let (met_unread @ total) (u : unit) : {u : unit | Chain_laws.some_unread [ Sheet_spec.Stored [] ]} =
  let g = Sheet_spec.Stored [] in Chain_laws.some_unread_def [ g ]; Chain_laws.is_unread_def g; let open Stored_spec in nodes_said_def []; cut_on_def 10 [] [] []; onto_def [] ([] : signs);
  many_def ([] : signs list); many_from_def 0Z ([] : signs list); nodes_from_def (-1Z) [] [] []
let[@def] some_nodes (feature : t) (limit : t) (m : t) (n : t) : node list = [ Split { feature; limit; at_most = 1Z; beyond = 2Z }; Leaf m; Leaf n ]
let[@def] some_tree (feature : t) (limit : t) (m : t) (n : t) : tree = { nodes = some_nodes feature limit m n }
let[@def] is_node (feature : t) (limit : t) (m : t) (n : t) : bool = 0Z <= feature && feature <= 25Z && fits (Some limit) (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z && fits (Some m) (-1_000_000_000Z) 1_000_000_000Z && fits (Some n) (-1_000_000_000Z) 1_000_000_000Z
let (tree_fits @ total) (feature : t) (limit : t) (m : t) (n : {n : t | is_node feature limit m n}) : {u : unit | not (bad_tree (some_tree feature limit m n))} =
  is_node_def feature limit m n; fits_def (Some limit) (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z; fits_def (Some m) (-1_000_000_000Z) 1_000_000_000Z; fits_def (Some n) (-1_000_000_000Z) 1_000_000_000Z;
  let v = some_tree feature limit m n in let l = some_nodes feature limit m n in some_tree_def feature limit m n; some_nodes_def feature limit m n; bad_tree_def v; amount_of_def l; let s = Split { feature; limit; at_most = 1Z; beyond = 2Z } in
  amount_of_def [ Leaf m; Leaf n ]; amount_of_def [ Leaf n ]; amount_of_def ([] : node list); off_def 1Z 3Z 100_000Z; bad_nodes_def 3Z 0Z l; bad_nodes_def 3Z 1Z [ Leaf m; Leaf n ]; bad_nodes_def 3Z 2Z [ Leaf n ]; bad_nodes_def 3Z 3Z [];
  bad_node_def 3Z 0Z s; bad_node_def 3Z 1Z (Leaf m); bad_node_def 3Z 2Z (Leaf n); off_def 0Z feature 25Z; off_def (-1_000_000_000_000_000_000Z) limit 1_000_000_000_000_000_000Z; bad_way_def 3Z 0Z 1Z; bad_way_def 3Z 0Z 2Z;
  off_def (-1_000_000_000Z) m 1_000_000_000Z; off_def (-1_000_000_000Z) n 1_000_000_000Z;
  some_misnamed_def 2Z l; some_misnamed_def 1Z l; some_misnamed_def 0Z l; times_named_def 2Z l; times_named_def 1Z l; times_named_def 2Z [ Leaf m; Leaf n ]; times_named_def 1Z [ Leaf m; Leaf n ]; times_named_def 2Z [ Leaf n ]; times_named_def 1Z [ Leaf n ];
  times_named_def 2Z []; times_named_def 1Z []

let (met_one @ total) (u : unit) : {w : Stored_spec.signs | w === [ 49 ] && Stored_spec.is_loose w && Stored_spec.is_loose_signed w && Stored_spec.decimal 6Z w === Some 1_000_000Z && Stored_spec.decimal 9Z w === Some 1_000_000_000Z} =
  let w : Stored_spec.signs = [ 49 ] in let open Stored_spec in is_loose_def w; loose_from_def false false w; loose_from_def true false []; is_numeral_def 49; numeral_def 49; is_def 49 45; is_loose_signed_def w; decimal_def 6Z w; decimal_def 9Z w; unsigned_def 6Z w; unsigned_def 9Z w; starts_with_digit_def w;
  before_point_def 6Z 0Z w; before_point_def 9Z 0Z w; before_point_def 6Z 1Z []; before_point_def 9Z 1Z []; tens_def 0Z; tens_def 1Z; tens_def 2Z; tens_def 3Z; tens_def 4Z; tens_def 5Z; tens_def 6Z; tens_def 7Z; tens_def 8Z; tens_def 9Z; w
let (met_picture @ total) (u : unit) : {p : Plain_stored.picture | Plain_stored.is_picture p && p.Plain_stored.tree === Plain_stored.End { Plain_stored.end_unused = { Plain_stored.size = [ 49 ]; error = [ 49 ] }; leaf = [ 49 ] }} =
  let w = met_one () in let i : Stored_spec.signs = [ 40; 49; 41 ] in let open Stored_spec in let n = { Plain_stored.size = w; error = w } in let d = Plain_stored.End { Plain_stored.end_unused = n; leaf = w } in
  is_bracketed_def i; is_def 40 40; is_def 41 41; onto_def [ 49; 41 ] ([] : signs); onto_def [ 41 ] [ 49 ]; onto_def [] [ 41; 49 ]; let p = { Plain_stored.image = i; tree = d } in Plain_stored.is_unused_def n; Plain_stored.is_drawn_def d; Plain_stored.is_picture_def p; p
let (met_fork @ total) (low : {d : Plain_stored.drawn | Plain_stored.is_drawn d}) (high : {d : Plain_stored.drawn | Plain_stored.is_drawn d}) :
    {d : Plain_stored.drawn | Plain_stored.is_drawn d && (match d with Plain_stored.Fork (_, x, y) -> x === low && y === high | Plain_stored.End _ -> false)} =
  let w = met_one () in let asks : Stored_spec.signs = [ 77; 83; 65; 86; 73 ] in let n = { Plain_stored.size = w; error = w } in let f = { Plain_stored.unused = n; mean = w; asks; at_limit = w } in let d = Plain_stored.Fork (f, low, high) in let open Stored_spec in
  feature_of_def asks; names_def (); (match names () with [] -> () | _ :: _ -> place_among_def 0Z (names ()) asks); Word_laws.same_is asks asks; let free (c : int) (r : {r : signs | is_word r}) : {u : unit | c === 32 || c === 10 || is_word (c :: r)} = is_word_def (c :: r); is_def c 32; is_def c 10 in
  is_word_def []; free 73 []; free 86 [ 73 ]; free 65 [ 86; 73 ]; free 83 [ 65; 86; 73 ]; free 77 [ 83; 65; 86; 73 ]; Plain_stored.is_unused_def n; Plain_stored.is_drawn_def d; d
END
# The same for the program slopes, with what is proved of a slope and of the three steps.
cat > $out/slopes/contract.ml <<'END'
(* The types of the statements below. Each value of them is one of these, and each can be made of any parts: a text is a list of whole numbers of the machine, an
   input is a string of the machine, a word is a number, the mark or neither, and a place is a number. *)
let (text_of @ total) (l : int list) : Text_spec.text = l
let (parts_of_text @ total) (t : Text_spec.text) : int list = t
let (characters_of @ total) (b : char iarray) : Text_spec.characters = b
let (word_of @ total) (v : Bigint.t option option) : {w : Word_spec.word | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd
let (parts_of_word @ total) (w : Word_spec.word) : {v : Bigint.t option option | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match w with Word_spec.Word v -> Some v | Word_spec.Odd -> None
let (place_of @ total) (i : int) : Program.place @ unique = { Program.from = i }
let (sort_is @ total) (s : Text_laws.sort) : bool = match s with Text_laws.Between | Text_laws.Feed | Text_laws.Minus | Text_laws.Digit _ | Text_laws.Other -> true

(* The lines that the program gives, one after the other from a place on until there is none. *)
let rec (given @ total) (s : string) (p : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique) :
    {r : Text_spec.text list | r === Text_spec.answers (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
(* For every input: they are those of the definition, the input can be cut into the lines [l], and one line is given for each of them, which is right by the
   second statement. *)
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) e; Text_spec.output_def b); r
(* No other lines are right, an input can be cut into lines in one way only, and a line into words. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
(* The same without any text: the values of the answer are right for the words of a line, and no others are. *)
let (right_values @ total) (l : Word_spec.word list) : {u : unit | Rule_plain.right l (Question_spec.reply l)} = Rule_laws.reply_is_right l
let (no_other_values @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a}) (b : {b : Bigint.t option list | Rule_plain.right l b}) : {u : unit | a === b} = Rule_laws.one_answer l a b

open Bigint
(* The types of a question. Each value of them is made of any parts. *)
let (cell_of @ total) (own : Bigint.t option) (west : Bigint.t option) (east : Bigint.t option) (south : Bigint.t option) (north : Bigint.t option) (latitude : Bigint.t) (per : Bigint.t) (degree : Bigint.t) (top : Bigint.t) (under : Bigint.t) : Slope_spec.site =
  { Slope_spec.own; west; east; south; north; latitude; per; degree; top; under }
let (turn_of @ total) (asked : bool) (seen : Bigint.t option) (sign : Bigint.t) (bound : Bigint.t) (new_ : Bigint.t) (drops : bool) : Step_plain.turn = { Step_plain.asked; seen; sign; bound; new_; drops }
(* What Lean proves speaks of [decided]. For a question that is not refused its numbers meet the premises there, and with five heights the slope of the definition is what comes out: 1 or 0,
   and missing with the reason 5 for any other number. *)
let (for_lean @ total) (c : {c : Slope_spec.site | Slope_spec.cell_refusal c = 0Z}) :
    {u : unit | -60_000_000_000Z <= c.Slope_spec.latitude && c.Slope_spec.latitude <= 60_000_000_000Z && 1Z <= c.Slope_spec.per && 1Z <= c.Slope_spec.degree && 1Z <= c.Slope_spec.top && 1Z <= c.Slope_spec.under
      && (match c.Slope_spec.own, c.Slope_spec.west, c.Slope_spec.east, c.Slope_spec.south, c.Slope_spec.north with
          | Some _, Some west, Some east, Some south, Some north ->
            let d = Cosine_spec.decided c.Slope_spec.latitude (east - west) (north - south) c.Slope_spec.per c.Slope_spec.degree c.Slope_spec.top c.Slope_spec.under in let s = Slope_spec.steep_of c in
            if d = 2Z then s.Slope_spec.steep_is === None && s.Slope_spec.why = 5Z else (d = 0Z || d = 1Z) && s.Slope_spec.steep_is === Some d && s.Slope_spec.why = 0Z
          | _ -> let s = Slope_spec.steep_of c in s.Slope_spec.steep_is === None && s.Slope_spec.why = 0Z)} = Cell_laws.for_lean c
(* At 0, 30, 45 and 60 degrees north or south it is always decided, and these are the latitudes that have a fraction. *)
let (exact_there @ total) (f : {f : Bigint.t | f = 0Z || f = 30_000_000_000Z || f = -30_000_000_000Z || f = 45_000_000_000Z || f = -45_000_000_000Z || f = 60_000_000_000Z || f = -60_000_000_000Z}) (x : Bigint.t) (y : Bigint.t) (per : Bigint.t) (degree : Bigint.t) (top : Bigint.t)
    (under : Bigint.t) : {u : unit | Cosine_spec.decided f x y per degree top under <> 2Z && Cosine_spec.low_part f = Cosine_spec.high_part f} =
  Cell_laws.these_four f; Cell_laws.exact_there f x y per degree top under; Cosine_spec.low_part_def f; Cosine_spec.high_part_def f
(* Of the height of the cell itself only matters that it is there. *)
let (own_alone @ total) (c : Slope_spec.site) (v : Bigint.t) (w : Bigint.t) : {u : unit | Slope_spec.steep_of { c with Slope_spec.own = Some v } === Slope_spec.steep_of { c with Slope_spec.own = Some w }} = Cell_laws.own_alone c v w
(* The other side of the equator, west for east, and south for north give the same. *)
let (all_mirrored @ total) (f : Bigint.t) (x : Bigint.t) (y : Bigint.t) (per : Bigint.t) (degree : Bigint.t) (top : Bigint.t) (under : Bigint.t) :
    {u : unit | let d = Cosine_spec.decided f x y per degree top under in Cosine_spec.decided (0Z - f) x y per degree top under = d && Cosine_spec.decided f (0Z - x) y per degree top under = d && Cosine_spec.decided f x (0Z - y) per degree top under = d} =
  Cell_laws.all_mirrored f x y per degree top under
(* What the three steps come to. A missing label stays missing, and one that is neither 5 nor 6 stays. A label 6 becomes 7 when green is below 300,000. A label 5 that is steep is treated like 6, and one that
   is not, or whose slope is missing, becomes 7 when green is below 150,000. A missing green is below nothing. *)
let (steps_come_to @ total) (start : Bigint.t option) (steep : Bigint.t option) (green : Bigint.t option) :
    {u : unit | match Step_spec.steps_answer start [ steep; green ] (Slope_spec.the_steps ()) with
      | [] -> false
      | label :: _ ->
        let below (limit : Bigint.t) = (match green with Some g -> g < limit | None -> false) in
        label === (match start with
          | None -> None
          | Some v -> if v = 6Z || (v = 5Z && (match steep with Some s -> s = 1Z | None -> false)) then Some (if below 300_000Z then 7Z else 6Z) else if v = 5Z then Some (if below 150_000Z then 7Z else 5Z) else start)} =
  Cell_laws.steps_come_to start steep green; Cell_laws.table_def start (match steep with Some v -> v = 1Z | None -> false) green; Cell_laws.below_def green 300_000Z; Cell_laws.below_def green 150_000Z
END
cat > $out/slopes/words.ml <<'END'
open Bigint
let (amount_is @ total) (l : Word_spec.word list) : {ok : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (word_at_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.word_at l i === (match l with [] -> Word_spec.Odd | w :: rest -> if i <= 0Z then w else Plain.word_at rest (i - 1Z))} = Plain.word_at_def l i
let (is_number_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_number l i === (match Plain.word_at l i with Word_spec.Word (Some _) -> true | _ -> false)} = Plain.is_number_def l i
let (is_mark_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_mark l i === (match Plain.word_at l i with Word_spec.Word None -> true | _ -> false)} = Plain.is_mark_def l i
let (number_at_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.number_at l i === (match Plain.word_at l i with Word_spec.Word (Some v) -> v | _ -> 0Z)} = Plain.number_at_def l i
let (outside_is @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain.outside low v high === (v < low || high < v)} = Plain.outside_def low v high
let (bad_argument_is @ total) (l : Word_spec.word list) (i : t) (low : t) (high : t) : {ok : unit | Plain.bad_argument l i low high === (not (Plain.is_number l i) || Plain.outside low (Plain.number_at l i) high)} = Plain.bad_argument_def l i low high
let (size_is @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (out_is @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (gives_is @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (is_none_is @ total) (a : t option list) (o : t) : {ok : unit | Plain.is_none a o === (match Plain.out a o with Some _ -> false | None -> true)} = Plain.is_none_def a o
let (is_figure_is @ total) (a : t option list) (o : t) (reason : t) (v : t) : {ok : unit | Plain.is_figure a o reason v === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then Plain.gives a o v else Plain.is_none a o))} = Plain.is_figure_def a o reason v
let (is_nearest_is @ total) (p : t) (q : t) (r : t) : {ok : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (is_quotient_is @ total) (a : t option list) (o : t) (reason : t) (p : t) (q : t) : {ok : unit | Plain.is_quotient a o reason p q === (Plain.gives a (o + 1Z) reason && (match Plain.out a o with None -> reason <> 0Z | Some r -> reason = 0Z && Plain.is_nearest p q r))} = Plain.is_quotient_def a o reason p q
let (why_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Plain.why l p === (Plain.number_at l (p + 1Z))} = Plain.why_def l p
let (bad_cell_is @ total) (l : Word_spec.word list) (p : t) (low : t) (high : t) : {ok : unit | Plain.bad_cell l p low high === (Plain.bad_argument l (p + 1Z) 0Z 5Z || (if Plain.is_mark l p then Plain.why l p = 0Z else Plain.why l p <> 0Z || Plain.bad_argument l p low high))} = Plain.bad_cell_def l p low high
let (some_bad_is @ total) (l : Word_spec.word list) (p : t) (stop : t) (low : t) (high : t) : {ok : unit | Plain.some_bad l p stop low high === (p < stop && (Plain.bad_cell l p low high || Plain.some_bad l (p + 2Z) stop low high))} = Plain.some_bad_def l p stop low high
let (first_why_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.first_why l p stop === (if stop <= p then 0Z else if Plain.why l p <> 0Z then Plain.why l p else Plain.first_why l (p + 2Z) stop)} = Plain.first_why_def l p stop
let (known_count_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_count l p stop === (if stop <= p then 0Z else Plain.known_count l (p + 2Z) stop + (if Plain.why l p = 0Z then 1Z else 0Z))} = Plain.known_count_def l p stop
let (known_total_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_total l p stop === (if stop <= p then 0Z else Plain.known_total l (p + 2Z) stop + (if Plain.why l p = 0Z then Plain.number_at l p else 0Z))} = Plain.known_total_def l p stop
let (or_else_is @ total) (r : t) (s : t) : {ok : unit | Plain.or_else r s === (if r = 0Z then s else r)} = Plain.or_else_def r s
let (no_answer_if_is @ total) (b : bool) : {ok : unit | Plain.no_answer_if b === (if b then 5Z else 0Z)} = Plain.no_answer_if_def b
let (why_list_is @ total) (l : Word_spec.word list) (gaps : t) (p : t) (stop : t) : {ok : unit | Plain.why_list l gaps p stop === (if stop <= p then 5Z else if gaps = 1Z && 1Z <= Plain.known_count l p stop then 0Z else Plain.first_why l p stop)} = Plain.why_list_def l gaps p stop
let (satisfies_is @ total) (op : t) (x : t) (y : t) : {ok : unit | Plain.satisfies op x y === (if x < y then op = 2Z || op = 4Z || op = 6Z else if y < x then op = 2Z || op = 3Z || op = 5Z else op = 1Z || op = 5Z || op = 6Z)} = Plain.satisfies_def op x y
let (flag_is @ total) (b : bool) : {ok : unit | Plain.flag b === (if b then 1Z else 0Z)} = Plain.flag_def b
let (alone_is @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (settled_is @ total) (is_question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t option list) : {ok : unit | Plain.settled is_question argument length range says a === (if not is_question then Plain.alone a 2Z else if argument then Plain.alone a 11Z else if length then Plain.alone a 12Z else if range then Plain.alone a 13Z else Plain.gives a 0Z 0Z && says)} = Plain.settled_def is_question argument length range says a
let (value_is @ total) (a : t option list) (o : t) : {ok : unit | Plain.value a o === (match Plain.out a o with Some v -> v | None -> 0Z)} = Plain.value_def a o
let (is_figure_that_is @ total) (a : t option list) (o : t) (reason : t) (says : bool) : {ok : unit | Plain.is_figure_that a o reason says === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then not (Plain.is_none a o) && says else Plain.is_none a o))} = Plain.is_figure_that_def a o reason says
let (first_reason_is @ total) (l : Common_plain.check list) : {ok : unit | Common_plain.first_reason l === (match l with [] -> 0Z | c :: rest -> if c.Common_plain.holds_ then c.Common_plain.code else Common_plain.first_reason rest)} = Common_plain.first_reason_def l
let (ends_right_is @ total) (question : bool) (reasons : Common_plain.check list) (says : bool) (a : t option list) : {ok : unit | Common_plain.ends_right question reasons says a === (if not question then Plain.alone a 2Z else if Common_plain.first_reason reasons <> 0Z then Plain.alone a (Common_plain.first_reason reasons) else Plain.gives a 0Z 0Z && says)} = Common_plain.ends_right_def question reasons says a
let (words_from_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Common_plain.words_from l i === (if i <= 0Z then l else match l with [] -> [] | _ :: rest -> Common_plain.words_from rest (i - 1Z))} = Common_plain.words_from_def l i
let (all_numbers_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Common_plain.all_numbers l i n === (n <= 0Z || (Plain.is_number l i && Common_plain.all_numbers l (i + 1Z) (n - 1Z)))} = Common_plain.all_numbers_def l i n
let (month_long_is @ total) (k : t) : {ok : unit | Common_plain.month_long k === (let m = k mod 12Z in
  if m = 1Z then (let y = k / 12Z in if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z = 0Z then 29Z else 28Z)
  else if m = 3Z || m = 5Z || m = 8Z || m = 10Z then 30Z else 31Z)} = Common_plain.month_long_def k
let (month_first_is @ total) (k : t) : {ok : unit | Common_plain.month_first k === (if k <= 23_640Z then 0Z else Common_plain.month_first (k - 1Z) + Common_plain.month_long (k - 1Z))} = Common_plain.month_first_def k
let (local_day_is @ total) (zone : t) (time : t) : {ok : unit | Common_plain.local_day zone time === ((time + zone * 60_000Z) / 86_400_000Z)} = Common_plain.local_day_def zone time
let (falls_in_is @ total) (from : t) (behind : t) (zone : t) (time : t) : {ok : unit | Common_plain.falls_in from behind zone time === (not (Plain.outside from (Common_plain.local_day zone time) (behind - 1Z)))} = Common_plain.falls_in_def from behind zone time
let (no_window_is @ total) (from : t) (behind : t) : {ok : unit | Common_plain.no_window from behind === (Plain.outside 0Z from 84_005Z || Plain.outside 0Z behind 84_005Z || behind < from)} = Common_plain.no_window_def from behind
let (no_zone_is @ total) (zone : t) : {ok : unit | Common_plain.no_zone zone === (zone <= -721Z || 841Z <= zone)} = Common_plain.no_zone_def zone
let (windows_question_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_question l === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in
  Plain.amount l = 8Z && Common_plain.all_numbers l 1Z 7Z && not (Plain.outside 0Z way 3Z)
  && (way = 3Z || (v 5Z = 0Z && v 6Z = 0Z)) && (way = 1Z || way = 3Z || v 4Z = 0Z) && (way <> 2Z || v 3Z = 0Z) && not (Plain.outside 0Z (v 6Z) 2Z))} = Window_plain.windows_question_def l
let (some_late_is @ total) (at : t) (last : t) (step : t) (length : t) : {ok : unit | Window_plain.some_late at last step length === (at <= last && 1Z <= step && (84_005Z < at + length || Window_plain.some_late (at + step) last step length))} = Window_plain.some_late_def at last step length
let (windows_window_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_window l === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in
  if way = 0Z then Common_plain.no_window (v 2Z) (v 3Z)
  else if way = 1Z then Plain.outside 1_970Z (v 2Z) 2_199Z || Plain.outside 1Z (v 3Z) 12Z || (1Z <= v 4Z && 26_399Z <= 12Z * v 2Z + v 3Z + v 4Z - 2Z)
  else if way = 2Z then Plain.outside 1_970Z (v 2Z) 2_198Z
  else Common_plain.no_window (v 2Z) (v 3Z) || Plain.outside 1Z (v 4Z) 366Z || Plain.outside 1Z (v 5Z) 366Z || (v 6Z = 1Z && Window_plain.some_late (v 2Z) (v 3Z) (v 4Z) (v 5Z)))} = Window_plain.windows_window_def l
let (windows_size_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_size l === (let way = Plain.number_at l 1Z in (way = 1Z && Plain.outside 1Z (Plain.number_at l 4Z) 1_000Z) || (way = 3Z && Plain.number_at l 2Z + 1_000Z * Plain.number_at l 4Z <= Plain.number_at l 3Z))} = Window_plain.windows_size_def l
let (months_say_is @ total) (k : t) (n : t) (a : t option list) (o : t) : {ok : unit | Window_plain.months_say k n a o === (n <= 0Z || (Plain.gives a o (Common_plain.month_first k) && Plain.gives a (o + 1Z) (Common_plain.month_first k + Common_plain.month_long k) && Window_plain.months_say (k + 1Z) (n - 1Z) a (o + 2Z)))} = Window_plain.months_say_def k n a o
let (steps_say_is @ total) (l : Word_spec.word list) (i : t) (n : t) (a : t option list) : {ok : unit | Window_plain.steps_say l i n a === (let from = Plain.number_at l 2Z + i * Plain.number_at l 4Z in let stop = from + Plain.number_at l 5Z in
  n <= i || (Plain.gives a (2Z + 2Z * i) from && (Plain.gives a (3Z + 2Z * i) (if Plain.number_at l 6Z = 0Z && Plain.number_at l 3Z < stop then Plain.number_at l 3Z else stop) && Window_plain.steps_say l (i + 1Z) n a)))} = Window_plain.steps_say_def l i n a
let (windows_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.windows_say l a === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in let n = Plain.value a 1Z in
  Plain.gives a 1Z n && Plain.size a = 2Z + 2Z * n
  && (if way = 0Z then n = 1Z && Plain.gives a 2Z (v 2Z) && Plain.gives a 3Z (v 3Z)
      else if way = 1Z then n = v 4Z && Window_plain.months_say (12Z * v 2Z + v 3Z - 1Z) n a 2Z
      else if way = 2Z then n = 1Z && Plain.gives a 2Z (Common_plain.month_first (12Z * v 2Z + 6Z)) && Plain.gives a 3Z (Common_plain.month_first (12Z * v 2Z + 6Z) + (if Common_plain.month_long (12Z * v 2Z + 13Z) = 29Z then 366Z else 365Z))
      else
        let room = v 3Z - v 2Z - (if v 6Z = 2Z then v 5Z else 0Z) in   
        0Z <= n && room < n * v 4Z && (n = 0Z || (n - 1Z) * v 4Z <= room) && Window_plain.steps_say l 0Z n a))} = Window_plain.windows_say_def l a
let (windows_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.windows_right l a === (Common_plain.ends_right (Window_plain.windows_question l) [ { Common_plain.code = 11Z; Common_plain.holds_ = Window_plain.windows_window l }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 7Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = Window_plain.windows_size l } ] (Window_plain.windows_say l a) a)} = Window_plain.windows_right_def l a
let (are_pairs_is @ total) (w : Word_spec.word list) : {ok : unit | Window_plain.are_pairs w === (match w with [] -> true | time :: rest -> (match time, rest with Word_spec.Word (Some _), Word_spec.Word _ :: more -> Window_plain.are_pairs more | _ -> false))} = Window_plain.are_pairs_def w
let (odd_time_is @ total) (w : Word_spec.word list) : {ok : unit | Window_plain.odd_time w === (match w with Word_spec.Word (Some time) :: _ :: rest -> Plain.outside 0Z time 10_000_000_000_000Z || Window_plain.odd_time rest | _ -> false)} = Window_plain.odd_time_def w
let (number_in_window_is @ total) (from : t) (behind : t) (zone : t) (w : Word_spec.word list) : {ok : unit | Window_plain.number_in_window from behind zone w === (match w with Word_spec.Word (Some time) :: _ :: rest -> Window_plain.number_in_window from behind zone rest + Plain.flag (Common_plain.falls_in from behind zone time) | _ -> 0Z)} = Window_plain.number_in_window_def from behind zone w
let (same_value_is @ total) (v : t option) (w : t option) : {ok : unit | Window_plain.same_value v w === (match v, w with None, None -> true | Some v, Some w -> v = w | _ -> false)} = Window_plain.same_value_def v w
let (stand_in_is @ total) (from : t) (behind : t) (zone : t) (w : Word_spec.word list) (r : t option list) : {ok : unit | Window_plain.stand_in from behind zone w r === (match w with
  | Word_spec.Word (Some time) :: Word_spec.Word v :: rest ->
    if Common_plain.falls_in from behind zone time then (match r with Some t :: x :: more -> t = time && Window_plain.same_value x v && Window_plain.stand_in from behind zone rest more | _ -> false) else Window_plain.stand_in from behind zone rest r
  | _ -> (match r with [] -> true | _ -> false))} = Window_plain.stand_in_def from behind zone w r
let (images_question_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.images_question l === (Common_plain.all_numbers l 1Z 4Z && Plain.amount l = 5Z + 2Z * Plain.number_at l 4Z && Window_plain.are_pairs (Common_plain.words_from l 5Z))} = Window_plain.images_question_def l
let (images_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.images_say l a === (let from = Plain.number_at l 1Z in let behind = Plain.number_at l 2Z in let zone = Plain.number_at l 3Z in let w = Common_plain.words_from l 5Z in
  match a with _ :: n :: r -> Window_plain.same_value n (Some (Window_plain.number_in_window from behind zone w)) && Window_plain.stand_in from behind zone w r | _ -> false)} = Window_plain.images_say_def l a
let (images_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.images_right l a === (Common_plain.ends_right (Window_plain.images_question l)
    [ { Common_plain.code = 11Z; Common_plain.holds_ = Common_plain.no_window (Plain.number_at l 1Z) (Plain.number_at l 2Z) }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 3Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= Plain.number_at l 4Z }; { Common_plain.code = 14Z; Common_plain.holds_ = Window_plain.odd_time (Common_plain.words_from l 5Z) } ]
    (Window_plain.images_say l a) a)} = Window_plain.images_right_def l a
let (votes_at_is @ total) (s : Class_plain.span) (time : t) : {ok : unit | Class_plain.votes_at s time === (Common_plain.falls_in s.Class_plain.from_ s.Class_plain.behind_ s.Class_plain.zone_ time)} = Class_plain.votes_at_def s time
let (voters_is @ total) (s : Class_plain.span) (w : Word_spec.word list) : {ok : unit | Class_plain.voters s w === (match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some _) -> Class_plain.voters s rest + Plain.flag (Class_plain.votes_at s time) | _ -> Class_plain.voters s rest))} = Class_plain.voters_def s w
let (support_is @ total) (s : Class_plain.span) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.support s c w === (match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.support s c rest + Plain.flag (Class_plain.votes_at s time && d = c) | _ -> Class_plain.support s c rest))} = Class_plain.support_def s c w
let (most_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (w : Word_spec.word list) : {ok : unit | Class_plain.most s all w === (match w with
  | [] | [ _ ] -> 0Z
  | time :: v :: rest -> let m = Class_plain.most s all rest in (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some c) -> if Class_plain.votes_at s time && m < Class_plain.support s c all then Class_plain.support s c all else m | _ -> m))} = Class_plain.most_def s all w
let (leading_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (w : Word_spec.word list) : {ok : unit | Class_plain.leading s all m w === (match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some c) -> Class_plain.leading s all m rest + Plain.flag (Class_plain.votes_at s time && Class_plain.support s c all = m && Class_plain.support s c rest = 0Z) | _ -> Class_plain.leading s all m rest))} = Class_plain.leading_def s all m w
let (some_lower_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.some_lower s all m c w === (match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.votes_at s time && Class_plain.support s d all = m && d < c | _ -> false) || Class_plain.some_lower s all m c rest)} = Class_plain.some_lower_def s all m c w
let (some_later_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (at : t) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.some_later s all m at c w === (match w with
  | [] | [ _ ] -> false
  | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.votes_at s time && Class_plain.support s d all = m && (at < time || (at = time && d < c)) | _ -> false) || Class_plain.some_later s all m at c rest)} = Class_plain.some_later_def s all m at c w
let (said_last_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.said_last s all m c w === (match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.votes_at s time && d = c && not (Class_plain.some_later s all m time c all) | _ -> false) || Class_plain.said_last s all m c rest)} = Class_plain.said_last_def s all m c w
let (shows_is @ total) (v : t option) (w : t) : {ok : unit | Class_plain.shows v w === (match v with Some v -> v = w | None -> false)} = Class_plain.shows_def v w
let (odd_class_is @ total) (w : Word_spec.word list) : {ok : unit | Class_plain.odd_class w === (match w with [] | [ _ ] -> false | _ :: v :: rest -> (match v with Word_spec.Word (Some c) -> Plain.outside 0Z c 255Z | _ -> false) || Class_plain.odd_class rest)} = Class_plain.odd_class_def w
let (class_question_is @ total) (l : Word_spec.word list) : {ok : unit | Class_plain.class_question l === (Common_plain.all_numbers l 1Z 5Z && not (Plain.outside 0Z (Plain.number_at l 4Z) 2Z) && Plain.amount l = 6Z + 2Z * Plain.number_at l 5Z && Window_plain.are_pairs (Common_plain.words_from l 6Z))} = Class_plain.class_question_def l
let (class_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Class_plain.class_checks l === ([ { Common_plain.code = 11Z; Common_plain.holds_ = Common_plain.no_window (Plain.number_at l 1Z) (Plain.number_at l 2Z) }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 3Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= Plain.number_at l 5Z };
    { Common_plain.code = 14Z; Common_plain.holds_ = Window_plain.odd_time (Common_plain.words_from l 6Z) }; { Common_plain.code = 18Z; Common_plain.holds_ = Class_plain.odd_class (Common_plain.words_from l 6Z) } ])} = Class_plain.class_checks_def l
let (class_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Class_plain.class_say l a === (let w = Common_plain.words_from l 6Z in let tie = Plain.number_at l 4Z in let s = { Class_plain.from_ = Plain.number_at l 1Z; Class_plain.behind_ = Plain.number_at l 2Z; Class_plain.zone_ = Plain.number_at l 3Z } in
  let n = Window_plain.number_in_window s.Class_plain.from_ s.Class_plain.behind_ s.Class_plain.zone_ w in let k = Class_plain.voters s w in let m = Class_plain.most s w w in let several = Class_plain.leading s w m w in
  match a with
  | [ _; c; why; votes; known; lead ] ->
    let reason = if n = 0Z then 1Z else if k = 0Z then 2Z else if 2Z <= several && tie = 2Z then 3Z else 0Z in
    Class_plain.shows why reason && Class_plain.shows votes m && Class_plain.shows known k && Class_plain.shows lead several
    && (match c with None -> reason <> 0Z | Some c -> reason = 0Z && Class_plain.support s c w = m && (if tie = 1Z then Class_plain.said_last s w m c w else not (Class_plain.some_lower s w m c w)))
  | _ -> false)} = Class_plain.class_say_def l a
let (class_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Class_plain.class_right l a === (Common_plain.ends_right (Class_plain.class_question l) (Class_plain.class_checks l) (Class_plain.class_say l a) a)} = Class_plain.class_right_def l a
let (is_word_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Row_plain.is_word l i === (Plain.is_number l i || Plain.is_mark l i)} = Row_plain.is_word_def l i
let (all_words_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Row_plain.all_words l i n === (n <= 0Z || (Row_plain.is_word l i && Row_plain.all_words l (i + 1Z) (n - 1Z)))} = Row_plain.all_words_def l i n
let (wrong_at_is @ total) (l : Word_spec.word list) (i : t) (low : t) (high : t) : {ok : unit | Row_plain.wrong_at l i low high === (Plain.is_number l i && Plain.outside low (Plain.number_at l i) high)} = Row_plain.wrong_at_def l i low high
let (some_wrong_is @ total) (l : Word_spec.word list) (i : t) (n : t) (low : t) (high : t) : {ok : unit | Row_plain.some_wrong l i n low high === (1Z <= n && (Row_plain.wrong_at l i low high || Row_plain.some_wrong l (i + 1Z) (n - 1Z) low high))} = Row_plain.some_wrong_def l i n low high
let (value_at_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Row_plain.value_at l i === (if Plain.is_number l i then Some (Plain.number_at l i) else None)} = Row_plain.value_at_def l i
let (values_at_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Row_plain.values_at l i n === (if n <= 0Z then [] else Row_plain.value_at l i :: Row_plain.values_at l (i + 1Z) (n - 1Z))} = Row_plain.values_at_def l i n
let (one_of_is @ total) (l : Word_spec.word list) (i : t) (n : t) (v : t) : {ok : unit | Row_plain.one_of l i n v === (1Z <= n && (Plain.number_at l i = v || Row_plain.one_of l (i + 1Z) (n - 1Z) v))} = Row_plain.one_of_def l i n v
let (is_gone_is @ total) (v : t option) : {ok : unit | Row_plain.is_gone v === (match v with Some _ -> false | None -> true)} = Row_plain.is_gone_def v
let (is_value_is @ total) (v : t option) (w : t) : {ok : unit | Row_plain.is_value v w === (match v with Some v -> v = w | None -> false)} = Row_plain.is_value_def v w
let (is_same_is @ total) (v : t option) (w : t option) : {ok : unit | Row_plain.is_same v w === (match w with Some w -> Row_plain.is_value v w | None -> Row_plain.is_gone v)} = Row_plain.is_same_def v w
let (in_a_range_is @ total) (l : Word_spec.word list) (i : t) (n : t) (v : t) : {ok : unit | Vote_plain.in_a_range l i n v === (1Z <= n && ((Plain.number_at l i <= v && v <= Plain.number_at l (i + 1Z)) || Vote_plain.in_a_range l (i + 2Z) (n - 1Z) v))} = Vote_plain.in_a_range_def l i n v
let (bad_range_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Vote_plain.bad_range l i n === (1Z <= n && (Plain.number_at l i < -1_000_000_000_000Z || 1_000_000_000_000Z < Plain.number_at l (i + 1Z) || Plain.number_at l (i + 1Z) < Plain.number_at l i || Vote_plain.bad_range l (i + 2Z) (n - 1Z)))} = Vote_plain.bad_range_def l i n
let (vote_question_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.vote_question l === (Row_plain.is_word l 1Z && Plain.is_number l 2Z && 0Z <= Plain.number_at l 2Z && Plain.amount l = 3Z + 2Z * Plain.number_at l 2Z && Common_plain.all_numbers l 3Z (2Z * Plain.number_at l 2Z))} = Vote_plain.vote_question_def l
let (vote_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.vote_checks l === ([ { Common_plain.code = 13Z; Common_plain.holds_ = Plain.outside 1Z (Plain.number_at l 2Z) 20Z }; { Common_plain.code = 24Z; Common_plain.holds_ = Vote_plain.bad_range l 3Z (Plain.number_at l 2Z) }; { Common_plain.code = 15Z; Common_plain.holds_ = Row_plain.wrong_at l 1Z (-1_000_000_000_000Z) 1_000_000_000_000Z } ])} = Vote_plain.vote_checks_def l
let (vote_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Vote_plain.vote_say l a === (match a with [ _; v ] -> (match v with None -> Plain.is_mark l 1Z | Some v -> Plain.is_number l 1Z && v = Plain.flag (Vote_plain.in_a_range l 3Z (Plain.number_at l 2Z) (Plain.number_at l 1Z))) | _ -> false)} = Vote_plain.vote_say_def l a
let (vote_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Vote_plain.vote_right l a === (Common_plain.ends_right (Vote_plain.vote_question l) (Vote_plain.vote_checks l) (Vote_plain.vote_say l a) a)} = Vote_plain.vote_right_def l a
let (votes_like_is @ total) (votes : t option list) (v : t) : {ok : unit | Vote_plain.votes_like votes v === (match votes with [] -> 0Z | w :: rest -> Vote_plain.votes_like rest v + Plain.flag (Row_plain.is_value w v))} = Vote_plain.votes_like_def votes v
let (votes_gone_is @ total) (votes : t option list) : {ok : unit | Vote_plain.votes_gone votes === (match votes with [] -> 0Z | w :: rest -> Vote_plain.votes_gone rest + Plain.flag (Row_plain.is_gone w))} = Vote_plain.votes_gone_def votes
let (turnout_is @ total) (gap : t) (votes : t option list) : {ok : unit | Vote_plain.turnout gap votes === (if gap = 1Z then Plain.size votes - Vote_plain.votes_gone votes else Plain.size votes)} = Vote_plain.turnout_def gap votes
let (why_open_is @ total) (gap : t) (votes : t option list) (need : t) : {ok : unit | Vote_plain.why_open gap votes need === (if Plain.size votes = 0Z then 1Z
  else if gap = 1Z then (if Vote_plain.votes_gone votes = Plain.size votes then 2Z else 0Z)
  else if gap = 2Z then (if need <= Vote_plain.votes_like votes 1Z || Vote_plain.votes_like votes 1Z + Vote_plain.votes_gone votes < need then 0Z else 4Z)
  else if gap = 3Z && Vote_plain.votes_gone votes <> 0Z then 3Z
  else 0Z)} = Vote_plain.why_open_def gap votes need
let (verdict_is @ total) (gap : t) (votes : t option list) (need : t) (v : t option) : {ok : unit | Vote_plain.verdict gap votes need v === (if Vote_plain.why_open gap votes need <> 0Z then Row_plain.is_gone v else Row_plain.is_value v (Plain.flag (need <= Vote_plain.votes_like votes 1Z)))} = Vote_plain.verdict_def gap votes need v
let (counted_say_is @ total) (gap : t) (votes : t option list) (need : t) (r : t option list) : {ok : unit | Vote_plain.counted_say gap votes need r === (match r with
  | [ v; why; yes; no; missing; needed ] ->
    Vote_plain.verdict gap votes need v && Row_plain.is_value why (Vote_plain.why_open gap votes need) && Row_plain.is_value yes (Vote_plain.votes_like votes 1Z) && Row_plain.is_value no (Vote_plain.votes_like votes 0Z) && Row_plain.is_value missing (Vote_plain.votes_gone votes)
    && (if Vote_plain.turnout gap votes = 0Z then Row_plain.is_gone needed else Row_plain.is_value needed need)
  | _ -> false)} = Vote_plain.counted_say_def gap votes need r
let (counted_question_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.counted_question l === (let n = Plain.number_at l 2Z in let k = Plain.number_at l 3Z in
  Common_plain.all_numbers l 1Z 3Z && not (Plain.outside 0Z (Plain.number_at l 1Z) 3Z) && 0Z <= n && 0Z <= k && Plain.amount l = 4Z + n + k && Row_plain.all_words l 4Z n && Common_plain.all_numbers l (4Z + n) k)} = Vote_plain.counted_question_def l
let (counted_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.counted_checks l === (let n = Plain.number_at l 2Z in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = 101Z <= n || Plain.number_at l 3Z <> n }; { Common_plain.code = 25Z; Common_plain.holds_ = Row_plain.some_wrong l (4Z + n) (Plain.number_at l 3Z) 1Z 100Z }; { Common_plain.code = 26Z; Common_plain.holds_ = Row_plain.some_wrong l 4Z n 0Z 1Z } ])} = Vote_plain.counted_checks_def l
let (counted_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Vote_plain.counted_right l a === (let n = Plain.number_at l 2Z in let gap = Plain.number_at l 1Z in let votes = Row_plain.values_at l 4Z n in
  Common_plain.ends_right (Vote_plain.counted_question l) (Vote_plain.counted_checks l) (match a with [] -> false | _ :: r -> Vote_plain.counted_say gap votes (Plain.number_at l (3Z + n + Vote_plain.turnout gap votes)) r) a)} = Vote_plain.counted_right_def l a
let (agrees_is @ total) (sign : t) (x : t) (y : t) : {ok : unit | Step_plain.agrees sign x y === (if x < y then sign = 0Z || sign = 1Z else if y < x then sign = 2Z || sign = 3Z else sign = 1Z || sign = 3Z || sign = 4Z)} = Step_plain.agrees_def sign x y
let (state_right_is @ total) (label : t option) (x : Step_plain.turn) (state : t) : {ok : unit | Step_plain.state_right label x state === (if Row_plain.is_gone label then state = 5Z
  else if not x.Step_plain.asked then state = 0Z
  else match x.Step_plain.seen with None -> state = (if x.Step_plain.drops then 4Z else 3Z) | Some v -> state = 1Z + Plain.flag (Step_plain.agrees x.Step_plain.sign v x.Step_plain.bound))} = Step_plain.state_right_def label x state
let (distance_right_is @ total) (x : Step_plain.turn) (state : t) (d : t option) : {ok : unit | Step_plain.distance_right x state d === (match d with None -> state <> 1Z && state <> 2Z | Some d -> (state = 1Z || state = 2Z) && Row_plain.is_value x.Step_plain.seen (x.Step_plain.bound + d))} = Step_plain.distance_right_def x state d
let (label_then_is @ total) (label : t option) (x : Step_plain.turn) (state : t) : {ok : unit | Step_plain.label_then label x state === (if state = 2Z then Some x.Step_plain.new_ else if state = 4Z then None else label)} = Step_plain.label_then_def label x state
let (turn_at_is @ total) (l : Word_spec.word list) (p : t) (figures : t option list) (label : t option) : {ok : unit | Step_plain.turn_at l p figures label === (let k = Plain.number_at l p in let q = p + k in
  { Step_plain.asked = (match label with Some v -> Row_plain.one_of l (p + 1Z) k v | None -> false); Step_plain.seen = Plain.out figures (Plain.number_at l (q + 1Z) - 1Z); Step_plain.sign = Plain.number_at l (q + 2Z); Step_plain.bound = Plain.number_at l (q + 3Z);
    Step_plain.new_ = Plain.number_at l (q + 4Z); Step_plain.drops = Plain.number_at l (q + 5Z) = 1Z })} = Step_plain.turn_at_def l p figures label
let (place_behind_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Step_plain.place_behind l p m === (if m <= 0Z then p else Step_plain.place_behind l (p + Plain.number_at l p + 6Z) (m - 1Z))} = Step_plain.place_behind_def l p m
let (steps_there_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Step_plain.steps_there l p m === (let k = Plain.number_at l p in m <= 0Z || (0Z <= k && Common_plain.all_numbers l p (k + 6Z) && not (Plain.outside 0Z (Plain.number_at l (p + k + 2Z)) 4Z) && not (Plain.outside 0Z (Plain.number_at l (p + k + 5Z)) 1Z) && Step_plain.steps_there l (p + k + 6Z) (m - 1Z)))} = Step_plain.steps_there_def l p m
let (odd_step_is @ total) (l : Word_spec.word list) (p : t) (m : t) (figures : t) : {ok : unit | Step_plain.odd_step l p m figures === (let k = Plain.number_at l p in
  1Z <= m
  && (Plain.outside 1Z k 256Z || Row_plain.some_wrong l (p + 1Z) k 0Z 255Z || Plain.outside 1Z (Plain.number_at l (p + k + 1Z)) figures || Plain.outside (-1_000_000_000_000Z) (Plain.number_at l (p + k + 3Z)) 1_000_000_000_000Z
      || Plain.outside 0Z (Plain.number_at l (p + k + 4Z)) 255Z || Step_plain.odd_step l (p + k + 6Z) (m - 1Z) figures))} = Step_plain.odd_step_def l p m figures
let (steps_say_is_2 @ total) (l : Word_spec.word list) (p : t) (m : t) (figures : t option list) (i : t) (label : t option) (last : t) (label_ : t option) (last_ : t) (r : t option list) : {ok : unit | Step_plain.steps_say l p m figures i label last label_ last_ r === (if m <= 0Z then (match r with [] -> Row_plain.is_same label_ label && last_ = last | _ :: _ -> false)
  else
    match r with
    | Some state :: d :: more ->
      let x = Step_plain.turn_at l p figures label in
      Step_plain.state_right label x state && Step_plain.distance_right x state d
      && Step_plain.steps_say l (p + Plain.number_at l p + 6Z) (m - 1Z) figures (i + 1Z) (Step_plain.label_then label x state) (if state = 2Z || state = 4Z then i else last) label_ last_ more
    | _ -> false)} = Step_plain.steps_say_def l p m figures i label last label_ last_ r
let (course_say_is @ total) (l : Word_spec.word list) (p : t) (m : t) (figures : t option list) (start : t option) (r : t option list) : {ok : unit | Step_plain.course_say l p m figures start r === (match r with label :: Some last :: states -> Step_plain.steps_say l p m figures 1Z start 0Z label last states | _ -> false)} = Step_plain.course_say_def l p m figures start r
let (steps_question_is @ total) (l : Word_spec.word list) : {ok : unit | Step_plain.steps_question l === (let n = Plain.number_at l 2Z in let m = Plain.number_at l 3Z in
  Row_plain.is_word l 1Z && Plain.is_number l 2Z && Plain.is_number l 3Z && 0Z <= n && 0Z <= m && Row_plain.all_words l 4Z n && Step_plain.steps_there l (4Z + n) m && Plain.amount l = Step_plain.place_behind l (4Z + n) m)} = Step_plain.steps_question_def l
let (steps_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Step_plain.steps_checks l === (let n = Plain.number_at l 2Z in let m = Plain.number_at l 3Z in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = 101Z <= n || 101Z <= m }; { Common_plain.code = 27Z; Common_plain.holds_ = Row_plain.wrong_at l 1Z 0Z 255Z }; { Common_plain.code = 28Z; Common_plain.holds_ = Row_plain.some_wrong l 4Z n (-1_000_000_000_000Z) 1_000_000_000_000Z };
    { Common_plain.code = 29Z; Common_plain.holds_ = Step_plain.odd_step l (4Z + n) m n } ])} = Step_plain.steps_checks_def l
let (steps_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Step_plain.steps_right l a === (let n = Plain.number_at l 2Z in Common_plain.ends_right (Step_plain.steps_question l) (Step_plain.steps_checks l) (match a with [] -> false | _ :: r -> Step_plain.course_say l (4Z + n) (Plain.number_at l 3Z) (Row_plain.values_at l 4Z n) (Row_plain.value_at l 1Z) r) a)} = Step_plain.steps_right_def l a
let (votes_for_trees_is @ total) (v : t option) (low : t) (high : t) (other : t) : {ok : unit | Tree_plain.votes_for_trees v low high other === (match v with None -> None | Some v -> Some (Plain.flag (v = other || not (Plain.outside low v high))))} = Tree_plain.votes_for_trees_def v low high other
let (glc_there_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.glc_there l === (let one = Tree_plain.votes_for_trees (Row_plain.value_at l 2Z) 51Z 92Z 51Z in let two = Tree_plain.votes_for_trees (Row_plain.value_at l 3Z) 51Z 92Z 51Z in
  if Plain.number_at l 5Z < Plain.number_at l 1Z then [] else if Plain.number_at l 5Z = Plain.number_at l 1Z then [ one ] else [ one; two ])} = Tree_plain.glc_there_def l
let (taking_part_is @ total) (votes : t option list) : {ok : unit | Tree_plain.taking_part votes === (match votes with [] -> [] | v :: rest -> if Row_plain.is_value v 2Z then Tree_plain.taking_part rest else v :: Tree_plain.taking_part rest)} = Tree_plain.taking_part_def votes
let (trees_say_is @ total) (l : Word_spec.word list) (world : t option) (r : t option list) : {ok : unit | Tree_plain.trees_say l world r === (match r with
  | glc :: two :: three :: more ->
    (match Tree_plain.glc_there l with [] -> Row_plain.is_value glc 2Z | _ :: _ -> Vote_plain.verdict (Plain.number_at l 11Z) (Tree_plain.glc_there l) 1Z glc)
    && Row_plain.is_same two (if Plain.number_at l 1Z < Plain.number_at l 6Z then Some 2Z else Tree_plain.votes_for_trees world 1Z 1Z 1Z)
    && Row_plain.is_same three (if Plain.number_at l 1Z < Plain.number_at l 7Z then Some 2Z else Tree_plain.votes_for_trees (Row_plain.value_at l 4Z) 6Z 6Z 13Z)
    && (let votes = Tree_plain.taking_part [ glc; two; three ] in Vote_plain.counted_say (Plain.number_at l 12Z) votes (Plain.number_at l (7Z + Vote_plain.turnout (Plain.number_at l 12Z) votes)) more)
  | _ -> false)} = Tree_plain.trees_say_def l world r
let (trees_words_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.trees_words l === (Plain.is_number l 1Z && Row_plain.all_words l 2Z 3Z && Common_plain.all_numbers l 5Z 8Z && not (Plain.outside 0Z (Plain.number_at l 11Z) 3Z) && not (Plain.outside 0Z (Plain.number_at l 12Z) 3Z))} = Tree_plain.trees_words_def l
let (some_year_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.some_year l === (Plain.outside 2_000Z (Plain.number_at l 1Z) 2_199Z || Row_plain.some_wrong l 5Z 3Z 2_000Z 2_200Z)} = Tree_plain.some_year_def l
let (trees_question_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.trees_question l === (Plain.amount l = 14Z && Tree_plain.trees_words l && Row_plain.is_word l 13Z)} = Tree_plain.trees_question_def l
let (trees_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.trees_checks l === ([ { Common_plain.code = 30Z; Common_plain.holds_ = Tree_plain.some_year l }; { Common_plain.code = 18Z; Common_plain.holds_ = Row_plain.some_wrong l 2Z 3Z 0Z 255Z || Row_plain.wrong_at l 13Z 0Z 255Z }; { Common_plain.code = 25Z; Common_plain.holds_ = Row_plain.some_wrong l 8Z 3Z 1Z 3Z } ])} = Tree_plain.trees_checks_def l
let (trees_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Tree_plain.trees_right l a === (Common_plain.ends_right (Tree_plain.trees_question l) (Tree_plain.trees_checks l) (match a with [] -> false | _ :: r -> Tree_plain.trees_say l (Row_plain.value_at l 13Z) r) a)} = Tree_plain.trees_right_def l a
let (all_but_last_is @ total) (zone : t) (k : t) (m : t) : {ok : unit | Image_plain.all_but_last zone k m === ({ from_ = Common_plain.month_first k; behind_ = Common_plain.month_first m - 1Z; zone_ = zone })} = Image_plain.all_but_last_def zone k m
let (july_is @ total) (y : t) : {ok : unit | Image_plain.july y === (12Z * y + 6Z)} = Image_plain.july_def y
let (plus_place_is @ total) (wet : bool) (p : t) : {ok : unit | Image_plain.plus_place wet p === (if wet then p + 3Z else p + 5Z)} = Image_plain.plus_place_def wet p
let (minus_place_is @ total) (wet : bool) (p : t) : {ok : unit | Image_plain.minus_place wet p === (if wet then p + 5Z else p + 4Z)} = Image_plain.minus_place_def wet p
let (below_4096_is @ total) (q : t) : {ok : unit | Image_plain.below_4096 q === (if q < 4_096Z then q else Image_plain.below_4096 (q - 4_096Z))} = Image_plain.below_4096_def q
let (clear_at_is @ total) (l : Word_spec.word list) (cloud : t) (p : t) : {ok : unit | Image_plain.clear_at l cloud p === (
  Plain.is_number l (p + 1Z) && Plain.number_at l (p + 1Z) < cloud && Plain.is_number l (p + 2Z) && 0Z <= Plain.number_at l (p + 2Z) && Image_plain.below_4096 (Plain.number_at l (p + 2Z)) < 1_024Z)} = Image_plain.clear_at_def l cloud p
let (has_index_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) : {ok : unit | Image_plain.has_index l wet cloud s p === (let i = Image_plain.plus_place wet p in let j = Image_plain.minus_place wet p in Class_plain.votes_at s (Plain.number_at l p) && Image_plain.clear_at l cloud p && Plain.is_number l i && Plain.is_number l j && 0Z <= Plain.number_at l i && 0Z <= Plain.number_at l j)} = Image_plain.has_index_def l wet cloud s p
let (index_up_to_is @ total) (l : Word_spec.word list) (wet : bool) (p : t) (r : t) : {ok : unit | Image_plain.index_up_to l wet p r === (let x = Plain.number_at l (Image_plain.plus_place wet p) in let y = Plain.number_at l (Image_plain.minus_place wet p) in if x + y = 0Z then 0Z <= r else 2Z * (1_000_000Z * (x - y)) < (2Z * r + 1Z) * (x + y))} = Image_plain.index_up_to_def l wet p r
let (index_is_is @ total) (l : Word_spec.word list) (wet : bool) (p : t) (r : t) : {ok : unit | Image_plain.index_is l wet p r === (let x = Plain.number_at l (Image_plain.plus_place wet p) in let y = Plain.number_at l (Image_plain.minus_place wet p) in if x + y = 0Z then r = 0Z else Plain.is_nearest (1_000_000Z * (x - y)) (x + y) r)} = Image_plain.index_is_def l wet p r
let (no_index_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) (n : t) : {ok : unit | Image_plain.no_index l wet cloud s p n === (n <= 0Z || (not (Image_plain.has_index l wet cloud s p) && Image_plain.no_index l wet cloud s (p + 6Z) (n - 1Z)))} = Image_plain.no_index_def l wet cloud s p n
let (none_higher_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (r : t) (p : t) (n : t) : {ok : unit | Image_plain.none_higher l wet cloud s r p n === (n <= 0Z || ((not (Image_plain.has_index l wet cloud s p) || Image_plain.index_up_to l wet p r) && Image_plain.none_higher l wet cloud s r (p + 6Z) (n - 1Z)))} = Image_plain.none_higher_def l wet cloud s r p n
let (one_as_high_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (r : t) (p : t) (n : t) : {ok : unit | Image_plain.one_as_high l wet cloud s r p n === (1Z <= n && ((Image_plain.has_index l wet cloud s p && Image_plain.index_is l wet p r) || Image_plain.one_as_high l wet cloud s r (p + 6Z) (n - 1Z)))} = Image_plain.one_as_high_def l wet cloud s r p n
let (top_say_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) (n : t) (v : t option) : {ok : unit | Image_plain.top_say l wet cloud s p n v === (match v with None -> Image_plain.no_index l wet cloud s p n | Some r -> Image_plain.none_higher l wet cloud s r p n && Image_plain.one_as_high l wet cloud s r p n)} = Image_plain.top_say_def l wet cloud s p n v
let (waves_is @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) : {ok : unit | Image_plain.waves l s p n === (if n <= 0Z then 0Z else Image_plain.waves l s (p + 2Z) (n - 1Z) + Plain.flag (Class_plain.votes_at s (Plain.number_at l p) && Plain.is_number l (p + 1Z)))} = Image_plain.waves_def l s p n
let (low_waves_is @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) : {ok : unit | Image_plain.low_waves l s p n === (if n <= 0Z then 0Z else Image_plain.low_waves l s (p + 2Z) (n - 1Z) + Plain.flag (Class_plain.votes_at s (Plain.number_at l p) && Plain.is_number l (p + 1Z) && Plain.number_at l (p + 1Z) < -16_000_000Z))} = Image_plain.low_waves_def l s p n
let (radar_say_is @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) (v : t option) : {ok : unit | Image_plain.radar_say l s p n v === (let all = Image_plain.waves l s p n in match v with None -> all = 0Z | Some v -> all <> 0Z && v = Plain.flag (all < 2Z * Image_plain.low_waves l s p n))} = Image_plain.radar_say_def l s p n v
let (usual_say_is @ total) (s : Class_plain.span) (w : Word_spec.word list) (v : t option) : {ok : unit | Image_plain.usual_say s w v === (match v with
  | None -> Class_plain.voters s w = 0Z
  | Some c -> let m = Class_plain.support s c w in Class_plain.voters s w <> 0Z && m = Class_plain.most s w w && not (Class_plain.some_lower s w m c w))} = Image_plain.usual_say_def s w v
let (wet_say_is @ total) (s : Class_plain.span) (w : Word_spec.word list) (v : t option) : {ok : unit | Image_plain.wet_say s w v === (if Window_plain.number_in_window s.from_ s.behind_ s.zone_ w = 0Z then Row_plain.is_value v 0Z
  else if Class_plain.voters s w = 0Z then Row_plain.is_gone v
  else Row_plain.is_value v (Plain.flag (Class_plain.support s 0Z w = Class_plain.most s w w)))} = Image_plain.wet_say_def s w v
let (all_timed_is @ total) (l : Word_spec.word list) (p : t) (n : t) (values : t) : {ok : unit | Image_plain.all_timed l p n values === (n <= 0Z || (Plain.is_number l p && Row_plain.all_words l (p + 1Z) values && Image_plain.all_timed l (p + values + 1Z) (n - 1Z) values))} = Image_plain.all_timed_def l p n values
let (odd_timed_is @ total) (l : Word_spec.word list) (p : t) (n : t) (values : t) : {ok : unit | Image_plain.odd_timed l p n values === (1Z <= n && (Plain.outside 0Z (Plain.number_at l p) 10_000_000_000_000Z || Image_plain.odd_timed l (p + values + 1Z) (n - 1Z) values))} = Image_plain.odd_timed_def l p n values
let (odd_values_is_2 @ total) (l : Word_spec.word list) (p : t) (n : t) (values : t) (most : t) : {ok : unit | Image_plain.odd_values l p n values most === (1Z <= n && (Row_plain.some_wrong l (p + 1Z) values (0Z - most) most || Image_plain.odd_values l (p + values + 1Z) (n - 1Z) values most))} = Image_plain.odd_values_def l p n values most
let (odd_scenes_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Image_plain.odd_scenes l p n === (
  1Z <= n && (Row_plain.wrong_at l (p + 1Z) 0Z 100_000_000Z || Row_plain.wrong_at l (p + 2Z) 0Z 65_535Z || Row_plain.some_wrong l (p + 3Z) 3Z (-1_000_000_000Z) 1_000_000_000Z || Image_plain.odd_scenes l (p + 6Z) (n - 1Z)))} = Image_plain.odd_scenes_def l p n
let (images_there_is @ total) (l : Word_spec.word list) (p : t) (r : t) (n : t) (i : t) : {ok : unit | Image_plain.images_there l p r n i === (0Z <= r && 0Z <= n && 0Z <= i && Plain.amount l = p + 2Z * r + 6Z * n + 2Z * i && Image_plain.all_timed l p r 1Z && Image_plain.all_timed l (p + 2Z * r) n 5Z && Window_plain.are_pairs (Common_plain.words_from l (p + 2Z * r + 6Z * n)))} = Image_plain.images_there_def l p r n i
let (images_checks_is @ total) (l : Word_spec.word list) (y : t) (zone : t) (cloud : t) (p : t) (r : t) (n : t) (i : t) : {ok : unit | Image_plain.images_checks l y zone cloud p r n i === (let w = Common_plain.words_from l (p + 2Z * r + 6Z * n) in
  [ { Common_plain.code = 30Z; Common_plain.holds_ = Plain.outside 1_970Z y 2_199Z }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone zone }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= r || 10_001Z <= n || 100_001Z <= i };
    { Common_plain.code = 14Z; Common_plain.holds_ = Image_plain.odd_timed l p r 1Z || Image_plain.odd_timed l (p + 2Z * r) n 5Z || Window_plain.odd_time w };
    { Common_plain.code = 15Z; Common_plain.holds_ = Plain.outside 0Z cloud 100_000_000Z || Image_plain.odd_values l p r 1Z 1_000_000_000_000Z || Image_plain.odd_scenes l (p + 2Z * r) n }; { Common_plain.code = 18Z; Common_plain.holds_ = Class_plain.odd_class w } ])} = Image_plain.images_checks_def l y zone cloud p r n i
let (cosine_spec_unit_60 @ total) (u : unit) : {ok : unit | Cosine_spec.unit_60 () === (1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Cosine_spec.unit_60_def ()
let (cosine_spec_pi_50 @ total) (u : unit) : {ok : unit | Cosine_spec.pi_50 () === (314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z)} = Cosine_spec.pi_50_def ()
let (cosine_spec_right_angle @ total) (u : unit) : {ok : unit | Cosine_spec.right_angle () === (9_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Cosine_spec.right_angle_def ()
let (cosine_spec_turn_squared @ total) (latitude : t) : {ok : unit | Cosine_spec.turn_squared latitude === (latitude * latitude * (Cosine_spec.pi_50 () * Cosine_spec.pi_50 ()) * Cosine_spec.unit_60 () / (Cosine_spec.right_angle () * Cosine_spec.right_angle ()))} = Cosine_spec.turn_squared_def latitude
let (cosine_spec_cosine_sum @ total) (w : t) (j : t) (n : t) : {ok : unit | Cosine_spec.cosine_sum w j n === (if n <= 0Z then Cosine_spec.unit_60 () else Cosine_spec.unit_60 () - w * Cosine_spec.cosine_sum w (j + 1Z) (n - 1Z) / ((2Z * j + 1Z) * (2Z * j + 2Z) * Cosine_spec.unit_60 ()))} = Cosine_spec.cosine_sum_def w j n
let (cosine_spec_fourths @ total) (latitude : t) : {ok : unit | Cosine_spec.fourths latitude === (if latitude = 0Z then 4Z else if latitude * latitude = 900_000_000_000_000_000_000Z then 3Z else if latitude * latitude = 2_025_000_000_000_000_000_000Z then 2Z else if latitude * latitude = 3_600_000_000_000_000_000_000Z then 1Z else 0Z)} = Cosine_spec.fourths_def latitude
let (cosine_spec_margin @ total) (u : unit) : {ok : unit | Cosine_spec.margin () === (100_000_000_000_000_000_000Z)} = Cosine_spec.margin_def ()
let (cosine_spec_whole @ total) (latitude : t) : {ok : unit | Cosine_spec.whole latitude === (if Cosine_spec.fourths latitude = 0Z then 2Z * Cosine_spec.unit_60 () else 4Z)} = Cosine_spec.whole_def latitude
let (cosine_spec_low_part @ total) (latitude : t) : {ok : unit | Cosine_spec.low_part latitude === (if Cosine_spec.fourths latitude = 0Z then Cosine_spec.unit_60 () + Cosine_spec.cosine_sum (Cosine_spec.turn_squared latitude) 0Z 30Z - Cosine_spec.margin () else Cosine_spec.fourths latitude)} = Cosine_spec.low_part_def latitude
let (cosine_spec_high_part @ total) (latitude : t) : {ok : unit | Cosine_spec.high_part latitude === (if Cosine_spec.fourths latitude = 0Z then Cosine_spec.unit_60 () + Cosine_spec.cosine_sum (Cosine_spec.turn_squared latitude) 0Z 30Z + Cosine_spec.margin () else Cosine_spec.fourths latitude)} = Cosine_spec.high_part_def latitude
let (cosine_spec_room @ total) (y : t) (per : t) (degree : t) (top : t) (under : t) : {ok : unit | Cosine_spec.room y per degree top under === (top * (2Z * degree * (2Z * degree)) - y * y * (under * (1_000Z * per * (1_000Z * per))))} = Cosine_spec.room_def y per degree top under
let (cosine_spec_across @ total) (x : t) (per : t) (under : t) : {ok : unit | Cosine_spec.across x per under === (x * x * (under * (1_000Z * per * (1_000Z * per))))} = Cosine_spec.across_def x per under
let (cosine_spec_reaches @ total) (part : t) (all : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : {ok : unit | Cosine_spec.reaches part all x y per degree top under === (part * Cosine_spec.room y per degree top under <= Cosine_spec.across x per under * all)} = Cosine_spec.reaches_def part all x y per degree top under
let (cosine_spec_decided @ total) (latitude : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : {ok : unit | Cosine_spec.decided latitude x y per degree top under === (if Cosine_spec.reaches (Cosine_spec.low_part latitude) (Cosine_spec.whole latitude) x y per degree top under then (if Cosine_spec.reaches (Cosine_spec.high_part latitude) (Cosine_spec.whole latitude) x y per degree top under then 1Z else 2Z) else if Cosine_spec.reaches (Cosine_spec.high_part latitude) (Cosine_spec.whole latitude) x y per degree top under then 2Z else 0Z)} = Cosine_spec.decided_def latitude x y per degree top under
let (plain_slope_is_steep @ total) (l : Word_spec.word list) (part : t) (all : t) : {ok : unit | Plain_slope.is_steep l part all === (let x = Plain.number_at l 3Z - Plain.number_at l 2Z in let y = Plain.number_at l 5Z - Plain.number_at l 4Z in let k = 1_000Z * Plain.number_at l 7Z in let d = 2Z * Plain.number_at l 8Z in Plain.number_at l 9Z * d * d * part <= (x * x * all + y * y * part) * Plain.number_at l 10Z * k * k)} = Plain_slope.is_steep_def l part all
let (plain_slope_some_gone @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.some_gone l === (Plain.is_mark l 1Z || Plain.is_mark l 2Z || Plain.is_mark l 3Z || Plain.is_mark l 4Z || Plain.is_mark l 5Z)} = Plain_slope.some_gone_def l
let (plain_slope_at_low @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.at_low l === (let f = Plain.number_at l 6Z in Plain_slope.is_steep l (Cosine_spec.low_part f) (Cosine_spec.whole f))} = Plain_slope.at_low_def l
let (plain_slope_at_high @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.at_high l === (let f = Plain.number_at l 6Z in Plain_slope.is_steep l (Cosine_spec.high_part f) (Cosine_spec.whole f))} = Plain_slope.at_high_def l
let (plain_slope_is_open @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.is_open l === (not (Plain_slope.some_gone l) && (if Plain_slope.at_low l then not (Plain_slope.at_high l) else Plain_slope.at_high l))} = Plain_slope.is_open_def l
let (plain_slope_steep_says @ total) (l : Word_spec.word list) (v : t option) (why : t option) : {ok : unit | Plain_slope.steep_says l v why === (Row_plain.is_value why (if Plain_slope.is_open l then 5Z else 0Z) && if Plain_slope.some_gone l || Plain_slope.is_open l then Row_plain.is_gone v else Row_plain.is_value v (Plain.flag (Plain_slope.at_low l)))} = Plain_slope.steep_says_def l v why
let (plain_slope_steep_question @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.steep_question l === (Row_plain.all_words l 1Z 5Z && Common_plain.all_numbers l 6Z 5Z)} = Plain_slope.steep_question_def l
let (plain_slope_steep_checks @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.steep_checks l === ([ { Common_plain.code = 31Z; holds_ = Row_plain.some_wrong l 1Z 5Z (-1_000Z) 10_000Z }; { Common_plain.code = 32Z; holds_ = Row_plain.wrong_at l 6Z (-60_000_000_000Z) 60_000_000_000Z }; { Common_plain.code = 33Z; holds_ = Row_plain.wrong_at l 7Z 1Z 1_000_000Z || Row_plain.wrong_at l 8Z 1Z 112_000_000Z }; { Common_plain.code = 34Z; holds_ = Row_plain.some_wrong l 9Z 2Z 1Z 1_000_000_000Z } ])} = Plain_slope.steep_checks_def l
let (plain_slope_steep_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Plain_slope.steep_right l a === (Common_plain.ends_right (Plain.amount l = 11Z && Plain_slope.steep_question l) (Plain_slope.steep_checks l) (match a with [ _; v; why ] -> Plain_slope.steep_says l v why | _ -> false) a)} = Plain_slope.steep_right_def l a
let (plain_slope_turn @ total) (label : t option) (from : t) (seen : t option) (sign : t) (bound : t) (new_ : t) : {ok : unit | Plain_slope.turn label from seen sign bound new_ === ({ Step_plain.asked = Row_plain.is_value label from; seen; sign; bound; new_; drops = false })} = Plain_slope.turn_def label from seen sign bound new_
let (plain_slope_step_right @ total) (label : t option) (x : Step_plain.turn) (state : t option) (d : t option) : {ok : unit | Plain_slope.step_right label x state d === (match state with Some state -> Step_plain.state_right label x state && Step_plain.distance_right x state d | None -> false)} = Plain_slope.step_right_def label x state d
let (plain_slope_moved @ total) (state : t option) : {ok : unit | Plain_slope.moved state === (Row_plain.is_value state 2Z)} = Plain_slope.moved_def state
let (plain_slope_three_say @ total) (start : t option) (steep : t option) (green : t option) (r : t option list) : {ok : unit | Plain_slope.three_say start steep green r === (match r with | [ label; last; s1; d1; s2; d2; s3; d3 ] -> let x1 = Plain_slope.turn start 5Z steep 4Z 1Z 6Z in let after1 = if Plain_slope.moved s1 then Some 6Z else start in let x2 = Plain_slope.turn after1 5Z green 0Z 150_000Z 7Z in let after2 = if Plain_slope.moved s2 then Some 7Z else after1 in let x3 = Plain_slope.turn after2 6Z green 0Z 300_000Z 7Z in let after3 = if Plain_slope.moved s3 then Some 7Z else after2 in Plain_slope.step_right start x1 s1 d1 && Plain_slope.step_right after1 x2 s2 d2 && Plain_slope.step_right after2 x3 s3 d3 && Row_plain.is_same label after3 && Row_plain.is_value last (if Plain_slope.moved s3 then 3Z else if Plain_slope.moved s2 then 2Z else if Plain_slope.moved s1 then 1Z else 0Z) | _ -> false)} = Plain_slope.three_say_def start steep green r
let (plain_slope_begins_with @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.begins_with l === (if Plain_slope.is_open l && Plain.is_number l 11Z && Plain.number_at l 11Z = 5Z then None else Row_plain.value_at l 11Z)} = Plain_slope.begins_with_def l
let (plain_slope_label_question @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.label_question l === (Plain_slope.steep_question l && Row_plain.is_word l 11Z && Common_plain.all_numbers l 12Z 4Z && Image_plain.images_there l 16Z 0Z (Plain.number_at l 15Z) 0Z)} = Plain_slope.label_question_def l
let (plain_slope_label_checks @ total) (l : Word_spec.word list) : {ok : unit | Plain_slope.label_checks l === (let own = Common_plain.first_reason (Plain_slope.steep_checks l) in let why = Common_plain.first_reason (Image_plain.images_checks l (Plain.number_at l 12Z) (Plain.number_at l 13Z) (Plain.number_at l 14Z) 16Z 0Z (Plain.number_at l 15Z) 0Z) in [ { Common_plain.code = own; holds_ = own <> 0Z }; { Common_plain.code = 27Z; holds_ = Row_plain.wrong_at l 11Z 0Z 255Z }; { Common_plain.code = why; holds_ = why <> 0Z } ])} = Plain_slope.label_checks_def l
let (plain_slope_label_say @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Plain_slope.label_say l a === (let k = Image_plain.july (Plain.number_at l 12Z) in let s = Image_plain.all_but_last (Plain.number_at l 13Z) k (k + 12Z) in let cloud = Plain.number_at l 14Z in let n = Plain.number_at l 15Z in match a with | _ :: v :: why :: wet :: green :: r -> Plain_slope.steep_says l v why && Image_plain.top_say l true cloud s 16Z n wet && Image_plain.top_say l false cloud s 16Z n green && Plain_slope.three_say (Plain_slope.begins_with l) v green r | _ -> false)} = Plain_slope.label_say_def l a
let (plain_slope_label_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Plain_slope.label_right l a === (Common_plain.ends_right (Plain_slope.label_question l) (Plain_slope.label_checks l) (Plain_slope.label_say l a) a)} = Plain_slope.label_right_def l a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (let k = Plain.number_at l 0Z in if k = 1Z then Plain_slope.steep_right l a else if k = 2Z then Plain_slope.label_right l a else Plain.alone a 2Z)} = Rule_plain.right_def l a
END
cat > $out/slopes/letters.ml <<'END'
let (at_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (line_end_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.line_end b i === (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_spec.chars b i stop === (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (lines_from_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.lines_from b i === (if 0 <= i && i < Iarray.length b then begin
      let e : int = Text_spec.line_end b i in
      Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then Text_spec.lines_from b (e + 1) else [])
      end else [])} = Text_spec.lines_from_def b i
let (blank_is @ total) (c : int) : {ok : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (cut_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (is_digit_is @ total) (c : int) : {ok : unit | Text_spec.is_digit c === (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_is @ total) (c : int) : {ok : unit | Text_spec.digit c === (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (digits_from_is @ total) (v : Bigint.t) (w : Text_spec.text) : {ok : unit | Text_spec.digits_from v w === (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else None)} = Text_spec.digits_from_def v w
let (number_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.number_in w === (match w with
      | [] -> None
      | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_in_def w
let (word_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.word_in w === (match w with [ 77 ] -> Word_spec.Word None | _ -> (match Text_spec.number_in w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd))} = Text_spec.word_in_def w
let (words_of_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.words_of l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_spec.words_of later | _ -> Text_spec.word_in w :: Text_spec.words_of later))} = Text_spec.words_of_def l
let (last_digit_is @ total) (v : Bigint.t) : {ok : unit | Text_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (digits_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.digits v rest === (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} = Text_spec.digits_def v rest
let (written_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (value_text_is @ total) (v : Bigint.t option) (rest : Text_spec.text) : {ok : unit | Text_spec.value_text v rest === (match v with None -> 77 :: rest | Some v -> Text_spec.written v rest)} = Text_spec.value_text_def v rest
let (line_text_is @ total) (l : Bigint.t option list) : {ok : unit | Text_spec.line_text l === (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.value_text v [ 10 ] | _ -> Text_spec.value_text v (32 :: Text_spec.line_text later)))} = Text_spec.line_text_def l
let (answer_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.answer_line t === (Text_spec.line_text (Question_spec.reply (Text_spec.words_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (answers_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.answers l === (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (output_is @ total) (b : Text_spec.characters) : {ok : unit | Text_spec.output b === (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (sort_of_is @ total) (c : int) : {ok : unit | Text_laws.sort_of c === (match c with
      | 32 | 9 | 13 -> Text_laws.Between | 10 -> Feed | 45 -> Text_laws.Minus
      | 48 -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z
      | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {ok : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (glued_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_is @ total) (b : Text_spec.characters) : {ok : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {ok : unit | Text_laws.cut_into b l === ((Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
let (solid_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_is @ total) (t : Text_spec.text) (w : Text_spec.text) : {ok : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_is @ total) (t : Text_spec.text) (l : Text_spec.text list) : {ok : unit | Text_laws.is_cut t l === (match l with
      | [] -> false
      | w :: more ->
      Text_laws.solid w
      && (match Text_laws.after t w with
      | None -> false
      | Some [] -> (match more with [] -> true | _ -> false)
      | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (value_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.value w === (match w with
      | [] -> Some 0Z
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.stands_for w === (match w with
      | [] -> None
      | [ _ ] -> Text_laws.value w
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (is_letter_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.is_letter w === (match w with c :: later -> c = 77 && (match later with [] -> true | _ -> false) | [] -> false)} = Text_laws.is_letter_def w
let (meaning_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.meaning w === (if Text_laws.is_letter w then Word_spec.Word None else match Text_laws.stands_for w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd)} = Text_laws.meaning_def w
let (said_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.said l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.said later | _ -> Text_laws.meaning w :: Text_laws.said later))} = Text_laws.said_def l
let (spoken_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.spoken l === (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.value_text v [] | _ -> Text_spec.value_text v (32 :: Text_laws.spoken later)))} = Text_laws.spoken_def l
let (whole_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.whole l === (match l with [] -> [] | v :: later -> Word_spec.Word v :: Text_laws.whole later)} = Text_laws.whole_def l
let (neat_is @ total) (place : int) (t : Text_spec.text) : {ok : unit | Text_laws.neat place t === (match t with
      | [ 10 ] -> 2 <= place
      | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest
      | 45 :: rest -> place = 0 && Text_laws.neat 1 rest
      | 77 :: rest -> place = 0 && Text_laws.neat 4 rest
      | 48 :: rest -> place <> 1 && place <> 3 && place <> 4 && Text_laws.neat (if place = 0 then 3 else 2) rest
      | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && place <> 4 && Text_laws.neat 2 rest
      | _ -> false)} = Text_laws.neat_def place t
let (bare_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (is_line_of_is @ total) (l : Bigint.t option list) (out : Text_spec.text) : {ok : unit | Text_laws.is_line_of l out === ((Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
let (kept_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Word_spec.Word v -> v :: Whole_laws.kept later | Word_spec.Odd -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_there_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Word_spec.Word _ -> Whole_laws.all_there later | Word_spec.Odd -> false))} = Whole_laws.all_there_def l
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {ok : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Text_laws.said (Text_spec.cut (Text_laws.bare out)) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there a && Rule_plain.right l (Whole_laws.kept a)))} = Whole_laws.line_right_def t out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
END
cat > $out/slopes/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
open Bigint
(* A cell with any heights, latitude, grid and limit that the rule allows is not refused. *)
let (met_height @ total) (v : {v : Bigint.t | -1_000Z <= v && v <= 10_000Z}) : {u : unit | Slope_spec.is_height (Some v) && Slope_spec.is_height None} =
  Slope_spec.is_height_def (Some v); Slope_spec.is_height_def None; Row_spec.is_between_def (-1_000Z) 10_000Z (Some v); Row_spec.is_between_def (-1_000Z) 10_000Z None; Window_spec.from_to_def (-1_000Z) v 10_000Z
let (met_cell @ total) (own : {v : Bigint.t option | Slope_spec.is_height v}) (west : {v : Bigint.t option | Slope_spec.is_height v}) (east : {v : Bigint.t option | Slope_spec.is_height v}) (south : {v : Bigint.t option | Slope_spec.is_height v})
    (north : {v : Bigint.t option | Slope_spec.is_height v}) (latitude : {v : Bigint.t | -60_000_000_000Z <= v && v <= 60_000_000_000Z}) (per : {v : Bigint.t | 1Z <= v && v <= 1_000_000Z}) (degree : {v : Bigint.t | 1Z <= v && v <= 112_000_000Z})
    (top : {v : Bigint.t | 1Z <= v && v <= 1_000_000_000Z}) (under : {v : Bigint.t | 1Z <= v && v <= 1_000_000_000Z}) : {c : Slope_spec.site | Slope_spec.cell_refusal c = 0Z} =
  let c = { Slope_spec.own; west; east; south; north; latitude; per; degree; top; under } in Slope_spec.cell_refusal_def c; Window_spec.from_to_def (-60_000_000_000Z) latitude 60_000_000_000Z; Window_spec.from_to_def 1Z per 1_000_000Z;
  Window_spec.from_to_def 1Z degree 112_000_000Z; Window_spec.from_to_def 1Z top 1_000_000_000Z; Window_spec.from_to_def 1Z under 1_000_000_000Z; c
(* The words of [n] images. *)
let rec (some_scenes @ total) (n : {n : Bigint.t | 0Z <= n}) :
    {l : Word_spec.word list | Cell_spec.words l = 6Z * n && Image_spec.up_to (6Z * n) l === l && Row_spec.past (6Z * n) l === [] && Image_spec.are_scenes l && Image_spec.scene_times (Image_spec.scenes_of l) && Image_spec.scene_values (Image_spec.scenes_of l)} =
  if n = 0Z then begin let l : Word_spec.word list = [] in Cell_spec.words_def l; Image_spec.up_to_def 0Z l; Row_spec.past_def 0Z l; Image_spec.are_scenes_def l; Image_spec.scenes_of_def l; Image_spec.scene_times_def []; Image_spec.scene_values_def []; l end
  else begin
    let r = some_scenes (n - 1Z) in let w = Word_spec.Word (Some 1Z) in
    let l5 = w :: r in let l4 = w :: l5 in let l3 = w :: l4 in let l2 = w :: l3 in let l1 = w :: l2 in let l = w :: l1 in let k = 6Z * n in
    Cell_spec.words_def l; Cell_spec.words_def l1; Cell_spec.words_def l2; Cell_spec.words_def l3; Cell_spec.words_def l4; Cell_spec.words_def l5;
    Image_spec.up_to_def k l; Image_spec.up_to_def (k - 1Z) l1; Image_spec.up_to_def (k - 2Z) l2; Image_spec.up_to_def (k - 3Z) l3; Image_spec.up_to_def (k - 4Z) l4; Image_spec.up_to_def (k - 5Z) l5;
    Row_spec.past_def k l; Row_spec.past_def (k - 1Z) l1; Row_spec.past_def (k - 2Z) l2; Row_spec.past_def (k - 3Z) l3; Row_spec.past_def (k - 4Z) l4; Row_spec.past_def (k - 5Z) l5;
    Image_spec.are_scenes_def l; Image_spec.scenes_of_def l; let one = Some 1Z in let x = { Image_spec.at_ = 1Z; share = one; marks = one; b3 = one; b4 = one; b8 = one } in let s = Image_spec.scenes_of r in
    Image_spec.scene_times_def (x :: s); Image_spec.scene_values_def (x :: s); Window_spec.is_time_def 1Z; Window_spec.from_to_def 0Z 1Z 10_000_000_000_000Z; Image_spec.is_share_def one; Image_spec.is_quality_def one; Image_spec.is_band_def one;
    Row_spec.is_between_def 0Z 100_000_000Z one; Row_spec.is_between_def 0Z 65_535Z one; Row_spec.is_between_def (-1_000_000_000Z) 1_000_000_000Z one; Window_spec.from_to_def 0Z 1Z 100_000_000Z; Window_spec.from_to_def 0Z 1Z 65_535Z; Window_spec.from_to_def (-1_000_000_000Z) 1Z 1_000_000_000Z; l end
[@@decreases n]
let (scenes_read @ total) (n : {n : Bigint.t | 0Z <= n && n <= 10_000Z}) (r : {l : Word_spec.word list | Cell_spec.words l = 6Z * n && Image_spec.up_to (6Z * n) l === l && Row_spec.past (6Z * n) l === [] && Image_spec.are_scenes l && Image_spec.scene_times (Image_spec.scenes_of l)
    && Image_spec.scene_values (Image_spec.scenes_of l)}) : {u : unit | match Image_spec.images_read 0Z n 0Z r with Some x -> Image_spec.images_refusal 2_020Z 330Z 40Z 0Z n 0Z x = 0Z | None -> false} =
  Image_spec.images_read_def 0Z n 0Z r; Image_spec.up_to_def 0Z r; Row_spec.past_def 0Z r; Window_spec.are_images_def []; Window_spec.images_of_def [];
  let x = { Image_spec.radar = []; scenes = Image_spec.scenes_of r; world = [] } in Image_spec.images_refusal_def 2_020Z 330Z 40Z 0Z n 0Z x; Window_spec.are_times_def []; Image_spec.radar_values_def []; Class_spec.are_classes_def [];
  Window_spec.from_to_def 1_970Z 2_020Z 2_199Z; Window_spec.is_zone_def 330Z; Window_spec.from_to_def (-720Z) 330Z 840Z; Image_spec.is_share_def (Some 40Z); Row_spec.is_between_def 0Z 100_000_000Z (Some 40Z); Window_spec.from_to_def 0Z 40Z 100_000_000Z
(* A question of a label with [n] images, for each [n] that the rule allows, with any start that is a class and any cell that is not refused. Its answer begins with 0 and goes on. *)
let (met_label @ total) (n : {n : Bigint.t | 0Z <= n && n <= 10_000Z}) (start : {v : Bigint.t option | Row_spec.is_class v}) (c : {c : Slope_spec.site | Slope_spec.cell_refusal c = 0Z}) :
    {l : Word_spec.word list | match Question_spec.reply l with Some why :: _ :: _ -> why = 0Z | _ -> false} =
  let r = some_scenes n in let t = Word_spec.Word start :: Word_spec.Word (Some 2_020Z) :: Word_spec.Word (Some 330Z) :: Word_spec.Word (Some 40Z) :: Word_spec.Word (Some n) :: r in
  let l10 = Word_spec.Word (Some c.Slope_spec.under) :: t in let l9 = Word_spec.Word (Some c.Slope_spec.top) :: l10 in let l8 = Word_spec.Word (Some c.Slope_spec.degree) :: l9 in let l7 = Word_spec.Word (Some c.Slope_spec.per) :: l8 in
  let l6 = Word_spec.Word (Some c.Slope_spec.latitude) :: l7 in let l5 = Word_spec.Word c.Slope_spec.north :: l6 in let l4 = Word_spec.Word c.Slope_spec.south :: l5 in let l3 = Word_spec.Word c.Slope_spec.east :: l4 in
  let l2 = Word_spec.Word c.Slope_spec.west :: l3 in let l1 = Word_spec.Word c.Slope_spec.own :: l2 in let l = Word_spec.Word (Some 2Z) :: l1 in
  Row_spec.past_def 11Z l; Row_spec.past_def 10Z l1; Row_spec.past_def 9Z l2; Row_spec.past_def 8Z l3; Row_spec.past_def 7Z l4; Row_spec.past_def 6Z l5; Row_spec.past_def 5Z l6; Row_spec.past_def 4Z l7; Row_spec.past_def 3Z l8; Row_spec.past_def 2Z l9; Row_spec.past_def 1Z l10; Row_spec.past_def 0Z t;
  Question_spec.reply_def l; Slope_spec.label_reply_def l; Slope_spec.cell_in_def l; scenes_read n r;
  Slope_spec.label_answer_def (Slope_spec.steep_of c) start 2_020Z 330Z 40Z (Image_spec.scenes_of r); Image_spec.images_read_def 0Z n 0Z r; Image_spec.up_to_def 0Z r; Row_spec.past_def 0Z r;
  l
END
voxc=$native/areas/voxc; strict="-O3 -w +228-222-226 -warn-error +228"
# Warning 228 names a trusted step: here it is an error, but for the shared files of native/zones, whose steps trusted.py allows. Slow calls of
# ghost functions (222) and names that only a proof uses (226) are no mistake.
proved() {      # PROGRAM
  local p=$1 m b; own=(); shared=(); cd $native
  for m in $(files $p); do
    b=${m##*/}
    case $m in
      vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/$p/; (cd $out/$p; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
      zones/*) cp $m.ml $out/$p/; shared+=($b.ml); (cd $out/$p; $voxc -O3 -w -222-228 -c $b.ml) ;;
      */*) cp $m.ml $out/$p/; own+=($b.ml); (cd $out/$p; $voxc $strict -c $b.ml) ;;
      *) cp image_chains_2/$p/$m.ml $out/$p/; own+=($b.ml); (cd $out/$p; $voxc $strict -c $b.ml) ;;
    esac
  done
  cp image_chains_2/$p/run.ml $out/$p/; cd $out/$p; for m in $written; do $voxc $strict -c $m; done
}
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The two names at the end are those that it uses without one: the contract holds [reply] and [windows_reply] by the laws of right answers.
marks() { "$python" -I -B $native/image_chains_2/marks.py "$@"; }
written="contract.ml words.ml letters.ml premises.ml"; proved month
set -f; marks "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml window_plain.ml plain_range.ml plain_forest.ml plain_scene.ml plain_month.ml rule_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml stored_spec.ml sheet_spec.ml plain_stored.ml chain_spec.ml seat_laws.ml chain_laws.ml expect_laws.ml order_laws.ml -- Question_spec.reply Window_spec.windows_reply; set +f
proved slopes
set -f; marks "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml window_plain.ml class_plain.ml row_plain.ml vote_plain.ml step_plain.ml tree_plain.ml image_plain.ml plain_slope.ml rule_plain.ml -- cosine_spec.ml text_spec.ml text_laws.ml whole_laws.ml -- Question_spec.reply; set +f
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and the examples.py and effects.py of both programs, runner_test.py, long_lines.py and against_reference.py did not run"; finish; }
# Only what stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
for p in $programs; do
  cmx=($(for m in $(files $p); do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done)); (cd $out/$p; $voxc $strict "${cmx[@]}" run.ml -o ../image_chains_2_$p); done
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/image_chains_2/$t.py $out; done
for t in examples effects; do "$python" -I -B -X pycache_prefix=$out/none $native/image_chains_2/slopes/$t.py $out; done
"$python" -I -B -X pycache_prefix=$out/none $native/image_chains_2/against_reference.py 1 50
finish
