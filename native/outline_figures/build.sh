#!/bin/bash -p
# Checks everything, links the program to native/build/outline_figures/outline_figures, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, a name with another folder in front is that file of native/, and the others are in this folder. With In_places: in front a file is compiled as
# in_places__Name.ml, so that files with one name in two folders are in one program. The files themselves are not changed.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/outline_figures; vox=$native/../.tools/vox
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
  [ -z "$second" ] || echo "the second program was NOT compared, as these files are not here:$second"
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray vox/vox_real zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec overlaps/area_spec near/number_spec watershed_texts/word_spec watershed_texts/cell_spec watershed_texts/side_spec shape_chains/land_spec In_zones:zones/zone_spec In_zones:zones/outline_spec In_zones:zones/zone In_places:outline/outline_spec In_places:places/bytes_spec In_places:places/form_spec In_places:places/shape_spec In_places:places/region_spec In_places:places/site_spec In_places:places/shape_laws In_places:places/shape_code In_places:places/region_laws shape_chains/areas_spec shape_chains/quick_area shape_chains/handed shape_chains/villages_spec In_chains:shape_chains/asked_form In_chains:shape_chains/reading In_shapes:shapes/shape_spec In_shapes:shapes/cell_spec In_shapes:shapes/map_spec In_streams:recharge/fraction_spec In_streams:recharge/region_spec In_streams:recharge/stream_spec shape_chains_2/body_spec towns_spec round_spec wide_spec named_spec asked_form reading question_spec round_code wide_code named_sorting named_code index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program In_shapes:shapes/text_order In_shapes:shapes/meet_spec In_shapes:shapes/census_spec In_shapes:shapes/question_spec In_shapes:shapes/point_laws In_shapes:shapes/distance_laws In_shapes:shapes/parity_laws In_shapes:shapes/sort_laws In_shapes:shapes/slab_laws In_shapes:shapes/row_laws In_shapes:shapes/cell_laws In_shapes:shapes/side_laws In_shapes:shapes/held_laws In_shapes:shapes/in_laws In_shapes:shapes/good_laws In_shapes:shapes/frame_laws In_shapes:shapes/area_laws In_shapes:shapes/quick_area In_places:places/name_spec In_places:places/refusal_spec In_places:places/shapes_plain In_places:places/site_plain watershed_texts/plain shape_chains/land_plain shape_chains/land_laws shape_chains/villages_plain shape_chains/areas_plain shape_chains/areas_laws shape_chains/centre_laws In_shapes:shapes/plain In_shapes:shapes/plain_maps In_shapes:shapes/plain_laws In_shapes:shapes/maps_laws In_streams:recharge/region_laws In_streams:recharge/real_laws In_streams:recharge/share_laws In_streams:recharge/raster_spec In_streams:recharge/raster_plain In_streams:recharge/stream_plain In_streams:recharge/raster_laws In_streams:recharge/stream_laws shape_chains_2/body_plain shape_chains_2/body_laws towns_plain towns_laws round_plain pi_spec round_laws named_plain named_laws rule_plain rule_laws answer_plain answer_laws item_plain item_laws length_laws watershed_texts/place_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < outline_figures/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
capital() { printf '%s%s' "$(printf %s "${1:0:1}" | tr a-z A-Z)" "${1:1}"; }
# The name under which a line of order.txt is compiled, and its file.
name() { local m=${1##*/}; case $1 in In_*:*) m=${1%%:*}; m=i${m#I}__$(capital "${1##*/}") ;; esac; echo "$m"; }
place() { local m=${1#In_*:}; case $m in vox/*) echo "$vox/verification/library/${m#vox/}.ml" ;; */*) echo "$m.ml" ;; *) echo "outline_figures/$m.ml" ;; esac; }
groups=$(echo $files | tr ' ' '\n' | sed -n 's/^\(In_[a-z_]*\):.*/\1/p' | sort -u)
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here, and is
# held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
866c48aa99c36337bd7216008deeeeb8e12dee11b881482710cc4a71e3a383a4 outline_figures/marks.py
97bb72bfb29945fd3822c255d7c76bd6aa01eed20eff35e6be242ea4fa69acbf outline_figures/model.py
d1d9c10e69d37a434eec966a198b2127e2bf454e03e4c10552c3b2e580a367e9 outline_figures/examples.py
1e4ec4d0292c9e5959973c8cbcb4f91fb0d33f51f9e13b4b70fe962c9a41e51f outline_figures/effects.py
745c27af0b2d08dcb7022e06349f82a456242e39afaa4b46710060f7a91bec99 outline_figures/runner_test.py
d6d241cc6cf4f20257f5d02353e451950fc9ced97c5583d200206665a3e9bf43 outline_figures/long_lines.py
0a4ca4ced656ccdd66210c8316a1032ac11cb9be15b6817750ab8d36e2b037ed outline_figures/breaks.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/outline_figures/'; for m in $files; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo "^native/$m\\.ml:" ;; esac; done)
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: a file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $files run; do case $m in (*/*) ;; (*) echo $m.ml ;; esac; done; for m in against_reference breaks effects examples long_lines marks model runner_test; do echo $m.py; done; for m in order.txt build.sh README.md lean __pycache__; do echo $m; done)
strange=$(ls -A outline_figures | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A outline_figures/lean | grep -v -x -E '(Asked|Circle|Look|Results)\.lean|Asked\.txt|check\.py|wide|__pycache__' || true); [ -z "$strange" ] || { echo "a file of lean that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A outline_figures/lean/wide | grep -v -x -E '(Asked|Results|Hull|Margin|Places|Wings|Lines|Open|Sheets|Bands|AreaIn)\.lean|Asked\.txt|(check|translate)\.py|__pycache__' || true); [ -z "$strange" ] || { echo "a file of lean/wide that build.sh does not know: $strange"; exit 1; }
for f in outline_figures areas trusted.py $(for m in $files run; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo ${m%/*} $m.ml ;; (*) echo outline_figures/$m.ml ;; esac; done | tr ' ' '\n' | sort -u) outline_figures/{marks,model,examples,effects,runner_test,long_lines,breaks}.py outline_figures/order.txt outline_figures/lean outline_figures/lean/{Asked,Circle,Look,Results}.lean outline_figures/lean/check.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In the files of the proof each name is that of one thing. No file has the name of a module of the compiler or of another file, and none of this folder has a module,
# opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
library=$("$VOX" -where)
twice=$(for m in $files $groups run contract readers words older letters premises; do name $m; done | tr A-Z a-z | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
for m in $files $groups run contract readers words older letters premises; do
  b=$(name $m); [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $files run; do case $m in */*) continue ;; esac; f=outline_figures/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. The files of other folders are used as they are there. These
# are the checksums of the texts that were read, and each file of another folder in the list has to have one.
held=
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file has changed: $file $sum"; exit 1; }; held="$held $file "; done <<END
7612ca73e13e5c363d71f650424499be3c30936fbdb07c8ce2156a9c9a36a58c outline_figures/run.ml
b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f ground/ground_spec.ml
d3fd0527eab516c9e6ede17a3197bc76941e85190dff86f2e306c5cd082a16e4 near/number_spec.ml
c010f6122954f1b7e3a01c58e20d1c197f858a194825090512029aef150c7149 outline/outline_spec.ml
6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6 overlaps/area_spec.ml
4bab6f89b9fcfe673e3975381eb68f14dd2c05d3d69b742842b24a4b1adb7255 places/bytes_spec.ml
a21e8daf6c78ee185edbf2ec4825a3dfebbda19910649dd259c99e825026a271 places/form_spec.ml
ca2b12354759daa223efedbbb95576fba91b6dab68d913052c53d014356f1d97 places/name_spec.ml
d9ad21f39e7f528b5bdfbc38f653d93ef4e6fbc53da91d725c09ea473513711d places/refusal_spec.ml
830667ddce7d9f8a72637b2fbc3d55272bb1f47e46238922282950e511ddbd6f places/region_laws.ml
44b7b66ac3b15913fb638212e614cc5f1de09885f415e01da4014fac0ea7e6cd places/region_spec.ml
2f7ab7b328452e34b9272b721dcb1da83febf5e35e43bc1ad753efa553c67875 places/shape_code.ml
47bc3d247dccdc043a441e393b558eb69be1798f70b0a8d81268266cb0f190c3 places/shape_laws.ml
73ce9e84f4ab6c2222e01db0646daab0641a6dbd63db8a8f802c0b23c93f5bc7 places/shape_spec.ml
8f1ce5bfa10602044d1fc71fa51c08005b9c75fe57cc647dcdb5c6ab174b2670 places/shapes_plain.ml
ad195d04ac5dc602f6333acfd4888a173ef66e289dcdf7b26368a58a85da94ed places/site_plain.ml
c9cbea0e96ca26531d9dfdd665698f8e1c6ee3c11dda67b9f12cb0090d6f43c1 places/site_spec.ml
fa0220572da3ad15b8c460f9ab03edf25c33867768aff480a0667c660fc781e3 recharge/fraction_spec.ml
56f934fc0e44512f3ae186f49f6bbb2c4e2488f077edb8efcc213a977c1049a7 recharge/raster_laws.ml
b980614a82748e8ce7af78e6fa028402500d8847001db0db6d96fa78dd265e9c recharge/raster_plain.ml
6d8cfffadaa08851e692f9fd724a19e02a00ee6dda116c07370f252e986b42f4 recharge/raster_spec.ml
5069fa3fc49b189ae58e44fa628313934672995d6a2b41094e998c19a39b2903 recharge/real_laws.ml
657545974605f216e37f35ff2cc48714f18bc141c20c8f146f9ce8144dd3be32 recharge/region_laws.ml
f0f7eede9fcfaf8197e27929e468f9d7241935600bbfef6072458681189dda59 recharge/region_spec.ml
ef465e72f79611f450bf2827cca6477d3a3859ddcef8e4bc09bb2caa077d3042 recharge/share_laws.ml
9aca3c090c33588d568f765c7f754dfa4d9999304f1b9453cfabedde9471967e recharge/stream_laws.ml
2d148b3fd14c9560bcb54709a3b4aada9449ae6b2b2231cd1dcd9e449473b3d4 recharge/stream_plain.ml
3782ee21e33c34ca2e047bd3f4cb5547e61fb537febef83c5c515aefa8710cb8 recharge/stream_spec.ml
e51db0bd5c605b22de01b0e080977d846f8f466849986e277069349b37cab9a7 shape_chains/areas_laws.ml
18834a65ca04bd9994d7a0d889e5e4e0dbfa7192bedee7a5e761226964b11d99 shape_chains/areas_plain.ml
58b9910b5a8419bc23ff03be9adbd21c43caff9e5e07661fa8fc9b9e527e83f6 shape_chains/areas_spec.ml
285e1cd9a50d310763963e2a30076ef2f652b0e6ed9ce3bbe492cc34c1cde79e shape_chains/asked_form.ml
d6452f95b1ebb22f0808510b3f861b0ad40feed48fc373a7c01b568373810b2c shape_chains/centre_laws.ml
3a13b703614bec9bfcfcff51aefffb14a03fc3a92ce159e4a97a64aabe156311 shape_chains/handed.ml
e37a64615f30462dd3fe239b6b4ffd51f922bb9fa6ab5a2be9f5024f29399ce0 shape_chains/land_laws.ml
1cc2bc35b8318638b8f0b40486cab128514176fed6a18c9edf63b575e033f1eb shape_chains/land_plain.ml
4723854834e6114ac294c08ffbdf1f8e2569660db1e72df46fbfa42af01eb0c4 shape_chains/land_spec.ml
25022b078957fa795915472689f10779ef8076668d4940db69331a1554914f70 shape_chains/quick_area.ml
f4e57b9b4260fd44452b5103af755fee1d2c47d913d606894e6f060f91d82fd6 shape_chains/reading.ml
cfb19be47d00b35fcd5143eaf80ff0602fb0a8d433145d441d7e434f541926b3 shape_chains/villages_plain.ml
519d6a10c1945baf5d61e331405d8fdaeb9bee6d021d829d74951448d1dd8d15 shape_chains/villages_spec.ml
e316c073effb4a03d1b1aec380f0813eef36838fd2d082f390fff2af96ce4705 shape_chains_2/body_laws.ml
a488096cba1dabc6ded0bdb826256540da37910f4b063f53e874afd278ff2a3f shape_chains_2/body_plain.ml
2c375e5f9c5258b65dba0380bb0d2f7d62d419be1e33eaf4c785cea630c03f57 shape_chains_2/body_spec.ml
a81617821f08d2192268a44d8cc29fefcdc5ecbd2461a2c9f6a4260ce7075882 shapes/area_laws.ml
3fd2807caa333b54329e469598aa14953a70478243de89f1a45c2108dec97e91 shapes/cell_laws.ml
30c0c87b802b4e56b4fbdb45ef957d0cdb834771cad3704321d31be1756e5ce1 shapes/cell_spec.ml
ea4eda9b66a035bb6902fab950bb10abf8c72e7448320e3378af0f0e231d119b shapes/census_spec.ml
0c0fa1205a64870ca3bcdbfbce69e48a80a0df7ff2d8f8f5ceaef18e60bb49e6 shapes/distance_laws.ml
3a7b80002f26da40a7e8b2c6531578b893281c4d79b71c7128e34201a63bb134 shapes/frame_laws.ml
3fcb608e4bee3b2211e33d8eaf0cd02e33cd1a8a1bf799acf1c3c46bd84e2a90 shapes/good_laws.ml
12b5628d35846c405b316efd85b279a7b3cada61284b4040667c949da3b4fd90 shapes/held_laws.ml
df96e6c9990ad87fb52710ecf89b7613c38e399495767cc618c507c8d6344223 shapes/in_laws.ml
fb6d122652a0e93fa3a1d451bf509714730054a0c9ef791edbbae412683a568b shapes/map_spec.ml
0131ddf709209d48c23fe269fcac45f73952fc8dc53c843553aa961c4012bd24 shapes/maps_laws.ml
7b9e0980279c4424be1fdaf98becbbcc517ac1d3da17f62a32cb956a7a763603 shapes/meet_spec.ml
ce81983e225462328f851d9c8e20d82ae42047763dd09aa387599812ba70d98d shapes/parity_laws.ml
90bbfb0460bb050d9898c1d42294ecadd425763f819e843f59c625be75086481 shapes/plain.ml
13eaa750817f37c43b007470ab4b0d8a13be66641d03542701cc51b028ed2db4 shapes/plain_laws.ml
7525822c5a3ca15ddfc88cb1f3f4ee3c148a40c33d9915713bef6a5f96c01070 shapes/plain_maps.ml
14972e56a9e6e32b6b9e48f65ff4f51a1d4a13de0bb455462fa60f49b65240a9 shapes/point_laws.ml
e54cac909c7504aa2e8acad4f1b5346468e124dd32f0a1823292ef14d75d4a11 shapes/question_spec.ml
71ca61872110c942803fce55df9eb8612baf49e7a3e44fada00e0bd2cd001c9b shapes/quick_area.ml
b29dcc65128b269440e8e1d876e6debce30c68cfc807a2f5b7744325c36b9973 shapes/row_laws.ml
ee10eb99ec19e8a08d7c7b86e236142a0ae09f5b8f572d06d0e4e3c1c620f13a shapes/shape_spec.ml
ac2e4781c4ac881938bbdca11e9694263d05965c8779f27caecd52b61baac43c shapes/side_laws.ml
5d524e88c80258edaedf7175b86d9e86211412691c987c843f3da31306a23aa1 shapes/slab_laws.ml
3f477aa3dc287ea6886a23a4a8b9cb168495352a39cd037e4004064deb75b8c1 shapes/sort_laws.ml
de371dc86deca74ae27a1b4193de9b5c878bdfee7ea3e7adb21e06fd907c5dd5 shapes/text_order.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
8da0392efa49d0d55e383ae5270147eecee4a62b4078741155434d853e193536 watershed_texts/side_spec.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
779628b06e36ce5b7384d639de84020a57902c7dea745957d22fd17e4456aa93 zones/maps_spec.ml
6ca12d89c75e48a6d99ab7d5c634781937cfe348260a54e115171d63fd519875 zones/outline_spec.ml
a966c49817f82aeae23810fb1ecff436cff5ca1aa893ca6560c3f2e811d6e4b9 zones/real_spec.ml
29bfe082709f293a0bf68a594a0436fc806f3699bd708444103c2be6e08efbc8 zones/walk_spec.ml
b1dfe8fd7ae5427529345e1e1e451e91f8a75c5241dae9b9aa5286bcfb455974 zones/zone.ml
001b629a538348b1f3c7ec3ca4f8782cfd6ad2041aed7a8a0a11a5b9217662e7 zones/zone_spec.ml
END
for m in $files; do m=${m#In_*:}; case $m in vox/*) ;; */*) case $held in *" $m.ml "*) ;; *) echo "no checksum for $m.ml"; exit 1 ;; esac ;; esac; done
# What Lean proves speaks of the text of pi_spec.ml, which lean/check.py translates, and of that of wide_spec.ml, which lean/wide/check.py translates. It needs Mathlib and is a step of its own, so here stand the checksums of the files
# for which it passed. After a change to one of them lean/check.py has to pass, and then the line changes.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file that lean/check.py or lean/wide/check.py has passed has changed, run it again: $file $sum"; exit 1; }; done <<END
364c70c85d230cd8c9c1792f55de41e8eb41399e227c6a66b1bcd25d19f8a6b2 outline_figures/pi_spec.ml
dd7f535910a3b0dcaed833e14943df3b4b0e881739c0c877c4c5a7db101ffe42 outline_figures/lean/Asked.lean
7f1ad6597436369ddf32b611d153a821b2abb14b49cfb272b192b9f379e776ed outline_figures/lean/Asked.txt
5dfe75be6561bfe16611a0b636e4ec0b78fc124c74a33ecab7e40b81eeeebee6 outline_figures/lean/Circle.lean
622cb098454e108c9a6eaab1aa63cfcb1aa213f83bd44aa780340f94f2d78c44 outline_figures/lean/Results.lean
d561770bed7555ab6abfd436cbb82bae375731b95bd388d155ac343bb2c7a7d0 outline_figures/lean/Look.lean
fe7826c9f316f494f65cacc8fce686f5428183075fdb5b06ceea0956a552ffb9 outline_figures/lean/check.py
f5f2b4cb12b4d60ee5dfb9eed59cfc7fb7713f68aca19ced8a377082843651a7 zones/lean/translate.py
7645cb67ad9f7a3c7ae4b3dd7e9316f9c3d87b2db9018306bd664fdd7abf0fca outline_figures/wide_spec.ml
aa43da0a1939e997d42e20b210f3e57d67727e71fe0eebc867a24c891d3a2203 outline_figures/lean/wide/Asked.lean
eab8891779ba8c0e3514e6dbf9f2fff2ab6a1c77173c4fc5cda59781591c3c9e outline_figures/lean/wide/Asked.txt
6d2b0d28b325dc49c1e47a15cb03af00a6ba2ca7b7d246e445172688d6fa63ae outline_figures/lean/wide/Results.lean
809fa37a4d1d50fa814dc6ebc385592b9ffcc05762cf64e0e6b4e26149b6ba81 outline_figures/lean/wide/Hull.lean
33630b1346d692fcd8fd9139a9b2e2940a47f237f4ce810252708421d8d8c208 outline_figures/lean/wide/Margin.lean
b5b2795f97b01cfe78c46c8dcdf488b8f28dd232e3c8955ee364f78df2723062 outline_figures/lean/wide/Places.lean
2c254908decd652d1c6da4168c04b336abe8c61e682cda2b0ba0c98c87048988 outline_figures/lean/wide/Wings.lean
57f3a8fddf53d0d789c6c6a65056ac08cca1c8a7d298f50c45251e5d83dfed91 outline_figures/lean/wide/Lines.lean
fdc9ea8fed5a79c7020e6a312c66b2940e231feb564b3591372ffa65fea8cb7b outline_figures/lean/wide/Open.lean
5cbbe86fda000e1e2f8d0df6684bb2179bf8e089be2deb5493c69e31ba1aae7a outline_figures/lean/wide/Sheets.lean
3daf182214a8821503f4d738ea67c782cc35d9a3e5fcd757e1fba97c2870f9fd outline_figures/lean/wide/Bands.lean
1117455eda363277743f8073f1b2f7207d7a138e898e61bf4cf78a135539c321 outline_figures/lean/wide/AreaIn.lean
41ce572fb0cc713f05e70f5188d2d37887e08f42598bfb6d8ea6c71635795fbe outline_figures/lean/wide/translate.py
8b7af32a51315f7bcced418c06d1b70eecf8186352238a6aeddf242cf21346c7 outline_figures/lean/wide/check.py
END
# The second program by another author is compared by against_reference.py, at the end. Each of its files that is there has the checksum of the text that was compared, and so has
# against_reference.py. When one of them is missing nothing is compared, and the last line of build.sh says so.
second=
while read -r known file; do
  if [ ! -e "$file" ] && [ ! -L "$file" ]; then second="$second ${file#../}"; continue; fi
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ ! -L "$file" ] && [ "$sum" = "$known" ] || { echo "a file of the comparison with the second program is another one: ${file#../} $sum"; exit 1; }
done <<END
030b729c780ab2fe56fc09c410be1153897c4b2850c538448ca6de9e7f6359af outline_figures/against_reference.py
80c609126f0eb6dc44211b12029e4642152ca542eb70d307ba0493e26b417de7 ../reference/outline_figures/made_up.py
275a6a61bbae952d078f1f8c48a81c672f4463503c113b5a50445e196d3d73c9 ../reference/outline_figures/outline_figures.py
b6a09444a94ee2c6ed7e1b1628d23afaf00f6d0cf37c80035df7366120bd0e3f ../reference/named_features/made_up.py
50833b729d0e5b84088b0813b59cfc282a74cc7564830585021eed959310f492 ../reference/named_features/named_features.py
bbec9f584632639723b2209f09fa9c8751e2ee7d78c73cfa4634f91ab4ad3285 ../reference/shape_chains/made_up.py
47413580af107f9607fab8d5ee3ac9a1537bd2319682e0506d2a22777163a5fe ../reference/shape_chains/shape_chains.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of ten of its files.
# vox_real, the real numbers of the solver, has its own checksum, that of native/recharge. They are used in proofs only.
arrays=$(for m in $files; do case $m in (vox/vox_real) ;; (vox/*) cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml ;; esac; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
reals=$(cat $vox/verification/library/vox_real.mli $vox/verification/library/vox_real.ml | shasum -a 256)
[ "${reals%% *}" = 3795bdb991e274edaad45ce155ca14f57ee8038ee9f508ac49db0772f7a59137 ] || { echo "the real numbers of Vox have changed: $reals"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program gives, one after the
# other until there is none, are those of the definition; each is right by the second statement for the line of the input in its place, from the numbers of the
# question to its figures; no other lines are; and an input can be cut into lines, and a line into words, in this way only. readers.ml says what the answers are in comparisons.
# Further sections of the rule can come into this folder: each has its files in order.txt, its kind of question in asked_form.ml and rule_plain.ml, and its laws here.
cat > $out/contract.ml <<'END'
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

(* The types of a question. Each value of them is made of any parts: a corner of two numbers, an outline of lists of lists of lists of corners. *)
let (corner_of @ total) (x : Bigint.t) (y : Bigint.t) : Area_spec.corner = { Area_spec.x; y }
let (outline_of @ total) (o : Area_spec.corner list list list) : Land_spec.outline = o
let (towns_of @ total) (axis : Bigint.t) (region : Land_spec.outline list) (places : Area_spec.corner option list) : Towns_spec.towns = { Towns_spec.axis; region; places }
let (basin_of @ total) (area : Bigint.t) (rim : Land_spec.outline) (stored : Bigint.t option) : Round_spec.basin = { Round_spec.area; rim; stored }
let (question_of_towns @ total) (s : Towns_spec.towns) : Asked_form.question = Asked_form.Towns s
let (question_of_a_basin @ total) (b : Round_spec.basin) : Asked_form.question = Asked_form.Round b
let (question_is @ total) (q : Asked_form.question) : {u : unit | match q with Asked_form.Towns s -> q === Asked_form.Towns s | Asked_form.Round b -> q === Asked_form.Round b | Asked_form.Named n -> q === Asked_form.Named n} = ()
(* How many things a list has. *)
let (many_is @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Land_spec.many l === (match l with [] -> 0Z | _ :: r -> Bigint.( + ) 1Z (Land_spec.many r))} = fun l -> Land_spec.many_def l
(* The format: the line of a question is read as this question, and a line in which a question is read is the line of it. *)
let (written_is_read @ total) (q : Asked_form.question) : {u : unit | Reading.question_in (Asked_form.asked q) === Asked_form.Question q} = Reading.question_back q
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Reading.question_in l with Asked_form.Question q -> l === Asked_form.asked q | Asked_form.Nothing -> true} = Reading.line_is_asked l
(* What is given for a question is right for it, from its own numbers to its figures, and nothing else is. *)
let (right_for_it @ total) (q : Asked_form.question) : {u : unit | Rule_plain.right_for q (Question_spec.reply (Asked_form.asked q))} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q (Question_spec.answered q)
let (no_other_for_it @ total) (q : Asked_form.question) (a : {a : Bigint.t option list | Rule_plain.right_for q a}) : {u : unit | a === Question_spec.reply (Asked_form.asked q)} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q a
(* The whole root that the second statement takes of a number: the largest whole number whose square is not above it. *)
let (root_is @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (q : {q : Bigint.t | Bigint.( <= ) 0Z q && Bigint.( <= ) (Bigint.mul q q) n && Bigint.( < ) n (Bigint.mul (Bigint.( + ) q 1Z) (Bigint.( + ) q 1Z))}) :
    {u : unit | Body_plain.whole_root n === q} = Body_plain.whole_root_def n; Body_laws.one_root n (In_zones__Zone.root_of n) q
END
cat > $out/readers.ml <<'END'
(* What the answers of the program are, for a reader: for each question, with lists of any length. [reply] of the line of a question is what the program gives for it, and [out a i] is
   the value of an answer behind [i] others. An answer to a question that is not refused begins with 0, and only of these something is said. *)
open Bigint

(* {1 Section 2}  The values of place [i], counted from 1, are its side, behind 2 i - 1 others, and its reason behind it. *)

(* The side by comparisons. A is region_total 0, twice the area in square units, and region_total 1 and 2 are 3 A times the longitude and the latitude of the middle. So a place [c]
   is east of it when 3 A x is above region_total 1. [axis] 1 is `single` and 0 is `centre`. *)
let (side_of_a_place @ total) (q : Towns_spec.towns) (i : {i : t | 1Z <= i}) (c : {c : Area_spec.corner | Answer_plain.place_at i q.Towns_spec.places === Some (Some c)}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in let v = Plain.out a (2Z * i - 1Z) in let reason = Plain.out a (2Z * i) in let area = Towns_plain.region_total 0Z q.Towns_spec.region in
      let px = 3Z * area * c.Area_spec.x in let py = 3Z * area * c.Area_spec.y in let x = Towns_plain.region_total 1Z q.Towns_spec.region in let y = Towns_plain.region_total 2Z q.Towns_spec.region in
      not (Plain.out a 0Z === Some 0Z) || (if area <= 0Z then v === None && reason === Some 5Z
        else reason === Some 0Z && (v === Some 2Z) === (x < px && y < py) && (v === Some 4Z) === (x < px && py < y) && (v === Some 6Z) === (px < x && py < y) && (v === Some 8Z) === (px < x && y < py)
          && (if q.Towns_spec.axis = 1Z then (v === Some 1Z) === (px = x && y < py) && (v === Some 3Z) === (x < px && py = y) && (v === Some 5Z) === (px = x && py < y) && (v === Some 7Z) === (px < x && py = y) && (v === Some 0Z) === (px = x && py = y)
              else (v === Some 0Z) === (px = x || py = y)))} =
  Answer_laws.reply_is q; if Question_spec.refusal (Asked_form.Towns q) = 0Z then (Answer_laws.blank_place q i; if 0Z < Towns_plain.region_total 0Z q.Towns_spec.region then Answer_laws.side_compares q i else ()) else ()
(* A place that is not there has no side: 4, or 5 when the region has no middle. *)
let (blank_has_no_side @ total) (q : Towns_spec.towns) (i : {i : t | 1Z <= i && Answer_plain.place_at i q.Towns_spec.places === Some None}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in
      not (Plain.out a 0Z === Some 0Z) || Plain.out a (2Z * i - 1Z) === None && Plain.out a (2Z * i) === Some (if Towns_plain.region_total 0Z q.Towns_spec.region <= 0Z then 5Z else 4Z)} =
  Answer_laws.reply_is q; if Question_spec.refusal (Asked_form.Towns q) = 0Z then Answer_laws.blank_place q i else ()
(* Of two places the one that is farther east, or as far, is not said to be west when the other is not, and is said to be east when the other is; and so for each direction. *)
let (farther_is_farther @ total) (q : {q : Towns_spec.towns | q.Towns_spec.axis = 1Z}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j}) (c : {c : Area_spec.corner | Answer_plain.place_at i q.Towns_spec.places === Some (Some c)})
    (d : {d : Area_spec.corner | Answer_plain.place_at j q.Towns_spec.places === Some (Some d)}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in not (Plain.out a 0Z === Some 0Z) || (match Plain.out a (2Z * i - 1Z), Plain.out a (2Z * j - 1Z) with
      | Some v, Some w ->
        (d.Area_spec.x < c.Area_spec.x || (not (v = 2Z || v = 3Z || v = 4Z) || w = 2Z || w = 3Z || w = 4Z) && (not (w = 6Z || w = 7Z || w = 8Z) || v = 6Z || v = 7Z || v = 8Z))
        && (d.Area_spec.y < c.Area_spec.y || (not (v = 8Z || v = 1Z || v = 2Z) || w = 8Z || w = 1Z || w = 2Z) && (not (w = 4Z || w = 5Z || w = 6Z) || v = 4Z || v = 5Z || v = 6Z))
      | None, None -> true | _ -> false)} =
  Answer_laws.reply_is q; if Question_spec.refusal (Asked_form.Towns q) = 0Z then begin
    Answer_laws.order_told q i j; let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in
    match Plain.out a (2Z * i - 1Z), Plain.out a (2Z * j - 1Z) with
    | Some v, Some w -> Towns_plain.one_of_def v 2Z 3Z 4Z; Towns_plain.one_of_def w 2Z 3Z 4Z; Towns_plain.one_of_def v 6Z 7Z 8Z; Towns_plain.one_of_def w 6Z 7Z 8Z; Towns_plain.one_of_def v 8Z 1Z 2Z; Towns_plain.one_of_def w 8Z 1Z 2Z; Towns_plain.one_of_def v 4Z 5Z 6Z; Towns_plain.one_of_def w 4Z 5Z 6Z
    | _ -> () end else ()
(* The middle behind all places, to the nearest 10^-9 degree, a half up; and none when the region has no area. *)
let (middle_behind_the_places @ total) (q : Towns_spec.towns) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in let n = 2Z * Towns_plain.places_in q.Towns_spec.places in let area = Towns_plain.region_total 0Z q.Towns_spec.region in
      not (Plain.out a 0Z === Some 0Z) || (match Plain.out a (n + 1Z), Plain.out a (n + 2Z) with
        | Some e, Some f -> 0Z < area
          && (2Z * e - 1Z) * (3Z * area) * 1_000_000Z <= 2Z * Towns_plain.region_total 1Z q.Towns_spec.region && 2Z * Towns_plain.region_total 1Z q.Towns_spec.region < (2Z * e + 1Z) * (3Z * area) * 1_000_000Z
          && (2Z * f - 1Z) * (3Z * area) * 1_000_000Z <= 2Z * Towns_plain.region_total 2Z q.Towns_spec.region && 2Z * Towns_plain.region_total 2Z q.Towns_spec.region < (2Z * f + 1Z) * (3Z * area) * 1_000_000Z
        | None, None -> area <= 0Z | _ -> false)} =
  Answer_laws.reply_is q; if Question_spec.refusal (Asked_form.Towns q) = 0Z then begin
    Answer_laws.centre_at q; let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in let n = 2Z * Towns_plain.places_in q.Towns_spec.places in let e = Plain.out a (n + 1Z) in let f = Plain.out a (n + 2Z) in let l = q.Towns_spec.region in let area = Towns_plain.region_total 0Z l in
    Towns_plain.is_centre_of_def l e f; Villages_plain.no_value_def e; Villages_plain.no_value_def f;
    match e, f with Some e, Some f -> let d = 3Z * area * 1_000_000_000_000_000Z in Plain.is_nearest_def (1_000_000_000Z * Towns_plain.region_total 1Z l) d e; Plain.is_nearest_def (1_000_000_000Z * Towns_plain.region_total 2Z l) d f | _ -> () end else ()
(* One region is asked for with two lists of places. A place that is in both has the same two values, wherever it stands and whatever the others are. *)
let (each_place_alone @ total) (q : Towns_spec.towns) (r : {r : Towns_spec.towns | r.Towns_spec.axis = q.Towns_spec.axis && r.Towns_spec.region === q.Towns_spec.region}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j}) (p : Area_spec.corner option)
    (there : {u : unit | Answer_plain.place_at i q.Towns_spec.places === Some p && Answer_plain.place_at j r.Towns_spec.places === Some p}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Towns r)) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || Plain.out a (2Z * i - 1Z) === Plain.out b (2Z * j - 1Z) && Plain.out a (2Z * i) === Plain.out b (2Z * j)} =
  ignore (there : unit); Answer_laws.reply_is q; Answer_laws.reply_is r; if Question_spec.refusal (Asked_form.Towns q) = 0Z && Question_spec.refusal (Asked_form.Towns r) = 0Z then Answer_laws.alone_told q r i j else ()
(* `single` and `centre` differ only where `centre` gives 0, and there `single` can give 1, 3, 5 or 7. *)
let (what_axis_changes @ total) (q : Towns_spec.towns) (i : {i : t | 1Z <= i && not (Answer_plain.place_at i q.Towns_spec.places === None)}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns (Answer_plain.with_axis 0Z q))) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Towns (Answer_plain.with_axis 1Z q))) in let v = Plain.out a (2Z * i - 1Z) in let w = Plain.out b (2Z * i - 1Z) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || Plain.out a (2Z * i) === Plain.out b (2Z * i) && (v === w || v === Some 0Z && (w === Some 1Z || w === Some 3Z || w === Some 5Z || w === Some 7Z))} =
  let c = Answer_plain.with_axis 0Z q in let d = Answer_plain.with_axis 1Z q in Answer_laws.reply_is c; Answer_laws.reply_is d; if Question_spec.refusal (Asked_form.Towns c) = 0Z && Question_spec.refusal (Asked_form.Towns d) = 0Z then begin Answer_plain.with_axis_def 0Z q; Answer_laws.axis_told c i; Answer_plain.with_axis_def 0Z c; Answer_plain.with_axis_def 1Z c; Answer_plain.with_axis_def 1Z q end else ()
(* A part more, at any place in any watershed, adds its own three totals to those of the region, and a hole more, in any part, takes its own away. *)
let (a_part_more @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (w : t) (i : t) (p : Land_spec.part) (l : Land_spec.outline list) :
    {u : unit | match Answer_plain.region_with_part w i p l with None -> true | Some m -> Towns_plain.region_total axis m = Towns_plain.region_total axis l + Towns_plain.region_total axis [ [ p ] ]} = Answer_laws.region_part axis w i p l
let (a_hole_more @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (w : t) (j : t) (i : t) (h : Land_spec.ring) (l : Land_spec.outline list) :
    {u : unit | match Answer_plain.region_with_hole w j i h l with None -> true | Some m -> Towns_plain.region_total axis m = Towns_plain.region_total axis l - Villages_plain.ring_total axis (Handed.ring_of h)} = Answer_laws.region_hole axis w j i h l
(* How the parts are shared out among the watersheds, and their order, changes nothing in the whole answer, also not in a refusal. *)
let (parts_shared_out @ total) (q : {q : Towns_spec.towns | 1Z <= Land_spec.many q.Towns_spec.region && Land_spec.many q.Towns_spec.region <= 1_000_000Z})
    (l : {l : Land_spec.outline list | 1Z <= Land_spec.many l && Land_spec.many l <= 1_000_000Z && Answer_plain.same_parts (Towns_spec.all_parts q.Towns_spec.region) (Towns_spec.all_parts l)}) :
    {u : unit | Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) === Question_spec.reply (Asked_form.asked (Asked_form.Towns (Answer_plain.with_region l q)))} =
  let r = Answer_plain.with_region l q in Answer_laws.shared_out q l; Reading.question_back (Asked_form.Towns q); Reading.question_back (Asked_form.Towns r); Question_spec.reply_def (Asked_form.asked (Asked_form.Towns q)); Question_spec.reply_def (Asked_form.asked (Asked_form.Towns r))
(* A region that is one rectangle, with no word of the second statement: a place is east when twice its longitude is above the sum of those of the two sides. *)
let (side_of_a_rectangle @ total) (q : Towns_spec.towns) (w : t) (s : t) (e : {e : t | w < e}) (n : {n : t | s < n && q.Towns_spec.region === [ [ [ Answer_plain.rectangle w s e n ] ] ]})
    (inside : {u : unit | -180_000_000_000_000_000Z <= w && e <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= s && n <= 60_000_000_000_000_000Z}) (i : {i : t | 1Z <= i}) (c : {c : Area_spec.corner | Answer_plain.place_at i q.Towns_spec.places === Some (Some c)}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in let v = Plain.out a (2Z * i - 1Z) in let px = 2Z * c.Area_spec.x in let py = 2Z * c.Area_spec.y in let x = w + e in let y = s + n in
      not (Plain.out a 0Z === Some 0Z) || Plain.out a (2Z * i) === Some 0Z && (v === Some 2Z) === (x < px && y < py) && (v === Some 4Z) === (x < px && py < y) && (v === Some 6Z) === (px < x && py < y) && (v === Some 8Z) === (px < x && y < py)
          && (if q.Towns_spec.axis = 1Z then (v === Some 1Z) === (px = x && y < py) && (v === Some 3Z) === (x < px && py = y) && (v === Some 5Z) === (px = x && py < y) && (v === Some 7Z) === (px < x && py = y) && (v === Some 0Z) === (px = x && py = y)
              else (v === Some 0Z) === (px = x || py = y))} =
  Answer_laws.reply_is q; ignore (inside : unit); if Question_spec.refusal (Asked_form.Towns q) = 0Z then Answer_laws.rectangle_side q w s e n () i else ()

(* {1 Section 3}  The values behind the 0: 1 and 2 the compactness and its reason, 3 the length in mm, 4 the area, 5 and 6 the centre, 7 and 8 the scales. *)

(* The number and the length by comparisons, with the scales of the answer. [p] is the length in thousandths of a mm. The number k is the largest whole number with
   (2 k - 1)^2 pi A 10^6 at most 100 p^2, for each number for pi between pi_low and pi_high over 10^85, and 0 when none is. *)
let (what_is_compact @ total) (q : Round_spec.basin) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in not (Plain.out a 0Z === Some 0Z) || (match a with
      | _ :: k :: Some reason :: Some mm :: area :: _ :: _ :: Some kx :: Some ky :: [] ->
        let p = Round_plain.length_of_parts kx ky q.Round_spec.rim in (2Z * mm - 1Z) * 1_000Z <= 2Z * p && 2Z * p < (2Z * mm + 1Z) * 1_000Z && (q.Round_spec.area = 1Z || area === q.Round_spec.stored)
        && (match area with
            | None -> k === None && reason = 4Z
            | Some s -> if s <= 0Z then k === None && reason = 5Z
              else reason = 0Z && (match k with None -> false | Some k ->
                0Z <= k && (k = 0Z || (2Z * k - 1Z) * (2Z * k - 1Z) * s * 1_000_000Z * Pi_spec.pi_high () <= 100Z * p * p * Pi_spec.pi_unit ()) && 100Z * p * p * Pi_spec.pi_unit () < (2Z * k + 1Z) * (2Z * k + 1Z) * s * 1_000_000Z * Pi_spec.pi_low ()))
      | _ -> false)} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; match Question_spec.reply (Asked_form.asked (Asked_form.Round q)) with
    | _ :: k :: Some reason :: Some mm :: area :: _ :: _ :: Some kx :: Some ky :: [] ->
      let p = Round_plain.length_of_parts kx ky q.Round_spec.rim in Round_plain.is_compact_def p area k reason; Villages_plain.no_value_def k; Plain.is_nearest_def p 1_000Z mm; Round_plain.is_area_of_def q area; Length_laws.area_of_fine q;
      (match k, area with Some k, Some s -> Round_laws.round_is p s k; Pi_spec.is_round_def p s k | _ -> ())
    | _ -> () end else ()
(* The word for which lean/ proves that this is P over the perimeter of the circle that has the same area, in hundredths, and rounded. *)
let (word_of_lean @ total) (p : t) (a : t) (k : t) : {u : unit | Round_plain.is_compactness p a k === Pi_spec.is_round p a k} = Round_laws.round_is p a k
(* A larger area, for the same outline, never has a larger number, and a longer way round the same area never a smaller one. *)
let (larger_area_is_no_less_round @ total) (q : Round_spec.basin) (v : {v : t | 1Z <= v}) (w : {w : t | v <= w}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round (Answer_plain.with_stored 0Z (Some v) q))) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Round (Answer_plain.with_stored 0Z (Some w) q))) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || (match a, b with _ :: Some j :: _, _ :: Some k :: _ -> k <= j | _ -> false)} =
  let a = Answer_plain.with_stored 0Z (Some v) q in let b = Answer_plain.with_stored 0Z (Some w) q in Length_laws.reply_is a; Length_laws.reply_is b; if Question_spec.refusal (Asked_form.Round a) = 0Z && Question_spec.refusal (Asked_form.Round b) = 0Z then Length_laws.stored_larger q v w else ()
let (longer_way_is_no_rounder @ total) (p : {p : t | 0Z <= p}) (r : {r : t | p <= r}) (a : {a : t | 1Z <= a}) (j : {j : t | Pi_spec.is_round p a j}) (k : {k : t | Pi_spec.is_round r a k}) : {u : unit | j <= k} =
  Round_laws.round_is p a j; Round_laws.round_is r a k; Length_laws.longer_way p r a j k
(* With `drawn` the stored area changes nothing in an answer; and when the drawn area is given as the stored one, `stored` has the same answer. *)
let (drawn_asks_for_no_stored @ total) (q : Round_spec.basin) (v : t option) (w : t option) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round (Answer_plain.with_stored 1Z v q))) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Round (Answer_plain.with_stored 1Z w q))) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || a === b} =
  Length_laws.reply_is (Answer_plain.with_stored 1Z v q); Length_laws.reply_is (Answer_plain.with_stored 1Z w q); Length_laws.stored_plays_no_part q v w
let (drawn_as_the_stored_one @ total) (q : {q : Round_spec.basin | q.Round_spec.area = 1Z}) (v : t option) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Round (Answer_plain.with_stored 0Z v q))) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || not (Plain.out a 4Z === v) || a === b} =
  Length_laws.reply_is q; let r = Answer_plain.with_stored 0Z v q in Length_laws.reply_is r; if Question_spec.refusal (Asked_form.Round q) = 0Z && Question_spec.refusal (Asked_form.Round r) = 0Z then begin
    Length_laws.stored_is_drawn q v; Length_laws.told q; match Question_spec.reply (Asked_form.asked (Asked_form.Round q)) with
    | _ :: k :: k2 :: k3 :: k4 :: l -> let a3 = k4 :: l in let a2 = k3 :: a3 in let a1 = k2 :: a2 in let b = k :: a1 in Plain.out_def (Some 0Z :: b) 4Z; Plain.out_def b 3Z; Plain.out_def a1 2Z; Plain.out_def a2 1Z; Plain.out_def a3 0Z | _ -> () end else ()
(* A part more adds the length of its rings, wherever it is put, and a hole more adds its own. *)
let (length_of_a_part_more @ total) (kx : t) (ky : t) (i : t) (p : Land_spec.part) (o : Land_spec.outline) :
    {u : unit | match Answer_plain.with_part i p o with None -> true | Some m -> Round_plain.length_of_parts kx ky m = Round_plain.length_of_parts kx ky o + Round_plain.length_of_rings kx ky p} = Length_laws.part_length_adds kx ky i p o
let (length_of_a_hole_more @ total) (kx : t) (ky : t) (j : t) (i : t) (h : Land_spec.ring) (o : Land_spec.outline) :
    {u : unit | match Answer_plain.with_hole j i h o with None -> true | Some m -> Round_plain.length_of_parts kx ky m = Round_plain.length_of_parts kx ky o + Round_plain.length_around kx ky h} = Length_laws.hole_length_adds kx ky j i h o
(* A corner [c] more, behind corner [i] of a ring, a and in front of the next one, b: the edge from a to b goes, and those from a to c and from c to b come. A corner that is given twice changes nothing. *)
let (length_of_a_corner_more @ total) (kx : t) (ky : t) (i : t) (c : Area_spec.corner) (first : Area_spec.corner) (rest : Land_spec.ring) :
    {u : unit | let r = first :: rest in match Answer_plain.with_corner i c r, Answer_plain.corner_at i r with
      | Some m, Some a -> let b = Answer_plain.corner_behind first i r in
        Round_plain.length_around kx ky m + Round_plain.length_between kx ky a b = Round_plain.length_around kx ky r + Round_plain.length_between kx ky a c + Round_plain.length_between kx ky c b
        && (not (a === c) || Round_plain.length_around kx ky m = Round_plain.length_around kx ky r)
      | None, None -> true | _ -> false} = Length_laws.corner_told kx ky i c (first :: rest)
(* The length of an edge from [a] to [b]: the whole number d of thousandths of a mm for which (2 d - 1)^2 is at most 4 times the exact square, and (2 d + 1)^2 more. *)
let (length_of_an_edge @ total) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) :
    {u : unit | let d = Round_plain.length_between kx ky a b in let x = (b.Area_spec.x - a.Area_spec.x) * kx in let y = (b.Area_spec.y - a.Area_spec.y) * ky in let s = 4Z * (x * x + y * y) in let unit_ = 1_000_000_000_000_000_000_000_000Z in
      0Z <= d && (d = 0Z || (2Z * d - 1Z) * (2Z * d - 1Z) * unit_ <= s) && s < (2Z * d + 1Z) * (2Z * d + 1Z) * unit_} =
  Round_plain.length_between_def kx ky a b; let p = { In_streams__Region_spec.x = a.Area_spec.x; y = a.Area_spec.y } in let q = { In_streams__Region_spec.x = b.Area_spec.x; y = b.Area_spec.y } in
  In_streams__Stream_laws.length_is kx ky p q; In_streams__Stream_laws.square_def kx ky p q; In_streams__Stream_laws.is_length_def (In_streams__Stream_laws.square kx ky p q) (Round_plain.length_between kx ky a b)

(* {1 What is refused, and nothing else}  In both directions. A limit could hide in a word that these two laws name. Those of section 3 are words of other folders, held by their checksums.
   Those of section 2 are of this folder, and the laws under "The limits of section 2" say what each of them means. *)

(* Section 2. The reply begins with 0 exactly when `axis` is 0 or 1, there are 1 to 1,000,000 watersheds, at most 1,000,000 places and at most 100,000,000 parts, rings and corners,
   and all corners and places are in range. *)
let (sides_are_given_when @ total) (q : Towns_spec.towns) :
    {u : unit | (Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Towns q))) 0Z === Some 0Z) ===
      (0Z <= q.Towns_spec.axis && q.Towns_spec.axis <= 1Z && 1Z <= Towns_plain.watersheds_in q.Towns_spec.region && Towns_plain.watersheds_in q.Towns_spec.region <= 1_000_000Z
       && Towns_plain.places_in q.Towns_spec.places <= 1_000_000Z && Towns_plain.things_of_region q.Towns_spec.region <= 100_000_000Z
       && not (Towns_plain.region_far q.Towns_spec.region) && not (Towns_plain.some_place_far q.Towns_spec.places))} =
  Answer_laws.reply_is q; Plain.out_def (Question_spec.reply (Asked_form.asked (Asked_form.Towns q))) 0Z;
  Towns_laws.towns_refusal_is q; Towns_plain.towns_words_bad_def q; Towns_plain.towns_too_much_def q; Towns_plain.towns_out_of_range_def q;
  Plain.outside_def 0Z q.Towns_spec.axis 1Z; Plain.outside_def 1Z (Towns_plain.watersheds_in q.Towns_spec.region) 1_000_000Z

(* Section 3. The same with `area`, one outline, the stored area, and scales. *)
let (compactness_is_given_when @ total) (q : Round_spec.basin) :
    {u : unit | (Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Round q))) 0Z === Some 0Z) ===
      (0Z <= q.Round_spec.area && q.Round_spec.area <= 1Z && Land_plain.things_of q.Round_spec.rim <= 100_000_000Z && not (Land_plain.some_far q.Round_spec.rim)
       && (match q.Round_spec.stored with None -> true | Some v -> 0Z <= v && v <= 100_000_000_000_000Z) && Body_plain.has_scales (Handed.land_of q.Round_spec.rim))} =
  Length_laws.reply_is q; Plain.out_def (Question_spec.reply (Asked_form.asked (Asked_form.Round q))) 0Z;
  Round_laws.basin_refusal_is q; Round_plain.basin_words_bad_def q; Round_plain.basin_too_much_def q; Round_plain.basin_out_of_range_def q; Round_plain.without_scales_def q;
  Plain.outside_def 0Z q.Round_spec.area 1Z; (match q.Round_spec.stored with None -> () | Some v -> Plain.outside_def 0Z v 100_000_000_000_000Z)

(* {1 The drawn area, the centre and the scales of section 3} *)

(* With `drawn` the area is the number nearest to the area of native/overlaps for the whole outline as it was asked, a half up. *)
let (area_that_is_drawn @ total) (q : {q : Round_spec.basin | q.Round_spec.area = 1Z}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in
      not (Plain.out a 0Z === Some 0Z) || f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z || (match Plain.out a 4Z with None -> false | Some v -> (2Z * v - 1Z) * f.Area_spec.d <= 2Z * f.Area_spec.n && 2Z * f.Area_spec.n < (2Z * v + 1Z) * f.Area_spec.d)} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; Areas_plain.ground_def q.Round_spec.rim; Areas_plain.hundredth_def (); let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in Areas_plain.sound_def f;
    match Question_spec.reply (Asked_form.asked (Asked_form.Round q)) with
    | z :: k :: r :: mm :: area :: l -> Round_plain.is_area_of_def q area; (match area with Some v -> Plain.is_nearest_def f.Area_spec.n f.Area_spec.d v | None -> ());
      let a4 = area :: l in let a3 = mm :: a4 in let a2 = r :: a3 in let a1 = k :: a2 in Plain.out_def (z :: a1) 4Z; Plain.out_def a1 3Z; Plain.out_def a2 2Z; Plain.out_def a3 1Z; Plain.out_def a4 0Z
    | _ -> () end else ()

(* The centre behind the area is that of the whole outline, and kx and ky are the numbers nearest to the formulas at its latitude as it is shown. *)
let (centre_and_scales @ total) (q : Round_spec.basin) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let l = Handed.land_of q.Round_spec.rim in not (Plain.out a 0Z === Some 0Z) || (match a with
      | _ :: _ :: _ :: _ :: _ :: Some east :: Some north :: kx :: ky :: [] -> Villages_plain.near_to l 1Z (Some east) && Villages_plain.near_to l 2Z (Some north) && north = Body_plain.middle l 2Z && Body_plain.are_scales north kx ky
      | _ -> false)} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; let b = Round_spec.basin_answer q in Round_laws.basin_refusal_is q; Round_laws.basin_is q b; Round_plain.basin_told_def q b;
    let l = Handed.land_of q.Round_spec.rim in Round_plain.without_scales_def q; Body_plain.has_scales_def l; Body_laws.middle_is l 2Z (match b with _ :: _ :: _ :: _ :: _ :: n :: _ -> n | _ -> None); Body_laws.middle_is l 1Z None;
    (match b with _ :: _ :: _ :: _ :: e :: n :: _ -> Villages_plain.near_to_def l 1Z e; Villages_plain.near_to_def l 2Z n | _ -> ()) end else ()

(* {1 Where the length begins}  The laws about a part, a hole and a corner more say what is added. These say to what: nothing, and a ring of one corner, have no length.
   For a part of one ring, however long, one_ring_has_its_length says it. *)
let (nothing_has_no_length @ total) (kx : t) (ky : t) (c : Area_spec.corner) :
    {u : unit | Round_plain.length_of_parts kx ky [] = 0Z && Round_plain.length_of_rings kx ky [] = 0Z && Round_plain.length_around kx ky [] = 0Z && Round_plain.length_around kx ky [ c ] = 0Z} =
  let n : Land_spec.ring = [] in let r = [ c ] in Round_plain.length_of_parts_def kx ky []; Round_plain.length_of_rings_def kx ky []; Round_plain.length_around_def kx ky n; Round_plain.length_around_def kx ky r;
  Round_plain.following_def c r; Round_plain.lengths_between_def kx ky r r; Round_plain.lengths_between_def kx ky n n; Length_laws.some_length kx ky c c
(* No outline has a length below 0, as Asked.round_right of lean/ takes for granted of P. *)
let rec (rings_not_below_0 @ total) (kx : t) (ky : t) (p : Land_spec.part) : {u : unit | 0Z <= Round_plain.length_of_rings kx ky p} =
  Round_plain.length_of_rings_def kx ky p; match p with [] -> () | r :: s -> Length_laws.some_way kx ky r; rings_not_below_0 kx ky s
let rec (length_not_below_0 @ total) (kx : t) (ky : t) (o : Land_spec.outline) : {u : unit | 0Z <= Round_plain.length_of_parts kx ky o} =
  Round_plain.length_of_parts_def kx ky o; match o with [] -> () | p :: s -> rings_not_below_0 kx ky p; length_not_below_0 kx ky s

(* {1 One ring}  A part or a hole more adds its own totals. These say what that is for a part of one ring: all of the ring, however many corners it has. With them the totals of each
   region, and the length of each outline, are those of its rings. Nothing, and a part without a ring, have none. *)
let (one_ring_counts_in_full @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (r : Land_spec.ring) :
    {u : unit | Towns_plain.region_total axis [ [ [ r ] ] ] = Villages_plain.ring_total axis (Handed.ring_of r) && Towns_plain.region_total axis [ [ [] ] ] = 0Z && Towns_plain.region_total axis [ [] ] = 0Z && Towns_plain.region_total axis [] = 0Z} =
  let none : Land_spec.outline = [] in let bare : Land_spec.part = [] in let one = [ r ] in
  Towns_plain.region_total_def axis [ [ one ] ]; Towns_plain.region_total_def axis [ [ bare ] ]; Towns_plain.region_total_def axis [ none ]; Towns_plain.region_total_def axis [];
  Handed.land_of_def [ one ]; Handed.land_of_def [ bare ]; Handed.land_of_def none; Handed.part_of_def one; Handed.part_of_def bare;
  Villages_plain.land_total_def axis (Handed.land_of [ one ]); Villages_plain.land_total_def axis (Handed.land_of [ bare ]); Villages_plain.land_total_def axis []; Villages_plain.rings_total_def axis []
let (one_ring_has_its_length @ total) (kx : t) (ky : t) (r : Land_spec.ring) : {u : unit | Round_plain.length_of_rings kx ky [ r ] = Round_plain.length_around kx ky r} =
  Round_plain.length_of_rings_def kx ky [ r ]; Round_plain.length_of_rings_def kx ky []

(* {1 The limits of section 2, with no word that this folder has for them}  [many] is the number of things in a list, and Land_plain says how many parts, rings and corners one outline
   has and whether one of its corners is out of range. *)
let (watersheds_counted @ total) (l : Land_spec.outline list) : {u : unit | Towns_plain.watersheds_in l = Land_spec.many l} = Towns_laws.watersheds_are l
let (places_counted @ total) (l : Area_spec.corner option list) : {u : unit | Towns_plain.places_in l = Land_spec.many l} = Towns_laws.places_are l
let (things_counted @ total) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | Towns_plain.things_of_region [] = 0Z && Towns_plain.things_of_region (o :: l) = Land_plain.things_of o + Towns_plain.things_of_region l} = Towns_plain.things_of_region_def []; Towns_plain.things_of_region_def (o :: l)
let (region_is_far_when @ total) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | not (Towns_plain.region_far []) && Towns_plain.region_far (o :: l) === (Land_plain.some_far o || Towns_plain.region_far l)} = Towns_plain.region_far_def []; Towns_plain.region_far_def (o :: l)
(* A place is out of range by its two numbers alone: one that is far makes the question refused, and when some place is far this gives the number of one. *)
let[@def transparent] beyond (c : Area_spec.corner) : bool =
  c.Area_spec.x < -180_000_000_000_000_000Z || 180_000_000_000_000_000Z < c.Area_spec.x || c.Area_spec.y < -60_000_000_000_000_000Z || 60_000_000_000_000_000Z < c.Area_spec.y
let rec (far_place @ total) (l : Area_spec.corner option list) :
    {i : t | if Towns_plain.some_place_far l then 1Z <= i && (match Answer_plain.place_at i l with Some (Some c) -> beyond c | _ -> false) else i = 0Z} =
  Towns_plain.some_place_far_def l;
  match l with
  | [] -> 0Z
  | p :: r ->
    let here = (match p with None -> false | Some c -> Land_plain.is_far c) in (match p with None -> () | Some c -> Land_plain.is_far_def c);
    if here then (Answer_plain.place_at_def 1Z l; 1Z) else (let i = far_place r in if i = 0Z then 0Z else (Answer_plain.place_at_def (i + 1Z) l; i + 1Z))
let rec (a_far_place_is_seen @ total) (l : Area_spec.corner option list) (i : {i : t | 1Z <= i}) :
    {u : unit | match Answer_plain.place_at i l with Some (Some c) -> not (beyond c) || Towns_plain.some_place_far l | _ -> true} =
  Towns_plain.some_place_far_def l; Answer_plain.place_at_def i l;
  match l with [] -> () | p :: r -> (match p with None -> () | Some c -> Land_plain.is_far_def c); if i = 1Z then () else a_far_place_is_seen r (i - 1Z)

(* {1 The drawn area}  [area_that_is_drawn] speaks of a sum with a number above 0 below the line and none below 0 above it. native/overlaps proves in Lean that there is no other. This says what would be given: 0. *)
let (area_without_a_sum @ total) (q : {q : Round_spec.basin | q.Round_spec.area = 1Z}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in
      not (Plain.out a 0Z === Some 0Z) || (0Z < f.Area_spec.d && 0Z <= f.Area_spec.n) || Plain.out a 4Z === Some 0Z} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; Areas_plain.ground_def q.Round_spec.rim; Areas_plain.hundredth_def (); let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in Areas_plain.sound_def f;
    match Question_spec.reply (Asked_form.asked (Asked_form.Round q)) with
    | z :: k :: r :: mm :: area :: l -> Round_plain.is_area_of_def q area; (match area with Some v -> Plain.is_nearest_def 0Z 1Z v | None -> ());
      let a4 = area :: l in let a3 = mm :: a4 in let a2 = r :: a3 in let a1 = k :: a2 in Plain.out_def (z :: a1) 4Z; Plain.out_def a1 3Z; Plain.out_def a2 2Z; Plain.out_def a3 1Z; Plain.out_def a4 0Z
    | _ -> () end else ()

(* {1 Section 4}  The values behind the 0: 1 the number of the large ones, 2 `cut`, 3 the number k of the named ones, and from 4 on three values for each of these. From 4 + 3 k on stand
   the areas of all polygons, then a value for each ridge, and two for each place. Item_plain.named_count is k. The words of Wide_spec say what the wide outline is: lean/wide proves
   that they are right about the points of the rule. *)

(* The line of a question of section 4, word by word: which number of the line is which argument. All other laws speak of the arguments by their names, so they would hold too if `least`
   and `unit` changed places in the format and in its reader. *)
let (words_of_a_named_question @ total) (q : Named_spec.named) :
    {u : unit | match Asked_form.asked (Asked_form.Named q) with
      | Word_spec.Word (Some kind) :: Word_spec.Word (Some margin) :: Word_spec.Word (Some round) :: Word_spec.Word (Some order) :: Word_spec.Word (Some least) :: Word_spec.Word (Some top) :: Word_spec.Word (Some unit_) :: rest ->
        kind = 4Z && margin = q.Named_spec.margin && round = q.Named_spec.round && order = q.Named_spec.order && least = q.Named_spec.least && top = q.Named_spec.top && unit_ = q.Named_spec.unit_
        && rest === Land_spec.put_outline q.Named_spec.region (Word_spec.Word (Some (Land_spec.many q.Named_spec.polygons)) :: Asked_form.put_outlines q.Named_spec.polygons
             (Land_spec.put_outline q.Named_spec.ridges (Word_spec.Word (Some (Land_spec.many q.Named_spec.places)) :: In_chains.Asked_form.put_places q.Named_spec.places [])))
      | _ -> false} = Asked_form.asked_def (Asked_form.Named q)
(* The number [j] of the named ones: a polygon of `least` cm2 or more, with j - 1 such ones in front of it. Its two areas are the nearest whole numbers to the exact one, a half up. *)
let (each_named_one @ total) (q : Named_spec.named) (j : {j : t | 1Z <= j && j <= Item_plain.named_count q}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in not (Plain.out a 0Z === Some 0Z) || (match Plain.out a (3Z * j + 1Z), Plain.out a (3Z * j + 2Z), Plain.out a (3Z * j + 3Z) with
      | Some p, Some v, Some w ->
        (match Named_plain.polygon_at p q.Named_spec.polygons with
         | None -> false
         | Some o -> let f = Named_plain.ground_in q o in let n = f.Area_spec.n in let d = f.Area_spec.d in
           q.Named_spec.least * d <= n && Named_plain.front_count q f p 1Z q.Named_spec.polygons = j - 1Z
           && 2Z * n - d < 2Z * (v * d) && 2Z * (v * d) <= 2Z * n + d && 2Z * n - d * q.Named_spec.unit_ < 2Z * (w * (d * q.Named_spec.unit_)) && 2Z * (w * (d * q.Named_spec.unit_)) <= 2Z * n + d * q.Named_spec.unit_)
      | _ -> false)} =
  Item_laws.named_reply q 0Z; if Question_spec.refusal (Asked_form.Named q) = 0Z then begin
    Item_laws.named_reply q (3Z * j + 1Z); Item_laws.named_reply q (3Z * j + 2Z); Item_laws.named_reply q (3Z * j + 3Z); Item_laws.named_at q j;
    let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in match Plain.out a (3Z * j + 1Z), Plain.out a (3Z * j + 2Z), Plain.out a (3Z * j + 3Z) with
    | Some p, Some v, Some w -> Named_plain.is_named_def q j p v w; (match Named_plain.polygon_at p q.Named_spec.polygons with None -> () | Some o -> let f = Named_plain.ground_in q o in Named_plain.is_large_def q o; Plain.is_nearest_def f.Area_spec.n f.Area_spec.d v; Plain.is_nearest_def f.Area_spec.n (f.Area_spec.d * q.Named_spec.unit_) w)
    | _ -> () end else ()
(* None is skipped: a polygon of `least` cm2 or more with r - 1 such ones in front of it is named as number r when r is at most `top`, in a list of any length and wherever it stands. *)
let (none_is_skipped @ total) (q : Named_spec.named) (p : t) (o : {o : Land_spec.outline | Named_plain.polygon_at p q.Named_spec.polygons === Some o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let f = Named_plain.ground_in q o in let r = Named_plain.front_count q f p 1Z q.Named_spec.polygons + 1Z in
      not (Plain.out a 0Z === Some 0Z) || f.Area_spec.n < q.Named_spec.least * f.Area_spec.d || q.Named_spec.top < r || (r <= Item_plain.named_count q && Plain.out a (3Z * r + 1Z) === Some p)} =
  let r = Named_plain.front_count q (Named_plain.ground_in q o) p 1Z q.Named_spec.polygons + 1Z in Item_laws.named_reply q 0Z; Item_laws.named_reply q (3Z * r + 1Z); if Question_spec.refusal (Asked_form.Named q) = 0Z then (Item_laws.named_where q p; Named_plain.is_large_def q o; Item_plain.rank_def q o p) else ()
(* The three numbers at the front. `cut` is 1 when `order` is `area` and a large one that is not named has the area of the last named one [p]. With none named it is 0. *)
let (the_numbers_in_front @ total) (q : Named_spec.named) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let n = Named_plain.large_count q q.Named_spec.polygons in let k = if n < q.Named_spec.top then n else q.Named_spec.top in
      not (Plain.out a 0Z === Some 0Z) || Plain.out a 1Z === Some n && Plain.out a 3Z === Some k && (if k = 0Z then Plain.out a 2Z === Some 0Z else match Plain.out a (3Z * k + 1Z) with None -> false | Some p ->
        (match Named_plain.polygon_at p q.Named_spec.polygons with None -> false | Some o ->
          Plain.out a 2Z === Some (if q.Named_spec.order <> 1Z && Named_plain.equal_behind q (Named_plain.ground_in q o) p 1Z q.Named_spec.polygons then 1Z else 0Z)))} =
  Item_laws.named_reply q 0Z; if Question_spec.refusal (Asked_form.Named q) = 0Z then begin
    let k = Item_plain.named_count q in Item_plain.named_count_def q; Item_laws.named_reply q 1Z; Item_laws.named_reply q 2Z; Item_laws.named_reply q 3Z; Item_laws.named_reply q (3Z * k + 1Z); Item_laws.tail_is q; Item_laws.cut_told q; if k = 0Z then () else begin Item_laws.named_at q k;
    Item_laws.named_reply q (3Z * k + 2Z); Item_laws.named_reply q (3Z * k + 3Z); let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in match Plain.out a (3Z * k + 1Z), Plain.out a (3Z * k + 2Z), Plain.out a (3Z * k + 3Z) with
    | Some p, Some v, Some w -> Named_plain.is_named_def q k p v w; Named_plain.is_cut_at_def q p; Plain.flag_def (Named_plain.is_cut_at q p) | _ -> () end end else ()
(* The area of each polygon to the nearest cm2, a half up, whether it is large or not. *)
let (area_of_each_polygon @ total) (q : Named_spec.named) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Named_plain.polygon_at i q.Named_spec.polygons === Some o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let f = Named_plain.ground_in q o in
      not (Plain.out a 0Z === Some 0Z) || (match Plain.out a (3Z + 3Z * Item_plain.named_count q + i) with None -> false | Some v -> 2Z * f.Area_spec.n - f.Area_spec.d < 2Z * (v * f.Area_spec.d) && 2Z * (v * f.Area_spec.d) <= 2Z * f.Area_spec.n + f.Area_spec.d)} =
  Item_laws.named_reply q 0Z; let n = 3Z + 3Z * Item_plain.named_count q + i in Item_laws.named_reply q n; if Question_spec.refusal (Asked_form.Named q) = 0Z then begin
    Item_laws.area_at q i; Item_laws.areas_from_def q; let f = Named_plain.ground_in q o in let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in match Plain.out a n with None -> () | Some v -> Plain.is_nearest_def f.Area_spec.n f.Area_spec.d v end else ()
(* Each ridge and each place: 1 when it is in the wide outline and 0 when not. A place that is not there is blank, with the reason 4. *)
let (each_ridge @ total) (q : Named_spec.named) (i : {i : t | 1Z <= i}) (w : {w : Land_spec.part | Item_plain.ridge_at i q.Named_spec.ridges === Some w}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let n = 3Z + 3Z * Item_plain.named_count q + Towns_plain.watersheds_in q.Named_spec.polygons + i in
      not (Plain.out a 0Z === Some 0Z) || Plain.out a n === Some (if Wide_spec.line_in (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region) w then 1Z else 0Z)} =
  Item_laws.named_reply q 0Z; Item_laws.named_reply q (3Z + 3Z * Item_plain.named_count q + Towns_plain.watersheds_in q.Named_spec.polygons + i); if Question_spec.refusal (Asked_form.Named q) = 0Z then (Named_plain.wide_def q; Item_laws.ridge_told q i; Item_laws.ridges_from_def q; Item_laws.areas_from_def q; Plain.flag_def (Wide_spec.line_in (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region) w)) else ()
let (each_place @ total) (q : Named_spec.named) (i : {i : t | 1Z <= i}) (p : {p : Area_spec.corner option | Answer_plain.place_at i q.Named_spec.places === Some p}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let n = 4Z + 3Z * Item_plain.named_count q + Towns_plain.watersheds_in q.Named_spec.polygons + Named_plain.ridges_in q.Named_spec.ridges + 2Z * i in
      not (Plain.out a 0Z === Some 0Z) || (match p with None -> Plain.out a (n - 2Z) === None && Plain.out a (n - 1Z) === Some 4Z
        | Some c -> Plain.out a (n - 2Z) === Some (if Wide_spec.place_in (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region) c then 1Z else 0Z) && Plain.out a (n - 1Z) === Some 0Z)} =
  let n = 4Z + 3Z * Item_plain.named_count q + Towns_plain.watersheds_in q.Named_spec.polygons + Named_plain.ridges_in q.Named_spec.ridges + 2Z * i in Item_laws.named_reply q 0Z; Item_laws.named_reply q (n - 2Z); Item_laws.named_reply q (n - 1Z);
  if Question_spec.refusal (Asked_form.Named q) = 0Z then (Named_plain.wide_def q; Item_laws.place_told q i; Item_laws.places_from_def q; Item_laws.ridges_from_def q; Item_laws.areas_from_def q; match p with None -> () | Some c -> Plain.flag_def (Wide_spec.place_in (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region) c)) else ()
(* Two questions about one outline with one margin and one `round`: a polygon that is in both has the same area, wherever it stands and whatever else is asked. *)
let (each_polygon_alone @ total) (q : Named_spec.named) (r : {r : Named_spec.named | r.Named_spec.margin = q.Named_spec.margin && r.Named_spec.round = q.Named_spec.round && r.Named_spec.region === q.Named_spec.region}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j})
    (o : {o : Land_spec.outline | Named_plain.polygon_at i q.Named_spec.polygons === Some o && Named_plain.polygon_at j r.Named_spec.polygons === Some o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Named r)) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || Plain.out a (3Z + 3Z * Item_plain.named_count q + i) === Plain.out b (3Z + 3Z * Item_plain.named_count r + j)} =
  ignore (o : Land_spec.outline); Item_laws.named_reply q 0Z; Item_laws.named_reply r 0Z; Item_laws.named_reply q (3Z + 3Z * Item_plain.named_count q + i); Item_laws.named_reply r (3Z + 3Z * Item_plain.named_count r + j);
  if Question_spec.refusal (Asked_form.Named q) = 0Z && Question_spec.refusal (Asked_form.Named r) = 0Z then (Item_laws.area_alone q r i j; Item_laws.areas_from_def q; Item_laws.areas_from_def r) else ()
(* A polygon more, at any place [i] of the list: it adds itself to the number of the large ones when it is large, and the others stay, each a place later when it stood at [i] or behind. *)
let (a_polygon_more @ total) (q : Named_spec.named) (i : {i : t | 1Z <= i}) (o : Land_spec.outline) (l : Land_spec.outline list) (j : {j : t | 1Z <= j}) :
    {u : unit | match Item_plain.with_polygon i o l with None -> true | Some m -> let f = Named_plain.ground_in q o in
      Named_plain.large_count q m = Named_plain.large_count q l + (if q.Named_spec.least * f.Area_spec.d <= f.Area_spec.n then 1Z else 0Z) && Named_plain.polygon_at i m === Some o
      && Named_plain.polygon_at (if j < i then j else j + 1Z) m === Named_plain.polygon_at j l} =
  Item_laws.one_more q i o l; Item_laws.others_stay i o l j; Named_plain.is_large_def q o
(* Without a margin `round` changes nothing in the figures. *)
let (round_without_a_margin @ total) (q : {q : Named_spec.named | q.Named_spec.margin = 0Z}) (n : t) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let b = Question_spec.reply (Asked_form.asked (Asked_form.Named (Item_plain.with_round n q))) in not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || a === b} =
  let r = Item_plain.with_round n q in Item_laws.named_reply q 0Z; Item_laws.named_reply r 0Z; Item_laws.round_alike q n
(* With no word of the second statement: the area of a polygon is the number nearest to the one that wide_spec.ml finds for the whole polygon and the whole outline with its margin. *)
let (area_in_the_wide_outline @ total) (q : Named_spec.named) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Named_plain.polygon_at i q.Named_spec.polygons === Some o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let f = Wide_spec.area_in (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region) 10_000_000_000_000Z o in
      not (Plain.out a 0Z === Some 0Z) || f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z || (match Plain.out a (3Z + 3Z * Item_plain.named_count q + i) with None -> false | Some v -> (2Z * v - 1Z) * f.Area_spec.d <= 2Z * f.Area_spec.n && 2Z * f.Area_spec.n < (2Z * v + 1Z) * f.Area_spec.d)} =
  area_of_each_polygon q i o; Named_plain.ground_in_def q o; Named_plain.wide_def q; Areas_plain.hundredth_def (); Areas_plain.sound_def (Wide_spec.area_in (Named_plain.wide q) (Areas_plain.hundredth ()) o)
(* The reply begins with 0 exactly when each argument is in its range, no list has more than 1,000,000 entries, there are at most 100,000,000 parts, rings and corners, and every corner
   and place is in range, those of the outline by the margin on each side. The pieces of the margin are not counted. *)
let (features_are_given_when @ total) (q : Named_spec.named) :
    {u : unit | (Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Named q))) 0Z === Some 0Z) ===
      (0Z <= q.Named_spec.margin && q.Named_spec.margin <= 10_000_000_000_000Z && 1Z <= q.Named_spec.round && q.Named_spec.round <= 64Z && 0Z <= q.Named_spec.order && q.Named_spec.order <= 1Z
       && 1Z <= q.Named_spec.least && q.Named_spec.least <= 100_000_000_000_000_000Z && 0Z <= q.Named_spec.top && q.Named_spec.top <= 1_000_000Z && 1Z <= q.Named_spec.unit_ && q.Named_spec.unit_ <= 1_000_000_000Z
       && Towns_plain.watersheds_in q.Named_spec.polygons <= 1_000_000Z && Named_plain.ridges_in q.Named_spec.ridges <= 1_000_000Z && Towns_plain.places_in q.Named_spec.places <= 1_000_000Z
       && Land_plain.things_of q.Named_spec.region + Towns_plain.things_of_region q.Named_spec.polygons + Named_plain.things_of_ridges q.Named_spec.ridges <= 100_000_000Z
       && not (Named_plain.land_near_border q.Named_spec.margin q.Named_spec.region) && not (Towns_plain.region_far q.Named_spec.polygons) && not (Named_plain.some_ridge_far q.Named_spec.ridges) && not (Towns_plain.some_place_far q.Named_spec.places))} =
  Item_laws.named_reply q 0Z; Plain.out_def (Question_spec.reply (Asked_form.asked (Asked_form.Named q))) 0Z; Named_laws.named_refusal_is q; Named_plain.named_words_bad_def q; Named_plain.named_too_much_def q; Named_plain.named_out_of_range_def q;
  Plain.outside_def 0Z q.Named_spec.margin 10_000_000_000_000Z; Plain.outside_def 1Z q.Named_spec.round 64Z; Plain.outside_def 0Z q.Named_spec.order 1Z; Plain.outside_def 1Z q.Named_spec.least 100_000_000_000_000_000Z; Plain.outside_def 0Z q.Named_spec.top 1_000_000Z; Plain.outside_def 1Z q.Named_spec.unit_ 1_000_000_000Z

(* {1 The words of the laws of section 4}  A cap, a polygon that is skipped or a limit could hide in a word that the laws above name. These laws take each such word apart, down to
   comparisons of numbers, for a list with one thing more at its front. With them the words mean the same for lists of any length. *)

(* The number [i] of a list, from 1 on, is the one behind i - 1 others. A value of an answer, too, is found by its number, from 0 on. *)
let (found_by_number @ total) (i : {i : t | 1Z <= i}) (o : Land_spec.outline) (l : Land_spec.outline list) (w : Land_spec.part) (m : Land_spec.part list) (p : Area_spec.corner option) (r : Area_spec.corner option list) :
    {u : unit | Named_plain.polygon_at i [] === None && Named_plain.polygon_at i (o :: l) === (if i = 1Z then Some o else Named_plain.polygon_at (i - 1Z) l)
      && Item_plain.ridge_at i [] === None && Item_plain.ridge_at i (w :: m) === (if i = 1Z then Some w else Item_plain.ridge_at (i - 1Z) m)
      && Answer_plain.place_at i [] === None && Answer_plain.place_at i (p :: r) === (if i = 1Z then Some p else Answer_plain.place_at (i - 1Z) r)} =
  Named_plain.polygon_at_def i []; Named_plain.polygon_at_def i (o :: l); Item_plain.ridge_at_def i []; Item_plain.ridge_at_def i (w :: m); Answer_plain.place_at_def i []; Answer_plain.place_at_def i (p :: r)
let (value_by_number @ total) (i : {i : t | 0Z <= i}) (v : t option) (a : t option list) : {u : unit | Plain.out [] i === None && Plain.out (v :: a) i === (if i = 0Z then v else Plain.out a (i - 1Z))} =
  Plain.out_def [] i; Plain.out_def (v :: a) i
(* The area of a polygon is the sum that wide_spec.ml finds for all of it in all of the outline with its margin. For a sum that is below 0 or has no number above 0 below the line it
   would be 0. Lean proves in lean/wide that there is no such sum. *)
let (ground_in_full @ total) (q : Named_spec.named) (o : Land_spec.outline) :
    {u : unit | Named_plain.ground_in q o === (let f = Wide_spec.area_in (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region) 10_000_000_000_000Z o in
      if f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z then { Area_spec.n = 0Z; d = 1Z } else f)} =
  Named_plain.ground_in_def q o; Named_plain.wide_def q; Areas_plain.hundredth_def (); Areas_plain.sound_def (Wide_spec.area_in (Named_plain.wide q) (Areas_plain.hundredth ()) o)
(* How many are large: each one of `least` cm2 or more counts once, and no other. *)
let (large_ones_counted @ total) (q : Named_spec.named) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | Named_plain.large_count q [] = 0Z && Named_plain.large_count q (o :: l) = Named_plain.large_count q l + (let g = Named_plain.ground_in q o in if q.Named_spec.least * g.Area_spec.d <= g.Area_spec.n then 1Z else 0Z)} =
  Named_plain.large_count_def q []; Named_plain.large_count_def q (o :: l); Named_plain.is_large_def q o
(* How many large ones are in front of the polygon with the area [f] and the number [p], in a list whose first one has the number [i]. With `order` 1 they are those with a smaller
   number, and with 0 those with a larger area, and of the same area those with a smaller number. *)
let (those_in_front @ total) (q : Named_spec.named) (f : Area_spec.fraction) (p : t) (i : t) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | Named_plain.front_count q f p i [] = 0Z && Named_plain.front_count q f p i (o :: l) = Named_plain.front_count q f p (i + 1Z) l + (let g = Named_plain.ground_in q o in
      let his = g.Area_spec.n * f.Area_spec.d in let mine = f.Area_spec.n * g.Area_spec.d in
      if q.Named_spec.least * g.Area_spec.d <= g.Area_spec.n && (if q.Named_spec.order = 1Z then i < p else mine < his || (mine = his && i < p)) then 1Z else 0Z)} =
  Named_plain.front_count_def q f p i []; Named_plain.front_count_def q f p i (o :: l); Named_plain.is_large_def q o; Named_plain.in_front_def q (Named_plain.ground_in q o) i f p
(* Whether a large one with the same area as [f] has a number above [p]. *)
let (equal_ones_behind @ total) (q : Named_spec.named) (f : Area_spec.fraction) (p : t) (i : t) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | not (Named_plain.equal_behind q f p i []) && Named_plain.equal_behind q f p i (o :: l) === (Named_plain.equal_behind q f p (i + 1Z) l || (let g = Named_plain.ground_in q o in
      p < i && q.Named_spec.least * g.Area_spec.d <= g.Area_spec.n && g.Area_spec.n * f.Area_spec.d = f.Area_spec.n * g.Area_spec.d))} =
  Named_plain.equal_behind_def q f p i []; Named_plain.equal_behind_def q f p i (o :: l); Named_plain.is_large_def q o
(* What counts for the limits. Of a ridge its parts and their corners count, and not the ridge itself. *)
let (ridges_counted @ total) (w : Land_spec.part) (l : Land_spec.part list) :
    {u : unit | Named_plain.ridges_in [] = 0Z && Named_plain.ridges_in (w :: l) = 1Z + Named_plain.ridges_in l && Named_plain.things_of_ridges [] = 0Z && Named_plain.things_of_ridges (w :: l) = Land_plain.things_of_part w - 1Z + Named_plain.things_of_ridges l} =
  Named_plain.ridges_in_def []; Named_plain.ridges_in_def (w :: l); Named_plain.things_of_ridges_def []; Named_plain.things_of_ridges_def (w :: l)
let (things_of_a_part @ total) (r : Land_spec.ring) (p : Land_spec.part) (o : Land_spec.outline) :
    {u : unit | Land_plain.things_of [] = 0Z && Land_plain.things_of (p :: o) = Land_plain.things_of_part p + Land_plain.things_of o && Land_plain.things_of_part [] = 1Z && Land_plain.things_of_part (r :: p) = 1Z + Land_spec.many r + Land_plain.things_of_part p} =
  Land_plain.things_of_def []; Land_plain.things_of_def (p :: o); Land_plain.things_of_part_def []; Land_plain.things_of_part_def (r :: p); Land_laws.corners_are r
(* An outline is out of range when one of its corners is, with the margin [m] on each side of it. A ridge is when one of its corners is. *)
let (outline_near_the_border @ total) (m : t) (c : Area_spec.corner) (r : Land_spec.ring) (p : Land_spec.part) (o : Land_spec.outline) :
    {u : unit | not (Named_plain.land_near_border m []) && Named_plain.land_near_border m (p :: o) === (Named_plain.part_near_border m p || Named_plain.land_near_border m o)
      && not (Named_plain.part_near_border m []) && Named_plain.part_near_border m (r :: p) === (Named_plain.some_near_border m r || Named_plain.part_near_border m p)
      && not (Named_plain.some_near_border m []) && Named_plain.some_near_border m (c :: r) === (c.Area_spec.x - m < -180_000_000_000_000_000Z || 180_000_000_000_000_000Z < c.Area_spec.x + m || c.Area_spec.y - m < -60_000_000_000_000_000Z || 60_000_000_000_000_000Z < c.Area_spec.y + m || Named_plain.some_near_border m r)} =
  Named_plain.land_near_border_def m []; Named_plain.land_near_border_def m (p :: o); Named_plain.part_near_border_def m []; Named_plain.part_near_border_def m (r :: p); Named_plain.some_near_border_def m []; Named_plain.some_near_border_def m (c :: r)
let (ridge_is_far_when @ total) (c : Area_spec.corner) (r : Land_spec.ring) (w : Land_spec.part) (l : Land_spec.part list) :
    {u : unit | not (Named_plain.some_ridge_far []) && Named_plain.some_ridge_far (w :: l) === (Land_plain.part_far w || Named_plain.some_ridge_far l) && not (Land_plain.part_far []) && Land_plain.part_far (r :: w) === (Land_plain.ring_far r || Land_plain.part_far w)
      && not (Land_plain.ring_far []) && Land_plain.ring_far (c :: r) === (beyond c || Land_plain.ring_far r)} =
  Named_plain.some_ridge_far_def []; Named_plain.some_ridge_far_def (w :: l); Land_plain.part_far_def []; Land_plain.part_far_def (r :: w); Land_plain.ring_far_def []; Land_plain.ring_far_def (c :: r); Land_plain.is_far_def c

(* What the results of Lean in lean/wide/Asked.lean ask for holds for each question that is not refused: `round`, their n, is above 0; the units in a hundredth of a degree, their u, are the 10^13 of ground_in_full;
   and no polygon is out of range, so that by region_is_far_when and ridge_is_far_when each of its corners has a latitude from -6000 to 6000 hundredths of a degree. *)
let (lean_may_be_used @ total) (q : Named_spec.named) (i : t) (c : Area_spec.corner) :
    {u : unit | not (Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Named q))) 0Z === Some 0Z)
      || 0Z < q.Named_spec.round && 0Z < 10_000_000_000_000Z && (match Named_plain.polygon_at i q.Named_spec.polygons with None -> true | Some o -> not (Land_plain.some_far o))
         && (beyond c || (-6000Z) * 10_000_000_000_000Z <= c.Area_spec.y && c.Area_spec.y <= 6000Z * 10_000_000_000_000Z)} =
  features_are_given_when q; Item_laws.one_is_near i q.Named_spec.polygons

(* {1 What is given with a refusal, and how many values without one}  A refused question gets one number and nothing else: 11 when an argument is outside its range, else 12 when there is
   too much of something, else 13 when something is out of range. Together with features_are_given_when each refusal is said in both directions. *)
let (which_refusal @ total) (q : Named_spec.named) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in
      let argument = q.Named_spec.margin < 0Z || 10_000_000_000_000Z < q.Named_spec.margin || q.Named_spec.round < 1Z || 64Z < q.Named_spec.round || q.Named_spec.order < 0Z || 1Z < q.Named_spec.order
        || q.Named_spec.least < 1Z || 100_000_000_000_000_000Z < q.Named_spec.least || q.Named_spec.top < 0Z || 1_000_000Z < q.Named_spec.top || q.Named_spec.unit_ < 1Z || 1_000_000_000Z < q.Named_spec.unit_ in
      let size = 1_000_000Z < Towns_plain.watersheds_in q.Named_spec.polygons || 1_000_000Z < Named_plain.ridges_in q.Named_spec.ridges || 1_000_000Z < Towns_plain.places_in q.Named_spec.places
        || 100_000_000Z < Land_plain.things_of q.Named_spec.region + Towns_plain.things_of_region q.Named_spec.polygons + Named_plain.things_of_ridges q.Named_spec.ridges in
      let far = Named_plain.land_near_border q.Named_spec.margin q.Named_spec.region || Towns_plain.region_far q.Named_spec.polygons || Named_plain.some_ridge_far q.Named_spec.ridges || Towns_plain.some_place_far q.Named_spec.places in
      if argument then a === [ Some 11Z ] else if size then a === [ Some 12Z ] else if far then a === [ Some 13Z ] else Plain.out a 0Z === Some 0Z} =
  Item_laws.named_reply q 0Z; Plain.out_def (Question_spec.reply (Asked_form.asked (Asked_form.Named q))) 0Z; Named_laws.named_refusal_is q; Named_plain.named_words_bad_def q; Named_plain.named_too_much_def q; Named_plain.named_out_of_range_def q;
  Plain.outside_def 0Z q.Named_spec.margin 10_000_000_000_000Z; Plain.outside_def 1Z q.Named_spec.round 64Z; Plain.outside_def 0Z q.Named_spec.order 1Z; Plain.outside_def 1Z q.Named_spec.least 100_000_000_000_000_000Z; Plain.outside_def 0Z q.Named_spec.top 1_000_000Z; Plain.outside_def 1Z q.Named_spec.unit_ 1_000_000_000Z
(* An answer has the 0, three numbers, three for each named one, one for each polygon and each ridge, and two for each place. *)
let (nothing_behind @ total) (q : Named_spec.named) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in
      not (Plain.out a 0Z === Some 0Z) || Plain.size a = 4Z + 3Z * Item_plain.named_count q + Towns_plain.watersheds_in q.Named_spec.polygons + Named_plain.ridges_in q.Named_spec.ridges + 2Z * Towns_plain.places_in q.Named_spec.places} =
  Item_laws.named_reply q 0Z; if Question_spec.refusal (Asked_form.Named q) = 0Z then (Item_laws.answer_long q; Plain.size_def (Question_spec.reply (Asked_form.asked (Asked_form.Named q)))) else ()
END
cat > $out/words.ml <<'END'
open Bigint
let (rule_plain_refused_as @ total) (argument : bool) (size : bool) (range : bool) (centre : bool) : {ok : unit | Rule_plain.refused_as argument size range centre === (if argument then 11Z else if size then 12Z else if range then 13Z else if centre then 14Z else 0Z)} = Rule_plain.refused_as_def argument size range centre
let (rule_plain_why_refused @ total) (q : Asked_form.question) : {ok : unit | Rule_plain.why_refused q === (match q with
  | Asked_form.Towns s -> Rule_plain.refused_as (Towns_plain.towns_words_bad s) (Towns_plain.towns_too_much s) (Towns_plain.towns_out_of_range s) false
  | Asked_form.Round b -> Rule_plain.refused_as (Round_plain.basin_words_bad b) (Round_plain.basin_too_much b) (Round_plain.basin_out_of_range b) (Round_plain.without_scales b)
  | Asked_form.Named n -> Rule_plain.refused_as (Named_plain.named_words_bad n) (Named_plain.named_too_much n) (Named_plain.named_out_of_range n) false)} = Rule_plain.why_refused_def q
let (rule_plain_figures_right @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.figures_right q a === (match q with Asked_form.Towns s -> Towns_plain.towns_told s a | Asked_form.Round b -> Round_plain.basin_told b a | Asked_form.Named n -> Named_plain.named_told n a)} = Rule_plain.figures_right_def q a
let (rule_plain_right_for @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (let why = Rule_plain.why_refused q in
  if 0Z < why then Plain.alone a why else match a with [] -> false | z :: a -> (match z with None -> false | Some z -> z = 0Z) && Rule_plain.figures_right q a)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Reading.question_in l with Asked_form.Nothing -> Plain.alone a 2Z | Asked_form.Question q -> Rule_plain.right_for q a)} = Rule_plain.right_def l a
let (towns_plain_region_total @ total) (axis : t) (l : Land_spec.outline list) : {ok : unit | Towns_plain.region_total axis l === (match l with [] -> 0Z | o :: r -> Towns_plain.region_total axis r + Villages_plain.land_total axis (Handed.land_of o))} = Towns_plain.region_total_def axis l
let (towns_plain_is_centre_of @ total) (l : Land_spec.outline list) (east : t option) (north : t option) : {ok : unit | Towns_plain.is_centre_of l east north === (let a = Towns_plain.region_total 0Z l in
  if a < 1Z then Villages_plain.no_value east && Villages_plain.no_value north
  else match east, north with
    | Some x, Some y -> Plain.is_nearest (1_000_000_000Z * Towns_plain.region_total 1Z l) (3Z * a * 1_000_000_000_000_000Z) x && Plain.is_nearest (1_000_000_000Z * Towns_plain.region_total 2Z l) (3Z * a * 1_000_000_000_000_000Z) y
    | _ -> false)} = Towns_plain.is_centre_of_def l east north
let (towns_plain_one_of @ total) (v : t) (i : t) (j : t) (k : t) : {ok : unit | Towns_plain.one_of v i j k === (v = i || v = j || v = k)} = Towns_plain.one_of_def v i j k
let (towns_plain_both_or_none @ total) (b : bool) (c : bool) : {ok : unit | Towns_plain.both_or_none b c === (if b then c else not c)} = Towns_plain.both_or_none_def b c
let (towns_plain_is_side @ total) (single : bool) (east : t) (north : t) (v : t) : {ok : unit | Towns_plain.is_side single east north v === (if not single && (east = 0Z || north = 0Z) then v = 0Z
  else 0Z <= v && v <= 8Z && Towns_plain.both_or_none (Towns_plain.one_of v 8Z 1Z 2Z) (0Z < north) && Towns_plain.both_or_none (Towns_plain.one_of v 4Z 5Z 6Z) (north < 0Z) && Towns_plain.both_or_none (Towns_plain.one_of v 2Z 3Z 4Z) (0Z < east) && Towns_plain.both_or_none (Towns_plain.one_of v 6Z 7Z 8Z) (east < 0Z))} = Towns_plain.is_side_def single east north v
let (towns_plain_is_place_side @ total) (q : Towns_spec.towns) (p : Area_spec.corner option) (v : t option) (reason : t) : {ok : unit | Towns_plain.is_place_side q p v reason === (let a = Towns_plain.region_total 0Z q.Towns_spec.region in
  if a < 1Z then Villages_plain.no_value v && reason = 5Z
  else match p with
    | None -> Villages_plain.no_value v && reason = 4Z
    | Some c -> reason = 0Z && (match v with None -> false | Some v -> Towns_plain.is_side (q.Towns_spec.axis = 1Z) (3Z * a * c.Area_spec.x - Towns_plain.region_total 1Z q.Towns_spec.region) (3Z * a * c.Area_spec.y - Towns_plain.region_total 2Z q.Towns_spec.region) v))} = Towns_plain.is_place_side_def q p v reason
let (towns_plain_sides_told @ total) (q : Towns_spec.towns) (l : Area_spec.corner option list) (a : t option list) : {ok : unit | Towns_plain.sides_told q l a === (match l with
  | [] -> (match a with [ east; north ] -> Towns_plain.is_centre_of q.Towns_spec.region east north | _ -> false)
  | p :: r -> (match a with v :: Some reason :: b -> Towns_plain.is_place_side q p v reason && Towns_plain.sides_told q r b | _ -> false))} = Towns_plain.sides_told_def q l a
let (towns_plain_towns_told @ total) (q : Towns_spec.towns) (a : t option list) : {ok : unit | Towns_plain.towns_told q a === (Towns_plain.sides_told q q.Towns_spec.places a)} = Towns_plain.towns_told_def q a
let (towns_plain_towns_words_bad @ total) (q : Towns_spec.towns) : {ok : unit | Towns_plain.towns_words_bad q === (Plain.outside 0Z q.Towns_spec.axis 1Z)} = Towns_plain.towns_words_bad_def q
let (towns_plain_watersheds_in @ total) (l : Land_spec.outline list) : {ok : unit | Towns_plain.watersheds_in l === (match l with [] -> 0Z | _ :: r -> Towns_plain.watersheds_in r + 1Z)} = Towns_plain.watersheds_in_def l
let (towns_plain_places_in @ total) (l : Area_spec.corner option list) : {ok : unit | Towns_plain.places_in l === (match l with [] -> 0Z | _ :: r -> Towns_plain.places_in r + 1Z)} = Towns_plain.places_in_def l
let (towns_plain_things_of_region @ total) (l : Land_spec.outline list) : {ok : unit | Towns_plain.things_of_region l === (match l with [] -> 0Z | o :: r -> Towns_plain.things_of_region r + Land_plain.things_of o)} = Towns_plain.things_of_region_def l
let (towns_plain_towns_too_much @ total) (q : Towns_spec.towns) : {ok : unit | Towns_plain.towns_too_much q === (Plain.outside 1Z (Towns_plain.watersheds_in q.Towns_spec.region) 1_000_000Z || 1_000_000Z < Towns_plain.places_in q.Towns_spec.places || 100_000_000Z < Towns_plain.things_of_region q.Towns_spec.region)} = Towns_plain.towns_too_much_def q
let (towns_plain_region_far @ total) (l : Land_spec.outline list) : {ok : unit | Towns_plain.region_far l === (match l with [] -> false | o :: r -> Towns_plain.region_far r || Land_plain.some_far o)} = Towns_plain.region_far_def l
let (towns_plain_some_place_far @ total) (l : Area_spec.corner option list) : {ok : unit | Towns_plain.some_place_far l === (match l with [] -> false | p :: r -> Towns_plain.some_place_far r || (match p with None -> false | Some c -> Land_plain.is_far c))} = Towns_plain.some_place_far_def l
let (towns_plain_towns_out_of_range @ total) (q : Towns_spec.towns) : {ok : unit | Towns_plain.towns_out_of_range q === (Towns_plain.region_far q.Towns_spec.region || Towns_plain.some_place_far q.Towns_spec.places)} = Towns_plain.towns_out_of_range_def q
let (round_plain_length_between @ total) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : {ok : unit | Round_plain.length_between kx ky a b === (In_streams__Stream_spec.length_of kx ky { In_streams__Region_spec.x = a.Area_spec.x; y = a.Area_spec.y } { In_streams__Region_spec.x = b.Area_spec.x; y = b.Area_spec.y })} = Round_plain.length_between_def kx ky a b
let (round_plain_following @ total) (first : Area_spec.corner) (r : Land_spec.ring) : {ok : unit | Round_plain.following first r === (match r with [] -> [] | _ :: s -> (match s with [] -> [ first ] | b :: _ -> b :: Round_plain.following first s))} = Round_plain.following_def first r
let (round_plain_lengths_between @ total) (kx : t) (ky : t) (from : Land_spec.ring) (upto : Land_spec.ring) : {ok : unit | Round_plain.lengths_between kx ky from upto === (match from with [] -> 0Z | a :: f -> (match upto with [] -> 0Z | b :: u -> Round_plain.lengths_between kx ky f u + Round_plain.length_between kx ky a b))} = Round_plain.lengths_between_def kx ky from upto
let (round_plain_length_around @ total) (kx : t) (ky : t) (r : Land_spec.ring) : {ok : unit | Round_plain.length_around kx ky r === (match r with [] -> 0Z | a :: _ -> Round_plain.lengths_between kx ky r (Round_plain.following a r))} = Round_plain.length_around_def kx ky r
let (round_plain_length_of_rings @ total) (kx : t) (ky : t) (p : Land_spec.part) : {ok : unit | Round_plain.length_of_rings kx ky p === (match p with [] -> 0Z | r :: s -> Round_plain.length_of_rings kx ky s + Round_plain.length_around kx ky r)} = Round_plain.length_of_rings_def kx ky p
let (round_plain_length_of_parts @ total) (kx : t) (ky : t) (o : Land_spec.outline) : {ok : unit | Round_plain.length_of_parts kx ky o === (match o with [] -> 0Z | p :: s -> Round_plain.length_of_parts kx ky s + Round_plain.length_of_rings kx ky p)} = Round_plain.length_of_parts_def kx ky o
let (round_plain_squared @ total) (v : t) : {ok : unit | Round_plain.squared v === (v * v)} = Round_plain.squared_def v
let (round_plain_pi_below @ total) (u : unit) : {ok : unit | Round_plain.pi_below () === (31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z)} = Round_plain.pi_below_def ()
let (round_plain_ten85 @ total) (u : unit) : {ok : unit | Round_plain.ten85 () === (10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Round_plain.ten85_def ()
let (round_plain_surely_fits @ total) (p : t) (a : t) (k : t) : {ok : unit | Round_plain.surely_fits p a k === (Round_plain.squared (2Z * k - 1Z) * a * 1_000_000Z * (Round_plain.pi_below () + 1Z) <= 100Z * Round_plain.squared p * Round_plain.ten85 ())} = Round_plain.surely_fits_def p a k
let (round_plain_surely_not @ total) (p : t) (a : t) (k : t) : {ok : unit | Round_plain.surely_not p a k === (100Z * Round_plain.squared p * Round_plain.ten85 () < Round_plain.squared (2Z * k - 1Z) * a * 1_000_000Z * Round_plain.pi_below ())} = Round_plain.surely_not_def p a k
let (round_plain_is_compactness @ total) (p : t) (a : t) (k : t) : {ok : unit | Round_plain.is_compactness p a k === (0Z <= k && (k = 0Z || Round_plain.surely_fits p a k) && Round_plain.surely_not p a (k + 1Z))} = Round_plain.is_compactness_def p a k
let (round_plain_is_compact @ total) (p : t) (a : t option) (k : t option) (reason : t) : {ok : unit | Round_plain.is_compact p a k reason === (match a with
  | None -> Villages_plain.no_value k && reason = 4Z
  | Some a -> if a < 1Z then Villages_plain.no_value k && reason = 5Z else reason = 0Z && (match k with None -> false | Some k -> Round_plain.is_compactness p a k))} = Round_plain.is_compact_def p a k reason
let (round_plain_is_area_of @ total) (q : Round_spec.basin) (v : t option) : {ok : unit | Round_plain.is_area_of q v === (if q.Round_spec.area = 0Z then (match v, q.Round_spec.stored with None, None -> true | Some v, Some w -> v = w | _ -> false)
  else let f = Areas_plain.ground q.Round_spec.rim in match v with None -> false | Some v -> Plain.is_nearest f.Area_spec.n f.Area_spec.d v)} = Round_plain.is_area_of_def q v
let (round_plain_basin_told @ total) (q : Round_spec.basin) (a : t option list) : {ok : unit | Round_plain.basin_told q a === (match a with
  | k :: Some reason :: Some mm :: area :: east :: north :: Some kx :: Some ky :: [] ->
    let l = Handed.land_of q.Round_spec.rim in let p = Round_plain.length_of_parts kx ky q.Round_spec.rim in
    Villages_plain.near_to l 1Z east && Villages_plain.near_to l 2Z north && Body_plain.are_scales (Body_plain.middle l 2Z) (Some kx) (Some ky) && Plain.is_nearest p 1_000Z mm && Round_plain.is_area_of q area && Round_plain.is_compact p area k reason
  | _ -> false)} = Round_plain.basin_told_def q a
let (round_plain_basin_words_bad @ total) (q : Round_spec.basin) : {ok : unit | Round_plain.basin_words_bad q === (Plain.outside 0Z q.Round_spec.area 1Z)} = Round_plain.basin_words_bad_def q
let (round_plain_basin_too_much @ total) (q : Round_spec.basin) : {ok : unit | Round_plain.basin_too_much q === (100_000_000Z < Land_plain.things_of q.Round_spec.rim)} = Round_plain.basin_too_much_def q
let (round_plain_basin_out_of_range @ total) (q : Round_spec.basin) : {ok : unit | Round_plain.basin_out_of_range q === (Land_plain.some_far q.Round_spec.rim || (match q.Round_spec.stored with None -> false | Some v -> Plain.outside 0Z v 100_000_000_000_000Z))} = Round_plain.basin_out_of_range_def q
let (round_plain_without_scales @ total) (q : Round_spec.basin) : {ok : unit | Round_plain.without_scales q === (not (Body_plain.has_scales (Handed.land_of q.Round_spec.rim)))} = Round_plain.without_scales_def q
let (named_plain_wide @ total) (q : Named_spec.named) : {ok : unit | Named_plain.wide q === (Wide_spec.region_of q.Named_spec.margin q.Named_spec.round q.Named_spec.region)} = Named_plain.wide_def q
let (named_plain_ground_in @ total) (q : Named_spec.named) (o : Land_spec.outline) : {ok : unit | Named_plain.ground_in q o === (Areas_plain.sound (Wide_spec.area_in (Named_plain.wide q) (Areas_plain.hundredth ()) o))} = Named_plain.ground_in_def q o
let (named_plain_is_large @ total) (q : Named_spec.named) (o : Land_spec.outline) : {ok : unit | Named_plain.is_large q o === (let f = Named_plain.ground_in q o in q.Named_spec.least * f.Area_spec.d <= f.Area_spec.n)} = Named_plain.is_large_def q o
let (named_plain_polygon_at @ total) (p : t) (l : Land_spec.outline list) : {ok : unit | Named_plain.polygon_at p l === (match l with [] -> None | o :: r -> if p = 1Z then Some o else Named_plain.polygon_at (p - 1Z) r)} = Named_plain.polygon_at_def p l
let (named_plain_large_count @ total) (q : Named_spec.named) (l : Land_spec.outline list) : {ok : unit | Named_plain.large_count q l === (match l with [] -> 0Z | o :: r -> Named_plain.large_count q r + (if Named_plain.is_large q o then 1Z else 0Z))} = Named_plain.large_count_def q l
let (named_plain_in_front @ total) (q : Named_spec.named) (g : Area_spec.fraction) (i : t) (f : Area_spec.fraction) (p : t) : {ok : unit | Named_plain.in_front q g i f p === (let his = g.Area_spec.n * f.Area_spec.d in let mine = f.Area_spec.n * g.Area_spec.d in if q.Named_spec.order = 1Z then i < p else mine < his || (mine = his && i < p))} = Named_plain.in_front_def q g i f p
let (named_plain_front_count @ total) (q : Named_spec.named) (f : Area_spec.fraction) (p : t) (i : t) (l : Land_spec.outline list) : {ok : unit | Named_plain.front_count q f p i l === (match l with [] -> 0Z | o :: r -> Named_plain.front_count q f p (i + 1Z) r + (if Named_plain.is_large q o && Named_plain.in_front q (Named_plain.ground_in q o) i f p then 1Z else 0Z))} = Named_plain.front_count_def q f p i l
let (named_plain_equal_behind @ total) (q : Named_spec.named) (f : Area_spec.fraction) (p : t) (i : t) (l : Land_spec.outline list) : {ok : unit | Named_plain.equal_behind q f p i l === (match l with [] -> false | o :: r -> Named_plain.equal_behind q f p (i + 1Z) r || (let g = Named_plain.ground_in q o in p < i && Named_plain.is_large q o && g.Area_spec.n * f.Area_spec.d = f.Area_spec.n * g.Area_spec.d))} = Named_plain.equal_behind_def q f p i l
let (named_plain_places_told @ total) (q : Named_spec.named) (l : Area_spec.corner option list) (a : t option list) : {ok : unit | Named_plain.places_told q l a === (match l with
  | [] -> (match a with [] -> true | _ :: _ -> false)
  | p :: r ->
    (match a with
     | v :: Some why :: b -> (match p with None -> (match v with None -> why = 4Z | Some _ -> false) | Some c -> (match v with None -> false | Some v -> why = 0Z && v = Plain.flag (Wide_spec.place_in (Named_plain.wide q) c))) && Named_plain.places_told q r b
     | _ -> false))} = Named_plain.places_told_def q l a
let (named_plain_ridges_told @ total) (q : Named_spec.named) (l : Land_spec.part list) (a : t option list) : {ok : unit | Named_plain.ridges_told q l a === (match l with [] -> Named_plain.places_told q q.Named_spec.places a | w :: r -> (match a with Some v :: b -> v = Plain.flag (Wide_spec.line_in (Named_plain.wide q) w) && Named_plain.ridges_told q r b | _ -> false))} = Named_plain.ridges_told_def q l a
let (named_plain_areas_told @ total) (q : Named_spec.named) (l : Land_spec.outline list) (a : t option list) : {ok : unit | Named_plain.areas_told q l a === (match l with [] -> Named_plain.ridges_told q q.Named_spec.ridges a | o :: r -> (match a with Some v :: b -> (let f = Named_plain.ground_in q o in Plain.is_nearest f.Area_spec.n f.Area_spec.d v) && Named_plain.areas_told q r b | _ -> false))} = Named_plain.areas_told_def q l a
let (named_plain_is_named @ total) (q : Named_spec.named) (j : t) (p : t) (v : t) (w : t) : {ok : unit | Named_plain.is_named q j p v w === (match Named_plain.polygon_at p q.Named_spec.polygons with
  | None -> false
  | Some o -> let f = Named_plain.ground_in q o in Named_plain.is_large q o && Named_plain.front_count q f p 1Z q.Named_spec.polygons = j - 1Z && Plain.is_nearest f.Area_spec.n f.Area_spec.d v && Plain.is_nearest f.Area_spec.n (f.Area_spec.d * q.Named_spec.unit_) w)} = Named_plain.is_named_def q j p v w
let (named_plain_is_cut_at @ total) (q : Named_spec.named) (last : t) : {ok : unit | Named_plain.is_cut_at q last === (q.Named_spec.order <> 1Z && (match Named_plain.polygon_at last q.Named_spec.polygons with None -> false | Some o -> Named_plain.equal_behind q (Named_plain.ground_in q o) last 1Z q.Named_spec.polygons))} = Named_plain.is_cut_at_def q last
let (named_plain_named_from @ total) (q : Named_spec.named) (cut : t) (j : t) (k : t) (last : t) (a : t option list) : {ok : unit | Named_plain.named_from q cut j k last a === (if k < j then cut = Plain.flag (Named_plain.is_cut_at q last) && Named_plain.areas_told q q.Named_spec.polygons a
  else match a with Some p :: Some v :: Some w :: b -> Named_plain.is_named q j p v w && Named_plain.named_from q cut (j + 1Z) k p b | _ -> false)} = Named_plain.named_from_def q cut j k last a
let (named_plain_named_told @ total) (q : Named_spec.named) (a : t option list) : {ok : unit | Named_plain.named_told q a === (match a with
  | Some n :: Some cut :: Some k :: b -> n = Named_plain.large_count q q.Named_spec.polygons && (if n < q.Named_spec.top then k = n else k = q.Named_spec.top) && Named_plain.named_from q cut 1Z k 0Z b
  | _ -> false)} = Named_plain.named_told_def q a
let (named_plain_named_words_bad @ total) (q : Named_spec.named) : {ok : unit | Named_plain.named_words_bad q === (Plain.outside 0Z q.Named_spec.margin 10_000_000_000_000Z || Plain.outside 1Z q.Named_spec.round 64Z || Plain.outside 0Z q.Named_spec.order 1Z || Plain.outside 1Z q.Named_spec.least 100_000_000_000_000_000Z || Plain.outside 0Z q.Named_spec.top 1_000_000Z || Plain.outside 1Z q.Named_spec.unit_ 1_000_000_000Z)} = Named_plain.named_words_bad_def q
let (named_plain_ridges_in @ total) (l : Land_spec.part list) : {ok : unit | Named_plain.ridges_in l === (match l with [] -> 0Z | _ :: r -> Named_plain.ridges_in r + 1Z)} = Named_plain.ridges_in_def l
let (named_plain_things_of_ridges @ total) (l : Land_spec.part list) : {ok : unit | Named_plain.things_of_ridges l === (match l with [] -> 0Z | w :: r -> Named_plain.things_of_ridges r + Land_plain.things_of_part w - 1Z)} = Named_plain.things_of_ridges_def l
let (named_plain_named_too_much @ total) (q : Named_spec.named) : {ok : unit | Named_plain.named_too_much q === (1_000_000Z < Towns_plain.watersheds_in q.Named_spec.polygons || 1_000_000Z < Named_plain.ridges_in q.Named_spec.ridges || 1_000_000Z < Towns_plain.places_in q.Named_spec.places
  || 100_000_000Z < Land_plain.things_of q.Named_spec.region + Towns_plain.things_of_region q.Named_spec.polygons + Named_plain.things_of_ridges q.Named_spec.ridges)} = Named_plain.named_too_much_def q
let (named_plain_some_near_border @ total) (m : t) (r : Land_spec.ring) : {ok : unit | Named_plain.some_near_border m r === (match r with
  | [] -> false
  | c :: s -> Named_plain.some_near_border m s || 180_000_000_000_000_000Z - m < c.Area_spec.x || c.Area_spec.x < m - 180_000_000_000_000_000Z || 60_000_000_000_000_000Z - m < c.Area_spec.y || c.Area_spec.y < m - 60_000_000_000_000_000Z)} = Named_plain.some_near_border_def m r
let (named_plain_part_near_border @ total) (m : t) (p : Land_spec.part) : {ok : unit | Named_plain.part_near_border m p === (match p with [] -> false | r :: s -> Named_plain.part_near_border m s || Named_plain.some_near_border m r)} = Named_plain.part_near_border_def m p
let (named_plain_land_near_border @ total) (m : t) (o : Land_spec.outline) : {ok : unit | Named_plain.land_near_border m o === (match o with [] -> false | p :: s -> Named_plain.land_near_border m s || Named_plain.part_near_border m p)} = Named_plain.land_near_border_def m o
let (named_plain_some_ridge_far @ total) (l : Land_spec.part list) : {ok : unit | Named_plain.some_ridge_far l === (match l with [] -> false | w :: r -> Named_plain.some_ridge_far r || Land_plain.part_far w)} = Named_plain.some_ridge_far_def l
let (named_plain_named_out_of_range @ total) (q : Named_spec.named) : {ok : unit | Named_plain.named_out_of_range q === (Named_plain.land_near_border q.Named_spec.margin q.Named_spec.region || Towns_plain.region_far q.Named_spec.polygons || Named_plain.some_ridge_far q.Named_spec.ridges || Towns_plain.some_place_far q.Named_spec.places)} = Named_plain.named_out_of_range_def q
let (answer_plain_place_at @ total) (i : t) (l : Area_spec.corner option list) : {ok : unit | Answer_plain.place_at i l === (match l with [] -> None | p :: r -> if i = 1Z then Some p else Answer_plain.place_at (i - 1Z) r)} = Answer_plain.place_at_def i l
let (answer_plain_with_axis @ total) (axis : t) (q : Towns_spec.towns) : {ok : unit | Answer_plain.with_axis axis q === ({ Towns_spec.axis; region = q.Towns_spec.region; places = q.Towns_spec.places })} = Answer_plain.with_axis_def axis q
let (answer_plain_with_region @ total) (l : Land_spec.outline list) (q : Towns_spec.towns) : {ok : unit | Answer_plain.with_region l q === ({ Towns_spec.axis = q.Towns_spec.axis; region = l; places = q.Towns_spec.places })} = Answer_plain.with_region_def l q
let (answer_plain_with_part @ total) (i : t) (p : Land_spec.part) (o : Land_spec.outline) : {ok : unit | Answer_plain.with_part i p o === (if i = 1Z then Some (p :: o) else match o with [] -> None | q :: r -> (match Answer_plain.with_part (i - 1Z) p r with None -> None | Some m -> Some (q :: m)))} = Answer_plain.with_part_def i p o
let (answer_plain_with_ring @ total) (i : t) (h : Land_spec.ring) (p : Land_spec.part) : {ok : unit | Answer_plain.with_ring i h p === (if i = 1Z then Some (h :: p) else match p with [] -> None | r :: s -> (match Answer_plain.with_ring (i - 1Z) h s with None -> None | Some m -> Some (r :: m)))} = Answer_plain.with_ring_def i h p
let (answer_plain_with_hole @ total) (j : t) (i : t) (h : Land_spec.ring) (o : Land_spec.outline) : {ok : unit | Answer_plain.with_hole j i h o === (match o with
  | [] -> None
  | p :: s ->
    if j = 1Z then (if i <= 1Z then None else match Answer_plain.with_ring i h p with None -> None | Some q -> Some (q :: s))
    else (match Answer_plain.with_hole (j - 1Z) i h s with None -> None | Some m -> Some (p :: m)))} = Answer_plain.with_hole_def j i h o
let (answer_plain_region_with_part @ total) (w : t) (i : t) (p : Land_spec.part) (l : Land_spec.outline list) : {ok : unit | Answer_plain.region_with_part w i p l === (match l with
  | [] -> None
  | o :: r -> if w = 1Z then (match Answer_plain.with_part i p o with None -> None | Some m -> Some (m :: r)) else (match Answer_plain.region_with_part (w - 1Z) i p r with None -> None | Some m -> Some (o :: m)))} = Answer_plain.region_with_part_def w i p l
let (answer_plain_region_with_hole @ total) (w : t) (j : t) (i : t) (h : Land_spec.ring) (l : Land_spec.outline list) : {ok : unit | Answer_plain.region_with_hole w j i h l === (match l with
  | [] -> None
  | o :: r -> if w = 1Z then (match Answer_plain.with_hole j i h o with None -> None | Some m -> Some (m :: r)) else (match Answer_plain.region_with_hole (w - 1Z) j i h r with None -> None | Some m -> Some (o :: m)))} = Answer_plain.region_with_hole_def w j i h l
let (answer_plain_with_corner @ total) (i : t) (c : Area_spec.corner) (r : Land_spec.ring) : {ok : unit | Answer_plain.with_corner i c r === (match r with [] -> None | a :: s -> if i = 1Z then Some (a :: c :: s) else (match Answer_plain.with_corner (i - 1Z) c s with None -> None | Some m -> Some (a :: m)))} = Answer_plain.with_corner_def i c r
let (answer_plain_corner_at @ total) (i : t) (r : Land_spec.ring) : {ok : unit | Answer_plain.corner_at i r === (match r with [] -> None | a :: s -> if i = 1Z then Some a else Answer_plain.corner_at (i - 1Z) s)} = Answer_plain.corner_at_def i r
let (answer_plain_corner_behind @ total) (first : Area_spec.corner) (i : t) (r : Land_spec.ring) : {ok : unit | Answer_plain.corner_behind first i r === (match r with [] -> first | _ :: s -> if i = 1Z then (match s with [] -> first | b :: _ -> b) else Answer_plain.corner_behind first (i - 1Z) s)} = Answer_plain.corner_behind_def first i r
let (answer_plain_without @ total) (p : Land_spec.part) (o : Land_spec.outline) : {ok : unit | Answer_plain.without p o === (match o with [] -> None | q :: r -> if q === p then Some r else (match Answer_plain.without p r with None -> None | Some m -> Some (q :: m)))} = Answer_plain.without_def p o
let (answer_plain_same_parts @ total) (o : Land_spec.outline) (l : Land_spec.outline) : {ok : unit | Answer_plain.same_parts o l === (match o with [] -> (match l with [] -> true | _ :: _ -> false) | p :: r -> (match Answer_plain.without p l with None -> false | Some m -> Answer_plain.same_parts r m))} = Answer_plain.same_parts_def o l
let (answer_plain_rectangle @ total) (west : t) (south : t) (east : t) (north : t) : {ok : unit | Answer_plain.rectangle west south east north === ([ { Area_spec.x = west; y = south }; { Area_spec.x = east; y = south }; { Area_spec.x = east; y = north }; { Area_spec.x = west; y = north } ])} = Answer_plain.rectangle_def west south east north
let (answer_plain_with_stored @ total) (area : t) (v : t option) (q : Round_spec.basin) : {ok : unit | Answer_plain.with_stored area v q === ({ Round_spec.area; rim = q.Round_spec.rim; stored = v })} = Answer_plain.with_stored_def area v q
let (item_plain_ridge_at @ total) (i : t) (l : Land_spec.part list) : {ok : unit | Item_plain.ridge_at i l === (match l with [] -> None | w :: r -> if i = 1Z then Some w else Item_plain.ridge_at (i - 1Z) r)} = Item_plain.ridge_at_def i l
let (item_plain_with_polygon @ total) (i : t) (o : Land_spec.outline) (l : Land_spec.outline list) : {ok : unit | Item_plain.with_polygon i o l === (if i = 1Z then Some (o :: l) else match l with [] -> None | p :: r -> (match Item_plain.with_polygon (i - 1Z) o r with None -> None | Some m -> Some (p :: m)))} = Item_plain.with_polygon_def i o l
let (item_plain_with_polygons @ total) (l : Land_spec.outline list) (q : Named_spec.named) : {ok : unit | Item_plain.with_polygons l q === ({ Named_spec.margin = q.Named_spec.margin; round = q.Named_spec.round; order = q.Named_spec.order; least = q.Named_spec.least; top = q.Named_spec.top; unit_ = q.Named_spec.unit_; region = q.Named_spec.region; polygons = l; ridges = q.Named_spec.ridges; places = q.Named_spec.places })} = Item_plain.with_polygons_def l q
let (item_plain_with_round @ total) (n : t) (q : Named_spec.named) : {ok : unit | Item_plain.with_round n q === ({ Named_spec.margin = q.Named_spec.margin; round = n; order = q.Named_spec.order; least = q.Named_spec.least; top = q.Named_spec.top; unit_ = q.Named_spec.unit_; region = q.Named_spec.region; polygons = q.Named_spec.polygons; ridges = q.Named_spec.ridges; places = q.Named_spec.places })} = Item_plain.with_round_def n q
let (item_plain_named_count @ total) (q : Named_spec.named) : {ok : unit | Item_plain.named_count q === (let n = Named_plain.large_count q q.Named_spec.polygons in if n < q.Named_spec.top then n else q.Named_spec.top)} = Item_plain.named_count_def q
let (item_plain_rank @ total) (q : Named_spec.named) (o : Land_spec.outline) (p : t) : {ok : unit | Item_plain.rank q o p === (Named_plain.front_count q (Named_plain.ground_in q o) p 1Z q.Named_spec.polygons + 1Z)} = Item_plain.rank_def q o p
let (item_plain_behind_of @ total) (n : t) (a : t option list) : {ok : unit | Item_plain.behind_of n a === (if n <= 0Z then a else match a with [] -> [] | _ :: b -> Item_plain.behind_of (n - 1Z) b)} = Item_plain.behind_of_def n a
let (real_spec_nearest @ total) (n : t) (d : t) : {ok : unit | Real_spec.nearest n d === ((2Z * n + d) / (2Z * d))} = Real_spec.nearest_def n d
let (real_spec_shrink @ total) (y : t) : {ok : unit | Real_spec.shrink y === (let c = Real_spec.cosine (Real_spec.angle y) in
  Real_spec.one () - Real_spec.e_above () * (Real_spec.one () - c * c / Real_spec.one ()) / Real_spec.e_below ())} = Real_spec.shrink_def y
let (real_spec_one @ total) (u : unit) : {ok : unit | Real_spec.one () === (1_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Real_spec.one_def ()
let (real_spec_east_above @ total) (y : t) : {ok : unit | Real_spec.east_above y === (Real_spec.pi20 () * Real_spec.axis () * Real_spec.cosine (Real_spec.angle y))} = Real_spec.east_above_def y
let (real_spec_east_below @ total) (r : t) : {ok : unit | Real_spec.east_below r === (180Z * Real_spec.ten20 () * r)} = Real_spec.east_below_def r
let (real_spec_north_above @ total) (u : unit) : {ok : unit | Real_spec.north_above () === (Real_spec.pi20 () * Real_spec.axis () * (Real_spec.e_below () - Real_spec.e_above ()) * Real_spec.one () * Real_spec.one ())} = Real_spec.north_above_def ()
let (real_spec_north_below @ total) (y : t) (r : t) : {ok : unit | Real_spec.north_below y r === (180Z * Real_spec.ten20 () * Real_spec.e_below () * Real_spec.shrink y * r)} = Real_spec.north_below_def y r
let (real_spec_cosine @ total) (v : t) : {ok : unit | Real_spec.cosine v === (let x = v * v / Real_spec.one () in
  let y13 = Real_spec.bracket 650Z x (Real_spec.one ()) in
  let y12 = Real_spec.bracket 552Z x y13 in
  let y11 = Real_spec.bracket 462Z x y12 in
  let y10 = Real_spec.bracket 380Z x y11 in
  let y9 = Real_spec.bracket 306Z x y10 in
  let y8 = Real_spec.bracket 240Z x y9 in
  let y7 = Real_spec.bracket 182Z x y8 in
  let y6 = Real_spec.bracket 132Z x y7 in
  let y5 = Real_spec.bracket 90Z x y6 in
  let y4 = Real_spec.bracket 56Z x y5 in
  let y3 = Real_spec.bracket 30Z x y4 in
  let y2 = Real_spec.bracket 12Z x y3 in
  Real_spec.bracket 2Z x y2)} = Real_spec.cosine_def v
let (real_spec_angle @ total) (y : t) : {ok : unit | Real_spec.angle y === (y * Real_spec.pi20 () * Real_spec.one () / (180_000_000_000Z * Real_spec.ten20 ()))} = Real_spec.angle_def y
let (real_spec_e_above @ total) (u : unit) : {ok : unit | Real_spec.e_above () === (1_000_000_000Z * (2Z * Real_spec.flat () - 1_000_000_000Z))} = Real_spec.e_above_def ()
let (real_spec_e_below @ total) (u : unit) : {ok : unit | Real_spec.e_below () === (Real_spec.flat () * Real_spec.flat ())} = Real_spec.e_below_def ()
let (real_spec_pi20 @ total) (u : unit) : {ok : unit | Real_spec.pi20 () === (314_159_265_358_979_323_846Z)} = Real_spec.pi20_def ()
let (real_spec_axis @ total) (u : unit) : {ok : unit | Real_spec.axis () === (6_378_137_000Z)} = Real_spec.axis_def ()
let (real_spec_ten20 @ total) (u : unit) : {ok : unit | Real_spec.ten20 () === (100_000_000_000_000_000_000Z)} = Real_spec.ten20_def ()
let (real_spec_bracket @ total) (k : t) (x : t) (y : t) : {ok : unit | Real_spec.bracket k x y === (Real_spec.one () - x * y / (k * Real_spec.one ()))} = Real_spec.bracket_def k x y
let (real_spec_flat @ total) (u : unit) : {ok : unit | Real_spec.flat () === (298_257_223_563Z)} = Real_spec.flat_def ()
let (ground_spec_area @ total) (d : t) (n : t) (s : t) (w : t) : {ok : unit | Ground_spec.area d n s w === ((2Z * Ground_spec.above d n s w + Ground_spec.below d) / (2Z * Ground_spec.below d))} = Ground_spec.area_def d n s w
let (ground_spec_above @ total) (d : t) (n : t) (s : t) (w : t) : {ok : unit | Ground_spec.above d n s w === (w * Ground_spec.pi20 () * Ground_spec.radius () * Ground_spec.radius () * (Ground_spec.e_below () - Ground_spec.e_above ()) * (Ground_spec.zone (Ground_spec.sine (Ground_spec.angle d n)) - Ground_spec.zone (Ground_spec.sine (Ground_spec.angle d s))))} = Ground_spec.above_def d n s w
let (ground_spec_below @ total) (d : t) : {ok : unit | Ground_spec.below d === (180Z * Ground_spec.ten20 () * d * Ground_spec.e_below () * Ground_spec.scale ())} = Ground_spec.below_def d
let (ground_spec_pi20 @ total) (u : unit) : {ok : unit | Ground_spec.pi20 () === (314_159_265_358_979_323_846Z)} = Ground_spec.pi20_def ()
let (ground_spec_radius @ total) (u : unit) : {ok : unit | Ground_spec.radius () === (637_813_700Z)} = Ground_spec.radius_def ()
let (ground_spec_e_below @ total) (u : unit) : {ok : unit | Ground_spec.e_below () === (Ground_spec.flat () * Ground_spec.flat ())} = Ground_spec.e_below_def ()
let (ground_spec_e_above @ total) (u : unit) : {ok : unit | Ground_spec.e_above () === (2_000_000_000Z * Ground_spec.flat () - 1_000_000_000_000_000_000Z)} = Ground_spec.e_above_def ()
let (ground_spec_zone @ total) (s : t) : {ok : unit | Ground_spec.zone s === (let u = Ground_spec.e_above () * s * s / (Ground_spec.e_below () * Ground_spec.scale ()) in
  let y10 = Ground_spec.term 10Z u 0Z in
  let y9 = Ground_spec.term 9Z u y10 in
  let y8 = Ground_spec.term 8Z u y9 in
  let y7 = Ground_spec.term 7Z u y8 in
  let y6 = Ground_spec.term 6Z u y7 in
  let y5 = Ground_spec.term 5Z u y6 in
  let y4 = Ground_spec.term 4Z u y5 in
  let y3 = Ground_spec.term 3Z u y4 in
  let y2 = Ground_spec.term 2Z u y3 in
  let y1 = Ground_spec.term 1Z u y2 in
  let y0 = Ground_spec.term 0Z u y1 in
  s * y0 / Ground_spec.scale ())} = Ground_spec.zone_def s
let (ground_spec_sine @ total) (x : t) : {ok : unit | Ground_spec.sine x === (let xx = x * x / Ground_spec.scale () in
  let y13 = Ground_spec.bracket 702Z xx (Ground_spec.scale ()) in
  let y12 = Ground_spec.bracket 600Z xx y13 in
  let y11 = Ground_spec.bracket 506Z xx y12 in
  let y10 = Ground_spec.bracket 420Z xx y11 in
  let y9 = Ground_spec.bracket 342Z xx y10 in
  let y8 = Ground_spec.bracket 272Z xx y9 in
  let y7 = Ground_spec.bracket 210Z xx y8 in
  let y6 = Ground_spec.bracket 156Z xx y7 in
  let y5 = Ground_spec.bracket 110Z xx y6 in
  let y4 = Ground_spec.bracket 72Z xx y5 in
  let y3 = Ground_spec.bracket 42Z xx y4 in
  let y2 = Ground_spec.bracket 20Z xx y3 in
  let y1 = Ground_spec.bracket 6Z xx y2 in
  x * y1 / Ground_spec.scale ())} = Ground_spec.sine_def x
let (ground_spec_angle @ total) (d : t) (v : t) : {ok : unit | Ground_spec.angle d v === (v * Ground_spec.pi20 () * Ground_spec.scale () / (180Z * Ground_spec.ten20 () * d))} = Ground_spec.angle_def d v
let (ground_spec_ten20 @ total) (u : unit) : {ok : unit | Ground_spec.ten20 () === (100_000_000_000_000_000_000Z)} = Ground_spec.ten20_def ()
let (ground_spec_scale @ total) (u : unit) : {ok : unit | Ground_spec.scale () === (1_208_925_819_614_629_174_706_176Z)} = Ground_spec.scale_def ()
let (ground_spec_flat @ total) (u : unit) : {ok : unit | Ground_spec.flat () === (298_257_223_563Z)} = Ground_spec.flat_def ()
let (ground_spec_term @ total) (k : t) (u : t) (y : t) : {ok : unit | Ground_spec.term k u y === ((k + 1Z) * Ground_spec.scale () / (2Z * k + 1Z) + u * y / Ground_spec.scale ())} = Ground_spec.term_def k u y
let (ground_spec_bracket @ total) (c : t) (xx : t) (y : t) : {ok : unit | Ground_spec.bracket c xx y === (Ground_spec.scale () - xx * y / (c * Ground_spec.scale ()))} = Ground_spec.bracket_def c xx y
let (area_spec_area @ total) (s : Area_spec.surface) (u : t) (shape : Area_spec.corner list list list) : {ok : unit | Area_spec.area s u shape === (match Area_spec.shape_box shape Area_spec.Nothing with
  | Area_spec.Nothing -> Area_spec.zero ()
  | Area_spec.Box (_, _, south, north) -> Area_spec.measured s u true (Area_spec.edges 0Z 1Z shape []) south north)} = Area_spec.area_def s u shape
let (area_spec_shape_box @ total) (parts : Area_spec.corner list list list) (b : Area_spec.box) : {ok : unit | Area_spec.shape_box parts b === (match parts with [] -> b | p :: later -> Area_spec.part_box p (Area_spec.shape_box later b))} = Area_spec.shape_box_def parts b
let (area_spec_zero @ total) (_ : unit) : {ok : unit | Area_spec.zero () === ({ Area_spec.n = 0Z; Area_spec.d = 1Z })} = Area_spec.zero_def ()
let (area_spec_measured @ total) (s : Area_spec.surface) (u : t) (alone : bool) (l : Area_spec.edge list) (south : t) (north : t) : {ok : unit | Area_spec.measured s u alone l south north === (let j = south / u in
  Area_spec.in_cm2 u (Area_spec.sum 24Z (Area_spec.strips s u alone l north j (j * u))))} = Area_spec.measured_def s u alone l south north
let (area_spec_edges @ total) (part : t) (step : t) (parts : Area_spec.corner list list list) (rest : Area_spec.edge list) : {ok : unit | Area_spec.edges part step parts rest === (match parts with [] -> rest | p :: later -> Area_spec.part_edges part p (Area_spec.edges (part + step) step later rest))} = Area_spec.edges_def part step parts rest
let (area_spec_at_most @ total) (a : Area_spec.fraction) (b : Area_spec.fraction) : {ok : unit | Area_spec.at_most a b === (a.Area_spec.n * b.Area_spec.d <= b.Area_spec.n * a.Area_spec.d)} = Area_spec.at_most_def a b
let (area_spec_part_box @ total) (rings : Area_spec.corner list list) (b : Area_spec.box) : {ok : unit | Area_spec.part_box rings b === (match rings with [] -> b | ring :: later -> Area_spec.ring_box ring (Area_spec.part_box later b))} = Area_spec.part_box_def rings b
let (area_spec_in_cm2 @ total) (u : t) (f : Area_spec.fraction) : {ok : unit | Area_spec.in_cm2 u f === (Area_spec.reduced { Area_spec.n = 10Z * f.Area_spec.n; Area_spec.d = f.Area_spec.d * (u * u) })} = Area_spec.in_cm2_def u f
let (area_spec_sum @ total) (rounds : t) (l : Area_spec.fraction list) : {ok : unit | Area_spec.sum rounds l === (if 0Z < rounds then Area_spec.sum (rounds - 1Z) (Area_spec.by_two l) else Area_spec.one_by_one l)} = Area_spec.sum_def rounds l
let (area_spec_strips @ total) (s : Area_spec.surface) (u : t) (alone : bool) (l : Area_spec.edge list) (top : t) (j : t) (low : t) : {ok : unit | Area_spec.strips s u alone l top j low === (if 0Z < u && low < top then Area_spec.times (Area_spec.cell s j) (Area_spec.strip alone l low (low + u)) :: Area_spec.strips s u alone l top (j + 1Z) (low + u)
  else [])} = Area_spec.strips_def s u alone l top j low
let (area_spec_part_edges @ total) (part : t) (rings : Area_spec.corner list list) (rest : Area_spec.edge list) : {ok : unit | Area_spec.part_edges part rings rest === (match rings with [] -> rest | ring :: later -> Area_spec.ring_edges part ring (Area_spec.part_edges part later rest))} = Area_spec.part_edges_def part rings rest
let (area_spec_apart @ total) (a : Area_spec.box) (b : Area_spec.box) : {ok : unit | Area_spec.apart a b === (match a with
  | Area_spec.Nothing -> true
  | Area_spec.Box (w, e, s, n) -> (match b with Area_spec.Nothing -> true | Area_spec.Box (w2, e2, s2, n2) -> e <= w2 || e2 <= w || n <= s2 || n2 <= s))} = Area_spec.apart_def a b
let (area_spec_ring_box @ total) (ring : Area_spec.corner list) (b : Area_spec.box) : {ok : unit | Area_spec.ring_box ring b === (match ring with [] -> b | c :: later -> Area_spec.with_corner c (Area_spec.ring_box later b))} = Area_spec.ring_box_def ring b
let (area_spec_reduced @ total) (f : Area_spec.fraction) : {ok : unit | Area_spec.reduced f === (let g = Area_spec.divisor (if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n) f.Area_spec.d in
  if 1Z < g then { Area_spec.n = f.Area_spec.n / g; Area_spec.d = f.Area_spec.d / g } else f)} = Area_spec.reduced_def f
let (area_spec_by_two @ total) (l : Area_spec.fraction list) : {ok : unit | Area_spec.by_two l === (match l with
  | [] -> []
  | a :: later -> (match later with [] -> [a] | b :: rest -> Area_spec.reduced (Area_spec.plus a b) :: Area_spec.by_two rest))} = Area_spec.by_two_def l
let (area_spec_one_by_one @ total) (l : Area_spec.fraction list) : {ok : unit | Area_spec.one_by_one l === (match l with [] -> Area_spec.zero () | a :: later -> Area_spec.plus a (Area_spec.one_by_one later))} = Area_spec.one_by_one_def l
let (area_spec_times @ total) (k : t) (f : Area_spec.fraction) : {ok : unit | Area_spec.times k f === ({ Area_spec.n = k * f.Area_spec.n; Area_spec.d = f.Area_spec.d })} = Area_spec.times_def k f
let (area_spec_cell @ total) (s : Area_spec.surface) (j : t) : {ok : unit | Area_spec.cell s j === (match s with Area_spec.Steps -> Ground_spec.area 1000Z (10Z * j + 10Z) (10Z * j) 1Z | Area_spec.Degrees -> 1Z)} = Area_spec.cell_def s j
let (area_spec_strip @ total) (alone : bool) (l : Area_spec.edge list) (low : t) (high : t) : {ok : unit | Area_spec.strip alone l low high === (let here = Area_spec.within low high l in
  let last = { Area_spec.above = high; Area_spec.below = 1Z; Area_spec.of_part = 0Z } in
  let heights = Area_spec.sorted (Area_spec.ends low high here (Area_spec.crossings low high here [last])) in
  Area_spec.sum 24Z (Area_spec.slabs alone here { Area_spec.above = low; Area_spec.below = 1Z; Area_spec.of_part = 0Z } heights))} = Area_spec.strip_def alone l low high
let (area_spec_ring_edges @ total) (part : t) (ring : Area_spec.corner list) (rest : Area_spec.edge list) : {ok : unit | Area_spec.ring_edges part ring rest === (match ring with [] -> rest | a :: later -> Area_spec.sides part a a later rest)} = Area_spec.ring_edges_def part ring rest
let (area_spec_most @ total) (a : t) (b : t) : {ok : unit | Area_spec.most a b === (if a < b then b else a)} = Area_spec.most_def a b
let (area_spec_least @ total) (a : t) (b : t) : {ok : unit | Area_spec.least a b === (if b < a then b else a)} = Area_spec.least_def a b
let (area_spec_with_corner @ total) (c : Area_spec.corner) (b : Area_spec.box) : {ok : unit | Area_spec.with_corner c b === (match b with
  | Area_spec.Nothing -> Area_spec.Box (c.Area_spec.x, c.Area_spec.x, c.Area_spec.y, c.Area_spec.y)
  | Area_spec.Box (west, east, south, north) -> Area_spec.Box (Area_spec.least c.Area_spec.x west, Area_spec.most c.Area_spec.x east, Area_spec.least c.Area_spec.y south, Area_spec.most c.Area_spec.y north))} = Area_spec.with_corner_def c b
let (area_spec_divisor @ total) (a : t) (b : t) : {ok : unit | Area_spec.divisor a b === (if 0Z < b then Area_spec.divisor b (a mod b) else a)} = Area_spec.divisor_def a b
let (area_spec_plus @ total) (a : Area_spec.fraction) (b : Area_spec.fraction) : {ok : unit | Area_spec.plus a b === (if a.Area_spec.n = 0Z then b else if b.Area_spec.n = 0Z then a else { Area_spec.n = a.Area_spec.n * b.Area_spec.d + b.Area_spec.n * a.Area_spec.d; Area_spec.d = a.Area_spec.d * b.Area_spec.d })} = Area_spec.plus_def a b
let (area_spec_within @ total) (low : t) (high : t) (l : Area_spec.edge list) : {ok : unit | Area_spec.within low high l === (match l with
  | [] -> []
  | e :: later -> if e.Area_spec.low < high && low < e.Area_spec.high then e :: Area_spec.within low high later else Area_spec.within low high later)} = Area_spec.within_def low high l
let (area_spec_sorted @ total) (l : Area_spec.place list) : {ok : unit | Area_spec.sorted l === (Area_spec.merged_in 24Z (Area_spec.single l))} = Area_spec.sorted_def l
let (area_spec_ends @ total) (low : t) (high : t) (l : Area_spec.edge list) (rest : Area_spec.place list) : {ok : unit | Area_spec.ends low high l rest === (match l with [] -> rest | e :: later -> Area_spec.inner low high e.Area_spec.low (Area_spec.inner low high e.Area_spec.high (Area_spec.ends low high later rest)))} = Area_spec.ends_def low high l rest
let (area_spec_crossings @ total) (low : t) (high : t) (l : Area_spec.edge list) (rest : Area_spec.place list) : {ok : unit | Area_spec.crossings low high l rest === (match l with [] -> rest | e :: later -> Area_spec.crossings_of low high e later (Area_spec.crossings low high later rest))} = Area_spec.crossings_def low high l rest
let (area_spec_slabs @ total) (alone : bool) (l : Area_spec.edge list) (a : Area_spec.place) (heights : Area_spec.place list) : {ok : unit | Area_spec.slabs alone l a heights === (match heights with [] -> [] | b :: later -> Area_spec.slab alone l a b :: Area_spec.slabs alone l b later)} = Area_spec.slabs_def alone l a heights
let (area_spec_sides @ total) (part : t) (first : Area_spec.corner) (a : Area_spec.corner) (later : Area_spec.corner list) (rest : Area_spec.edge list) : {ok : unit | Area_spec.sides part first a later rest === (match later with
  | [] -> Area_spec.side part a first rest
  | b :: more -> Area_spec.side part a b (Area_spec.sides part first b more rest))} = Area_spec.sides_def part first a later rest
let (area_spec_upward @ total) (part : t) (a : Area_spec.corner) (b : Area_spec.corner) : {ok : unit | Area_spec.upward part a b === ({ part; Area_spec.low = a.Area_spec.y; Area_spec.high = b.Area_spec.y; Area_spec.cut = a.Area_spec.x * (b.Area_spec.y - a.Area_spec.y) - a.Area_spec.y * (b.Area_spec.x - a.Area_spec.x); Area_spec.lean = b.Area_spec.x - a.Area_spec.x; Area_spec.rise = b.Area_spec.y - a.Area_spec.y })} = Area_spec.upward_def part a b
let (area_spec_merged_in @ total) (rounds : t) (l : Area_spec.place list list) : {ok : unit | Area_spec.merged_in rounds l === (if 0Z < rounds then Area_spec.merged_in (rounds - 1Z) (Area_spec.merged_by_two l) else Area_spec.all_merged l)} = Area_spec.merged_in_def rounds l
let (area_spec_single @ total) (l : Area_spec.place list) : {ok : unit | Area_spec.single l === (match l with [] -> [] | p :: later -> [p] :: Area_spec.single later)} = Area_spec.single_def l
let (area_spec_inner @ total) (low : t) (high : t) (y : t) (rest : Area_spec.place list) : {ok : unit | Area_spec.inner low high y rest === (if low < y && y < high then { Area_spec.above = y; Area_spec.below = 1Z; Area_spec.of_part = 0Z } :: rest else rest)} = Area_spec.inner_def low high y rest
let (area_spec_crossings_of @ total) (low : t) (high : t) (e : Area_spec.edge) (l : Area_spec.edge list) (rest : Area_spec.place list) : {ok : unit | Area_spec.crossings_of low high e l rest === (match l with [] -> rest | f :: later -> Area_spec.crossing low high e f (Area_spec.crossings_of low high e later rest))} = Area_spec.crossings_of_def low high e l rest
let (area_spec_slab @ total) (alone : bool) (l : Area_spec.edge list) (a : Area_spec.place) (b : Area_spec.place) : {ok : unit | Area_spec.slab alone l a b === (let high = b.Area_spec.above * a.Area_spec.below - a.Area_spec.above * b.Area_spec.below in
  if high <= 0Z then Area_spec.zero ()
  else
  let below = a.Area_spec.below * b.Area_spec.below in
  let m = a.Area_spec.above * b.Area_spec.below + b.Area_spec.above * a.Area_spec.below in
  let d = 2Z * below in
  let long = Area_spec.length_inside alone false [] (Area_spec.sorted (Area_spec.at_height m d l)) in
  Area_spec.reduced { Area_spec.n = long.Area_spec.n * high; Area_spec.d = long.Area_spec.d * d * below })} = Area_spec.slab_def alone l a b
let (area_spec_side @ total) (part : t) (a : Area_spec.corner) (b : Area_spec.corner) (rest : Area_spec.edge list) : {ok : unit | Area_spec.side part a b rest === (if a.Area_spec.y < b.Area_spec.y then Area_spec.upward part a b :: rest else if b.Area_spec.y < a.Area_spec.y then Area_spec.upward part b a :: rest else rest)} = Area_spec.side_def part a b rest
let (area_spec_merged_by_two @ total) (l : Area_spec.place list list) : {ok : unit | Area_spec.merged_by_two l === (match l with
  | [] -> []
  | a :: later -> (match later with [] -> [a] | b :: rest -> Area_spec.merged a b :: Area_spec.merged_by_two rest))} = Area_spec.merged_by_two_def l
let (area_spec_all_merged @ total) (l : Area_spec.place list list) : {ok : unit | Area_spec.all_merged l === (match l with [] -> [] | a :: later -> Area_spec.merged a (Area_spec.all_merged later))} = Area_spec.all_merged_def l
let (area_spec_crossing @ total) (low : t) (high : t) (e : Area_spec.edge) (f : Area_spec.edge) (rest : Area_spec.place list) : {ok : unit | Area_spec.crossing low high e f rest === (let from = Area_spec.most low (Area_spec.most e.Area_spec.low f.Area_spec.low) in
  let upto = Area_spec.least high (Area_spec.least e.Area_spec.high f.Area_spec.high) in
  if from < upto then
  let turn = e.Area_spec.lean * f.Area_spec.rise - f.Area_spec.lean * e.Area_spec.rise in
  if turn = 0Z then rest
  else
  let y = f.Area_spec.cut * e.Area_spec.rise - e.Area_spec.cut * f.Area_spec.rise in
  let above = if turn < 0Z then 0Z - y else y in
  let below = if turn < 0Z then 0Z - turn else turn in
  if from * below < above && above < upto * below then { above; below; Area_spec.of_part = 0Z } :: rest else rest
  else rest)} = Area_spec.crossing_def low high e f rest
let (area_spec_length_inside @ total) (alone : bool) (was : bool) (odd : t list) (l : Area_spec.place list) : {ok : unit | Area_spec.length_inside alone was odd l === (match l with
  | [] -> Area_spec.zero ()
  | p :: later ->
  let next = Area_spec.toggled p.Area_spec.of_part odd in
  let is = Area_spec.inside alone next in
  let rest = Area_spec.length_inside alone is next later in
  if is then (if was then rest else Area_spec.plus { Area_spec.n = 0Z - p.Area_spec.above; Area_spec.d = p.Area_spec.below } rest)
  else if was then Area_spec.plus { Area_spec.n = p.Area_spec.above; Area_spec.d = p.Area_spec.below } rest else rest)} = Area_spec.length_inside_def alone was odd l
let (area_spec_at_height @ total) (m : t) (d : t) (l : Area_spec.edge list) : {ok : unit | Area_spec.at_height m d l === (match l with
  | [] -> []
  | e :: later ->
  if e.Area_spec.low * d <= m && m < e.Area_spec.high * d
  then { Area_spec.above = 0Z - (e.Area_spec.cut * d + m * e.Area_spec.lean); Area_spec.below = e.Area_spec.rise; Area_spec.of_part = e.Area_spec.part } :: Area_spec.at_height m d later
  else Area_spec.at_height m d later)} = Area_spec.at_height_def m d l
let (area_spec_merged @ total) (a : Area_spec.place list) (b : Area_spec.place list) : {ok : unit | Area_spec.merged a b === (match a with
  | [] -> b
  | p :: a_later ->
  (match b with
  | [] -> a
  | q :: b_later ->
  if Area_spec.before p q then p :: Area_spec.merged a_later (q :: b_later) else q :: Area_spec.merged (p :: a_later) b_later))} = Area_spec.merged_def a b
let (area_spec_toggled @ total) (part : t) (odd : t list) : {ok : unit | Area_spec.toggled part odd === (match odd with [] -> [part] | p :: later -> if p = part then later else p :: Area_spec.toggled part later)} = Area_spec.toggled_def part odd
let (area_spec_inside @ total) (alone : bool) (odd : t list) : {ok : unit | Area_spec.inside alone odd === (Area_spec.in_first odd && (alone || Area_spec.in_second odd))} = Area_spec.inside_def alone odd
let (area_spec_before @ total) (p : Area_spec.place) (q : Area_spec.place) : {ok : unit | Area_spec.before p q === (p.Area_spec.above * q.Area_spec.below <= q.Area_spec.above * p.Area_spec.below)} = Area_spec.before_def p q
let (area_spec_in_first @ total) (odd : t list) : {ok : unit | Area_spec.in_first odd === (match odd with [] -> false | p :: later -> 0Z <= p || Area_spec.in_first later)} = Area_spec.in_first_def odd
let (area_spec_in_second @ total) (odd : t list) : {ok : unit | Area_spec.in_second odd === (match odd with [] -> false | p :: later -> p < 0Z || Area_spec.in_second later)} = Area_spec.in_second_def odd
let (land_spec_put_outline @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_outline o l === (Word_spec.Word (Some (Land_spec.many o)) :: Land_spec.put_parts o l)} = Land_spec.put_outline_def o l
let (land_spec_put_parts @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_parts o l === (match o with [] -> l | p :: s -> Word_spec.Word (Some (Land_spec.many p)) :: Land_spec.put_rings p (Land_spec.put_parts s l))} = Land_spec.put_parts_def o l
let (land_spec_put_place @ total) (p : Area_spec.corner option) (l : Word_spec.word list) : {ok : unit | Land_spec.put_place p l === (match p with None -> Word_spec.Word None :: l | Some c -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: l)} = Land_spec.put_place_def p l
let (land_spec_put_rings @ total) (p : Land_spec.part) (l : Word_spec.word list) : {ok : unit | Land_spec.put_rings p l === (match p with [] -> l | r :: s -> Word_spec.Word (Some (Land_spec.many r)) :: Land_spec.put_corners r (Land_spec.put_rings s l))} = Land_spec.put_rings_def p l
let (land_spec_put_corners @ total) (r : Land_spec.ring) (l : Word_spec.word list) : {ok : unit | Land_spec.put_corners r l === (match r with [] -> l | c :: s -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: Land_spec.put_corners s l)} = Land_spec.put_corners_def r l
let (handed_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Handed.ring_of r === (match r with [] -> [] | c :: s -> Handed.corner_of c :: Handed.ring_of s)} = Handed.ring_of_def r
let (handed_land_of @ total) (o : Land_spec.outline) : {ok : unit | Handed.land_of o === (match o with [] -> [] | p :: s -> Handed.part_of p :: Handed.land_of s)} = Handed.land_of_def o
let (handed_corner_of @ total) (c : Area_spec.corner) : {ok : unit | Handed.corner_of c === ({ In_places__Form_spec.x = Handed.small c.Area_spec.x; y = Handed.small c.Area_spec.y })} = Handed.corner_of_def c
let (handed_part_of @ total) (p : Land_spec.part) : {ok : unit | Handed.part_of p === (match p with [] -> [] | r :: s -> Handed.ring_of r :: Handed.part_of s)} = Handed.part_of_def p
let (handed_small @ total) (v : t) : {ok : unit | Handed.small v === (match to_int_opt v with Some n -> n | None -> 0)} = Handed.small_def v
let (chains_asked_form_put_places @ total) (n : Area_spec.corner option list) (l : Word_spec.word list) : {ok : unit | In_chains__Asked_form.put_places n l === (match n with [] -> l | p :: r -> Land_spec.put_place p (In_chains__Asked_form.put_places r l))} = In_chains__Asked_form.put_places_def n l
let (towns_spec_all_parts @ total) (l : Land_spec.outline list) : {ok : unit | Towns_spec.all_parts l === (match l with [] -> [] | o :: r -> Towns_spec.joined o (Towns_spec.all_parts r))} = Towns_spec.all_parts_def l
let (towns_spec_joined @ total) (o : Land_spec.outline) (l : Land_spec.outline) : {ok : unit | Towns_spec.joined o l === (match o with [] -> l | p :: r -> p :: Towns_spec.joined r l)} = Towns_spec.joined_def o l
let (wide_spec_line_in @ total) (g : Wide_spec.widened) (l : Area_spec.corner list list) : {ok : unit | Wide_spec.line_in g l === (match l with [] -> false | w :: later -> Wide_spec.way_in g w || Wide_spec.line_in g later)} = Wide_spec.line_in_def g l
let (wide_spec_region_of @ total) (m : t) (n : t) (o : Area_spec.corner list list list) : {ok : unit | Wide_spec.region_of m n o === ({ Wide_spec.wings = Wide_spec.wings_of o; hems = (if 0Z < m then Wide_spec.all_hems m o else []); round_it = (if 0Z < m then Wide_spec.rim m n else []) })} = Wide_spec.region_of_def m n o
let (wide_spec_place_in @ total) (g : Wide_spec.widened) (c : Area_spec.corner) : {ok : unit | Wide_spec.place_in g c === (Wide_spec.in_wing g.Wide_spec.wings c || Wide_spec.in_hem g.Wide_spec.round_it g.Wide_spec.hems c)} = Wide_spec.place_in_def g c
let (wide_spec_area_in @ total) (g : Wide_spec.widened) (u : t) (polygon : Area_spec.corner list list list) : {ok : unit | Wide_spec.area_in g u polygon === (let b = Area_spec.shape_box polygon Area_spec.Nothing in let its = Area_spec.edges 0Z 1Z polygon [] in let outline = Wide_spec.wings_near b g.Wide_spec.wings in
  let first = Wide_spec.banded u its outline b in
  match Wide_spec.pieces_near b g.Wide_spec.round_it g.Wide_spec.hems with
  | [] -> first
  | h :: more -> if Area_spec.at_most (Area_spec.area Area_spec.Steps u polygon) first then first else Wide_spec.banded u its (Wide_spec.sheets_put outline (h :: more)) b)} = Wide_spec.area_in_def g u polygon
let (wide_spec_way_in @ total) (g : Wide_spec.widened) (l : Area_spec.corner list) : {ok : unit | Wide_spec.way_in g l === (match l with [] -> false | p :: later -> (match later with [] -> false | q :: _ -> Wide_spec.edge_in g p q || Wide_spec.way_in g later))} = Wide_spec.way_in_def g l
let (wide_spec_wings_of @ total) (o : Area_spec.corner list list list) : {ok : unit | Wide_spec.wings_of o === (match o with [] -> [] | p :: later -> { Wide_spec.wing_box = Area_spec.part_box p Area_spec.Nothing; wing_edges = Area_spec.part_edges 0Z p [] } :: Wide_spec.wings_of later)} = Wide_spec.wings_of_def o
let (wide_spec_all_hems @ total) (m : t) (o : Area_spec.corner list list list) : {ok : unit | Wide_spec.all_hems m o === (match o with [] -> [] | p :: later -> Wide_spec.part_hems m p (Wide_spec.all_hems m later))} = Wide_spec.all_hems_def m o
let (wide_spec_rim @ total) (m : t) (n : t) : {ok : unit | Wide_spec.rim m n === (let l = Wide_spec.by_height (Wide_spec.arc_corners m n 0Z) in Wide_spec.corners_put (Wide_spec.east_way l) (Wide_spec.west_way l))} = Wide_spec.rim_def m n
let (wide_spec_in_wing @ total) (l : Wide_spec.wing list) (c : Area_spec.corner) : {ok : unit | Wide_spec.in_wing l c === (match l with [] -> false | g :: later -> (Wide_spec.touches g.Wide_spec.wing_box (Area_spec.Box (c.Area_spec.x, c.Area_spec.x, c.Area_spec.y, c.Area_spec.y)) && Wide_spec.odd_hits g.Wide_spec.wing_edges c.Area_spec.x c.Area_spec.y 1Z) || Wide_spec.in_wing later c)} = Wide_spec.in_wing_def l c
let (wide_spec_in_hem @ total) (r : Area_spec.corner list) (l : Wide_spec.hem list) (c : Area_spec.corner) : {ok : unit | Wide_spec.in_hem r l c === (match l with [] -> false | h :: later -> (Wide_spec.touches h.Wide_spec.hem_box (Area_spec.Box (c.Area_spec.x, c.Area_spec.x, c.Area_spec.y, c.Area_spec.y)) && Wide_spec.in_piece (Wide_spec.piece_of r h.Wide_spec.near_end h.Wide_spec.far_end) c) || Wide_spec.in_hem r later c)} = Wide_spec.in_hem_def r l c
let (wide_spec_wings_near @ total) (b : Area_spec.box) (l : Wide_spec.wing list) : {ok : unit | Wide_spec.wings_near b l === (match l with [] -> [] | g :: later -> if Area_spec.apart b g.Wide_spec.wing_box then Wide_spec.wings_near b later else g.Wide_spec.wing_edges :: Wide_spec.wings_near b later)} = Wide_spec.wings_near_def b l
let (wide_spec_banded @ total) (u : t) (polygon : Area_spec.edge list) (sheets : Area_spec.edge list list) (b : Area_spec.box) : {ok : unit | Wide_spec.banded u polygon sheets b === (match b with
  | Area_spec.Nothing -> Area_spec.zero ()
  | Area_spec.Box (west, east, south, north) -> if south < north then Area_spec.in_cm2 u (Area_spec.sum 24Z (Wide_spec.bands u polygon sheets west east south north (south / u) (south / u * u))) else Area_spec.zero ())} = Wide_spec.banded_def u polygon sheets b
let (wide_spec_pieces_near @ total) (b : Area_spec.box) (r : Area_spec.corner list) (l : Wide_spec.hem list) : {ok : unit | Wide_spec.pieces_near b r l === (match l with [] -> [] | h :: later -> if Area_spec.apart b h.Wide_spec.hem_box then Wide_spec.pieces_near b r later else let g = Wide_spec.piece_of r h.Wide_spec.near_end h.Wide_spec.far_end in Wide_spec.edges_put g.Wide_spec.east_side g.Wide_spec.west_side :: Wide_spec.pieces_near b r later)} = Wide_spec.pieces_near_def b r l
let (wide_spec_sheets_put @ total) (l : Area_spec.edge list list) (rest : Area_spec.edge list list) : {ok : unit | Wide_spec.sheets_put l rest === (match l with [] -> rest | g :: later -> g :: Wide_spec.sheets_put later rest)} = Wide_spec.sheets_put_def l rest
let (wide_spec_edge_in @ total) (g : Wide_spec.widened) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.edge_in g p q === (Wide_spec.no (p.Area_spec.x = q.Area_spec.x && p.Area_spec.y = q.Area_spec.y) && (Wide_spec.through_wings g.Wide_spec.wings p q || Wide_spec.through_hem g.Wide_spec.round_it g.Wide_spec.hems p q))} = Wide_spec.edge_in_def g p q
let (wide_spec_part_hems @ total) (m : t) (rings : Area_spec.corner list list) (rest : Wide_spec.hem list) : {ok : unit | Wide_spec.part_hems m rings rest === (match rings with [] -> rest | r :: later -> (match r with [] -> Wide_spec.part_hems m later rest | a :: more -> Wide_spec.ring_hems m a a more (Wide_spec.part_hems m later rest)))} = Wide_spec.part_hems_def m rings rest
let (wide_spec_by_height @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.by_height l === (match l with [] -> [] | c :: later -> Wide_spec.put_corner c (Wide_spec.by_height later))} = Wide_spec.by_height_def l
let (wide_spec_arc_corners @ total) (m : t) (n : t) (j : t) : {ok : unit | Wide_spec.arc_corners m n j === (if j < n then
    let a = Wide_spec.arc_corner m n j in let b = Wide_spec.turned a in let c = Wide_spec.turned b in let d = Wide_spec.turned c in
    a :: b :: c :: d :: Wide_spec.arc_corners m n (j + 1Z)
  else [])} = Wide_spec.arc_corners_def m n j
let (wide_spec_corners_put @ total) (l : Area_spec.corner list) (rest : Area_spec.corner list) : {ok : unit | Wide_spec.corners_put l rest === (match l with [] -> rest | c :: later -> Wide_spec.put_corner c (Wide_spec.corners_put later rest))} = Wide_spec.corners_put_def l rest
let (wide_spec_east_way @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.east_way l === (match l with [] -> [] | c :: later -> Wide_spec.with_start c (Wide_spec.east_way later))} = Wide_spec.east_way_def l
let (wide_spec_west_way @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.west_way l === (Wide_spec.mirrored (Wide_spec.east_way (Wide_spec.mirrored l)))} = Wide_spec.west_way_def l
let (wide_spec_touches @ total) (a : Area_spec.box) (b : Area_spec.box) : {ok : unit | Wide_spec.touches a b === (match a with Area_spec.Nothing -> false | Area_spec.Box (w, e, s, n) -> (match b with Area_spec.Nothing -> false | Area_spec.Box (w2, e2, s2, n2) -> w2 <= e && w <= e2 && s2 <= n && s <= n2))} = Wide_spec.touches_def a b
let (wide_spec_odd_hits @ total) (l : Area_spec.edge list) (x : t) (y : t) (d : t) : {ok : unit | Wide_spec.odd_hits l x y d === (match l with [] -> false | e :: later -> if Wide_spec.hits e x y d then Wide_spec.no (Wide_spec.odd_hits later x y d) else Wide_spec.odd_hits later x y d)} = Wide_spec.odd_hits_def l x y d
let (wide_spec_in_piece @ total) (g : Wide_spec.piece) (c : Area_spec.corner) : {ok : unit | Wide_spec.in_piece g c === (Wide_spec.all_granted (Wide_spec.wishes g c c))} = Wide_spec.in_piece_def g c
let (wide_spec_piece_of @ total) (r : Area_spec.corner list) (a : Area_spec.corner) (b : Area_spec.corner) : {ok : unit | Wide_spec.piece_of r a b === (let l = Wide_spec.both_put (Wide_spec.moved a r) (Wide_spec.moved b r) in { Wide_spec.bottom = Wide_spec.first_height l; top = Wide_spec.last_height l; east_side = Wide_spec.way_edges (Wide_spec.east_way l); west_side = Wide_spec.way_edges (Wide_spec.west_way l) })} = Wide_spec.piece_of_def r a b
let (wide_spec_bands @ total) (u : t) (polygon : Area_spec.edge list) (sheets : Area_spec.edge list list) (west : t) (east : t) (south : t) (north : t) (j : t) (low : t) : {ok : unit | Wide_spec.bands u polygon sheets west east south north j low === (if 0Z < u && low < north then
    Area_spec.times (Area_spec.cell Area_spec.Steps j) (Wide_spec.band 60Z polygon sheets west east (Area_spec.most low south) (Area_spec.least (low + u) north)) :: Wide_spec.bands u polygon sheets west east south north (j + 1Z) (low + u)
  else [])} = Wide_spec.bands_def u polygon sheets west east south north j low
let (wide_spec_edges_put @ total) (l : Area_spec.edge list) (rest : Area_spec.edge list) : {ok : unit | Wide_spec.edges_put l rest === (match l with [] -> rest | e :: later -> e :: Wide_spec.edges_put later rest)} = Wide_spec.edges_put_def l rest
let (wide_spec_no @ total) (b : bool) : {ok : unit | Wide_spec.no b === (if b then false else true)} = Wide_spec.no_def b
let (wide_spec_through_wings @ total) (l : Wide_spec.wing list) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.through_wings l p q === (match l with [] -> false | g :: later -> Wide_spec.through_wing g p q || Wide_spec.through_wings later p q)} = Wide_spec.through_wings_def l p q
let (wide_spec_through_hem @ total) (r : Area_spec.corner list) (l : Wide_spec.hem list) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.through_hem r l p q === (match l with [] -> false | h :: later -> (Wide_spec.touches h.Wide_spec.hem_box (Wide_spec.box_of p q) && Wide_spec.through_piece (Wide_spec.piece_of r h.Wide_spec.near_end h.Wide_spec.far_end) p q) || Wide_spec.through_hem r later p q)} = Wide_spec.through_hem_def r l p q
let (wide_spec_ring_hems @ total) (m : t) (first : Area_spec.corner) (a : Area_spec.corner) (later : Area_spec.corner list) (rest : Wide_spec.hem list) : {ok : unit | Wide_spec.ring_hems m first a later rest === (match later with [] -> Wide_spec.hem_of m a first :: rest | b :: more -> Wide_spec.hem_of m a b :: Wide_spec.ring_hems m first b more rest)} = Wide_spec.ring_hems_def m first a later rest
let (wide_spec_put_corner @ total) (c : Area_spec.corner) (l : Area_spec.corner list) : {ok : unit | Wide_spec.put_corner c l === (match l with [] -> [ c ] | d :: later -> if c.Area_spec.y <= d.Area_spec.y then c :: l else d :: Wide_spec.put_corner c later)} = Wide_spec.put_corner_def c l
let (wide_spec_arc_corner @ total) (m : t) (n : t) (j : t) : {ok : unit | Wide_spec.arc_corner m n j === ({ Area_spec.x = Wide_spec.near_whole (m * (n * n - j * j)) (n * n + j * j); y = Wide_spec.near_whole (2Z * m * n * j) (n * n + j * j) })} = Wide_spec.arc_corner_def m n j
let (wide_spec_turned @ total) (c : Area_spec.corner) : {ok : unit | Wide_spec.turned c === ({ Area_spec.x = 0Z - c.Area_spec.y; y = c.Area_spec.x })} = Wide_spec.turned_def c
let (wide_spec_with_start @ total) (p : Area_spec.corner) (way : Area_spec.corner list) : {ok : unit | Wide_spec.with_start p way === (match way with
  | [] -> [ p ]
  | q :: later ->
    if p.Area_spec.y = q.Area_spec.y then (if p.Area_spec.x <= q.Area_spec.x then way else Wide_spec.with_start p later)
    else (match later with [] -> p :: way | s :: _ -> if Wide_spec.bulges p q s then p :: way else Wide_spec.with_start p later))} = Wide_spec.with_start_def p way
let (wide_spec_mirrored @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.mirrored l === (match l with [] -> [] | c :: later -> { Area_spec.x = 0Z - c.Area_spec.x; y = c.Area_spec.y } :: Wide_spec.mirrored later)} = Wide_spec.mirrored_def l
let (wide_spec_hits @ total) (e : Area_spec.edge) (x : t) (y : t) (d : t) : {ok : unit | Wide_spec.hits e x y d === (e.Area_spec.low * d <= y && y < e.Area_spec.high * d && x * e.Area_spec.rise < e.Area_spec.cut * d + y * e.Area_spec.lean)} = Wide_spec.hits_def e x y d
let (wide_spec_all_granted @ total) (l : Wide_spec.wish list) : {ok : unit | Wide_spec.all_granted l === (match l with [] -> true | w :: later -> 0Z <= w.Wide_spec.start && Wide_spec.all_granted later)} = Wide_spec.all_granted_def l
let (wide_spec_wishes @ total) (g : Wide_spec.piece) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.wishes g p q === ({ Wide_spec.start = p.Area_spec.y - g.Wide_spec.bottom; change = q.Area_spec.y - p.Area_spec.y } :: { Wide_spec.start = g.Wide_spec.top - p.Area_spec.y; change = p.Area_spec.y - q.Area_spec.y } :: Wide_spec.east_wishes g.Wide_spec.east_side p q (Wide_spec.west_wishes g.Wide_spec.west_side p q []))} = Wide_spec.wishes_def g p q
let (wide_spec_both_put @ total) (a : Area_spec.corner list) (b : Area_spec.corner list) : {ok : unit | Wide_spec.both_put a b === (match a with
  | [] -> b
  | c :: a_later ->
    (match b with
     | [] -> a
     | d :: b_later ->
       if c.Area_spec.y <= d.Area_spec.y then c :: Wide_spec.both_put a_later (d :: b_later) else d :: Wide_spec.both_put (c :: a_later) b_later))} = Wide_spec.both_put_def a b
let (wide_spec_moved @ total) (by : Area_spec.corner) (l : Area_spec.corner list) : {ok : unit | Wide_spec.moved by l === (match l with [] -> [] | c :: later -> { Area_spec.x = c.Area_spec.x + by.Area_spec.x; y = c.Area_spec.y + by.Area_spec.y } :: Wide_spec.moved by later)} = Wide_spec.moved_def by l
let (wide_spec_first_height @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.first_height l === (match l with [] -> 0Z | c :: _ -> c.Area_spec.y)} = Wide_spec.first_height_def l
let (wide_spec_last_height @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.last_height l === (match l with [] -> 0Z | c :: later -> (match later with [] -> c.Area_spec.y | _ :: _ -> Wide_spec.last_height later))} = Wide_spec.last_height_def l
let (wide_spec_way_edges @ total) (l : Area_spec.corner list) : {ok : unit | Wide_spec.way_edges l === (match l with [] -> [] | a :: later -> (match later with [] -> [] | b :: _ -> Area_spec.upward 0Z a b :: Wide_spec.way_edges later))} = Wide_spec.way_edges_def l
let (wide_spec_band @ total) (rounds : t) (polygon : Area_spec.edge list) (sheets : Area_spec.edge list list) (west : t) (east : t) (low : t) (high : t) : {ok : unit | Wide_spec.band rounds polygon sheets west east low high === (let polygon = Area_spec.within low high polygon in
  let sheets = Wide_spec.sheets_left sheets west east low high in
  match sheets with
  | [] -> Area_spec.zero ()
  | _ :: _ ->
    if Wide_spec.some_full sheets east low high then Area_spec.strip true polygon low high
    else
      let all = Wide_spec.edges_put polygon (Wide_spec.sheet_edges (0Z - 1Z) sheets) in
      if 0Z < rounds && low + 1Z < high && Wide_spec.more_than 24Z all && Wide_spec.halves_help low high all then
        let middle = (low + high) / 2Z in
        Area_spec.reduced (Area_spec.plus (Wide_spec.band (rounds - 1Z) polygon sheets west east low middle) (Wide_spec.band (rounds - 1Z) polygon sheets west east middle high))
      else Area_spec.strip false all low high)} = Wide_spec.band_def rounds polygon sheets west east low high
let (wide_spec_through_wing @ total) (g : Wide_spec.wing) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.through_wing g p q === (Wide_spec.touches g.Wide_spec.wing_box (Wide_spec.box_of p q)
  && (let l = Wide_spec.level_with g.Wide_spec.wing_edges (Area_spec.least p.Area_spec.y q.Area_spec.y) (Area_spec.most p.Area_spec.y q.Area_spec.y) in
      Wide_spec.middle_in l p q { Area_spec.above = 0Z; below = 1Z; of_part = 0Z } (Area_spec.sorted (Wide_spec.turns l p q [ { Area_spec.above = 1Z; below = 1Z; of_part = 0Z } ]))))} = Wide_spec.through_wing_def g p q
let (wide_spec_box_of @ total) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.box_of p q === (Area_spec.Box (Area_spec.least p.Area_spec.x q.Area_spec.x, Area_spec.most p.Area_spec.x q.Area_spec.x, Area_spec.least p.Area_spec.y q.Area_spec.y, Area_spec.most p.Area_spec.y q.Area_spec.y))} = Wide_spec.box_of_def p q
let (wide_spec_through_piece @ total) (g : Wide_spec.piece) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.through_piece g p q === (Wide_spec.some_left (Wide_spec.wishes g p q) { Area_spec.n = 0Z; d = 1Z } { Area_spec.n = 1Z; d = 1Z })} = Wide_spec.through_piece_def g p q
let (wide_spec_hem_of @ total) (m : t) (a : Area_spec.corner) (b : Area_spec.corner) : {ok : unit | Wide_spec.hem_of m a b === ({ Wide_spec.near_end = a; far_end = b; hem_box = Area_spec.Box (Area_spec.least a.Area_spec.x b.Area_spec.x - m, Area_spec.most a.Area_spec.x b.Area_spec.x + m, Area_spec.least a.Area_spec.y b.Area_spec.y - m, Area_spec.most a.Area_spec.y b.Area_spec.y + m) })} = Wide_spec.hem_of_def m a b
let (wide_spec_near_whole @ total) (a : t) (b : t) : {ok : unit | Wide_spec.near_whole a b === ((2Z * a + b) / (2Z * b))} = Wide_spec.near_whole_def a b
let (wide_spec_bulges @ total) (p : Area_spec.corner) (q : Area_spec.corner) (s : Area_spec.corner) : {ok : unit | Wide_spec.bulges p q s === ((q.Area_spec.y - p.Area_spec.y) * (s.Area_spec.x - p.Area_spec.x) < (q.Area_spec.x - p.Area_spec.x) * (s.Area_spec.y - p.Area_spec.y))} = Wide_spec.bulges_def p q s
let (wide_spec_east_wishes @ total) (l : Area_spec.edge list) (p : Area_spec.corner) (q : Area_spec.corner) (rest : Wide_spec.wish list) : {ok : unit | Wide_spec.east_wishes l p q rest === (match l with [] -> rest | e :: later -> Wide_spec.west_of e p q :: Wide_spec.east_wishes later p q rest)} = Wide_spec.east_wishes_def l p q rest
let (wide_spec_west_wishes @ total) (l : Area_spec.edge list) (p : Area_spec.corner) (q : Area_spec.corner) (rest : Wide_spec.wish list) : {ok : unit | Wide_spec.west_wishes l p q rest === (match l with [] -> rest | e :: later -> Wide_spec.east_of e p q :: Wide_spec.west_wishes later p q rest)} = Wide_spec.west_wishes_def l p q rest
let (wide_spec_sheets_left @ total) (l : Area_spec.edge list list) (west : t) (east : t) (low : t) (high : t) : {ok : unit | Wide_spec.sheets_left l west east low high === (match l with [] -> [] | g :: later -> Wide_spec.with_sheet (Wide_spec.cropped g west east low high) (Wide_spec.sheets_left later west east low high) low high)} = Wide_spec.sheets_left_def l west east low high
let (wide_spec_some_full @ total) (l : Area_spec.edge list list) (east : t) (low : t) (high : t) : {ok : unit | Wide_spec.some_full l east low high === (match l with
  | [] -> false
  | g :: later -> (match Wide_spec.strait_of g low high with [] -> false | last :: from -> (match from with [] -> Wide_spec.is_east last east low high | _ :: _ -> false)) || Wide_spec.some_full later east low high)} = Wide_spec.some_full_def l east low high
let (wide_spec_sheet_edges @ total) (number : t) (l : Area_spec.edge list list) : {ok : unit | Wide_spec.sheet_edges number l === (match l with [] -> [] | g :: later -> Wide_spec.numbered number g (Wide_spec.sheet_edges (number - 1Z) later))} = Wide_spec.sheet_edges_def number l
let (wide_spec_more_than @ total) (n : t) (l : Area_spec.edge list) : {ok : unit | Wide_spec.more_than n l === (match l with [] -> n < 0Z | _ :: later -> n <= 0Z || Wide_spec.more_than (n - 1Z) later)} = Wide_spec.more_than_def n l
let (wide_spec_halves_help @ total) (low : t) (high : t) (l : Area_spec.edge list) : {ok : unit | Wide_spec.halves_help low high l === (let middle = (low + high) / 2Z in 2Z * (Wide_spec.edges_of (Area_spec.within low middle l) + Wide_spec.edges_of (Area_spec.within middle high l)) <= 3Z * Wide_spec.edges_of l)} = Wide_spec.halves_help_def low high l
let (wide_spec_level_with @ total) (l : Area_spec.edge list) (low : t) (high : t) : {ok : unit | Wide_spec.level_with l low high === (match l with [] -> [] | e :: later -> if e.Area_spec.low <= high && low <= e.Area_spec.high then e :: Wide_spec.level_with later low high else Wide_spec.level_with later low high)} = Wide_spec.level_with_def l low high
let (wide_spec_middle_in @ total) (l : Area_spec.edge list) (p : Area_spec.corner) (q : Area_spec.corner) (a : Area_spec.place) (behind : Area_spec.place list) : {ok : unit | Wide_spec.middle_in l p q a behind === (match behind with
  | [] -> false
  | b :: later ->
    (a.Area_spec.above * b.Area_spec.below < b.Area_spec.above * a.Area_spec.below
     && (let m = a.Area_spec.above * b.Area_spec.below + b.Area_spec.above * a.Area_spec.below in let d = 2Z * a.Area_spec.below * b.Area_spec.below in Wide_spec.odd_hits l (p.Area_spec.x * d + m * (q.Area_spec.x - p.Area_spec.x)) (p.Area_spec.y * d + m * (q.Area_spec.y - p.Area_spec.y)) d))
    || Wide_spec.middle_in l p q b later)} = Wide_spec.middle_in_def l p q a behind
let (wide_spec_turns @ total) (l : Area_spec.edge list) (p : Area_spec.corner) (q : Area_spec.corner) (rest : Area_spec.place list) : {ok : unit | Wide_spec.turns l p q rest === (match l with
  | [] -> rest
  | e :: later -> Wide_spec.turn_of { Wide_spec.start = p.Area_spec.y - e.Area_spec.low; change = q.Area_spec.y - p.Area_spec.y } (Wide_spec.turn_of { Wide_spec.start = p.Area_spec.y - e.Area_spec.high; change = q.Area_spec.y - p.Area_spec.y } (Wide_spec.turn_of (Wide_spec.west_of e p q) (Wide_spec.turns later p q rest))))} = Wide_spec.turns_def l p q rest
let (wide_spec_some_left @ total) (l : Wide_spec.wish list) (low : Area_spec.fraction) (high : Area_spec.fraction) : {ok : unit | Wide_spec.some_left l low high === (match l with
  | [] -> low.Area_spec.n * high.Area_spec.d < high.Area_spec.n * low.Area_spec.d
  | w :: later ->
    if w.Wide_spec.change = 0Z then 0Z <= w.Wide_spec.start && Wide_spec.some_left later low high
    else if 0Z < w.Wide_spec.change then (if low.Area_spec.n * w.Wide_spec.change < (0Z - w.Wide_spec.start) * low.Area_spec.d then Wide_spec.some_left later { Area_spec.n = 0Z - w.Wide_spec.start; d = w.Wide_spec.change } high else Wide_spec.some_left later low high)
    else if w.Wide_spec.start * high.Area_spec.d < high.Area_spec.n * (0Z - w.Wide_spec.change) then Wide_spec.some_left later low { Area_spec.n = w.Wide_spec.start; d = 0Z - w.Wide_spec.change } else Wide_spec.some_left later low high)} = Wide_spec.some_left_def l low high
let (wide_spec_west_of @ total) (e : Area_spec.edge) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.west_of e p q === ({ Wide_spec.start = e.Area_spec.cut + p.Area_spec.y * e.Area_spec.lean - p.Area_spec.x * e.Area_spec.rise; change = (q.Area_spec.y - p.Area_spec.y) * e.Area_spec.lean - (q.Area_spec.x - p.Area_spec.x) * e.Area_spec.rise })} = Wide_spec.west_of_def e p q
let (wide_spec_east_of @ total) (e : Area_spec.edge) (p : Area_spec.corner) (q : Area_spec.corner) : {ok : unit | Wide_spec.east_of e p q === (let w = Wide_spec.west_of e p q in { Wide_spec.start = 0Z - w.Wide_spec.start; change = 0Z - w.Wide_spec.change })} = Wide_spec.east_of_def e p q
let (wide_spec_with_sheet @ total) (l : Area_spec.edge list) (others : Area_spec.edge list list) (low : t) (high : t) : {ok : unit | Wide_spec.with_sheet l others low high === (match l with
  | [] -> others
  | _ :: _ -> let g = Wide_spec.strait_of l low high in if Wide_spec.some_holds others g low high then others else l :: Wide_spec.not_held others g low high)} = Wide_spec.with_sheet_def l others low high
let (wide_spec_cropped @ total) (l : Area_spec.edge list) (west : t) (east : t) (low : t) (high : t) : {ok : unit | Wide_spec.cropped l west east low high === (let l = Area_spec.within low high l in Wide_spec.between l west east low high (Wide_spec.uprights (Wide_spec.ends_east l west east low high) east high))} = Wide_spec.cropped_def l west east low high
let (wide_spec_strait_of @ total) (l : Area_spec.edge list) (low : t) (high : t) : {ok : unit | Wide_spec.strait_of l low high === (match l with
  | [] -> []
  | a :: later ->
    if Wide_spec.no (Wide_spec.spans a low high) then []
    else
      (match later with
       | [] -> l
       | b :: more ->
         (match more with
          | [] ->
            if Wide_spec.no (Wide_spec.spans b low high) then []
            else if Wide_spec.not_east_of a b low && Wide_spec.not_east_of a b high then b :: a :: []
            else if Wide_spec.not_east_of b a low && Wide_spec.not_east_of b a high then l else []
          | _ :: _ -> [])))} = Wide_spec.strait_of_def l low high
let (wide_spec_is_east @ total) (e : Area_spec.edge) (x : t) (low : t) (high : t) : {ok : unit | Wide_spec.is_east e x low high === (x * e.Area_spec.rise <= Wide_spec.line_at e (Area_spec.most low e.Area_spec.low) && x * e.Area_spec.rise <= Wide_spec.line_at e (Area_spec.least high e.Area_spec.high))} = Wide_spec.is_east_def e x low high
let (wide_spec_numbered @ total) (number : t) (l : Area_spec.edge list) (rest : Area_spec.edge list) : {ok : unit | Wide_spec.numbered number l rest === (match l with [] -> rest | e :: later -> { Area_spec.part = number; low = e.Area_spec.low; high = e.Area_spec.high; cut = e.Area_spec.cut; lean = e.Area_spec.lean; rise = e.Area_spec.rise } :: Wide_spec.numbered number later rest)} = Wide_spec.numbered_def number l rest
let (wide_spec_edges_of @ total) (l : Area_spec.edge list) : {ok : unit | Wide_spec.edges_of l === (match l with [] -> 0Z | _ :: later -> 1Z + Wide_spec.edges_of later)} = Wide_spec.edges_of_def l
let (wide_spec_turn_of @ total) (w : Wide_spec.wish) (rest : Area_spec.place list) : {ok : unit | Wide_spec.turn_of w rest === (if w.Wide_spec.change = 0Z then rest
  else
    let above = if 0Z < w.Wide_spec.change then 0Z - w.Wide_spec.start else w.Wide_spec.start in let below = if 0Z < w.Wide_spec.change then w.Wide_spec.change else 0Z - w.Wide_spec.change in
    if 0Z < above && above < below then { Area_spec.above; below; of_part = 0Z } :: rest else rest)} = Wide_spec.turn_of_def w rest
let (wide_spec_some_holds @ total) (l : Area_spec.edge list list) (g : Area_spec.edge list) (low : t) (high : t) : {ok : unit | Wide_spec.some_holds l g low high === (match l with [] -> false | h :: later -> Wide_spec.is_held g (Wide_spec.strait_of h low high) low high || Wide_spec.some_holds later g low high)} = Wide_spec.some_holds_def l g low high
let (wide_spec_not_held @ total) (l : Area_spec.edge list list) (g : Area_spec.edge list) (low : t) (high : t) : {ok : unit | Wide_spec.not_held l g low high === (match l with [] -> [] | h :: later -> if Wide_spec.is_held (Wide_spec.strait_of h low high) g low high then Wide_spec.not_held later g low high else h :: Wide_spec.not_held later g low high)} = Wide_spec.not_held_def l g low high
let (wide_spec_between @ total) (l : Area_spec.edge list) (west : t) (east : t) (low : t) (high : t) (rest : Area_spec.edge list) : {ok : unit | Wide_spec.between l west east low high rest === (match l with [] -> rest | e :: later -> if Wide_spec.is_west e west low high || Wide_spec.is_east e east low high then Wide_spec.between later west east low high rest else e :: Wide_spec.between later west east low high rest)} = Wide_spec.between_def l west east low high rest
let (wide_spec_uprights @ total) (l : t list) (x : t) (high : t) : {ok : unit | Wide_spec.uprights l x high === (match l with [] -> [] | y :: later -> if y < high then { Area_spec.part = 0Z; low = y; high; cut = x * (high - y); lean = 0Z; rise = high - y } :: Wide_spec.uprights later x high else Wide_spec.uprights later x high)} = Wide_spec.uprights_def l x high
let (wide_spec_ends_east @ total) (l : Area_spec.edge list) (west : t) (east : t) (low : t) (high : t) : {ok : unit | Wide_spec.ends_east l west east low high === (match l with
  | [] -> []
  | e :: later ->
    let rest = Wide_spec.ends_east later west east low high in
    if Wide_spec.no (Wide_spec.is_west e west low high) && Wide_spec.is_east e east low high then Area_spec.toggled (Area_spec.most low e.Area_spec.low) (Area_spec.toggled (Area_spec.least high e.Area_spec.high) rest) else rest)} = Wide_spec.ends_east_def l west east low high
let (wide_spec_spans @ total) (e : Area_spec.edge) (low : t) (high : t) : {ok : unit | Wide_spec.spans e low high === (e.Area_spec.low <= low && high <= e.Area_spec.high)} = Wide_spec.spans_def e low high
let (wide_spec_not_east_of @ total) (e : Area_spec.edge) (f : Area_spec.edge) (y : t) : {ok : unit | Wide_spec.not_east_of e f y === (Wide_spec.line_at e y * f.Area_spec.rise <= Wide_spec.line_at f y * e.Area_spec.rise)} = Wide_spec.not_east_of_def e f y
let (wide_spec_line_at @ total) (e : Area_spec.edge) (y : t) : {ok : unit | Wide_spec.line_at e y === (e.Area_spec.cut + y * e.Area_spec.lean)} = Wide_spec.line_at_def e y
let (wide_spec_is_held @ total) (g : Area_spec.edge list) (h : Area_spec.edge list) (low : t) (high : t) : {ok : unit | Wide_spec.is_held g h low high === (match g with
  | [] -> false
  | last :: from ->
    (match h with
     | [] -> false
     | last2 :: from2 ->
       Wide_spec.not_east_of last last2 low && Wide_spec.not_east_of last last2 high
       && (match from2 with [] -> true | e2 :: _ -> (match from with [] -> false | e :: _ -> Wide_spec.not_east_of e2 e low && Wide_spec.not_east_of e2 e high))))} = Wide_spec.is_held_def g h low high
let (wide_spec_is_west @ total) (e : Area_spec.edge) (x : t) (low : t) (high : t) : {ok : unit | Wide_spec.is_west e x low high === (Wide_spec.line_at e (Area_spec.most low e.Area_spec.low) <= x * e.Area_spec.rise && Wide_spec.line_at e (Area_spec.least high e.Area_spec.high) <= x * e.Area_spec.rise)} = Wide_spec.is_west_def e x low high
let (asked_form_asked @ total) (q : Asked_form.question) : {ok : unit | Asked_form.asked q === (match q with
  | Asked_form.Towns s -> Word_spec.Word (Some 2Z) :: Word_spec.Word (Some s.Towns_spec.axis) :: Word_spec.Word (Some (Land_spec.many s.Towns_spec.region)) :: Asked_form.put_outlines s.Towns_spec.region (Word_spec.Word (Some (Land_spec.many s.Towns_spec.places)) :: In_chains__Asked_form.put_places s.Towns_spec.places [])
  | Asked_form.Round b -> Word_spec.Word (Some 3Z) :: Word_spec.Word (Some b.Round_spec.area) :: Land_spec.put_outline b.Round_spec.rim [ Word_spec.Word b.Round_spec.stored ]
   
  | Asked_form.Named n ->
    Word_spec.Word (Some 4Z) :: Word_spec.Word (Some n.Named_spec.margin) :: Word_spec.Word (Some n.Named_spec.round) :: Word_spec.Word (Some n.Named_spec.order) :: Word_spec.Word (Some n.Named_spec.least) :: Word_spec.Word (Some n.Named_spec.top) :: Word_spec.Word (Some n.Named_spec.unit_)
    :: Land_spec.put_outline n.Named_spec.region (Word_spec.Word (Some (Land_spec.many n.Named_spec.polygons)) :: Asked_form.put_outlines n.Named_spec.polygons (Land_spec.put_outline n.Named_spec.ridges (Word_spec.Word (Some (Land_spec.many n.Named_spec.places)) :: In_chains__Asked_form.put_places n.Named_spec.places []))))} = Asked_form.asked_def q
let (asked_form_put_outlines @ total) (n : Land_spec.outline list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_outlines n l === (match n with [] -> l | o :: r -> Land_spec.put_outline o (Asked_form.put_outlines r l))} = Asked_form.put_outlines_def n l
let (plain_out @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (plain_size @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (plain_alone @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (plain_is_nearest @ total) (p : t) (q : t) (r : t) : {ok : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (plain_outside @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain.outside low v high === (v < low || high < v)} = Plain.outside_def low v high
let (plain_flag @ total) (b : bool) : {ok : unit | Plain.flag b === (if b then 1Z else 0Z)} = Plain.flag_def b
let (plain_gives @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (land_plain_things_of @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.things_of o === (match o with [] -> 0Z | p :: s -> Land_plain.things_of s + Land_plain.things_of_part p)} = Land_plain.things_of_def o
let (land_plain_some_far @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.some_far o === (match o with [] -> false | p :: s -> Land_plain.some_far s || Land_plain.part_far p)} = Land_plain.some_far_def o
let (land_plain_things_of_part @ total) (p : Land_spec.part) : {ok : unit | Land_plain.things_of_part p === (match p with [] -> 1Z | r :: s -> Land_plain.things_of_part s + 1Z + Land_plain.corners_of r)} = Land_plain.things_of_part_def p
let (land_plain_part_far @ total) (p : Land_spec.part) : {ok : unit | Land_plain.part_far p === (match p with [] -> false | r :: s -> Land_plain.part_far s || Land_plain.ring_far r)} = Land_plain.part_far_def p
let (land_plain_ring_far @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.ring_far r === (match r with [] -> false | c :: s -> Land_plain.ring_far s || Land_plain.is_far c)} = Land_plain.ring_far_def r
let (land_plain_is_far @ total) (c : Area_spec.corner) : {ok : unit | Land_plain.is_far c === (let x = c.Area_spec.x in let y = c.Area_spec.y in 180_000_000_000_000_000Z < x || x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < y || y < -60_000_000_000_000_000Z)} = Land_plain.is_far_def c
let (land_plain_corners_of @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.corners_of r === (match r with [] -> 0Z | _ :: s -> Land_plain.corners_of s + 1Z)} = Land_plain.corners_of_def r
let (villages_plain_ring_total @ total) (axis : t) (r : In_places__Form_spec.corner list) : {ok : unit | Villages_plain.ring_total axis r === (let e = In_places__Shapes_plain.ends r in let a = Villages_plain.side_total 0Z r e in if a = 0Z then 0Z else if 0Z < a then Villages_plain.side_total axis r e else 0Z - Villages_plain.side_total axis r e)} = Villages_plain.ring_total_def axis r
let (villages_plain_near_to @ total) (o : In_places__Form_spec.outline) (axis : t) (v : t option) : {ok : unit | Villages_plain.near_to o axis v === (match v with None -> false | Some v -> Plain.is_nearest (1_000_000_000Z * Villages_plain.land_total axis o) (3Z * Villages_plain.land_total 0Z o * 1_000_000_000_000_000Z) v)} = Villages_plain.near_to_def o axis v
let (villages_plain_land_total @ total) (axis : t) (o : In_places__Form_spec.outline) : {ok : unit | Villages_plain.land_total axis o === (match o with [] -> 0Z | p :: s -> Villages_plain.land_total axis s + (match p with [] -> 0Z | r :: holes -> Villages_plain.ring_total axis r - Villages_plain.rings_total axis holes))} = Villages_plain.land_total_def axis o
let (villages_plain_no_value @ total) (v : t option) : {ok : unit | Villages_plain.no_value v === (match v with None -> true | Some _ -> false)} = Villages_plain.no_value_def v
let (villages_plain_side_total @ total) (axis : t) (from : In_places__Form_spec.corner list) (upto : In_places__Form_spec.corner list) : {ok : unit | Villages_plain.side_total axis from upto === (match from with [] -> 0Z | p :: from -> (match upto with [] -> 0Z | q :: upto -> Villages_plain.side_total axis from upto + Villages_plain.arm axis p q * Villages_plain.cross p q))} = Villages_plain.side_total_def axis from upto
let (villages_plain_rings_total @ total) (axis : t) (l : In_places__Form_spec.corner list list) : {ok : unit | Villages_plain.rings_total axis l === (match l with [] -> 0Z | r :: s -> Villages_plain.rings_total axis s + Villages_plain.ring_total axis r)} = Villages_plain.rings_total_def axis l
let (villages_plain_arm @ total) (axis : t) (p : In_places__Form_spec.corner) (q : In_places__Form_spec.corner) : {ok : unit | Villages_plain.arm axis p q === (if axis = 1Z then of_int p.In_places__Form_spec.x + of_int q.In_places__Form_spec.x else if axis = 2Z then of_int p.In_places__Form_spec.y + of_int q.In_places__Form_spec.y else 1Z)} = Villages_plain.arm_def axis p q
let (villages_plain_cross @ total) (p : In_places__Form_spec.corner) (q : In_places__Form_spec.corner) : {ok : unit | Villages_plain.cross p q === (of_int p.In_places__Form_spec.x * of_int q.In_places__Form_spec.y - of_int q.In_places__Form_spec.x * of_int p.In_places__Form_spec.y)} = Villages_plain.cross_def p q
let (areas_plain_ground @ total) (o : Land_spec.outline) : {ok : unit | Areas_plain.ground o === (Areas_plain.sound (Area_spec.area Area_spec.Steps (Areas_plain.hundredth ()) o))} = Areas_plain.ground_def o
let (areas_plain_sound @ total) (f : Area_spec.fraction) : {ok : unit | Areas_plain.sound f === (if f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z then { Area_spec.n = 0Z; d = 1Z } else f)} = Areas_plain.sound_def f
let (areas_plain_hundredth @ total) (u : unit) : {ok : unit | Areas_plain.hundredth () === (10_000_000_000_000Z)} = Areas_plain.hundredth_def ()
let (body_plain_has_scales @ total) (o : In_places__Form_spec.outline) : {ok : unit | Body_plain.has_scales o === (0Z < Villages_plain.land_total 0Z o && not (Plain.outside (-180_000_000_000Z) (Body_plain.middle o 1Z) 180_000_000_000Z) && not (Plain.outside (-60_000_000_000Z) (Body_plain.middle o 2Z) 60_000_000_000Z)
  && not (let l = Body_plain.all_corners o in Body_plain.some_beyond l l))} = Body_plain.has_scales_def o
let (body_plain_middle @ total) (o : In_places__Form_spec.outline) (axis : t) : {ok : unit | Body_plain.middle o axis === (Real_spec.nearest (1_000_000_000Z * Villages_plain.land_total axis o) (3Z * Villages_plain.land_total 0Z o * 1_000_000_000_000_000Z))} = Body_plain.middle_def o axis
let (body_plain_are_scales @ total) (y : t) (kx : t option) (ky : t option) : {ok : unit | Body_plain.are_scales y kx ky === (let r = Body_plain.whole_root (Real_spec.shrink y * Real_spec.one ()) in
  match kx, ky with Some kx, Some ky -> Plain.is_nearest (Real_spec.east_above y) (Real_spec.east_below r) kx && Plain.is_nearest (Real_spec.north_above ()) (Real_spec.north_below y r) ky | _ -> false)} = Body_plain.are_scales_def y kx ky
let (body_plain_all_corners @ total) (o : In_places__Form_spec.outline) : {ok : unit | Body_plain.all_corners o === (match o with [] -> [] | p :: s -> Body_plain.corners_in_part p (Body_plain.all_corners s))} = Body_plain.all_corners_def o
let (body_plain_some_beyond @ total) (k : In_places__Form_spec.corner list) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.some_beyond k l === (match k with [] -> false | c :: s -> Body_plain.some_beyond s l || Body_plain.one_beyond c l)} = Body_plain.some_beyond_def k l
let (body_plain_corners_in_part @ total) (p : In_places__Form_spec.corner list list) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.corners_in_part p l === (match p with [] -> l | r :: s -> Body_plain.corners_in r (Body_plain.corners_in_part s l))} = Body_plain.corners_in_part_def p l
let (body_plain_one_beyond @ total) (c : In_places__Form_spec.corner) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.one_beyond c l === (match l with [] -> false | d :: s -> Body_plain.one_beyond c s || Body_plain.is_beyond c d)} = Body_plain.one_beyond_def c l
let (body_plain_corners_in @ total) (r : In_places__Form_spec.corner list) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.corners_in r l === (match r with [] -> l | c :: s -> c :: Body_plain.corners_in s l)} = Body_plain.corners_in_def r l
let (body_plain_is_beyond @ total) (c : In_places__Form_spec.corner) (d : In_places__Form_spec.corner) : {ok : unit | Body_plain.is_beyond c d === (of_int c.In_places__Form_spec.x + 2_000_000_000_000_000Z < of_int d.In_places__Form_spec.x || of_int c.In_places__Form_spec.y + 2_000_000_000_000_000Z < of_int d.In_places__Form_spec.y)} = Body_plain.is_beyond_def c d
let (pi_spec_pi_high @ total) (u : unit) : {ok : unit | Pi_spec.pi_high () === (31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_281Z)} = Pi_spec.pi_high_def ()
let (pi_spec_pi_unit @ total) (u : unit) : {ok : unit | Pi_spec.pi_unit () === (10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Pi_spec.pi_unit_def ()
let (pi_spec_pi_low @ total) (u : unit) : {ok : unit | Pi_spec.pi_low () === (31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z)} = Pi_spec.pi_low_def ()
let (pi_spec_is_round @ total) (p : t) (a : t) (k : t) : {ok : unit | Pi_spec.is_round p a k === (0Z <= k && (k = 0Z || (2Z * k - 1Z) * (2Z * k - 1Z) * a * 1_000_000Z * Pi_spec.pi_high () <= 100Z * p * p * Pi_spec.pi_unit ()) && 100Z * p * p * Pi_spec.pi_unit () < (2Z * k + 1Z) * (2Z * k + 1Z) * a * 1_000_000Z * Pi_spec.pi_low ())} = Pi_spec.is_round_def p a k
END
cat > $out/older.ml <<'END'
(* In the files of these words nothing is opened that has comparisons, so those here are of whole numbers of the machine. *)
let (places_shapes_plain_ends @ total) (r : In_places__Form_spec.corner list) : {ok : unit | In_places__Shapes_plain.ends r === (match r with [] -> [] | a :: later -> In_places__Shapes_plain.turned later a)} = In_places__Shapes_plain.ends_def r
let (places_shapes_plain_turned @ total) (l : In_places__Form_spec.corner list) (first : In_places__Form_spec.corner) : {ok : unit | In_places__Shapes_plain.turned l first === (match l with [] -> [ first ] | q :: later -> q :: In_places__Shapes_plain.turned later first)} = In_places__Shapes_plain.turned_def l first
END
cat > $out/letters.ml <<'END'
let (answers_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.answers l === (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (lines_from_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.lines_from b i === (if 0 <= i && i < Iarray.length b then begin
      let e : int = Text_spec.line_end b i in
      Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then Text_spec.lines_from b (e + 1) else [])
      end else [])} = Text_spec.lines_from_def b i
let (output_is @ total) (b : Text_spec.characters) : {ok : unit | Text_spec.output b === (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (answer_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.answer_line t === (Text_spec.line_text (Question_spec.reply (Text_spec.words_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (line_end_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.line_end b i === (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_spec.chars b i stop === (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (line_text_is @ total) (l : Bigint.t option list) : {ok : unit | Text_spec.line_text l === (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.value_text v [ 10 ] | _ -> Text_spec.value_text v (32 :: Text_spec.line_text later)))} = Text_spec.line_text_def l
let (words_of_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.words_of l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_spec.words_of later | _ -> Text_spec.word_in w :: Text_spec.words_of later))} = Text_spec.words_of_def l
let (cut_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (at_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (value_text_is @ total) (v : Bigint.t option) (rest : Text_spec.text) : {ok : unit | Text_spec.value_text v rest === (match v with None -> 77 :: rest | Some v -> Text_spec.written v rest)} = Text_spec.value_text_def v rest
let (word_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.word_in w === (match w with [ 77 ] -> Word_spec.Word None | _ -> (match Text_spec.number_in w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd))} = Text_spec.word_in_def w
let (blank_is @ total) (c : int) : {ok : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (written_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (number_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.number_in w === (match w with
      | [] -> None
      | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_in_def w
let (digits_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.digits v rest === (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} = Text_spec.digits_def v rest
let (digits_from_is @ total) (v : Bigint.t) (w : Text_spec.text) : {ok : unit | Text_spec.digits_from v w === (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else None)} = Text_spec.digits_from_def v w
let (last_digit_is @ total) (v : Bigint.t) : {ok : unit | Text_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (is_digit_is @ total) (c : int) : {ok : unit | Text_spec.is_digit c === (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_is @ total) (c : int) : {ok : unit | Text_spec.digit c === (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {ok : unit | Text_laws.cut_into b l === ((Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
let (is_cut_is @ total) (t : Text_spec.text) (l : Text_spec.text list) : {ok : unit | Text_laws.is_cut t l === (match l with
      | [] -> false
      | w :: more ->
      Text_laws.solid w
      && (match Text_laws.after t w with
      | None -> false
      | Some [] -> (match more with [] -> true | _ -> false)
      | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (no_feeds_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (glued_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (stop_of_is @ total) (b : Text_spec.characters) : {ok : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (solid_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_is @ total) (t : Text_spec.text) (w : Text_spec.text) : {ok : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (sort_of_is @ total) (c : int) : {ok : unit | Text_laws.sort_of c === (match c with
      | 32 | 9 | 13 -> Text_laws.Between | 10 -> Feed | 45 -> Text_laws.Minus
      | 48 -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z
      | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (no_feed_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {ok : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (said_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.said l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.said later | _ -> Text_laws.meaning w :: Text_laws.said later))} = Text_laws.said_def l
let (bare_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (neat_is @ total) (place : int) (t : Text_spec.text) : {ok : unit | Text_laws.neat place t === (match t with
      | [ 10 ] -> 2 <= place
      | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest
      | 45 :: rest -> place = 0 && Text_laws.neat 1 rest
      | 77 :: rest -> place = 0 && Text_laws.neat 4 rest
      | 48 :: rest -> place <> 1 && place <> 3 && place <> 4 && Text_laws.neat (if place = 0 then 3 else 2) rest
      | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && place <> 4 && Text_laws.neat 2 rest
      | _ -> false)} = Text_laws.neat_def place t
let (meaning_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.meaning w === (if Text_laws.is_letter w then Word_spec.Word None else match Text_laws.stands_for w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd)} = Text_laws.meaning_def w
let (is_letter_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.is_letter w === (match w with c :: later -> c = 77 && (match later with [] -> true | _ -> false) | [] -> false)} = Text_laws.is_letter_def w
let (stands_for_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.stands_for w === (match w with
      | [] -> None
      | [ _ ] -> Text_laws.value w
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (value_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.value w === (match w with
      | [] -> Some 0Z
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (places_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (spoken_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.spoken l === (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.value_text v [] | _ -> Text_spec.value_text v (32 :: Text_laws.spoken later)))} = Text_laws.spoken_def l
let (whole_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.whole l === (match l with [] -> [] | v :: later -> Word_spec.Word v :: Text_laws.whole later)} = Text_laws.whole_def l
let (is_line_of_is @ total) (l : Bigint.t option list) (out : Text_spec.text) : {ok : unit | Text_laws.is_line_of l out === ((Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {ok : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Text_laws.said (Text_spec.cut (Text_laws.bare out)) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there a && Rule_plain.right l (Whole_laws.kept a)))} = Whole_laws.line_right_def t out
let (all_there_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Word_spec.Word _ -> Whole_laws.all_there later | Word_spec.Odd -> false))} = Whole_laws.all_there_def l
let (kept_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Word_spec.Word v -> v :: Whole_laws.kept later | Word_spec.Odd -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
END
cat > $out/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
(* A square with its corner at (0, 0), which has six things. *)
let (square @ total) (u : unit) : {o : Land_spec.outline | Land_plain.things_of o = 6Z && not (Land_plain.some_far o)} =
  let a = { Area_spec.x = 0Z; y = 0Z } in let b = { Area_spec.x = 1Z; y = 0Z } in let d = { Area_spec.x = 1Z; y = 1Z } in let e = { Area_spec.x = 0Z; y = 1Z } in
  let l3 = [ e ] in let l2 = d :: l3 in let l1 = b :: l2 in let r = a :: l1 in let p = [ r ] in let o = [ p ] in
  ghost_ (Land_plain.things_of_def o; Land_plain.things_of_def []; Land_plain.things_of_part_def p; Land_plain.things_of_part_def []; Land_plain.corners_of_def r; Land_plain.corners_of_def l1; Land_plain.corners_of_def l2; Land_plain.corners_of_def l3; Land_plain.corners_of_def [];
    Land_plain.some_far_def o; Land_plain.some_far_def []; Land_plain.part_far_def p; Land_plain.part_far_def []; Land_plain.ring_far_def r; Land_plain.ring_far_def l1; Land_plain.ring_far_def l2; Land_plain.ring_far_def l3; Land_plain.ring_far_def []; Land_plain.is_far_def a; Land_plain.is_far_def b; Land_plain.is_far_def d; Land_plain.is_far_def e); o
(* The unit square has a centre, scales, and no two corners that are far from each other. *)
let (centred @ total) (u : unit) : {o : Land_spec.outline | Land_plain.things_of o = 6Z && not (Land_plain.some_far o) && Body_plain.has_scales (Handed.land_of o)} =
  let a = { Area_spec.x = 0Z; y = 0Z } in let b = { Area_spec.x = 1Z; y = 0Z } in let d = { Area_spec.x = 1Z; y = 1Z } in let e = { Area_spec.x = 0Z; y = 1Z } in
  let l3 = [ e ] in let l2 = d :: l3 in let l1 = b :: l2 in let r = a :: l1 in let p = [ r ] in let o = [ p ] in
  ghost_ (Land_plain.things_of_def o; Land_plain.things_of_def []; Land_plain.things_of_part_def p; Land_plain.things_of_part_def []; Land_plain.corners_of_def r; Land_plain.corners_of_def l1; Land_plain.corners_of_def l2; Land_plain.corners_of_def l3; Land_plain.corners_of_def [];
    Land_plain.some_far_def o; Land_plain.some_far_def []; Land_plain.part_far_def p; Land_plain.part_far_def []; Land_plain.ring_far_def r; Land_plain.ring_far_def l1; Land_plain.ring_far_def l2; Land_plain.ring_far_def l3; Land_plain.ring_far_def [];
    Land_plain.is_far_def a; Land_plain.is_far_def b; Land_plain.is_far_def d; Land_plain.is_far_def e;
    let a' = { In_places__Form_spec.x = 0; y = 0 } in let b' = { In_places__Form_spec.x = 1; y = 0 } in let d' = { In_places__Form_spec.x = 1; y = 1 } in let e' = { In_places__Form_spec.x = 0; y = 1 } in
    let k3 = [ e' ] in let k2 = d' :: k3 in let k1 = b' :: k2 in let r' = a' :: k1 in let p' = [ r' ] in let o' = [ p' ] in
    Handed.small_def 0Z; Handed.small_def 1Z; Handed.corner_of_def a; Handed.corner_of_def b; Handed.corner_of_def d; Handed.corner_of_def e; Handed.ring_of_def r; Handed.ring_of_def l1; Handed.ring_of_def l2; Handed.ring_of_def l3; Handed.ring_of_def []; Handed.part_of_def p; Handed.part_of_def []; Handed.land_of_def o; Handed.land_of_def [];
    let _ : {u : unit | Handed.land_of o === o'} = () in
    let nothing : In_places__Form_spec.corner list = [] in In_places__Shapes_plain.ends_def r'; let t0 = In_places__Shapes_plain.turned k1 a' in In_places__Shapes_plain.turned_def k1 a'; In_places__Shapes_plain.turned_def k2 a'; In_places__Shapes_plain.turned_def k3 a'; In_places__Shapes_plain.turned_def nothing a';
    let t1 = In_places__Shapes_plain.turned k2 a' in let t2 = In_places__Shapes_plain.turned k3 a' in let t3 = In_places__Shapes_plain.turned nothing a' in
    let sums (axis : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 2Z}) : {u : unit | Villages_plain.land_total axis o' = (if axis = 0Z then 2Z else 3Z)} =
      Villages_plain.land_total_def axis o'; Villages_plain.land_total_def axis []; Villages_plain.ring_total_def axis r'; Villages_plain.rings_total_def axis [];
      let along (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 2Z}) : {u : unit | Villages_plain.side_total k r' t0 = (if k = 0Z then 2Z else 3Z)} =
        Villages_plain.side_total_def k r' t0; Villages_plain.side_total_def k k1 t1; Villages_plain.side_total_def k k2 t2; Villages_plain.side_total_def k k3 t3; Villages_plain.side_total_def k nothing nothing;
        Villages_plain.cross_def a' b'; Villages_plain.cross_def b' d'; Villages_plain.cross_def d' e'; Villages_plain.cross_def e' a'; Villages_plain.arm_def k a' b'; Villages_plain.arm_def k b' d'; Villages_plain.arm_def k d' e'; Villages_plain.arm_def k e' a' in
      along 0Z; along axis in
    sums 0Z; sums 1Z; sums 2Z; Body_plain.has_scales_def o'; Body_plain.middle_def o' 1Z; Body_plain.middle_def o' 2Z; Real_spec.nearest_def (Bigint.mul 1_000_000_000Z 3Z) (Bigint.mul (Bigint.mul 3Z 2Z) 1_000_000_000_000_000Z);
    Plain.outside_def (-180_000_000_000Z) 0Z 180_000_000_000Z; Plain.outside_def (-60_000_000_000Z) 0Z 60_000_000_000Z;
    Body_plain.all_corners_def o'; Body_plain.all_corners_def []; Body_plain.corners_in_part_def p' []; Body_plain.corners_in_part_def [] []; Body_plain.corners_in_def r' []; Body_plain.corners_in_def k1 []; Body_plain.corners_in_def k2 []; Body_plain.corners_in_def k3 []; Body_plain.corners_in_def nothing [];
    let w = { Body_laws.w = 0Z; e = 1Z; s = 0Z; n = 1Z } in Body_laws.all_within_def 0Z 1Z 0Z 1Z r'; Body_laws.all_within_def 0Z 1Z 0Z 1Z k1; Body_laws.all_within_def 0Z 1Z 0Z 1Z k2; Body_laws.all_within_def 0Z 1Z 0Z 1Z k3; Body_laws.all_within_def 0Z 1Z 0Z 1Z nothing; Body_laws.none_beyond w r' r'); o
(* A question of section 2 that is not refused, for each [axis], each number of watersheds, which are squares, and each number of places that the rule allows. *)
let rec (region_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {l : Land_spec.outline list | Towns_plain.watersheds_in l = n && Towns_plain.things_of_region l = Bigint.mul 6Z n && not (Towns_plain.region_far l)} =
  let l = if Bigint.( <= ) n 0Z then [] else (let o = square () in o :: region_of (Bigint.sub n 1Z)) in ghost_ (Towns_plain.watersheds_in_def l; Towns_plain.things_of_region_def l; Towns_plain.region_far_def l); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (places_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (p : {p : Area_spec.corner option | match p with None -> true | Some c -> not (Land_plain.is_far c)}) : {l : Area_spec.corner option list | Towns_plain.places_in l = n && not (Towns_plain.some_place_far l)} =
  let l = if Bigint.( <= ) n 0Z then [] else p :: places_of (Bigint.sub n 1Z) p in ghost_ (Towns_plain.places_in_def l; Towns_plain.some_place_far_def l); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let (met_towns @ total) (axis : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1Z}) (n : {n : Bigint.t | Bigint.( <= ) 1Z n && Bigint.( <= ) n 1_000_000Z}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1_000_000Z})
    (p : {p : Area_spec.corner option | match p with None -> true | Some c -> not (Land_plain.is_far c)}) :
    {q : Towns_spec.towns | q.Towns_spec.axis === axis && Towns_plain.watersheds_in q.Towns_spec.region = n && Towns_plain.places_in q.Towns_spec.places = k && Rule_plain.why_refused (Asked_form.Towns q) = 0Z} =
  let region = region_of n in let places = places_of k p in let q = { Towns_spec.axis; region; places } in
  ghost_ (Rule_plain.why_refused_def (Asked_form.Towns q); Rule_plain.refused_as_def (Towns_plain.towns_words_bad q) (Towns_plain.towns_too_much q) (Towns_plain.towns_out_of_range q) false; Towns_plain.towns_words_bad_def q; Towns_plain.towns_too_much_def q;
    Towns_plain.towns_out_of_range_def q; Plain.outside_def 0Z axis 1Z; Plain.outside_def 1Z n 1_000_000Z); q
(* A question of section 3 that is not refused, for each way to take the area and each stored one that the rule allows, also none. *)
let (met_basins @ total) (area : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1Z}) (stored : {v : Bigint.t option | match v with None -> true | Some v -> Bigint.( <= ) 0Z v && Bigint.( <= ) v 100_000_000_000_000Z}) :
    {q : Round_spec.basin | q.Round_spec.area === area && q.Round_spec.stored === stored && Rule_plain.why_refused (Asked_form.Round q) = 0Z} =
  let rim = centred () in let q = { Round_spec.area; rim; stored } in
  ghost_ (Rule_plain.why_refused_def (Asked_form.Round q); Rule_plain.refused_as_def (Round_plain.basin_words_bad q) (Round_plain.basin_too_much q) (Round_plain.basin_out_of_range q) (Round_plain.without_scales q); Round_plain.basin_words_bad_def q; Round_plain.basin_too_much_def q;
    Round_plain.basin_out_of_range_def q; Round_plain.without_scales_def q; Plain.outside_def 0Z area 1Z; (match stored with None -> () | Some v -> Plain.outside_def 0Z v 100_000_000_000_000Z)); q
(* A question of section 4 that is not refused, for each number of its arguments and each number of polygons, ridges and places that the rule allows. *)
let rec (ridges_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {l : Land_spec.part list | Named_plain.ridges_in l = n && Named_plain.things_of_ridges l = 0Z && not (Named_plain.some_ridge_far l)} =
  let l = if Bigint.( <= ) n 0Z then [] else (let w : Land_spec.part = [] in let more = ridges_of (Bigint.sub n 1Z) in ghost_ (Land_plain.things_of_part_def w; Land_plain.part_far_def w); w :: more) in ghost_ (Named_plain.ridges_in_def l; Named_plain.things_of_ridges_def l; Named_plain.some_ridge_far_def l); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let (met_named @ total) (margin : {m : Bigint.t | Bigint.( <= ) 0Z m && Bigint.( <= ) m 10_000_000_000_000Z}) (round : {n : Bigint.t | Bigint.( <= ) 1Z n && Bigint.( <= ) n 64Z}) (order : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1Z})
    (least : {v : Bigint.t | Bigint.( <= ) 1Z v && Bigint.( <= ) v 100_000_000_000_000_000Z}) (top : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) n 1_000_000Z}) (unit_ : {v : Bigint.t | Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000Z})
    (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) n 1_000_000Z}) (r : {r : Bigint.t | Bigint.( <= ) 0Z r && Bigint.( <= ) r 1_000_000Z}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1_000_000Z})
    (p : {p : Area_spec.corner option | match p with None -> true | Some c -> not (Land_plain.is_far c)}) :
    {q : Named_spec.named | q.Named_spec.margin === margin && q.Named_spec.round === round && q.Named_spec.order === order && q.Named_spec.least === least && q.Named_spec.top === top && q.Named_spec.unit_ === unit_
      && Towns_plain.watersheds_in q.Named_spec.polygons = n && Named_plain.ridges_in q.Named_spec.ridges = r && Towns_plain.places_in q.Named_spec.places = k && Rule_plain.why_refused (Asked_form.Named q) = 0Z} =
  let c = { Area_spec.x = 0Z; y = 0Z } in let ring = [ c ] in let part = [ ring ] in let region = [ part ] in let polygons = region_of n in let ridges = ridges_of r in let places = places_of k p in
  let q = { Named_spec.margin; round; order; least; top; unit_; region; polygons; ridges; places } in
  ghost_ (let no_ring : Land_spec.ring = [] in let no_part : Land_spec.part = [] in let none : Land_spec.outline = [] in
    Named_plain.land_near_border_def margin region; Named_plain.land_near_border_def margin none; Named_plain.part_near_border_def margin part; Named_plain.part_near_border_def margin no_part; Named_plain.some_near_border_def margin ring; Named_plain.some_near_border_def margin no_ring;
    Land_plain.things_of_def region; Land_plain.things_of_def none; Land_plain.things_of_part_def part; Land_plain.things_of_part_def no_part; Land_plain.corners_of_def ring; Land_plain.corners_of_def no_ring;
    Rule_plain.why_refused_def (Asked_form.Named q); Rule_plain.refused_as_def (Named_plain.named_words_bad q) (Named_plain.named_too_much q) (Named_plain.named_out_of_range q) false; Named_plain.named_words_bad_def q; Named_plain.named_too_much_def q; Named_plain.named_out_of_range_def q;
    Plain.outside_def 0Z margin 10_000_000_000_000Z; Plain.outside_def 1Z round 64Z; Plain.outside_def 0Z order 1Z; Plain.outside_def 1Z least 100_000_000_000_000_000Z; Plain.outside_def 0Z top 1_000_000Z; Plain.outside_def 1Z unit_ 1_000_000_000Z); q
(* A polygon more can stand in front of any list, and behind it. *)
let (met_more @ total) (o : Land_spec.outline) (l : Land_spec.outline list) : {u : unit | Item_plain.with_polygon 1Z o l === Some (o :: l)} = Item_plain.with_polygon_def 1Z o l
(* The number of section 3 is there for each length that an outline can have, and each area. *)
let (met_round @ total) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 40_000_000_000_000_000_000Z}) (a : {a : Bigint.t | Bigint.( <= ) 1Z a}) : {k : Bigint.t | Pi_spec.is_round p a k} =
  let k = Round_spec.compactness p a in ghost_ (Round_laws.compact_told p a; Round_laws.round_is p a k); k
(* The parts of a region that are shared out in another way, among more watersheds, one of them empty. *)
let (met_shared @ total) (p : Land_spec.part) (r : Land_spec.part) : {u : unit | let l = [ [ p; r ] ] in let m = [ [ r ]; []; [ p ] ] in Answer_plain.same_parts (Towns_spec.all_parts l) (Towns_spec.all_parts m) && Bigint.( <= ) 1Z (Land_spec.many m)} = ghost_ (
  let e : Land_spec.outline list = [] in let n : Land_spec.outline = [] in let l = [ [ p; r ] ] in let m1 = [ [ p ] ] in let m2 = n :: m1 in let m = [ r ] :: m2 in Towns_spec.all_parts_def l; Towns_spec.all_parts_def e; Towns_spec.all_parts_def m; Towns_spec.all_parts_def m1; Towns_spec.all_parts_def m2;
  Towns_spec.joined_def [ p; r ] n; Towns_spec.joined_def [ r ] n; Towns_spec.joined_def n n; Towns_spec.joined_def [ p ] n; Towns_spec.joined_def n [ p ]; Towns_spec.joined_def [ r ] [ p ];
  Answer_plain.same_parts_def [ p; r ] [ r; p ]; Answer_plain.without_def p [ r; p ]; Answer_plain.without_def p [ p ]; Answer_plain.same_parts_def [ r ] [ r ]; Answer_plain.same_parts_def [ r ] [ p ]; Answer_plain.without_def r [ r ]; Answer_plain.without_def r [ p ]; Answer_plain.same_parts_def n n;
  Land_spec.many_def m; Land_spec.many_def m2; Land_spec.many_def m1; Land_spec.many_def e)
END
voxc=$native/areas/voxc; strict="-O3 -w +228-222-226 -warn-error +228"; written="contract.ml readers.ml words.ml older.ml letters.ml premises.ml"
# For each group a file with a line `module Name = In_places__Name` for each of its files. It is opened for them when they are compiled, so the name of a file in a
# text of the group means the file of the group.
for g in $groups; do
  f=i${g#I}.ml; for m in $files; do case $m in $g:*) b=$(capital ${m##*/}); echo "module $b = ${g}__$b" ;; esac; done > $out/$f; (cd $out; $voxc -w -49 -no-alias-deps -c $f); done
# Warning 228 names a trusted step: here it is an error, but for the shared files of native/zones, whose steps trusted.py allows. Slow calls of ghost functions (222)
# and names that only a proof uses (226) are no mistake.
own=(); shared=()
for m in $files; do
  b=$(name $m); cp "$(place $m)" $out/$b.ml; set_=(); case $m in In_*:*) set_=(-w -49 -no-alias-deps -open ${m%%:*} -o $b.cmx) ;; esac
  case ${m#In_*:} in
    vox/*) cp $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 "${set_[@]}" -c $b.ml) ;;
    ground/*|overlaps/*|shapes/*|near/*|outline/*|places/bytes_spec|recharge/*) shared+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
    *) own+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
  esac
done
cp outline_figures/run.ml $out/; cd $out; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The names at the end are those that it uses without one: the contract holds them by laws of their own.
"$python" -I -B $native/outline_figures/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml older.ml letters.ml -- rule_plain.ml towns_plain.ml round_plain.ml pi_spec.ml named_plain.ml answer_plain.ml item_plain.ml -- \
  area_spec.ml areas_plain.ml asked_form.ml body_plain.ml ground_spec.ml handed.ml in_chains__Asked_form.ml in_places__Shapes_plain.ml land_plain.ml \
  land_spec.ml plain.ml real_spec.ml text_laws.ml text_spec.ml towns_spec.ml villages_plain.ml whole_laws.ml wide_spec.ml -- \
  Question_spec.reply Reading.question_in Land_spec.many Body_plain.whole_root In_streams__Stream_spec.length_of
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py, long_lines.py and against_reference.py did not run"; finish; }
# What stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for g in $groups; do echo i${g#I}.cmx; done; for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "$(name $m).cmx"; done)); $voxc $strict "${cmx[@]}" run.ml -o outline_figures
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/outline_figures/$t.py $out; done
if [ -z "$second" ]; then "$python" -I -B -X pycache_prefix=$out/none $native/outline_figures/against_reference.py 4 500; fi
finish
