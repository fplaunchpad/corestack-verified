#!/bin/bash -p
# Checks everything, links the program to native/build/shape_chains_2/shape_chains_2, and tests it. order.txt has the files in their order: vox/ is the array library of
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/shape_chains_2; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray vox/vox_real zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec overlaps/area_spec near/number_spec watershed_texts/word_spec watershed_texts/cell_spec shape_chains/land_spec In_zones:zones/zone_spec In_zones:zones/outline_spec In_zones:zones/zone In_places:outline/outline_spec In_places:places/bytes_spec In_places:places/form_spec In_places:places/shape_spec In_places:places/region_spec In_places:places/site_spec In_places:places/shape_laws In_places:places/shape_code In_places:places/region_laws In_places:places/region_code In_places:places/name_spec In_places:places/refusal_spec In_places:places/seen_code In_places:places/site_code In_texts:village_texts/cell_spec In_texts:village_texts/words_spec In_texts:village_texts/rule_spec In_texts:village_texts/sort In_texts:village_texts/rank_laws In_texts:village_texts/tree shape_chains/areas_spec shape_chains/quick_area shape_chains/handed shape_chains/villages_spec In_chains:shape_chains/asked_form In_chains:shape_chains/reading In_shapes:shapes/shape_spec In_shapes:shapes/cell_spec In_shapes:shapes/map_spec In_shapes:shapes/text_order In_shapes:shapes/meet_spec In_shapes:shapes/census_spec In_shapes:shapes/question_spec In_shapes:shapes/point_laws In_shapes:shapes/distance_laws In_shapes:shapes/parity_laws In_shapes:shapes/sort_laws In_shapes:shapes/slab_laws In_shapes:shapes/row_laws In_shapes:shapes/cell_laws In_shapes:shapes/side_laws In_shapes:shapes/held_laws In_shapes:shapes/in_laws In_shapes:shapes/good_laws In_shapes:shapes/frame_laws In_shapes:shapes/area_laws In_shapes:shapes/quick_area In_shapes:shapes/quick_meet In_shapes:shapes/quick_near In_shapes:shapes/quick_pixels In_streams:recharge/fraction_spec In_streams:recharge/region_spec In_streams:recharge/stream_spec In_streams:recharge/region_laws In_streams:recharge/real_laws In_streams:recharge/share_laws works_spec body_spec rivers_spec asked_form reading question_spec tally works_code body_code share_code rivers_code index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program In_places:places/shapes_plain In_places:places/site_plain In_places:places/plain_shapes In_places:places/plain_regions In_places:places/site_laws In_texts:village_texts/question_spec In_texts:village_texts/plain In_texts:village_texts/plain_texts In_texts:village_texts/plain_answers In_texts:village_texts/place_laws In_texts:village_texts/calendar_laws In_texts:village_texts/name_laws In_texts:village_texts/stamp_laws watershed_texts/plain shape_chains/land_plain shape_chains/land_laws shape_chains/villages_plain shape_chains/areas_plain shape_chains/areas_laws shape_chains/below_laws shape_chains/centre_laws shape_chains/villages_laws In_shapes:shapes/plain In_shapes:shapes/plain_maps In_shapes:shapes/plain_laws In_shapes:shapes/maps_laws In_streams:recharge/raster_spec In_streams:recharge/raster_plain In_streams:recharge/stream_plain In_streams:recharge/raster_laws In_streams:recharge/stream_laws works_plain works_laws body_plain body_laws rivers_plain rivers_laws rule_plain rule_laws watershed_texts/place_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws In_villages:library/values In_villages:library/fill In_villages:library/rounding In_villages:library/shares In_villages:library/by_key In_villages:villages/keyed In_villages:villages/tables In_villages:villages/figures step_laws sum_laws answer_plain answer_laws margin_laws reply_laws flow_laws river_laws"
[ "$(tr '\n' ' ' < shape_chains_2/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
capital() { printf '%s%s' "$(printf %s "${1:0:1}" | tr a-z A-Z)" "${1:1}"; }
# The name under which a line of order.txt is compiled, and its file.
name() { local m=${1##*/}; case $1 in In_*:*) m=${1%%:*}; m=i${m#I}__$(capital "${1##*/}") ;; esac; echo "$m"; }
place() { local m=${1#In_*:}; case $m in vox/*) echo "$vox/verification/library/${m#vox/}.ml" ;; */*) echo "$m.ml" ;; *) echo "shape_chains_2/$m.ml" ;; esac; }
groups=$(echo $files | tr ' ' '\n' | sed -n 's/^\(In_[a-z_]*\):.*/\1/p' | sort -u)
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py and glue.py do not run
# here, and are held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
2a686870600b3143d18ec1feaab75f4ecac30be4864cd752802768695b1de98c shape_chains_2/marks.py
3d916a10d002b286ba1d9e42c44fb2f8e53ff60d0cb85619bae3660c55104bcc shape_chains_2/model.py
73c9163a948f724480fd400c7a702c042606f02430b6b22e4ae43122cf8c3a74 shape_chains_2/examples.py
5d274a71f824e449fa5495aef7f39dc303fcc89f80cba9542756f544fcfcf8fb shape_chains_2/effects.py
0070ae4bcbae874bf3f5f859ccbd0a8c147a701d796b6686d49be2d61086a4a4 shape_chains_2/runner_test.py
aed12023b16db6a6a259298578365d3331e5a5d35dc0e0b2acf403d7367a6f52 shape_chains_2/long_lines.py
5dda8db2ac61f8ebc9e80e1948f3a5015f1e09b354c5fbbec4f44fdd72532328 shape_chains_2/breaks.py
f863643f3feb2ac1d6073ee93e22a4025cef5a7ae6b4424b0a246f5d08a08f38 shape_chains_2/glue.py
c08a984ae5388d127d7c8ec58c95afe7e534fb1841bafcf229b4292662ad57a5 shape_chains_2/glue.txt
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/shape_chains_2/'; for m in $files; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo "^native/$m\\.ml:" ;; esac; done)
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: a file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $files run; do case $m in (*/*) ;; (*) echo $m.ml ;; esac; done; for m in against_reference breaks effects examples glue long_lines marks model runner_test; do echo $m.py; done; for m in order.txt glue.txt build.sh README.md __pycache__; do echo $m; done)
strange=$(ls -A shape_chains_2 | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in shape_chains_2 areas trusted.py $(for m in $files run; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo ${m%/*} $m.ml ;; (*) echo shape_chains_2/$m.ml ;; esac; done | tr ' ' '\n' | sort -u) shape_chains_2/{marks,model,examples,effects,runner_test,long_lines,breaks,glue}.py shape_chains_2/{order,glue}.txt; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In the files of the proof each name is that of one thing. No file has the name of a module of the compiler or of another file, and none of this folder has a module,
# opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
library=$("$VOX" -where)
twice=$(for m in $files $groups run contract words older letters premises; do name $m; done | tr A-Z a-z | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
for m in $files $groups run contract words older letters premises; do
  b=$(name $m); [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $files run; do case $m in */*) continue ;; esac; f=shape_chains_2/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. The files of other folders are used as they are there. These
# are the checksums of the texts that were read, and each file of another folder in the list has to have one.
held=
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file has changed: $file $sum"; exit 1; }; held="$held $file "; done <<END
56c1cc7782350b1c0e7630d7a665328fc70278095c04ef1c4bdcd9223977048b shape_chains_2/run.ml
b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f ground/ground_spec.ml
a9a73e4607eb60447ebe7de71313c1d8b69dcd76ea566c9d1ae5a733bc591e5e library/by_key.ml
c73b2b132f5fcd2016d574cb25d6226420f9040c6186db63bfee6fb35b42d638 library/fill.ml
5d7648a69a9324b0eada58100b6cbe624ba7860698f9a1d0799e0c2218da3d33 library/rounding.ml
98a68b623f05ecc7edc9e5a7df1cb6e791a253a434d0d92bb49e6be18bb2713e library/shares.ml
11f55e2efde29dfea01078ff272f4b31940cbc3b06d044e1f7a5ce462c7910ab library/values.ml
297c0c056fa624102f5796cf20ae12892d7ecb3ef23ad9ba3e9b080ef102ab3a near/number_spec.ml
c010f6122954f1b7e3a01c58e20d1c197f858a194825090512029aef150c7149 outline/outline_spec.ml
6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6 overlaps/area_spec.ml
4bab6f89b9fcfe673e3975381eb68f14dd2c05d3d69b742842b24a4b1adb7255 places/bytes_spec.ml
a21e8daf6c78ee185edbf2ec4825a3dfebbda19910649dd259c99e825026a271 places/form_spec.ml
ca2b12354759daa223efedbbb95576fba91b6dab68d913052c53d014356f1d97 places/name_spec.ml
928104d99442005a8bf6d76703195f4bbea38203d04b0a2ea92018e3b7748f00 places/plain_regions.ml
786df18ccd50e4252cec466e75c7588af65c585a73646d8591025f16c7153ec2 places/plain_shapes.ml
d9ad21f39e7f528b5bdfbc38f653d93ef4e6fbc53da91d725c09ea473513711d places/refusal_spec.ml
e198d0cbcbd096616a742d5c5d9a2469311764ad564f764c0a0ff39d394f0834 places/region_code.ml
830667ddce7d9f8a72637b2fbc3d55272bb1f47e46238922282950e511ddbd6f places/region_laws.ml
44b7b66ac3b15913fb638212e614cc5f1de09885f415e01da4014fac0ea7e6cd places/region_spec.ml
8cea98dc8c8eb0a18b9ae44501cc8a7a6575b6198714b6399750766f782103b5 places/seen_code.ml
2f7ab7b328452e34b9272b721dcb1da83febf5e35e43bc1ad753efa553c67875 places/shape_code.ml
47bc3d247dccdc043a441e393b558eb69be1798f70b0a8d81268266cb0f190c3 places/shape_laws.ml
73ce9e84f4ab6c2222e01db0646daab0641a6dbd63db8a8f802c0b23c93f5bc7 places/shape_spec.ml
8f1ce5bfa10602044d1fc71fa51c08005b9c75fe57cc647dcdb5c6ab174b2670 places/shapes_plain.ml
a451625451bb1bddf51aed35ee4474a0cdddac63dd3a3f0e240dae8bbe9b8c56 places/site_code.ml
19a946c1558943acad952dd84aaeb0a332dce740c4d34497d06caf7008d7732c places/site_laws.ml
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
4d4beb5a4b5b747d2bf6338f2f2d036b87bf9c52ce412c5509ea62f219cbaf8a shape_chains/below_laws.ml
d6452f95b1ebb22f0808510b3f861b0ad40feed48fc373a7c01b568373810b2c shape_chains/centre_laws.ml
3a13b703614bec9bfcfcff51aefffb14a03fc3a92ce159e4a97a64aabe156311 shape_chains/handed.ml
e37a64615f30462dd3fe239b6b4ffd51f922bb9fa6ab5a2be9f5024f29399ce0 shape_chains/land_laws.ml
1cc2bc35b8318638b8f0b40486cab128514176fed6a18c9edf63b575e033f1eb shape_chains/land_plain.ml
4723854834e6114ac294c08ffbdf1f8e2569660db1e72df46fbfa42af01eb0c4 shape_chains/land_spec.ml
25022b078957fa795915472689f10779ef8076668d4940db69331a1554914f70 shape_chains/quick_area.ml
f4e57b9b4260fd44452b5103af755fee1d2c47d913d606894e6f060f91d82fd6 shape_chains/reading.ml
a5d2dfd6613106b021d935a9bf3aa368f9956c9ba387490b552790ae799f3a8a shape_chains/villages_laws.ml
cfb19be47d00b35fcd5143eaf80ff0602fb0a8d433145d441d7e434f541926b3 shape_chains/villages_plain.ml
519d6a10c1945baf5d61e331405d8fdaeb9bee6d021d829d74951448d1dd8d15 shape_chains/villages_spec.ml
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
3ba8a4fd3cb022c817f515bb01b13952184592a890c660d9ea2959587506da8e shapes/quick_meet.ml
5936c133f541a31c6a68edc345301306a346e7dfe8a1b8ea351d6df7b0ddc48f shapes/quick_near.ml
f842087a1e9694c7628f7d7f321354270604f8045a3cfc7243392869b4e9cdb0 shapes/quick_pixels.ml
b29dcc65128b269440e8e1d876e6debce30c68cfc807a2f5b7744325c36b9973 shapes/row_laws.ml
ee10eb99ec19e8a08d7c7b86e236142a0ae09f5b8f572d06d0e4e3c1c620f13a shapes/shape_spec.ml
ac2e4781c4ac881938bbdca11e9694263d05965c8779f27caecd52b61baac43c shapes/side_laws.ml
5d524e88c80258edaedf7175b86d9e86211412691c987c843f3da31306a23aa1 shapes/slab_laws.ml
3f477aa3dc287ea6886a23a4a8b9cb168495352a39cd037e4004064deb75b8c1 shapes/sort_laws.ml
de371dc86deca74ae27a1b4193de9b5c878bdfee7ea3e7adb21e06fd907c5dd5 shapes/text_order.ml
c9aea0c75d4cf9229bd1e0901bebb87d3eaffba05e48590527eea91fbc636888 village_texts/calendar_laws.ml
143ebf8b04340f68501b67f59147b060b4c5b7eb6a5c95296e3d39425dc2b955 village_texts/cell_spec.ml
31cc6c63f76be702363ab7ff49732f1d52481010bbe93177fd2961bca815480b village_texts/name_laws.ml
e3eca904296db286b8a87304c74360877e78a410fb276a44623770dad0ee3f97 village_texts/place_laws.ml
be608014619dab6473a0c6605bd2094e3feac27ce517216306028a5a475e52fe village_texts/plain.ml
5d6bd481a40d1b313a4e6a3f9e9ec3d7460b148fa1639315d9e78ed7e4069921 village_texts/plain_answers.ml
c3cc8676eb01b3be7afb078fd918ab078fc781c36218ba13241b1299b5c39422 village_texts/plain_texts.ml
d71a9ad4800a6d8f5394e90522e6a3c9af2adb3c215e16e13e71289fc9f051c6 village_texts/question_spec.ml
0f71b06542e7dc74a8bbee64a9d49f7ae29dc4257f8d8626b0b42e852cfe1ed3 village_texts/rank_laws.ml
9d06e7e3f4ef73508d17d1f324861927a886f3529516dc6c51752bc345dd659c village_texts/rule_spec.ml
e7fe882fcb3b71749c1a70fc6e2f880b2719b5acdd3080c4b996633a8d3a4386 village_texts/sort.ml
4ecc5550ecce19a35fbebe4fe164dd5f8fe6c3e5555ceb6c5bc70cb9c35a536a village_texts/stamp_laws.ml
b8372aef35ccc1f6426034adf4746a44b1fcaadc614b99961a1052e2a275b219 village_texts/tree.ml
ba338b13b09178a2297490b549b3d8dca4864ab25dd7814a09ce4eb84376ae26 village_texts/words_spec.ml
86a4b45cb04ab9d179c569e65bb74a5bde413b5143fa6c773542b5b211302ddc villages/figures.ml
9e19400db8bcf041c34fc74c7422f1845ec74ac7c118b85b9cac39a192ca1482 villages/keyed.ml
17790e517fc3d8662c8fcf6d973d6a493296be16dfd330f04d11735afd77f0d0 villages/tables.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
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
# The second program by another author is compared by against_reference.py, at the end. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=3d35a1fdea131e4202e1213a3557a8902f61bae131925c270ed1999ee29f90ba
if [ -e shape_chains_2/against_reference.py ] || [ -L shape_chains_2/against_reference.py ]; then
  sum=$(shasum -a 256 shape_chains_2/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L shape_chains_2/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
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
# question to its figures; no other lines are; and an input can be cut into lines, and a line into words, in this way only.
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

(* The types of a question. Each value of them is made of any parts: a corner of two numbers, an outline of lists of lists of lists of corners, a text of a list of numbers. *)
let (corner_of @ total) (x : Bigint.t) (y : Bigint.t) : Area_spec.corner = { Area_spec.x; y }
let (outline_of @ total) (o : Area_spec.corner list list list) : Land_spec.outline = o
let (shed_of @ total) (number : Bigint.t) (land_ : Area_spec.corner list list list) : Land_spec.shed = { Land_spec.number; land_ }
let (bag_of @ total) (t : Bigint.t list option) : In_texts__Cell_spec.bag = match t with None -> In_texts__Cell_spec.Blank | Some l -> In_texts__Cell_spec.Full l
let (work_of @ total) (where : Area_spec.corner option) (stamp : In_texts__Cell_spec.bag) (sort : In_texts__Cell_spec.bag) : Works_spec.work = { Works_spec.where; stamp; sort }
let (jobs_of @ total) (from : Bigint.t) (upto : Bigint.t) (unknown : Bigint.t) (shared : Bigint.t) (enough : Bigint.t) (areas : Land_spec.shed list) (works : Works_spec.work list) : Works_spec.jobs = { Works_spec.from; upto; unknown; shared; enough; areas; works }
let (map_of @ total) (x0 : Bigint.t) (y0 : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) (rows : Bigint.t option list list) : In_shapes__Map_spec.map = { In_shapes__Map_spec.x0; y0; dx; dy; rows }
let (pond_of @ total) (grow : Bigint.t) (small : Bigint.t) (touched : Bigint.t) (land_ : Land_spec.outline) (order : In_shapes__Map_spec.map) (catchment : In_shapes__Map_spec.map) : Body_spec.pond = { Body_spec.grow; small_ = small; touched; land_; order; catchment }
let (question_of @ total) (s : Works_spec.jobs) : Asked_form.question = Asked_form.Works s
let (question_of_a_body @ total) (p : Body_spec.pond) : Asked_form.question = Asked_form.Body p
let (line_of @ total) (name : In_texts__Cell_spec.bag) (ways : Area_spec.corner list list) : Rivers_spec.line = { Rivers_spec.name; ways }
let (lake_of @ total) (called : In_texts__Cell_spec.bag) (shore : Area_spec.corner list list list) : Rivers_spec.lake = { Rivers_spec.called; shore }
let (basin_of @ total) (rim : Area_spec.corner list list list) (lines : Rivers_spec.line list) (lakes : Rivers_spec.lake list) : Rivers_spec.basin = { Rivers_spec.rim; lines; lakes }
let (question_of_rivers @ total) (b : Rivers_spec.basin) : Asked_form.question = Asked_form.Rivers b
let (question_is @ total) (q : Asked_form.question) : {u : unit | match q with Asked_form.Works s -> q === Asked_form.Works s | Asked_form.Body p -> q === Asked_form.Body p | Asked_form.Rivers b -> q === Asked_form.Rivers b} = ()
(* How many things a list has. *)
let (amount_is @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | In_shapes__Plain.amount l === (match l with [] -> 0Z | _ :: r -> Bigint.( + ) (In_shapes__Plain.amount r) 1Z)} = fun l -> In_shapes__Plain.amount_def l
let (many_is @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Land_spec.many l === (match l with [] -> 0Z | _ :: r -> Bigint.( + ) 1Z (Land_spec.many r))} = fun l -> Land_spec.many_def l
(* The format: the line of a question whose texts have only numbers of characters is read as this question, and a line in which a question is read is the line of it. *)
let (written_is_read @ total) (q : {q : Asked_form.question | Asked_form.is_said q}) : {u : unit | Reading.question_in (Asked_form.asked q) === Asked_form.Question q} = Reading.question_back q
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Reading.question_in l with Asked_form.Question q -> l === Asked_form.asked q && Asked_form.is_said q | Asked_form.Nothing -> true} = Reading.line_is_asked l
(* What is given for a question is right for it, from its own numbers to its figures, and nothing else is. *)
let (right_for_it @ total) (q : {q : Asked_form.question | Asked_form.is_said q}) : {u : unit | Rule_plain.right_for q (Question_spec.reply (Asked_form.asked q))} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q (Question_spec.answered q)
let (no_other_for_it @ total) (q : {q : Asked_form.question | Asked_form.is_said q}) (a : {a : Bigint.t option list | Rule_plain.right_for q a}) : {u : unit | a === Question_spec.reply (Asked_form.asked q)} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q a
(* What becomes of a work, and the kind in which it counts, are those of the finished native/villages, for all tables, each work of them and both sorts of regions. In a table -1 stands for no year. *)
let (the_finished_step @ total) (t : In_villages__Tables.tables) (s : In_villages__Figures.side) (i : int) :
    {u : unit | let a = t.In_villages__Tables.a in let y = In_villages__Tables.work_year t i in let unknown = Bigint.of_int a.In_villages__Tables.unknown in let kind = Bigint.of_int (In_villages__Tables.work_category t i) in
      Bigint.of_int (((In_villages__Figures.fate t) s) i) = Works_spec.fate (Bigint.of_int a.In_villages__Tables.first_year) (Bigint.of_int a.In_villages__Tables.last_year) unknown (if y = -1 then None else Some (Bigint.of_int y)) kind (In_villages__Figures.placed t s i)
      && Bigint.of_int (In_villages__Figures.category t i) = Works_spec.column unknown kind} = Step_laws.same_fate t s i; Step_laws.year_of_table_def (In_villages__Tables.work_year t i)
(* The numbers of the undated works, of those of other years, left out, outside and counted add up to that of all works. *)
let (no_work_is_lost @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (m : Works_spec.work list) :
    {u : unit | let n (f : Bigint.t) : Bigint.t = Works_plain.how_many q l f m in Bigint.add (n 0Z) (Bigint.add (n 1Z) (Bigint.add (n 2Z) (Bigint.add (n 3Z) (n 4Z)))) = Works_plain.how_many_works m} = Sum_laws.five_told q l m
(* The number of the machine that native/places gets is the number of the question, for each corner and each number in range. *)
let (no_number_changes @ total) (c : {c : Area_spec.corner | not (Land_plain.is_far c)}) (v : {v : Bigint.t | Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000Z}) :
    {u : unit | let d = Handed.corner_of c in Bigint.of_int d.In_places__Form_spec.x === c.Area_spec.x && Bigint.of_int d.In_places__Form_spec.y === c.Area_spec.y && Bigint.of_int (Handed.small v) === v} = Villages_laws.same_corner c; Villages_laws.same_number v
(* The whole root that the second statement takes of a number: the largest whole number whose square is not above it. *)
let (root_is @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (q : {q : Bigint.t | Bigint.( <= ) 0Z q && Bigint.( <= ) (Bigint.mul q q) n && Bigint.( < ) n (Bigint.mul (Bigint.( + ) q 1Z) (Bigint.( + ) q 1Z))}) :
    {u : unit | Body_plain.whole_root n === q} = Body_plain.whole_root_def n; Body_laws.one_root n (In_zones__Zone.root_of n) q
(* What the step of the pixels is given for the area, a whole number of square centimetres, is below `small` just when the exact area is. *)
let (the_exact_area_decides @ total) (o : Land_spec.outline) (kx : Bigint.t) (ky : Bigint.t) (small : Bigint.t) :
    {u : unit | let f = Body_spec.field o in Bigint.( < ) (Body_spec.whole_cm2 kx ky f) small
      === Bigint.( < ) (Bigint.mul (Bigint.mul kx ky) f.In_shapes__Cell_spec.n) (Bigint.mul small (Bigint.mul 100_000_000_000_000_000_000_000_000_000_000Z f.In_shapes__Cell_spec.d))} =
  let f = Body_spec.field o in Body_laws.field_right o; Body_spec.whole_cm2_def kx ky f; Body_laws.size_told (Bigint.mul (Bigint.mul kx ky) f.In_shapes__Cell_spec.n) (Bigint.mul 100_000_000_000_000_000_000_000_000_000_000Z f.In_shapes__Cell_spec.d) small
(* Laws of the answers of section 4 that the program gives. The words for the places in an answer are those of answer_plain.ml. In front of each a line is named, and the law
   says something where its answer begins with 0, so where the question is not refused.
   A total is low, 1, exactly when it is below `least`, for all arguments; and a region that is not there has neither. *)
let (low_when_below_least @ total) (q : {q : Works_spec.jobs | Asked_form.are_texts q.Works_spec.works}) (v : int) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Works q)) with
      | Some z :: a -> z <> 0Z || (match Answer_plain.total_said q v a, Answer_plain.low_said q v a with Some t, Some w -> w = (if Bigint.( < ) t q.Works_spec.enough then 1Z else 0Z) | None, None -> not (Answer_plain.is_there q v a) | _ -> false) | _ -> false} =
  Answer_laws.said_is q; Answer_laws.reply_is q; if Answer_laws.is_fine q then Answer_laws.low_is q v else ()
(* Each count, each total and each of the six numbers of the works for two lists of works together is the sum of those for each list. *)
let (two_lists_add_up @ total) (q : Works_spec.jobs) (m : {m : Works_spec.work list | Asked_form.are_texts m}) (n : {n : Works_spec.work list | Asked_form.are_texts n}) (v : int)
    (year : {y : Bigint.t | Bigint.( <= ) q.Works_spec.from y && Bigint.( <= ) y q.Works_spec.upto}) (kind : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 7Z}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( <= ) i 5Z}) :
    {u : unit | let p = Answer_plain.with_works q m in let o = Answer_plain.with_works q n in let c = Answer_plain.with_works q (Answer_plain.both m n) in
      match Question_spec.reply (Asked_form.asked (Asked_form.Works p)), Question_spec.reply (Asked_form.asked (Asked_form.Works o)), Question_spec.reply (Asked_form.asked (Asked_form.Works c)) with
      | Some x :: a, Some y :: b, Some z :: s -> x <> 0Z || y <> 0Z || z <> 0Z || (Answer_plain.count_said c v year kind s === Answer_plain.sum_of (Answer_plain.count_said p v year kind a) (Answer_plain.count_said o v year kind b)
          && Answer_plain.total_said c v s === Answer_plain.sum_of (Answer_plain.total_said p v a) (Answer_plain.total_said o v b) && Answer_plain.works_said c i s === Answer_plain.sum_of (Answer_plain.works_said p i a) (Answer_plain.works_said o i b))
      | _ -> false} =
  let both = Answer_plain.both m n in let p = Answer_plain.with_works q m in let o = Answer_plain.with_works q n in let c = Answer_plain.with_works q both in
  Answer_plain.with_works_def q m; Answer_plain.with_works_def q n; Answer_plain.with_works_def q both; Answer_laws.texts_both m n; Answer_laws.said_is p; Answer_laws.said_is o; Answer_laws.said_is c; Answer_laws.reply_is p; Answer_laws.reply_is o; Answer_laws.reply_is c;
  if Answer_laws.is_fine p && Answer_laws.is_fine o && Answer_laws.is_fine c then Answer_laws.sums q m n v year kind i else ()
(* With `shared` 1 a line more, at any place in the list, changes nothing in the row of a region with another number: whether it is there, its counts, its total and low. *)
let (another_region_changes_nothing @ total) (q : {q : Works_spec.jobs | q.Works_spec.shared = 1Z && Asked_form.are_texts q.Works_spec.works}) (i : Bigint.t) (h : Land_spec.shed) (v : {v : int | Bigint.of_int (Handed.small h.Land_spec.number) <> Bigint.of_int v})
    (year : {y : Bigint.t | Bigint.( <= ) q.Works_spec.from y && Bigint.( <= ) y q.Works_spec.upto}) (kind : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 7Z}) :
    {u : unit | let p = Answer_plain.with_areas q (Answer_plain.with_line i h q.Works_spec.areas) in
      match Question_spec.reply (Asked_form.asked (Asked_form.Works q)), Question_spec.reply (Asked_form.asked (Asked_form.Works p)) with
      | Some x :: a, Some y :: b -> x <> 0Z || y <> 0Z || (Answer_plain.is_there p v b === Answer_plain.is_there q v a && Answer_plain.count_said p v year kind b === Answer_plain.count_said q v year kind a
          && Answer_plain.total_said p v b === Answer_plain.total_said q v a && Answer_plain.low_said p v b === Answer_plain.low_said q v a)
      | _ -> false} =
  let l = Answer_plain.with_line i h q.Works_spec.areas in let p = Answer_plain.with_areas q l in Answer_plain.with_areas_def q l; Answer_laws.said_is q; Answer_laws.said_is p; Answer_laws.reply_is q; Answer_laws.reply_is p;
  if Answer_laws.is_fine q && Answer_laws.is_fine p then Answer_laws.others_stay q i h p v year kind else ()
(* `unknown` moves only works of the kind 0. Against the answer with `unknown` 0, the counts of the kinds 1 to 6 stay, and so do the undated works, those of other years and
   those without a position. The count of the kind 0 is 0 with 1 and 2, and with 1 it is added to that of the kind 7. *)
let (unknown_moves_kind_0 @ total) (q : {q : Works_spec.jobs | q.Works_spec.unknown = 0Z && Asked_form.are_texts q.Works_spec.works}) (unknown : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 2Z}) (v : int)
    (year : {y : Bigint.t | Bigint.( <= ) q.Works_spec.from y && Bigint.( <= ) y q.Works_spec.upto}) (kind : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 7Z}) :
    {u : unit | let p = Answer_plain.with_unknown q unknown in
      match Question_spec.reply (Asked_form.asked (Asked_form.Works q)), Question_spec.reply (Asked_form.asked (Asked_form.Works p)) with
      | Some x :: a, Some y :: b -> x <> 0Z || y <> 0Z || (Answer_plain.is_there p v b === Answer_plain.is_there q v a && Answer_plain.works_said p 0Z b === Answer_plain.works_said q 0Z a
          && Answer_plain.works_said p 1Z b === Answer_plain.works_said q 1Z a && Answer_plain.works_said p 5Z b === Answer_plain.works_said q 5Z a
          && Answer_plain.count_said p v year kind b === (if kind = 0Z then (if unknown = 0Z then Answer_plain.count_said q v year 0Z a else if Answer_plain.is_there q v a then Some 0Z else None)
               else if kind = 7Z && unknown = 1Z then Answer_plain.sum_of (Answer_plain.count_said q v year 7Z a) (Answer_plain.count_said q v year 0Z a) else Answer_plain.count_said q v year kind a))
      | _ -> false} =
  let p = Answer_plain.with_unknown q unknown in Answer_plain.with_unknown_def q unknown; Answer_laws.said_is q; Answer_laws.said_is p; Answer_laws.reply_is q; Answer_laws.reply_is p;
  if Answer_laws.is_fine q && Answer_laws.is_fine p then Answer_laws.unknown_moves q unknown v year kind else ()
(* The totals of all regions add up to the counted works with `shared` 0, and to these or more with 1. *)
let (totals_and_counted @ total) (q : {q : Works_spec.jobs | Asked_form.are_texts q.Works_spec.works}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Works q)) with
      | Some z :: a -> z <> 0Z || (match Answer_plain.works_said q 4Z a with None -> false | Some n -> Bigint.( <= ) n (Answer_plain.totals q a) && (q.Works_spec.shared <> 0Z || Answer_plain.totals q a = n)) | _ -> false} =
  Answer_laws.said_is q; Answer_laws.reply_is q; if Answer_laws.is_fine q then Answer_laws.totals_are q else ()
(* Two works next to each other change places, and the whole answer stays, also a refusal. Every other order of the works comes from such changes, one after the other. *)
let (order_of_works_is_free @ total) (q : {q : Works_spec.jobs | Asked_form.are_texts q.Works_spec.works}) (i : Bigint.t) :
    {u : unit | Question_spec.reply (Asked_form.asked (Asked_form.Works (Answer_plain.with_works q (Answer_plain.swapped i q.Works_spec.works)))) === Question_spec.reply (Asked_form.asked (Asked_form.Works q))} =
  Answer_laws.free_in_all q i
(* What section 6 takes of an edge from [p] to [q]. Its length is the whole number d of thousandths of a mm for which (2 d - 1) squared is at most 4 times the exact square, and
   (2 d + 1) squared more. *)
let (length_of_an_edge @ total) (kx : Bigint.t) (ky : Bigint.t) (p : In_streams__Region_spec.point) (q : In_streams__Region_spec.point) :
    {u : unit | In_streams__Stream_laws.is_length (In_streams__Stream_laws.square kx ky p q) (In_streams__Stream_spec.length_of kx ky p q)} = In_streams__Stream_laws.length_is kx ky p q
(* Its share is what the pieces that are in have together, for this way to cut the edge from its start to its end; at each place strictly between two cuts that is a fraction of the way,
   a piece says that it is in the outline just when that place is; and every way to cut that says so gives the same share. *)
let (share_of_an_edge @ total) (o : Land_spec.outline) (p : In_streams__Region_spec.point) (q : In_streams__Region_spec.point) :
    {u : unit | let e = In_streams__Region_spec.edges_of (Rivers_spec.land_region o) in let l = In_streams__Share_laws.cutting e p q in
      In_streams__Share_laws.is_cutting l && In_streams__Share_laws.total l (In_streams__Real_laws.real 0Z) === In_streams__Real_laws.value (In_streams__Stream_spec.share e p q)} =
  ghost_ (In_streams__Share_laws.share_pieces (In_streams__Region_spec.edges_of (Rivers_spec.land_region o)) p q)
let (each_piece_is_right @ total) (o : Land_spec.outline) (p : In_streams__Region_spec.point) (q : In_streams__Region_spec.point) (s : {s : In_streams__Fraction_spec.fraction | In_streams__Share_laws.is_inner (In_streams__Share_laws.zero ()) s (In_streams__Share_laws.one ())}) :
    {u : unit | let r = Rivers_spec.land_region o in In_streams__Share_laws.agrees (In_streams__Share_laws.said_at (In_streams__Share_laws.cutting (In_streams__Region_spec.edges_of r) p q) s) (In_streams__Raster_plain.has r (In_streams__Stream_spec.at_share p q s))} =
  ghost_ (let r = Rivers_spec.land_region o in In_streams__Share_laws.share_says r p q s; In_streams__Raster_laws.has_is r (In_streams__Stream_spec.at_share p q s))
let (no_other_share @ total) (o : Land_spec.outline) (p : In_streams__Region_spec.point) (q : In_streams__Region_spec.point) (l : {l : In_streams__Share_laws.piece list | In_streams__Share_laws.is_cutting l})
    (right : ((s : {s : In_streams__Fraction_spec.fraction | In_streams__Share_laws.is_inner (In_streams__Share_laws.zero ()) s (In_streams__Share_laws.one ())}) ->
      {u : unit | In_streams__Share_laws.agrees (In_streams__Share_laws.said_at l s) (In_streams__Raster_plain.has (Rivers_spec.land_region o) (In_streams__Stream_spec.at_share p q s))} @ ghost) @ total) :
    {u : unit | In_streams__Share_laws.total l (In_streams__Real_laws.real 0Z) === In_streams__Real_laws.value (In_streams__Stream_spec.share (In_streams__Region_spec.edges_of (Rivers_spec.land_region o)) p q)} @ ghost =
  ghost_ (let r = Rivers_spec.land_region o in In_streams__Share_laws.share_only r p q l (fun s -> right s; In_streams__Raster_laws.has_is r (In_streams__Stream_spec.at_share p q s)))
(* A fraction as a real number: with its denominator it gives its numerator. *)
let (value_of_a_fraction @ total) (f : In_streams__Fraction_spec.fraction) : {u : unit | let d : Bigint.t = f.In_streams__Fraction_spec.d in Vox_real.mul (In_streams__Real_laws.value f) (In_streams__Real_laws.real d) === In_streams__Real_laws.real f.In_streams__Fraction_spec.n} =
  ghost_ (In_streams__Real_laws.value_is f)
(* The place that is a fraction of the way from [p] to [q], over the denominator of the fraction, and a whole number as a fraction. *)
let (place_on_an_edge @ total) (p : In_streams__Region_spec.point) (q : In_streams__Region_spec.point) (s : In_streams__Fraction_spec.fraction) :
    {u : unit | let z = In_streams__Stream_spec.at_share p q s in let d : Bigint.t = s.In_streams__Fraction_spec.d in let n = s.In_streams__Fraction_spec.n in let size : Bigint.t = z.In_streams__Region_spec.size in let ( + ) = Bigint.( + ) in let ( - ) = Bigint.( - ) in let ( * ) = Bigint.( * ) in
      z.In_streams__Region_spec.sx = p.In_streams__Region_spec.x * d + n * (q.In_streams__Region_spec.x - p.In_streams__Region_spec.x) && z.In_streams__Region_spec.sy = p.In_streams__Region_spec.y * d + n * (q.In_streams__Region_spec.y - p.In_streams__Region_spec.y) && size = d} =
  In_streams__Stream_spec.at_share_def p q s; In_streams__Stream_spec.way_def p q
let (whole_as_a_fraction @ total) (n : Bigint.t) : {u : unit | let f = In_streams__Fraction_spec.whole n in let d : Bigint.t = f.In_streams__Fraction_spec.d in f.In_streams__Fraction_spec.n = n && d = 1Z} = In_streams__Fraction_spec.whole_def n
(* Laws of the answers of section 5. The values behind the 0 are, from 0 on: 0 to 2 and 3 to 5 the largest value, the pixels and those with a value of each map, 6 the area, 7 the margin, 8 and 9 the
   centre, 10 and 11 the millimetres in a degree. The margin that is given out is `grow` when the exact area is below `small`, and else 0. *)
let (margin_is_grow_below_small @ total) (p : Body_spec.pond) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Body p)) with
      | Some z :: a -> z <> 0Z || (let f = Body_spec.field p.Body_spec.land_ in match Answer_plain.value_at 7Z a, Answer_plain.value_at 10Z a, Answer_plain.value_at 11Z a with
        | Some g, Some kx, Some ky -> g = (if Bigint.( < ) (Bigint.mul (Bigint.mul kx ky) f.In_shapes__Cell_spec.n) (Bigint.mul p.Body_spec.small_ (Bigint.mul 100_000_000_000_000_000_000_000_000_000_000Z f.In_shapes__Cell_spec.d)) then p.Body_spec.grow else 0Z)
        | _ -> false) | _ -> false} = Margin_laws.margin_said p
(* With [k] more in each known order and [j] more in each known catchment the largest values are [k] and [j] more, or missing as before, and nothing else in the answer changes. So no
   value stands for "missing", and none is too large or too small to count. *)
let (values_only_move @ total) (k : Bigint.t) (j : Bigint.t) (p : Body_spec.pond) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Body p)), Question_spec.reply (Asked_form.asked (Asked_form.Body (Margin_laws.with_more k j p))) with
      | Some x :: a, Some y :: b -> x <> 0Z || y <> 0Z || (match a with best :: n :: v :: best' :: l -> b === Margin_laws.more k best :: n :: v :: Margin_laws.more j best' :: l | _ -> false) | _ -> false} = Margin_laws.moved_said k j p
(* A part of a line that is cut in two at one of its corners, which is then the last of the one and the first of the other, changes nothing in the answer. *)
let (cut_said @ total) (rim : Land_spec.outline) (lakes : Rivers_spec.lake list)
    (w : {w : Flow_laws.place_of_cut | Asked_form.is_said (Asked_form.Rivers { Rivers_spec.rim; lines = Flow_laws.in_one w; lakes }) && Asked_form.is_said (Asked_form.Rivers { Rivers_spec.rim; lines = Flow_laws.in_two w; lakes })}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers { Rivers_spec.rim; lines = Flow_laws.in_one w; lakes })), Question_spec.reply (Asked_form.asked (Asked_form.Rivers { Rivers_spec.rim; lines = Flow_laws.in_two w; lakes })) with
      | Some x :: a, Some y :: b -> x <> 0Z || y <> 0Z || a === b | _ -> false} = Flow_laws.cut_said rim lakes w
(* The river of a single edge has in the answer the length of native/recharge times its share in all of the outline, in the nearest whole mm. *)
let (one_edge @ total) (rim : Land_spec.outline) (lakes : Rivers_spec.lake list) (name : In_texts__Cell_spec.bag) (p : Area_spec.corner)
    (q : {q : Area_spec.corner | Asked_form.is_said (Asked_form.Rivers { Rivers_spec.rim; lines = [ { Rivers_spec.name; ways = [ [ p; q ] ] } ]; lakes })}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers { Rivers_spec.rim; lines = [ { Rivers_spec.name; ways = [ [ p; q ] ] } ]; lakes })) with
      | Some z :: a -> z <> 0Z || (match a with
        | Some c :: Some i :: Some v :: _ -> Bigint.( <= ) 1Z c && i = 1Z && (match Rivers_plain.from_place (Bigint.add (Bigint.add (Bigint.mul 2Z c) (Rivers_plain.lakes_in lakes)) 1Z) a with
          | _ :: _ :: Some kx :: Some ky :: [] ->
            let s = In_streams__Stream_spec.share (In_streams__Region_spec.edges_of (Rivers_spec.land_region rim)) (Rivers_plain.point_of p) (Rivers_plain.point_of q) in let d : Bigint.t = s.In_streams__Fraction_spec.d in
            Plain.is_nearest (Bigint.mul (In_streams__Stream_spec.length_of kx ky (Rivers_plain.point_of p) (Rivers_plain.point_of q)) s.In_streams__Fraction_spec.n) (Bigint.mul d 1_000Z) v
          | _ -> false)
        | _ -> false)
      | _ -> false} = Flow_laws.one_edge rim lakes name p q
(* The polygon behind the first [i] has in the answer, behind the numbers of the rivers and in its place, the area that native/overlaps gives for all of it and all of the outline. *)
let (one_polygon @ total) (b : {b : Rivers_spec.basin | Asked_form.is_said (Asked_form.Rivers b)}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers b)) with
      | Some z :: a -> z <> 0Z || (match a, Flow_laws.lake_at i b.Rivers_spec.lakes with
        | _, None -> true
        | Some c :: a, Some x -> (match Answer_plain.value_at i (Rivers_plain.from_place (Bigint.mul 2Z c) a) with
          | Some v -> let f = Area_spec.shared Area_spec.Steps (Areas_plain.hundredth ()) x.Rivers_spec.shore b.Rivers_spec.rim in Plain.is_nearest f.Area_spec.n f.Area_spec.d v | None -> false)
        | _ -> false)
      | _ -> false} = Flow_laws.one_polygon b i
(* River [i] of an answer, counted from 0, has the length of the list of all edges of all lines with its name, and the scales are those at the latitude in the answer. *)
let (every_edge_counts @ total) (b : {b : Rivers_spec.basin | Asked_form.is_said (Asked_form.Rivers b)}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers b)) with
      | Some z :: a -> z <> 0Z || (match a with
        | Some c :: r -> (match Rivers_plain.from_place (Bigint.( + ) (Bigint.mul 2Z c) (Rivers_plain.lakes_in b.Rivers_spec.lakes)) r with
          | _ :: Some north :: Some kx :: Some ky :: [] -> Body_plain.are_scales north (Some kx) (Some ky) && (Bigint.( <= ) c i || River_laws.river_said b kx ky i r)
          | _ -> false)
        | _ -> false)
      | _ -> false} = River_laws.every_edge_counts b i
(* native/recharge gets each part, ring and corner of an outline: from what it gets the outline is made again. *)
let (outline_kept @ total) (o : Land_spec.outline) : {u : unit | River_laws.outline_back (Rivers_spec.land_region o) === o} = River_laws.outline_kept o
(* A question of section 6 is refused for one of these reasons, the first that holds, and for no other. *)
let (refused_when @ total) (b : {b : Rivers_spec.basin | Asked_form.is_said (Asked_form.Rivers b)}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers b)) with
      | Some z :: a ->
        let size = Bigint.( < ) 1_000_000Z (Land_spec.many b.Rivers_spec.lines) || Bigint.( < ) 1_000_000Z (Land_spec.many b.Rivers_spec.lakes)
          || Bigint.( < ) 100_000_000Z (Bigint.( + ) (Bigint.( + ) (Land_plain.things_of b.Rivers_spec.rim) (Rivers_plain.things_of_lines b.Rivers_spec.lines)) (Rivers_plain.things_of_lakes b.Rivers_spec.lakes)) || River_laws.name_too_long b.Rivers_spec.lines || River_laws.called_too_long b.Rivers_spec.lakes in
        z = (if size then 12Z else if Rivers_plain.some_line_far b.Rivers_spec.lines || Rivers_plain.some_lake_far b.Rivers_spec.lakes || Land_plain.some_far b.Rivers_spec.rim then 13Z else if Body_plain.has_scales (Handed.land_of b.Rivers_spec.rim) then 0Z else 14Z)
        && (z = 0Z || a === [])
      | _ -> false} = River_laws.refused_when b
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the order of the refusals, the months and the names of the kinds are here.
# So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. The format, handed.ml and the words of the
# laws above have theirs too. older.ml has the words of files in which Bigint is not opened.
cat > $out/words.ml <<'END'
open Bigint
let (rule_plain_refused_as @ total) (argument : bool) (size : bool) (range : bool) (centre : bool) : {ok : unit | Rule_plain.refused_as argument size range centre === (if argument then 11Z else if size then 12Z else if range then 13Z else if centre then 14Z else 0Z)} = Rule_plain.refused_as_def argument size range centre
let (rule_plain_why_refused @ total) (q : Asked_form.question) : {ok : unit | Rule_plain.why_refused q === (match q with
  | Asked_form.Works s -> Rule_plain.refused_as (Works_plain.bad_words s) (Works_plain.too_much s) (Works_plain.out_of_range s) false
  | Asked_form.Body p -> Rule_plain.refused_as (Body_plain.body_words_bad p) (Body_plain.body_too_much p) (Body_plain.body_out_of_range p) (Body_plain.no_centre p)
  | Asked_form.Rivers b -> Rule_plain.refused_as false (Rivers_plain.basin_too_much b) (Rivers_plain.basin_out_of_range b) (Rivers_plain.without_scales b))} = Rule_plain.why_refused_def q
let (rule_plain_figures_right @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.figures_right q a === (match q with Asked_form.Works s -> Works_plain.works_told s a | Asked_form.Body p -> Body_plain.body_told p a | Asked_form.Rivers b -> Rivers_plain.basin_told b a)} = Rule_plain.figures_right_def q a
let (rule_plain_right_for @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (let why = Rule_plain.why_refused q in
  if 0Z < why then Plain.alone a why else match a with [] -> false | z :: a -> (match z with None -> false | Some z -> z = 0Z) && Rule_plain.figures_right q a)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Reading.question_in l with Asked_form.Nothing -> Plain.alone a 2Z | Asked_form.Question q -> Rule_plain.right_for q a)} = Rule_plain.right_def l a
let (works_plain_holds @ total) (p : In_places__Form_spec.corner) (v : int) (l : In_places__Form_spec.line list) : {ok : unit | Works_plain.holds p v l === (match l with [] -> false | h :: r -> Works_plain.holds p v r || (In_places__Shapes_plain.has v h && In_places__Shapes_plain.is_in p (In_places__Shapes_plain.parts_of h)))} = Works_plain.holds_def p v l
let (works_plain_is_lower @ total) (v : int) (h : In_places__Form_spec.line) : {ok : unit | Works_plain.is_lower v h === (match h.In_places__Form_spec.number with None -> false | Some n -> of_int n < of_int v)} = Works_plain.is_lower_def v h
let (works_plain_lower_holds @ total) (p : In_places__Form_spec.corner) (v : int) (l : In_places__Form_spec.line list) : {ok : unit | Works_plain.lower_holds p v l === (match l with [] -> false | h :: r -> Works_plain.lower_holds p v r || (Works_plain.is_lower v h && In_places__Shapes_plain.is_in p (In_places__Shapes_plain.parts_of h)))} = Works_plain.lower_holds_def p v l
let (works_plain_some_holds @ total) (p : In_places__Form_spec.corner) (l : In_places__Form_spec.line list) : {ok : unit | Works_plain.some_holds p l === (match l with [] -> false | h :: r -> Works_plain.some_holds p r || In_places__Shapes_plain.is_in p (In_places__Shapes_plain.parts_of h))} = Works_plain.some_holds_def p l
let (works_plain_is_for @ total) (shared : t) (l : In_places__Form_spec.line list) (v : int) (w : Works_spec.work) : {ok : unit | Works_plain.is_for shared l v w === (match w.Works_spec.where with None -> false | Some c -> Works_plain.holds (Handed.corner_of c) v l && (shared = 1Z || not (Works_plain.lower_holds (Handed.corner_of c) v l)))} = Works_plain.is_for_def shared l v w
let (works_plain_is_nowhere @ total) (l : In_places__Form_spec.line list) (w : Works_spec.work) : {ok : unit | Works_plain.is_nowhere l w === (match w.Works_spec.where with None -> true | Some c -> not (Works_plain.some_holds (Handed.corner_of c) l))} = Works_plain.is_nowhere_def l w
let (works_plain_signs_of @ total) (l : t list) : {ok : unit | Works_plain.signs_of l === (match l with [] -> [] | c :: r -> Some c :: Works_plain.signs_of r)} = Works_plain.signs_of_def l
let (works_plain_text_words @ total) (b : In_texts__Cell_spec.bag) : {ok : unit | Works_plain.text_words b === (match b with In_texts__Cell_spec.Blank -> [ Some (-1_000_000_000_000Z) ] | In_texts__Cell_spec.Full l -> Some (Land_spec.many l) :: Works_plain.signs_of l)} = Works_plain.text_words_def b
let (works_plain_is_dated @ total) (w : Works_spec.work) : {ok : unit | Works_plain.is_dated w === (In_texts__Plain_texts.why_year (Works_plain.text_words w.Works_spec.stamp) 0Z = 0Z)} = Works_plain.is_dated_def w
let (works_plain_year_said @ total) (w : Works_spec.work) : {ok : unit | Works_plain.year_said w === ((In_texts__Plain_texts.stamp_day (Works_plain.text_words w.Works_spec.stamp) 0Z).In_texts__Plain.year)} = Works_plain.year_said_def w
let (works_plain_kind_said @ total) (w : Works_spec.work) : {ok : unit | Works_plain.kind_said w === (In_texts__Plain_texts.work_kind (Works_plain.text_words w.Works_spec.sort) 0Z 1Z)} = Works_plain.kind_said_def w
let (works_plain_stands_in @ total) (unknown : t) (k : t) (c : t) : {ok : unit | Works_plain.stands_in unknown k c === (if k = 0Z then (unknown = 0Z && c = 0Z) || (unknown = 1Z && c = 7Z) else c = k)} = Works_plain.stands_in_def unknown k c
let (works_plain_works_of @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (v : int) (year : t) (c : t) (m : Works_spec.work list) : {ok : unit | Works_plain.works_of q l v year c m === (match m with [] -> 0Z | w :: r -> Works_plain.works_of q l v year c r + (if Works_plain.is_dated w && Works_plain.year_said w = year && Works_plain.stands_in q.Works_spec.unknown (Works_plain.kind_said w) c && Works_plain.is_for q.Works_spec.shared l v w then 1Z else 0Z))} = Works_plain.works_of_def q l v year c m
let (works_plain_in_time @ total) (q : Works_spec.jobs) (w : Works_spec.work) : {ok : unit | Works_plain.in_time q w === (Works_plain.is_dated w && q.Works_spec.from <= Works_plain.year_said w && Works_plain.year_said w <= q.Works_spec.upto)} = Works_plain.in_time_def q w
let (works_plain_is_dropped @ total) (q : Works_spec.jobs) (w : Works_spec.work) : {ok : unit | Works_plain.is_dropped q w === (Works_plain.kind_said w = 0Z && q.Works_spec.unknown = 2Z)} = Works_plain.is_dropped_def q w
let (works_plain_is_case @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (f : t) (w : Works_spec.work) : {ok : unit | Works_plain.is_case q l f w === (if f = 0Z then not (Works_plain.is_dated w) else if f = 1Z then Works_plain.is_dated w && not (Works_plain.in_time q w) else if f = 2Z then Works_plain.in_time q w && Works_plain.is_dropped q w
  else Works_plain.in_time q w && not (Works_plain.is_dropped q w) && (if f = 3Z then Works_plain.is_nowhere l w else not (Works_plain.is_nowhere l w)))} = Works_plain.is_case_def q l f w
let (works_plain_how_many @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (f : t) (m : Works_spec.work list) : {ok : unit | Works_plain.how_many q l f m === (match m with [] -> 0Z | w :: r -> Works_plain.how_many q l f r + (if Works_plain.is_case q l f w then 1Z else 0Z))} = Works_plain.how_many_def q l f m
let (works_plain_without_place @ total) (m : Works_spec.work list) : {ok : unit | Works_plain.without_place m === (match m with [] -> 0Z | w :: r -> Works_plain.without_place r + (match w.Works_spec.where with None -> 1Z | Some _ -> 0Z))} = Works_plain.without_place_def m
let (works_plain_kinds_told @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (v : int) (year : t) (c : t) (sum : t) (a : t option list) : {ok : unit | Works_plain.kinds_told q l v year c sum a === (if 8Z <= c then Works_plain.Fine (sum, a) else match a with [] -> Works_plain.Wrong | x :: a -> (match x with None -> Works_plain.Wrong | Some n -> if n = Works_plain.works_of q l v year c q.Works_spec.works then Works_plain.kinds_told q l v year (c + 1Z) (sum + n) a else Works_plain.Wrong))} = Works_plain.kinds_told_def q l v year c sum a
let (works_plain_years_told @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (v : int) (year : t) (sum : t) (a : t option list) : {ok : unit | Works_plain.years_told q l v year sum a === (if q.Works_spec.upto < year then Works_plain.Fine (sum, a) else match Works_plain.kinds_told q l v year 0Z sum a with Works_plain.Wrong -> Works_plain.Wrong | Works_plain.Fine (sum, a) -> Works_plain.years_told q l v (year + 1Z) sum a)} = Works_plain.years_told_def q l v year sum a
let (works_plain_ends_told @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (a : t option list) : {ok : unit | Works_plain.ends_told q l a === (match a with
  | u :: o :: d :: n :: c :: p :: [] -> Villages_plain.is_value u (Works_plain.how_many q l 0Z q.Works_spec.works) && Villages_plain.is_value o (Works_plain.how_many q l 1Z q.Works_spec.works) && Villages_plain.is_value d (Works_plain.how_many q l 2Z q.Works_spec.works)
  && Villages_plain.is_value n (Works_plain.how_many q l 3Z q.Works_spec.works) && Villages_plain.is_value c (Works_plain.how_many q l 4Z q.Works_spec.works) && Villages_plain.is_value p (Works_plain.without_place q.Works_spec.works)
  | _ -> false)} = Works_plain.ends_told_def q l a
let (works_plain_areas_told @ total) (q : Works_spec.jobs) (l : In_places__Form_spec.line list) (low : int) (k : t) (a : t option list) : {ok : unit | Works_plain.areas_told q l low k a === (match In_places__Shapes_plain.after low l with
  | None -> k = 0Z && Works_plain.ends_told q l a
  | Some v ->
  (match a with [] -> false | n :: a ->
  Villages_plain.is_value n (of_int v)
  && (match Works_plain.years_told q l v q.Works_spec.from 0Z a with
  | Works_plain.Wrong -> false
  | Works_plain.Fine (sum, a) -> (match a with total :: few :: a -> Villages_plain.is_value total sum && Villages_plain.is_value few (if q.Works_spec.enough <= sum then 0Z else 1Z) && Works_plain.areas_told q l v (k - 1Z) a | _ -> false))))} = Works_plain.areas_told_def q l low k a
let (works_plain_works_told @ total) (q : Works_spec.jobs) (a : t option list) : {ok : unit | Works_plain.works_told q a === (match a with [] -> false | k :: a -> (match k with None -> false | Some k -> Works_plain.areas_told q (Handed.lines_of q.Works_spec.areas) 0 k a))} = Works_plain.works_told_def q a
let (works_plain_bad_words @ total) (q : Works_spec.jobs) : {ok : unit | Works_plain.bad_words q === (Plain.outside 1_900Z q.Works_spec.from q.Works_spec.upto || Plain.outside q.Works_spec.from q.Works_spec.upto 2_200Z || 100Z < q.Works_spec.upto - q.Works_spec.from + 1Z || Plain.outside 0Z q.Works_spec.unknown 2Z || Plain.outside 0Z q.Works_spec.shared 1Z || Plain.outside 0Z q.Works_spec.enough 1_000_000Z)} = Works_plain.bad_words_def q
let (works_plain_how_many_works @ total) (m : Works_spec.work list) : {ok : unit | Works_plain.how_many_works m === (match m with [] -> 0Z | _ :: r -> Works_plain.how_many_works r + 1Z)} = Works_plain.how_many_works_def m
let (works_plain_signs_in @ total) (l : t list) : {ok : unit | Works_plain.signs_in l === (match l with [] -> 0Z | _ :: r -> Works_plain.signs_in r + 1Z)} = Works_plain.signs_in_def l
let (works_plain_is_long @ total) (b : In_texts__Cell_spec.bag) : {ok : unit | Works_plain.is_long b === (match b with In_texts__Cell_spec.Blank -> false | In_texts__Cell_spec.Full l -> 1_000Z < Works_plain.signs_in l)} = Works_plain.is_long_def b
let (works_plain_some_long @ total) (m : Works_spec.work list) : {ok : unit | Works_plain.some_long m === (match m with [] -> false | w :: r -> Works_plain.some_long r || Works_plain.is_long w.Works_spec.stamp || Works_plain.is_long w.Works_spec.sort)} = Works_plain.some_long_def m
let (works_plain_too_much @ total) (q : Works_spec.jobs) : {ok : unit | Works_plain.too_much q === (10_000_000Z < Villages_plain.how_many_sheds q.Works_spec.areas || 1_000_000Z < Works_plain.how_many_works q.Works_spec.works || 100_000_000Z < Villages_plain.things_of_sheds q.Works_spec.areas || Works_plain.some_long q.Works_spec.works)} = Works_plain.too_much_def q
let (works_plain_work_outside @ total) (m : Works_spec.work list) : {ok : unit | Works_plain.work_outside m === (match m with [] -> false | w :: r -> Works_plain.work_outside r || (match w.Works_spec.where with None -> false | Some c -> Land_plain.is_far c))} = Works_plain.work_outside_def m
let (works_plain_out_of_range @ total) (q : Works_spec.jobs) : {ok : unit | Works_plain.out_of_range q === (Villages_plain.shed_outside q.Works_spec.areas || Works_plain.work_outside q.Works_spec.works)} = Works_plain.out_of_range_def q
let (body_plain_corners_in @ total) (r : In_places__Form_spec.corner list) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.corners_in r l === (match r with [] -> l | c :: s -> c :: Body_plain.corners_in s l)} = Body_plain.corners_in_def r l
let (body_plain_corners_in_part @ total) (p : In_places__Form_spec.corner list list) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.corners_in_part p l === (match p with [] -> l | r :: s -> Body_plain.corners_in r (Body_plain.corners_in_part s l))} = Body_plain.corners_in_part_def p l
let (body_plain_all_corners @ total) (o : In_places__Form_spec.outline) : {ok : unit | Body_plain.all_corners o === (match o with [] -> [] | p :: s -> Body_plain.corners_in_part p (Body_plain.all_corners s))} = Body_plain.all_corners_def o
let (body_plain_is_beyond @ total) (c : In_places__Form_spec.corner) (d : In_places__Form_spec.corner) : {ok : unit | Body_plain.is_beyond c d === (of_int c.In_places__Form_spec.x + 2_000_000_000_000_000Z < of_int d.In_places__Form_spec.x || of_int c.In_places__Form_spec.y + 2_000_000_000_000_000Z < of_int d.In_places__Form_spec.y)} = Body_plain.is_beyond_def c d
let (body_plain_one_beyond @ total) (c : In_places__Form_spec.corner) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.one_beyond c l === (match l with [] -> false | d :: s -> Body_plain.one_beyond c s || Body_plain.is_beyond c d)} = Body_plain.one_beyond_def c l
let (body_plain_some_beyond @ total) (k : In_places__Form_spec.corner list) (l : In_places__Form_spec.corner list) : {ok : unit | Body_plain.some_beyond k l === (match k with [] -> false | c :: s -> Body_plain.some_beyond s l || Body_plain.one_beyond c l)} = Body_plain.some_beyond_def k l
let (body_plain_middle @ total) (o : In_places__Form_spec.outline) (axis : t) : {ok : unit | Body_plain.middle o axis === (Real_spec.nearest (1_000_000_000Z * Villages_plain.land_total axis o) (3Z * Villages_plain.land_total 0Z o * 1_000_000_000_000_000Z))} = Body_plain.middle_def o axis
let (body_plain_has_scales @ total) (o : In_places__Form_spec.outline) : {ok : unit | Body_plain.has_scales o === (0Z < Villages_plain.land_total 0Z o && not (Plain.outside (-180_000_000_000Z) (Body_plain.middle o 1Z) 180_000_000_000Z) && not (Plain.outside (-60_000_000_000Z) (Body_plain.middle o 2Z) 60_000_000_000Z)
  && not (let l = Body_plain.all_corners o in Body_plain.some_beyond l l))} = Body_plain.has_scales_def o
let (body_plain_are_scales @ total) (y : t) (kx : t option) (ky : t option) : {ok : unit | Body_plain.are_scales y kx ky === (let r = Body_plain.whole_root (Real_spec.shrink y * Real_spec.one ()) in
  match kx, ky with Some kx, Some ky -> Plain.is_nearest (Real_spec.east_above y) (Real_spec.east_below r) kx && Plain.is_nearest (Real_spec.north_above ()) (Real_spec.north_below y r) ky | _ -> false)} = Body_plain.are_scales_def y kx ky
let (body_plain_with_margin @ total) (p : Body_spec.pond) (kx : t) (ky : t) (g : t) : {ok : unit | Body_plain.with_margin p kx ky g === ({ In_shapes__Map_spec.kx; ky; size = 0Z; In_shapes__Map_spec.grow = g; In_shapes__Map_spec.small = 1Z; take = (if p.Body_spec.touched = 1Z then In_shapes__Map_spec.Touched else In_shapes__Map_spec.Centre) })} = Body_plain.with_margin_def p kx ky g
let (body_plain_is_map @ total) (b : In_shapes__Map_spec.body) (o : In_shapes__Shape_spec.outline) (m : In_shapes__Map_spec.map) (best : t option) (taken : t option) (known : t option) : {ok : unit | Body_plain.is_map b o m best taken known === (let l = In_shapes__Plain_maps.taken_values b o m 0Z m.In_shapes__Map_spec.rows in let k = In_shapes__Plain_maps.known_ones l in
  (match In_shapes__Plain_maps.greatest k, best with None, None -> true | Some v, Some w -> v = w | _ -> false) && Villages_plain.is_value taken (In_shapes__Plain.amount l) && Villages_plain.is_value known (In_shapes__Plain.amount k))} = Body_plain.is_map_def b o m best taken known
let (body_plain_body_told @ total) (p : Body_spec.pond) (a : t option list) : {ok : unit | Body_plain.body_told p a === (match a with
  | best :: taken :: known :: best' :: taken' :: known' :: area :: g :: east :: north :: kx :: ky :: [] ->
  let l = Handed.land_of p.Body_spec.land_ in let o = Body_spec.shape_land p.Body_spec.land_ in
  Villages_plain.near_to l 1Z east && Villages_plain.near_to l 2Z north && Body_plain.are_scales (Body_plain.middle l 2Z) kx ky
  && (match area, g, kx, ky with
  | Some area, Some g, Some kx, Some ky ->
  let f = In_shapes__Cell_spec.area_sum In_shapes__Shape_spec.Odd None (In_shapes__Cell_spec.cells_of o) in
  let n = kx * ky * f.In_shapes__Cell_spec.n in let d = 100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes__Cell_spec.d in
  Plain.is_nearest n d area && g = (if n < p.Body_spec.small_ * d then p.Body_spec.grow else 0Z)
  && Body_plain.is_map (Body_plain.with_margin p kx ky g) o p.Body_spec.order best taken known && Body_plain.is_map (Body_plain.with_margin p kx ky g) o p.Body_spec.catchment best' taken' known'
  | _ -> false)
  | _ -> false)} = Body_plain.body_told_def p a
let (body_plain_body_words_bad @ total) (p : Body_spec.pond) : {ok : unit | Body_plain.body_words_bad p === (Plain.outside 0Z p.Body_spec.grow 1_000_000Z || Plain.outside 0Z p.Body_spec.small_ 100_000_000_000_000_000Z || Plain.outside 0Z p.Body_spec.touched 1Z)} = Body_plain.body_words_bad_def p
let (body_plain_long @ total) (r : t option list) : {ok : unit | Body_plain.long r === (match r with [] -> 0Z | _ :: s -> Body_plain.long s + 1Z)} = Body_plain.long_def r
let (body_plain_all_pixels @ total) (l : t option list list) : {ok : unit | Body_plain.all_pixels l === (match l with [] -> 0Z | r :: s -> Body_plain.all_pixels s + Body_plain.long r)} = Body_plain.all_pixels_def l
let (body_plain_is_ragged @ total) (l : t option list list) : {ok : unit | Body_plain.is_ragged l === (match l with [] -> false | r :: s -> Body_plain.is_ragged s || (match s with [] -> false | q :: _ -> Body_plain.long q <> Body_plain.long r))} = Body_plain.is_ragged_def l
let (body_plain_body_too_much @ total) (p : Body_spec.pond) : {ok : unit | Body_plain.body_too_much p === (100_000_000Z < Land_plain.things_of p.Body_spec.land_ || 1_000_000_000Z < Body_plain.all_pixels p.Body_spec.order.In_shapes__Map_spec.rows + Body_plain.all_pixels p.Body_spec.catchment.In_shapes__Map_spec.rows
  || Body_plain.is_ragged p.Body_spec.order.In_shapes__Map_spec.rows || Body_plain.is_ragged p.Body_spec.catchment.In_shapes__Map_spec.rows)} = Body_plain.body_too_much_def p
let (body_plain_value_far @ total) (r : t option list) : {ok : unit | Body_plain.value_far r === (match r with [] -> false | v :: s -> Body_plain.value_far s || (match v with None -> false | Some v -> Plain.outside (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z))} = Body_plain.value_far_def r
let (body_plain_some_value_far @ total) (l : t option list list) : {ok : unit | Body_plain.some_value_far l === (match l with [] -> false | r :: s -> Body_plain.some_value_far s || Body_plain.value_far r)} = Body_plain.some_value_far_def l
let (body_plain_map_far @ total) (m : In_shapes__Map_spec.map) : {ok : unit | Body_plain.map_far m === (Land_plain.is_far { Area_spec.x = m.In_shapes__Map_spec.x0; y = m.In_shapes__Map_spec.y0 } || Plain.outside 1Z m.In_shapes__Map_spec.dx 1_000_000_000_000_000Z || Plain.outside 1Z m.In_shapes__Map_spec.dy 1_000_000_000_000_000Z
  || Body_plain.some_value_far m.In_shapes__Map_spec.rows)} = Body_plain.map_far_def m
let (body_plain_body_out_of_range @ total) (p : Body_spec.pond) : {ok : unit | Body_plain.body_out_of_range p === (Land_plain.some_far p.Body_spec.land_ || Body_plain.map_far p.Body_spec.order || Body_plain.map_far p.Body_spec.catchment)} = Body_plain.body_out_of_range_def p
let (body_plain_no_centre @ total) (p : Body_spec.pond) : {ok : unit | Body_plain.no_centre p === (not (Body_plain.has_scales (Handed.land_of p.Body_spec.land_)))} = Body_plain.no_centre_def p
let (answer_plain_behind @ total) (n : t) (a : t option list) : {ok : unit | Answer_plain.behind n a === (if n <= 0Z then a else match a with [] -> [] | _ :: r -> Answer_plain.behind (n - 1Z) r)} = Answer_plain.behind_def n a
let (answer_plain_value_at @ total) (n : t) (a : t option list) : {ok : unit | Answer_plain.value_at n a === (match Answer_plain.behind n a with [] -> None | v :: _ -> v)} = Answer_plain.value_at_def n a
let (answer_plain_width @ total) (q : Works_spec.jobs) : {ok : unit | Answer_plain.width q === (8Z * (q.Works_spec.upto - q.Works_spec.from + 1Z))} = Answer_plain.width_def q
let (answer_plain_row_of @ total) (w : t) (k : t) (v : int) (a : t option list) : {ok : unit | Answer_plain.row_of w k v a === (if k <= 0Z then None else match a with [] -> None | n :: r -> if (match n with None -> false | Some n -> n = of_int v) then Some r else Answer_plain.row_of w (k - 1Z) v (Answer_plain.behind (w + 2Z) r))} = Answer_plain.row_of_def w k v a
let (answer_plain_row @ total) (q : Works_spec.jobs) (v : int) (a : t option list) : {ok : unit | Answer_plain.row q v a === (match a with [] -> None | k :: r -> (match k with None -> None | Some k -> Answer_plain.row_of (Answer_plain.width q) k v r))} = Answer_plain.row_def q v a
let (answer_plain_is_there @ total) (q : Works_spec.jobs) (v : int) (a : t option list) : {ok : unit | Answer_plain.is_there q v a === (match Answer_plain.row q v a with None -> false | Some _ -> true)} = Answer_plain.is_there_def q v a
let (answer_plain_in_row @ total) (q : Works_spec.jobs) (v : int) (n : t) (a : t option list) : {ok : unit | Answer_plain.in_row q v n a === (match Answer_plain.row q v a with None -> None | Some r -> Answer_plain.value_at n r)} = Answer_plain.in_row_def q v n a
let (answer_plain_count_said @ total) (q : Works_spec.jobs) (v : int) (year : t) (kind : t) (a : t option list) : {ok : unit | Answer_plain.count_said q v year kind a === (Answer_plain.in_row q v (8Z * (year - q.Works_spec.from) + kind) a)} = Answer_plain.count_said_def q v year kind a
let (answer_plain_total_said @ total) (q : Works_spec.jobs) (v : int) (a : t option list) : {ok : unit | Answer_plain.total_said q v a === (Answer_plain.in_row q v (Answer_plain.width q) a)} = Answer_plain.total_said_def q v a
let (answer_plain_low_said @ total) (q : Works_spec.jobs) (v : int) (a : t option list) : {ok : unit | Answer_plain.low_said q v a === (Answer_plain.in_row q v (Answer_plain.width q + 1Z) a)} = Answer_plain.low_said_def q v a
let (answer_plain_totals_of @ total) (w : t) (k : t) (a : t option list) : {ok : unit | Answer_plain.totals_of w k a === (if k <= 0Z then 0Z else match a with [] -> 0Z | _ :: r -> (match Answer_plain.value_at w r with None -> 0Z | Some n -> n) + Answer_plain.totals_of w (k - 1Z) (Answer_plain.behind (w + 2Z) r))} = Answer_plain.totals_of_def w k a
let (answer_plain_totals @ total) (q : Works_spec.jobs) (a : t option list) : {ok : unit | Answer_plain.totals q a === (match a with [] -> 0Z | k :: r -> (match k with None -> 0Z | Some k -> Answer_plain.totals_of (Answer_plain.width q) k r))} = Answer_plain.totals_def q a
let (answer_plain_works_said @ total) (q : Works_spec.jobs) (i : t) (a : t option list) : {ok : unit | Answer_plain.works_said q i a === (match a with [] -> None | k :: r -> (match k with None -> None | Some k -> Answer_plain.value_at ((Answer_plain.width q + 3Z) * k + i) r))} = Answer_plain.works_said_def q i a
let (answer_plain_both @ total) (a : Works_spec.work list) (b : Works_spec.work list) : {ok : unit | Answer_plain.both a b === (match a with [] -> b | w :: r -> w :: Answer_plain.both r b)} = Answer_plain.both_def a b
let (answer_plain_with_works @ total) (q : Works_spec.jobs) (m : Works_spec.work list) : {ok : unit | Answer_plain.with_works q m === ({ Works_spec.from = q.Works_spec.from; Works_spec.upto = q.Works_spec.upto; Works_spec.unknown = q.Works_spec.unknown; Works_spec.shared = q.Works_spec.shared; Works_spec.enough = q.Works_spec.enough; Works_spec.areas = q.Works_spec.areas; Works_spec.works = m })} = Answer_plain.with_works_def q m
let (answer_plain_with_unknown @ total) (q : Works_spec.jobs) (u : t) : {ok : unit | Answer_plain.with_unknown q u === ({ Works_spec.from = q.Works_spec.from; Works_spec.upto = q.Works_spec.upto; Works_spec.unknown = u; Works_spec.shared = q.Works_spec.shared; Works_spec.enough = q.Works_spec.enough; Works_spec.areas = q.Works_spec.areas; Works_spec.works = q.Works_spec.works })} = Answer_plain.with_unknown_def q u
let (answer_plain_with_areas @ total) (q : Works_spec.jobs) (l : Land_spec.shed list) : {ok : unit | Answer_plain.with_areas q l === ({ Works_spec.from = q.Works_spec.from; Works_spec.upto = q.Works_spec.upto; Works_spec.unknown = q.Works_spec.unknown; Works_spec.shared = q.Works_spec.shared; Works_spec.enough = q.Works_spec.enough; Works_spec.areas = l; Works_spec.works = q.Works_spec.works })} = Answer_plain.with_areas_def q l
let (answer_plain_with_line @ total) (i : t) (h : Land_spec.shed) (l : Land_spec.shed list) : {ok : unit | Answer_plain.with_line i h l === (if i <= 0Z then h :: l else match l with [] -> [ h ] | g :: r -> g :: Answer_plain.with_line (i - 1Z) h r)} = Answer_plain.with_line_def i h l
let (answer_plain_swapped @ total) (i : t) (m : Works_spec.work list) : {ok : unit | Answer_plain.swapped i m === (match m with [] -> [] | a :: r -> if i <= 0Z then (match r with [] -> m | b :: s -> b :: a :: s) else a :: Answer_plain.swapped (i - 1Z) r)} = Answer_plain.swapped_def i m
let (answer_plain_sum_of @ total) (a : t option) (b : t option) : {ok : unit | Answer_plain.sum_of a b === (match a, b with Some a, Some b -> Some (a + b) | _ -> None)} = Answer_plain.sum_of_def a b
let (rivers_plain_signs_onto @ total) (l : t list) (rest : t option list) : {ok : unit | Rivers_plain.signs_onto l rest === (match l with [] -> rest | c :: r -> Some c :: Rivers_plain.signs_onto r rest)} = Rivers_plain.signs_onto_def l rest
let (rivers_plain_text_onto @ total) (b : In_texts__Cell_spec.bag) (rest : t option list) : {ok : unit | Rivers_plain.text_onto b rest === (match b with In_texts__Cell_spec.Blank -> Some (-1_000_000_000_000Z) :: rest | In_texts__Cell_spec.Full l -> Some (Land_spec.many l) :: Rivers_plain.signs_onto l rest)} = Rivers_plain.text_onto_def b rest
let (rivers_plain_compared @ total) (a : In_texts__Cell_spec.bag) (b : In_texts__Cell_spec.bag) : {ok : unit | Rivers_plain.compared a b === (let l = Rivers_plain.text_onto a (Rivers_plain.text_onto b []) in In_texts__Plain_texts.names_compared l 0Z (In_texts__Plain.behind_bag l 0Z))} = Rivers_plain.compared_def a b
let (rivers_plain_none @ total) (u : unit) : {ok : unit | Rivers_plain.none () === ({ Rivers_plain.up = 0Z; Rivers_plain.down = 1Z })} = Rivers_plain.none_def ()
let (rivers_plain_together @ total) (f : Rivers_plain.exact) (g : Rivers_plain.exact) : {ok : unit | Rivers_plain.together f g === ({ Rivers_plain.up = f.Rivers_plain.up * g.Rivers_plain.down + g.Rivers_plain.up * f.Rivers_plain.down; Rivers_plain.down = f.Rivers_plain.down * g.Rivers_plain.down })} = Rivers_plain.together_def f g
let (rivers_plain_point_of @ total) (c : Area_spec.corner) : {ok : unit | Rivers_plain.point_of c === ({ In_streams__Region_spec.x = c.Area_spec.x; y = c.Area_spec.y })} = Rivers_plain.point_of_def c
let (rivers_plain_edge_length @ total) (o : Land_spec.outline) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : {ok : unit | Rivers_plain.edge_length o kx ky a b === (let s = In_streams__Stream_spec.share (In_streams__Region_spec.edges_of (Rivers_spec.land_region o)) (Rivers_plain.point_of a) (Rivers_plain.point_of b) in
  { Rivers_plain.up = In_streams__Stream_spec.length_of kx ky (Rivers_plain.point_of a) (Rivers_plain.point_of b) * s.In_streams__Fraction_spec.n; Rivers_plain.down = s.In_streams__Fraction_spec.d })} = Rivers_plain.edge_length_def o kx ky a b
let (rivers_plain_way_length @ total) (o : Land_spec.outline) (kx : t) (ky : t) (r : Land_spec.ring) : {ok : unit | Rivers_plain.way_length o kx ky r === (match r with [] -> Rivers_plain.none () | a :: s -> Rivers_plain.together (Rivers_plain.way_length o kx ky s) (match s with [] -> Rivers_plain.none () | b :: _ -> Rivers_plain.edge_length o kx ky a b))} = Rivers_plain.way_length_def o kx ky r
let (rivers_plain_ways_length @ total) (o : Land_spec.outline) (kx : t) (ky : t) (p : Land_spec.ring list) : {ok : unit | Rivers_plain.ways_length o kx ky p === (match p with [] -> Rivers_plain.none () | r :: s -> Rivers_plain.together (Rivers_plain.ways_length o kx ky s) (Rivers_plain.way_length o kx ky r))} = Rivers_plain.ways_length_def o kx ky p
let (rivers_plain_named_length @ total) (o : Land_spec.outline) (kx : t) (ky : t) (name : In_texts__Cell_spec.bag) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.named_length o kx ky name l === (match l with [] -> Rivers_plain.none () | x :: r -> if Rivers_plain.compared x.Rivers_spec.name name = 0Z then Rivers_plain.together (Rivers_plain.named_length o kx ky name r) (Rivers_plain.ways_length o kx ky x.Rivers_spec.ways) else Rivers_plain.named_length o kx ky name r)} = Rivers_plain.named_length_def o kx ky name l
let (rivers_plain_line_at @ total) (i : t) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.line_at i l === (match l with [] -> None | x :: r -> if i = 1Z then Some x else Rivers_plain.line_at (i - 1Z) r)} = Rivers_plain.line_at_def i l
let (rivers_plain_first_named @ total) (name : In_texts__Cell_spec.bag) (i : t) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.first_named name i l === (match l with [] -> 0Z | x :: r -> if Rivers_plain.compared x.Rivers_spec.name name = 0Z then i else Rivers_plain.first_named name (i + 1Z) r)} = Rivers_plain.first_named_def name i l
let (rivers_plain_rivers_told @ total) (q : Rivers_spec.basin) (kx : t) (ky : t) (c : t) (before : Rivers_spec.line option) (a : t option list) : {ok : unit | Rivers_plain.rivers_told q kx ky c before a === (if c <= 0Z then true
  else
  match a with
  | Some i :: Some v :: a ->
  (match Rivers_plain.line_at i q.Rivers_spec.lines with
  | None -> false
  | Some x ->
  i = Rivers_plain.first_named x.Rivers_spec.name 1Z q.Rivers_spec.lines && (match before with None -> true | Some w -> Rivers_plain.compared w.Rivers_spec.name x.Rivers_spec.name < 0Z)
  && (let f = Rivers_plain.named_length q.Rivers_spec.rim kx ky x.Rivers_spec.name q.Rivers_spec.lines in Plain.is_nearest f.Rivers_plain.up (f.Rivers_plain.down * 1_000Z) v) && Rivers_plain.rivers_told q kx ky (c - 1Z) (Some x) a)
  | _ -> false)} = Rivers_plain.rivers_told_def q kx ky c before a
let (rivers_plain_has_river @ total) (q : Rivers_spec.basin) (c : t) (a : t option list) (name : In_texts__Cell_spec.bag) : {ok : unit | Rivers_plain.has_river q c a name === (if c <= 0Z then false else match a with Some i :: _ :: a -> (match Rivers_plain.line_at i q.Rivers_spec.lines with None -> false | Some x -> Rivers_plain.compared x.Rivers_spec.name name = 0Z) || Rivers_plain.has_river q (c - 1Z) a name | _ -> false)} = Rivers_plain.has_river_def q c a name
let (rivers_plain_all_have_rivers @ total) (q : Rivers_spec.basin) (c : t) (a : t option list) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.all_have_rivers q c a l === (match l with [] -> true | x :: r -> Rivers_plain.all_have_rivers q c a r && Rivers_plain.has_river q c a x.Rivers_spec.name)} = Rivers_plain.all_have_rivers_def q c a l
let (rivers_plain_lakes_told @ total) (o : Land_spec.outline) (l : Rivers_spec.lake list) (a : t option list) : {ok : unit | Rivers_plain.lakes_told o l a === (match l with
  | [] -> true
  | x :: r -> (match a with Some v :: a -> (let f = Area_spec.shared Area_spec.Steps (Areas_plain.hundredth ()) x.Rivers_spec.shore o in Plain.is_nearest f.Area_spec.n f.Area_spec.d v) && Rivers_plain.lakes_told o r a | _ -> false))} = Rivers_plain.lakes_told_def o l a
let (rivers_plain_from_place @ total) (n : t) (a : t option list) : {ok : unit | Rivers_plain.from_place n a === (if n <= 0Z then a else match a with [] -> [] | _ :: r -> Rivers_plain.from_place (n - 1Z) r)} = Rivers_plain.from_place_def n a
let (rivers_plain_lines_in @ total) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.lines_in l === (match l with [] -> 0Z | _ :: r -> Rivers_plain.lines_in r + 1Z)} = Rivers_plain.lines_in_def l
let (rivers_plain_lakes_in @ total) (l : Rivers_spec.lake list) : {ok : unit | Rivers_plain.lakes_in l === (match l with [] -> 0Z | _ :: r -> Rivers_plain.lakes_in r + 1Z)} = Rivers_plain.lakes_in_def l
let (rivers_plain_basin_told @ total) (q : Rivers_spec.basin) (a : t option list) : {ok : unit | Rivers_plain.basin_told q a === (match a with
  | Some c :: a ->
  0Z <= c
  && (let o = Handed.land_of q.Rivers_spec.rim in
  match Rivers_plain.from_place (2Z * c + Rivers_plain.lakes_in q.Rivers_spec.lakes) a with
  | east :: north :: Some kx :: Some ky :: [] ->
  Villages_plain.near_to o 1Z east && Villages_plain.near_to o 2Z north && Body_plain.are_scales (Body_plain.middle o 2Z) (Some kx) (Some ky)
  && Rivers_plain.rivers_told q kx ky c None a && Rivers_plain.all_have_rivers q c a q.Rivers_spec.lines && Rivers_plain.lakes_told q.Rivers_spec.rim q.Rivers_spec.lakes (Rivers_plain.from_place (2Z * c) a)
  | _ -> false)
  | _ -> false)} = Rivers_plain.basin_told_def q a
let (rivers_plain_name_long @ total) (b : In_texts__Cell_spec.bag) : {ok : unit | Rivers_plain.name_long b === (match b with In_texts__Cell_spec.Blank -> false | In_texts__Cell_spec.Full s -> 1_000Z < Land_spec.many s)} = Rivers_plain.name_long_def b
let (rivers_plain_things_of_ways @ total) (p : Land_spec.ring list) : {ok : unit | Rivers_plain.things_of_ways p === (match p with [] -> 0Z | r :: s -> Rivers_plain.things_of_ways s + 1Z + Land_plain.corners_of r)} = Rivers_plain.things_of_ways_def p
let (rivers_plain_things_of_lines @ total) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.things_of_lines l === (match l with [] -> 0Z | x :: r -> Rivers_plain.things_of_lines r + Rivers_plain.things_of_ways x.Rivers_spec.ways)} = Rivers_plain.things_of_lines_def l
let (rivers_plain_things_of_lakes @ total) (l : Rivers_spec.lake list) : {ok : unit | Rivers_plain.things_of_lakes l === (match l with [] -> 0Z | x :: r -> Rivers_plain.things_of_lakes r + Land_plain.things_of x.Rivers_spec.shore)} = Rivers_plain.things_of_lakes_def l
let (rivers_plain_some_line_long @ total) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.some_line_long l === (match l with [] -> false | x :: r -> Rivers_plain.some_line_long r || Rivers_plain.name_long x.Rivers_spec.name)} = Rivers_plain.some_line_long_def l
let (rivers_plain_some_lake_long @ total) (l : Rivers_spec.lake list) : {ok : unit | Rivers_plain.some_lake_long l === (match l with [] -> false | x :: r -> Rivers_plain.some_lake_long r || Rivers_plain.name_long x.Rivers_spec.called)} = Rivers_plain.some_lake_long_def l
let (rivers_plain_basin_too_much @ total) (q : Rivers_spec.basin) : {ok : unit | Rivers_plain.basin_too_much q === (1_000_000Z < Rivers_plain.lines_in q.Rivers_spec.lines || 1_000_000Z < Rivers_plain.lakes_in q.Rivers_spec.lakes || 100_000_000Z < Land_plain.things_of q.Rivers_spec.rim + Rivers_plain.things_of_lines q.Rivers_spec.lines + Rivers_plain.things_of_lakes q.Rivers_spec.lakes || Rivers_plain.some_line_long q.Rivers_spec.lines || Rivers_plain.some_lake_long q.Rivers_spec.lakes)} = Rivers_plain.basin_too_much_def q
let (rivers_plain_some_line_far @ total) (l : Rivers_spec.line list) : {ok : unit | Rivers_plain.some_line_far l === (match l with [] -> false | x :: r -> Rivers_plain.some_line_far r || Land_plain.part_far x.Rivers_spec.ways)} = Rivers_plain.some_line_far_def l
let (rivers_plain_some_lake_far @ total) (l : Rivers_spec.lake list) : {ok : unit | Rivers_plain.some_lake_far l === (match l with [] -> false | x :: r -> Rivers_plain.some_lake_far r || Land_plain.some_far x.Rivers_spec.shore)} = Rivers_plain.some_lake_far_def l
let (rivers_plain_basin_out_of_range @ total) (q : Rivers_spec.basin) : {ok : unit | Rivers_plain.basin_out_of_range q === (Land_plain.some_far q.Rivers_spec.rim || Rivers_plain.some_line_far q.Rivers_spec.lines || Rivers_plain.some_lake_far q.Rivers_spec.lakes)} = Rivers_plain.basin_out_of_range_def q
let (rivers_plain_without_scales @ total) (q : Rivers_spec.basin) : {ok : unit | Rivers_plain.without_scales q === (not (Body_plain.has_scales (Handed.land_of q.Rivers_spec.rim)))} = Rivers_plain.without_scales_def q
let (asked_form_is_said @ total) (q : Asked_form.question) : {ok : unit | Asked_form.is_said q === (match q with Asked_form.Works s -> Asked_form.are_texts s.Works_spec.works | Asked_form.Body _ -> true | Asked_form.Rivers b -> Asked_form.are_named b.Rivers_spec.lines && Asked_form.are_called b.Rivers_spec.lakes)} = Asked_form.is_said_def q
let (asked_form_asked @ total) (q : Asked_form.question) : {ok : unit | Asked_form.asked q === (match q with
  | Asked_form.Works s ->
  Word_spec.Word (Some 4Z) :: Word_spec.Word (Some s.Works_spec.from) :: Word_spec.Word (Some s.Works_spec.upto) :: Word_spec.Word (Some s.Works_spec.unknown) :: Word_spec.Word (Some s.Works_spec.shared) :: Word_spec.Word (Some s.Works_spec.enough) ::
  Word_spec.Word (Some (Land_spec.many s.Works_spec.areas)) :: In_chains__Asked_form.put_sheds s.Works_spec.areas (Word_spec.Word (Some (Land_spec.many s.Works_spec.works)) :: Asked_form.put_works s.Works_spec.works [])
  | Asked_form.Body p -> Word_spec.Word (Some 5Z) :: Word_spec.Word (Some p.Body_spec.grow) :: Word_spec.Word (Some p.Body_spec.small_) :: Word_spec.Word (Some p.Body_spec.touched) :: Land_spec.put_outline p.Body_spec.land_ (Asked_form.put_map p.Body_spec.order (Asked_form.put_map p.Body_spec.catchment []))
  | Asked_form.Rivers b -> Word_spec.Word (Some 6Z) :: Land_spec.put_outline b.Rivers_spec.rim (Word_spec.Word (Some (Land_spec.many b.Rivers_spec.lines)) :: Asked_form.put_lines b.Rivers_spec.lines (Word_spec.Word (Some (Land_spec.many b.Rivers_spec.lakes)) :: Asked_form.put_lakes b.Rivers_spec.lakes [])))} = Asked_form.asked_def q
let (land_plain_is_far @ total) (c : Area_spec.corner) : {ok : unit | Land_plain.is_far c === (let x = c.Area_spec.x in let y = c.Area_spec.y in 180_000_000_000_000_000Z < x || x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < y || y < -60_000_000_000_000_000Z)} = Land_plain.is_far_def c
let (handed_corner_of @ total) (c : Area_spec.corner) : {ok : unit | Handed.corner_of c === ({ In_places__Form_spec.x = Handed.small c.Area_spec.x; y = Handed.small c.Area_spec.y })} = Handed.corner_of_def c
let (handed_small @ total) (v : t) : {ok : unit | Handed.small v === (match to_int_opt v with Some n -> n | None -> 0)} = Handed.small_def v
let (body_spec_field @ total) (o : Land_spec.outline) : {ok : unit | Body_spec.field o === (In_shapes__Cell_spec.area_sum In_shapes__Shape_spec.Odd None (In_shapes__Cell_spec.cells_of (Body_spec.shape_land o)))} = Body_spec.field_def o
let (body_spec_whole_cm2 @ total) (kx : t) (ky : t) (f : In_shapes__Cell_spec.fraction) : {ok : unit | Body_spec.whole_cm2 kx ky f === (kx * ky * f.In_shapes__Cell_spec.n / (100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes__Cell_spec.d))} = Body_spec.whole_cm2_def kx ky f
let (asked_form_are_texts @ total) (n : Works_spec.work list) : {ok : unit | Asked_form.are_texts n === (match n with [] -> true | w :: r -> Asked_form.is_text w.Works_spec.stamp && Asked_form.is_text w.Works_spec.sort && Asked_form.are_texts r)} = Asked_form.are_texts_def n
let (streams_stream_laws_is_length @ total) (q : t) (d : t) : {ok : unit | In_streams__Stream_laws.is_length q d === (0Z <= d && (d = 0Z || (2Z * d - 1Z) * (2Z * d - 1Z) * 1_000_000_000_000_000_000_000_000Z <= 4Z * q) && 4Z * q < (2Z * d + 1Z) * (2Z * d + 1Z) * 1_000_000_000_000_000_000_000_000Z)} = In_streams__Stream_laws.is_length_def q d
let (streams_stream_laws_square @ total) (kx : t) (ky : t) (p : In_streams__Region_spec.point) (q : In_streams__Region_spec.point) : {ok : unit | In_streams__Stream_laws.square kx ky p q === (let e = (q.In_streams__Region_spec.x - p.In_streams__Region_spec.x) * kx in let n = (q.In_streams__Region_spec.y - p.In_streams__Region_spec.y) * ky in e * e + n * n)} = In_streams__Stream_laws.square_def kx ky p q
let (streams_region_spec_edges_of @ total) (r : In_streams__Region_spec.region) : {ok : unit | In_streams__Region_spec.edges_of r === (match r with [] -> [] | p :: rest -> In_streams__Region_spec.edges_of_part p :: In_streams__Region_spec.edges_of rest)} = In_streams__Region_spec.edges_of_def r
let (rivers_spec_land_region @ total) (o : Land_spec.outline) : {ok : unit | Rivers_spec.land_region o === (match o with [] -> [] | p :: s -> Rivers_spec.way_paths p :: Rivers_spec.land_region s)} = Rivers_spec.land_region_def o
let (streams_share_laws_is_cutting @ total) (l : In_streams__Share_laws.piece list) : {ok : unit | In_streams__Share_laws.is_cutting l === (In_streams__Share_laws.follow l (In_streams__Real_laws.real 0Z) (In_streams__Real_laws.real 1Z))} = In_streams__Share_laws.is_cutting_def l
let (streams_share_laws_total @ total) (l : In_streams__Share_laws.piece list) (from : Vox_real.t) : {ok : unit | In_streams__Share_laws.total l from === (match l with [] -> In_streams__Real_laws.real 0Z | k :: rest -> Vox_real.add (if k.In_streams__Share_laws.is_in then Vox_real.sub (In_streams__Real_laws.value k.In_streams__Share_laws.upto) from else In_streams__Real_laws.real 0Z) (In_streams__Share_laws.total rest (In_streams__Real_laws.value k.In_streams__Share_laws.upto)))} = In_streams__Share_laws.total_def l from
let (streams_real_laws_real @ total) (n : t) : {ok : unit | In_streams__Real_laws.real n === (Vox_real.of_bigint n)} = In_streams__Real_laws.real_def n
let (streams_share_laws_is_inner @ total) (u : In_streams__Fraction_spec.fraction) (s : In_streams__Fraction_spec.fraction) (v : In_streams__Fraction_spec.fraction) : {ok : unit | In_streams__Share_laws.is_inner u s v === (In_streams__Fraction_spec.less u s && In_streams__Fraction_spec.less s v)} = In_streams__Share_laws.is_inner_def u s v
let (streams_share_laws_zero @ total) (u : unit) : {ok : unit | In_streams__Share_laws.zero () === (In_streams__Fraction_spec.whole 0Z)} = In_streams__Share_laws.zero_def ()
let (streams_share_laws_one @ total) (u : unit) : {ok : unit | In_streams__Share_laws.one () === (In_streams__Fraction_spec.whole 1Z)} = In_streams__Share_laws.one_def ()
let (streams_share_laws_agrees @ total) (w : In_streams__Share_laws.said) (b : bool) : {ok : unit | In_streams__Share_laws.agrees w b === (match w with In_streams__Share_laws.Nothing -> true | In_streams__Share_laws.Says c -> not (In_streams__Region_spec.differ c b))} = In_streams__Share_laws.agrees_def w b
let (streams_share_laws_said_at @ total) (l : In_streams__Share_laws.piece list) (s : In_streams__Fraction_spec.fraction) : {ok : unit | In_streams__Share_laws.said_at l s === (match l with [] -> In_streams__Share_laws.Nothing | k :: rest -> if In_streams__Fraction_spec.less s k.In_streams__Share_laws.upto then In_streams__Share_laws.Says k.In_streams__Share_laws.is_in else if In_streams__Fraction_spec.less k.In_streams__Share_laws.upto s then In_streams__Share_laws.said_at rest s else In_streams__Share_laws.Nothing)} = In_streams__Share_laws.said_at_def l s
let (streams_raster_plain_has @ total) (l : In_streams__Region_spec.region) (s : In_streams__Region_spec.spot) : {ok : unit | In_streams__Raster_plain.has l s === (match l with [] -> false | p :: rest -> In_streams__Raster_plain.is_odd (In_streams__Raster_plain.rings_with p s) || In_streams__Raster_plain.has rest s)} = In_streams__Raster_plain.has_def l s
let (marglaws_with_more @ total) (k : t) (j : t) (p : Body_spec.pond) : {ok : unit | Margin_laws.with_more k j p === ({ Body_spec.grow = p.Body_spec.grow; Body_spec.small_ = p.Body_spec.small_; Body_spec.touched = p.Body_spec.touched; Body_spec.land_ = p.Body_spec.land_; Body_spec.order = Margin_laws.map_more k p.Body_spec.order; Body_spec.catchment = Margin_laws.map_more j p.Body_spec.catchment })} = Margin_laws.with_more_def k j p
let (marglaws_more @ total) (k : t) (v : t option) : {ok : unit | Margin_laws.more k v === (match v with None -> None | Some v -> Some (v + k))} = Margin_laws.more_def k v
let (flow_laws_in_one @ total) (w : Flow_laws.place_of_cut) : {ok : unit | Flow_laws.in_one w === (Flow_laws.lines_then w.Flow_laws.front ({ Rivers_spec.name = w.Flow_laws.name_; Rivers_spec.ways = Flow_laws.parts_then w.Flow_laws.first (Flow_laws.corners_then w.Flow_laws.r (w.Flow_laws.c :: w.Flow_laws.s) :: w.Flow_laws.later) } :: w.Flow_laws.behind))} = Flow_laws.in_one_def w
let (flow_laws_in_two @ total) (w : Flow_laws.place_of_cut) : {ok : unit | Flow_laws.in_two w === (Flow_laws.lines_then w.Flow_laws.front ({ Rivers_spec.name = w.Flow_laws.name_; Rivers_spec.ways = Flow_laws.parts_then w.Flow_laws.first (Flow_laws.corners_then w.Flow_laws.r [ w.Flow_laws.c ] :: (w.Flow_laws.c :: w.Flow_laws.s) :: w.Flow_laws.later) } :: w.Flow_laws.behind))} = Flow_laws.in_two_def w
let (plain_is_nearest @ total) (p : t) (q : t) (r : t) : {ok : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (flow_laws_lake_at @ total) (i : t) (l : Rivers_spec.lake list) : {ok : unit | Flow_laws.lake_at i l === (match l with [] -> None | x :: r -> if i = 0Z then Some x else Flow_laws.lake_at (i - 1Z) r)} = Flow_laws.lake_at_def i l
let (area_spec_shared @ total) (s : Area_spec.surface) (u : t) (shape : Area_spec.corner list list list) (other : Area_spec.corner list list list) : {ok : unit | Area_spec.shared s u shape other === (let other = Area_spec.near (Area_spec.shape_box shape Area_spec.Nothing) other in
  let shape = Area_spec.near (Area_spec.shape_box other Area_spec.Nothing) shape in
  match Area_spec.shape_box shape Area_spec.Nothing with
  | Area_spec.Nothing -> Area_spec.zero ()
  | Area_spec.Box (_, _, south, north) ->
  (match Area_spec.shape_box other Area_spec.Nothing with
  | Area_spec.Nothing -> Area_spec.zero ()
  | Area_spec.Box (_, _, south2, north2) ->
  Area_spec.measured s u false (Area_spec.edges 0Z 1Z shape (Area_spec.edges (-1Z) (-1Z) other [])) (Area_spec.most south south2) (Area_spec.least north north2)))} = Area_spec.shared_def s u shape other
let (areas_plain_hundredth @ total) (u : unit) : {ok : unit | Areas_plain.hundredth () === (10_000_000_000_000Z)} = Areas_plain.hundredth_def ()
let (river_laws_river_said @ total) (b : Rivers_spec.basin) (kx : t) (ky : t) (i : t) (a : t option list) : {ok : unit | River_laws.river_said b kx ky i a === (match a with
  | Some first :: Some v :: r ->
  if i <= 0Z then (match Rivers_plain.line_at first b.Rivers_spec.lines with None -> false | Some x -> let f = River_laws.summed b.Rivers_spec.rim kx ky (River_laws.name_sides x.Rivers_spec.name b.Rivers_spec.lines) in Plain.is_nearest f.Rivers_plain.up (f.Rivers_plain.down * 1_000Z) v)
  else River_laws.river_said b kx ky (i - 1Z) r
  | _ -> false)} = River_laws.river_said_def b kx ky i a
let (river_laws_outline_back @ total) (r : In_streams__Region_spec.region) : {ok : unit | River_laws.outline_back r === (match r with [] -> [] | p :: s -> River_laws.part_back p :: River_laws.outline_back s)} = River_laws.outline_back_def r
let (land_plain_things_of @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.things_of o === (match o with [] -> 0Z | p :: s -> Land_plain.things_of s + Land_plain.things_of_part p)} = Land_plain.things_of_def o
let (river_laws_name_too_long @ total) (l : Rivers_spec.line list) : {ok : unit | River_laws.name_too_long l === (match l with [] -> false | x :: r -> (match x.Rivers_spec.name with In_texts__Cell_spec.Blank -> false | In_texts__Cell_spec.Full s -> 1_000Z < Land_spec.many s) || River_laws.name_too_long r)} = River_laws.name_too_long_def l
let (river_laws_called_too_long @ total) (l : Rivers_spec.lake list) : {ok : unit | River_laws.called_too_long l === (match l with [] -> false | x :: r -> (match x.Rivers_spec.called with In_texts__Cell_spec.Blank -> false | In_texts__Cell_spec.Full s -> 1_000Z < Land_spec.many s) || River_laws.called_too_long r)} = River_laws.called_too_long_def l
let (land_plain_some_far @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.some_far o === (match o with [] -> false | p :: s -> Land_plain.some_far s || Land_plain.part_far p)} = Land_plain.some_far_def o
let (handed_land_of @ total) (o : Land_spec.outline) : {ok : unit | Handed.land_of o === (match o with [] -> [] | p :: s -> Handed.part_of p :: Handed.land_of s)} = Handed.land_of_def o
let (plain_alone @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (texts_platexts_why_year @ total) (l : t option list) (p : t) : {ok : unit | In_texts__Plain_texts.why_year l p === (let stop = In_texts__Plain.behind_bag l p in
  if stop <= In_texts__Plain_texts.past_spaces l (p + 1Z) stop then 4Z else let x = In_texts__Plain_texts.stamp_day l p in if In_texts__Plain.outside 1_900Z x.In_texts__Plain.year 2_200Z || not (In_texts__Plain.is_day x) then 6Z else 0Z)} = In_texts__Plain_texts.why_year_def l p
let (texts_platexts_stamp_day @ total) (l : t option list) (p : t) : {ok : unit | In_texts__Plain_texts.stamp_day l p === (let stop = In_texts__Plain.behind_bag l p in let i = In_texts__Plain_texts.past_spaces l (p + 1Z) stop in let e = In_texts__Plain_texts.without_spaces l i stop in if In_texts__Plain_texts.run l i e = 4Z then In_texts__Plain_texts.year_first l i e else In_texts__Plain_texts.day_first l i e)} = In_texts__Plain_texts.stamp_day_def l p
let (texts_platexts_work_kind @ total) (l : t option list) (p : t) (k : t) : {ok : unit | In_texts__Plain_texts.work_kind l p k === (if 7Z < k then 0Z else if In_texts__Plain_texts.reads l (p + 1Z) (In_texts__Plain.behind_bag l p) (In_texts__Plain_texts.work_name k) 0Z then k else In_texts__Plain_texts.work_kind l p (k + 1Z))} = In_texts__Plain_texts.work_kind_def l p k
let (villages_plain_is_value @ total) (v : t option) (w : t) : {ok : unit | Villages_plain.is_value v w === (match v with None -> false | Some v -> v = w)} = Villages_plain.is_value_def v w
let (handed_lines_of @ total) (l : Land_spec.shed list) : {ok : unit | Handed.lines_of l === (match l with [] -> [] | w :: r -> { In_places__Form_spec.number = Some (Handed.small w.Land_spec.number); rows = []; place = In_places__Form_spec.Shape (Handed.land_of w.Land_spec.land_) } :: Handed.lines_of r)} = Handed.lines_of_def l
let (plain_outside @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain.outside low v high === (v < low || high < v)} = Plain.outside_def low v high
let (villages_plain_how_many_sheds @ total) (l : Land_spec.shed list) : {ok : unit | Villages_plain.how_many_sheds l === (match l with [] -> 0Z | _ :: r -> Villages_plain.how_many_sheds r + 1Z)} = Villages_plain.how_many_sheds_def l
let (villages_plain_things_of_sheds @ total) (l : Land_spec.shed list) : {ok : unit | Villages_plain.things_of_sheds l === (match l with [] -> 0Z | w :: r -> Villages_plain.things_of_sheds r + Land_plain.things_of w.Land_spec.land_)} = Villages_plain.things_of_sheds_def l
let (villages_plain_shed_outside @ total) (l : Land_spec.shed list) : {ok : unit | Villages_plain.shed_outside l === (match l with [] -> false | w :: r -> Villages_plain.shed_outside r || Plain.outside 1Z w.Land_spec.number 1_000_000_000Z || Land_plain.some_far w.Land_spec.land_)} = Villages_plain.shed_outside_def l
let (real_spec_nearest @ total) (n : t) (d : t) : {ok : unit | Real_spec.nearest n d === ((2Z * n + d) / (2Z * d))} = Real_spec.nearest_def n d
let (villages_plain_land_total @ total) (axis : t) (o : In_places__Form_spec.outline) : {ok : unit | Villages_plain.land_total axis o === (match o with [] -> 0Z | p :: s -> Villages_plain.land_total axis s + (match p with [] -> 0Z | r :: holes -> Villages_plain.ring_total axis r - Villages_plain.rings_total axis holes))} = Villages_plain.land_total_def axis o
let (real_spec_shrink @ total) (y : t) : {ok : unit | Real_spec.shrink y === (let c = Real_spec.cosine (Real_spec.angle y) in
  Real_spec.one () - Real_spec.e_above () * (Real_spec.one () - c * c / Real_spec.one ()) / Real_spec.e_below ())} = Real_spec.shrink_def y
let (real_spec_one @ total) (u : unit) : {ok : unit | Real_spec.one () === (1_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Real_spec.one_def ()
let (real_spec_east_above @ total) (y : t) : {ok : unit | Real_spec.east_above y === (Real_spec.pi20 () * Real_spec.axis () * Real_spec.cosine (Real_spec.angle y))} = Real_spec.east_above_def y
let (real_spec_east_below @ total) (r : t) : {ok : unit | Real_spec.east_below r === (180Z * Real_spec.ten20 () * r)} = Real_spec.east_below_def r
let (real_spec_north_above @ total) (u : unit) : {ok : unit | Real_spec.north_above () === (Real_spec.pi20 () * Real_spec.axis () * (Real_spec.e_below () - Real_spec.e_above ()) * Real_spec.one () * Real_spec.one ())} = Real_spec.north_above_def ()
let (real_spec_north_below @ total) (y : t) (r : t) : {ok : unit | Real_spec.north_below y r === (180Z * Real_spec.ten20 () * Real_spec.e_below () * Real_spec.shrink y * r)} = Real_spec.north_below_def y r
let (shapes_plamaps_taken_values @ total) (b : In_shapes__Map_spec.body) (o : In_shapes__Shape_spec.outline) (m : In_shapes__Map_spec.map) (r : t) (l : t option list list) : {ok : unit | In_shapes__Plain_maps.taken_values b o m r l === (match l with [] -> [] | row :: rest -> In_shapes__Plain_maps.taken_in_row b o m r 0Z row (In_shapes__Plain_maps.taken_values b o m (r + 1Z) rest))} = In_shapes__Plain_maps.taken_values_def b o m r l
let (shapes_plamaps_known_ones @ total) (l : t option list) : {ok : unit | In_shapes__Plain_maps.known_ones l === (match l with [] -> [] | v :: rest -> (match v with None -> In_shapes__Plain_maps.known_ones rest | Some v -> v :: In_shapes__Plain_maps.known_ones rest))} = In_shapes__Plain_maps.known_ones_def l
let (shapes_plamaps_greatest @ total) (l : t list) : {ok : unit | In_shapes__Plain_maps.greatest l === (match l with [] -> None | v :: rest -> if In_shapes__Plain_maps.no_more_than v rest then Some v else In_shapes__Plain_maps.greatest rest)} = In_shapes__Plain_maps.greatest_def l
let (body_spec_shape_land @ total) (o : Land_spec.outline) : {ok : unit | Body_spec.shape_land o === (match o with [] -> [] | p :: s -> Body_spec.shape_part p :: Body_spec.shape_land s)} = Body_spec.shape_land_def o
let (villages_plain_near_to @ total) (o : In_places__Form_spec.outline) (axis : t) (v : t option) : {ok : unit | Villages_plain.near_to o axis v === (match v with None -> false | Some v -> Plain.is_nearest (1_000_000_000Z * Villages_plain.land_total axis o) (3Z * Villages_plain.land_total 0Z o * 1_000_000_000_000_000Z) v)} = Villages_plain.near_to_def o axis v
let (shapes_cell_spec_area_sum @ total) (fill : In_shapes__Shape_spec.fill) (but : In_shapes__Shape_spec.fill option) (l : In_shapes__Cell_spec.cell list) : {ok : unit | In_shapes__Cell_spec.area_sum fill but l === (match l with [] -> In_shapes__Cell_spec.none_yet () | c :: rest -> let more = In_shapes__Cell_spec.area_sum fill but rest in if In_shapes__Cell_spec.chosen fill but c then In_shapes__Cell_spec.plus (In_shapes__Cell_spec.cell_area c) more else more)} = In_shapes__Cell_spec.area_sum_def fill but l
let (shapes_cell_spec_cells_of @ total) (o : In_shapes__Shape_spec.outline) : {ok : unit | In_shapes__Cell_spec.cells_of o === (let l = In_shapes__Cell_spec.outline_sides 0Z 1Z o [] in
  match l with [] -> [] | e :: rest -> let bottom = In_shapes__Cell_spec.lowest e.In_shapes__Cell_spec.low rest in let top = In_shapes__Cell_spec.highest e.In_shapes__Cell_spec.high rest in In_shapes__Cell_spec.strips l (In_shapes__Cell_spec.strip_height (In_shapes__Cell_spec.passing bottom top l) bottom top) bottom top)} = In_shapes__Cell_spec.cells_of_def o
let (texts_platexts_names_compared @ total) (l : t option list) (p : t) (q : t) : {ok : unit | In_texts__Plain_texts.names_compared l p q === (if In_texts__Plain_texts.is_unnamed l p then (if In_texts__Plain_texts.is_unnamed l q then 0Z else 1Z) else if In_texts__Plain_texts.is_unnamed l q then -1Z else In_texts__Plain_texts.compared l (p + 1Z) (In_texts__Plain.behind_bag l p) (q + 1Z) (In_texts__Plain.behind_bag l q) false)} = In_texts__Plain_texts.names_compared_def l p q
let (texts_plain_behind_bag @ total) (l : t option list) (p : t) : {ok : unit | In_texts__Plain.behind_bag l p === (if In_texts__Plain.amount l <= p || In_texts__Plain.odd_at l p then -1Z
  else if In_texts__Plain.number_at l p = In_texts__Plain.gone () then p + 1Z
  else if In_texts__Plain.number_at l p < 0Z || In_texts__Plain.amount l < p + 1Z + In_texts__Plain.number_at l p then -1Z
  else p + 1Z + In_texts__Plain.number_at l p)} = In_texts__Plain.behind_bag_def l p
let (land_plain_corners_of @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.corners_of r === (match r with [] -> 0Z | _ :: s -> Land_plain.corners_of s + 1Z)} = Land_plain.corners_of_def r
let (land_plain_part_far @ total) (p : Land_spec.part) : {ok : unit | Land_plain.part_far p === (match p with [] -> false | r :: s -> Land_plain.part_far s || Land_plain.ring_far r)} = Land_plain.part_far_def p
let (asked_form_are_named @ total) (n : Rivers_spec.line list) : {ok : unit | Asked_form.are_named n === (match n with [] -> true | x :: r -> Asked_form.is_text x.Rivers_spec.name && Asked_form.are_named r)} = Asked_form.are_named_def n
let (asked_form_are_called @ total) (n : Rivers_spec.lake list) : {ok : unit | Asked_form.are_called n === (match n with [] -> true | x :: r -> Asked_form.is_text x.Rivers_spec.called && Asked_form.are_called r)} = Asked_form.are_called_def n
let (chains_asked_form_put_sheds @ total) (n : Land_spec.shed list) (l : Word_spec.word list) : {ok : unit | In_chains__Asked_form.put_sheds n l === (match n with [] -> l | w :: r -> Word_spec.Word (Some w.Land_spec.number) :: Land_spec.put_outline w.Land_spec.land_ (In_chains__Asked_form.put_sheds r l))} = In_chains__Asked_form.put_sheds_def n l
let (asked_form_put_works @ total) (n : Works_spec.work list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_works n l === (match n with [] -> l | w :: r -> Land_spec.put_place w.Works_spec.where (Asked_form.put_text w.Works_spec.stamp (Asked_form.put_text w.Works_spec.sort (Asked_form.put_works r l))))} = Asked_form.put_works_def n l
let (land_spec_put_outline @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_outline o l === (Word_spec.Word (Some (Land_spec.many o)) :: Land_spec.put_parts o l)} = Land_spec.put_outline_def o l
let (asked_form_put_map @ total) (m : In_shapes__Map_spec.map) (l : Word_spec.word list) : {ok : unit | Asked_form.put_map m l === (Word_spec.Word (Some m.In_shapes__Map_spec.x0) :: Word_spec.Word (Some m.In_shapes__Map_spec.y0) :: Word_spec.Word (Some m.In_shapes__Map_spec.dx) :: Word_spec.Word (Some m.In_shapes__Map_spec.dy) ::
  Word_spec.Word (Some (Land_spec.many m.In_shapes__Map_spec.rows)) :: Asked_form.put_rows m.In_shapes__Map_spec.rows l)} = Asked_form.put_map_def m l
let (asked_form_put_lines @ total) (n : Rivers_spec.line list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_lines n l === (match n with [] -> l | x :: r -> Asked_form.put_text x.Rivers_spec.name (Word_spec.Word (Some (Land_spec.many x.Rivers_spec.ways)) :: Land_spec.put_rings x.Rivers_spec.ways (Asked_form.put_lines r l)))} = Asked_form.put_lines_def n l
let (asked_form_put_lakes @ total) (n : Rivers_spec.lake list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_lakes n l === (match n with [] -> l | x :: r -> Asked_form.put_text x.Rivers_spec.called (Land_spec.put_outline x.Rivers_spec.shore (Asked_form.put_lakes r l)))} = Asked_form.put_lakes_def n l
let (asked_form_is_text @ total) (b : In_texts__Cell_spec.bag) : {ok : unit | Asked_form.is_text b === (match b with In_texts__Cell_spec.Blank -> true | In_texts__Cell_spec.Full s -> In_texts__Words_spec.all_characters s)} = Asked_form.is_text_def b
let (streams_region_spec_edges_of_part @ total) (p : In_streams__Region_spec.part) : {ok : unit | In_streams__Region_spec.edges_of_part p === (match p with [] -> [] | r :: rest -> In_streams__Region_spec.ring_edges r (In_streams__Region_spec.edges_of_part rest))} = In_streams__Region_spec.edges_of_part_def p
let (rivers_spec_way_paths @ total) (p : Land_spec.ring list) : {ok : unit | Rivers_spec.way_paths p === (match p with [] -> [] | r :: s -> Rivers_spec.way_points r :: Rivers_spec.way_paths s)} = Rivers_spec.way_paths_def p
let (streams_share_laws_follow @ total) (l : In_streams__Share_laws.piece list) (from : Vox_real.t) (stop : Vox_real.t) : {ok : unit | In_streams__Share_laws.follow l from stop === (match l with [] -> from === stop | k :: rest -> Vox_real.lt from (In_streams__Real_laws.value k.In_streams__Share_laws.upto) && In_streams__Share_laws.follow rest (In_streams__Real_laws.value k.In_streams__Share_laws.upto) stop)} = In_streams__Share_laws.follow_def l from stop
let (streams_fraction_spec_less @ total) (a : In_streams__Fraction_spec.fraction) (b : In_streams__Fraction_spec.fraction) : {ok : unit | In_streams__Fraction_spec.less a b === (let e : t = a.In_streams__Fraction_spec.d in let g : t = b.In_streams__Fraction_spec.d in a.In_streams__Fraction_spec.n * g < b.In_streams__Fraction_spec.n * e)} = In_streams__Fraction_spec.less_def a b
let (streams_region_spec_differ @ total) (a : bool) (b : bool) : {ok : unit | In_streams__Region_spec.differ a b === (if a then not b else b)} = In_streams__Region_spec.differ_def a b
let (streams_raster_plain_is_odd @ total) (n : t) : {ok : unit | In_streams__Raster_plain.is_odd n === (n mod 2Z = 1Z)} = In_streams__Raster_plain.is_odd_def n
let (streams_raster_plain_rings_with @ total) (p : In_streams__Region_spec.part) (s : In_streams__Region_spec.spot) : {ok : unit | In_streams__Raster_plain.rings_with p s === (match p with [] -> 0Z | r :: rest -> In_streams__Raster_plain.rings_with rest s + (if In_streams__Raster_plain.ring_has r s then 1Z else 0Z))} = In_streams__Raster_plain.rings_with_def p s
let (marglaws_map_more @ total) (k : t) (m : In_shapes__Map_spec.map) : {ok : unit | Margin_laws.map_more k m === ({ In_shapes__Map_spec.x0 = m.In_shapes__Map_spec.x0; y0 = m.In_shapes__Map_spec.y0; dx = m.In_shapes__Map_spec.dx; dy = m.In_shapes__Map_spec.dy; rows = Margin_laws.rows_more k m.In_shapes__Map_spec.rows })} = Margin_laws.map_more_def k m
let (flow_laws_lines_then @ total) (l : Rivers_spec.line list) (m : Rivers_spec.line list) : {ok : unit | Flow_laws.lines_then l m === (match l with [] -> m | x :: r -> x :: Flow_laws.lines_then r m)} = Flow_laws.lines_then_def l m
let (flow_laws_parts_then @ total) (p : Land_spec.ring list) (q : Land_spec.ring list) : {ok : unit | Flow_laws.parts_then p q === (match p with [] -> q | r :: m -> r :: Flow_laws.parts_then m q)} = Flow_laws.parts_then_def p q
let (flow_laws_corners_then @ total) (r : Land_spec.ring) (s : Land_spec.ring) : {ok : unit | Flow_laws.corners_then r s === (match r with [] -> s | c :: m -> c :: Flow_laws.corners_then m s)} = Flow_laws.corners_then_def r s
let (area_spec_near @ total) (b : Area_spec.box) (parts : Area_spec.corner list list list) : {ok : unit | Area_spec.near b parts === (match parts with
  | [] -> []
  | p :: later -> if Area_spec.apart b (Area_spec.part_box p Area_spec.Nothing) then Area_spec.near b later else p :: Area_spec.near b later)} = Area_spec.near_def b parts
let (area_spec_shape_box @ total) (parts : Area_spec.corner list list list) (b : Area_spec.box) : {ok : unit | Area_spec.shape_box parts b === (match parts with [] -> b | p :: later -> Area_spec.part_box p (Area_spec.shape_box later b))} = Area_spec.shape_box_def parts b
let (area_spec_zero @ total) (_ : unit) : {ok : unit | Area_spec.zero () === ({ Area_spec.n = 0Z; Area_spec.d = 1Z })} = Area_spec.zero_def ()
let (area_spec_measured @ total) (s : Area_spec.surface) (u : t) (alone : bool) (l : Area_spec.edge list) (south : t) (north : t) : {ok : unit | Area_spec.measured s u alone l south north === (let j = south / u in
  Area_spec.in_cm2 u (Area_spec.sum 24Z (Area_spec.strips s u alone l north j (j * u))))} = Area_spec.measured_def s u alone l south north
let (area_spec_edges @ total) (part : t) (step : t) (parts : Area_spec.corner list list list) (rest : Area_spec.edge list) : {ok : unit | Area_spec.edges part step parts rest === (match parts with [] -> rest | p :: later -> Area_spec.part_edges part p (Area_spec.edges (part + step) step later rest))} = Area_spec.edges_def part step parts rest
let (area_spec_most @ total) (a : t) (b : t) : {ok : unit | Area_spec.most a b === (if a < b then b else a)} = Area_spec.most_def a b
let (area_spec_least @ total) (a : t) (b : t) : {ok : unit | Area_spec.least a b === (if b < a then b else a)} = Area_spec.least_def a b
let (river_laws_summed @ total) (o : Land_spec.outline) (kx : t) (ky : t) (l : River_laws.side list) : {ok : unit | River_laws.summed o kx ky l === (match l with [] -> Rivers_plain.none () | e :: r -> Rivers_plain.together (Rivers_plain.edge_length o kx ky e.River_laws.from_ e.River_laws.to_) (River_laws.summed o kx ky r))} = River_laws.summed_def o kx ky l
let (river_laws_name_sides @ total) (name : In_texts__Cell_spec.bag) (l : Rivers_spec.line list) : {ok : unit | River_laws.name_sides name l === (match l with [] -> [] | x :: r -> if Rivers_plain.compared x.Rivers_spec.name name = 0Z then River_laws.ways_sides x.Rivers_spec.ways (River_laws.name_sides name r) else River_laws.name_sides name r)} = River_laws.name_sides_def name l
let (river_laws_part_back @ total) (l : In_streams__Region_spec.path list) : {ok : unit | River_laws.part_back l === (match l with [] -> [] | p :: s -> River_laws.ring_back p :: River_laws.part_back s)} = River_laws.part_back_def l
let (land_plain_things_of_part @ total) (p : Land_spec.part) : {ok : unit | Land_plain.things_of_part p === (match p with [] -> 1Z | r :: s -> Land_plain.things_of_part s + 1Z + Land_plain.corners_of r)} = Land_plain.things_of_part_def p
let (handed_part_of @ total) (p : Land_spec.part) : {ok : unit | Handed.part_of p === (match p with [] -> [] | r :: s -> Handed.ring_of r :: Handed.part_of s)} = Handed.part_of_def p
let (plain_size @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (plain_gives @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (texts_platexts_past_spaces @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | In_texts__Plain_texts.past_spaces l i stop === (if i < stop && In_texts__Plain.number_at l i = 32Z then In_texts__Plain_texts.past_spaces l (i + 1Z) stop else i)} = In_texts__Plain_texts.past_spaces_def l i stop
let (texts_plain_outside @ total) (low : t) (v : t) (high : t) : {ok : unit | In_texts__Plain.outside low v high === (v < low || high < v)} = In_texts__Plain.outside_def low v high
let (texts_plain_is_day @ total) (x : In_texts__Plain.day) : {ok : unit | In_texts__Plain.is_day x === (not (In_texts__Plain.outside 1Z x.In_texts__Plain.month 12Z) && 1Z <= x.In_texts__Plain.date
  && (x.In_texts__Plain.date <= 28Z || (x.In_texts__Plain.date = 29Z && (x.In_texts__Plain.month <> 2Z || In_texts__Plain.is_long_year x.In_texts__Plain.year)) || (x.In_texts__Plain.date = 30Z && x.In_texts__Plain.month <> 2Z)
  || (x.In_texts__Plain.date = 31Z && (x.In_texts__Plain.month = 1Z || x.In_texts__Plain.month = 3Z || x.In_texts__Plain.month = 5Z || x.In_texts__Plain.month = 7Z || x.In_texts__Plain.month = 8Z || x.In_texts__Plain.month = 10Z || x.In_texts__Plain.month = 12Z))))} = In_texts__Plain.is_day_def x
let (texts_platexts_without_spaces @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | In_texts__Plain_texts.without_spaces l i stop === (if i < stop && In_texts__Plain.number_at l (stop - 1Z) = 32Z then In_texts__Plain_texts.without_spaces l i (stop - 1Z) else stop)} = In_texts__Plain_texts.without_spaces_def l i stop
let (texts_platexts_run @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | In_texts__Plain_texts.run l i stop === (if i < stop && not (In_texts__Plain.outside 48Z (In_texts__Plain.number_at l i) 57Z) then 1Z + In_texts__Plain_texts.run l (i + 1Z) stop else 0Z)} = In_texts__Plain_texts.run_def l i stop
let (texts_platexts_year_first @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | In_texts__Plain_texts.year_first l i stop === (let sign = In_texts__Plain.number_at l (i + 4Z) in let m = In_texts__Plain_texts.run l (i + 5Z) stop in let j = i + 6Z + m in let d = In_texts__Plain_texts.run l j stop in let e = j + d in
  if In_texts__Plain_texts.run l i stop = 4Z && (sign = 45Z || sign = 47Z) && In_texts__Plain_texts.sign_at l (i + 4Z) stop sign && not (In_texts__Plain.outside 1Z m 2Z) && In_texts__Plain_texts.sign_at l (j - 1Z) stop sign && not (In_texts__Plain.outside 1Z d 2Z)
  && (stop <= e || In_texts__Plain.number_at l e = 32Z || In_texts__Plain.number_at l e = 84Z)
  then { In_texts__Plain.year = In_texts__Plain_texts.worth_of l i 4Z; In_texts__Plain.month = In_texts__Plain_texts.worth_of l (i + 5Z) m; In_texts__Plain.date = In_texts__Plain_texts.worth_of l j d } else In_texts__Plain_texts.nothing ())} = In_texts__Plain_texts.year_first_def l i stop
let (texts_platexts_day_first @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | In_texts__Plain_texts.day_first l i stop === (let d = In_texts__Plain_texts.run l i stop in let j = i + d + 1Z in let r = In_texts__Plain_texts.run l j stop in let named = r = 0Z in let m = if named then 3Z else r in
  let k = j + m + 1Z in let y = In_texts__Plain_texts.run l k stop in let e = k + y in
  if not (In_texts__Plain.outside 1Z d 2Z) && In_texts__Plain_texts.sign_at l (j - 1Z) stop 45Z && (if named then In_texts__Plain_texts.month_named l j <> 0Z else r <= 2Z) && In_texts__Plain_texts.sign_at l (k - 1Z) stop 45Z && (y = 2Z || y = 4Z) && (stop <= e || In_texts__Plain.number_at l e = 32Z)
  then { In_texts__Plain.year = (if y = 2Z then 2_000Z else 0Z) + In_texts__Plain_texts.worth_of l k y; In_texts__Plain.month = (if named then In_texts__Plain_texts.month_named l j else In_texts__Plain_texts.worth_of l j m); In_texts__Plain.date = In_texts__Plain_texts.worth_of l i d } else In_texts__Plain_texts.nothing ())} = In_texts__Plain_texts.day_first_def l i stop
let (texts_platexts_reads @ total) (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : {ok : unit | In_texts__Plain_texts.reads l i stop name state === (if stop <= i then (match name with [] -> true | _ -> false)
  else
  let c = In_texts__Plain.number_at l i in
  if In_texts__Plain_texts.is_gap c then In_texts__Plain_texts.reads l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
  else
  match name with
  | [] -> false
  | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> In_texts__Plain_texts.small_of c = e && In_texts__Plain_texts.reads l (i + 1Z) stop rest 1Z)) else In_texts__Plain_texts.small_of c = d && In_texts__Plain_texts.reads l (i + 1Z) stop rest 1Z)} = In_texts__Plain_texts.reads_def l i stop name state
let (texts_platexts_work_name @ total) (k : t) : {ok : unit | In_texts__Plain_texts.work_name k === (if k = 1Z then [ 96Z + 19Z; 96Z + 23Z; 96Z + 3Z; 32Z; 96Z + 12Z; 96Z + 1Z; 96Z + 14Z; 96Z + 4Z; 96Z + 19Z; 96Z + 3Z; 96Z + 1Z; 96Z + 16Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z ]  
  else if k = 2Z then [ 96Z + 1Z; 96Z + 7Z; 96Z + 18Z; 96Z + 9Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z; 32Z; 96Z + 8Z; 96Z + 8Z; 44Z; 32Z; 96Z + 3Z; 96Z + 15Z; 96Z + 13Z; 96Z + 13Z; 96Z + 21Z; 96Z + 14Z; 96Z + 9Z; 96Z + 20Z; 96Z + 25Z ]  
  else if k = 3Z then [ 96Z + 16Z; 96Z + 12Z; 96Z + 1Z; 96Z + 14Z; 96Z + 20Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z ]  
  else if k = 4Z then [ 96Z + 9Z; 96Z + 18Z; 96Z + 18Z; 96Z + 9Z; 96Z + 7Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 19Z; 96Z + 9Z; 96Z + 20Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z ]  
  else if k = 5Z then [ 96Z + 9Z; 96Z + 18Z; 96Z + 18Z; 96Z + 9Z; 96Z + 7Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 19Z; 96Z + 9Z; 96Z + 20Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 14Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 18Z; 96Z + 23Z; 96Z + 8Z ]  
  else if k = 6Z then [ 96Z + 8Z; 96Z + 15Z; 96Z + 21Z; 96Z + 19Z; 96Z + 5Z; 96Z + 8Z; 96Z + 15Z; 96Z + 12Z; 96Z + 4Z; 32Z; 96Z + 12Z; 96Z + 9Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 96Z + 9Z; 96Z + 8Z; 96Z + 15Z; 96Z + 15Z; 96Z + 4Z ]  
  else [ 96Z + 15Z; 96Z + 20Z; 96Z + 8Z; 96Z + 5Z; 96Z + 18Z; 96Z + 19Z; 32Z; 96Z + 8Z; 96Z + 8Z; 44Z; 32Z; 96Z + 3Z; 96Z + 15Z; 96Z + 13Z; 96Z + 13Z; 96Z + 21Z; 96Z + 14Z; 96Z + 9Z; 96Z + 20Z; 96Z + 25Z ])} = In_texts__Plain_texts.work_name_def k
let (villages_plain_ring_total @ total) (axis : t) (r : In_places__Form_spec.corner list) : {ok : unit | Villages_plain.ring_total axis r === (let e = In_places__Shapes_plain.ends r in let a = Villages_plain.side_total 0Z r e in if a = 0Z then 0Z else if 0Z < a then Villages_plain.side_total axis r e else 0Z - Villages_plain.side_total axis r e)} = Villages_plain.ring_total_def axis r
let (villages_plain_rings_total @ total) (axis : t) (l : In_places__Form_spec.corner list list) : {ok : unit | Villages_plain.rings_total axis l === (match l with [] -> 0Z | r :: s -> Villages_plain.rings_total axis s + Villages_plain.ring_total axis r)} = Villages_plain.rings_total_def axis l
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
let (shapes_plamaps_taken_in_row @ total) (b : In_shapes__Map_spec.body) (o : In_shapes__Shape_spec.outline) (m : In_shapes__Map_spec.map) (r : t) (c : t) (l : t option list) (more : t option list) : {ok : unit | In_shapes__Plain_maps.taken_in_row b o m r c l more === (match l with [] -> more | v :: rest -> let later = In_shapes__Plain_maps.taken_in_row b o m r (c + 1Z) rest more in if In_shapes__Plain_maps.is_taken b o (In_shapes__Plain_maps.square_of m r c) then v :: later else later)} = In_shapes__Plain_maps.taken_in_row_def b o m r c l more
let (shapes_plamaps_no_more_than @ total) (v : t) (l : t list) : {ok : unit | In_shapes__Plain_maps.no_more_than v l === (match l with [] -> true | w :: rest -> if v < w then false else In_shapes__Plain_maps.no_more_than v rest)} = In_shapes__Plain_maps.no_more_than_def v l
let (body_spec_shape_part @ total) (p : Land_spec.part) : {ok : unit | Body_spec.shape_part p === (match p with [] -> [] | r :: s -> Body_spec.shape_ring r :: Body_spec.shape_part s)} = Body_spec.shape_part_def p
let (shapes_cell_spec_none_yet @ total) (u : unit) : {ok : unit | In_shapes__Cell_spec.none_yet () === ({ In_shapes__Cell_spec.n = 0Z; In_shapes__Cell_spec.d = 1Z })} = In_shapes__Cell_spec.none_yet_def ()
let (shapes_cell_spec_chosen @ total) (fill : In_shapes__Shape_spec.fill) (but : In_shapes__Shape_spec.fill option) (c : In_shapes__Cell_spec.cell) : {ok : unit | In_shapes__Cell_spec.chosen fill but c === (In_shapes__Cell_spec.is_in fill c.In_shapes__Cell_spec.held && (match but with None -> true | Some other -> not (In_shapes__Cell_spec.is_in other c.In_shapes__Cell_spec.held)))} = In_shapes__Cell_spec.chosen_def fill but c
let (shapes_cell_spec_plus @ total) (a : In_shapes__Cell_spec.fraction) (b : In_shapes__Cell_spec.fraction) : {ok : unit | In_shapes__Cell_spec.plus a b === (if a.In_shapes__Cell_spec.n = 0Z then b else if b.In_shapes__Cell_spec.n = 0Z then a else { In_shapes__Cell_spec.n = a.In_shapes__Cell_spec.n * b.In_shapes__Cell_spec.d + b.In_shapes__Cell_spec.n * a.In_shapes__Cell_spec.d; In_shapes__Cell_spec.d = a.In_shapes__Cell_spec.d * b.In_shapes__Cell_spec.d })} = In_shapes__Cell_spec.plus_def a b
let (shapes_cell_spec_cell_area @ total) (c : In_shapes__Cell_spec.cell) : {ok : unit | In_shapes__Cell_spec.cell_area c === (let w = c.In_shapes__Cell_spec.to_west in let e = c.In_shapes__Cell_spec.to_east in
  { In_shapes__Cell_spec.n = (w.In_shapes__Cell_spec.above * e.In_shapes__Cell_spec.below - e.In_shapes__Cell_spec.above * w.In_shapes__Cell_spec.below) * (c.In_shapes__Cell_spec.top.In_shapes__Cell_spec.above * c.In_shapes__Cell_spec.bottom.In_shapes__Cell_spec.below - c.In_shapes__Cell_spec.bottom.In_shapes__Cell_spec.above * c.In_shapes__Cell_spec.top.In_shapes__Cell_spec.below); In_shapes__Cell_spec.d = (w.In_shapes__Cell_spec.below * e.In_shapes__Cell_spec.below) * In_shapes__Cell_spec.mid_below c.In_shapes__Cell_spec.bottom c.In_shapes__Cell_spec.top * (c.In_shapes__Cell_spec.top.In_shapes__Cell_spec.below * c.In_shapes__Cell_spec.bottom.In_shapes__Cell_spec.below) })} = In_shapes__Cell_spec.cell_area_def c
let (shapes_cell_spec_outline_sides @ total) (p : t) (step : t) (o : In_shapes__Shape_spec.outline) (more : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.outline_sides p step o more === (match o with [] -> more | g :: rest -> In_shapes__Cell_spec.part_sides p 0Z g (In_shapes__Cell_spec.outline_sides (p + step) step rest more))} = In_shapes__Cell_spec.outline_sides_def p step o more
let (shapes_cell_spec_lowest @ total) (v : t) (l : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.lowest v l === (match l with [] -> v | e :: rest -> In_shapes__Shape_spec.least e.In_shapes__Cell_spec.low (In_shapes__Cell_spec.lowest v rest))} = In_shapes__Cell_spec.lowest_def v l
let (shapes_cell_spec_highest @ total) (v : t) (l : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.highest v l === (match l with [] -> v | e :: rest -> In_shapes__Shape_spec.most e.In_shapes__Cell_spec.high (In_shapes__Cell_spec.highest v rest))} = In_shapes__Cell_spec.highest_def v l
let (shapes_cell_spec_strips @ total) (l : In_shapes__Cell_spec.side list) (u : t) (bottom : t) (top : t) : {ok : unit | In_shapes__Cell_spec.strips l u bottom top === (if 0Z < u && bottom < top then In_shapes__Cell_spec.strip l bottom (bottom + u) (In_shapes__Cell_spec.strips l u (bottom + u) top) else [])} = In_shapes__Cell_spec.strips_def l u bottom top
let (shapes_cell_spec_strip_height @ total) (l : In_shapes__Cell_spec.side list) (bottom : t) (top : t) : {ok : unit | In_shapes__Cell_spec.strip_height l bottom top === ((top - bottom) / (1Z + In_shapes__Shape_spec.least (In_shapes__Cell_spec.count l / 16Z) 1000Z) + 1Z)} = In_shapes__Cell_spec.strip_height_def l bottom top
let (shapes_cell_spec_passing @ total) (bottom : t) (top : t) (l : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.passing bottom top l === (match l with [] -> [] | e :: later -> if e.In_shapes__Cell_spec.low < top && bottom < e.In_shapes__Cell_spec.high then e :: In_shapes__Cell_spec.passing bottom top later else In_shapes__Cell_spec.passing bottom top later)} = In_shapes__Cell_spec.passing_def bottom top l
let (texts_platexts_is_unnamed @ total) (l : t option list) (p : t) : {ok : unit | In_texts__Plain_texts.is_unnamed l p === (In_texts__Plain_texts.says l p [] || In_texts__Plain_texts.says l p [ 96Z + 14Z; 96Z + 1Z ] || In_texts__Plain_texts.says l p [ 96Z + 14Z; 47Z; 96Z + 1Z ] || In_texts__Plain_texts.says l p (In_texts__Plain_texts.no_data_ ()))} = In_texts__Plain_texts.is_unnamed_def l p
let (texts_platexts_compared @ total) (l : t option list) (i : t) (stop : t) (k : t) (last : t) (inside : bool) : {ok : unit | In_texts__Plain_texts.compared l i stop k last inside === (let x = In_texts__Plain_texts.past_gaps l i stop in let y = In_texts__Plain_texts.past_gaps l k last in
  if stop <= x then (if last <= y then 0Z else -1Z)
  else if last <= y then 1Z
  else
  let wide = inside && i < x in let broad = inside && k < y in
  let c = if wide && not broad then 32Z else In_texts__Plain_texts.small_of (In_texts__Plain.number_at l x) in let d = if broad && not wide then 32Z else In_texts__Plain_texts.small_of (In_texts__Plain.number_at l y) in
  if c < d then -1Z else if d < c then 1Z else In_texts__Plain_texts.compared l (x + 1Z) stop (y + 1Z) last true)} = In_texts__Plain_texts.compared_def l i stop k last inside
let (texts_plain_amount @ total) (l : t option list) : {ok : unit | In_texts__Plain.amount l === (match l with [] -> 0Z | _ :: rest -> In_texts__Plain.amount rest + 1Z)} = In_texts__Plain.amount_def l
let (texts_plain_odd_at @ total) (l : t option list) (i : t) : {ok : unit | In_texts__Plain.odd_at l i === (match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else In_texts__Plain.odd_at rest (i - 1Z))} = In_texts__Plain.odd_at_def l i
let (texts_plain_number_at @ total) (l : t option list) (i : t) : {ok : unit | In_texts__Plain.number_at l i === (match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> In_texts__Plain.gone () | Some v -> v) else In_texts__Plain.number_at rest (i - 1Z))} = In_texts__Plain.number_at_def l i
let (texts_plain_gone @ total) (u : unit) : {ok : unit | In_texts__Plain.gone () === (-1_000_000_000_000Z)} = In_texts__Plain.gone_def ()
let (land_plain_ring_far @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.ring_far r === (match r with [] -> false | c :: s -> Land_plain.ring_far s || Land_plain.is_far c)} = Land_plain.ring_far_def r
let (land_spec_put_place @ total) (p : Area_spec.corner option) (l : Word_spec.word list) : {ok : unit | Land_spec.put_place p l === (match p with None -> Word_spec.Word None :: l | Some c -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: l)} = Land_spec.put_place_def p l
let (asked_form_put_text @ total) (b : In_texts__Cell_spec.bag) (l : Word_spec.word list) : {ok : unit | Asked_form.put_text b l === (match b with In_texts__Cell_spec.Blank -> Word_spec.Word None :: l | In_texts__Cell_spec.Full s -> Word_spec.Word (Some (Land_spec.many s)) :: Asked_form.put_signs s l)} = Asked_form.put_text_def b l
let (land_spec_put_parts @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_parts o l === (match o with [] -> l | p :: s -> Word_spec.Word (Some (Land_spec.many p)) :: Land_spec.put_rings p (Land_spec.put_parts s l))} = Land_spec.put_parts_def o l
let (asked_form_put_rows @ total) (n : t option list list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_rows n l === (match n with [] -> l | r :: s -> Word_spec.Word (Some (Land_spec.many r)) :: In_chains__Asked_form.put_values r (Asked_form.put_rows s l))} = Asked_form.put_rows_def n l
let (land_spec_put_rings @ total) (p : Land_spec.part) (l : Word_spec.word list) : {ok : unit | Land_spec.put_rings p l === (match p with [] -> l | r :: s -> Word_spec.Word (Some (Land_spec.many r)) :: Land_spec.put_corners r (Land_spec.put_rings s l))} = Land_spec.put_rings_def p l
let (texts_words_spec_all_characters @ total) (l : t list) : {ok : unit | In_texts__Words_spec.all_characters l === (match l with [] -> true | c :: rest -> In_texts__Words_spec.is_character c && In_texts__Words_spec.all_characters rest)} = In_texts__Words_spec.all_characters_def l
let (streams_region_spec_ring_edges @ total) (p : In_streams__Region_spec.path) (onto : In_streams__Region_spec.edge list) : {ok : unit | In_streams__Region_spec.ring_edges p onto === (match p with [] -> onto | first :: rest -> { In_streams__Region_spec.a = In_streams__Region_spec.last first rest; In_streams__Region_spec.b = first } :: In_streams__Region_spec.path_edges first rest onto)} = In_streams__Region_spec.ring_edges_def p onto
let (rivers_spec_way_points @ total) (r : Land_spec.ring) : {ok : unit | Rivers_spec.way_points r === (match r with [] -> [] | c :: s -> { In_streams__Region_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: Rivers_spec.way_points s)} = Rivers_spec.way_points_def r
let (streams_raster_plain_ring_has @ total) (p : In_streams__Region_spec.path) (s : In_streams__Region_spec.spot) : {ok : unit | In_streams__Raster_plain.ring_has p s === (match p with [] -> false | first :: rest -> In_streams__Raster_plain.is_odd (In_streams__Raster_plain.around first first rest s))} = In_streams__Raster_plain.ring_has_def p s
let (marglaws_rows_more @ total) (k : t) (l : t option list list) : {ok : unit | Margin_laws.rows_more k l === (match l with [] -> [] | v :: r -> Margin_laws.row_more k v :: Margin_laws.rows_more k r)} = Margin_laws.rows_more_def k l
let (area_spec_apart @ total) (a : Area_spec.box) (b : Area_spec.box) : {ok : unit | Area_spec.apart a b === (match a with
  | Area_spec.Nothing -> true
  | Area_spec.Box (w, e, s, n) -> (match b with Area_spec.Nothing -> true | Area_spec.Box (w2, e2, s2, n2) -> e <= w2 || e2 <= w || n <= s2 || n2 <= s))} = Area_spec.apart_def a b
let (area_spec_part_box @ total) (rings : Area_spec.corner list list) (b : Area_spec.box) : {ok : unit | Area_spec.part_box rings b === (match rings with [] -> b | ring :: later -> Area_spec.ring_box ring (Area_spec.part_box later b))} = Area_spec.part_box_def rings b
let (area_spec_in_cm2 @ total) (u : t) (f : Area_spec.fraction) : {ok : unit | Area_spec.in_cm2 u f === (Area_spec.reduced { Area_spec.n = 10Z * f.Area_spec.n; Area_spec.d = f.Area_spec.d * (u * u) })} = Area_spec.in_cm2_def u f
let (area_spec_sum @ total) (rounds : t) (l : Area_spec.fraction list) : {ok : unit | Area_spec.sum rounds l === (if 0Z < rounds then Area_spec.sum (rounds - 1Z) (Area_spec.by_two l) else Area_spec.one_by_one l)} = Area_spec.sum_def rounds l
let (area_spec_strips @ total) (s : Area_spec.surface) (u : t) (alone : bool) (l : Area_spec.edge list) (top : t) (j : t) (low : t) : {ok : unit | Area_spec.strips s u alone l top j low === (if 0Z < u && low < top then Area_spec.times (Area_spec.cell s j) (Area_spec.strip alone l low (low + u)) :: Area_spec.strips s u alone l top (j + 1Z) (low + u)
  else [])} = Area_spec.strips_def s u alone l top j low
let (area_spec_part_edges @ total) (part : t) (rings : Area_spec.corner list list) (rest : Area_spec.edge list) : {ok : unit | Area_spec.part_edges part rings rest === (match rings with [] -> rest | ring :: later -> Area_spec.ring_edges part ring (Area_spec.part_edges part later rest))} = Area_spec.part_edges_def part rings rest
let (river_laws_ways_sides @ total) (p : Land_spec.ring list) (rest : River_laws.side list) : {ok : unit | River_laws.ways_sides p rest === (match p with [] -> rest | r :: s -> River_laws.way_sides r (River_laws.ways_sides s rest))} = River_laws.ways_sides_def p rest
let (river_laws_ring_back @ total) (p : In_streams__Region_spec.path) : {ok : unit | River_laws.ring_back p === (match p with [] -> [] | c :: s -> { Area_spec.x = c.In_streams__Region_spec.x; y = c.In_streams__Region_spec.y } :: River_laws.ring_back s)} = River_laws.ring_back_def p
let (handed_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Handed.ring_of r === (match r with [] -> [] | c :: s -> Handed.corner_of c :: Handed.ring_of s)} = Handed.ring_of_def r
let (plain_out @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (texts_plain_is_long_year @ total) (y : t) : {ok : unit | In_texts__Plain.is_long_year y === (if y mod 100Z = 0Z then y mod 400Z = 0Z else y mod 4Z = 0Z)} = In_texts__Plain.is_long_year_def y
let (texts_platexts_sign_at @ total) (l : t option list) (i : t) (stop : t) (c : t) : {ok : unit | In_texts__Plain_texts.sign_at l i stop c === (i < stop && In_texts__Plain.number_at l i = c)} = In_texts__Plain_texts.sign_at_def l i stop c
let (texts_platexts_worth_of @ total) (l : t option list) (i : t) (n : t) : {ok : unit | In_texts__Plain_texts.worth_of l i n === (if n <= 0Z then 0Z else 10Z * In_texts__Plain_texts.worth_of l i (n - 1Z) + In_texts__Plain.number_at l (i + n - 1Z) - 48Z)} = In_texts__Plain_texts.worth_of_def l i n
let (texts_platexts_nothing @ total) (u : unit) : {ok : unit | In_texts__Plain_texts.nothing () === ({ In_texts__Plain.year = 0Z; In_texts__Plain.month = 0Z; In_texts__Plain.date = 0Z })} = In_texts__Plain_texts.nothing_def ()
let (texts_platexts_month_named @ total) (l : t option list) (i : t) : {ok : unit | In_texts__Plain_texts.month_named l i === (if In_texts__Plain_texts.three_letters l i 10Z 1Z 14Z then 1Z  
  else if In_texts__Plain_texts.three_letters l i 6Z 5Z 2Z then 2Z  
  else if In_texts__Plain_texts.three_letters l i 13Z 1Z 18Z then 3Z  
  else if In_texts__Plain_texts.three_letters l i 1Z 16Z 18Z then 4Z  
  else if In_texts__Plain_texts.three_letters l i 13Z 1Z 25Z then 5Z  
  else if In_texts__Plain_texts.three_letters l i 10Z 21Z 14Z then 6Z  
  else if In_texts__Plain_texts.three_letters l i 10Z 21Z 12Z then 7Z  
  else if In_texts__Plain_texts.three_letters l i 1Z 21Z 7Z then 8Z  
  else if In_texts__Plain_texts.three_letters l i 19Z 5Z 16Z then 9Z  
  else if In_texts__Plain_texts.three_letters l i 15Z 3Z 20Z then 10Z  
  else if In_texts__Plain_texts.three_letters l i 14Z 15Z 22Z then 11Z  
  else if In_texts__Plain_texts.three_letters l i 4Z 5Z 3Z then 12Z  
  else 0Z)} = In_texts__Plain_texts.month_named_def l i
let (texts_platexts_is_gap @ total) (c : t) : {ok : unit | In_texts__Plain_texts.is_gap c === (c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z))} = In_texts__Plain_texts.is_gap_def c
let (texts_platexts_small_of @ total) (c : t) : {ok : unit | In_texts__Plain_texts.small_of c === (if In_texts__Plain.outside 65Z c 90Z then c else 97Z + (c - 65Z))} = In_texts__Plain_texts.small_of_def c
let (villages_plain_side_total @ total) (axis : t) (from : In_places__Form_spec.corner list) (upto : In_places__Form_spec.corner list) : {ok : unit | Villages_plain.side_total axis from upto === (match from with [] -> 0Z | p :: from -> (match upto with [] -> 0Z | q :: upto -> Villages_plain.side_total axis from upto + Villages_plain.arm axis p q * Villages_plain.cross p q))} = Villages_plain.side_total_def axis from upto
let (real_spec_bracket @ total) (k : t) (x : t) (y : t) : {ok : unit | Real_spec.bracket k x y === (Real_spec.one () - x * y / (k * Real_spec.one ()))} = Real_spec.bracket_def k x y
let (real_spec_flat @ total) (u : unit) : {ok : unit | Real_spec.flat () === (298_257_223_563Z)} = Real_spec.flat_def ()
let (shapes_plamaps_is_taken @ total) (b : In_shapes__Map_spec.body) (o : In_shapes__Shape_spec.outline) (q : In_shapes__Shape_spec.box) : {ok : unit | In_shapes__Plain_maps.is_taken b o q === (let x = q.In_shapes__Shape_spec.west + q.In_shapes__Shape_spec.east in let y = q.In_shapes__Shape_spec.south + q.In_shapes__Shape_spec.north in
  if In_shapes__Plain.by_odd (In_shapes__Shape_spec.outline_times 2Z o) x y then true
  else match b.In_shapes__Map_spec.take with In_shapes__Map_spec.Centre -> if b.In_shapes__Map_spec.size < b.In_shapes__Map_spec.small && 0Z < b.In_shapes__Map_spec.grow then In_shapes__Plain_maps.some_near b (In_shapes__Shape_spec.all_edges o) x y else false | In_shapes__Map_spec.Touched -> In_shapes__Plain_maps.some_enters (In_shapes__Shape_spec.all_edges o) q)} = In_shapes__Plain_maps.is_taken_def b o q
let (shapes_plamaps_square_of @ total) (m : In_shapes__Map_spec.map) (r : t) (c : t) : {ok : unit | In_shapes__Plain_maps.square_of m r c === (let west = m.In_shapes__Map_spec.x0 + c * m.In_shapes__Map_spec.dx in let north = m.In_shapes__Map_spec.y0 - r * m.In_shapes__Map_spec.dy in { In_shapes__Shape_spec.west = west; In_shapes__Shape_spec.east = west + m.In_shapes__Map_spec.dx; In_shapes__Shape_spec.south = north - m.In_shapes__Map_spec.dy; In_shapes__Shape_spec.north = north })} = In_shapes__Plain_maps.square_of_def m r c
let (body_spec_shape_ring @ total) (r : Land_spec.ring) : {ok : unit | Body_spec.shape_ring r === (match r with [] -> [] | c :: s -> { In_shapes__Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: Body_spec.shape_ring s)} = Body_spec.shape_ring_def r
let (shapes_cell_spec_is_in @ total) (fill : In_shapes__Shape_spec.fill) (s : In_shapes__Cell_spec.passed) : {ok : unit | In_shapes__Cell_spec.is_in fill s === (match fill with In_shapes__Shape_spec.Odd -> In_shapes__Cell_spec.one_of_first s.In_shapes__Cell_spec.odd | In_shapes__Shape_spec.Round -> In_shapes__Cell_spec.one_round s.In_shapes__Cell_spec.wound s.In_shapes__Cell_spec.wound | In_shapes__Shape_spec.Side -> 1Z <= s.In_shapes__Cell_spec.sum)} = In_shapes__Cell_spec.is_in_def fill s
let (shapes_cell_spec_mid_below @ total) (a : In_shapes__Cell_spec.item) (b : In_shapes__Cell_spec.item) : {ok : unit | In_shapes__Cell_spec.mid_below a b === (2Z * (a.In_shapes__Cell_spec.below * b.In_shapes__Cell_spec.below))} = In_shapes__Cell_spec.mid_below_def a b
let (shapes_cell_spec_part_sides @ total) (p : t) (r : t) (l : In_shapes__Shape_spec.part) (more : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.part_sides p r l more === (match l with [] -> more | g :: rest -> In_shapes__Cell_spec.sides_of p r (if r = 0Z then In_shapes__Shape_spec.direction g else 0Z - In_shapes__Shape_spec.direction g) (In_shapes__Shape_spec.ring_edges g) (In_shapes__Cell_spec.part_sides p (r + 1Z) rest more))} = In_shapes__Cell_spec.part_sides_def p r l more
let (shapes_shape_spec_least @ total) (p : t) (q : t) : {ok : unit | In_shapes__Shape_spec.least p q === (if q < p then q else p)} = In_shapes__Shape_spec.least_def p q
let (shapes_shape_spec_most @ total) (p : t) (q : t) : {ok : unit | In_shapes__Shape_spec.most p q === (if p < q then q else p)} = In_shapes__Shape_spec.most_def p q
let (shapes_cell_spec_strip @ total) (l : In_shapes__Cell_spec.side list) (bottom : t) (top : t) (more : In_shapes__Cell_spec.cell list) : {ok : unit | In_shapes__Cell_spec.strip l bottom top more === (let here = In_shapes__Cell_spec.passing bottom top l in
  In_shapes__Cell_spec.slabs here (In_shapes__Cell_spec.height bottom 1Z) (In_shapes__Cell_spec.sorted (In_shapes__Cell_spec.side_ends bottom top here (In_shapes__Cell_spec.crossings bottom top here [ In_shapes__Cell_spec.height top 1Z ]))) more)} = In_shapes__Cell_spec.strip_def l bottom top more
let (shapes_cell_spec_count @ total) (l : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.count l === (match l with [] -> 0Z | _ :: rest -> 1Z + In_shapes__Cell_spec.count rest)} = In_shapes__Cell_spec.count_def l
let (texts_platexts_says @ total) (l : t option list) (p : t) (name : t list) : {ok : unit | In_texts__Plain_texts.says l p name === (In_texts__Plain_texts.reads l (p + 1Z) (In_texts__Plain.behind_bag l p) name 0Z)} = In_texts__Plain_texts.says_def l p name
let (texts_platexts_no_data_ @ total) (u : unit) : {ok : unit | In_texts__Plain_texts.no_data_ () === ([ 96Z + 14Z; 96Z + 15Z; 32Z; 96Z + 4Z; 96Z + 1Z; 96Z + 20Z; 96Z + 1Z ])} = In_texts__Plain_texts.no_data__def ()
let (texts_platexts_past_gaps @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | In_texts__Plain_texts.past_gaps l i stop === (if i < stop && In_texts__Plain_texts.is_gap (In_texts__Plain.number_at l i) then In_texts__Plain_texts.past_gaps l (i + 1Z) stop else i)} = In_texts__Plain_texts.past_gaps_def l i stop
let (asked_form_put_signs @ total) (s : t list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_signs s l === (match s with [] -> l | c :: r -> Word_spec.Word (Some c) :: Asked_form.put_signs r l)} = Asked_form.put_signs_def s l
let (chains_asked_form_put_values @ total) (n : t option list) (l : Word_spec.word list) : {ok : unit | In_chains__Asked_form.put_values n l === (match n with [] -> l | v :: r -> Word_spec.Word v :: In_chains__Asked_form.put_values r l)} = In_chains__Asked_form.put_values_def n l
let (land_spec_put_corners @ total) (r : Land_spec.ring) (l : Word_spec.word list) : {ok : unit | Land_spec.put_corners r l === (match r with [] -> l | c :: s -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: Land_spec.put_corners s l)} = Land_spec.put_corners_def r l
let (texts_words_spec_is_character @ total) (c : t) : {ok : unit | In_texts__Words_spec.is_character c === (0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z))} = In_texts__Words_spec.is_character_def c
let (streams_region_spec_last @ total) (from : In_streams__Region_spec.point) (p : In_streams__Region_spec.path) : {ok : unit | In_streams__Region_spec.last from p === (match p with [] -> from | next :: rest -> In_streams__Region_spec.last next rest)} = In_streams__Region_spec.last_def from p
let (streams_region_spec_path_edges @ total) (from : In_streams__Region_spec.point) (p : In_streams__Region_spec.path) (onto : In_streams__Region_spec.edge list) : {ok : unit | In_streams__Region_spec.path_edges from p onto === (match p with [] -> onto | next :: rest -> { In_streams__Region_spec.a = from; In_streams__Region_spec.b = next } :: In_streams__Region_spec.path_edges next rest onto)} = In_streams__Region_spec.path_edges_def from p onto
let (streams_raster_plain_around @ total) (first : In_streams__Region_spec.point) (from : In_streams__Region_spec.point) (rest : In_streams__Region_spec.path) (s : In_streams__Region_spec.spot) : {ok : unit | In_streams__Raster_plain.around first from rest s === (match rest with [] -> if In_streams__Raster_plain.passes from first s then 1Z else 0Z | next :: more -> (if In_streams__Raster_plain.passes from next s then 1Z else 0Z) + In_streams__Raster_plain.around first next more s)} = In_streams__Raster_plain.around_def first from rest s
let (marglaws_row_more @ total) (k : t) (l : t option list) : {ok : unit | Margin_laws.row_more k l === (match l with [] -> [] | v :: r -> Margin_laws.more k v :: Margin_laws.row_more k r)} = Margin_laws.row_more_def k l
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
let (river_laws_way_sides @ total) (r : Land_spec.ring) (rest : River_laws.side list) : {ok : unit | River_laws.way_sides r rest === (match r with [] -> rest | a :: s -> (match s with [] -> rest | b :: _ -> { River_laws.from_ = a; River_laws.to_ = b } :: River_laws.way_sides s rest))} = River_laws.way_sides_def r rest
let (texts_platexts_three_letters @ total) (l : t option list) (i : t) (a : t) (b : t) (c : t) : {ok : unit | In_texts__Plain_texts.three_letters l i a b c === (In_texts__Plain_texts.is_letter (In_texts__Plain.number_at l i) a && In_texts__Plain_texts.is_letter (In_texts__Plain.number_at l (i + 1Z)) b && In_texts__Plain_texts.is_letter (In_texts__Plain.number_at l (i + 2Z)) c)} = In_texts__Plain_texts.three_letters_def l i a b c
let (villages_plain_arm @ total) (axis : t) (p : In_places__Form_spec.corner) (q : In_places__Form_spec.corner) : {ok : unit | Villages_plain.arm axis p q === (if axis = 1Z then of_int p.In_places__Form_spec.x + of_int q.In_places__Form_spec.x else if axis = 2Z then of_int p.In_places__Form_spec.y + of_int q.In_places__Form_spec.y else 1Z)} = Villages_plain.arm_def axis p q
let (villages_plain_cross @ total) (p : In_places__Form_spec.corner) (q : In_places__Form_spec.corner) : {ok : unit | Villages_plain.cross p q === (of_int p.In_places__Form_spec.x * of_int q.In_places__Form_spec.y - of_int q.In_places__Form_spec.x * of_int p.In_places__Form_spec.y)} = Villages_plain.cross_def p q
let (shapes_plain_by_odd @ total) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {ok : unit | In_shapes__Plain.by_odd o x y === (match o with [] -> false | p :: rest -> if In_shapes__Plain.rings_with p x y mod 2Z = 1Z then true else In_shapes__Plain.by_odd rest x y)} = In_shapes__Plain.by_odd_def o x y
let (shapes_shape_spec_outline_times @ total) (n : t) (o : In_shapes__Shape_spec.outline) : {ok : unit | In_shapes__Shape_spec.outline_times n o === (match o with [] -> [] | p :: rest -> In_shapes__Shape_spec.part_times n p :: In_shapes__Shape_spec.outline_times n rest)} = In_shapes__Shape_spec.outline_times_def n o
let (shapes_plamaps_some_near @ total) (b : In_shapes__Map_spec.body) (l : In_shapes__Shape_spec.edge list) (x : t) (y : t) : {ok : unit | In_shapes__Plain_maps.some_near b l x y === (match l with [] -> false | e :: rest -> if In_shapes__Shape_spec.is_near b.In_shapes__Map_spec.kx b.In_shapes__Map_spec.ky b.In_shapes__Map_spec.grow 2Z e x y then true else In_shapes__Plain_maps.some_near b rest x y)} = In_shapes__Plain_maps.some_near_def b l x y
let (shapes_shape_spec_all_edges @ total) (o : In_shapes__Shape_spec.outline) : {ok : unit | In_shapes__Shape_spec.all_edges o === (match o with [] -> [] | p :: rest -> In_shapes__Shape_spec.edges_and (In_shapes__Shape_spec.part_edges p) (In_shapes__Shape_spec.all_edges rest))} = In_shapes__Shape_spec.all_edges_def o
let (shapes_plamaps_some_enters @ total) (l : In_shapes__Shape_spec.edge list) (q : In_shapes__Shape_spec.box) : {ok : unit | In_shapes__Plain_maps.some_enters l q === (match l with [] -> false | e :: rest -> if In_shapes__Shape_spec.enters e q then true else In_shapes__Plain_maps.some_enters rest q)} = In_shapes__Plain_maps.some_enters_def l q
let (shapes_cell_spec_one_of_first @ total) (l : t list) : {ok : unit | In_shapes__Cell_spec.one_of_first l === (match l with [] -> false | p :: rest -> 0Z <= p || In_shapes__Cell_spec.one_of_first rest)} = In_shapes__Cell_spec.one_of_first_def l
let (shapes_cell_spec_one_round @ total) (all : In_shapes__Cell_spec.wound list) (l : In_shapes__Cell_spec.wound list) : {ok : unit | In_shapes__Cell_spec.one_round all l === (match l with [] -> false | w :: rest -> (In_shapes__Cell_spec.turns_of all w.In_shapes__Cell_spec.p 0Z <> 0Z && not (In_shapes__Cell_spec.hole_wound all all w.In_shapes__Cell_spec.p)) || In_shapes__Cell_spec.one_round all rest)} = In_shapes__Cell_spec.one_round_def all l
let (shapes_cell_spec_sides_of @ total) (p : t) (r : t) (weight : t) (l : In_shapes__Shape_spec.edge list) (more : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.sides_of p r weight l more === (match l with
  | [] -> more
  | e :: rest ->
  let later = In_shapes__Cell_spec.sides_of p r weight rest more in
  if e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y < e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y then In_shapes__Cell_spec.upright p r weight 1Z e.In_shapes__Shape_spec.a e.In_shapes__Shape_spec.b :: later else if e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y < e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y then In_shapes__Cell_spec.upright p r weight (-1Z) e.In_shapes__Shape_spec.b e.In_shapes__Shape_spec.a :: later else later)} = In_shapes__Cell_spec.sides_of_def p r weight l more
let (shapes_shape_spec_direction @ total) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.direction r === (if 0Z < In_shapes__Shape_spec.circling (In_shapes__Shape_spec.ring_edges r) then 1Z else -1Z)} = In_shapes__Shape_spec.direction_def r
let (shapes_shape_spec_ring_edges @ total) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.ring_edges r === (match r with [] -> [] | c :: rest -> In_shapes__Shape_spec.path c c rest)} = In_shapes__Shape_spec.ring_edges_def r
let (shapes_cell_spec_slabs @ total) (l : In_shapes__Cell_spec.side list) (a : In_shapes__Cell_spec.item) (heights : In_shapes__Cell_spec.item list) (more : In_shapes__Cell_spec.cell list) : {ok : unit | In_shapes__Cell_spec.slabs l a heights more === (match heights with [] -> more | b :: later -> In_shapes__Cell_spec.slab l a b (In_shapes__Cell_spec.slabs l b later more))} = In_shapes__Cell_spec.slabs_def l a heights more
let (shapes_cell_spec_height @ total) (above : t) (below : t) : {ok : unit | In_shapes__Cell_spec.height above below === ({ In_shapes__Cell_spec.above = above; In_shapes__Cell_spec.below = below; In_shapes__Cell_spec.of_ = In_shapes__Cell_spec.nowhere () })} = In_shapes__Cell_spec.height_def above below
let (shapes_cell_spec_sorted @ total) (l : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.sorted l === (In_shapes__Cell_spec.merged_in 24Z (In_shapes__Cell_spec.single l))} = In_shapes__Cell_spec.sorted_def l
let (shapes_cell_spec_side_ends @ total) (bottom : t) (top : t) (l : In_shapes__Cell_spec.side list) (rest : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.side_ends bottom top l rest === (match l with [] -> rest | e :: later -> In_shapes__Cell_spec.inner bottom top e.In_shapes__Cell_spec.low (In_shapes__Cell_spec.inner bottom top e.In_shapes__Cell_spec.high (In_shapes__Cell_spec.side_ends bottom top later rest)))} = In_shapes__Cell_spec.side_ends_def bottom top l rest
let (shapes_cell_spec_crossings @ total) (bottom : t) (top : t) (l : In_shapes__Cell_spec.side list) (rest : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.crossings bottom top l rest === (match l with [] -> rest | e :: later -> In_shapes__Cell_spec.crossings_of bottom top e later (In_shapes__Cell_spec.crossings bottom top later rest))} = In_shapes__Cell_spec.crossings_def bottom top l rest
let (streams_raster_plain_passes @ total) (a : In_streams__Region_spec.point) (b : In_streams__Region_spec.point) (s : In_streams__Region_spec.spot) : {ok : unit | In_streams__Raster_plain.passes a b s === (let k : t = s.In_streams__Region_spec.size in let ax = a.In_streams__Region_spec.x * k - s.In_streams__Region_spec.sx in let ay = a.In_streams__Region_spec.y * k - s.In_streams__Region_spec.sy in let bx = b.In_streams__Region_spec.x * k - s.In_streams__Region_spec.sx in let by = b.In_streams__Region_spec.y * k - s.In_streams__Region_spec.sy in
  let turn = ax * by - bx * ay in (ay <= 0Z && 0Z < by && 0Z < turn) || (by <= 0Z && 0Z < ay && turn < 0Z))} = In_streams__Raster_plain.passes_def a b s
let (area_spec_with_corner @ total) (c : Area_spec.corner) (b : Area_spec.box) : {ok : unit | Area_spec.with_corner c b === (match b with
  | Area_spec.Nothing -> Area_spec.Box (c.Area_spec.x, c.Area_spec.x, c.Area_spec.y, c.Area_spec.y)
  | Area_spec.Box (west, east, south, north) -> Area_spec.Box (Area_spec.least c.Area_spec.x west, Area_spec.most c.Area_spec.x east, Area_spec.least c.Area_spec.y south, Area_spec.most c.Area_spec.y north))} = Area_spec.with_corner_def c b
let (area_spec_divisor @ total) (a : t) (b : t) : {ok : unit | Area_spec.divisor a b === (if 0Z < b then Area_spec.divisor b (a mod b) else a)} = Area_spec.divisor_def a b
let (area_spec_plus @ total) (a : Area_spec.fraction) (b : Area_spec.fraction) : {ok : unit | Area_spec.plus a b === (if a.Area_spec.n = 0Z then b else if b.Area_spec.n = 0Z then a else { Area_spec.n = a.Area_spec.n * b.Area_spec.d + b.Area_spec.n * a.Area_spec.d; Area_spec.d = a.Area_spec.d * b.Area_spec.d })} = Area_spec.plus_def a b
let (ground_spec_area @ total) (d : t) (n : t) (s : t) (w : t) : {ok : unit | Ground_spec.area d n s w === ((2Z * Ground_spec.above d n s w + Ground_spec.below d) / (2Z * Ground_spec.below d))} = Ground_spec.area_def d n s w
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
let (texts_platexts_is_letter @ total) (c : t) (n : t) : {ok : unit | In_texts__Plain_texts.is_letter c n === (c = 64Z + n || c = 96Z + n)} = In_texts__Plain_texts.is_letter_def c n
let (shapes_plain_rings_with @ total) (p : In_shapes__Shape_spec.part) (x : t) (y : t) : {ok : unit | In_shapes__Plain.rings_with p x y === (match p with [] -> 0Z | r :: rest -> (if (In_shapes__Plain.up_in r x y + In_shapes__Plain.down_in r x y) mod 2Z = 1Z then 1Z else 0Z) + In_shapes__Plain.rings_with rest x y)} = In_shapes__Plain.rings_with_def p x y
let (shapes_shape_spec_part_times @ total) (n : t) (p : In_shapes__Shape_spec.part) : {ok : unit | In_shapes__Shape_spec.part_times n p === (match p with [] -> [] | r :: rest -> In_shapes__Shape_spec.ring_times n r :: In_shapes__Shape_spec.part_times n rest)} = In_shapes__Shape_spec.part_times_def n p
let (shapes_shape_spec_is_near @ total) (kx : t) (ky : t) (reach : t) (n : t) (e : In_shapes__Shape_spec.edge) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.is_near kx ky reach n e x y === (In_shapes__Shape_spec.within (In_shapes__Shape_spec.on_ground kx ky n e) (n * reach * 1_000_000_000_000_000Z) (kx * x) (ky * y))} = In_shapes__Shape_spec.is_near_def kx ky reach n e x y
let (shapes_shape_spec_edges_and @ total) (l : In_shapes__Shape_spec.edge list) (more : In_shapes__Shape_spec.edge list) : {ok : unit | In_shapes__Shape_spec.edges_and l more === (match l with [] -> more | e :: rest -> e :: In_shapes__Shape_spec.edges_and rest more)} = In_shapes__Shape_spec.edges_and_def l more
let (shapes_shape_spec_part_edges @ total) (p : In_shapes__Shape_spec.part) : {ok : unit | In_shapes__Shape_spec.part_edges p === (match p with [] -> [] | r :: rest -> In_shapes__Shape_spec.edges_and (In_shapes__Shape_spec.ring_edges r) (In_shapes__Shape_spec.part_edges rest))} = In_shapes__Shape_spec.part_edges_def p
let (shapes_shape_spec_enters @ total) (e : In_shapes__Shape_spec.edge) (q : In_shapes__Shape_spec.box) : {ok : unit | In_shapes__Shape_spec.enters e q === (let nw = In_shapes__Shape_spec.left e q.In_shapes__Shape_spec.west q.In_shapes__Shape_spec.north in let ne = In_shapes__Shape_spec.left e q.In_shapes__Shape_spec.east q.In_shapes__Shape_spec.north in let sw = In_shapes__Shape_spec.left e q.In_shapes__Shape_spec.west q.In_shapes__Shape_spec.south in let se = In_shapes__Shape_spec.left e q.In_shapes__Shape_spec.east q.In_shapes__Shape_spec.south in
  In_shapes__Shape_spec.least e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x < q.In_shapes__Shape_spec.east && q.In_shapes__Shape_spec.west < In_shapes__Shape_spec.most e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x && In_shapes__Shape_spec.least e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y < q.In_shapes__Shape_spec.north && q.In_shapes__Shape_spec.south < In_shapes__Shape_spec.most e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y
  && ((e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x = e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x && e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y = e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y) || ((nw < 0Z || ne < 0Z || sw < 0Z || se < 0Z) && (0Z < nw || 0Z < ne || 0Z < sw || 0Z < se))))} = In_shapes__Shape_spec.enters_def e q
let (shapes_cell_spec_turns_of @ total) (l : In_shapes__Cell_spec.wound list) (p : t) (r : t) : {ok : unit | In_shapes__Cell_spec.turns_of l p r === (match l with [] -> 0Z | w :: rest -> if w.In_shapes__Cell_spec.p = p && w.In_shapes__Cell_spec.r = r then w.In_shapes__Cell_spec.k else In_shapes__Cell_spec.turns_of rest p r)} = In_shapes__Cell_spec.turns_of_def l p r
let (shapes_cell_spec_hole_wound @ total) (all : In_shapes__Cell_spec.wound list) (l : In_shapes__Cell_spec.wound list) (p : t) : {ok : unit | In_shapes__Cell_spec.hole_wound all l p === (match l with [] -> false | w :: rest -> (w.In_shapes__Cell_spec.p = p && w.In_shapes__Cell_spec.r <> 0Z && In_shapes__Cell_spec.turns_of all p w.In_shapes__Cell_spec.r <> 0Z) || In_shapes__Cell_spec.hole_wound all rest p)} = In_shapes__Cell_spec.hole_wound_def all l p
let (shapes_cell_spec_upright @ total) (p : t) (r : t) (weight : t) (climbs : t) (a : In_shapes__Shape_spec.corner) (b : In_shapes__Shape_spec.corner) : {ok : unit | In_shapes__Cell_spec.upright p r weight climbs a b === ({ In_shapes__Cell_spec.low = a.In_shapes__Shape_spec.y; In_shapes__Cell_spec.high = b.In_shapes__Shape_spec.y; In_shapes__Cell_spec.cut = a.In_shapes__Shape_spec.x * (b.In_shapes__Shape_spec.y - a.In_shapes__Shape_spec.y) - a.In_shapes__Shape_spec.y * (b.In_shapes__Shape_spec.x - a.In_shapes__Shape_spec.x); In_shapes__Cell_spec.lean = b.In_shapes__Shape_spec.x - a.In_shapes__Shape_spec.x; In_shapes__Cell_spec.rise = b.In_shapes__Shape_spec.y - a.In_shapes__Shape_spec.y; In_shapes__Cell_spec.of_part = p; In_shapes__Cell_spec.of_ring = r; In_shapes__Cell_spec.climbs = climbs; In_shapes__Cell_spec.weight = weight })} = In_shapes__Cell_spec.upright_def p r weight climbs a b
let (shapes_shape_spec_circling @ total) (l : In_shapes__Shape_spec.edge list) : {ok : unit | In_shapes__Shape_spec.circling l === (match l with [] -> 0Z | e :: rest -> In_shapes__Shape_spec.circling rest + (e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x * e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x * e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y))} = In_shapes__Shape_spec.circling_def l
let (shapes_shape_spec_path @ total) (first : In_shapes__Shape_spec.corner) (from : In_shapes__Shape_spec.corner) (later : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.path first from later === (match later with [] -> [ { In_shapes__Shape_spec.a = from; In_shapes__Shape_spec.b = first } ] | c :: rest -> { In_shapes__Shape_spec.a = from; In_shapes__Shape_spec.b = c } :: In_shapes__Shape_spec.path first c rest)} = In_shapes__Shape_spec.path_def first from later
let (shapes_cell_spec_slab @ total) (l : In_shapes__Cell_spec.side list) (a : In_shapes__Cell_spec.item) (b : In_shapes__Cell_spec.item) (more : In_shapes__Cell_spec.cell list) : {ok : unit | In_shapes__Cell_spec.slab l a b more === (match In_shapes__Cell_spec.sorted (In_shapes__Cell_spec.at_height (In_shapes__Cell_spec.mid_above a b) (In_shapes__Cell_spec.mid_below a b) l) with [] -> more | e :: rest -> In_shapes__Cell_spec.row a b (In_shapes__Cell_spec.pass (In_shapes__Cell_spec.start ()) e.In_shapes__Cell_spec.of_) e rest more)} = In_shapes__Cell_spec.slab_def l a b more
let (shapes_cell_spec_nowhere @ total) (u : unit) : {ok : unit | In_shapes__Cell_spec.nowhere () === ({ In_shapes__Cell_spec.low = 0Z; In_shapes__Cell_spec.high = 0Z; In_shapes__Cell_spec.cut = 0Z; In_shapes__Cell_spec.lean = 0Z; In_shapes__Cell_spec.rise = 1Z; In_shapes__Cell_spec.of_part = 0Z; In_shapes__Cell_spec.of_ring = 0Z; In_shapes__Cell_spec.climbs = 0Z; In_shapes__Cell_spec.weight = 0Z })} = In_shapes__Cell_spec.nowhere_def ()
let (shapes_cell_spec_merged_in @ total) (rounds : t) (l : In_shapes__Cell_spec.item list list) : {ok : unit | In_shapes__Cell_spec.merged_in rounds l === (if 0Z < rounds then In_shapes__Cell_spec.merged_in (rounds - 1Z) (In_shapes__Cell_spec.merged_by_two l) else In_shapes__Cell_spec.all_merged l)} = In_shapes__Cell_spec.merged_in_def rounds l
let (shapes_cell_spec_single @ total) (l : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.single l === (match l with [] -> [] | p :: later -> [ p ] :: In_shapes__Cell_spec.single later)} = In_shapes__Cell_spec.single_def l
let (shapes_cell_spec_inner @ total) (bottom : t) (top : t) (y : t) (rest : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.inner bottom top y rest === (if bottom < y && y < top then In_shapes__Cell_spec.height y 1Z :: rest else rest)} = In_shapes__Cell_spec.inner_def bottom top y rest
let (shapes_cell_spec_crossings_of @ total) (bottom : t) (top : t) (e : In_shapes__Cell_spec.side) (l : In_shapes__Cell_spec.side list) (rest : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.crossings_of bottom top e l rest === (match l with [] -> rest | f :: later -> In_shapes__Cell_spec.crossing bottom top e f (In_shapes__Cell_spec.crossings_of bottom top e later rest))} = In_shapes__Cell_spec.crossings_of_def bottom top e l rest
let (ground_spec_above @ total) (d : t) (n : t) (s : t) (w : t) : {ok : unit | Ground_spec.above d n s w === (w * Ground_spec.pi20 () * Ground_spec.radius () * Ground_spec.radius () * (Ground_spec.e_below () - Ground_spec.e_above ()) * (Ground_spec.zone (Ground_spec.sine (Ground_spec.angle d n)) - Ground_spec.zone (Ground_spec.sine (Ground_spec.angle d s))))} = Ground_spec.above_def d n s w
let (ground_spec_below @ total) (d : t) : {ok : unit | Ground_spec.below d === (180Z * Ground_spec.ten20 () * d * Ground_spec.e_below () * Ground_spec.scale ())} = Ground_spec.below_def d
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
let (shapes_plain_up_in @ total) (r : In_shapes__Shape_spec.ring) (x : t) (y : t) : {ok : unit | In_shapes__Plain.up_in r x y === (match r with [] -> 0Z | c :: rest -> In_shapes__Plain.ups (In_shapes__Plain.last_of c rest) r x y)} = In_shapes__Plain.up_in_def r x y
let (shapes_plain_down_in @ total) (r : In_shapes__Shape_spec.ring) (x : t) (y : t) : {ok : unit | In_shapes__Plain.down_in r x y === (match r with [] -> 0Z | c :: rest -> In_shapes__Plain.downs (In_shapes__Plain.last_of c rest) r x y)} = In_shapes__Plain.down_in_def r x y
let (shapes_shape_spec_ring_times @ total) (n : t) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.ring_times n r === (match r with [] -> [] | c :: rest -> In_shapes__Shape_spec.corner_times n c :: In_shapes__Shape_spec.ring_times n rest)} = In_shapes__Shape_spec.ring_times_def n r
let (shapes_shape_spec_within @ total) (e : In_shapes__Shape_spec.edge) (reach : t) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.within e reach x y === (let dx = e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x in let dy = e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y in
  let along = (x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x) * dx + (y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) * dy in let long = In_shapes__Shape_spec.square dx + In_shapes__Shape_spec.square dy in
  if along <= 0Z then In_shapes__Shape_spec.square (x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x) + In_shapes__Shape_spec.square (y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) <= In_shapes__Shape_spec.square reach
  else if long <= along then In_shapes__Shape_spec.square (x - e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x) + In_shapes__Shape_spec.square (y - e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y) <= In_shapes__Shape_spec.square reach
  else In_shapes__Shape_spec.square (In_shapes__Shape_spec.left e x y) <= In_shapes__Shape_spec.square reach * long)} = In_shapes__Shape_spec.within_def e reach x y
let (shapes_shape_spec_on_ground @ total) (kx : t) (ky : t) (n : t) (e : In_shapes__Shape_spec.edge) : {ok : unit | In_shapes__Shape_spec.on_ground kx ky n e === ({ In_shapes__Shape_spec.a = { In_shapes__Shape_spec.x = n * kx * e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x; In_shapes__Shape_spec.y = n * ky * e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y }; In_shapes__Shape_spec.b = { In_shapes__Shape_spec.x = n * kx * e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x; In_shapes__Shape_spec.y = n * ky * e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y } })} = In_shapes__Shape_spec.on_ground_def kx ky n e
let (shapes_shape_spec_left @ total) (e : In_shapes__Shape_spec.edge) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.left e x y === ((e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x) * (y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) - (e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) * (x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x))} = In_shapes__Shape_spec.left_def e x y
let (shapes_cell_spec_at_height @ total) (m : t) (d : t) (l : In_shapes__Cell_spec.side list) : {ok : unit | In_shapes__Cell_spec.at_height m d l === (match l with
  | [] -> []
  | e :: later -> if e.In_shapes__Cell_spec.low * d <= m && m < e.In_shapes__Cell_spec.high * d then { In_shapes__Cell_spec.above = 0Z - (e.In_shapes__Cell_spec.cut * d + m * e.In_shapes__Cell_spec.lean); In_shapes__Cell_spec.below = e.In_shapes__Cell_spec.rise; In_shapes__Cell_spec.of_ = e } :: In_shapes__Cell_spec.at_height m d later else In_shapes__Cell_spec.at_height m d later)} = In_shapes__Cell_spec.at_height_def m d l
let (shapes_cell_spec_mid_above @ total) (a : In_shapes__Cell_spec.item) (b : In_shapes__Cell_spec.item) : {ok : unit | In_shapes__Cell_spec.mid_above a b === (a.In_shapes__Cell_spec.above * b.In_shapes__Cell_spec.below + b.In_shapes__Cell_spec.above * a.In_shapes__Cell_spec.below)} = In_shapes__Cell_spec.mid_above_def a b
let (shapes_cell_spec_row @ total) (bottom : In_shapes__Cell_spec.item) (top : In_shapes__Cell_spec.item) (held : In_shapes__Cell_spec.passed) (e : In_shapes__Cell_spec.item) (l : In_shapes__Cell_spec.item list) (more : In_shapes__Cell_spec.cell list) : {ok : unit | In_shapes__Cell_spec.row bottom top held e l more === (match l with [] -> more | w :: rest -> { In_shapes__Cell_spec.bottom = bottom; In_shapes__Cell_spec.top = top; In_shapes__Cell_spec.to_west = w; In_shapes__Cell_spec.to_east = e; In_shapes__Cell_spec.held = held } :: In_shapes__Cell_spec.row bottom top (In_shapes__Cell_spec.pass held w.In_shapes__Cell_spec.of_) w rest more)} = In_shapes__Cell_spec.row_def bottom top held e l more
let (shapes_cell_spec_pass @ total) (s : In_shapes__Cell_spec.passed) (e : In_shapes__Cell_spec.side) : {ok : unit | In_shapes__Cell_spec.pass s e === (let k = In_shapes__Cell_spec.turns_of s.In_shapes__Cell_spec.wound e.In_shapes__Cell_spec.of_part e.In_shapes__Cell_spec.of_ring + e.In_shapes__Cell_spec.climbs in let others = In_shapes__Cell_spec.without_ring s.In_shapes__Cell_spec.wound e.In_shapes__Cell_spec.of_part e.In_shapes__Cell_spec.of_ring in
  { In_shapes__Cell_spec.odd = (if In_shapes__Cell_spec.has_number s.In_shapes__Cell_spec.odd e.In_shapes__Cell_spec.of_part then In_shapes__Cell_spec.without s.In_shapes__Cell_spec.odd e.In_shapes__Cell_spec.of_part else e.In_shapes__Cell_spec.of_part :: s.In_shapes__Cell_spec.odd);
  In_shapes__Cell_spec.wound = (if k = 0Z then others else { In_shapes__Cell_spec.p = e.In_shapes__Cell_spec.of_part; In_shapes__Cell_spec.r = e.In_shapes__Cell_spec.of_ring; In_shapes__Cell_spec.k = k } :: others); In_shapes__Cell_spec.sum = s.In_shapes__Cell_spec.sum + e.In_shapes__Cell_spec.climbs * e.In_shapes__Cell_spec.weight })} = In_shapes__Cell_spec.pass_def s e
let (shapes_cell_spec_start @ total) (u : unit) : {ok : unit | In_shapes__Cell_spec.start () === ({ In_shapes__Cell_spec.odd = []; In_shapes__Cell_spec.wound = []; In_shapes__Cell_spec.sum = 0Z })} = In_shapes__Cell_spec.start_def ()
let (shapes_cell_spec_merged_by_two @ total) (l : In_shapes__Cell_spec.item list list) : {ok : unit | In_shapes__Cell_spec.merged_by_two l === (match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> In_shapes__Cell_spec.merged k m :: In_shapes__Cell_spec.merged_by_two rest))} = In_shapes__Cell_spec.merged_by_two_def l
let (shapes_cell_spec_all_merged @ total) (l : In_shapes__Cell_spec.item list list) : {ok : unit | In_shapes__Cell_spec.all_merged l === (match l with [] -> [] | k :: later -> In_shapes__Cell_spec.merged k (In_shapes__Cell_spec.all_merged later))} = In_shapes__Cell_spec.all_merged_def l
let (shapes_cell_spec_crossing @ total) (bottom : t) (top : t) (e : In_shapes__Cell_spec.side) (f : In_shapes__Cell_spec.side) (rest : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.crossing bottom top e f rest === (let from = In_shapes__Shape_spec.most bottom (In_shapes__Shape_spec.most e.In_shapes__Cell_spec.low f.In_shapes__Cell_spec.low) in let upto = In_shapes__Shape_spec.least top (In_shapes__Shape_spec.least e.In_shapes__Cell_spec.high f.In_shapes__Cell_spec.high) in
  if from < upto then
  let turn = e.In_shapes__Cell_spec.lean * f.In_shapes__Cell_spec.rise - f.In_shapes__Cell_spec.lean * e.In_shapes__Cell_spec.rise in
  if turn = 0Z then rest
  else
  let v = f.In_shapes__Cell_spec.cut * e.In_shapes__Cell_spec.rise - e.In_shapes__Cell_spec.cut * f.In_shapes__Cell_spec.rise in let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in
  if from * below < above && above < upto * below then In_shapes__Cell_spec.height above below :: rest else rest
  else rest)} = In_shapes__Cell_spec.crossing_def bottom top e f rest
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
let (area_spec_upward @ total) (part : t) (a : Area_spec.corner) (b : Area_spec.corner) : {ok : unit | Area_spec.upward part a b === ({ part; Area_spec.low = a.Area_spec.y; Area_spec.high = b.Area_spec.y; Area_spec.cut = a.Area_spec.x * (b.Area_spec.y - a.Area_spec.y) - a.Area_spec.y * (b.Area_spec.x - a.Area_spec.x); Area_spec.lean = b.Area_spec.x - a.Area_spec.x; Area_spec.rise = b.Area_spec.y - a.Area_spec.y })} = Area_spec.upward_def part a b
let (shapes_plain_ups @ total) (before_ : In_shapes__Shape_spec.corner) (r : In_shapes__Shape_spec.ring) (x : t) (y : t) : {ok : unit | In_shapes__Plain.ups before_ r x y === (match r with [] -> 0Z | c :: rest -> (if In_shapes__Plain.counts_up before_ c x y then 1Z else 0Z) + In_shapes__Plain.ups c rest x y)} = In_shapes__Plain.ups_def before_ r x y
let (shapes_plain_last_of @ total) (c : In_shapes__Shape_spec.corner) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Plain.last_of c r === (match r with [] -> c | d :: rest -> In_shapes__Plain.last_of d rest)} = In_shapes__Plain.last_of_def c r
let (shapes_plain_downs @ total) (before_ : In_shapes__Shape_spec.corner) (r : In_shapes__Shape_spec.ring) (x : t) (y : t) : {ok : unit | In_shapes__Plain.downs before_ r x y === (match r with [] -> 0Z | c :: rest -> (if In_shapes__Plain.counts_up c before_ x y then 1Z else 0Z) + In_shapes__Plain.downs c rest x y)} = In_shapes__Plain.downs_def before_ r x y
let (shapes_shape_spec_corner_times @ total) (n : t) (c : In_shapes__Shape_spec.corner) : {ok : unit | In_shapes__Shape_spec.corner_times n c === ({ In_shapes__Shape_spec.x = n * c.In_shapes__Shape_spec.x; In_shapes__Shape_spec.y = n * c.In_shapes__Shape_spec.y })} = In_shapes__Shape_spec.corner_times_def n c
let (shapes_shape_spec_square @ total) (v : t) : {ok : unit | In_shapes__Shape_spec.square v === (v * v)} = In_shapes__Shape_spec.square_def v
let (shapes_cell_spec_without_ring @ total) (l : In_shapes__Cell_spec.wound list) (p : t) (r : t) : {ok : unit | In_shapes__Cell_spec.without_ring l p r === (match l with [] -> [] | w :: rest -> if w.In_shapes__Cell_spec.p = p && w.In_shapes__Cell_spec.r = r then In_shapes__Cell_spec.without_ring rest p r else w :: In_shapes__Cell_spec.without_ring rest p r)} = In_shapes__Cell_spec.without_ring_def l p r
let (shapes_cell_spec_has_number @ total) (l : t list) (v : t) : {ok : unit | In_shapes__Cell_spec.has_number l v === (match l with [] -> false | w :: rest -> w = v || In_shapes__Cell_spec.has_number rest v)} = In_shapes__Cell_spec.has_number_def l v
let (shapes_cell_spec_without @ total) (l : t list) (v : t) : {ok : unit | In_shapes__Cell_spec.without l v === (match l with [] -> [] | w :: rest -> if w = v then In_shapes__Cell_spec.without rest v else w :: In_shapes__Cell_spec.without rest v)} = In_shapes__Cell_spec.without_def l v
let (shapes_cell_spec_merged @ total) (k : In_shapes__Cell_spec.item list) (l : In_shapes__Cell_spec.item list) : {ok : unit | In_shapes__Cell_spec.merged k l === (match k with
  | [] -> l
  | p :: k_later ->
  (match l with
  | [] -> k
  | q :: l_later ->
  if In_shapes__Cell_spec.before p q then p :: In_shapes__Cell_spec.merged k_later (q :: l_later) else q :: In_shapes__Cell_spec.merged (p :: k_later) l_later))} = In_shapes__Cell_spec.merged_def k l
let (ground_spec_flat @ total) (u : unit) : {ok : unit | Ground_spec.flat () === (298_257_223_563Z)} = Ground_spec.flat_def ()
let (ground_spec_term @ total) (k : t) (u : t) (y : t) : {ok : unit | Ground_spec.term k u y === ((k + 1Z) * Ground_spec.scale () / (2Z * k + 1Z) + u * y / Ground_spec.scale ())} = Ground_spec.term_def k u y
let (ground_spec_bracket @ total) (c : t) (xx : t) (y : t) : {ok : unit | Ground_spec.bracket c xx y === (Ground_spec.scale () - xx * y / (c * Ground_spec.scale ()))} = Ground_spec.bracket_def c xx y
let (area_spec_merged @ total) (a : Area_spec.place list) (b : Area_spec.place list) : {ok : unit | Area_spec.merged a b === (match a with
  | [] -> b
  | p :: a_later ->
  (match b with
  | [] -> a
  | q :: b_later ->
  if Area_spec.before p q then p :: Area_spec.merged a_later (q :: b_later) else q :: Area_spec.merged (p :: a_later) b_later))} = Area_spec.merged_def a b
let (area_spec_toggled @ total) (part : t) (odd : t list) : {ok : unit | Area_spec.toggled part odd === (match odd with [] -> [part] | p :: later -> if p = part then later else p :: Area_spec.toggled part later)} = Area_spec.toggled_def part odd
let (area_spec_inside @ total) (alone : bool) (odd : t list) : {ok : unit | Area_spec.inside alone odd === (Area_spec.in_first odd && (alone || Area_spec.in_second odd))} = Area_spec.inside_def alone odd
let (shapes_plain_counts_up @ total) (p : In_shapes__Shape_spec.corner) (q : In_shapes__Shape_spec.corner) (x : t) (y : t) : {ok : unit | In_shapes__Plain.counts_up p q x y === (p.In_shapes__Shape_spec.y <= y && y < q.In_shapes__Shape_spec.y && x * (q.In_shapes__Shape_spec.y - p.In_shapes__Shape_spec.y) < p.In_shapes__Shape_spec.x * (q.In_shapes__Shape_spec.y - p.In_shapes__Shape_spec.y) + (y - p.In_shapes__Shape_spec.y) * (q.In_shapes__Shape_spec.x - p.In_shapes__Shape_spec.x))} = In_shapes__Plain.counts_up_def p q x y
let (shapes_cell_spec_before @ total) (p : In_shapes__Cell_spec.item) (q : In_shapes__Cell_spec.item) : {ok : unit | In_shapes__Cell_spec.before p q === (p.In_shapes__Cell_spec.above * q.In_shapes__Cell_spec.below <= q.In_shapes__Cell_spec.above * p.In_shapes__Cell_spec.below)} = In_shapes__Cell_spec.before_def p q
let (area_spec_before @ total) (p : Area_spec.place) (q : Area_spec.place) : {ok : unit | Area_spec.before p q === (p.Area_spec.above * q.Area_spec.below <= q.Area_spec.above * p.Area_spec.below)} = Area_spec.before_def p q
let (area_spec_in_first @ total) (odd : t list) : {ok : unit | Area_spec.in_first odd === (match odd with [] -> false | p :: later -> 0Z <= p || Area_spec.in_first later)} = Area_spec.in_first_def odd
let (area_spec_in_second @ total) (odd : t list) : {ok : unit | Area_spec.in_second odd === (match odd with [] -> false | p :: later -> p < 0Z || Area_spec.in_second later)} = Area_spec.in_second_def odd
END
cat > $out/older.ml <<'END'
(* In the files of these words nothing is opened that has comparisons, so those here are of whole numbers of the machine. *)
let (places_shapes_plain_has @ total) (v : int) (h : In_places__Form_spec.line) : {ok : unit | In_places__Shapes_plain.has v h === (match h.In_places__Form_spec.number with Some n -> n = v | None -> false)} = In_places__Shapes_plain.has_def v h
let (places_shapes_plain_is_in @ total) (p : In_places__Form_spec.corner) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.is_in p o === (match o with [] -> false | l :: later -> In_places__Shapes_plain.odd (In_places__Shapes_plain.rings_with p l) || In_places__Shapes_plain.is_in p later)} = In_places__Shapes_plain.is_in_def p o
let (places_shapes_plain_parts_of @ total) (h : In_places__Form_spec.line) : {ok : unit | In_places__Shapes_plain.parts_of h === (match h.In_places__Form_spec.place with In_places__Form_spec.Nowhere -> [] | In_places__Form_spec.At _ -> [] | In_places__Form_spec.Shape o -> o)} = In_places__Shapes_plain.parts_of_def h
let (places_shapes_plain_after @ total) (low : int) (l : In_places__Form_spec.line list) : {ok : unit | In_places__Shapes_plain.after low l === (match l with
  | [] -> None
  | h :: later ->
  (match h.In_places__Form_spec.number with
  | None -> In_places__Shapes_plain.after low later
  | Some v -> if v <= low then In_places__Shapes_plain.after low later else (match In_places__Shapes_plain.after low later with None -> Some v | Some w -> if w < v then Some w else Some v)))} = In_places__Shapes_plain.after_def low l
let (places_shapes_plain_odd @ total) (n : Bigint.t) : {ok : unit | In_places__Shapes_plain.odd n === (Bigint.equal (Bigint.modulo n 2Z) 1Z)} = In_places__Shapes_plain.odd_def n
let (places_shapes_plain_rings_with @ total) (p : In_places__Form_spec.corner) (l : In_places__Form_spec.corner list list) : {ok : unit | In_places__Shapes_plain.rings_with p l === (match l with [] -> 0Z | r :: later -> Bigint.add (In_places__Shapes_plain.rings_with p later) (if In_places__Shapes_plain.odd (In_places__Shapes_plain.how_many p r (In_places__Shapes_plain.ends r)) then 1Z else 0Z))} = In_places__Shapes_plain.rings_with_def p l
let (places_shapes_plain_how_many @ total) (p : In_places__Form_spec.corner) (from : In_places__Form_spec.corner list) (upto : In_places__Form_spec.corner list) : {ok : unit | In_places__Shapes_plain.how_many p from upto === (match from with [] -> 0Z | a :: from -> (match upto with [] -> 0Z | b :: upto -> Bigint.add (In_places__Shapes_plain.how_many p from upto) (if In_places__Shapes_plain.counts p a b then 1Z else 0Z)))} = In_places__Shapes_plain.how_many_def p from upto
let (places_shapes_plain_ends @ total) (r : In_places__Form_spec.corner list) : {ok : unit | In_places__Shapes_plain.ends r === (match r with [] -> [] | a :: later -> In_places__Shapes_plain.turned later a)} = In_places__Shapes_plain.ends_def r
let (places_shapes_plain_counts @ total) (p : In_places__Form_spec.corner) (a : In_places__Form_spec.corner) (b : In_places__Form_spec.corner) : {ok : unit | In_places__Shapes_plain.counts p a b === (let less = Bigint.( < ) in let minus = Bigint.sub in
  let way = minus (Bigint.mul (minus (In_places__Shapes_plain.big p.In_places__Form_spec.x) (In_places__Shapes_plain.big a.In_places__Form_spec.x)) (minus (In_places__Shapes_plain.big b.In_places__Form_spec.y) (In_places__Shapes_plain.big a.In_places__Form_spec.y))) (Bigint.mul (minus (In_places__Shapes_plain.big p.In_places__Form_spec.y) (In_places__Shapes_plain.big a.In_places__Form_spec.y)) (minus (In_places__Shapes_plain.big b.In_places__Form_spec.x) (In_places__Shapes_plain.big a.In_places__Form_spec.x))) in
  if p.In_places__Form_spec.y < b.In_places__Form_spec.y && a.In_places__Form_spec.y <= p.In_places__Form_spec.y then less way 0Z else if p.In_places__Form_spec.y < a.In_places__Form_spec.y && b.In_places__Form_spec.y <= p.In_places__Form_spec.y then less 0Z way else false)} = In_places__Shapes_plain.counts_def p a b
let (places_shapes_plain_turned @ total) (l : In_places__Form_spec.corner list) (first : In_places__Form_spec.corner) : {ok : unit | In_places__Shapes_plain.turned l first === (match l with [] -> [ first ] | q :: later -> q :: In_places__Shapes_plain.turned later first)} = In_places__Shapes_plain.turned_def l first
let (places_shapes_plain_big @ total) (v : int) : {ok : unit | In_places__Shapes_plain.big v === (Bigint.of_int v)} = In_places__Shapes_plain.big_def v
END
# The same for the characters of a line.
cat > $out/letters.ml <<'END'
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
# A law for inputs that there are none of says nothing. So here are inputs, of any size that the rule allows, that meet the premises of the laws above.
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
(* A question of section 4 that is not refused, with [n] regions and [k] works whose texts have [s] signs, for each number of them that the rule allows and each [unknown] and [shared]. *)
let rec (sheds_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) :
    {l : Land_spec.shed list | Villages_plain.how_many_sheds l = n && Villages_plain.things_of_sheds l = Bigint.mul 6Z n && not (Villages_plain.shed_outside l)} =
  let l = if Bigint.( <= ) n 0Z then [] else (let o = square () in { Land_spec.number = 1Z; land_ = o } :: sheds_of (Bigint.sub n 1Z)) in
  ghost_ (Villages_plain.how_many_sheds_def l; Villages_plain.things_of_sheds_def l; Villages_plain.shed_outside_def l; Plain.outside_def 1Z 1Z 1_000_000_000Z); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (signs_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {l : Bigint.t list | Works_plain.signs_in l = n && In_texts__Words_spec.all_characters l} =
  let l = if Bigint.( <= ) n 0Z then [] else 48Z :: signs_of (Bigint.sub n 1Z) in ghost_ (Works_plain.signs_in_def l; In_texts__Words_spec.all_characters_def l; In_texts__Words_spec.is_character_def 48Z); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (works_of @ total) (k : {k : Bigint.t | Bigint.( <= ) 0Z k}) (b : {b : In_texts__Cell_spec.bag | not (Works_plain.is_long b) && Asked_form.is_text b}) :
    {l : Works_spec.work list | Works_plain.how_many_works l = k && not (Works_plain.some_long l) && not (Works_plain.work_outside l) && Asked_form.are_texts l} =
  let c = { Area_spec.x = 0Z; y = 0Z } in let l = if Bigint.( <= ) k 0Z then [] else { Works_spec.where = Some c; stamp = b; sort = b } :: works_of (Bigint.sub k 1Z) b in
  ghost_ (Works_plain.how_many_works_def l; Works_plain.some_long_def l; Works_plain.work_outside_def l; Asked_form.are_texts_def l; Land_plain.is_far_def c); l
[@@decreases if Bigint.( <= ) k 0Z then 0Z else k]
let (met_works @ total) (unknown : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 2Z}) (shared : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 1Z}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) n 10_000_000Z})
    (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1_000_000Z}) (s : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 1_000Z}) :
    {q : Works_spec.jobs | q.Works_spec.unknown === unknown && q.Works_spec.shared === shared && Villages_plain.how_many_sheds q.Works_spec.areas = n && Works_plain.how_many_works q.Works_spec.works = k
      && Rule_plain.why_refused (Asked_form.Works q) = 0Z && Asked_form.is_said (Asked_form.Works q)} =
  let areas = sheds_of n in let signs = signs_of s in let b = In_texts__Cell_spec.Full signs in ghost_ (Works_plain.is_long_def b; Asked_form.is_text_def b); let works = works_of k b in
  let q = { Works_spec.from = 2_000Z; upto = 2_099Z; unknown; shared; enough = 100Z; areas; works } in
  ghost_ (Rule_plain.why_refused_def (Asked_form.Works q); Rule_plain.refused_as_def (Works_plain.bad_words q) (Works_plain.too_much q) (Works_plain.out_of_range q) false; Works_plain.bad_words_def q; Works_plain.too_much_def q; Works_plain.out_of_range_def q; Asked_form.is_said_def (Asked_form.Works q);
    Plain.outside_def 1_900Z 2_000Z 2_099Z; Plain.outside_def 2_000Z 2_099Z 2_200Z; Plain.outside_def 0Z unknown 2Z; Plain.outside_def 0Z shared 1Z; Plain.outside_def 0Z 100Z 1_000_000Z); q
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
(* A question of section 5 that is not refused, for each `grow`, `small` and `take`, and two maps of [n] rows with [k] pixels each, as many as the rule allows. *)
let rec (row_of @ total) (k : {k : Bigint.t | Bigint.( <= ) 0Z k}) : {r : Bigint.t option list | Body_plain.long r = k && not (Body_plain.value_far r)} =
  let r = if Bigint.( <= ) k 0Z then [] else Some 1Z :: row_of (Bigint.sub k 1Z) in ghost_ (Body_plain.long_def r; Body_plain.value_far_def r; Plain.outside_def (-1_000_000_000_000_000Z) 1Z 1_000_000_000_000_000Z); r
[@@decreases if Bigint.( <= ) k 0Z then 0Z else k]
let rec (rows_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (k : Bigint.t) (r : {r : Bigint.t option list | Body_plain.long r = k && not (Body_plain.value_far r)}) :
    {l : Bigint.t option list list | Body_plain.all_pixels l = Bigint.mul n k && not (Body_plain.is_ragged l) && not (Body_plain.some_value_far l) && (match l with [] -> n = 0Z | q :: _ -> Body_plain.long q = k)} =
  let l = if Bigint.( <= ) n 0Z then [] else r :: rows_of (Bigint.sub n 1Z) k r in ghost_ (Body_plain.all_pixels_def l; Body_plain.is_ragged_def l; Body_plain.some_value_far_def l); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let (met_bodies @ total) (grow : {g : Bigint.t | Bigint.( <= ) 0Z g && Bigint.( <= ) g 1_000_000Z}) (small : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 100_000_000_000_000_000Z}) (touched : {t : Bigint.t | Bigint.( <= ) 0Z t && Bigint.( <= ) t 1Z})
    (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) (Bigint.mul 2Z (Bigint.mul n k)) 1_000_000_000Z}) :
    {q : Body_spec.pond | q.Body_spec.grow === grow && q.Body_spec.small_ === small && q.Body_spec.touched === touched && Body_plain.all_pixels q.Body_spec.order.In_shapes__Map_spec.rows = Bigint.mul n k
      && Rule_plain.why_refused (Asked_form.Body q) = 0Z && Asked_form.is_said (Asked_form.Body q)} =
  let land_ = centred () in let rows = rows_of n k (row_of k) in let m = { In_shapes__Map_spec.x0 = 0Z; y0 = 0Z; dx = 1Z; dy = 1Z; rows } in let q = { Body_spec.grow; small_ = small; touched; land_; order = m; catchment = m } in
  ghost_ (Rule_plain.why_refused_def (Asked_form.Body q); Rule_plain.refused_as_def (Body_plain.body_words_bad q) (Body_plain.body_too_much q) (Body_plain.body_out_of_range q) (Body_plain.no_centre q); Asked_form.is_said_def (Asked_form.Body q);
    Body_plain.body_words_bad_def q; Body_plain.body_too_much_def q; Body_plain.body_out_of_range_def q; Body_plain.no_centre_def q; Body_plain.map_far_def m; Land_plain.is_far_def { Area_spec.x = 0Z; y = 0Z };
    Plain.outside_def 0Z grow 1_000_000Z; Plain.outside_def 0Z small 100_000_000_000_000_000Z; Plain.outside_def 0Z touched 1Z; Plain.outside_def 1Z 1Z 1_000_000_000_000_000Z); q
(* A question of section 6 that is not refused, for each number of lines and of polygons that the rule allows, and names of each length that it allows. A line has one part of two
   corners, and a polygon is a square. *)
let rec (lines_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (b : {b : In_texts__Cell_spec.bag | not (Rivers_plain.name_long b) && Asked_form.is_text b}) :
    {l : Rivers_spec.line list | Rivers_plain.lines_in l = n && Rivers_plain.things_of_lines l = Bigint.mul 3Z n && not (Rivers_plain.some_line_long l) && not (Rivers_plain.some_line_far l) && Asked_form.are_named l} =
  let a = { Area_spec.x = 0Z; y = 0Z } in let c = { Area_spec.x = 1Z; y = 0Z } in let r1 = [ c ] in let r = a :: r1 in let ways = [ r ] in
  let l = if Bigint.( <= ) n 0Z then [] else { Rivers_spec.name = b; ways } :: lines_of (Bigint.sub n 1Z) b in
  ghost_ (Rivers_plain.lines_in_def l; Rivers_plain.things_of_lines_def l; Rivers_plain.some_line_long_def l; Rivers_plain.some_line_far_def l; Asked_form.are_named_def l; Rivers_plain.things_of_ways_def ways; Rivers_plain.things_of_ways_def [];
    Land_plain.corners_of_def r; Land_plain.corners_of_def r1; Land_plain.corners_of_def []; Land_plain.part_far_def ways; Land_plain.part_far_def []; Land_plain.ring_far_def r; Land_plain.ring_far_def r1; Land_plain.ring_far_def []; Land_plain.is_far_def a; Land_plain.is_far_def c); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (lakes_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (b : {b : In_texts__Cell_spec.bag | not (Rivers_plain.name_long b) && Asked_form.is_text b}) :
    {l : Rivers_spec.lake list | Rivers_plain.lakes_in l = n && Rivers_plain.things_of_lakes l = Bigint.mul 6Z n && not (Rivers_plain.some_lake_long l) && not (Rivers_plain.some_lake_far l) && Asked_form.are_called l} =
  let l = if Bigint.( <= ) n 0Z then [] else (let o = square () in { Rivers_spec.called = b; shore = o } :: lakes_of (Bigint.sub n 1Z) b) in
  ghost_ (Rivers_plain.lakes_in_def l; Rivers_plain.things_of_lakes_def l; Rivers_plain.some_lake_long_def l; Rivers_plain.some_lake_far_def l; Asked_form.are_called_def l); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (signs_many @ total) (l : Bigint.t list) : {u : unit | Land_spec.many l = Works_plain.signs_in l} = Land_spec.many_def l; Works_plain.signs_in_def l; match l with [] -> () | _ :: r -> signs_many r
let (met_rivers @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) n 1_000_000Z}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( <= ) k 1_000_000Z}) (s : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 1_000Z}) :
    {q : Rivers_spec.basin | Rivers_plain.lines_in q.Rivers_spec.lines = n && Rivers_plain.lakes_in q.Rivers_spec.lakes = k && Rule_plain.why_refused (Asked_form.Rivers q) = 0Z && Asked_form.is_said (Asked_form.Rivers q)} =
  let signs = signs_of s in let b = In_texts__Cell_spec.Full signs in ghost_ (Rivers_plain.name_long_def b; Asked_form.is_text_def b; signs_many signs);
  let rim = centred () in let lines = lines_of n b in let lakes = lakes_of k b in let q = { Rivers_spec.rim; lines; lakes } in
  ghost_ (Rule_plain.why_refused_def (Asked_form.Rivers q); Rule_plain.refused_as_def false (Rivers_plain.basin_too_much q) (Rivers_plain.basin_out_of_range q) (Rivers_plain.without_scales q); Asked_form.is_said_def (Asked_form.Rivers q);
    Rivers_plain.basin_too_much_def q; Rivers_plain.basin_out_of_range_def q; Rivers_plain.without_scales_def q); q
END
voxc=$native/areas/voxc; strict="-O3 -w +228-222-226 -warn-error +228"; written="contract.ml words.ml older.ml letters.ml premises.ml"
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
    ground/*|overlaps/*|shapes/*|near/*|outline/*|places/bytes_spec|village_texts/*|library/*|villages/*|recharge/*) shared+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
    *) own+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
  esac
done
cp shape_chains_2/run.ml $out/; cd $out; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The names at the end are those that it uses without one: the contract holds them by laws of their own.
"$python" -I -B $native/shape_chains_2/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml older.ml letters.ml -- rule_plain.ml works_plain.ml body_plain.ml answer_plain.ml rivers_plain.ml -- \
  plain.ml land_plain.ml villages_plain.ml land_spec.ml asked_form.ml handed.ml in_chains__Asked_form.ml in_places__Shapes_plain.ml in_texts__Plain.ml in_texts__Plain_texts.ml in_texts__Words_spec.ml text_spec.ml text_laws.ml whole_laws.ml \
  body_spec.ml real_spec.ml in_shapes__Shape_spec.ml in_shapes__Cell_spec.ml in_shapes__Plain.ml in_shapes__Plain_maps.ml \
  rivers_spec.ml margin_laws.ml flow_laws.ml river_laws.ml areas_plain.ml in_streams__Region_spec.ml in_streams__Stream_spec.ml in_streams__Fraction_spec.ml in_streams__Share_laws.ml in_streams__Real_laws.ml in_streams__Stream_laws.ml in_streams__Raster_plain.ml -- \
  Question_spec.reply Reading.question_in Land_spec.many In_shapes__Plain.amount Body_plain.whole_root \
  In_streams__Real_laws.value In_streams__Stream_spec.share In_streams__Stream_spec.length_of In_streams__Stream_spec.at_share In_streams__Share_laws.cutting In_streams__Fraction_spec.whole
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py and long_lines.py did not run"; finish; }
# What stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for g in $groups; do echo i${g#I}.cmx; done; for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "$(name $m).cmx"; done)); $voxc $strict "${cmx[@]}" run.ml -o shape_chains_2
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/shape_chains_2/$t.py $out; done
if [ -e $native/shape_chains_2/against_reference.py ] && [ -d $native/../reference/shape_chains ]; then "$python" -I -B -X pycache_prefix=$out/none $native/shape_chains_2/against_reference.py 4 50; fi
finish
