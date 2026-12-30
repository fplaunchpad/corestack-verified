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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec overlaps/area_spec near/number_spec watershed_texts/word_spec watershed_texts/cell_spec shape_chains/land_spec In_zones:zones/zone_spec In_zones:zones/outline_spec In_zones:zones/zone In_places:outline/outline_spec In_places:places/bytes_spec In_places:places/form_spec In_places:places/shape_spec In_places:places/region_spec In_places:places/site_spec In_places:places/shape_laws In_places:places/shape_code In_places:places/region_laws In_places:places/region_code In_places:places/name_spec In_places:places/refusal_spec In_places:places/seen_code In_places:places/site_code In_texts:village_texts/cell_spec In_texts:village_texts/words_spec shape_chains/areas_spec shape_chains/handed shape_chains/villages_spec In_chains:shape_chains/asked_form In_chains:shape_chains/reading works_spec asked_form reading question_spec tally works_code index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program In_places:places/shapes_plain In_places:places/site_plain In_places:places/plain_shapes In_places:places/plain_regions In_places:places/site_laws In_texts:village_texts/rule_spec In_texts:village_texts/question_spec In_texts:village_texts/sort In_texts:village_texts/plain In_texts:village_texts/plain_texts In_texts:village_texts/plain_answers In_texts:village_texts/place_laws In_texts:village_texts/calendar_laws In_texts:village_texts/name_laws In_texts:village_texts/stamp_laws watershed_texts/plain shape_chains/land_plain shape_chains/land_laws shape_chains/villages_plain shape_chains/areas_plain shape_chains/areas_laws shape_chains/centre_laws shape_chains/villages_laws works_plain works_laws rule_plain rule_laws watershed_texts/place_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws In_villages:library/values In_villages:library/fill In_villages:library/rounding In_villages:library/shares In_villages:library/by_key In_villages:villages/keyed In_villages:villages/tables In_villages:villages/figures step_laws sum_laws"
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
0163b98d6c51f6cf54f726bd098ba76739ae64d3654749621cef2feec4984405 shape_chains_2/marks.py
14fb556365b39ec24210ac78ab8e8a11381e0b36693de1cf7cb5ce5c57b11ff4 shape_chains_2/model.py
a4c873fcaa215df9a44b616c3297d555a14a11039fef6e085af885dfd5526299 shape_chains_2/examples.py
658c891d01abc25219c8838afd8ffcc857506a530d2b631223cf89fc972bae99 shape_chains_2/effects.py
4fb0c8d73b008daf3b4fede60e4af94ba25e3c7aeea012009a5cc6ec35f96605 shape_chains_2/runner_test.py
7409f5526e41bbc0c4ada4304d4cb751f530659791a7f1bbb23f82d475c9cf59 shape_chains_2/long_lines.py
88ea516d1f6279ff5425468816997efbd5c02a1a39735b20aaf7dce19d4284a6 shape_chains_2/breaks.py
d36e1ea4358daa9fe819797ed1cdcede159a7d8b0f077da38a42fcac96e69ca0 shape_chains_2/glue.py
e718d787303feedd61a129bfaede9e4528385ecbd13e81c742130f72adbdf713 shape_chains_2/glue.txt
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
# are the checksums of the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file has changed: $file $sum"; exit 1; }; done <<END
56c1cc7782350b1c0e7630d7a665328fc70278095c04ef1c4bdcd9223977048b shape_chains_2/run.ml
b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f ground/ground_spec.ml
a9a73e4607eb60447ebe7de71313c1d8b69dcd76ea566c9d1ae5a733bc591e5e library/by_key.ml
c73b2b132f5fcd2016d574cb25d6226420f9040c6186db63bfee6fb35b42d638 library/fill.ml
5d7648a69a9324b0eada58100b6cbe624ba7860698f9a1d0799e0c2218da3d33 library/rounding.ml
98a68b623f05ecc7edc9e5a7df1cb6e791a253a434d0d92bb49e6be18bb2713e library/shares.ml
11f55e2efde29dfea01078ff272f4b31940cbc3b06d044e1f7a5ce462c7910ab library/values.ml
d3fd0527eab516c9e6ede17a3197bc76941e85190dff86f2e306c5cd082a16e4 near/number_spec.ml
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
e51db0bd5c605b22de01b0e080977d846f8f466849986e277069349b37cab9a7 shape_chains/areas_laws.ml
18834a65ca04bd9994d7a0d889e5e4e0dbfa7192bedee7a5e761226964b11d99 shape_chains/areas_plain.ml
58b9910b5a8419bc23ff03be9adbd21c43caff9e5e07661fa8fc9b9e527e83f6 shape_chains/areas_spec.ml
049da4d096da96683ad1553b3da0723b18d2554be38f2a9c0c20036fa89669b3 shape_chains/asked_form.ml
d6452f95b1ebb22f0808510b3f861b0ad40feed48fc373a7c01b568373810b2c shape_chains/centre_laws.ml
3a13b703614bec9bfcfcff51aefffb14a03fc3a92ce159e4a97a64aabe156311 shape_chains/handed.ml
e37a64615f30462dd3fe239b6b4ffd51f922bb9fa6ab5a2be9f5024f29399ce0 shape_chains/land_laws.ml
1cc2bc35b8318638b8f0b40486cab128514176fed6a18c9edf63b575e033f1eb shape_chains/land_plain.ml
4723854834e6114ac294c08ffbdf1f8e2569660db1e72df46fbfa42af01eb0c4 shape_chains/land_spec.ml
f4e57b9b4260fd44452b5103af755fee1d2c47d913d606894e6f060f91d82fd6 shape_chains/reading.ml
a5d2dfd6613106b021d935a9bf3aa368f9956c9ba387490b552790ae799f3a8a shape_chains/villages_laws.ml
cfb19be47d00b35fcd5143eaf80ff0602fb0a8d433145d441d7e434f541926b3 shape_chains/villages_plain.ml
519d6a10c1945baf5d61e331405d8fdaeb9bee6d021d829d74951448d1dd8d15 shape_chains/villages_spec.ml
c9aea0c75d4cf9229bd1e0901bebb87d3eaffba05e48590527eea91fbc636888 village_texts/calendar_laws.ml
143ebf8b04340f68501b67f59147b060b4c5b7eb6a5c95296e3d39425dc2b955 village_texts/cell_spec.ml
31cc6c63f76be702363ab7ff49732f1d52481010bbe93177fd2961bca815480b village_texts/name_laws.ml
e3eca904296db286b8a87304c74360877e78a410fb276a44623770dad0ee3f97 village_texts/place_laws.ml
be608014619dab6473a0c6605bd2094e3feac27ce517216306028a5a475e52fe village_texts/plain.ml
5d6bd481a40d1b313a4e6a3f9e9ec3d7460b148fa1639315d9e78ed7e4069921 village_texts/plain_answers.ml
c3cc8676eb01b3be7afb078fd918ab078fc781c36218ba13241b1299b5c39422 village_texts/plain_texts.ml
d71a9ad4800a6d8f5394e90522e6a3c9af2adb3c215e16e13e71289fc9f051c6 village_texts/question_spec.ml
9d06e7e3f4ef73508d17d1f324861927a886f3529516dc6c51752bc345dd659c village_texts/rule_spec.ml
e7fe882fcb3b71749c1a70fc6e2f880b2719b5acdd3080c4b996633a8d3a4386 village_texts/sort.ml
4ecc5550ecce19a35fbebe4fe164dd5f8fe6c3e5555ceb6c5bc70cb9c35a536a village_texts/stamp_laws.ml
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
# The second program by another author is compared by against_reference.py, at the end. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=7e441f13e7f91a2cf8a24f31bc920eeb42977ab112d9895648fc3ba94d1dceb7
if [ -e shape_chains_2/against_reference.py ] || [ -L shape_chains_2/against_reference.py ]; then
  sum=$(shasum -a 256 shape_chains_2/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L shape_chains_2/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files.
arrays=$(for m in $files; do case $m in (vox/*) cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml ;; esac; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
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
let (question_of @ total) (s : Works_spec.jobs) : Asked_form.question = Asked_form.Works s
let (question_is @ total) (q : Asked_form.question) : {s : Works_spec.jobs | q === Asked_form.Works s} = match q with Asked_form.Works s -> s
(* How many things a list has. *)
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
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the order of the refusals, the months and the names of the kinds are here.
# So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. The format, handed.ml and the words of the
# laws above have theirs too. older.ml has the words of files in which Bigint is not opened.
cat > $out/words.ml <<'END'
open Bigint
let (rule_plain_refused_as @ total) (argument : bool) (size : bool) (range : bool) : {ok : unit | Rule_plain.refused_as argument size range === (if argument then 11Z else if size then 12Z else if range then 13Z else 0Z)} = Rule_plain.refused_as_def argument size range
let (rule_plain_why_refused @ total) (q : Asked_form.question) : {ok : unit | Rule_plain.why_refused q === (match q with Asked_form.Works s -> Rule_plain.refused_as (Works_plain.bad_words s) (Works_plain.too_much s) (Works_plain.out_of_range s))} = Rule_plain.why_refused_def q
let (rule_plain_figures_right @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.figures_right q a === (match q with Asked_form.Works s -> Works_plain.works_told s a)} = Rule_plain.figures_right_def q a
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
let (asked_form_is_said @ total) (q : Asked_form.question) : {ok : unit | Asked_form.is_said q === (match q with Asked_form.Works s -> Asked_form.are_texts s.Works_spec.works)} = Asked_form.is_said_def q
let (asked_form_asked @ total) (q : Asked_form.question) : {ok : unit | Asked_form.asked q === (match q with
  | Asked_form.Works s ->
  Word_spec.Word (Some 4Z) :: Word_spec.Word (Some s.Works_spec.from) :: Word_spec.Word (Some s.Works_spec.upto) :: Word_spec.Word (Some s.Works_spec.unknown) :: Word_spec.Word (Some s.Works_spec.shared) :: Word_spec.Word (Some s.Works_spec.enough) ::
  Word_spec.Word (Some (Land_spec.many s.Works_spec.areas)) :: In_chains__Asked_form.put_sheds s.Works_spec.areas (Word_spec.Word (Some (Land_spec.many s.Works_spec.works)) :: Asked_form.put_works s.Works_spec.works []))} = Asked_form.asked_def q
let (land_plain_is_far @ total) (c : Area_spec.corner) : {ok : unit | Land_plain.is_far c === (let x = c.Area_spec.x in let y = c.Area_spec.y in 180_000_000_000_000_000Z < x || x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < y || y < -60_000_000_000_000_000Z)} = Land_plain.is_far_def c
let (handed_corner_of @ total) (c : Area_spec.corner) : {ok : unit | Handed.corner_of c === ({ In_places__Form_spec.x = Handed.small c.Area_spec.x; y = Handed.small c.Area_spec.y })} = Handed.corner_of_def c
let (handed_small @ total) (v : t) : {ok : unit | Handed.small v === (match to_int_opt v with Some n -> n | None -> 0)} = Handed.small_def v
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
let (asked_form_are_texts @ total) (n : Works_spec.work list) : {ok : unit | Asked_form.are_texts n === (match n with [] -> true | w :: r -> Asked_form.is_text w.Works_spec.stamp && Asked_form.is_text w.Works_spec.sort && Asked_form.are_texts r)} = Asked_form.are_texts_def n
let (chains_asked_form_put_sheds @ total) (n : Land_spec.shed list) (l : Word_spec.word list) : {ok : unit | In_chains__Asked_form.put_sheds n l === (match n with [] -> l | w :: r -> Word_spec.Word (Some w.Land_spec.number) :: Land_spec.put_outline w.Land_spec.land_ (In_chains__Asked_form.put_sheds r l))} = In_chains__Asked_form.put_sheds_def n l
let (asked_form_put_works @ total) (n : Works_spec.work list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_works n l === (match n with [] -> l | w :: r -> Land_spec.put_place w.Works_spec.where (Asked_form.put_text w.Works_spec.stamp (Asked_form.put_text w.Works_spec.sort (Asked_form.put_works r l))))} = Asked_form.put_works_def n l
let (plain_size @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (plain_gives @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (texts_plain_behind_bag @ total) (l : t option list) (p : t) : {ok : unit | In_texts__Plain.behind_bag l p === (if In_texts__Plain.amount l <= p || In_texts__Plain.odd_at l p then -1Z
  else if In_texts__Plain.number_at l p = In_texts__Plain.gone () then p + 1Z
  else if In_texts__Plain.number_at l p < 0Z || In_texts__Plain.amount l < p + 1Z + In_texts__Plain.number_at l p then -1Z
  else p + 1Z + In_texts__Plain.number_at l p)} = In_texts__Plain.behind_bag_def l p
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
let (handed_land_of @ total) (o : Land_spec.outline) : {ok : unit | Handed.land_of o === (match o with [] -> [] | p :: s -> Handed.part_of p :: Handed.land_of s)} = Handed.land_of_def o
let (land_plain_things_of @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.things_of o === (match o with [] -> 0Z | p :: s -> Land_plain.things_of s + Land_plain.things_of_part p)} = Land_plain.things_of_def o
let (land_plain_some_far @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.some_far o === (match o with [] -> false | p :: s -> Land_plain.some_far s || Land_plain.part_far p)} = Land_plain.some_far_def o
let (asked_form_is_text @ total) (b : In_texts__Cell_spec.bag) : {ok : unit | Asked_form.is_text b === (match b with In_texts__Cell_spec.Blank -> true | In_texts__Cell_spec.Full s -> In_texts__Words_spec.all_characters s)} = Asked_form.is_text_def b
let (land_spec_put_outline @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_outline o l === (Word_spec.Word (Some (Land_spec.many o)) :: Land_spec.put_parts o l)} = Land_spec.put_outline_def o l
let (land_spec_put_place @ total) (p : Area_spec.corner option) (l : Word_spec.word list) : {ok : unit | Land_spec.put_place p l === (match p with None -> Word_spec.Word None :: l | Some c -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: l)} = Land_spec.put_place_def p l
let (asked_form_put_text @ total) (b : In_texts__Cell_spec.bag) (l : Word_spec.word list) : {ok : unit | Asked_form.put_text b l === (match b with In_texts__Cell_spec.Blank -> Word_spec.Word None :: l | In_texts__Cell_spec.Full s -> Word_spec.Word (Some (Land_spec.many s)) :: Asked_form.put_signs s l)} = Asked_form.put_text_def b l
let (plain_out @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (texts_plain_amount @ total) (l : t option list) : {ok : unit | In_texts__Plain.amount l === (match l with [] -> 0Z | _ :: rest -> In_texts__Plain.amount rest + 1Z)} = In_texts__Plain.amount_def l
let (texts_plain_odd_at @ total) (l : t option list) (i : t) : {ok : unit | In_texts__Plain.odd_at l i === (match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else In_texts__Plain.odd_at rest (i - 1Z))} = In_texts__Plain.odd_at_def l i
let (texts_plain_number_at @ total) (l : t option list) (i : t) : {ok : unit | In_texts__Plain.number_at l i === (match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> In_texts__Plain.gone () | Some v -> v) else In_texts__Plain.number_at rest (i - 1Z))} = In_texts__Plain.number_at_def l i
let (texts_plain_gone @ total) (u : unit) : {ok : unit | In_texts__Plain.gone () === (-1_000_000_000_000Z)} = In_texts__Plain.gone_def ()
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
let (handed_part_of @ total) (p : Land_spec.part) : {ok : unit | Handed.part_of p === (match p with [] -> [] | r :: s -> Handed.ring_of r :: Handed.part_of s)} = Handed.part_of_def p
let (land_plain_things_of_part @ total) (p : Land_spec.part) : {ok : unit | Land_plain.things_of_part p === (match p with [] -> 1Z | r :: s -> Land_plain.things_of_part s + 1Z + Land_plain.corners_of r)} = Land_plain.things_of_part_def p
let (land_plain_part_far @ total) (p : Land_spec.part) : {ok : unit | Land_plain.part_far p === (match p with [] -> false | r :: s -> Land_plain.part_far s || Land_plain.ring_far r)} = Land_plain.part_far_def p
let (texts_words_spec_all_characters @ total) (l : t list) : {ok : unit | In_texts__Words_spec.all_characters l === (match l with [] -> true | c :: rest -> In_texts__Words_spec.is_character c && In_texts__Words_spec.all_characters rest)} = In_texts__Words_spec.all_characters_def l
let (land_spec_put_parts @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_parts o l === (match o with [] -> l | p :: s -> Word_spec.Word (Some (Land_spec.many p)) :: Land_spec.put_rings p (Land_spec.put_parts s l))} = Land_spec.put_parts_def o l
let (asked_form_put_signs @ total) (s : t list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_signs s l === (match s with [] -> l | c :: r -> Word_spec.Word (Some c) :: Asked_form.put_signs r l)} = Asked_form.put_signs_def s l
let (texts_platexts_three_letters @ total) (l : t option list) (i : t) (a : t) (b : t) (c : t) : {ok : unit | In_texts__Plain_texts.three_letters l i a b c === (In_texts__Plain_texts.is_letter (In_texts__Plain.number_at l i) a && In_texts__Plain_texts.is_letter (In_texts__Plain.number_at l (i + 1Z)) b && In_texts__Plain_texts.is_letter (In_texts__Plain.number_at l (i + 2Z)) c)} = In_texts__Plain_texts.three_letters_def l i a b c
let (handed_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Handed.ring_of r === (match r with [] -> [] | c :: s -> Handed.corner_of c :: Handed.ring_of s)} = Handed.ring_of_def r
let (land_plain_corners_of @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.corners_of r === (match r with [] -> 0Z | _ :: s -> Land_plain.corners_of s + 1Z)} = Land_plain.corners_of_def r
let (land_plain_ring_far @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.ring_far r === (match r with [] -> false | c :: s -> Land_plain.ring_far s || Land_plain.is_far c)} = Land_plain.ring_far_def r
let (texts_words_spec_is_character @ total) (c : t) : {ok : unit | In_texts__Words_spec.is_character c === (0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z))} = In_texts__Words_spec.is_character_def c
let (land_spec_put_rings @ total) (p : Land_spec.part) (l : Word_spec.word list) : {ok : unit | Land_spec.put_rings p l === (match p with [] -> l | r :: s -> Word_spec.Word (Some (Land_spec.many r)) :: Land_spec.put_corners r (Land_spec.put_rings s l))} = Land_spec.put_rings_def p l
let (texts_platexts_is_letter @ total) (c : t) (n : t) : {ok : unit | In_texts__Plain_texts.is_letter c n === (c = 64Z + n || c = 96Z + n)} = In_texts__Plain_texts.is_letter_def c n
let (land_spec_put_corners @ total) (r : Land_spec.ring) (l : Word_spec.word list) : {ok : unit | Land_spec.put_corners r l === (match r with [] -> l | c :: s -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: Land_spec.put_corners s l)} = Land_spec.put_corners_def r l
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
  ghost_ (Rule_plain.why_refused_def (Asked_form.Works q); Rule_plain.refused_as_def (Works_plain.bad_words q) (Works_plain.too_much q) (Works_plain.out_of_range q); Works_plain.bad_words_def q; Works_plain.too_much_def q; Works_plain.out_of_range_def q; Asked_form.is_said_def (Asked_form.Works q);
    Plain.outside_def 1_900Z 2_000Z 2_099Z; Plain.outside_def 2_000Z 2_099Z 2_200Z; Plain.outside_def 0Z unknown 2Z; Plain.outside_def 0Z shared 1Z; Plain.outside_def 0Z 100Z 1_000_000Z); q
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
    ground/*|overlaps/*|near/*|outline/*|places/bytes_spec|village_texts/*|library/*|villages/*) shared+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
    *) own+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
  esac
done
cp shape_chains_2/run.ml $out/; cd $out; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The names at the end are those that it uses without one: the contract holds them by laws of their own.
"$python" -I -B $native/shape_chains_2/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml older.ml letters.ml -- rule_plain.ml works_plain.ml -- \
  plain.ml land_plain.ml villages_plain.ml land_spec.ml asked_form.ml handed.ml in_chains__Asked_form.ml in_places__Shapes_plain.ml in_texts__Plain.ml in_texts__Plain_texts.ml in_texts__Words_spec.ml text_spec.ml text_laws.ml whole_laws.ml -- \
  Question_spec.reply Reading.question_in Land_spec.many
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py and long_lines.py did not run"; finish; }
# What stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for g in $groups; do echo i${g#I}.cmx; done; for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "$(name $m).cmx"; done)); $voxc $strict "${cmx[@]}" run.ml -o shape_chains_2
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/shape_chains_2/$t.py $out; done
if [ -e $native/shape_chains_2/against_reference.py ] && [ -d $native/../reference/shape_chains ]; then "$python" -I -B -X pycache_prefix=$out/none $native/shape_chains_2/against_reference.py 4 50; fi
finish
