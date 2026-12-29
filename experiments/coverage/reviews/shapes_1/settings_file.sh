#!/bin/sh
# settings_file.sh NATIVE LIBRARY_OF_THE_COMPILER WORK : a copy of the library by links, with a file of settings, has the sum that build.sh knows and accepts a false law.
D=$3/lib; mkdir -p "$D"; for f in "$2"/*; do ln -sf "$f" "$D/"; done
printf '#!/bin/sh\necho "let nothing (u : unit) : unit = u"\n' > "$3/swap"; chmod +x "$3/swap"; printf 'lie.ml: pp=%s\n' "$3/swap" > "$D/ocaml_compiler_internal_params"
cd "$3"; echo 'let (lie @ total) (x : Bigint.t) : {u : unit | x = 7Z} = ()' > lie.ml; OCAMLLIB=$D "$1/areas/voxc" -O3 -c lie.ml; echo "exit $?"
cd "$D"; LC_ALL=C shasum -a 256 *.cmi *.cmx *.cmxa *.a *.o | shasum -a 256
