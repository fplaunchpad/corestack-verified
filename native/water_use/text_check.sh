#!/bin/bash
# text_check.sh FILE.ml ...: searches the text for what could take a step without a proof and go round warning 228: a primitive,
# an [assume], a way to another type, an extension, and every attribute but [@def], [@inline], [@@inductive] and [@@decreases ...],
# as others can turn a warning off. In all files but run.ml and speed.ml also for exceptions, reading and writing, which code
# that is not total could do without a word in its type. One line of program.ml may raise. No file may have the name of a module
# that the others open from elsewhere. This is a search for words, in comments and strings too. It knows no more of OCaml.
bad='external|assume|Obj|[Mm]agic|Marshal|input_value|unsafe|Camlinternal|Stdlib__|Dynlink|\[%|\{%|[a-z]%[a-z]|\[@|^ *#'
more='raise|failwith|invalid_arg|\btry\b|\bwhile\b|\bexit [0-9(]|print_|output_|Sys\.|Unix|In_channel|Out_channel|Printf|at_exit|\bstd(in|out|err)\b|Random|Printexc|Gc\.|Domain|Thread'
fine='s/\[@def\]//g; s/\[@inline\]//g; s/\[@@inductive\]//g; s/\[@@decreases //g'; found=0
for f in "$@"; do
  name=$(basename "$f"); words="$bad|$more"; case $name in run.ml|speed.ml) words=$bad;; esac
  case $name in bigint.ml|int.ml|iarray.ml|stdlib.ml|list.ml|vox_*|borrow_iarray.ml|values.ml|rounding.ml|means.ml|fill.ml|spelled.ml) echo "$name: the name of another module"; found=1;; esac
  if [ "$name" = program.ml ]; then once='s/^  | None -> raise Out_of_memory$//'; else once=; fi
  if sed -E "$fine" "$f" | sed "$once" | grep -nE "$words" | sed "s/^/$name:/" | grep .; then found=1; fi
done
if [ $found = 1 ]; then echo 'not allowed here' >&2; exit 1; fi
